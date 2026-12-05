module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some global implicit
   function theorems for set-valued inclusions with applications to parametric vector
   optimization", arXiv:2405.01123, https://arxiv.org/abs/2405.01123v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Preliminaries on Proper Cones, Cone Excess Identities, Caristi Conditions, and Semicontinuity

This module formalizes the foundational metric and variational preliminaries of Amos Uderzo,
*"On some global implicit function theorems for set-valued inclusions with applications to
parametric vector optimization"* (`arXiv:2405.01123v1`), in Lean 4 under standard Lean axioms.

It develops:
1. **Standing proper nontrivial closed convex cones and pointed cones**
   (`IsProperNontrivialCone`, `IsPointedCone`) and the canonical nonnegative orthant
   (`nonnegOrthant`) in Euclidean spaces.
2. **Cone-excess and radial enlargement identities** for upstream directed Hausdorff semidistance
   (`Metric.hausdorffESemidist` from `PaperLib.Dynamics.Semigroup.HausdorffSemidistance`) and
   closed `r`-enlargements (`Metric.cthickening`): cone translation invariance and exact radial
   growth of excess under closed enlargements in real normed spaces via Hahn-Banach separation.
3. **Caristi-type conditions** (`IsCaristiWith`, `IsCaristi`) for extended-real lower
   semicontinuous functions on complete metric spaces and the zero-attainment / error-bound
   consequence derived from Ekeland's variational principle.
4. **Semicontinuity and Lipschitz properties of excess and distance** under lower hemicontinuity,
   Hausdorff cone-upper semicontinuity (`IsHausdorffConeUpperSemicontinuousAt`,
   `IsHausdorffConeUpperSemicontinuous`), and Hausdorff Lipschitz continuity
   (`IsSetLipschitzOnWith`, `IsSetLipschitzWith`).

## Main declarations

- `Papers.arxiv_2405_01123.IsProperNontrivialCone`,
  `Papers.arxiv_2405_01123.IsPointedCone`,
  `Papers.arxiv_2405_01123.nonnegOrthant`,
  `Papers.arxiv_2405_01123.isPointedCone_nonnegOrthant`,
  `Papers.arxiv_2405_01123.isProperNontrivialCone_nonnegOrthant`.
- `Papers.arxiv_2405_01123.cthickening_add_cone_subset`,
  `Papers.arxiv_2405_01123.hausdorffESemidist_add_cone_eq`,
  `Papers.arxiv_2405_01123.hausdorffESemidist_cthickening_cone_eq`.
- `Papers.arxiv_2405_01123.IsCaristiWith`,
  `Papers.arxiv_2405_01123.IsCaristi`,
  `Papers.arxiv_2405_01123.exists_eq_zero_and_edist_le_of_forall_lt_top`,
  `Papers.arxiv_2405_01123.exists_eq_zero_and_edist_le_of_isCaristiWith`,
  `Papers.arxiv_2405_01123.infEDist_sublevel_zero_le_of_isCaristiWith`.
- `Papers.arxiv_2405_01123.IsHausdorffConeUpperSemicontinuousAt`,
  `Papers.arxiv_2405_01123.IsHausdorffConeUpperSemicontinuous`,
  `Papers.arxiv_2405_01123.IsSetLipschitzOnWith`,
  `Papers.arxiv_2405_01123.IsSetLipschitzWith`,
  `Papers.arxiv_2405_01123.lowerSemicontinuousAt_hausdorffESemidist`,
  `Papers.arxiv_2405_01123.upperSemicontinuousAt_hausdorffESemidist`,
  `Papers.arxiv_2405_01123.hausdorffESemidist_le_add_of_isSetLipschitzOnWith`,
  `Papers.arxiv_2405_01123.dist_toReal_hausdorffESemidist_le_of_isSetLipschitzWith`,
  `Papers.arxiv_2405_01123.upperSemicontinuousAt_infEDist_of_lowerHemicontinuousAt`.

## Source correspondence

- Standing assumptions `(\mathfrak{A}_2)` and `(\mathfrak{A}_4)`:
  `IsProperNontrivialCone`, `IsPointedCone`, `nonnegOrthant`, `isPointedCone_nonnegOrthant`,
  `isProperNontrivialCone_nonnegOrthant`.
- Condition `(\mathfrak{C})` and Remark 1:
  `IsCaristiWith`, `IsCaristi`, `exists_eq_zero_and_edist_le_of_isCaristiWith`,
  `infEDist_sublevel_zero_le_of_isCaristiWith`, `infEDist_sublevel_nonpos_le_of_isCaristiWith`.
- Excess (`Metric.hausdorffESemidist`) and properties `(\mathfrak{P}_1)`,
  `(\mathfrak{P}_2)`: `hausdorffESemidist_add_cone_eq`, `hausdorffESemidist_cthickening_cone_eq`.
- Remark 2 (`\label{rem:scontmef}` (i)–(iii)) and Remark 3:
  `lowerSemicontinuousAt_hausdorffESemidist`, `upperSemicontinuousAt_hausdorffESemidist`,
  `cthickening_add_cone_subset`, `hausdorffESemidist_le_add_of_isSetLipschitzOnWith`,
  `hausdorffESemidist_le_add_of_isSetLipschitzWith`,
  `dist_toReal_hausdorffESemidist_le_of_isSetLipschitzOnWith`,
  `dist_toReal_hausdorffESemidist_le_of_isSetLipschitzWith`,
  `upperSemicontinuousAt_infEDist_of_lowerHemicontinuousAt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01123

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Standing Proper Nontrivial Cones, Pointedness, and the Nonnegative Orthant -/

section StandingCone

/-- A subset `C` of an additive group `Y` is *pointed* if `y ∈ C` and `-y ∈ C` imply `y = 0`. -/
def IsPointedCone {Y : Type*} [AddCommGroup Y] (C : Set Y) : Prop :=
  ∀ y ∈ C, -y ∈ C → y = 0

/-- Definitional equation for `IsPointedCone`. -/
theorem isPointedCone_def {Y : Type*} [AddCommGroup Y] (C : Set Y) :
    IsPointedCone C = ∀ y ∈ C, -y ∈ C → y = 0 := rfl

/-- Unfolding equivalence for `IsPointedCone`. -/
@[simp, grind =]
theorem isPointedCone_iff {Y : Type*} [AddCommGroup Y] {C : Set Y} :
    IsPointedCone C ↔ ∀ y ∈ C, -y ∈ C → y = 0 := Iff.rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A subset `C` of a real normed vector space `Y` is a *proper nontrivial closed convex cone*
(`{0} ≠ C ⊊ Y`) if it is closed, convex, contains `0`, is stable under nonnegative scalar
multiplication, contains a nonzero vector, and omits at least one vector of `Y`. -/
def IsProperNontrivialCone (C : Set Y) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧ (0 : Y) ∈ C ∧ (∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) ∧
    (∃ c ∈ C, c ≠ 0) ∧ (∃ y : Y, y ∉ C)

/-- Definitional equation for `IsProperNontrivialCone`. -/
theorem isProperNontrivialCone_def (C : Set Y) :
    IsProperNontrivialCone C =
      (IsClosed C ∧ Convex ℝ C ∧ (0 : Y) ∈ C ∧ (∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) ∧
        (∃ c ∈ C, c ≠ 0) ∧ (∃ y : Y, y ∉ C)) := rfl

/-- Unfolding equivalence for `IsProperNontrivialCone`. -/
@[simp, grind =]
theorem isProperNontrivialCone_iff {C : Set Y} :
    IsProperNontrivialCone C ↔
      IsClosed C ∧ Convex ℝ C ∧ (0 : Y) ∈ C ∧ (∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) ∧
        (∃ c ∈ C, c ≠ 0) ∧ (∃ y : Y, y ∉ C) := Iff.rfl

namespace IsProperNontrivialCone

variable {C : Set Y}

/-- A proper nontrivial cone is closed. -/
theorem isClosed (hC : IsProperNontrivialCone C) : IsClosed C := hC.1

/-- A proper nontrivial cone is convex. -/
theorem convex (hC : IsProperNontrivialCone C) : Convex ℝ C := hC.2.1

/-- A proper nontrivial cone contains `0`. -/
theorem zero_mem (hC : IsProperNontrivialCone C) : (0 : Y) ∈ C := hC.2.2.1

/-- A proper nontrivial cone is invariant under nonnegative scalar multiplication. -/
theorem smul_mem (hC : IsProperNontrivialCone C) {c : Y} (hc : c ∈ C) {t : ℝ} (ht : 0 ≤ t) :
    t • c ∈ C := hC.2.2.2.1 c hc t ht

/-- A proper nontrivial cone contains a nonzero element. -/
theorem exists_ne_zero (hC : IsProperNontrivialCone C) : ∃ c ∈ C, c ≠ 0 := hC.2.2.2.2.1

/-- A proper nontrivial cone is a proper subset of the ambient space. -/
theorem exists_notMem (hC : IsProperNontrivialCone C) : ∃ y : Y, y ∉ C := hC.2.2.2.2.2

/-- A proper nontrivial cone is nonempty. -/
theorem nonempty (hC : IsProperNontrivialCone C) : C.Nonempty := ⟨0, hC.zero_mem⟩

/-- A proper nontrivial cone is closed under addition. -/
theorem add_mem (hC : IsProperNontrivialCone C) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    x + y ∈ C := by
  have hmid := hC.convex (hC.smul_mem hx (t := 2) (by norm_num))
    (hC.smul_mem hy (t := 2) (by norm_num)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_smul] using hmid

/-- Pointwise sum of a proper nontrivial cone with itself is contained in the cone. -/
theorem add_subset (hC : IsProperNontrivialCone C) : C + C ⊆ C := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact hC.add_mem hx hy

/-- Pointwise sum of a proper nontrivial cone with itself equals the cone. -/
theorem add_self_eq (hC : IsProperNontrivialCone C) : C + C = C :=
  Subset.antisymm hC.add_subset fun x hx ↦ ⟨x, hx, 0, hC.zero_mem, add_zero x⟩

end IsProperNontrivialCone

/-- The standard nonnegative orthant `\mathbb{R}^n_+` in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i : Fin n, 0 ≤ y i}

/-- Definitional equation for `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ y i} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ y i := Iff.rfl

/-- The nonnegative orthant `\mathbb{R}^n_+` is closed for every `n : ℕ`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have h : nonnegOrthant n = ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y i} := by
    ext y; simp [nonnegOrthant]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- The nonnegative orthant `\mathbb{R}^n_+` is convex for every `n : ℕ`. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) :=
  fun x hx y hy a b ha hb _ i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The nonnegative orthant `\mathbb{R}^n_+` is pointed: `y ∈ \mathbb{R}^n_+` and
`-y ∈ \mathbb{R}^n_+` imply `y = 0`. -/
theorem isPointed_nonnegOrthant {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ nonnegOrthant n) (hny : -y ∈ nonnegOrthant n) : y = 0 := by
  ext i; have h1 := hy i; have h2 := hny i
  simp only [PiLp.neg_apply, PiLp.zero_apply] at h2 ⊢; linarith

/-- The nonnegative orthant `\mathbb{R}^n_+` satisfies `IsPointedCone` for every `n : ℕ`. -/
theorem isPointedCone_nonnegOrthant (n : ℕ) : IsPointedCone (nonnegOrthant n) :=
  fun _ hy hny ↦ isPointed_nonnegOrthant hy hny

/-- Whenever `1 ≤ n` (`[NeZero n]`), the nonnegative orthant `\mathbb{R}^n_+` is a proper
nontrivial closed convex cone in `EuclideanSpace ℝ (Fin n)`. -/
theorem isProperNontrivialCone_nonnegOrthant (n : ℕ) [NeZero n] :
    IsProperNontrivialCone (nonnegOrthant n) := by
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨isClosed_nonnegOrthant n, convex_nonnegOrthant n, fun _ ↦ by simp,
    fun c hc t ht i ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg ht (hc i),
    ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num, fun h0 ↦ ?_⟩,
    ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ)), fun hmem ↦ by
      have hi : (0 : ℝ) ≤ -1 := hmem i0; norm_num at hi⟩⟩
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) h0
  simp only [PiLp.zero_apply] at hi; norm_num at hi

end StandingCone

/-! ### 2. Enlargements and Cone Excess Identities -/

section MetricEnlargement

variable {Z : Type*} [PseudoMetricSpace Z]

/-- When `B` is closed, `0 < Metric.hausdorffESemidist A B` if and only if `¬ A ⊆ B`. -/
theorem hausdorffESemidist_pos_iff_not_subset {A B : Set Z} (hB : IsClosed B) :
    0 < Metric.hausdorffESemidist A B ↔ ¬ A ⊆ B := by
  rw [pos_iff_ne_zero, not_iff_not, hB.hausdorffESemidist_eq_zero_iff]

/-- Excess of `Metric.cthickening r S` beyond `S` itself is at most `ENNReal.ofReal r`. -/
theorem hausdorffESemidist_cthickening_self_le (r : ℝ) (S : Set Z) :
    Metric.hausdorffESemidist (Metric.cthickening r S) S ≤ ENNReal.ofReal r :=
  Metric.hausdorffESemidist_le_iff.mpr fun _ hx ↦ hx

/-- Upper bound `hausdorffESemidist (cthickening r S) T ≤ hausdorffESemidist S T + ofReal r`. -/
theorem hausdorffESemidist_cthickening_le (r : ℝ) (S T : Set Z) :
    Metric.hausdorffESemidist (Metric.cthickening r S) T ≤
      Metric.hausdorffESemidist S T + ENNReal.ofReal r := by
  calc
    Metric.hausdorffESemidist (Metric.cthickening r S) T
      ≤ Metric.hausdorffESemidist (Metric.cthickening r S) S + Metric.hausdorffESemidist S T :=
        Metric.hausdorffESemidist_triangle _ S _
    _ ≤ ENNReal.ofReal r + Metric.hausdorffESemidist S T :=
        add_le_add (hausdorffESemidist_cthickening_self_le r S) le_rfl
    _ = Metric.hausdorffESemidist S T + ENNReal.ofReal r := add_comm _ _

/-- On a pseudometric space, for nonempty `S` and `0 ≤ r`, membership in `Metric.cthickening r S`
is equivalent to `Metric.infDist x S ≤ r`. -/
theorem mem_cthickening_iff_infDist_le {S : Set Z} (hS : S.Nonempty) {r : ℝ} (hr : 0 ≤ r) {x : Z} :
    x ∈ Metric.cthickening r S ↔ Metric.infDist x S ≤ r := by
  rw [Metric.mem_cthickening_iff, Metric.infDist]
  have htop : Metric.infEDist x S ≠ ⊤ := Metric.infEDist_ne_top hS
  rw [← ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

end MetricEnlargement

section NormedConeExcess

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Enlargement inclusion `\mathrm{B}[S + C; r] \subseteq \mathrm{B}[S; t] + C` for every
`t > r ≥ 0` in a normed additive group. -/
theorem cthickening_add_cone_subset {S C : Set Y} {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    Metric.cthickening r (S + C) ⊆ Metric.cthickening t S + C := by
  intro y hy
  have ht0 : 0 < t := lt_of_le_of_lt hr hrt
  have hlt : Metric.infEDist y (S + C) < ENNReal.ofReal t :=
    lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hrt)
  obtain ⟨_, ⟨s, hs, c, hc, rfl⟩, hyz⟩ := Metric.infEDist_lt_iff.mp hlt
  refine ⟨y - c, ?_, c, hc, sub_add_cancel y c⟩
  refine Metric.mem_cthickening_of_edist_le (y - c) s t S hs ?_
  have heq : edist (y - c) s = edist y (s + c) := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]; congr 2; abel
  exact heq ▸ hyz.le

/-- If `0 ∈ C` and `C + C ⊆ C`, then `\mathrm{exc}(S + C; C) = \mathrm{exc}(S; C)` for every
subset `S ⊆ Y`. -/
theorem hausdorffESemidist_add_cone_eq {C : Set Y} (h0 : (0 : Y) ∈ C) (hadd : C + C ⊆ C)
    (S : Set Y) : Metric.hausdorffESemidist (S + C) C = Metric.hausdorffESemidist S C := by
  refine le_antisymm ?_ ?_
  · rw [Metric.hausdorffESemidist_le_iff]
    rintro _ ⟨s, hs, c, hc, rfl⟩
    refine le_trans ?_ (Metric.infEDist_le_hausdorffESemidist hs)
    rw [Metric.le_infEDist]
    intro c' hc'
    have hcc' : c + c' ∈ C := hadd ⟨c, hc, c', hc', rfl⟩
    calc
      Metric.infEDist (s + c) C ≤ edist (s + c) (c + c') := Metric.infEDist_le_edist_of_mem hcc'
      _ = edist s c' := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]; congr 2; abel
  · exact Metric.hausdorffESemidist_mono_left fun s hs ↦ ⟨s, hs, 0, h0, add_zero s⟩

/-- Excess beyond `C` is finite whenever the set difference `S \ C` is bounded and `C` is
nonempty. -/
theorem hausdorffESemidist_ne_top_of_isBounded_diff {S C : Set Y} (hC : C.Nonempty)
    (hbdd : IsBounded (S \ C)) : Metric.hausdorffESemidist S C ≠ ⊤ := by
  rcases hC with ⟨c₀, hc₀⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hle : Metric.hausdorffESemidist S C ≤ ENNReal.ofReal (max 0 (M + ‖c₀‖)) := by
    rw [Metric.hausdorffESemidist_le_iff]
    intro s hs
    by_cases hsC : s ∈ C
    · simp [Metric.infEDist_zero_of_mem hsC]
    · have hs_norm : ‖s‖ ≤ M := hM s ⟨hs, hsC⟩
      calc
        Metric.infEDist s C ≤ edist s c₀ := Metric.infEDist_le_edist_of_mem hc₀
        _ = ENNReal.ofReal ‖s - c₀‖ := by rw [edist_dist, dist_eq_norm]
        _ ≤ ENNReal.ofReal (max 0 (M + ‖c₀‖)) :=
          ENNReal.ofReal_le_ofReal
            (((norm_sub_le s c₀).trans (add_le_add hs_norm le_rfl)).trans (le_max_right _ _))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

variable [NormedSpace ℝ Y]

/-- Specialization of cone-addition excess invariance to `IsProperNontrivialCone`. -/
theorem IsProperNontrivialCone.hausdorffESemidist_add_eq {C : Set Y}
    (hC : IsProperNontrivialCone C) (S : Set Y) :
    Metric.hausdorffESemidist (S + C) C = Metric.hausdorffESemidist S C :=
  hausdorffESemidist_add_cone_eq hC.zero_mem hC.add_subset S

/-- Key geometric separation lemma for a nonempty convex cone `C` in a real normed space:
for any `s ∉ closure C` and `r ≥ 0`, separating `Metric.ball s (Metric.infDist s C)` from `C`
via Hahn-Banach produces directions in `Metric.closedBall s r` moving radially away from `C`,
yielding `infEDist s C + ofReal r ≤ hausdorffESemidist (closedBall s r) C`. -/
private theorem le_hausdorffESemidist_closedBall_cone_of_notMem_closure {C : Set Y}
    (hC_conv : Convex ℝ C) (h0 : (0 : Y) ∈ C) (hsmul : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C)
    {s : Y} (hs : s ∉ closure C) {r : ℝ} (hr : 0 ≤ r) :
    Metric.infEDist s C + ENNReal.ofReal r ≤
      Metric.hausdorffESemidist (Metric.closedBall s r) C := by
  have hC_ne : C.Nonempty := ⟨0, h0⟩
  have hd_pos : 0 < Metric.infDist s C :=
    (Metric.infDist_pos_iff_notMem_closure (x := s) hC_ne).mp hs
  set d := Metric.infDist s C
  have hdisj : Disjoint (Metric.ball s d) C := Metric.disjoint_ball_infDist
  obtain ⟨f, α, hf_ball, hf_C⟩ :=
    geometric_hahn_banach_open (convex_ball s d) Metric.isOpen_ball hC_conv hdisj
  set g : StrongDual ℝ Y := -f
  have hg_C_le : ∀ c ∈ C, g c ≤ -α := fun c hc ↦ neg_le_neg (hf_C c hc)
  have hg_ball_lt : ∀ z ∈ Metric.ball s d, -α < g z := fun z hz ↦ neg_lt_neg (hf_ball z hz)
  have hα_nonneg : 0 ≤ -α := by simpa using hg_C_le 0 h0
  have hg_C_nonpos : ∀ c ∈ C, g c ≤ 0 := by
    intro c hc; by_contra! hpos
    have hle := hg_C_le _ (hsmul c hc ((-α + 1) / g c) (div_nonneg (by linarith) hpos.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hle; linarith
  have hgs_pos : 0 < g s := lt_of_le_of_lt hα_nonneg (hg_ball_lt s (Metric.mem_ball_self hd_pos))
  have hg_norm_pos : 0 < ‖g‖ := by
    by_contra! hle
    have hg0 : g = 0 :=
      (ContinuousLinearMap.opNorm_zero_iff g).mp (le_antisymm hle (norm_nonneg g))
    simp [hg0] at hgs_pos
  have hnorm_le : ‖g‖ ≤ g s / d := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hgs_pos.le hd_pos.le)
      fun u hu ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_ball_one : ∀ w : Y, ‖w‖ < 1 → g w ≤ g s / d := by
      intro w hw
      have hmem : s - d • w ∈ Metric.ball s d := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hd_pos.le]
        exact mul_lt_of_lt_one_right hd_pos hw
      have hlt := hg_ball_lt _ hmem
      rw [map_sub, map_smul, smul_eq_mul] at hlt
      exact (le_div_iff₀' hd_pos).mpr (by linarith)
    set η : ℝ := 1 / (1 + d * ε / g s)
    have hη_pos : 0 < η := div_pos one_pos (by positivity)
    have hη_lt : η < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [div_pos (mul_pos hd_pos hε) hgs_pos])
    have hu1 := h_ball_one (η • u)
      (by rw [norm_smul, Real.norm_of_nonneg hη_pos.le, hu, mul_one]; exact hη_lt)
    have hu2 := h_ball_one (-(η • u))
      (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, hu, mul_one]; exact hη_lt)
    rw [map_smul, smul_eq_mul, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hu1
    rw [map_neg, map_smul, smul_eq_mul, one_div_mul_eq_div, ← neg_div,
      div_le_iff₀ (by positivity)] at hu2
    have hprod : g s / d * (1 + d * ε / g s) = g s / d + ε := by
      field_simp [hd_pos.ne', hgs_pos.ne']
    rw [hprod] at hu1 hu2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hu1⟩
  have hd_mul_le : d * ‖g‖ ≤ g s := (le_div_iff₀' hd_pos).mp hnorm_le
  set h : StrongDual ℝ Y := ‖g‖⁻¹ • g
  have hh_norm : ‖h‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_norm_pos.le),
      inv_mul_cancel₀ hg_norm_pos.ne']
  have hh_C : ∀ c ∈ C, h c ≤ 0 := fun c hc ↦ by
    simp only [h, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hg_norm_pos.le) (hg_C_nonpos c hc)
  have hh_s : d ≤ h s := by
    simp only [h, smul_apply, smul_eq_mul]
    exact (le_inv_mul_iff₀ hg_norm_pos).mpr (by simpa [mul_comm] using hd_mul_le)
  have hinf_eq : ENNReal.ofReal d = Metric.infEDist s C :=
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hC_ne)
  rw [← hinf_eq, ← ENNReal.ofReal_add hd_pos.le hr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [hinf_eq]
  suffices hreal : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (d + r - ε) ≤ Metric.hausdorffESemidist (Metric.closedBall s r) C by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hε_lt : (ε : ℝ) < d + r
    · have hsub : ENNReal.ofReal (d + r) - ε ≤ ENNReal.ofReal (d + r - ε) := by
        rw [ENNReal.ofReal_sub _ (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
      exact tsub_le_iff_right.mp (hsub.trans (hreal ε hε))
    · push Not at hε_lt
      calc
        ENNReal.ofReal (d + r) ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hε_lt
        _ = ε := ENNReal.ofReal_coe_nnreal
        _ ≤ Metric.hausdorffESemidist (Metric.closedBall s r) C + ε := le_add_self
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / r)
  have h1δ_lt : 1 - δ < ‖h‖ := by
    have : 0 < δ := lt_min (by norm_num) (div_pos hε hr_pos)
    rw [hh_norm]; linarith
  obtain ⟨w, hw_norm, hw_val⟩ := h.exists_lt_apply_of_lt_opNorm h1δ_lt
  set u : Y := if 0 ≤ h w then w else -w
  have hu_norm : ‖u‖ ≤ 1 := by by_cases hsign : 0 ≤ h w <;> simp [u, hsign, hw_norm.le]
  have hu_val : 1 - δ < h u := by
    by_cases hsign : 0 ≤ h w
    · simp only [u, ite_eq_left_iff.mpr fun hnot ↦ absurd hsign hnot]
      rwa [Real.norm_eq_abs, abs_of_nonneg hsign] at hw_val
    · simp only [u, ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hsign, map_neg]
      push Not at hsign
      rwa [Real.norm_eq_abs, abs_of_neg hsign] at hw_val
  set z : Y := s + r • u
  have hz_mem : z ∈ Metric.closedBall s r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr_pos.le]
    exact mul_le_of_le_one_right hr_pos.le hu_norm
  have hz_dist : d + r - ε ≤ Metric.infDist z C := by
    rw [Metric.le_infDist hC_ne]
    intro c hc
    have h_diff : d + r * (1 - δ) ≤ h (z - c) := by
      simp only [z, map_sub, map_add, map_smul, smul_eq_mul]
      nlinarith [hh_C c hc]
    have h_norm_ge : h (z - c) ≤ dist z c := by
      rw [dist_eq_norm]
      calc
        h (z - c) ≤ |h (z - c)| := le_abs_self _
        _ = ‖h (z - c)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖h‖ * ‖z - c‖ := h.le_opNorm (z - c)
        _ = ‖z - c‖ := by rw [hh_norm, one_mul]
    have hδr : r * δ ≤ ε := (le_div_iff₀' hr_pos).mp (min_le_right _ _)
    linarith
  calc
    ENNReal.ofReal (d + r - ε) ≤ ENNReal.ofReal (Metric.infDist z C) :=
      ENNReal.ofReal_le_ofReal hz_dist
    _ = Metric.infEDist z C := ENNReal.ofReal_toReal (Metric.infEDist_ne_top hC_ne)
    _ ≤ Metric.hausdorffESemidist (Metric.closedBall s r) C :=
      Metric.infEDist_le_hausdorffESemidist hz_mem

/-- Exact radial growth of excess under closed enlargements beyond a nonempty convex cone `C`:
if `0 ∈ C`, `C` is convex and conic, `0 ≤ r`, and `0 < Metric.hausdorffESemidist S C`, then
`\mathrm{exc}(\mathrm{B}[S; r]; C) = \mathrm{exc}(S; C) + r`. -/
theorem hausdorffESemidist_cthickening_cone_eq {C : Set Y} (hC_conv : Convex ℝ C)
    (h0 : (0 : Y) ∈ C) (hsmul : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) {S : Set Y} {r : ℝ}
    (hr : 0 ≤ r) (hpos : 0 < Metric.hausdorffESemidist S C) :
    Metric.hausdorffESemidist (Metric.cthickening r S) C =
      Metric.hausdorffESemidist S C + ENNReal.ofReal r := by
  refine le_antisymm (hausdorffESemidist_cthickening_le r S C) ?_
  obtain ⟨s₁, hs₁S, hs₁_pos⟩ := Metric.lt_hausdorffESemidist_iff.mp hpos
  have hS_ne : S.Nonempty := ⟨s₁, hs₁S⟩
  have hs₁_notMem : s₁ ∉ closure C := Metric.infEDist_pos_iff_notMem_closure.mp hs₁_pos
  have h_base : ENNReal.ofReal r ≤ Metric.hausdorffESemidist (Metric.cthickening r S) C := by
    calc
      ENNReal.ofReal r ≤ Metric.infEDist s₁ C + ENNReal.ofReal r := le_add_self
      _ ≤ Metric.hausdorffESemidist (Metric.closedBall s₁ r) C :=
        le_hausdorffESemidist_closedBall_cone_of_notMem_closure hC_conv h0 hsmul hs₁_notMem hr
      _ ≤ Metric.hausdorffESemidist (Metric.cthickening r S) C := by
        refine Metric.hausdorffESemidist_mono_left ?_
        rw [← Metric.cthickening_singleton s₁ hr]
        exact Metric.cthickening_subset_of_subset r (singleton_subset_iff.mpr hs₁S)
  rw [Metric.hausdorffESemidist_eq_biSup S C, ENNReal.biSup_add hS_ne]
  refine iSup₂_le fun s hs ↦ ?_
  by_cases hsC : s ∈ closure C
  · rw [Metric.mem_closure_iff_infEDist_zero.mp hsC, zero_add]
    exact h_base
  · calc
      Metric.infEDist s C + ENNReal.ofReal r
        ≤ Metric.hausdorffESemidist (Metric.closedBall s r) C :=
          le_hausdorffESemidist_closedBall_cone_of_notMem_closure hC_conv h0 hsmul hsC hr
      _ ≤ Metric.hausdorffESemidist (Metric.cthickening r S) C := by
          refine Metric.hausdorffESemidist_mono_left ?_
          rw [← Metric.cthickening_singleton s hr]
          exact Metric.cthickening_subset_of_subset r (singleton_subset_iff.mpr hs)

/-- Specialization of radial excess growth to `IsProperNontrivialCone`. -/
theorem IsProperNontrivialCone.hausdorffESemidist_cthickening_eq {C : Set Y}
    (hC : IsProperNontrivialCone C) {S : Set Y} {r : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < Metric.hausdorffESemidist S C) :
    Metric.hausdorffESemidist (Metric.cthickening r S) C =
      Metric.hausdorffESemidist S C + ENNReal.ofReal r :=
  hausdorffESemidist_cthickening_cone_eq hC.convex hC.zero_mem
    (fun _ hc _ ht ↦ hC.smul_mem hc ht) hr hpos

end NormedConeExcess

/-! ### 3. Caristi-Type Condition and Variational Error Bound -/

section Caristi

variable {X : Type*} [MetricSpace X]

/-- A function `φ : X → ℝ≥0∞` satisfies the *Caristi-type condition* with constant `κ > 0` if for
every `x` with `0 < φ x` there exists `x' ≠ x` such that
`φ x' + ENNReal.ofReal (κ * dist x x') ≤ φ x`. -/
def IsCaristiWith (κ : ℝ) (φ : X → ℝ≥0∞) : Prop :=
  0 < κ ∧ ∀ x : X, 0 < φ x → ∃ x' : X, x' ≠ x ∧ φ x' + ENNReal.ofReal (κ * dist x x') ≤ φ x

/-- Definitional equation for `IsCaristiWith`. -/
theorem isCaristiWith_def (κ : ℝ) (φ : X → ℝ≥0∞) :
    IsCaristiWith κ φ =
      (0 < κ ∧ ∀ x : X, 0 < φ x →
        ∃ x' : X, x' ≠ x ∧ φ x' + ENNReal.ofReal (κ * dist x x') ≤ φ x) :=
  rfl

/-- Unfolding equivalence for `IsCaristiWith`. -/
@[simp, grind =]
theorem isCaristiWith_iff {κ : ℝ} {φ : X → ℝ≥0∞} :
    IsCaristiWith κ φ ↔
      0 < κ ∧ ∀ x : X, 0 < φ x →
        ∃ x' : X, x' ≠ x ∧ φ x' + ENNReal.ofReal (κ * dist x x') ≤ φ x :=
  Iff.rfl

/-- A function `φ : X → ℝ≥0∞` satisfies a *Caristi-type condition* if it satisfies
`IsCaristiWith κ φ` for some `κ > 0`. -/
def IsCaristi (φ : X → ℝ≥0∞) : Prop :=
  ∃ κ : ℝ, IsCaristiWith κ φ

/-- Definitional equation for `IsCaristi`. -/
theorem isCaristi_def (φ : X → ℝ≥0∞) :
    IsCaristi φ = ∃ κ : ℝ, IsCaristiWith κ φ :=
  rfl

/-- Unfolding equivalence for `IsCaristi`. -/
@[simp, grind =]
theorem isCaristi_iff {φ : X → ℝ≥0∞} :
    IsCaristi φ ↔ ∃ κ : ℝ, IsCaristiWith κ φ :=
  Iff.rfl

/-- Zero-attainment and distance bound from a Caristi decrease step on the finite domain
`{x | 0 < φ x ∧ φ x ≠ ⊤}`: on a complete metric space `X`, if `φ : X → ℝ≥0∞` is lower
semicontinuous with nonempty effective domain (`∃ x, φ x ≠ ⊤`), `0 < κ`, and every finite positive
point admits a strict Caristi decrease step, then for every `x₀ : X` there exists `x_κ : X` with
`φ x_κ = 0` and `edist x_κ x₀ ≤ φ x₀ / ENNReal.ofReal κ`. -/
theorem exists_eq_zero_and_edist_le_of_forall_lt_top [CompleteSpace X]
    {φ : X → ℝ≥0∞} {κ : ℝ} (hφ : LowerSemicontinuous φ) (hdom : ∃ x, φ x ≠ ⊤)
    (hκ : 0 < κ)
    (hstep : ∀ x : X, 0 < φ x → φ x ≠ ⊤ →
      ∃ x' : X, x' ≠ x ∧ φ x' + ENNReal.ofReal (κ * dist x x') ≤ φ x)
    (x₀ : X) :
    ∃ x_κ : X, φ x_κ = 0 ∧ edist x_κ x₀ ≤ φ x₀ / ENNReal.ofReal κ := by
  have h_fin : ∀ a : X, φ a ≠ ⊤ →
      ∃ y : X, φ y = 0 ∧ edist y a ≤ φ a / ENNReal.ofReal κ := by
    intro a ha_top
    let D : Set X := {z | φ z ≤ φ a}
    have hD_closed : IsClosed D := hφ.isClosed_preimage (φ a)
    have : CompleteSpace D := hD_closed.completeSpace_coe
    let ψ : D → ℝ := fun z ↦ (φ z.1).toReal
    have hψ_lsc : LowerSemicontinuous ψ := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro r
      by_cases hr : r < 0
      · convert isClosed_empty (X := D)
        ext z
        simp only [ψ, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact not_le.mpr (lt_of_lt_of_le hr ENNReal.toReal_nonneg)
      · push Not at hr
        have h_eq : ψ ⁻¹' Iic r = ((↑) : D → X) ⁻¹' (φ ⁻¹' Iic (ENNReal.ofReal r)) := by
          ext z
          have hz_top : φ z.1 ≠ ⊤ := ne_top_of_le_ne_top ha_top z.2
          simp only [ψ, mem_preimage, mem_Iic]
          rw [← ENNReal.toReal_le_toReal hz_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]
        rw [h_eq]
        exact (hφ.isClosed_preimage (ENNReal.ofReal r)).preimage continuous_subtype_val
    have hψ_bdd : BddBelow (range ψ) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, rfl⟩
      exact ENNReal.toReal_nonneg
    let aD : D := ⟨a, le_refl (φ a)⟩
    obtain ⟨yD, hy_le, hy_min⟩ :=
      hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hψ_bdd hκ aD
    have hy_zero : φ yD.1 = 0 := by
      by_contra hy_ne
      have hy_pos : 0 < φ yD.1 := pos_iff_ne_zero.mpr hy_ne
      have hy_top : φ yD.1 ≠ ⊤ := ne_top_of_le_ne_top ha_top yD.2
      obtain ⟨x', hx'_ne, hx'_le⟩ := hstep yD.1 hy_pos hy_top
      have hx'D_mem : x' ∈ D := (le_self_add.trans hx'_le).trans yD.2
      let x'D : D := ⟨x', hx'D_mem⟩
      have hx'D_ne : x'D ≠ yD := fun heq ↦ hx'_ne (congrArg Subtype.val heq)
      have hstrict := hy_min x'D hx'D_ne
      have hx'_top : φ x' ≠ ⊤ := ne_top_of_le_ne_top ha_top hx'D_mem
      have hd_nonneg : 0 ≤ κ * dist yD.1 x' := mul_nonneg hκ.le dist_nonneg
      have hreal_le : (φ x').toReal + κ * dist x' yD.1 ≤ (φ yD.1).toReal := by
        have h1 := (ENNReal.toReal_le_toReal
          (ENNReal.add_ne_top.mpr ⟨hx'_top, ENNReal.ofReal_ne_top⟩) hy_top).mpr hx'_le
        rw [ENNReal.toReal_add hx'_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd_nonneg,
          dist_comm] at h1
        exact h1
      change (φ yD.1).toReal < (φ x').toReal + κ * dist x' yD.1 at hstrict
      linarith
    refine ⟨yD.1, hy_zero, ?_⟩
    have hy_psi : ψ yD = 0 := by simp [ψ, hy_zero]
    rw [hy_psi, zero_add] at hy_le
    change κ * dist yD.1 a ≤ (φ a).toReal at hy_le
    have hdist_le : dist yD.1 a ≤ (φ a).toReal / κ := (le_div_iff₀' hκ).mpr hy_le
    rw [edist_dist]
    calc
      ENNReal.ofReal (dist yD.1 a) ≤ ENNReal.ofReal ((φ a).toReal / κ) :=
        ENNReal.ofReal_le_ofReal hdist_le
      _ = ENNReal.ofReal (φ a).toReal / ENNReal.ofReal κ := ENNReal.ofReal_div_of_pos hκ
      _ = φ a / ENNReal.ofReal κ := by rw [ENNReal.ofReal_toReal ha_top]
  by_cases hx₀ : φ x₀ = ⊤
  · obtain ⟨x₁, hx₁⟩ := hdom
    obtain ⟨y, hy0, _⟩ := h_fin x₁ hx₁
    refine ⟨y, hy0, ?_⟩
    rw [hx₀, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  · exact h_fin x₀ hx₀

/-- Zero-attainment and distance bound under `IsCaristiWith`: on a complete metric space `X`, if
`φ : X → ℝ≥0∞` is lower semicontinuous with nonempty effective domain (`∃ x, φ x ≠ ⊤`) and
satisfies `IsCaristiWith κ φ`, then for every `x₀ : X` there exists `x_κ : X` with `φ x_κ = 0`
and `edist x_κ x₀ ≤ φ x₀ / ENNReal.ofReal κ`. -/
theorem exists_eq_zero_and_edist_le_of_isCaristiWith [CompleteSpace X]
    {φ : X → ℝ≥0∞} {κ : ℝ} (hφ : LowerSemicontinuous φ) (hdom : ∃ x, φ x ≠ ⊤)
    (hcar : IsCaristiWith κ φ) (x₀ : X) :
    ∃ x_κ : X, φ x_κ = 0 ∧ edist x_κ x₀ ≤ φ x₀ / ENNReal.ofReal κ :=
  exists_eq_zero_and_edist_le_of_forall_lt_top hφ hdom hcar.1 (fun x hx _ ↦ hcar.2 x hx) x₀

/-- Real-distance counterpart of `exists_eq_zero_and_edist_le_of_isCaristiWith` when
`φ x₀ ≠ ⊤`. -/
theorem exists_eq_zero_and_dist_le_of_isCaristiWith [CompleteSpace X]
    {φ : X → ℝ≥0∞} {κ : ℝ} (hφ : LowerSemicontinuous φ) (hcar : IsCaristiWith κ φ)
    {x₀ : X} (hx₀ : φ x₀ ≠ ⊤) :
    ∃ x_κ : X, φ x_κ = 0 ∧ dist x_κ x₀ ≤ (φ x₀).toReal / κ := by
  obtain ⟨x_κ, hx_zero, hx_edist⟩ :=
    exists_eq_zero_and_edist_le_of_isCaristiWith hφ ⟨x₀, hx₀⟩ hcar x₀
  refine ⟨x_κ, hx_zero, ?_⟩
  have hκ : 0 < κ := hcar.1
  rw [edist_dist, ← ENNReal.ofReal_toReal hx₀, ← ENNReal.ofReal_div_of_pos hκ] at hx_edist
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg ENNReal.toReal_nonneg hκ.le)).mp hx_edist

/-- Error bound to the zero sublevel set `{x | φ x = 0}` under a finite-domain Caristi decrease
step. -/
theorem infEDist_sublevel_zero_le_of_forall_lt_top [CompleteSpace X]
    {φ : X → ℝ≥0∞} {κ : ℝ} (hφ : LowerSemicontinuous φ) (hdom : ∃ x, φ x ≠ ⊤)
    (hκ : 0 < κ)
    (hstep : ∀ x : X, 0 < φ x → φ x ≠ ⊤ →
      ∃ x' : X, x' ≠ x ∧ φ x' + ENNReal.ofReal (κ * dist x x') ≤ φ x)
    (x₀ : X) :
    Metric.infEDist x₀ {x | φ x = 0} ≤ φ x₀ / ENNReal.ofReal κ := by
  obtain ⟨x_κ, hx_zero, hx_edist⟩ :=
    exists_eq_zero_and_edist_le_of_forall_lt_top hφ hdom hκ hstep x₀
  calc
    Metric.infEDist x₀ {x | φ x = 0} ≤ edist x₀ x_κ := Metric.infEDist_le_edist_of_mem hx_zero
    _ = edist x_κ x₀ := edist_comm x₀ x_κ
    _ ≤ φ x₀ / ENNReal.ofReal κ := hx_edist

/-- Error bound to the zero sublevel set `{x | φ x = 0}` under `IsCaristiWith`. -/
theorem infEDist_sublevel_zero_le_of_isCaristiWith [CompleteSpace X]
    {φ : X → ℝ≥0∞} {κ : ℝ} (hφ : LowerSemicontinuous φ) (hdom : ∃ x, φ x ≠ ⊤)
    (hcar : IsCaristiWith κ φ) (x₀ : X) :
    Metric.infEDist x₀ {x | φ x = 0} ≤ φ x₀ / ENNReal.ofReal κ :=
  infEDist_sublevel_zero_le_of_forall_lt_top hφ hdom hcar.1 (fun x hx _ ↦ hcar.2 x hx) x₀

/-- Error bound written with the nonpositive sublevel set `{x | φ x ≤ 0}` in `ℝ≥0∞`. -/
theorem infEDist_sublevel_nonpos_le_of_isCaristiWith [CompleteSpace X]
    {φ : X → ℝ≥0∞} {κ : ℝ} (hφ : LowerSemicontinuous φ) (hdom : ∃ x, φ x ≠ ⊤)
    (hcar : IsCaristiWith κ φ) (x₀ : X) :
    Metric.infEDist x₀ {x | φ x ≤ 0} ≤ φ x₀ / ENNReal.ofReal κ := by
  have heq : {x : X | φ x ≤ 0} = {x : X | φ x = 0} := by
    ext x
    simp
  rw [heq]
  exact infEDist_sublevel_zero_le_of_isCaristiWith hφ hdom hcar x₀

end Caristi

/-! ### 4. Semicontinuity and Lipschitz Properties of Excess and Distance -/

section SemicontinuityAndLipschitz

/-- A set-valued mapping `G : P → Set Y` from a topological space `P` into a space `Y` with an
addition and extended pseudometric is *Hausdorff `C`-upper semicontinuous* at `p₀ : P` if for every
`ε > 0`, `G p` is eventually contained in the closed `ε`-enlargement
`Metric.cthickening ε (G p₀ + C)` around `p₀`. -/
def IsHausdorffConeUpperSemicontinuousAt {P Y : Type*} [TopologicalSpace P]
    [PseudoEMetricSpace Y] [Add Y] (C : Set Y) (G : P → Set Y) (p₀ : P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, G p ⊆ Metric.cthickening ε (G p₀ + C)

/-- Definitional equation for `IsHausdorffConeUpperSemicontinuousAt`. -/
theorem isHausdorffConeUpperSemicontinuousAt_def {P Y : Type*} [TopologicalSpace P]
    [PseudoEMetricSpace Y] [Add Y] (C : Set Y) (G : P → Set Y) (p₀ : P) :
    IsHausdorffConeUpperSemicontinuousAt C G p₀ =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, G p ⊆ Metric.cthickening ε (G p₀ + C)) :=
  rfl

/-- Unfolding equivalence for `IsHausdorffConeUpperSemicontinuousAt`. -/
@[simp, grind =]
theorem isHausdorffConeUpperSemicontinuousAt_iff {P Y : Type*} [TopologicalSpace P]
    [PseudoEMetricSpace Y] [Add Y] {C : Set Y} {G : P → Set Y} {p₀ : P} :
    IsHausdorffConeUpperSemicontinuousAt C G p₀ ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, G p ⊆ Metric.cthickening ε (G p₀ + C) :=
  Iff.rfl

/-- Global *Hausdorff `C`-upper semicontinuity* on `P`. -/
def IsHausdorffConeUpperSemicontinuous {P Y : Type*} [TopologicalSpace P]
    [PseudoEMetricSpace Y] [Add Y] (C : Set Y) (G : P → Set Y) : Prop :=
  ∀ p₀ : P, IsHausdorffConeUpperSemicontinuousAt C G p₀

/-- Definitional equation for `IsHausdorffConeUpperSemicontinuous`. -/
theorem isHausdorffConeUpperSemicontinuous_def {P Y : Type*} [TopologicalSpace P]
    [PseudoEMetricSpace Y] [Add Y] (C : Set Y) (G : P → Set Y) :
    IsHausdorffConeUpperSemicontinuous C G =
      ∀ p₀ : P, IsHausdorffConeUpperSemicontinuousAt C G p₀ :=
  rfl

/-- Unfolding equivalence for `IsHausdorffConeUpperSemicontinuous`. -/
@[simp, grind =]
theorem isHausdorffConeUpperSemicontinuous_iff {P Y : Type*} [TopologicalSpace P]
    [PseudoEMetricSpace Y] [Add Y] {C : Set Y} {G : P → Set Y} :
    IsHausdorffConeUpperSemicontinuous C G ↔
      ∀ p₀ : P, IsHausdorffConeUpperSemicontinuousAt C G p₀ :=
  Iff.rfl

/-- A set-valued mapping `G : X → Set Y` is *Hausdorff Lipschitz on `S`* with constant `ℓ ≥ 0` if
`Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂)` for all `x₁, x₂ ∈ S`. -/
def IsSetLipschitzOnWith {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (ℓ : ℝ) (G : X → Set Y) (S : Set X) : Prop :=
  0 ≤ ℓ ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
    Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂)

/-- Definitional equation for `IsSetLipschitzOnWith`. -/
theorem isSetLipschitzOnWith_def {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (ℓ : ℝ) (G : X → Set Y) (S : Set X) :
    IsSetLipschitzOnWith ℓ G S =
      (0 ≤ ℓ ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂)) :=
  rfl

/-- Unfolding equivalence for `IsSetLipschitzOnWith`. -/
@[simp, grind =]
theorem isSetLipschitzOnWith_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {ℓ : ℝ} {G : X → Set Y} {S : Set X} :
    IsSetLipschitzOnWith ℓ G S ↔
      0 ≤ ℓ ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂) :=
  Iff.rfl

/-- Global *Hausdorff Lipschitz continuity* of `G : X → Set Y` with constant `ℓ ≥ 0`. -/
def IsSetLipschitzWith {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (ℓ : ℝ) (G : X → Set Y) : Prop :=
  0 ≤ ℓ ∧ ∀ x₁ x₂ : X,
    Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂)

/-- Definitional equation for `IsSetLipschitzWith`. -/
theorem isSetLipschitzWith_def {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (ℓ : ℝ) (G : X → Set Y) :
    IsSetLipschitzWith ℓ G =
      (0 ≤ ℓ ∧ ∀ x₁ x₂ : X,
        Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂)) :=
  rfl

/-- Unfolding equivalence for `IsSetLipschitzWith`. -/
@[simp, grind =]
theorem isSetLipschitzWith_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {ℓ : ℝ} {G : X → Set Y} :
    IsSetLipschitzWith ℓ G ↔
      0 ≤ ℓ ∧ ∀ x₁ x₂ : X,
        Metric.hausdorffEDist (G x₁) (G x₂) ≤ ENNReal.ofReal (ℓ * dist x₁ x₂) :=
  Iff.rfl

/-- Global set-valued Lipschitz continuity implies set-valued Lipschitz continuity on any subset. -/
theorem IsSetLipschitzWith.isSetLipschitzOnWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {ℓ : ℝ} {G : X → Set Y} (h : IsSetLipschitzWith ℓ G) (S : Set X) :
    IsSetLipschitzOnWith ℓ G S :=
  ⟨h.1, fun x₁ _ x₂ _ ↦ h.2 x₁ x₂⟩

/-- Every Hausdorff Lipschitz multifunction on a pseudometric space is lower hemicontinuous. -/
theorem IsSetLipschitzWith.lowerHemicontinuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ℓ : ℝ} {G : X → Set Y} (hG : IsSetLipschitzWith ℓ G) :
    LowerHemicontinuous G := by
  intro x₀
  change LowerHemicontinuousAt G x₀
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y₀, hy₀G, hy₀U⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU y₀ hy₀U
  let δ : ℝ := r / (ℓ + 1)
  have hδ_pos : 0 < δ := div_pos hr_pos (by linarith [hG.1])
  filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
  have hlt : Metric.hausdorffEDist (G x₀) (G x) < ENNReal.ofReal r := by
    calc
      Metric.hausdorffEDist (G x₀) (G x)
        ≤ ENNReal.ofReal (ℓ * dist x₀ x) := hG.2 x₀ x
      _ < ENNReal.ofReal r := by
        refine (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr ?_
        rw [Metric.mem_ball, dist_comm] at hx
        have h1 : ℓ * dist x₀ x ≤ ℓ * δ := mul_le_mul_of_nonneg_left hx.le hG.1
        have h2 : ℓ * δ < r := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by linarith [hG.1])]
          nlinarith [hG.1]
        exact lt_of_le_of_lt h1 h2
  obtain ⟨y, hyG, hyd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy₀G hlt
  refine ⟨y, hyG, hr_sub ?_⟩
  rw [Metric.mem_ball, dist_comm]
  rw [edist_dist] at hyd
  exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hyd

/-- If `G` is lower hemicontinuous at `p₀`, then `p ↦ Metric.hausdorffESemidist (G p) C` is lower
semicontinuous at `p₀` for any target subset `C` of a pseudometric space. -/
theorem lowerSemicontinuousAt_hausdorffESemidist {P Z : Type*}
    [TopologicalSpace P] [PseudoMetricSpace Z] {G : P → Set Z} {p₀ : P}
    (hG : LowerHemicontinuousAt G p₀) (C : Set Z) :
    LowerSemicontinuousAt (fun p ↦ Metric.hausdorffESemidist (G p) C) p₀ := by
  rw [lowerSemicontinuousAt_iff]
  intro b hb
  obtain ⟨y₀, hy₀G, hy₀_gt⟩ := Metric.lt_hausdorffESemidist_iff.mp hb
  let U : Set Z := {y : Z | b < Metric.infEDist y C}
  have hU_open : IsOpen U := isOpen_lt continuous_const Metric.continuous_infEDist
  filter_upwards [lowerHemicontinuousAt_iff.mp hG U hU_open ⟨y₀, hy₀G, hy₀_gt⟩] with p ⟨y, hyG, hyU⟩
  exact lt_of_lt_of_le hyU (Metric.infEDist_le_hausdorffESemidist hyG)

/-- Global lower semicontinuity of `p ↦ Metric.hausdorffESemidist (G p) C` from global
`LowerHemicontinuous G`. -/
theorem LowerHemicontinuous.lowerSemicontinuous_hausdorffESemidist {P Z : Type*}
    [TopologicalSpace P] [PseudoMetricSpace Z] {G : P → Set Z}
    (hG : LowerHemicontinuous G) (C : Set Z) :
    LowerSemicontinuous (fun p ↦ Metric.hausdorffESemidist (G p) C) :=
  fun p₀ ↦ lowerSemicontinuousAt_hausdorffESemidist (hG p₀) C

/-- If `G : P → Set Y` is Hausdorff `C`-upper semicontinuous at `p₀` and `C` is a proper
nontrivial closed convex cone, then `p ↦ Metric.hausdorffESemidist (G p) C` is upper
semicontinuous at `p₀`. -/
theorem upperSemicontinuousAt_hausdorffESemidist {P Y : Type*}
    [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC : IsProperNontrivialCone C) {G : P → Set Y} {p₀ : P}
    (hG : IsHausdorffConeUpperSemicontinuousAt C G p₀) :
    UpperSemicontinuousAt (fun p ↦ Metric.hausdorffESemidist (G p) C) p₀ := by
  rw [upperSemicontinuousAt_iff]
  intro b hb
  obtain ⟨ε, hε_pos, hε_lt⟩ :
      ∃ ε : ℝ, 0 < ε ∧ Metric.hausdorffESemidist (G p₀) C + ENNReal.ofReal ε < b := by
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hb
    exact ⟨(δ : ℝ), NNReal.coe_pos.mpr hδ_pos, by simpa [ENNReal.ofReal_coe_nnreal] using hδ_lt⟩
  by_cases hsub : G p₀ ⊆ C
  · rw [hC.isClosed.hausdorffESemidist_eq_zero_iff.mpr hsub, zero_add] at hε_lt
    filter_upwards [hG (ε / 2) (half_pos hε_pos)] with p hp
    have hinc : Metric.cthickening (ε / 2) (G p₀ + C) ⊆ Metric.cthickening ε (G p₀) + C :=
      cthickening_add_cone_subset (half_pos hε_pos).le (half_lt_self hε_pos)
    calc
      Metric.hausdorffESemidist (G p) C
        ≤ Metric.hausdorffESemidist (Metric.cthickening (ε / 2) (G p₀ + C)) C :=
          Metric.hausdorffESemidist_mono_left hp
      _ ≤ Metric.hausdorffESemidist (Metric.cthickening ε (G p₀) + C) C :=
          Metric.hausdorffESemidist_mono_left hinc
      _ = Metric.hausdorffESemidist (Metric.cthickening ε (G p₀)) C :=
          hC.hausdorffESemidist_add_eq _
      _ ≤ Metric.hausdorffESemidist (Metric.cthickening ε C) C :=
          Metric.hausdorffESemidist_mono_left (Metric.cthickening_subset_of_subset ε hsub)
      _ ≤ ENNReal.ofReal ε := hausdorffESemidist_cthickening_self_le ε C
      _ < b := hε_lt
  · have hpos : 0 < Metric.hausdorffESemidist (G p₀) C :=
      (hausdorffESemidist_pos_iff_not_subset hC.isClosed).mpr hsub
    have hpos_add : 0 < Metric.hausdorffESemidist (G p₀ + C) C := by
      rwa [hC.hausdorffESemidist_add_eq]
    filter_upwards [hG ε hε_pos] with p hp
    calc
      Metric.hausdorffESemidist (G p) C
        ≤ Metric.hausdorffESemidist (Metric.cthickening ε (G p₀ + C)) C :=
          Metric.hausdorffESemidist_mono_left hp
      _ = Metric.hausdorffESemidist (G p₀ + C) C + ENNReal.ofReal ε :=
          hC.hausdorffESemidist_cthickening_eq hε_pos.le hpos_add
      _ = Metric.hausdorffESemidist (G p₀) C + ENNReal.ofReal ε := by
          rw [hC.hausdorffESemidist_add_eq]
      _ < b := hε_lt

/-- Global upper semicontinuity of `p ↦ Metric.hausdorffESemidist (G p) C` under global Hausdorff
`C`-upper semicontinuity. -/
theorem IsHausdorffConeUpperSemicontinuous.upperSemicontinuous_hausdorffESemidist {P Y : Type*}
    [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC : IsProperNontrivialCone C) {G : P → Set Y}
    (hG : IsHausdorffConeUpperSemicontinuous C G) :
    UpperSemicontinuous (fun p ↦ Metric.hausdorffESemidist (G p) C) :=
  fun p₀ ↦ upperSemicontinuousAt_hausdorffESemidist hC (hG p₀)

/-- Quantitative Lipschitz estimate for `x ↦ Metric.hausdorffESemidist (G x) C` on a subset `S`
under `IsSetLipschitzOnWith ℓ G S`. -/
theorem hausdorffESemidist_le_add_of_isSetLipschitzOnWith {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] {ℓ : ℝ} {G : X → Set Z} {S : Set X}
    (hG : IsSetLipschitzOnWith ℓ G S) (C : Set Z) {x₁ x₂ : X} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    Metric.hausdorffESemidist (G x₁) C ≤
      Metric.hausdorffESemidist (G x₂) C + ENNReal.ofReal (ℓ * dist x₁ x₂) := by
  calc
    Metric.hausdorffESemidist (G x₁) C
      ≤ Metric.hausdorffESemidist (G x₁) (G x₂) + Metric.hausdorffESemidist (G x₂) C :=
        Metric.hausdorffESemidist_triangle _ (G x₂) _
    _ ≤ Metric.hausdorffEDist (G x₁) (G x₂) + Metric.hausdorffESemidist (G x₂) C :=
        add_le_add (Metric.hausdorffESemidist_le_hausdorffEDist _ _) le_rfl
    _ ≤ ENNReal.ofReal (ℓ * dist x₁ x₂) + Metric.hausdorffESemidist (G x₂) C :=
        add_le_add (hG.2 x₁ hx₁ x₂ hx₂) le_rfl
    _ = Metric.hausdorffESemidist (G x₂) C + ENNReal.ofReal (ℓ * dist x₁ x₂) := add_comm _ _

/-- Global quantitative Lipschitz estimate for `x ↦ Metric.hausdorffESemidist (G x) C` under
`IsSetLipschitzWith`. -/
theorem hausdorffESemidist_le_add_of_isSetLipschitzWith {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] {ℓ : ℝ} {G : X → Set Z}
    (hG : IsSetLipschitzWith ℓ G) (C : Set Z) (x₁ x₂ : X) :
    Metric.hausdorffESemidist (G x₁) C ≤
      Metric.hausdorffESemidist (G x₂) C + ENNReal.ofReal (ℓ * dist x₁ x₂) :=
  hausdorffESemidist_le_add_of_isSetLipschitzOnWith
    (hG.isSetLipschitzOnWith univ) C (mem_univ x₁) (mem_univ x₂)

/-- Real-valued Lipschitz estimate on `x ↦ (Metric.hausdorffESemidist (G x) C).toReal` on `S` when
values have finite excess beyond `C`. -/
theorem dist_toReal_hausdorffESemidist_le_of_isSetLipschitzOnWith {X Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Z] {ℓ : ℝ} {G : X → Set Z} {S : Set X}
    (hG : IsSetLipschitzOnWith ℓ G S) (C : Set Z)
    (hfin : ∀ x ∈ S, Metric.hausdorffESemidist (G x) C ≠ ⊤) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    dist (Metric.hausdorffESemidist (G x₁) C).toReal
      (Metric.hausdorffESemidist (G x₂) C).toReal ≤ ℓ * dist x₁ x₂ := by
  have h12 : (Metric.hausdorffESemidist (G x₁) C).toReal ≤
      (Metric.hausdorffESemidist (G x₂) C).toReal + ℓ * dist x₁ x₂ := by
    have hle := hausdorffESemidist_le_add_of_isSetLipschitzOnWith hG C hx₁ hx₂
    have h := ENNReal.toReal_le_add hle (hfin x₂ hx₂) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (mul_nonneg hG.1 dist_nonneg)] at h
  have h21 : (Metric.hausdorffESemidist (G x₂) C).toReal ≤
      (Metric.hausdorffESemidist (G x₁) C).toReal + ℓ * dist x₁ x₂ := by
    have hle := hausdorffESemidist_le_add_of_isSetLipschitzOnWith hG C hx₂ hx₁
    have h := ENNReal.toReal_le_add hle (hfin x₁ hx₁) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (mul_nonneg hG.1 dist_nonneg), dist_comm] at h
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith

/-- Global real-valued Lipschitz estimate on `x ↦ (Metric.hausdorffESemidist (G x) C).toReal` under
`IsSetLipschitzWith` when values have finite excess beyond `C`. -/
theorem dist_toReal_hausdorffESemidist_le_of_isSetLipschitzWith {X Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Z] {ℓ : ℝ} {G : X → Set Z}
    (hG : IsSetLipschitzWith ℓ G) (C : Set Z)
    (hfin : ∀ x : X, Metric.hausdorffESemidist (G x) C ≠ ⊤) (x₁ x₂ : X) :
    dist (Metric.hausdorffESemidist (G x₁) C).toReal
      (Metric.hausdorffESemidist (G x₂) C).toReal ≤ ℓ * dist x₁ x₂ :=
  dist_toReal_hausdorffESemidist_le_of_isSetLipschitzOnWith (hG.isSetLipschitzOnWith univ) C
    (fun x _ ↦ hfin x) (mem_univ x₁) (mem_univ x₂)

/-- If `R : P → Set X` is lower hemicontinuous at `p₀`, then `p ↦ Metric.infEDist x (R p)` is upper
semicontinuous at `p₀` for every `x : X`. -/
theorem upperSemicontinuousAt_infEDist_of_lowerHemicontinuousAt {P X : Type*}
    [TopologicalSpace P] [PseudoEMetricSpace X] {R : P → Set X} {p₀ : P}
    (hR : LowerHemicontinuousAt R p₀) (x : X) :
    UpperSemicontinuousAt (fun p ↦ Metric.infEDist x (R p)) p₀ := by
  rw [upperSemicontinuousAt_iff]
  intro b hb
  obtain ⟨y₀, hy₀R, hy₀_lt⟩ := Metric.infEDist_lt_iff.mp hb
  let U : Set X := {y : X | edist x y < b}
  have hU_open : IsOpen U := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have h_inter : (R p₀ ∩ U).Nonempty := ⟨y₀, hy₀R, hy₀_lt⟩
  filter_upwards [lowerHemicontinuousAt_iff.mp hR U hU_open h_inter] with p ⟨y, hyR, hyU⟩
  exact lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hyR) hyU

/-- Real-valued `Metric.infDist` counterpart of
`upperSemicontinuousAt_infEDist_of_lowerHemicontinuousAt` when `(R p₀).Nonempty`. -/
theorem upperSemicontinuousAt_infDist_of_lowerHemicontinuousAt {P X : Type*}
    [TopologicalSpace P] [PseudoMetricSpace X] {R : P → Set X} {p₀ : P}
    (hR : LowerHemicontinuousAt R p₀) (hR₀ : (R p₀).Nonempty) (x : X) :
    UpperSemicontinuousAt (fun p ↦ Metric.infDist x (R p)) p₀ := by
  rw [upperSemicontinuousAt_iff]
  intro b hb
  obtain ⟨y₀, hy₀R, hy₀_lt⟩ := (Metric.infDist_lt_iff hR₀).mp hb
  let U : Set X := Metric.ball x b
  have h_inter : (R p₀ ∩ U).Nonempty := ⟨y₀, hy₀R, by simpa [U, dist_comm] using hy₀_lt⟩
  filter_upwards [lowerHemicontinuousAt_iff.mp hR U Metric.isOpen_ball h_inter] with p ⟨y, hyR, hyU⟩
  calc
    Metric.infDist x (R p) ≤ dist x y := Metric.infDist_le_dist_of_mem hyR
    _ < b := by simpa [U, dist_comm] using hyU

end SemicontinuityAndLipschitz

end Papers.arxiv_2405_01123
