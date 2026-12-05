module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami (Angshuman R.
   Goswami), István Szalkai, "Convex Sequence and Convex Polygon", arXiv:2404.12095 (v1),
   https://arxiv.org/abs/2404.12095v1. Original paper copyright (c) 2024 the authors, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_12095.ConvexSequences
public import Papers.arxiv_2404_12095.HalfSpacePolygons

/-!
# Sequential Convexity Criteria for Planar Convex Polygons

Planar convex polygon criteria induced by sequential convexity and concavity of vertex coordinates
for `arXiv:2404.12095v1` (*Convex Sequence and Convex Polygon* by Angshuman R. Goswami and István
Szalkai, Introduction lines 140–146 and Section 2 lines 275–326).

Combining the discrete consecutive-slope inequalities from `ConvexSequences` with the half-space
and polygonal-epigraph characterizations from `HalfSpacePolygons`, we formalize:
- Explicit four-vertex counterexamples (`Papers.arxiv_2404_12095.thm23DecreasingXCounterexample`,
  `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample`) refuting the strictly decreasing
  abscissa branch in  and , together with the repaired weak and strict
  `n`-gon theorems for strictly increasing abscissae (`StrictMono (P · 0)`).
- The three-vertex triangle witness (`Papers.arxiv_2404_12095.thm23ConverseCounterexample`)
  showing
  that a strictly convex polygon with strictly increasing concave abscissae can have strictly
  concave, non-monotone ordinates.
- The general convex-polygon theorem
  (`Papers.arxiv_2404_12095.isWeaklyPosConvex_of_isMin_finSubseq`)
  for any `n ≥ 3` distinct points whose ordinates form a convex sequence minimized at `m` and whose
  nondecreasing abscissae are convex on `[0, m]` and concave on `[m, n - 1]`, handling arbitrary
  left/right vertical boundary chains without extra assumptions, together with its lower chord
  half-plane corollary, strict `n`-gon refinement, and the non-degenerate five-vertex witness
  `Papers.arxiv_2404_12095.thm26PentagonWitness`.

## Main declarations

- **Decreasing-abscissa counterexamples and converse witness**:
  - `Papers.arxiv_2404_12095.thm23DecreasingXCounterexample`,
    `Papers.arxiv_2404_12095.thm23DecreasingXCounterexample_spec`
  - `Papers.arxiv_2404_12095.thm23ConverseCounterexample`,
    `Papers.arxiv_2404_12095.thm23ConverseCounterexample_spec`
  - `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample`,
    `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample_spec`
- **Convex polygons from concave/convex monotonic coordinate sequences**:
  - `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConcaveFinSeq`,
    `Papers.arxiv_2404_12095.isWeaklyConvex_of_strictMono_isConcaveFinSeq`,
    `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isStrictConcaveFinSeq`,
    `isStrictlyPosConvex_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq`
  - `Papers.arxiv_2404_12095.antitone_fin_iff_sub_nonpos`,
    `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq`,
    `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq_antitone`,
    `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isStrictConvexFinSeq`,
    `isStrictlyPosConvex_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq`
- **Unimodal-ordinate convex-then-concave abscissa theorem and pentagon witness**:
  - `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_isMin_finSubseq`,
    `Papers.arxiv_2404_12095.isWeaklyConvex_of_isMin_finSubseq`,
    `Papers.arxiv_2404_12095.boundary_subset_lowerChordHalfPlane_of_isMin_finSubseq`,
    `Papers.arxiv_2404_12095.slope_lt_of_strictMono_isMin_finSubseq`,
    `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isMin_finSubseq`
  - `Papers.arxiv_2404_12095.thm26PentagonWitness`,
    `Papers.arxiv_2404_12095.thm26PentagonWitness_spec`

## Source correspondence

- Introduction (`main.tex`, lines 140–145) and  (`main.tex`, lines 290–293):
  `Papers.arxiv_2404_12095.thm23DecreasingXCounterexample`,
  `Papers.arxiv_2404_12095.thm23DecreasingXCounterexample_spec`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConcaveFinSeq`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_of_strictMono_isConcaveFinSeq`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isStrictConcaveFinSeq`,
  `isStrictlyPosConvex_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq`.
- Converse-failure triangle after  (`main.tex`, line 294):
  `Papers.arxiv_2404_12095.thm23ConverseCounterexample`,
  `Papers.arxiv_2404_12095.thm23ConverseCounterexample_spec`.
-  (`main.tex`, lines 296–298):
  `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample`,
  `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample_spec`,
  `Papers.arxiv_2404_12095.antitone_fin_iff_sub_nonpos`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq_antitone`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isStrictConvexFinSeq`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq`.
-  and endpoint remark (`main.tex`, lines 316–321):
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_isMin_finSubseq`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_of_isMin_finSubseq`,
  `Papers.arxiv_2404_12095.boundary_subset_lowerChordHalfPlane_of_isMin_finSubseq`,
  `Papers.arxiv_2404_12095.slope_lt_of_strictMono_isMin_finSubseq`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isMin_finSubseq`,
  `Papers.arxiv_2404_12095.thm26PentagonWitness`,
  `Papers.arxiv_2404_12095.thm26PentagonWitness_spec`.

## Formalization Notes

In `arXiv:2404.12095v1`, Section 2, Theorems 2.3 (, `main.tex` lines 290–293) and 2.4
(, `main.tex` lines 296–298), the statements write "strictly monotone" for the
abscissa sequence $\langle x_i \rangle_{i=1}^n$, whereas the Introduction (`main.tex`, line 142)
and Propositions 2.1 and 2.2 invoked in their proofs require
$\langle x_i \rangle_{i=1}^n$ to be strictly increasing. When $\langle x_i \rangle_{i=1}^n$ is
strictly decreasing, an interior vertex can lie strictly inside the convex hull of the remaining
vertices so that the polygon is neither weakly nor strictly convex under either plane orientation,
as witnessed on four distinct vertices with nondegenerate edges by
`Papers.arxiv_2404_12095.thm23DecreasingXCounterexample` ($((0, 0), (-1, 2), (-3, 5), (-6, 20))$)
and
`Papers.arxiv_2404_12095.thm24DecreasingXCounterexample` ($((0, 20), (-3, 5), (-5, 2), (-6, 0))$).
Replacing the strict-monotonicity ambiguity with `StrictMono (fun i ↦ P i 0)` (together with the
standard polygon vertex-count assumption $n \ge 3$ from Section 1) yields the intended convex
polygons. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_12095

open Set EuclideanGeometry Polygon
open scoped EuclideanGeometry

/-! ### 1. Shared finite-sequence and polygon helpers -/

private lemma finRotate_pred_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m by ext; simp, finRotate_last]; rfl

private lemma finRotate_of_add_one_lt {n i : ℕ} (hi : i + 1 < n) :
    finRotate n ⟨i, by omega⟩ = ⟨i + 1, hi⟩ :=
  Fin.ext (Fin.coe_finRotate_of_add_one_lt hi)

private lemma hasNondegenerateEdges_of_injective {n : ℕ} (hn : 2 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hinj : Function.Injective P) :
    P.HasNondegenerateEdges := fun i heq ↦ by
  have hidx := hinj heq
  by_cases hi : i.val + 1 < n
  · rw [finRotate_of_add_one_lt hi] at hidx
    exact (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val hidx)
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega),
      finRotate_pred_eq_zero (by omega)] at hidx
    have hval := congrArg Fin.val hidx; dsimp at hval; omega

private lemma monotone_fin_iff_le_succ {M : ℕ} {g : Fin M → ℝ} :
    Monotone g ↔ ∀ (i : ℕ) (hi : i + 1 < M), g ⟨i, by omega⟩ ≤ g ⟨i + 1, hi⟩ := by
  refine ⟨fun hm i hi ↦ hm (Fin.le_def.mpr (Nat.le_succ i)), fun h a b hab ↦ ?_⟩
  have haux : ∀ (d : ℕ) (hd : a.val + d < M), g a ≤ g ⟨a.val + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro hd; simp
    | succ d ih => intro hd; exact (ih (by omega)).trans (h (a.val + d) hd)
  exact (show (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin M) = b by
    ext; dsimp; rw [Fin.le_def] at hab; omega) ▸
    haux (b.val - a.val) (by have := b.isLt; rw [Fin.le_def] at hab; omega)

private lemma strictMono_fin_iff_lt_succ {M : ℕ} {g : Fin M → ℝ} :
    StrictMono g ↔ ∀ (i : ℕ) (hi : i + 1 < M), g ⟨i, by omega⟩ < g ⟨i + 1, hi⟩ := by
  refine ⟨fun hm i hi ↦ hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)), fun h a b hab ↦ ?_⟩
  have hab' : a.val < b.val := hab
  have haux : ∀ (d : ℕ) (hd : a.val + d + 1 < M), g a < g ⟨a.val + d + 1, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro hd; simpa using h a.val hd
    | succ d ih => intro hd; exact (ih (by omega)).trans (h (a.val + d + 1) hd)
  exact (show (⟨a.val + (b.val - a.val - 1) + 1, by have := b.isLt; omega⟩ : Fin M) = b by
    ext; dsimp; omega) ▸ haux (b.val - a.val - 1) (by have := b.isLt; omega)

private lemma strictAnti_fin_of_gt_succ {M : ℕ} {g : Fin M → ℝ}
    (h : ∀ (i : ℕ) (hi : i + 1 < M), g ⟨i + 1, hi⟩ < g ⟨i, by omega⟩) :
    StrictAnti g := by
  have hm : StrictMono (fun i : Fin M ↦ -g i) :=
    strictMono_fin_iff_lt_succ.mpr fun i hi ↦ neg_lt_neg (h i hi)
  exact fun a b hab ↦ neg_lt_neg_iff.mp (hm hab)

private lemma notMem_extremePoints_of_combo_three {n : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} {k i₀ i₁ i₂ : Fin n} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hcomb : P k = a • P i₀ + b • P i₁ + c • P i₂) (hne : P i₀ ≠ P k) :
    P k ∉ (P.hull ℝ).extremePoints ℝ := fun hext ↦ by
  let s : ℝ := b + c
  have hs : 0 < s := add_pos hb hc
  let q : EuclideanSpace ℝ (Fin 2) := (b / s) • P i₁ + (c / s) • P i₂
  have hq_hull : q ∈ P.hull ℝ :=
    (P.convex_hull ℝ) (P.apply_mem_hull ℝ i₁) (P.apply_mem_hull ℝ i₂)
      (div_nonneg hb.le hs.le) (div_nonneg hc.le hs.le)
      (by rw [← add_div, div_self hs.ne'])
  have hseg : P k ∈ openSegment ℝ (P i₀) q := by
    refine ⟨a, s, ha, hs, by dsimp [s]; linarith, ?_⟩
    dsimp [q]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne',
      ← add_assoc]
    exact hcomb.symm
  exact hne ((mem_extremePoints_iff_left.mp hext).2 (P i₀) (P.apply_mem_hull ℝ i₀) q hq_hull hseg)

/-! ### 2. Decreasing-abscissa counterexample and converse witness for concave abscissae -/

section ConcaveAbscissaExamples

/-- Four-vertex counterexample `((0, 0), (-1, 2), (-3, 5), (-6, 20))` in `EuclideanSpace ℝ (Fin 2)`
whose abscissae are strictly decreasing and strictly concave and whose ordinates are strictly
increasing and strictly convex, yet vertex `1` lies strictly inside the convex hull of vertices
`0`, `2`, `3` so the polygon is neither weakly nor strictly convex under either orientation. -/
noncomputable def thm23DecreasingXCounterexample : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[-1, 2], !₂[-3, 5], !₂[-6, 20]]⟩

theorem thm23DecreasingXCounterexample_def :
    thm23DecreasingXCounterexample = ⟨![!₂[0, 0], !₂[-1, 2], !₂[-3, 5], !₂[-6, 20]]⟩ := by rfl

@[simp, grind =] theorem thm23DecreasingXCounterexample_zero :
    thm23DecreasingXCounterexample 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem thm23DecreasingXCounterexample_one :
    thm23DecreasingXCounterexample 1 = !₂[-1, 2] := by rfl
@[simp, grind =] theorem thm23DecreasingXCounterexample_two :
    thm23DecreasingXCounterexample 2 = !₂[-3, 5] := by rfl
@[simp, grind =] theorem thm23DecreasingXCounterexample_three :
    thm23DecreasingXCounterexample 3 = !₂[-6, 20] := by rfl

/-- The abscissae of `Polygon.thm23DecreasingXCounterexample` are strictly decreasing. -/
theorem strictAnti_x_thm23DecreasingXCounterexample :
    StrictAnti (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 0) :=
  strictAnti_fin_of_gt_succ fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · change thm23DecreasingXCounterexample 1 0 < thm23DecreasingXCounterexample 0 0; simp
    · change thm23DecreasingXCounterexample 2 0 < thm23DecreasingXCounterexample 1 0; simp
    · change thm23DecreasingXCounterexample 3 0 < thm23DecreasingXCounterexample 2 0; simp; norm_num

/-- All four vertices of `Polygon.thm23DecreasingXCounterexample` are pairwise distinct. -/
theorem injective_thm23DecreasingXCounterexample :
    Function.Injective thm23DecreasingXCounterexample :=
  Function.Injective.of_comp (f := fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
    strictAnti_x_thm23DecreasingXCounterexample.injective

/-- Every edge of `Polygon.thm23DecreasingXCounterexample` has distinct endpoints. -/
theorem hasNondegenerateEdges_thm23DecreasingXCounterexample :
    thm23DecreasingXCounterexample.HasNondegenerateEdges :=
  hasNondegenerateEdges_of_injective (by decide) injective_thm23DecreasingXCounterexample

/-- The abscissae of `Polygon.thm23DecreasingXCounterexample` are strictly sequentially concave. -/
theorem isStrictConcaveFinSeq_x_thm23DecreasingXCounterexample :
    IsStrictConcaveFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 0) := by
  rw [isStrictConcaveFinSeq_def]; intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change thm23DecreasingXCounterexample 0 0 + thm23DecreasingXCounterexample 2 0 <
      2 * thm23DecreasingXCounterexample 1 0
    simp; norm_num
  · change thm23DecreasingXCounterexample 1 0 + thm23DecreasingXCounterexample 3 0 <
      2 * thm23DecreasingXCounterexample 2 0
    simp; norm_num

/-- The abscissae of `Polygon.thm23DecreasingXCounterexample` are sequentially concave. -/
theorem isConcaveFinSeq_x_thm23DecreasingXCounterexample :
    IsConcaveFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 0) :=
  isStrictConcaveFinSeq_x_thm23DecreasingXCounterexample.isConcaveFinSeq

/-- The ordinates of `Polygon.thm23DecreasingXCounterexample` are strictly increasing. -/
theorem strictMono_y_thm23DecreasingXCounterexample :
    StrictMono (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) :=
  strictMono_fin_iff_lt_succ.mpr fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · change thm23DecreasingXCounterexample 0 1 < thm23DecreasingXCounterexample 1 1; simp
    · change thm23DecreasingXCounterexample 1 1 < thm23DecreasingXCounterexample 2 1; simp; norm_num
    · change thm23DecreasingXCounterexample 2 1 < thm23DecreasingXCounterexample 3 1; simp; norm_num

/-- The ordinates of `Polygon.thm23DecreasingXCounterexample` are nondecreasing. -/
theorem monotone_y_thm23DecreasingXCounterexample :
    Monotone (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) :=
  strictMono_y_thm23DecreasingXCounterexample.monotone

/-- The ordinates of `Polygon.thm23DecreasingXCounterexample` are strictly sequentially convex. -/
theorem isStrictConvexFinSeq_y_thm23DecreasingXCounterexample :
    IsStrictConvexFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) := by
  rw [isStrictConvexFinSeq_def]; intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change 2 * thm23DecreasingXCounterexample 1 1 <
      thm23DecreasingXCounterexample 0 1 + thm23DecreasingXCounterexample 2 1
    simp; norm_num
  · change 2 * thm23DecreasingXCounterexample 2 1 <
      thm23DecreasingXCounterexample 1 1 + thm23DecreasingXCounterexample 3 1
    simp; norm_num

/-- The ordinates of `Polygon.thm23DecreasingXCounterexample` are sequentially convex. -/
theorem isConvexFinSeq_y_thm23DecreasingXCounterexample :
    IsConvexFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) :=
  isStrictConvexFinSeq_y_thm23DecreasingXCounterexample.isConvexFinSeq

/-- Vertex `1` of `Polygon.thm23DecreasingXCounterexample` is a strict convex combination of
vertices `0`, `2`, and `3` with weights `21 / 30`, `8 / 30`, and `1 / 30`. -/
theorem apply_one_eq_combo_thm23DecreasingXCounterexample :
    thm23DecreasingXCounterexample 1 =
      (21 / 30 : ℝ) • thm23DecreasingXCounterexample 0 +
        (8 / 30 : ℝ) • thm23DecreasingXCounterexample 2 +
        (1 / 30 : ℝ) • thm23DecreasingXCounterexample 3 := by
  ext c; fin_cases c <;> simp <;> norm_num

/-- Vertex `1` of `Polygon.thm23DecreasingXCounterexample` is not an extreme point of the convex
hull `thm23DecreasingXCounterexample.hull ℝ`. -/
theorem apply_one_notMem_extremePoints_thm23DecreasingXCounterexample :
    thm23DecreasingXCounterexample 1 ∉
      (thm23DecreasingXCounterexample.hull ℝ).extremePoints ℝ :=
  notMem_extremePoints_of_combo_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply_one_eq_combo_thm23DecreasingXCounterexample fun h ↦ by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at h0

/-- `Polygon.thm23DecreasingXCounterexample` is not weakly convex under either orientation. -/
theorem not_isWeaklyConvex_thm23DecreasingXCounterexample :
    ¬ IsWeaklyConvex stdPlaneOrientation thm23DecreasingXCounterexample := by
  rw [isWeaklyConvex_iff]; rintro (hpos | hneg)
  · have h13 := hpos.vertex_mem_closedEdgeHalfPlane 1 3
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      thm23DecreasingXCounterexample_one, thm23DecreasingXCounterexample_two,
      thm23DecreasingXCounterexample_three, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h13
    norm_num at h13
  · have h02 := hneg.vertex_mem_closedEdgeHalfPlane 0 2
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      thm23DecreasingXCounterexample_zero, thm23DecreasingXCounterexample_one,
      thm23DecreasingXCounterexample_two, vsub_eq_sub, PiLp.sub_apply,
      Orientation.areaForm_neg_orientation, LinearMap.neg_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h02
    norm_num at h02

/-- `Polygon.thm23DecreasingXCounterexample` is not strictly convex under either orientation. -/
theorem not_isStrictlyConvex_thm23DecreasingXCounterexample :
    ¬ IsStrictlyConvex stdPlaneOrientation thm23DecreasingXCounterexample :=
  fun h ↦ not_isWeaklyConvex_thm23DecreasingXCounterexample (IsStrictlyConvex.isWeaklyConvex h)

/-- Complete specification of the strictly-decreasing-abscissa counterexample
`Polygon.thm23DecreasingXCounterexample`. -/
theorem thm23DecreasingXCounterexample_spec :
    Function.Injective thm23DecreasingXCounterexample ∧
      thm23DecreasingXCounterexample.HasNondegenerateEdges ∧
      StrictAnti (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 0) ∧
      IsStrictConcaveFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 0) ∧
      IsConcaveFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 0) ∧
      StrictMono (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) ∧
      Monotone (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) ∧
      IsStrictConvexFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) ∧
      IsConvexFinSeq (fun i : Fin 4 ↦ thm23DecreasingXCounterexample i 1) ∧
      thm23DecreasingXCounterexample 1 =
        (21 / 30 : ℝ) • thm23DecreasingXCounterexample 0 +
          (8 / 30 : ℝ) • thm23DecreasingXCounterexample 2 +
          (1 / 30 : ℝ) • thm23DecreasingXCounterexample 3 ∧
      thm23DecreasingXCounterexample 1 ∉
        (thm23DecreasingXCounterexample.hull ℝ).extremePoints ℝ ∧
      ¬ IsWeaklyConvex stdPlaneOrientation thm23DecreasingXCounterexample ∧
      ¬ IsStrictlyConvex stdPlaneOrientation thm23DecreasingXCounterexample :=
  ⟨injective_thm23DecreasingXCounterexample, hasNondegenerateEdges_thm23DecreasingXCounterexample,
    strictAnti_x_thm23DecreasingXCounterexample,
    isStrictConcaveFinSeq_x_thm23DecreasingXCounterexample,
    isConcaveFinSeq_x_thm23DecreasingXCounterexample,
    strictMono_y_thm23DecreasingXCounterexample,
    monotone_y_thm23DecreasingXCounterexample,
    isStrictConvexFinSeq_y_thm23DecreasingXCounterexample,
    isConvexFinSeq_y_thm23DecreasingXCounterexample,
    apply_one_eq_combo_thm23DecreasingXCounterexample,
    apply_one_notMem_extremePoints_thm23DecreasingXCounterexample,
    not_isWeaklyConvex_thm23DecreasingXCounterexample,
    not_isStrictlyConvex_thm23DecreasingXCounterexample⟩

/-- Three-vertex triangle `((0, 0), (2, 2), (3, 1))` witnessing that a strictly convex polygon in
`EuclideanSpace ℝ (Fin 2)` with strictly increasing, strictly concave abscissae can have strictly
concave, non-monotone ordinates. -/
noncomputable def thm23ConverseCounterexample : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 0], !₂[2, 2], !₂[3, 1]]⟩

theorem thm23ConverseCounterexample_def :
    thm23ConverseCounterexample = ⟨![!₂[0, 0], !₂[2, 2], !₂[3, 1]]⟩ := by rfl

@[simp, grind =] theorem thm23ConverseCounterexample_zero :
    thm23ConverseCounterexample 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem thm23ConverseCounterexample_one :
    thm23ConverseCounterexample 1 = !₂[2, 2] := by rfl
@[simp, grind =] theorem thm23ConverseCounterexample_two :
    thm23ConverseCounterexample 2 = !₂[3, 1] := by rfl

/-- The abscissae of `Polygon.thm23ConverseCounterexample` are strictly increasing. -/
theorem strictMono_x_thm23ConverseCounterexample :
    StrictMono (fun i : Fin 3 ↦ thm23ConverseCounterexample i 0) :=
  strictMono_fin_iff_lt_succ.mpr fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · change thm23ConverseCounterexample 0 0 < thm23ConverseCounterexample 1 0; simp
    · change thm23ConverseCounterexample 1 0 < thm23ConverseCounterexample 2 0; simp; norm_num

/-- The abscissae of `Polygon.thm23ConverseCounterexample` are strictly sequentially concave. -/
theorem isStrictConcaveFinSeq_x_thm23ConverseCounterexample :
    IsStrictConcaveFinSeq (fun i : Fin 3 ↦ thm23ConverseCounterexample i 0) := by
  rw [isStrictConcaveFinSeq_def]; intro i hi; obtain rfl : i = 0 := by omega
  change thm23ConverseCounterexample 0 0 + thm23ConverseCounterexample 2 0 <
    2 * thm23ConverseCounterexample 1 0
  simp; norm_num

/-- The ordinates of `Polygon.thm23ConverseCounterexample` are strictly sequentially concave. -/
theorem isStrictConcaveFinSeq_y_thm23ConverseCounterexample :
    IsStrictConcaveFinSeq (fun i : Fin 3 ↦ thm23ConverseCounterexample i 1) := by
  rw [isStrictConcaveFinSeq_def]; intro i hi; obtain rfl : i = 0 := by omega
  change thm23ConverseCounterexample 0 1 + thm23ConverseCounterexample 2 1 <
    2 * thm23ConverseCounterexample 1 1
  simp; norm_num

/-- The ordinates of `Polygon.thm23ConverseCounterexample` are not sequentially convex. -/
theorem not_isConvexFinSeq_y_thm23ConverseCounterexample :
    ¬ IsConvexFinSeq (fun i : Fin 3 ↦ thm23ConverseCounterexample i 1) := fun h ↦ by
  have h0 := (isConvexFinSeq_def _).mp h 0 (by decide)
  change 2 * thm23ConverseCounterexample 1 1 ≤
    thm23ConverseCounterexample 0 1 + thm23ConverseCounterexample 2 1 at h0
  simp at h0; norm_num at h0

/-- The ordinates of `Polygon.thm23ConverseCounterexample` are not nondecreasing. -/
theorem not_monotone_y_thm23ConverseCounterexample :
    ¬ Monotone (fun i : Fin 3 ↦ thm23ConverseCounterexample i 1) := fun h ↦ by
  have h12 := h (by decide : (1 : Fin 3) ≤ 2)
  simp at h12

/-- `Polygon.thm23ConverseCounterexample` is strictly positively convex under
`-stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_neg_thm23ConverseCounterexample :
    thm23ConverseCounterexample.IsStrictlyPosConvex (-stdPlaneOrientation) := by
  rw [isStrictlyPosConvex_neg_iff_slope_strictAnti (by decide)
    strictMono_x_thm23ConverseCounterexample]
  intro i hi; obtain rfl : i = 0 := by omega
  change (thm23ConverseCounterexample 2 1 - thm23ConverseCounterexample 1 1) /
      (thm23ConverseCounterexample 2 0 - thm23ConverseCounterexample 1 0) <
    (thm23ConverseCounterexample 1 1 - thm23ConverseCounterexample 0 1) /
      (thm23ConverseCounterexample 1 0 - thm23ConverseCounterexample 0 0)
  simp; norm_num

/-- `Polygon.thm23ConverseCounterexample` is strictly convex. -/
theorem isStrictlyConvex_thm23ConverseCounterexample :
    IsStrictlyConvex stdPlaneOrientation thm23ConverseCounterexample :=
  isStrictlyConvex_iff.mpr (Or.inr isStrictlyPosConvex_neg_thm23ConverseCounterexample)

/-- Every vertex of `Polygon.thm23ConverseCounterexample` is an extreme point of its convex hull. -/
theorem extremePoints_hull_thm23ConverseCounterexample :
    (thm23ConverseCounterexample.hull ℝ).extremePoints ℝ =
      thm23ConverseCounterexample.vertexSet :=
  isStrictlyPosConvex_neg_thm23ConverseCounterexample.extremePoints_hull

/-- Complete specification of the converse-failure triangle
`Polygon.thm23ConverseCounterexample`. -/
theorem thm23ConverseCounterexample_spec :
    StrictMono (fun i : Fin 3 ↦ thm23ConverseCounterexample i 0) ∧
      IsStrictConcaveFinSeq (fun i : Fin 3 ↦ thm23ConverseCounterexample i 0) ∧
      IsStrictConcaveFinSeq (fun i : Fin 3 ↦ thm23ConverseCounterexample i 1) ∧
      ¬ IsConvexFinSeq (fun i : Fin 3 ↦ thm23ConverseCounterexample i 1) ∧
      ¬ Monotone (fun i : Fin 3 ↦ thm23ConverseCounterexample i 1) ∧
      thm23ConverseCounterexample.IsStrictlyPosConvex (-stdPlaneOrientation) ∧
      IsStrictlyConvex stdPlaneOrientation thm23ConverseCounterexample ∧
      (thm23ConverseCounterexample.hull ℝ).extremePoints ℝ =
        thm23ConverseCounterexample.vertexSet :=
  ⟨strictMono_x_thm23ConverseCounterexample, isStrictConcaveFinSeq_x_thm23ConverseCounterexample,
    isStrictConcaveFinSeq_y_thm23ConverseCounterexample,
    not_isConvexFinSeq_y_thm23ConverseCounterexample,
    not_monotone_y_thm23ConverseCounterexample,
    isStrictlyPosConvex_neg_thm23ConverseCounterexample,
    isStrictlyConvex_thm23ConverseCounterexample,
    extremePoints_hull_thm23ConverseCounterexample⟩

end ConcaveAbscissaExamples

/-! ### 3. Decreasing-abscissa counterexample for convex abscissae -/

section ConvexAbscissaCounterexample

/-- Four-vertex counterexample `((0, 20), (-3, 5), (-5, 2), (-6, 0))` in `EuclideanSpace ℝ (Fin 2)`
whose abscissae and ordinates are both strictly decreasing and strictly sequentially convex, yet
vertex `2` lies strictly inside the convex hull of vertices `0`, `1`, `3` so the polygon is neither
weakly nor strictly convex under either orientation. -/
noncomputable def thm24DecreasingXCounterexample : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 20], !₂[-3, 5], !₂[-5, 2], !₂[-6, 0]]⟩

theorem thm24DecreasingXCounterexample_def :
    thm24DecreasingXCounterexample = ⟨![!₂[0, 20], !₂[-3, 5], !₂[-5, 2], !₂[-6, 0]]⟩ := by rfl

@[simp, grind =] theorem thm24DecreasingXCounterexample_zero :
    thm24DecreasingXCounterexample 0 = !₂[0, 20] := by rfl
@[simp, grind =] theorem thm24DecreasingXCounterexample_one :
    thm24DecreasingXCounterexample 1 = !₂[-3, 5] := by rfl
@[simp, grind =] theorem thm24DecreasingXCounterexample_two :
    thm24DecreasingXCounterexample 2 = !₂[-5, 2] := by rfl
@[simp, grind =] theorem thm24DecreasingXCounterexample_three :
    thm24DecreasingXCounterexample 3 = !₂[-6, 0] := by rfl

/-- The abscissae of `Polygon.thm24DecreasingXCounterexample` are strictly decreasing. -/
theorem strictAnti_x_thm24DecreasingXCounterexample :
    StrictAnti (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 0) :=
  strictAnti_fin_of_gt_succ fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · change thm24DecreasingXCounterexample 1 0 < thm24DecreasingXCounterexample 0 0; simp
    · change thm24DecreasingXCounterexample 2 0 < thm24DecreasingXCounterexample 1 0; simp; norm_num
    · change thm24DecreasingXCounterexample 3 0 < thm24DecreasingXCounterexample 2 0; simp; norm_num

/-- All four vertices of `Polygon.thm24DecreasingXCounterexample` are pairwise distinct. -/
theorem injective_thm24DecreasingXCounterexample :
    Function.Injective thm24DecreasingXCounterexample :=
  Function.Injective.of_comp (f := fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
    strictAnti_x_thm24DecreasingXCounterexample.injective

/-- Every edge of `Polygon.thm24DecreasingXCounterexample` has distinct endpoints. -/
theorem hasNondegenerateEdges_thm24DecreasingXCounterexample :
    thm24DecreasingXCounterexample.HasNondegenerateEdges :=
  hasNondegenerateEdges_of_injective (by decide) injective_thm24DecreasingXCounterexample

/-- The abscissae of `Polygon.thm24DecreasingXCounterexample` are strictly sequentially convex. -/
theorem isStrictConvexFinSeq_x_thm24DecreasingXCounterexample :
    IsStrictConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 0) := by
  rw [isStrictConvexFinSeq_def]; intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change 2 * thm24DecreasingXCounterexample 1 0 <
      thm24DecreasingXCounterexample 0 0 + thm24DecreasingXCounterexample 2 0
    simp; norm_num
  · change 2 * thm24DecreasingXCounterexample 2 0 <
      thm24DecreasingXCounterexample 1 0 + thm24DecreasingXCounterexample 3 0
    simp; norm_num

/-- The abscissae of `Polygon.thm24DecreasingXCounterexample` are sequentially convex. -/
theorem isConvexFinSeq_x_thm24DecreasingXCounterexample :
    IsConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 0) :=
  isStrictConvexFinSeq_x_thm24DecreasingXCounterexample.isConvexFinSeq

/-- The ordinates of `Polygon.thm24DecreasingXCounterexample` are strictly decreasing. -/
theorem strictAnti_y_thm24DecreasingXCounterexample :
    StrictAnti (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) :=
  strictAnti_fin_of_gt_succ fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · change thm24DecreasingXCounterexample 1 1 < thm24DecreasingXCounterexample 0 1; simp; norm_num
    · change thm24DecreasingXCounterexample 2 1 < thm24DecreasingXCounterexample 1 1; simp; norm_num
    · change thm24DecreasingXCounterexample 3 1 < thm24DecreasingXCounterexample 2 1; simp

/-- Consecutive ordinate differences of `Polygon.thm24DecreasingXCounterexample` are nonpositive. -/
theorem sub_y_nonpos_thm24DecreasingXCounterexample (i : ℕ) (hi : i + 1 < 4) :
    thm24DecreasingXCounterexample ⟨i + 1, hi⟩ 1 -
      thm24DecreasingXCounterexample ⟨i, by omega⟩ 1 ≤ 0 :=
  sub_nonpos.mpr (strictAnti_y_thm24DecreasingXCounterexample.antitone
    (Fin.le_def.mpr (Nat.le_succ i)))

/-- The ordinates of `Polygon.thm24DecreasingXCounterexample` are nonincreasing. -/
theorem antitone_y_thm24DecreasingXCounterexample :
    Antitone (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) :=
  strictAnti_y_thm24DecreasingXCounterexample.antitone

/-- The ordinates of `Polygon.thm24DecreasingXCounterexample` are strictly sequentially convex. -/
theorem isStrictConvexFinSeq_y_thm24DecreasingXCounterexample :
    IsStrictConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) := by
  rw [isStrictConvexFinSeq_def]; intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change 2 * thm24DecreasingXCounterexample 1 1 <
      thm24DecreasingXCounterexample 0 1 + thm24DecreasingXCounterexample 2 1
    simp; norm_num
  · change 2 * thm24DecreasingXCounterexample 2 1 <
      thm24DecreasingXCounterexample 1 1 + thm24DecreasingXCounterexample 3 1
    simp; norm_num

/-- The ordinates of `Polygon.thm24DecreasingXCounterexample` are sequentially convex. -/
theorem isConvexFinSeq_y_thm24DecreasingXCounterexample :
    IsConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) :=
  isStrictConvexFinSeq_y_thm24DecreasingXCounterexample.isConvexFinSeq

/-- Vertex `2` of `Polygon.thm24DecreasingXCounterexample` is a strict convex combination of
vertices `0`, `1`, and `3` with weights `1 / 30`, `8 / 30`, and `21 / 30`. -/
theorem apply_two_eq_combo_thm24DecreasingXCounterexample :
    thm24DecreasingXCounterexample 2 =
      (1 / 30 : ℝ) • thm24DecreasingXCounterexample 0 +
        (8 / 30 : ℝ) • thm24DecreasingXCounterexample 1 +
        (21 / 30 : ℝ) • thm24DecreasingXCounterexample 3 := by
  ext c; fin_cases c <;> simp <;> norm_num

/-- Vertex `2` of `Polygon.thm24DecreasingXCounterexample` is not an extreme point of the convex
hull `thm24DecreasingXCounterexample.hull ℝ`. -/
theorem apply_two_notMem_extremePoints_thm24DecreasingXCounterexample :
    thm24DecreasingXCounterexample 2 ∉
      (thm24DecreasingXCounterexample.hull ℝ).extremePoints ℝ :=
  notMem_extremePoints_of_combo_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply_two_eq_combo_thm24DecreasingXCounterexample fun h ↦ by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at h0

/-- `Polygon.thm24DecreasingXCounterexample` is not weakly convex under either orientation. -/
theorem not_isWeaklyConvex_thm24DecreasingXCounterexample :
    ¬ IsWeaklyConvex stdPlaneOrientation thm24DecreasingXCounterexample := by
  rw [isWeaklyConvex_iff]; rintro (hpos | hneg)
  · have h02 := hpos.vertex_mem_closedEdgeHalfPlane 0 2
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      thm24DecreasingXCounterexample_zero, thm24DecreasingXCounterexample_one,
      thm24DecreasingXCounterexample_two, vsub_eq_sub, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h02
    norm_num at h02
  · have h13 := hneg.vertex_mem_closedEdgeHalfPlane 1 3
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      thm24DecreasingXCounterexample_one, thm24DecreasingXCounterexample_two,
      thm24DecreasingXCounterexample_three, vsub_eq_sub, PiLp.sub_apply,
      Orientation.areaForm_neg_orientation, LinearMap.neg_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h13
    norm_num at h13

/-- `Polygon.thm24DecreasingXCounterexample` is not strictly convex under either orientation. -/
theorem not_isStrictlyConvex_thm24DecreasingXCounterexample :
    ¬ IsStrictlyConvex stdPlaneOrientation thm24DecreasingXCounterexample :=
  fun h ↦ not_isWeaklyConvex_thm24DecreasingXCounterexample (IsStrictlyConvex.isWeaklyConvex h)

/-- Complete specification of the strictly-decreasing-abscissa counterexample
`Polygon.thm24DecreasingXCounterexample`. -/
theorem thm24DecreasingXCounterexample_spec :
    Function.Injective thm24DecreasingXCounterexample ∧
      thm24DecreasingXCounterexample.HasNondegenerateEdges ∧
      StrictAnti (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 0) ∧
      IsStrictConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 0) ∧
      IsConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 0) ∧
      StrictAnti (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) ∧
      (∀ (i : ℕ) (hi : i + 1 < 4),
        thm24DecreasingXCounterexample ⟨i + 1, hi⟩ 1 -
          thm24DecreasingXCounterexample ⟨i, by omega⟩ 1 ≤ 0) ∧
      Antitone (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) ∧
      IsStrictConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) ∧
      IsConvexFinSeq (fun i : Fin 4 ↦ thm24DecreasingXCounterexample i 1) ∧
      thm24DecreasingXCounterexample 2 =
        (1 / 30 : ℝ) • thm24DecreasingXCounterexample 0 +
          (8 / 30 : ℝ) • thm24DecreasingXCounterexample 1 +
          (21 / 30 : ℝ) • thm24DecreasingXCounterexample 3 ∧
      thm24DecreasingXCounterexample 2 ∉
        (thm24DecreasingXCounterexample.hull ℝ).extremePoints ℝ ∧
      ¬ IsWeaklyConvex stdPlaneOrientation thm24DecreasingXCounterexample ∧
      ¬ IsStrictlyConvex stdPlaneOrientation thm24DecreasingXCounterexample :=
  ⟨injective_thm24DecreasingXCounterexample, hasNondegenerateEdges_thm24DecreasingXCounterexample,
    strictAnti_x_thm24DecreasingXCounterexample,
    isStrictConvexFinSeq_x_thm24DecreasingXCounterexample,
    isConvexFinSeq_x_thm24DecreasingXCounterexample,
    strictAnti_y_thm24DecreasingXCounterexample,
    sub_y_nonpos_thm24DecreasingXCounterexample,
    antitone_y_thm24DecreasingXCounterexample,
    isStrictConvexFinSeq_y_thm24DecreasingXCounterexample,
    isConvexFinSeq_y_thm24DecreasingXCounterexample,
    apply_two_eq_combo_thm24DecreasingXCounterexample,
    apply_two_notMem_extremePoints_thm24DecreasingXCounterexample,
    not_isWeaklyConvex_thm24DecreasingXCounterexample,
    not_isStrictlyConvex_thm24DecreasingXCounterexample⟩

end ConvexAbscissaCounterexample

open Polygon

/-! ### 4. Convex polygons from monotonic convex/concave coordinate sequences -/

section MonotoneCoordinatePolygons

/-- A finite sequence `u : Fin n → ℝ` is nonincreasing (`Antitone`) if and only if every
consecutive difference `u ⟨i + 1, hi⟩ - u ⟨i, _⟩` is nonpositive. -/
theorem antitone_fin_iff_sub_nonpos {n : ℕ} {u : Fin n → ℝ} :
    Antitone u ↔ ∀ (i : ℕ) (hi : i + 1 < n), u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ ≤ 0 := by
  rw [show Antitone u ↔ Monotone (fun i : Fin n ↦ -u i) from
    ⟨fun h a b hab ↦ neg_le_neg (h hab), fun h a b hab ↦ neg_le_neg_iff.mp (h hab)⟩,
    monotone_fin_iff_le_succ]
  exact forall₂_congr fun i hi ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- If `3 ≤ n` and `P : Polygon (EuclideanSpace ℝ (Fin 2)) n` has strictly increasing, sequentially
concave abscissae and nondecreasing, sequentially convex ordinates, then `P` is weakly positively
convex under `stdPlaneOrientation` and its boundary lies in
`lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)`. -/
theorem isWeaklyPosConvex_of_strictMono_isConcaveFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conc : IsConcaveFinSeq (fun i : Fin n ↦ P i 0))
    (hy_mono : Monotone (fun i : Fin n ↦ P i 1))
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) :
    P.IsWeaklyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hslope := slope_le_of_strictMono_isConcaveFinSeq hx_mono hx_conc hy_mono hy_conv
  exact ⟨(isWeaklyPosConvex_iff_slope_mono hn hx_mono).mpr hslope,
    ((isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono hn hx_mono).mpr
      hslope).2⟩

/-- Unoriented weak convexity corollary of
`EuclideanGeometry.isWeaklyPosConvex_of_strictMono_isConcaveFinSeq`. -/
theorem isWeaklyConvex_of_strictMono_isConcaveFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conc : IsConcaveFinSeq (fun i : Fin n ↦ P i 0))
    (hy_mono : Monotone (fun i : Fin n ↦ P i 1))
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) :
    IsWeaklyConvex stdPlaneOrientation P ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  obtain ⟨hpos, hb⟩ :=
    isWeaklyPosConvex_of_strictMono_isConcaveFinSeq hn hx_mono hx_conc hy_mono hy_conv
  exact ⟨isWeaklyConvex_of_isWeaklyPosConvex hpos, hb⟩

/-- Strict two-dimensional `n`-gon theorem for strictly increasing, strictly concave abscissae and
strictly increasing, convex ordinates (`3 ≤ n`). -/
theorem isStrictlyPosConvex_of_strictMono_isStrictConcaveFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conc : IsStrictConcaveFinSeq (fun i : Fin n ↦ P i 0))
    (hy_mono : StrictMono (fun i : Fin n ↦ P i 1))
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) :
    P.IsStrictlyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hslope := slope_lt_of_strictMono_isStrictConcaveFinSeq hx_mono hx_conc hy_mono hy_conv
  exact ⟨(isStrictlyPosConvex_iff_slope_strictMono hn hx_mono).mpr hslope,
    ((isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono hn hx_mono).mpr
      hslope).2⟩

/-- Strict two-dimensional `n`-gon theorem for strictly increasing, concave abscissae and
nondecreasing, strictly convex ordinates (`3 ≤ n`). -/
theorem isStrictlyPosConvex_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conc : IsConcaveFinSeq (fun i : Fin n ↦ P i 0))
    (hy_mono : Monotone (fun i : Fin n ↦ P i 1))
    (hy_conv : IsStrictConvexFinSeq (fun i : Fin n ↦ P i 1)) :
    P.IsStrictlyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hslope :=
    slope_lt_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq hx_mono hx_conc hy_mono hy_conv
  exact ⟨(isStrictlyPosConvex_iff_slope_strictMono hn hx_mono).mpr hslope,
    ((isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono hn hx_mono).mpr
      hslope).2⟩

/-- If `3 ≤ n` and `P : Polygon (EuclideanSpace ℝ (Fin 2)) n` has strictly increasing, sequentially
convex abscissae and sequentially convex ordinates with `P ⟨i + 1, hi⟩ 1 - P ⟨i, _⟩ 1 ≤ 0` for all
`i + 1 < n`, then `P` is weakly positively convex under `stdPlaneOrientation` and its boundary lies
in `lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)`. -/
theorem isWeaklyPosConvex_of_strictMono_isConvexFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 0))
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1))
    (hy_nonpos : ∀ (i : ℕ) (hi : i + 1 < n), P ⟨i + 1, hi⟩ 1 - P ⟨i, by omega⟩ 1 ≤ 0) :
    P.IsWeaklyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hy_anti : Antitone (fun i : Fin n ↦ P i 1) := antitone_fin_iff_sub_nonpos.mpr hy_nonpos
  have hslope := slope_le_of_strictMono_isConvexFinSeq hx_mono hx_conv hy_anti hy_conv
  exact ⟨(isWeaklyPosConvex_iff_slope_mono hn hx_mono).mpr hslope,
    ((isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono hn hx_mono).mpr
      hslope).2⟩

/-- `Antitone`-ordinate companion to
`EuclideanGeometry.isWeaklyPosConvex_of_strictMono_isConvexFinSeq`. -/
theorem isWeaklyPosConvex_of_strictMono_isConvexFinSeq_antitone {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 0))
    (hy_anti : Antitone (fun i : Fin n ↦ P i 1))
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) :
    P.IsWeaklyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) :=
  isWeaklyPosConvex_of_strictMono_isConvexFinSeq hn hx_mono hx_conv hy_conv
    (antitone_fin_iff_sub_nonpos.mp hy_anti)

/-- Strict two-dimensional `n`-gon theorem for strictly increasing, strictly convex abscissae and
strictly decreasing, convex ordinates (`3 ≤ n`). -/
theorem isStrictlyPosConvex_of_strictMono_isStrictConvexFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conv : IsStrictConvexFinSeq (fun i : Fin n ↦ P i 0))
    (hy_anti : StrictAnti (fun i : Fin n ↦ P i 1))
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) :
    P.IsStrictlyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hslope := slope_lt_of_strictMono_isStrictConvexFinSeq hx_mono hx_conv hy_anti hy_conv
  exact ⟨(isStrictlyPosConvex_iff_slope_strictMono hn hx_mono).mpr hslope,
    ((isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono hn hx_mono).mpr
      hslope).2⟩

/-- Strict two-dimensional `n`-gon theorem for strictly increasing, convex abscissae and
nonincreasing, strictly convex ordinates (`3 ≤ n`). -/
theorem isStrictlyPosConvex_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hx_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 0))
    (hy_conv : IsStrictConvexFinSeq (fun i : Fin n ↦ P i 1))
    (hy_nonpos : ∀ (i : ℕ) (hi : i + 1 < n), P ⟨i + 1, hi⟩ 1 - P ⟨i, by omega⟩ 1 ≤ 0) :
    P.IsStrictlyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hy_anti : Antitone (fun i : Fin n ↦ P i 1) := antitone_fin_iff_sub_nonpos.mpr hy_nonpos
  have hslope :=
    slope_lt_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq hx_mono hx_conv hy_anti hy_conv
  exact ⟨(isStrictlyPosConvex_iff_slope_strictMono hn hx_mono).mpr hslope,
    ((isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono hn hx_mono).mpr
      hslope).2⟩

end MonotoneCoordinatePolygons

/-! ### 5. General unimodal-ordinate convex-then-concave abscissa theorem -/

section UnimodalOrdinatePolygons

private lemma areaForm_interior_nonneg_iff' {p q z : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0) :
    0 ≤ stdPlaneOrientation.areaForm (q - p) (z - p) ↔
      p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (z 0 - p 0) ≤ z 1 := by
  rw [stdPlaneOrientation_areaForm_apply]; simp only [PiLp.sub_apply]
  rw [sub_nonneg, mul_comm (q 0 - p 0), ← div_le_iff₀ (sub_pos.mpr hpq), mul_div_right_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma prefix_flat_then_strictMono_of_monotone_isConvexFinSubseq {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx_mono : Monotone x) {m : Fin n}
    (hx_conv : IsConvexFinSubseq x ⟨0, hn⟩ m) :
    ∃ a : Fin n, a ≤ m ∧ (∀ k : Fin n, k ≤ a → x k = x ⟨0, hn⟩) ∧
      ∀ (r : ℕ) (hr : r + 1 ≤ m.val), a.val ≤ r → x ⟨r, by omega⟩ < x ⟨r + 1, by omega⟩ := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r ≤ m ∧ x r = x ⟨0, hn⟩)
  have hS_ne : S.Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.zero_le _), rfl⟩⟩
  let a : Fin n := S.max' hS_ne
  obtain ⟨-, ham, hxa⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  refine ⟨a, ham, fun k hka ↦
    le_antisymm ((hx_mono hka).trans hxa.le) (hx_mono (Fin.le_def.mpr (Nat.zero_le _))),
    fun r hr har ↦ ?_⟩
  have hle : x ⟨r, by omega⟩ ≤ x ⟨r + 1, by omega⟩ := hx_mono (Fin.le_def.mpr (Nat.le_succ r))
  refine hle.lt_of_ne fun heq ↦ ?_
  have hconst : ∀ (d : ℕ) (hd : d ≤ r + 1), x ⟨d, by omega⟩ = x ⟨0, hn⟩ := fun d ↦ by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hsub := hx_conv.sub_le_sub (Nat.zero_le d) (Nat.lt_succ_iff.mp hd) hr
      have hnonneg : 0 ≤ x ⟨d + 1, by omega⟩ - x ⟨d, by omega⟩ :=
        sub_nonneg.mpr (hx_mono (Fin.le_def.mpr (Nat.le_succ d)))
      have hstep : x ⟨d + 1, by omega⟩ = x ⟨d, by omega⟩ := by linarith
      exact hstep.trans (ih (by omega))
  have hmem : (⟨r + 1, by omega⟩ : Fin n) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hr, hconst (r + 1) le_rfl⟩
  have hmax : (⟨r + 1, by omega⟩ : Fin n) ≤ a := Finset.le_max' S _ hmem
  rw [Fin.le_def] at hmax; dsimp at hmax; omega

private lemma strictMono_then_suffix_flat_of_monotone_isConcaveFinSubseq {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx_mono : Monotone x) {m : Fin n}
    (hx_conc : IsConcaveFinSubseq x m ⟨n - 1, by omega⟩) :
    ∃ b : Fin n, m ≤ b ∧ (∀ k : Fin n, b ≤ k → x k = x ⟨n - 1, by omega⟩) ∧
      ∀ (r : ℕ), m.val ≤ r → (hrb : r < b.val) → x ⟨r, by omega⟩ < x ⟨r + 1, by omega⟩ := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ m ≤ r ∧ x r = x last)
  have hS_ne : S.Nonempty := ⟨last, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp [last]; have := m.isLt; omega), rfl⟩⟩
  let b : Fin n := S.min' hS_ne
  obtain ⟨-, hmb, hxb⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  refine ⟨b, hmb, fun k hbk ↦ le_antisymm
    (hx_mono (Fin.le_def.mpr (by dsimp [last]; have := k.isLt; omega)))
    (hxb.symm.le.trans (hx_mono hbk)), fun r hmr hrb ↦ ?_⟩
  have hb_lt := b.isLt
  have hle : x ⟨r, by omega⟩ ≤ x ⟨r + 1, by omega⟩ := hx_mono (Fin.le_def.mpr (Nat.le_succ r))
  refine hle.lt_of_ne fun heq ↦ ?_
  have hconst : ∀ (d : ℕ) (hd : r + d < n), x ⟨r + d, hd⟩ = x ⟨r, by omega⟩ := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hsub := hx_conc.sub_le_sub hmr (Nat.le_add_right r d)
        (show r + d + 1 ≤ last.val by dsimp [last]; omega)
      have hnonneg : 0 ≤ x ⟨r + d + 1, hd⟩ - x ⟨r + d, by omega⟩ :=
        sub_nonneg.mpr (hx_mono (Fin.le_def.mpr (Nat.le_succ (r + d))))
      have hstep : x ⟨r + d + 1, hd⟩ = x ⟨r + d, by omega⟩ := by linarith
      exact hstep.trans (ih (by omega))
  have hlast_eq : x last = x ⟨r, by omega⟩ := by
    simpa [last, show r + (n - 1 - r) = n - 1 by omega] using hconst (n - 1 - r) (by omega)
  have hmem : (⟨r, by omega⟩ : Fin n) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hmr, hlast_eq.symm⟩
  have hmin : b ≤ ⟨r, by omega⟩ := Finset.min'_le S _ hmem
  rw [Fin.le_def] at hmin; dsimp at hmin; omega

private lemma chord_le_chord_of_mem_Icc {x₀ x₁ z ya yb y₀ y₁ : ℝ} (hx : x₀ < x₁)
    (hz : z ∈ Icc x₀ x₁) (hya : ya ≤ y₀) (hyb : yb ≤ y₁) :
    ya + ((z - x₀) / (x₁ - x₀)) * (yb - ya) ≤ y₀ + ((z - x₀) / (x₁ - x₀)) * (y₁ - y₀) := by
  have hden : 0 < x₁ - x₀ := sub_pos.mpr hx
  set t : ℝ := (z - x₀) / (x₁ - x₀)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hden.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith [hz.2]))
  nlinarith [show ya + t * (yb - ya) = (1 - t) * ya + t * yb by ring,
    show y₀ + t * (y₁ - y₀) = (1 - t) * y₀ + t * y₁ by ring]

/-- If `P : Polygon (EuclideanSpace ℝ (Fin 2)) n` (`3 ≤ n`) consists of `n` distinct points whose
ordinates form a convex sequence minimized at `m` and whose abscissae are nondecreasing, convex on
`[0, m]`, and concave on `[m, n - 1]`, then `P` is weakly positively convex under
`stdPlaneOrientation`. -/
theorem isWeaklyPosConvex_of_isMin_finSubseq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hinj : Function.Injective P)
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) {m : Fin n}
    (hy_min : ∀ i : Fin n, P m 1 ≤ P i 1)
    (hx_mono : Monotone (fun i : Fin n ↦ P i 0))
    (hx_conv : IsConvexFinSubseq (fun i : Fin n ↦ P i 0) ⟨0, by omega⟩ m)
    (hx_conc : IsConcaveFinSubseq (fun i : Fin n ↦ P i 0) m ⟨n - 1, by omega⟩) :
    P.IsWeaklyPosConvex stdPlaneOrientation := by
  have hnd : P.HasNondegenerateEdges := hasNondegenerateEdges_of_injective (by omega) hinj
  have h0_le_last : (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (Nat.zero_le _)
  rcases eq_or_lt_of_le (hx_mono h0_le_last) with hx_eq | hx_span
  · refine ⟨hnd, fun i k ↦ ?_⟩
    have hxu : ∀ u : Fin n, P u 0 = P ⟨0, by omega⟩ 0 := fun u ↦ le_antisymm
      ((hx_mono (Fin.le_def.mpr (by dsimp; have := u.isLt; omega))).trans hx_eq.symm.le)
      (hx_mono (Fin.le_def.mpr (Nat.zero_le _)))
    rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply]
    simp only [PiLp.sub_apply, hxu (finRotate n i), hxu i, hxu k, sub_self, zero_mul, mul_zero,
      le_rfl]
  · obtain ⟨hy_anti, hy_mono⟩ := hy_conv.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin hy_min
    obtain ⟨a, ham, ha_flat, ha_strict⟩ :=
      prefix_flat_then_strictMono_of_monotone_isConvexFinSubseq (by omega) hx_mono hx_conv
    obtain ⟨b, hmb, hb_flat, hb_strict⟩ :=
      strictMono_then_suffix_flat_of_monotone_isConcaveFinSubseq (by omega) hx_mono hx_conc
    have hxa : P a 0 = P ⟨0, by omega⟩ 0 := ha_flat a le_rfl
    have hxb : P b 0 = P ⟨n - 1, by omega⟩ 0 := hb_flat b le_rfl
    have hab : a.val < b.val := by
      have hle : a.val ≤ b.val := Fin.le_def.mp (ham.trans hmb)
      exact lt_of_le_of_ne hle fun heq ↦ hx_span.ne (hxa.symm.trans ((Fin.ext heq) ▸ hxb))
    have hstep_lt : ∀ (r : ℕ), a.val ≤ r → (hrb : r < b.val) →
        P ⟨r, by have := b.isLt; omega⟩ 0 < P ⟨r + 1, by have := b.isLt; omega⟩ 0 := fun r har hrb ↦
      if hrm : r < m.val then ha_strict r (by omega) har
      else hb_strict r (by omega) hrb
    let N : ℕ := b.val - a.val - 1
    have haN : a.val + (N + 1) = b.val := by dsimp [N]; omega
    let idx (j : Fin (N + 2)) : Fin n := ⟨a.val + j.val, by have := j.isLt; have := b.isLt; omega⟩
    let qx : Fin (N + 2) → ℝ := fun j ↦ P (idx j) 0
    let qy : Fin (N + 2) → ℝ := fun j ↦ P (idx j) 1
    have hqx : StrictMono qx := strictMono_fin_iff_lt_succ.mpr fun j hj ↦
      hstep_lt (a.val + j) (Nat.le_add_right _ _) (by omega)
    let m' : Fin (N + 2) := ⟨m.val - a.val, by
      have := Fin.le_def.mp ham; have := Fin.le_def.mp hmb; omega⟩
    have hm'_eq : idx m' = m := Fin.ext (by dsimp [idx, m']; have := Fin.le_def.mp ham; omega)
    have hqy_conv : IsConvexFinSeq qy := (isConvexFinSeq_def _).mpr fun j hj ↦ by
      dsimp [qy, idx]; simpa only [Nat.add_assoc] using
        (isConvexFinSeq_def _).mp hy_conv (a.val + j) (by have := b.isLt; omega)
    have hqy_min : ∀ j : Fin (N + 2), qy m' ≤ qy j := fun j ↦ by
      dsimp [qy]; rw [hm'_eq]; exact hy_min _
    have hqx_conv : IsConvexFinSubseq qx ⟨0, Nat.succ_pos (N + 1)⟩ m' :=
      (isConvexFinSubseq_def _ _ _).mpr fun j hj ↦ by
        dsimp [qx, idx]; simpa only [Nat.add_assoc] using
          (isConvexFinSubseq_def _ _ _).mp hx_conv (a.val + j)
            ⟨Nat.zero_le _, by dsimp [m'] at hj; omega⟩
    have hqx_conc : IsConcaveFinSubseq qx m' ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ :=
      (isConcaveFinSubseq_def _ _ _).mpr fun j hj ↦ by
        dsimp [qx, idx]; simpa only [Nat.add_assoc] using
          (isConcaveFinSubseq_def _ _ _).mp hx_conc (a.val + j)
            ⟨by dsimp [m'] at hj; omega, show a.val + j + 2 ≤ n - 1 by
              have := b.isLt; dsimp at hj; omega⟩
    have hqmono : Monotone (nodalSlope qx qy) := monotone_fin_iff_le_succ.mpr fun j hj ↦ by
      simp only [nodalSlope_def]
      exact slope_le_of_isMin_finSubseq (Nat.succ_pos (N + 1)) hqx hqy_conv hqy_min hqx_conv
        hqx_conc j (by omega)
    have hqx0 : qx 0 = P ⟨0, by omega⟩ 0 := by dsimp [qx, idx]; simpa using hxa
    have hqxl : qx (Fin.last (N + 1)) = P ⟨n - 1, by omega⟩ 0 := by
      dsimp [qx, idx]; simp only [haN]; simpa using hxb
    have hya_le : ∀ k : Fin n, k ≤ a → P a 1 ≤ P k 1 := fun k hka ↦
      hy_anti (mem_Iic.mpr (hka.trans ham)) (mem_Iic.mpr ham) hka
    have hyb_le : ∀ k : Fin n, b ≤ k → P b 1 ≤ P k 1 := fun k hbk ↦
      hy_mono (mem_Ici.mpr hmb) (mem_Ici.mpr (hmb.trans hbk)) hbk
    have hf_le_vertex : ∀ k : Fin n, TauCeti.polygonalInterp qx qy (P k 0) ≤ P k 1 := fun k ↦ by
      by_cases hka : k.val < a.val
      · have hk_le_a : k ≤ a := Fin.le_def.mpr hka.le
        rw [ha_flat k hk_le_a, ← hqx0, TauCeti.polygonalInterp_node hqx qy 0]
        simpa [qy, idx] using hya_le k hk_le_a
      · by_cases hkb : b.val < k.val
        · have hb_le_k : b ≤ k := Fin.le_def.mpr hkb.le
          rw [hb_flat k hb_le_k, ← hqxl, TauCeti.polygonalInterp_node hqx qy (Fin.last (N + 1))]
          dsimp [qy, idx]; simp only [haN, Fin.eta]; exact hyb_le k hb_le_k
        · let j : Fin (N + 2) := ⟨k.val - a.val, by omega⟩
          have hj_eq : idx j = k := Fin.ext (by dsimp [idx, j]; omega)
          rw [← congrArg (fun u ↦ P u 0) hj_eq, TauCeti.polygonalInterp_node hqx qy j]
          exact (congrArg (fun u ↦ P u 1) hj_eq).le
    refine ⟨hnd, fun i k ↦ ?_⟩
    have hk_Icc : P k 0 ∈ Icc (qx 0) (qx (Fin.last (N + 1))) := by
      rw [hqx0, hqxl]
      exact ⟨hx_mono (Fin.le_def.mpr (Nat.zero_le _)),
        hx_mono (Fin.le_def.mpr (by dsimp; have := k.isLt; omega))⟩
    by_cases hi_last : i.val = n - 1
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega),
        closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega) hx_span,
        mem_lowerChordHalfPlane_iff]
      by_cases hka : k.val ≤ a.val
      · have hk_le_a : k ≤ a := Fin.le_def.mpr hka
        rw [ha_flat k hk_le_a, sub_self, zero_div, zero_mul, add_zero]
        exact hy_anti (mem_Iic.mpr (Fin.le_def.mpr (Nat.zero_le _)))
          (mem_Iic.mpr (hk_le_a.trans ham)) (Fin.le_def.mpr (Nat.zero_le _))
      · by_cases hkb : b.val ≤ k.val
        · have hb_le_k : b ≤ k := Fin.le_def.mpr hkb
          rw [hb_flat k hb_le_k, div_self (sub_pos.mpr hx_span).ne', one_mul]
          have hk_last : k ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; have := k.isLt; omega)
          linarith [hy_mono (mem_Ici.mpr (hmb.trans hb_le_k))
            (mem_Ici.mpr (hmb.trans (hb_le_k.trans hk_last))) hk_last]
        · let j : Fin (N + 2) := ⟨k.val - a.val, by omega⟩
          have hj_eq : idx j = k := Fin.ext (by dsimp [idx, j]; omega)
          have hfk : TauCeti.polygonalInterp qx qy (P k 0) = P k 1 := by
            rw [← congrArg (fun u ↦ P u 0) hj_eq, TauCeti.polygonalInterp_node hqx qy j]
            exact congrArg (fun u ↦ P u 1) hj_eq
          have hch := polygonalInterp_le_chord hqx hqmono hk_Icc
          rw [hfk, hqx0, hqxl, show qy 0 = P a 1 by simp [qy, idx],
            show qy (Fin.last (N + 1)) = P b 1 by dsimp [qy, idx]; simp only [haN, Fin.eta]] at hch
          exact hch.trans (chord_le_chord_of_mem_Icc hx_span (by rwa [hqx0, hqxl] at hk_Icc)
            (hya_le ⟨0, by omega⟩ (Fin.le_def.mpr (Nat.zero_le _)))
            (hyb_le ⟨n - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; have := b.isLt; omega))))
    · have hi_lt : i.val + 1 < n := by have := i.isLt; omega
      let i' : Fin n := ⟨i.val + 1, hi_lt⟩
      have hrot : finRotate n i = i' := by
        simpa only [Fin.eta] using finRotate_of_add_one_lt hi_lt
      by_cases hia : i.val < a.val
      · have hi_le_a : i ≤ a := Fin.le_def.mpr hia.le
        have hi'_le_a : i' ≤ a := Fin.le_def.mpr hia
        have hxi : P i 0 = P ⟨0, by omega⟩ 0 := ha_flat i hi_le_a
        have hxi' : P i' 0 = P ⟨0, by omega⟩ 0 := ha_flat i' hi'_le_a
        have hy_le : P i' 1 ≤ P i 1 :=
          hy_anti (mem_Iic.mpr (hi_le_a.trans ham)) (mem_Iic.mpr (hi'_le_a.trans ham))
            (Fin.le_def.mpr (Nat.le_succ i.val))
        have hy_lt : P i' 1 < P i 1 := hy_le.lt_of_ne fun hy_eq ↦ hnd i (by
          rw [hrot]; ext c; fin_cases c; exacts [hxi.trans hxi'.symm, hy_eq.symm])
        rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot, vsub_eq_sub,
          vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
        simp only [PiLp.sub_apply, hxi, hxi', sub_self, zero_mul, zero_sub]
        nlinarith [hx_mono (show (⟨0, by omega⟩ : Fin n) ≤ k from Fin.le_def.mpr (Nat.zero_le _))]
      · by_cases hib : b.val ≤ i.val
        · have hb_le_i : b ≤ i := Fin.le_def.mpr hib
          have hb_le_i' : b ≤ i' := Fin.le_def.mpr (by dsimp [i']; omega)
          have hxi : P i 0 = P ⟨n - 1, by omega⟩ 0 := hb_flat i hb_le_i
          have hxi' : P i' 0 = P ⟨n - 1, by omega⟩ 0 := hb_flat i' hb_le_i'
          have hy_le : P i 1 ≤ P i' 1 :=
            hy_mono (mem_Ici.mpr (hmb.trans hb_le_i)) (mem_Ici.mpr (hmb.trans hb_le_i'))
              (Fin.le_def.mpr (Nat.le_succ i.val))
          have hy_lt : P i 1 < P i' 1 := hy_le.lt_of_ne fun hy_eq ↦ hnd i (by
            rw [hrot]; ext c; fin_cases c; exacts [hxi.trans hxi'.symm, hy_eq])
          rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot, vsub_eq_sub,
            vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
          simp only [PiLp.sub_apply, hxi, hxi', sub_self, zero_mul, zero_sub]
          nlinarith [hx_mono (show k ≤ (⟨n - 1, by omega⟩ : Fin n) from
            Fin.le_def.mpr (by dsimp; have := k.isLt; omega))]
        · let j : Fin (N + 1) := ⟨i.val - a.val, by omega⟩
          have hj_lt : P i 0 < P i' 0 := by
            simpa only [Fin.eta] using hstep_lt i.val (by omega) (by omega)
          rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot, vsub_eq_sub,
            vsub_eq_sub, areaForm_interior_nonneg_iff' hj_lt]
          have hsup := nodal_line_le_polygonalInterp hqx hqmono j hk_Icc
          rw [nodalSlope_def] at hsup; dsimp only [qx, qy, idx] at hsup
          rw [show (⟨a.val + j.castSucc.val, by omega⟩ : Fin n) = i from
              Fin.ext (by dsimp [j]; omega),
            show (⟨a.val + j.succ.val, by omega⟩ : Fin n) = i' from
              Fin.ext (by dsimp [j, i']; omega)] at hsup
          exact hsup.trans (hf_le_vertex k)

/-- Unoriented weak convexity corollary of
`EuclideanGeometry.isWeaklyPosConvex_of_isMin_finSubseq`. -/
theorem isWeaklyConvex_of_isMin_finSubseq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hinj : Function.Injective P)
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) {m : Fin n}
    (hy_min : ∀ i : Fin n, P m 1 ≤ P i 1)
    (hx_mono : Monotone (fun i : Fin n ↦ P i 0))
    (hx_conv : IsConvexFinSubseq (fun i : Fin n ↦ P i 0) ⟨0, by omega⟩ m)
    (hx_conc : IsConcaveFinSubseq (fun i : Fin n ↦ P i 0) m ⟨n - 1, by omega⟩) :
    IsWeaklyConvex stdPlaneOrientation P :=
  isWeaklyConvex_of_isWeaklyPosConvex
    (isWeaklyPosConvex_of_isMin_finSubseq hn hinj hy_conv hy_min hx_mono hx_conv hx_conc)

/-- Under the hypotheses of `EuclideanGeometry.isWeaklyPosConvex_of_isMin_finSubseq` with non-zero
horizontal span `P ⟨0, _⟩ 0 < P ⟨n - 1, _⟩ 0`, `P.boundary ℝ` lies in
`lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)`. -/
theorem boundary_subset_lowerChordHalfPlane_of_isMin_finSubseq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hinj : Function.Injective P)
    (hy_conv : IsConvexFinSeq (fun i : Fin n ↦ P i 1)) {m : Fin n}
    (hy_min : ∀ i : Fin n, P m 1 ≤ P i 1)
    (hx_mono : Monotone (fun i : Fin n ↦ P i 0))
    (hx_conv : IsConvexFinSubseq (fun i : Fin n ↦ P i 0) ⟨0, by omega⟩ m)
    (hx_conc : IsConcaveFinSubseq (fun i : Fin n ↦ P i 0) m ⟨n - 1, by omega⟩)
    (hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0) :
    P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hpos := isWeaklyPosConvex_of_isMin_finSubseq hn hinj hy_conv hy_min hx_mono hx_conv hx_conc
  refine (P.boundary_subset_hull ℝ).trans ?_
  rw [← closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega) hx_span]
  exact (Polygon.hull_subset_iInter_closedEdgeHalfPlane hpos).trans
    (iInter_subset (fun j : Fin n ↦ P.closedEdgeHalfPlane stdPlaneOrientation j) ⟨n - 1, by omega⟩)

/-- Strict consecutive discrete slope inequality when `y : Fin n → ℝ` (`0 < n`) is strictly convex
with global minimizer `m`, while `x : Fin n → ℝ` is strictly increasing, convex on `[0, m]`, and
concave on `[m, n - 1]`. -/
theorem slope_lt_of_strictMono_isMin_finSubseq {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx_mono : StrictMono x) {m : Fin n} (hy_conv : IsStrictConvexFinSeq y)
    (hy_min : ∀ k : Fin n, y m ≤ y k)
    (hx_conv : IsConvexFinSubseq x ⟨0, hn⟩ m)
    (hx_conc : IsConcaveFinSubseq x m ⟨n - 1, by omega⟩)
    (i : ℕ) (hi : i + 2 < n) :
    (y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) <
      (y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩) /
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := by
  have hdx₁ : 0 < x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩ :=
    sub_pos.mpr (hx_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
  have hdx₂ : 0 < x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩ :=
    sub_pos.mpr (hx_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))))
  have hy_lt := (isStrictConvexFinSeq_def y).mp hy_conv i hi
  obtain ⟨hy_anti, hy_mono⟩ :=
    hy_conv.isConvexFinSeq.antitoneOn_Iic_and_monotoneOn_Ici_of_isMin hy_min
  by_cases hleft : i + 2 ≤ m.val
  · have hdy₂ : y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩ ≤ 0 := sub_nonpos.mpr
      (hy_anti (mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)))
        (mem_Iic.mpr (Fin.le_def.mpr hleft)) (Fin.le_def.mpr (Nat.le_succ (i + 1))))
    have hx_le := (isConvexFinSubseq_def x ⟨0, hn⟩ m).mp hx_conv i ⟨Nat.zero_le i, hleft⟩
    rw [div_lt_div_iff₀ hdx₁ hdx₂]
    have hmul : (-(y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩)) * (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) <
        (-(y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩)) * (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr hdy₂))
        (mul_lt_mul_of_pos_right (by linarith) hdx₂)
    linarith
  · by_cases hmid : i + 1 = m.val
    · have hm_eq : (⟨i + 1, by omega⟩ : Fin n) = m := Fin.ext hmid
      have hdy₁ : y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩ ≤ 0 := by
        rw [hm_eq]; exact sub_nonpos.mpr (hy_min ⟨i, by omega⟩)
      have hdy₂ : 0 ≤ y ⟨i + 2, hi⟩ - y ⟨i + 1, by omega⟩ := by
        rw [hm_eq]; exact sub_nonneg.mpr (hy_min ⟨i + 2, hi⟩)
      rcases eq_or_lt_of_le hdy₁ with hdy₁_eq | hdy₁_neg
      · rw [hdy₁_eq, zero_div]
        exact div_pos (by linarith) hdx₂
      · exact (div_neg_of_neg_of_pos hdy₁_neg hdx₁).trans_le (div_nonneg hdy₂ hdx₂.le)
    · have hdy₁ : 0 ≤ y ⟨i + 1, by omega⟩ - y ⟨i, by omega⟩ := sub_nonneg.mpr
        (hy_mono (mem_Ici.mpr (Fin.le_def.mpr (by dsimp; omega)))
          (mem_Ici.mpr (Fin.le_def.mpr (by dsimp; omega))) (Fin.le_def.mpr (Nat.le_succ i)))
      have hx_ge := (isConcaveFinSubseq_def x m ⟨n - 1, by omega⟩).mp hx_conc i
        ⟨by omega, show i + 2 ≤ n - 1 by omega⟩
      rw [div_lt_div_iff₀ hdx₁ hdx₂]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (by linarith) hdy₁)
        (mul_lt_mul_of_pos_right (by linarith) hdx₁)

/-- Strict two-dimensional `n`-gon theorem (`3 ≤ n`) when `P` has strictly increasing abscissae
that are convex on `[0, m]` and concave on `[m, n - 1]`, while the ordinates of `P` are strictly
sequentially convex with global minimizer `m`. -/
theorem isStrictlyPosConvex_of_strictMono_isMin_finSubseq {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_mono : StrictMono (fun i : Fin n ↦ P i 0))
    (hy_conv : IsStrictConvexFinSeq (fun i : Fin n ↦ P i 1)) {m : Fin n}
    (hy_min : ∀ i : Fin n, P m 1 ≤ P i 1)
    (hx_conv : IsConvexFinSubseq (fun i : Fin n ↦ P i 0) ⟨0, by omega⟩ m)
    (hx_conc : IsConcaveFinSubseq (fun i : Fin n ↦ P i 0) m ⟨n - 1, by omega⟩) :
    P.IsStrictlyPosConvex stdPlaneOrientation ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  have hslope :=
    slope_lt_of_strictMono_isMin_finSubseq (by omega) hx_mono hy_conv hy_min hx_conv hx_conc
  exact ⟨(isStrictlyPosConvex_iff_slope_strictMono hn hx_mono).mpr hslope,
    ((isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono hn hx_mono).mpr
      hslope).2⟩

end UnimodalOrdinatePolygons

/-! ### 6. Non-degenerate five-vertex intended-domain witness -/

section PentagonWitness

/-- Five-vertex strictly convex pentagon `((0, 4), (1, 1), (3, 0), (5, 1), (6, 4))` in
`EuclideanSpace ℝ (Fin 2)` whose ordinates are strictly sequentially convex with interior global
minimizer `m = 2` and whose strictly increasing abscissae are strictly convex on `[0, 2]` and
strictly concave on `[2, 4]`. -/
noncomputable def thm26PentagonWitness : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨![!₂[0, 4], !₂[1, 1], !₂[3, 0], !₂[5, 1], !₂[6, 4]]⟩

theorem thm26PentagonWitness_def :
    thm26PentagonWitness = ⟨![!₂[0, 4], !₂[1, 1], !₂[3, 0], !₂[5, 1], !₂[6, 4]]⟩ := by rfl

@[simp, grind =] theorem thm26PentagonWitness_zero : thm26PentagonWitness 0 = !₂[0, 4] := by rfl
@[simp, grind =] theorem thm26PentagonWitness_one : thm26PentagonWitness 1 = !₂[1, 1] := by rfl
@[simp, grind =] theorem thm26PentagonWitness_two : thm26PentagonWitness 2 = !₂[3, 0] := by rfl
@[simp, grind =] theorem thm26PentagonWitness_three : thm26PentagonWitness 3 = !₂[5, 1] := by rfl
@[simp, grind =] theorem thm26PentagonWitness_four : thm26PentagonWitness 4 = !₂[6, 4] := by rfl

/-- The abscissae of `Polygon.thm26PentagonWitness` are strictly increasing. -/
theorem strictMono_x_thm26PentagonWitness :
    StrictMono (fun i : Fin 5 ↦ thm26PentagonWitness i 0) :=
  strictMono_fin_iff_lt_succ.mpr fun i hi ↦ by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · change thm26PentagonWitness 0 0 < thm26PentagonWitness 1 0; simp
    · change thm26PentagonWitness 1 0 < thm26PentagonWitness 2 0; simp
    · change thm26PentagonWitness 2 0 < thm26PentagonWitness 3 0; simp; norm_num
    · change thm26PentagonWitness 3 0 < thm26PentagonWitness 4 0; simp; norm_num

/-- The ordinates of `Polygon.thm26PentagonWitness` are strictly sequentially convex. -/
theorem isStrictConvexFinSeq_y_thm26PentagonWitness :
    IsStrictConvexFinSeq (fun i : Fin 5 ↦ thm26PentagonWitness i 1) := by
  rw [isStrictConvexFinSeq_def]; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · change 2 * thm26PentagonWitness 1 1 <
      thm26PentagonWitness 0 1 + thm26PentagonWitness 2 1
    simp; norm_num
  · change 2 * thm26PentagonWitness 2 1 <
      thm26PentagonWitness 1 1 + thm26PentagonWitness 3 1
    simp
  · change 2 * thm26PentagonWitness 3 1 <
      thm26PentagonWitness 2 1 + thm26PentagonWitness 4 1
    simp; norm_num

/-- Vertex `2` (`(3, 0)`) minimizes the ordinates of `Polygon.thm26PentagonWitness`. -/
theorem apply_two_isMin_y_thm26PentagonWitness (i : Fin 5) :
    thm26PentagonWitness 2 1 ≤ thm26PentagonWitness i 1 := by
  fin_cases i <;> simp

/-- The abscissae of `Polygon.thm26PentagonWitness` are sequentially convex on `[0, 2]`. -/
theorem isConvexFinSubseq_x_thm26PentagonWitness :
    IsConvexFinSubseq (fun i : Fin 5 ↦ thm26PentagonWitness i 0) 0 2 := by
  rw [isConvexFinSubseq_def]; intro i ⟨_, hi2⟩
  obtain rfl : i = 0 := by change i + 2 ≤ 2 at hi2; omega
  change 2 * thm26PentagonWitness 1 0 ≤ thm26PentagonWitness 0 0 + thm26PentagonWitness 2 0
  simp; norm_num

/-- The abscissae of `Polygon.thm26PentagonWitness` are sequentially concave on `[2, 4]`. -/
theorem isConcaveFinSubseq_x_thm26PentagonWitness :
    IsConcaveFinSubseq (fun i : Fin 5 ↦ thm26PentagonWitness i 0) 2 4 := by
  rw [isConcaveFinSubseq_def]; intro i ⟨hi1, hi2⟩
  obtain rfl : i = 2 := by change 2 ≤ i at hi1; change i + 2 ≤ 4 at hi2; omega
  change thm26PentagonWitness 2 0 + thm26PentagonWitness 4 0 ≤ 2 * thm26PentagonWitness 3 0
  simp; norm_num

/-- `Polygon.thm26PentagonWitness` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_thm26PentagonWitness :
    thm26PentagonWitness.IsStrictlyPosConvex stdPlaneOrientation :=
  (isStrictlyPosConvex_of_strictMono_isMin_finSubseq (by decide)
    strictMono_x_thm26PentagonWitness isStrictConvexFinSeq_y_thm26PentagonWitness
    apply_two_isMin_y_thm26PentagonWitness isConvexFinSubseq_x_thm26PentagonWitness
    isConcaveFinSubseq_x_thm26PentagonWitness).1

/-- The boundary of `Polygon.thm26PentagonWitness` lies in the lower chord half-plane bounded by
vertices `0` and `4`. -/
theorem boundary_subset_lowerChordHalfPlane_thm26PentagonWitness :
    thm26PentagonWitness.boundary ℝ ⊆
      lowerChordHalfPlane (thm26PentagonWitness 0) (thm26PentagonWitness 4) :=
  (isStrictlyPosConvex_of_strictMono_isMin_finSubseq (by decide)
    strictMono_x_thm26PentagonWitness isStrictConvexFinSeq_y_thm26PentagonWitness
    apply_two_isMin_y_thm26PentagonWitness isConvexFinSubseq_x_thm26PentagonWitness
    isConcaveFinSubseq_x_thm26PentagonWitness).2

/-- Joint intended-domain specification for `Polygon.thm26PentagonWitness`. -/
theorem thm26PentagonWitness_spec :
    Function.Injective thm26PentagonWitness ∧
      StrictMono (fun i : Fin 5 ↦ thm26PentagonWitness i 0) ∧
      Monotone (fun i : Fin 5 ↦ thm26PentagonWitness i 0) ∧
      IsStrictConvexFinSeq (fun i : Fin 5 ↦ thm26PentagonWitness i 1) ∧
      IsConvexFinSeq (fun i : Fin 5 ↦ thm26PentagonWitness i 1) ∧
      (∀ i : Fin 5, thm26PentagonWitness 2 1 ≤ thm26PentagonWitness i 1) ∧
      IsConvexFinSubseq (fun i : Fin 5 ↦ thm26PentagonWitness i 0) 0 2 ∧
      IsConcaveFinSubseq (fun i : Fin 5 ↦ thm26PentagonWitness i 0) 2 4 ∧
      thm26PentagonWitness.IsStrictlyPosConvex stdPlaneOrientation ∧
      (thm26PentagonWitness.hull ℝ).extremePoints ℝ = thm26PentagonWitness.vertexSet ∧
      0 < thm26PentagonWitness.signedArea stdPlaneOrientation ∧
      thm26PentagonWitness.boundary ℝ ⊆
        lowerChordHalfPlane (thm26PentagonWitness 0) (thm26PentagonWitness 4) :=
  ⟨isStrictlyPosConvex_thm26PentagonWitness.injective,
    strictMono_x_thm26PentagonWitness,
    strictMono_x_thm26PentagonWitness.monotone,
    isStrictConvexFinSeq_y_thm26PentagonWitness,
    isStrictConvexFinSeq_y_thm26PentagonWitness.isConvexFinSeq,
    apply_two_isMin_y_thm26PentagonWitness,
    isConvexFinSubseq_x_thm26PentagonWitness,
    isConcaveFinSubseq_x_thm26PentagonWitness,
    isStrictlyPosConvex_thm26PentagonWitness,
    isStrictlyPosConvex_thm26PentagonWitness.extremePoints_hull,
    isStrictlyPosConvex_thm26PentagonWitness.signedArea_pos,
    boundary_subset_lowerChordHalfPlane_thm26PentagonWitness⟩

end PentagonWitness

end Papers.arxiv_2404_12095
