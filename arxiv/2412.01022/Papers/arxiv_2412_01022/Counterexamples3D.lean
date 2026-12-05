module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana M. Osipchuk, "On weakly $1$-convex
   and weakly $1$-semiconvex sets", arXiv:2412.01022, https://arxiv.org/abs/2412.01022. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2412_01022.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Dimensional Weakly $1$-Convex and Weakly $1$-Semiconvex Counterexamples

Formalizes the $2$-dimensional base construction $E^2 \subset \mathbb{R}^2$ and the two
$3$-dimensional examples of Section 2 of Osipchuk (`arXiv:2412.01022`, lines 347–481): open sets
$E^3 \in (\mathbf{WS}^3_1 \setminus \mathbf{S}^3_1) \cap (\mathbf{WC}^3_1 \setminus \mathbf{C}^3_1)$
whose $1$-nonsemiconvexity-point set $(E^3)^\diamondsuit$ and $1$-nonconvexity-point set
$(E^3)^\triangle$ coincide and are connected and non-convex, being bounded in Lemma 2 and
unbounded in Lemma 3.

## Main declarations

- `Papers.arxiv_2412_01022.squareP2` and `Papers.arxiv_2412_01022.baseSet2D`: the open square
  $P_2 = (-1, 1)^2$ and the $2$-dimensional base set $E^2 \subset \mathbb{R}^2$, together with
  `isOpen_baseSet2D`, `nonsemiconvexityPoints_baseSet2D`, `nonconvexityPoints_baseSet2D`,
  `isWeaklyMConvexOpen_baseSet2D`, and `isWeaklyMSemiconvexOpen_baseSet2D`.
- `Papers.arxiv_2412_01022.boundedPrism3D`, `Papers.arxiv_2412_01022.boundedExample3D`, and
  `Papers.arxiv_2412_01022.lemm2`: the bounded oblique-prism example of Lemma 2.
- `Papers.arxiv_2412_01022.sawtooth`, `Papers.arxiv_2412_01022.unboundedPrism3D`,
  `Papers.arxiv_2412_01022.unboundedExample3D`, and `Papers.arxiv_2412_01022.lemm7`: the
  unbounded periodic zig-zag oblique-prism example of Lemma 3.

## Source correspondence

- Section 2 (`Osipchuk_arxiv_2024.tex`, `arXiv:2412.01022`,
  lines 347–422): Lemma 2, bounded $3$-dimensional example with
  $(E^3)^\diamondsuit = (E^3)^\triangle = P_-^3 \cup P_+^3$.
- Section 2 (`Osipchuk_arxiv_2024.tex`, lines 424–481): Lemma 3, unbounded
  periodic $3$-dimensional example with
  $(E^3)^\diamondsuit = (E^3)^\triangle = \bigcup_{k=0}^\infty P_k^3$.

Note on the $3$-dimensional lift cross-section: while $E^2$ uses the bounded outer square
$D = (-4, 4)^2$, the $3$-dimensional cap cylinders $D_\pm^3$ and oblique cylinders $E_k^3$ take
$D = \mathbb{R}^2$ (full horizontal slabs $\mathbb{R}^2 \times (\pm 1, \pm \tfrac{3}{2})$) so
that rays grazing a $1$-dimensional lateral edge of $P_+^3$ or $P_k^3$ cannot escape the
horizontal cross-section before reaching the cap slabs, establishing
$(E^3)^\diamondsuit = (E^3)^\triangle = P_-^3 \cup P_+^3$ (respectively
$\bigcup_{k=0}^\infty P_k^3$) for every ray.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01022

/-! ### Coordinate Helpers in $\mathbb{R}^2$ and $\mathbb{R}^3$ -/

private def mk2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 ![a, b]

private def mk3 (a b c : ℝ) : Euc 3 := WithLp.toLp 2 ![a, b, c]

@[simp] private lemma mk2_zero (a b : ℝ) : mk2 a b 0 = a := rfl
@[simp] private lemma mk2_one (a b : ℝ) : mk2 a b 1 = b := rfl
@[simp] private lemma mk3_zero (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] private lemma mk3_one (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] private lemma mk3_two (a b c : ℝ) : mk3 a b c 2 = c := rfl

private lemma euc2_ext {x y : Euc 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

private lemma euc3_ext {x y : Euc 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i <;> assumption

private lemma continuous_coord {n : ℕ} (i : Fin n) : Continuous (fun x : Euc n ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i

private lemma continuous_mk2 : Continuous (fun p : ℝ × ℝ ↦ mk2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma continuous_mk3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ mk3 p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma norm_mk2_e0 : ‖mk2 1 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [mk2]
private lemma norm_mk2_e1 : ‖mk2 0 1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [mk2]
private lemma norm_mk3_e0 : ‖mk3 1 0 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, mk3]
private lemma norm_mk3_e1 : ‖mk3 0 1 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, mk3]

private lemma ne_zero_of_mem_unitSphere2 {α : Euc 2} (hα : α ∈ unitSphere 2) :
    α 0 ≠ 0 ∨ α 1 ≠ 0 := by
  by_contra h; push Not at h
  have h0 : α = 0 := euc2_ext h.1 h.2
  simp [h0] at hα

/-! ### 2D Base Set $E^2$ and Open Square $P_2$ -/

/-- The open unit square $P_2 = (-1, 1)^2 \subset \mathbb{R}^2$. -/
def squareP2 : Set (Euc 2) :=
  {x : Euc 2 | |x 0| < 1 ∧ |x 1| < 1}

/-- The $2$-dimensional base set
$E^2 = ((-4, 4)^2 \setminus (-1, 1)^2) \setminus (\{|x_0| = 1\} \cup \{|x_1| = 1\})$. -/
def baseSet2D : Set (Euc 2) :=
  {x : Euc 2 | |x 0| < 4 ∧ |x 1| < 4 ∧ |x 0| ≠ 1 ∧ |x 1| ≠ 1 ∧ ¬ (|x 0| < 1 ∧ |x 1| < 1)}

private lemma mem_baseSet2D_iff {x : Euc 2} :
    x ∈ baseSet2D ↔ |x 0| < 4 ∧ |x 1| < 4 ∧ |x 0| ≠ 1 ∧ |x 1| ≠ 1 ∧ (1 < |x 0| ∨ 1 < |x 1|) := by
  simp only [baseSet2D, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h0, h1, hn0, hn1, hnot⟩ ↦ ⟨h0, h1, hn0, hn1, ?_⟩,
    fun ⟨h0, h1, hn0, hn1, hor⟩ ↦ ⟨h0, h1, hn0, hn1, ?_⟩⟩
  · by_cases hlt0 : |x 0| < 1
    · right; exact lt_of_le_of_ne (not_lt.mp fun hlt1 ↦ hnot ⟨hlt0, hlt1⟩) (Ne.symm hn1)
    · left; exact lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm hn0)
  · rintro ⟨hlt0, hlt1⟩; rcases hor with hgt0 | hgt1 <;> linarith

/-- The $2$-dimensional base set $E^2$ is open in $\mathbb{R}^2$. -/
theorem isOpen_baseSet2D : IsOpen baseSet2D := by
  have heq : baseSet2D =
      {x : Euc 2 | |x 0| < 4} ∩ {x : Euc 2 | |x 1| < 4} ∩
      {x : Euc 2 | |x 0| ≠ 1} ∩ {x : Euc 2 | |x 1| ≠ 1} ∩
      ({x : Euc 2 | 1 < |x 0|} ∪ {x : Euc 2 | 1 < |x 1|}) := by
    ext x; rw [mem_baseSet2D_iff]
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [heq]
  have hc0 : Continuous (fun x : Euc 2 ↦ |x 0|) := continuous_abs.comp (continuous_coord 0)
  have hc1 : Continuous (fun x : Euc 2 ↦ |x 1|) := continuous_abs.comp (continuous_coord 1)
  exact ((((isOpen_lt hc0 continuous_const).inter (isOpen_lt hc1 continuous_const)).inter
    (isOpen_ne_fun hc0 continuous_const)).inter
    (isOpen_ne_fun hc1 continuous_const)).inter
    ((isOpen_lt continuous_const hc0).union (isOpen_lt continuous_const hc1))

/-- First exit time from $(-1, 1)$ along a $1$-dimensional ray $c + t v$ with $|c| < 1$ and
$v \neq 0$. -/
private noncomputable def exitTime1D (c v : ℝ) : ℝ :=
  if 0 < v then (1 - c) / v else (-1 - c) / v

private lemma exitTime1D_pos {c v : ℝ} (hc : |c| < 1) (hv : v ≠ 0) :
    0 < exitTime1D c v := by
  rcases abs_lt.mp hc with ⟨hc_lo, hc_hi⟩
  unfold exitTime1D
  split_ifs with hpos
  · exact div_pos (by linarith) hpos
  · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp hpos) hv)

private lemma abs_add_mul_lt_one_of_lt_exitTime1D {c v t : ℝ} (hc : |c| < 1) (hv : v ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < exitTime1D c v) : |c + t * v| < 1 := by
  rcases abs_lt.mp hc with ⟨hc_lo, hc_hi⟩
  unfold exitTime1D at ht
  split_ifs at ht with hpos
  · rw [lt_div_iff₀ hpos] at ht; rw [abs_lt]; constructor <;> nlinarith
  · have hneg : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
    rw [lt_div_iff_of_neg hneg] at ht; rw [abs_lt]; constructor <;> nlinarith

private lemma abs_add_mul_between_one_four {c v t : ℝ} (hc : |c| < 1) (hv : v ≠ 0)
    (ht_lo : exitTime1D c v < t) (ht_hi : t < exitTime1D c v + 3 / |v|) :
    1 < |c + t * v| ∧ |c + t * v| < 4 := by
  rcases abs_lt.mp hc with ⟨hc_lo, hc_hi⟩
  unfold exitTime1D at ht_lo ht_hi
  split_ifs at ht_lo ht_hi with hpos
  · rw [abs_of_pos hpos, ← add_div] at ht_hi
    rw [div_lt_iff₀ hpos] at ht_lo; rw [lt_div_iff₀ hpos] at ht_hi
    exact ⟨lt_of_lt_of_eq (by linarith) (abs_of_pos (by linarith : 0 < c + t * v)).symm,
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have hneg : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
    rw [abs_of_neg hneg, div_neg, ← sub_eq_add_neg, ← sub_div] at ht_hi
    rw [div_lt_iff_of_neg hneg] at ht_lo; rw [lt_div_iff_of_neg hneg] at ht_hi
    refine ⟨?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    rw [abs_of_neg (by linarith)]; linarith

private lemma exists_time_2D {c0 c1 v0 v1 : ℝ} (hc0 : |c0| < 1) (hc1 : |c1| < 1)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ |c0 + t * v0| < 4 ∧ |c1 + t * v1| < 4 ∧
      |c0 + t * v0| ≠ 1 ∧ |c1 + t * v1| ≠ 1 ∧ (1 < |c0 + t * v0| ∨ 1 < |c1 + t * v1|) := by
  by_cases hv1 : v1 = 0
  · have hv0 : v0 ≠ 0 := hv.resolve_right (not_not.mpr hv1)
    let t : ℝ := exitTime1D c0 v0 + 1 / |v0|
    have ht_pos : 0 < t := add_pos (exitTime1D_pos hc0 hv0) (by positivity)
    have hdiv0 : 1 / |v0| < 3 / |v0| := div_lt_div_of_pos_right (by norm_num) (abs_pos.mpr hv0)
    have hb0 := abs_add_mul_between_one_four (t := t) hc0 hv0
      (lt_add_of_pos_right _ (by positivity)) (by dsimp [t]; linarith)
    refine ⟨t, ht_pos, hb0.2, ?_, hb0.1.ne', ?_, Or.inl hb0.1⟩
    · simp only [hv1, mul_zero, add_zero]; linarith
    · simp only [hv1, mul_zero, add_zero]; exact hc1.ne
  · by_cases hv0 : v0 = 0
    · let t : ℝ := exitTime1D c1 v1 + 1 / |v1|
      have ht_pos : 0 < t := add_pos (exitTime1D_pos hc1 hv1) (by positivity)
      have hdiv1 : 1 / |v1| < 3 / |v1| := div_lt_div_of_pos_right (by norm_num) (abs_pos.mpr hv1)
      have hb1 := abs_add_mul_between_one_four (t := t) hc1 hv1
        (lt_add_of_pos_right _ (by positivity)) (by dsimp [t]; linarith)
      refine ⟨t, ht_pos, ?_, hb1.2, ?_, hb1.1.ne', Or.inr hb1.1⟩
      · simp only [hv0, mul_zero, add_zero]; linarith
      · simp only [hv0, mul_zero, add_zero]; exact hc0.ne
    · set t0 := exitTime1D c0 v0
      set t1 := exitTime1D c1 v1
      have ht0_pos : 0 < t0 := exitTime1D_pos hc0 hv0
      have ht1_pos : 0 < t1 := exitTime1D_pos hc1 hv1
      rcases lt_trichotomy t0 t1 with hlt | heq | hgt
      · let t : ℝ := t0 + min (1 / |v0|) ((t1 - t0) / 2)
        have hmin_pos : 0 < min (1 / |v0|) ((t1 - t0) / 2) := lt_min (by positivity) (by linarith)
        have hdiv0 : 1 / |v0| < 3 / |v0| := div_lt_div_of_pos_right (by norm_num) (abs_pos.mpr hv0)
        have hb0 := abs_add_mul_between_one_four (t := t) hc0 hv0 (by linarith)
          (by linarith [min_le_left (1 / |v0|) ((t1 - t0) / 2)])
        have hb1 := abs_add_mul_lt_one_of_lt_exitTime1D (t := t) hc1 hv1 (by linarith)
          (by linarith [min_le_right (1 / |v0|) ((t1 - t0) / 2)])
        exact ⟨t, by linarith, hb0.2, by linarith, hb0.1.ne', hb1.ne, Or.inl hb0.1⟩
      · let t : ℝ := t0 + min (1 / |v0|) (1 / |v1|)
        have hmin_pos : 0 < min (1 / |v0|) (1 / |v1|) := lt_min (by positivity) (by positivity)
        have hdiv0 : 1 / |v0| < 3 / |v0| := div_lt_div_of_pos_right (by norm_num) (abs_pos.mpr hv0)
        have hdiv1 : 1 / |v1| < 3 / |v1| := div_lt_div_of_pos_right (by norm_num) (abs_pos.mpr hv1)
        have hb0 := abs_add_mul_between_one_four (t := t) hc0 hv0 (by linarith)
          (by linarith [min_le_left (1 / |v0|) (1 / |v1|)])
        have hb1 := abs_add_mul_between_one_four (t := t) hc1 hv1 (by linarith)
          (by linarith [min_le_right (1 / |v0|) (1 / |v1|)])
        exact ⟨t, by linarith, hb0.2, hb1.2, hb0.1.ne', hb1.1.ne', Or.inl hb0.1⟩
      · let t : ℝ := t1 + min (1 / |v1|) ((t0 - t1) / 2)
        have hmin_pos : 0 < min (1 / |v1|) ((t0 - t1) / 2) := lt_min (by positivity) (by linarith)
        have hdiv1 : 1 / |v1| < 3 / |v1| := div_lt_div_of_pos_right (by norm_num) (abs_pos.mpr hv1)
        have hb1 := abs_add_mul_between_one_four (t := t) hc1 hv1 (by linarith)
          (by linarith [min_le_left (1 / |v1|) ((t0 - t1) / 2)])
        have hb0 := abs_add_mul_lt_one_of_lt_exitTime1D (t := t) hc0 hv0 (by linarith)
          (by linarith [min_le_right (1 / |v1|) ((t0 - t1) / 2)])
        exact ⟨t, by linarith, by linarith, hb1.2, hb0.ne, hb1.1.ne', Or.inr hb1.1⟩

private lemma squareP2_subset_nonsemiconvexityPoints_baseSet2D :
    squareP2 ⊆ nonsemiconvexityPoints baseSet2D := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  rw [mem_nonsemiconvexityPoints_iff]
  refine ⟨fun hxE ↦ hxE.2.2.2.2 ⟨hx0, hx1⟩, fun α hα ↦ ?_⟩
  obtain ⟨t, ht_pos, hb0, hb1, hn0, hn1, hor⟩ :=
    exists_time_2D hx0 hx1 (ne_zero_of_mem_unitSphere2 hα)
  refine ⟨t • α + x, add_smul_mem_ray x α ht_pos.le, ?_⟩
  rw [mem_baseSet2D_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm (t * α 0),
    add_comm (t * α 1)]
  exact ⟨hb0, hb1, hn0, hn1, hor⟩

private lemma exists_line_disjoint_baseSet2D_of_not_mem {x : Euc 2}
    (hxE : x ∉ baseSet2D) (hxP : x ∉ squareP2) :
    ∃ α ∈ unitSphere 2, Disjoint (line x α) baseSet2D := by
  by_cases h0 : |x 0| = 1 ∨ 4 ≤ |x 0|
  · refine ⟨mk2 0 1, by simp [norm_mk2_e1], Set.disjoint_left.mpr ?_⟩
    intro y hy_line hyE
    rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
    have hy0 : (t • mk2 0 1 + x) 0 = x 0 := by simp
    rcases h0 with heq | hge
    · exact hyE.2.2.1 (by rw [hy0]; exact heq)
    · have hlt := hyE.1
      rw [hy0] at hlt
      linarith
  · by_cases h1 : |x 1| = 1 ∨ 4 ≤ |x 1|
    · refine ⟨mk2 1 0, by simp [norm_mk2_e0], Set.disjoint_left.mpr ?_⟩
      intro y hy_line hyE
      rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
      have hy1 : (t • mk2 1 0 + x) 1 = x 1 := by simp
      rcases h1 with heq | hge
      · exact hyE.2.2.2.1 (by rw [hy1]; exact heq)
      · have hlt := hyE.2.1
        rw [hy1] at hlt
        linarith
    · push Not at h0 h1
      exfalso
      exact hxE ⟨h0.2, h1.2, h0.1, h1.1, hxP⟩

/-- The $1$-nonconvexity-point set $(E^2)^\triangle$ equals the open square $P_2 = (-1, 1)^2$. -/
theorem nonconvexityPoints_baseSet2D : nonconvexityPoints baseSet2D = squareP2 := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_nonconvexityPoints_iff] at hx
    by_contra hxP
    obtain ⟨α, hα, hdisj⟩ := exists_line_disjoint_baseSet2D_of_not_mem hx.1 hxP
    exact Set.not_disjoint_iff_nonempty_inter.mpr (hx.2 α hα) hdisj
  · exact squareP2_subset_nonsemiconvexityPoints_baseSet2D.trans
      (nonsemiconvexityPoints_subset_nonconvexityPoints baseSet2D)

/-- The $1$-nonsemiconvexity-point set $(E^2)^\diamondsuit$ equals $P_2 = (-1, 1)^2$. -/
theorem nonsemiconvexityPoints_baseSet2D : nonsemiconvexityPoints baseSet2D = squareP2 := by
  apply Set.Subset.antisymm
  · exact (nonsemiconvexityPoints_subset_nonconvexityPoints baseSet2D).trans
      nonconvexityPoints_baseSet2D.le
  · exact squareP2_subset_nonsemiconvexityPoints_baseSet2D

/-- The $2$-dimensional base set $E^2$ is open weakly $1$-convex ($\mathbf{WC}^2_1$). -/
theorem isWeaklyMConvexOpen_baseSet2D : IsWeaklyMConvexOpen 1 baseSet2D := by
  rw [isWeaklyMConvexOpen_one_iff]
  refine ⟨isOpen_baseSet2D, fun x hx ↦ ?_⟩
  have hx_clos : x ∈ closure baseSet2D := hx.1
  have hx_not : x ∉ baseSet2D := by
    rw [← isOpen_baseSet2D.interior_eq]
    exact hx.2
  let K : Set (Euc 2) :=
    {y : Euc 2 | |y 0| ≤ 4} ∩ {y : Euc 2 | |y 1| ≤ 4} ∩
    ({y : Euc 2 | 1 ≤ |y 0|} ∪ {y : Euc 2 | 1 ≤ |y 1|})
  have hK_closed : IsClosed K := by
    have hc0 : Continuous (fun y : Euc 2 ↦ |y 0|) := continuous_abs.comp (continuous_coord 0)
    have hc1 : Continuous (fun y : Euc 2 ↦ |y 1|) := continuous_abs.comp (continuous_coord 1)
    exact ((isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)).inter
      ((isClosed_le continuous_const hc0).union (isClosed_le continuous_const hc1))
  have hsub : baseSet2D ⊆ K := by
    intro y hy
    rw [mem_baseSet2D_iff] at hy
    exact ⟨⟨hy.1.le, hy.2.1.le⟩, hy.2.2.2.2.imp le_of_lt le_of_lt⟩
  have hxK := closure_minimal hsub hK_closed hx_clos
  have hxP : x ∉ squareP2 := by
    rintro ⟨h0, h1⟩
    rcases hxK.2 with hge0 | hge1
    · simp only [Set.mem_ofPred_eq] at hge0; linarith
    · simp only [Set.mem_ofPred_eq] at hge1; linarith
  exact exists_line_disjoint_baseSet2D_of_not_mem hx_not hxP

/-- The $2$-dimensional base set $E^2$ is open weakly $1$-semiconvex ($\mathbf{WS}^2_1$). -/
theorem isWeaklyMSemiconvexOpen_baseSet2D : IsWeaklyMSemiconvexOpen 1 baseSet2D :=
  isWeaklyMConvexOpen_one_imp_semiconvex isWeaklyMConvexOpen_baseSet2D

/-! ### Lemma 2: Bounded 3D Oblique Prism Set -/

private def inBase2DUnbounded (a b : ℝ) : Prop :=
  |a| ≠ 1 ∧ |b| ≠ 1 ∧ (1 < |a| ∨ 1 < |b|)

private lemma isOpen_inBase2DUnbounded {f g : Euc 3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {z : Euc 3 | inBase2DUnbounded (f z) (g z)} := by
  have heq : {z : Euc 3 | inBase2DUnbounded (f z) (g z)} =
      {z : Euc 3 | |f z| ≠ 1} ∩ {z : Euc 3 | |g z| ≠ 1} ∩
      ({z : Euc 3 | 1 < |f z|} ∪ {z : Euc 3 | 1 < |g z|}) := by
    ext z; simp only [inBase2DUnbounded, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [heq]
  have haf : Continuous (fun z ↦ |f z|) := continuous_abs.comp hf
  have hag : Continuous (fun z ↦ |g z|) := continuous_abs.comp hg
  exact ((isOpen_ne_fun haf continuous_const).inter (isOpen_ne_fun hag continuous_const)).inter
    ((isOpen_lt continuous_const haf).union (isOpen_lt continuous_const hag))

private lemma ray_hits_lower_slab {x α : Euc 3} (hx2 : -1 < x 2) (hα2 : α 2 < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ -3 / 2 < (t • α + x) 2 ∧ (t • α + x) 2 < -1 := by
  let t : ℝ := (-5 / 4 - x 2) / α 2
  have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hα2
  have hz2 : (t • α + x) 2 = -5 / 4 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    rw [div_mul_cancel₀ _ hα2.ne]; ring
  exact ⟨t, ht_pos.le, by rw [hz2]; norm_num, by rw [hz2]; norm_num⟩

/-- The bounded non-convex union of two oblique prisms $P_-^3 \cup P_+^3 \subset \mathbb{R}^3$
with $\rho = 1$ and $a_\pm^3 = (1, 0, \pm 1)$. -/
def boundedPrism3D : Set (Euc 3) :=
  {z : Euc 3 | |z 2| < 1 ∧ |z 0 - (|z 2|)| < 1 ∧ |z 1| < 1}

/-- The bounded-nonconvexity-set open $3$-dimensional set
$E^3 \in (\mathbf{WS}^3_1 \setminus \mathbf{S}^3_1) \cap (\mathbf{WC}^3_1 \setminus \mathbf{C}^3_1)$
from Lemma 2. -/
def boundedExample3D : Set (Euc 3) :=
  {z : Euc 3 |
    (|z 2| < 1 ∧ inBase2DUnbounded (z 0 - (|z 2|)) (z 1)) ∨
    (1 < z 2 ∧ z 2 < 3 / 2) ∨
    (-3 / 2 < z 2 ∧ z 2 < -1)}

/-- The $3$-dimensional set `boundedExample3D` is open. -/
theorem isOpen_boundedExample3D : IsOpen boundedExample3D := by
  have heq : boundedExample3D =
      ({z : Euc 3 | |z 2| < 1} ∩ {z : Euc 3 | inBase2DUnbounded (z 0 - (|z 2|)) (z 1)}) ∪
      ({z : Euc 3 | 1 < z 2} ∩ {z : Euc 3 | z 2 < 3 / 2}) ∪
      ({z : Euc 3 | -3 / 2 < z 2} ∩ {z : Euc 3 | z 2 < -1}) := by
    ext z; simp only [boundedExample3D, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  have hc0 : Continuous (fun z : Euc 3 ↦ z 0) := continuous_coord 0
  have hc2 : Continuous (fun z : Euc 3 ↦ z 2) := continuous_coord 2
  have ha2 : Continuous (fun z : Euc 3 ↦ |z 2|) := continuous_abs.comp hc2
  exact ((isOpen_lt ha2 continuous_const).inter
      (isOpen_inBase2DUnbounded (hc0.sub ha2) (continuous_coord 1))).union
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const)) |>.union
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))

private lemma boundedPrism3D_subset_nonsemiconvexityPoints :
    boundedPrism3D ⊆ nonsemiconvexityPoints boundedExample3D := by
  intro x hx
  rcases hx with ⟨hx2, hx0, hx1⟩
  rw [mem_nonsemiconvexityPoints_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rintro (⟨_, _, _, hor⟩ | ⟨hgt, _⟩ | ⟨_, hlt⟩)
    · rcases hor with h0 | h1 <;> linarith
    · linarith [(abs_lt.mp hx2).2]
    · linarith [(abs_lt.mp hx2).1]
  · rcases lt_trichotomy (α 2) 0 with hneg | hzero | hpos
    · obtain ⟨t, ht, hlo, hhi⟩ := ray_hits_lower_slab (abs_lt.mp hx2).1 hneg
      exact ⟨t • α + x, add_smul_mem_ray x α ht, Or.inr (Or.inr ⟨hlo, hhi⟩)⟩
    · have hv : α 0 ≠ 0 ∨ α 1 ≠ 0 := by
        by_contra h; push Not at h
        have h0 : α = 0 := euc3_ext h.1 h.2 hzero
        simp [h0] at hα
      obtain ⟨t, ht_pos, _, _, hn0, hn1, hor⟩ := exists_time_2D hx0 hx1 hv
      refine ⟨t • α + x, add_smul_mem_ray x α ht_pos.le, Or.inl ?_⟩
      have hz2 : (t • α + x) 2 = x 2 := by simp [hzero]
      have hz0 : (t • α + x) 0 - (|(t • α + x) 2|) = (x 0 - (|x 2|)) + t * α 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz2]; ring
      have hz1 : (t • α + x) 1 = x 1 + t * α 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hz2] at hz0; rw [hz2, hz0, hz1]; exact ⟨hx2, hn0, hn1, hor⟩
    · let t : ℝ := (5 / 4 - x 2) / α 2
      have ht_pos : 0 < t := div_pos (by linarith [(abs_lt.mp hx2).2]) hpos
      have hz2 : (t • α + x) 2 = 5 / 4 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        rw [div_mul_cancel₀ _ hpos.ne']; ring
      refine ⟨t • α + x, add_smul_mem_ray x α ht_pos.le, Or.inr (Or.inl ?_)⟩
      rw [hz2]; constructor <;> norm_num

private lemma exists_line_disjoint_boundedExample3D {z : Euc 3}
    (hzE : z ∉ boundedExample3D) (hzP : z ∉ boundedPrism3D) :
    ∃ α ∈ unitSphere 3, Disjoint (line z α) boundedExample3D := by
  by_cases h2 : 1 ≤ |z 2|
  · refine ⟨mk3 1 0 0, by simp [norm_mk3_e0], Set.disjoint_left.mpr ?_⟩
    intro y hy_line hyE; rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
    have hy2 : (t • mk3 1 0 0 + z) 2 = z 2 := by simp
    rcases hyE with ⟨hlt2, _⟩ | ⟨hgt, hlt⟩ | ⟨hgt, hlt⟩
    · rw [hy2] at hlt2; linarith
    · rw [hy2] at hgt hlt; exact hzE (Or.inr (Or.inl ⟨hgt, hlt⟩))
    · rw [hy2] at hgt hlt; exact hzE (Or.inr (Or.inr ⟨hgt, hlt⟩))
  · push Not at h2
    by_cases h0 : |z 0 - (|z 2|)| = 1
    · refine ⟨mk3 0 1 0, by simp [norm_mk3_e1], Set.disjoint_left.mpr ?_⟩
      intro y hy_line hyE; rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
      have hy0 : (t • mk3 0 1 0 + z) 0 = z 0 := by simp
      have hy2 : (t • mk3 0 1 0 + z) 2 = z 2 := by simp
      rcases hyE with ⟨_, hn0, _⟩ | ⟨hgt, _⟩ | ⟨_, hlt⟩
      · rw [hy0, hy2] at hn0; exact hn0 h0
      · rw [hy2] at hgt; linarith [(abs_lt.mp h2).2]
      · rw [hy2] at hlt; linarith [(abs_lt.mp h2).1]
    · by_cases h1 : |z 1| = 1
      · refine ⟨mk3 1 0 0, by simp [norm_mk3_e0], Set.disjoint_left.mpr ?_⟩
        intro y hy_line hyE; rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
        have hy1 : (t • mk3 1 0 0 + z) 1 = z 1 := by simp
        have hy2 : (t • mk3 1 0 0 + z) 2 = z 2 := by simp
        rcases hyE with ⟨_, _, hn1, _⟩ | ⟨hgt, _⟩ | ⟨_, hlt⟩
        · rw [hy1] at hn1; exact hn1 h1
        · rw [hy2] at hgt; linarith [(abs_lt.mp h2).2]
        · rw [hy2] at hlt; linarith [(abs_lt.mp h2).1]
      · exfalso
        by_cases hlt0 : |z 0 - (|z 2|)| < 1
        · by_cases hlt1 : |z 1| < 1
          · exact hzP ⟨h2, hlt0, hlt1⟩
          · exact hzE (Or.inl ⟨h2, h0, h1, Or.inr (lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm h1))⟩)
        · exact hzE (Or.inl ⟨h2, h0, h1, Or.inl (lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h0))⟩)

/-- The $1$-nonconvexity-point set of `boundedExample3D` equals `boundedPrism3D`. -/
theorem nonconvexityPoints_boundedExample3D :
    nonconvexityPoints boundedExample3D = boundedPrism3D := by
  apply Set.Subset.antisymm
  · intro z hz; rw [mem_nonconvexityPoints_iff] at hz; by_contra hzP
    obtain ⟨α, hα, hdisj⟩ := exists_line_disjoint_boundedExample3D hz.1 hzP
    exact Set.not_disjoint_iff_nonempty_inter.mpr (hz.2 α hα) hdisj
  · exact boundedPrism3D_subset_nonsemiconvexityPoints.trans
      (nonsemiconvexityPoints_subset_nonconvexityPoints boundedExample3D)

/-- The $1$-nonsemiconvexity-point set of `boundedExample3D` equals `boundedPrism3D`. -/
theorem nonsemiconvexityPoints_boundedExample3D :
    nonsemiconvexityPoints boundedExample3D = boundedPrism3D :=
  Set.Subset.antisymm
    ((nonsemiconvexityPoints_subset_nonconvexityPoints boundedExample3D).trans
      nonconvexityPoints_boundedExample3D.le)
    boundedPrism3D_subset_nonsemiconvexityPoints

/-- `boundedExample3D` is open weakly $1$-convex ($\mathbf{WC}^3_1$). -/
theorem isWeaklyMConvexOpen_boundedExample3D : IsWeaklyMConvexOpen 1 boundedExample3D := by
  rw [isWeaklyMConvexOpen_one_iff]
  refine ⟨isOpen_boundedExample3D, fun z hz ↦ ?_⟩
  have hz_not : z ∉ boundedExample3D := by rw [← isOpen_boundedExample3D.interior_eq]; exact hz.2
  let K : Set (Euc 3) := {y : Euc 3 | |y 2| ≤ 3 / 2} ∩
    ({y : Euc 3 | 1 ≤ |y 2|} ∪ {y : Euc 3 | 1 ≤ |y 0 - (|y 2|)|} ∪ {y : Euc 3 | 1 ≤ |y 1|})
  have hK_closed : IsClosed K := by
    have ha2 : Continuous (fun y : Euc 3 ↦ |y 2|) := continuous_abs.comp (continuous_coord 2)
    have hs0 : Continuous (fun y : Euc 3 ↦ |y 0 - (|y 2|)|) :=
      continuous_abs.comp ((continuous_coord 0).sub ha2)
    exact (isClosed_le ha2 continuous_const).inter
      (((isClosed_le continuous_const ha2).union (isClosed_le continuous_const hs0)).union
        (isClosed_le continuous_const (continuous_abs.comp (continuous_coord 1))))
  have hsub : boundedExample3D ⊆ K := by
    intro y hy; simp only [K, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    rcases hy with ⟨hlt2, _, _, hor⟩ | ⟨hgt, hlt⟩ | ⟨hgt, hlt⟩
    · refine ⟨by linarith, ?_⟩; rcases hor with h0 | h1
      · exact Or.inl (Or.inr h0.le)
      · exact Or.inr h1.le
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inl (Or.inl (by rw [abs_of_pos (by linarith)]; linarith))⟩
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inl (Or.inl (by rw [abs_of_neg (by linarith)]; linarith))⟩
  have hzK := closure_minimal hsub hK_closed hz.1
  simp only [K, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq] at hzK
  have hzP : z ∉ boundedPrism3D := by
    rintro ⟨h2, h0, h1⟩; rcases hzK.2 with (hge2 | hge0) | hge1 <;> linarith
  exact exists_line_disjoint_boundedExample3D hz_not hzP

/-- `boundedExample3D` is open weakly $1$-semiconvex ($\mathbf{WS}^3_1$). -/
theorem isWeaklyMSemiconvexOpen_boundedExample3D : IsWeaklyMSemiconvexOpen 1 boundedExample3D :=
  isWeaklyMConvexOpen_one_imp_semiconvex isWeaklyMConvexOpen_boundedExample3D

private lemma isBounded_boundedPrism3D : Bornology.IsBounded boundedPrism3D := by
  refine isBounded_iff_forall_norm_le.mpr ⟨3, fun z hz ↦ ?_⟩
  rcases hz with ⟨h2, h0, h1⟩
  have ha0 : |z 0| ≤ 2 := by
    rcases abs_lt.mp h0 with ⟨_, _⟩
    exact abs_le.mpr ⟨by linarith [abs_nonneg (z 2)], by linarith⟩
  have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    have h0sq : ‖z 0‖ ^ 2 ≤ 2 ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z 0)]
    have h1sq : ‖z 1‖ ^ 2 ≤ 1 ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z 1), h1.le]
    have h2sq : ‖z 2‖ ^ 2 ≤ 1 ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z 2), h2.le]
    linarith
  nlinarith [norm_nonneg z]

private lemma isConnected_boundedPrism3D : IsConnected boundedPrism3D := by
  let S : Set (ℝ × ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1
  let f : ℝ × ℝ × ℝ → Euc 3 := fun p ↦ mk3 (p.1 + |p.2.2|) p.2.1 p.2.2
  have hf_cont : Continuous f :=
    continuous_mk3.comp
      ((continuous_fst.add (continuous_abs.comp (continuous_snd.comp continuous_snd))).prodMk
        continuous_snd)
  have himg : f '' S = boundedPrism3D := by
    ext z; simp only [Set.mem_image, S, Set.mem_prod, Set.mem_Ioo, f]; constructor
    · rintro ⟨⟨u, v, w⟩, ⟨hu, hv, hw⟩, rfl⟩; dsimp only [f]
      exact ⟨abs_lt.mpr hw, by simpa using abs_lt.mpr hu, abs_lt.mpr hv⟩
    · rintro ⟨h2, h0, h1⟩
      exact ⟨(z 0 - (|z 2|), z 1, z 2), ⟨abs_lt.mp h0, abs_lt.mp h1, abs_lt.mp h2⟩,
        euc3_ext (by simp) (by simp) (by simp)⟩
  rw [← himg]
  exact ((isConnected_Ioo (by norm_num)).prod
    ((isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num)))).image f
    hf_cont.continuousOn

private lemma not_convex_boundedPrism3D : ¬ Convex ℝ boundedPrism3D := by
  intro hconv
  have hp : mk3 (3 / 2) 0 (3 / 4) ∈ boundedPrism3D := by
    simp only [boundedPrism3D, Set.mem_ofPred_eq, mk3_zero, mk3_one, mk3_two]; norm_num
  have hm : mk3 (3 / 2) 0 (-3 / 4) ∈ boundedPrism3D := by
    simp only [boundedPrism3D, Set.mem_ofPred_eq, mk3_zero, mk3_one, mk3_two]; norm_num
  rcases hconv hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) with ⟨_, h0, _⟩
  have hmid0 : ((1 / 2 : ℝ) • mk3 (3 / 2) 0 (3 / 4) +
      (1 / 2 : ℝ) • mk3 (3 / 2) 0 (-3 / 4)) 0 = 3 / 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_zero]; norm_num
  have hmid2 : ((1 / 2 : ℝ) • mk3 (3 / 2) 0 (3 / 4) +
      (1 / 2 : ℝ) • mk3 (3 / 2) 0 (-3 / 4)) 2 = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_two]; norm_num
  rw [hmid0, hmid2, abs_zero, sub_zero] at h0; norm_num at h0

/-- Lemma 2: there exists an open set
$E^3 \in (\mathbf{WS}^3_1 \setminus \mathbf{S}^3_1) \cap (\mathbf{WC}^3_1 \setminus \mathbf{C}^3_1)$
such that $(E^3)^\diamondsuit = (E^3)^\triangle$ is bounded, connected, and non-convex. -/
theorem lemm2 :
    ∃ E : Set (Euc 3),
      IsWeaklyMSemiconvexOpen 1 E ∧ (nonsemiconvexityPoints E).Nonempty ∧
      IsWeaklyMConvexOpen 1 E ∧ (nonconvexityPoints E).Nonempty ∧
      nonsemiconvexityPoints E = nonconvexityPoints E ∧
      Bornology.IsBounded (nonconvexityPoints E) ∧
      IsConnected (nonconvexityPoints E) ∧
      ¬ Convex ℝ (nonconvexityPoints E) := by
  refine ⟨boundedExample3D, isWeaklyMSemiconvexOpen_boundedExample3D,
    ⟨0, by rw [nonsemiconvexityPoints_boundedExample3D]; simp [boundedPrism3D]⟩,
    isWeaklyMConvexOpen_boundedExample3D,
    ⟨0, by rw [nonconvexityPoints_boundedExample3D]; simp [boundedPrism3D]⟩,
    nonsemiconvexityPoints_boundedExample3D.trans nonconvexityPoints_boundedExample3D.symm, ?_,
    ?_, ?_⟩
  · rw [nonconvexityPoints_boundedExample3D]; exact isBounded_boundedPrism3D
  · rw [nonconvexityPoints_boundedExample3D]; exact isConnected_boundedPrism3D
  · rw [nonconvexityPoints_boundedExample3D]; exact not_convex_boundedPrism3D

/-! ### Lemma 3: Unbounded 3D Periodic Oblique Prism Set -/

/-- Continuous period-$2$ triangle wave with $\mathrm{sawtooth}(2k) = 0$ and
$\mathrm{sawtooth}(2k + 1) = 1$ for every $k \in \mathbb{Z}$. -/
noncomputable def sawtooth (t : ℝ) : ℝ :=
  |t - 2 * (⌊(t + 1) / 2⌋ : ℝ)|

private lemma sawtooth_two_mul_int (k : ℤ) : sawtooth (2 * (k : ℝ)) = 0 := by
  have hfl : ⌊(2 * (k : ℝ) + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp [sawtooth, hfl]

private lemma sawtooth_two_mul_int_add_one (k : ℤ) : sawtooth (2 * (k : ℝ) + 1) = 1 := by
  have hfl : ⌊(2 * (k : ℝ) + 1 + 1) / 2⌋ = k + 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  simp only [sawtooth, hfl]; push_cast
  have heq : 2 * (k : ℝ) + 1 - 2 * ((k : ℝ) + 1) = -1 := by ring
  rw [heq]; norm_num

private lemma continuous_sawtooth : Continuous sawtooth := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set k : ℤ := ⌊(t₀ + 1) / 2⌋
  have hlo : 2 * (k : ℝ) - 1 ≤ t₀ := by have := Int.floor_le ((t₀ + 1) / 2); linarith
  have hhi : t₀ < 2 * (k : ℝ) + 1 := by have := Int.lt_floor_add_one ((t₀ + 1) / 2); linarith
  by_cases hgt : 2 * (k : ℝ) - 1 < t₀
  · refine ContinuousAt.congr (f := fun t : ℝ ↦ |t - 2 * (k : ℝ)|)
      ((continuous_id.sub continuous_const).abs.continuousAt) ?_
    filter_upwards [Ioo_mem_nhds hgt hhi] with t ht
    have hfl : ⌊(t + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [sawtooth, hfl]
  · have heq : t₀ = 2 * (k : ℝ) - 1 := le_antisymm (not_lt.mp hgt) hlo
    refine ContinuousAt.congr (f := fun t : ℝ ↦ 1 - |t - (2 * (k : ℝ) - 1)|)
      ((continuous_const.sub (continuous_id.sub continuous_const).abs).continuousAt) ?_
    filter_upwards [Ioo_mem_nhds (by linarith : 2 * (k : ℝ) - 2 < t₀)
      (by linarith : t₀ < 2 * (k : ℝ))] with t ht
    by_cases hmid : t < 2 * (k : ℝ) - 1
    · have hfl : ⌊(t + 1) / 2⌋ = k - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
      simp only [sawtooth, hfl]; push_cast
      rw [abs_of_neg (sub_neg.mpr hmid), abs_of_nonneg (by linarith [ht.1])]; ring
    · have hfl : ⌊(t + 1) / 2⌋ = k := Int.floor_eq_iff.mpr
        ⟨by linarith [not_lt.mp hmid], by linarith [ht.2]⟩
      simp only [sawtooth, hfl]
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le), abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hmid))]
      ring

/-- The unbounded non-convex union of periodic oblique prisms $\bigcup_{k=0}^\infty P_k^3$
with $\rho = 1$ and horizontal shift $3$. -/
def unboundedPrism3D : Set (Euc 3) :=
  {z : Euc 3 | -1 < z 2 ∧ |z 0 - 3 * sawtooth (z 2)| < 1 ∧ |z 1| < 1}

/-- The unbounded-nonconvexity-set open $3$-dimensional set
$E^3 \in (\mathbf{WS}^3_1 \setminus \mathbf{S}^3_1) \cap (\mathbf{WC}^3_1 \setminus \mathbf{C}^3_1)$
from Lemma 3. -/
def unboundedExample3D : Set (Euc 3) :=
  {z : Euc 3 |
    (-3 / 2 < z 2 ∧ z 2 < -1) ∨
    (-1 < z 2 ∧ inBase2DUnbounded (z 0 - 3 * sawtooth (z 2)) (z 1))}

/-- The $3$-dimensional set `unboundedExample3D` is open. -/
theorem isOpen_unboundedExample3D : IsOpen unboundedExample3D := by
  have heq : unboundedExample3D =
      ({z : Euc 3 | -3 / 2 < z 2} ∩ {z : Euc 3 | z 2 < -1}) ∪
      ({z : Euc 3 | -1 < z 2} ∩
        {z : Euc 3 | inBase2DUnbounded (z 0 - 3 * sawtooth (z 2)) (z 1)}) := by
    ext z; simp only [unboundedExample3D, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  have hc0 : Continuous (fun z : Euc 3 ↦ z 0) := continuous_coord 0
  have hc2 : Continuous (fun z : Euc 3 ↦ z 2) := continuous_coord 2
  have hs0 : Continuous (fun z : Euc 3 ↦ z 0 - 3 * sawtooth (z 2)) :=
    hc0.sub (continuous_const.mul (continuous_sawtooth.comp hc2))
  exact ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const)).union
    ((isOpen_lt continuous_const hc2).inter (isOpen_inBase2DUnbounded hs0 (continuous_coord 1)))

private lemma sawtooth_ray_unbounded (x0 x2 v0 v2 : ℝ) (hv2 : 0 < v2) :
    ∃ t : ℝ, 0 < t ∧ 3 / 2 ≤ |x0 + t * v0 - 3 * sawtooth (x2 + t * v2)| := by
  let n : ℤ := ⌊|x2|⌋ + 1
  have hn_gt : x2 < (n : ℝ) := lt_of_le_of_lt (le_abs_self _) (by
    have := Int.lt_floor_add_one |x2|; push_cast [n]; linarith)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have h0 : (0 : ℝ) ≤ (⌊|x2|⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (abs_nonneg _)
    push_cast [n]; linarith
  let t1 : ℝ := (2 * (n : ℝ) - x2) / v2
  let t2 : ℝ := (2 * (n : ℝ) + 1 - x2) / v2
  let t3 : ℝ := (2 * ((n + 1 : ℤ) : ℝ) - x2) / v2
  have ht1 : 0 < t1 := div_pos (by linarith) hv2
  have ht2 : 0 < t2 := div_pos (by linarith) hv2
  have ht3 : 0 < t3 := div_pos (by push_cast; linarith) hv2
  by_contra hall
  push Not at hall
  have hlt1 : |x0 + t1 * v0| < 3 / 2 := by
    have hz : x2 + t1 * v2 = 2 * (n : ℝ) := by dsimp [t1]; rw [div_mul_cancel₀ _ hv2.ne']; ring
    have h := hall t1 ht1; rw [hz, sawtooth_two_mul_int, mul_zero, sub_zero] at h; exact h
  have hlt2 : |x0 + t2 * v0 - 3| < 3 / 2 := by
    have hz : x2 + t2 * v2 = 2 * (n : ℝ) + 1 := by
      dsimp [t2]; rw [div_mul_cancel₀ _ hv2.ne']; ring
    have h := hall t2 ht2; rw [hz, sawtooth_two_mul_int_add_one, mul_one] at h; exact h
  have hlt3 : |x0 + t3 * v0| < 3 / 2 := by
    have hz : x2 + t3 * v2 = 2 * ((n + 1 : ℤ) : ℝ) := by
      dsimp [t3]; rw [div_mul_cancel₀ _ hv2.ne']; ring
    have h := hall t3 ht3; rw [hz, sawtooth_two_mul_int, mul_zero, sub_zero] at h; exact h
  rw [abs_lt] at hlt1 hlt2 hlt3
  have hd : (t2 - t1) * v0 = (t3 - t2) * v0 := by
    congr 1; dsimp [t1, t2, t3]; push_cast; ring
  linarith

private lemma three_points_abs_affine_eq_one {c v s δ : ℝ} (hδ : 0 < δ)
    (h1 : |c + s * v| = 1) (h2 : |c + (s + δ / 3) * v| = 1)
    (h3 : |c + (s + δ / 2) * v| = 1) : v = 0 := by
  by_contra hv
  rcases eq_or_eq_neg_of_abs_eq h1 with h1 | h1 <;>
    rcases eq_or_eq_neg_of_abs_eq h2 with h2 | h2 <;>
    rcases eq_or_eq_neg_of_abs_eq h3 with h3 | h3
  all_goals
    have hmul : (δ / 3) * v = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hd | hv'
    all_goals first | linarith | exact hv hv'

private lemma exists_escape_sawtooth_ray {x0 x1 x2 v0 v1 v2 : ℝ}
    (hx0 : |x0 - 3 * sawtooth x2| < 1) (hx1 : |x1| < 1) (hv2 : 0 < v2) :
    ∃ t : ℝ, 0 < t ∧
      inBase2DUnbounded (x0 + t * v0 - 3 * sawtooth (x2 + t * v2)) (x1 + t * v1) := by
  let a : ℝ → ℝ := fun t ↦ x0 + t * v0 - 3 * sawtooth (x2 + t * v2)
  let b : ℝ → ℝ := fun t ↦ x1 + t * v1
  have ha_cont : Continuous a :=
    (continuous_const.add (continuous_id.mul continuous_const)).sub
      (continuous_const.mul (continuous_sawtooth.comp
        (continuous_const.add (continuous_id.mul continuous_const))))
  have hb_cont : Continuous b := continuous_const.add (continuous_id.mul continuous_const)
  have hg_cont : Continuous (fun t ↦ max (|a t|) (|b t|)) := ha_cont.abs.max hb_cont.abs
  have hg0 : max (|a 0|) (|b 0|) < 1 := by
    have ha0 : a 0 = x0 - 3 * sawtooth x2 := by simp [a]
    have hb0 : b 0 = x1 := by simp [b]
    exact max_lt (by rw [ha0]; exact hx0) (by rw [hb0]; exact hx1)
  obtain ⟨t_big, ht_big_pos, ha_big⟩ := sawtooth_ray_unbounded x0 x2 v0 v2 hv2
  have hg_big : (5 / 4 : ℝ) ≤ max (|a t_big|) (|b t_big|) :=
    le_trans (by norm_num) (le_trans ha_big (le_max_left _ _))
  have h54_mem : (5 / 4 : ℝ) ∈ Set.Icc (max (|a 0|) (|b 0|)) (max (|a t_big|) (|b t_big|)) :=
    ⟨by linarith, hg_big⟩
  obtain ⟨t₀, ht₀_mem, hgt₀⟩ := intermediate_value_Icc ht_big_pos.le hg_cont.continuousOn h54_mem
  dsimp only at hgt₀
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun h ↦ by subst h; linarith)
  by_contra hnone
  push Not at hnone
  have hbad : ∀ s : ℝ, 0 < s → 1 < max (|a s|) (|b s|) → |a s| = 1 ∨ |b s| = 1 := by
    intro s hs hgs
    by_contra hne; push Not at hne
    rcases lt_max_iff.mp hgs with hga | hgb
    · exact hnone s hs ⟨hne.1, hne.2, Or.inl hga⟩
    · exact hnone s hs ⟨hne.1, hne.2, Or.inr hgb⟩
  have hno_a_gt : ∀ s : ℝ, 0 < s → ¬ (1 < |a s|) := by
    intro s hs hga
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp ha_cont.abs.continuousAt (|a s| - 1)
      (sub_pos.mpr hga)
    obtain ⟨δ', hδ', hδ'_le1, hδ'_le2⟩ : ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ δ' ≤ s / 2 :=
      ⟨min δ (s / 2), lt_min hδ_pos (half_pos hs), min_le_left _ _, min_le_right _ _⟩
    have hb_eq : ∀ u : ℝ, |u - s| < δ' → |b u| = 1 := by
      intro u hu
      have hu_pos : 0 < u := by rcases abs_lt.mp hu with ⟨hlo, _⟩; linarith
      have hau : 1 < |a u| := by
        have hd := hball (lt_of_lt_of_le hu hδ'_le1)
        rw [Real.dist_eq] at hd; rcases abs_lt.mp hd with ⟨hlo, _⟩; linarith
      exact (hbad u hu_pos (lt_of_lt_of_le hau (le_max_left _ _))).resolve_left hau.ne'
    have hv1 : v1 = 0 := three_points_abs_affine_eq_one hδ'
      (hb_eq s (by simp [hδ']))
      (hb_eq (s + δ' / 3) (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))
      (hb_eq (s + δ' / 2) (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))
    have hb0 : |b s| = 1 := hb_eq s (by simp [hδ'])
    simp [b, hv1] at hb0; linarith
  have hgt₀_b : 1 < |b t₀| :=
    (lt_max_iff.mp (by rw [hgt₀]; norm_num : 1 < max (|a t₀|) (|b t₀|))).resolve_left
      (hno_a_gt t₀ ht₀_pos)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hb_cont.abs.continuousAt (|b t₀| - 1)
    (sub_pos.mpr hgt₀_b)
  obtain ⟨δ', hδ', hδ'_le⟩ : ∃ δ', 0 < δ' ∧ δ' ≤ δ := ⟨δ, hδ_pos, le_rfl⟩
  obtain ⟨s_mid, hs_mid_eq⟩ : ∃ s_mid, s_mid = t₀ + δ' / 4 := ⟨_, rfl⟩
  have hs_mid_pos : 0 < s_mid := by linarith
  set m : ℤ := ⌊x2 + s_mid * v2⌋
  have hm_le : (m : ℝ) ≤ x2 + s_mid * v2 := Int.floor_le _
  have hm_lt : x2 + s_mid * v2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  obtain ⟨ε, hε, hε_le1, hε_le2⟩ :
      ∃ ε, 0 < ε ∧ ε ≤ δ' / 4 ∧ ε ≤ ((m : ℝ) + 1 - (x2 + s_mid * v2)) / (2 * v2) :=
    ⟨min (δ' / 4) (((m : ℝ) + 1 - (x2 + s_mid * v2)) / (2 * v2)),
      lt_min (by positivity) (div_pos (by linarith) (by positivity)),
      min_le_left _ _, min_le_right _ _⟩
  have ha_eq_on : ∀ u : ℝ, s_mid < u → u < s_mid + ε → |a u| = 1 := by
    intro u hu1 hu2
    have hu_dist : |u - t₀| < δ' := by rw [abs_of_pos (by linarith)]; linarith
    have hbu : 1 < |b u| := by
      have hd := hball (lt_of_lt_of_le hu_dist hδ'_le)
      rw [Real.dist_eq] at hd; rcases abs_lt.mp hd with ⟨hlo, _⟩; linarith
    exact (hbad u (by linarith) (lt_of_lt_of_le hbu (le_max_right _ _))).resolve_right hbu.ne'
  set k : ℤ := ⌊((m : ℝ) + 1) / 2⌋
  have hk_le : (k : ℝ) ≤ ((m : ℝ) + 1) / 2 := Int.floor_le _
  have hk_lt : ((m : ℝ) + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hm_cases : m = 2 * k ∨ m = 2 * k - 1 := by
    have h2k_le : 2 * k ≤ m + 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) ≤ (m : ℝ) + 1)
    have hm_lt_2k : m + 1 < 2 * k + 2 := by
      exact_mod_cast (by linarith : (m : ℝ) + 1 < 2 * (k : ℝ) + 2)
    omega
  have hm_le_2k : (m : ℝ) ≤ 2 * (k : ℝ) := by
    rcases hm_cases with h | h
    · have : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast h
      linarith
    · have : (m : ℝ) = 2 * (k : ℝ) - 1 := by exact_mod_cast h
      linarith
  have hfl_on : ∀ u : ℝ, s_mid < u → u < s_mid + ε → ⌊(x2 + u * v2 + 1) / 2⌋ = k := by
    intro u hu1 hu2
    have hzu_lo : (m : ℝ) < x2 + u * v2 := by nlinarith
    have hzu_hi : x2 + u * v2 < (m : ℝ) + 1 := by
      have hmul : (u - s_mid) * (2 * v2) < (m : ℝ) + 1 - (x2 + s_mid * v2) :=
        (lt_div_iff₀ (by positivity : 0 < 2 * v2)).mp (by linarith)
      linarith
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rcases hm_cases with hm_even | hm_odd
  · have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm_even
    have ha_lin : ∀ u : ℝ, s_mid < u → u < s_mid + ε →
        a u = (x0 - 3 * x2 + 6 * (k : ℝ)) + u * (v0 - 3 * v2) := by
      intro u hu1 hu2
      have hzu_lo : (m : ℝ) < x2 + u * v2 := by nlinarith
      dsimp only [a, sawtooth]
      rw [hfl_on u hu1 hu2, abs_of_nonneg (by linarith : 0 ≤ x2 + u * v2 - 2 * (k : ℝ))]; ring
    have ha1 := ha_eq_on (s_mid + ε / 4) (by linarith) (by linarith)
    have ha2 := ha_eq_on (s_mid + ε / 4 + ε / 3) (by linarith) (by linarith)
    have ha3 := ha_eq_on (s_mid + ε / 4 + ε / 2) (by linarith) (by linarith)
    rw [ha_lin _ (by linarith) (by linarith)] at ha1
    rw [ha_lin _ (by linarith) (by linarith)] at ha2
    rw [ha_lin _ (by linarith) (by linarith)] at ha3
    have hslope0 : v0 - 3 * v2 = 0 := three_points_abs_affine_eq_one hε ha1 ha2 ha3
    have hconst_abs : |x0 - 3 * x2 + 6 * (k : ℝ)| = 1 := by
      rw [hslope0, mul_zero, add_zero] at ha1; exact ha1
    obtain ⟨s_jump, hs_jump_eq⟩ : ∃ s_jump, s_jump = (2 * (k : ℝ) + 2 - x2) / v2 := ⟨_, rfl⟩
    have hs_jump_pos : 0 < s_jump := by rw [hs_jump_eq]; exact div_pos (by nlinarith) hv2
    have hz_jump : x2 + s_jump * v2 = 2 * ((k + 1 : ℤ) : ℝ) := by
      rw [hs_jump_eq, div_mul_cancel₀ _ hv2.ne']; push_cast; ring
    have ha_jump : a s_jump = (x0 - 3 * x2 + 6 * (k : ℝ)) + 6 := by
      dsimp only [a]; rw [hz_jump, sawtooth_two_mul_int]
      have hv0 : v0 = 3 * v2 := by linarith
      rw [hs_jump_eq, hv0, mul_comm 3 v2, ← mul_assoc, div_mul_cancel₀ _ hv2.ne']; ring
    have hjump_gt : 1 < |a s_jump| := by
      rw [ha_jump]; rcases eq_or_eq_neg_of_abs_eq hconst_abs with hc | hc <;> rw [hc] <;> norm_num
    exact hno_a_gt s_jump hs_jump_pos hjump_gt
  · have hm_eq : (m : ℝ) = 2 * (k : ℝ) - 1 := by exact_mod_cast hm_odd
    have ha_lin : ∀ u : ℝ, s_mid < u → u < s_mid + ε →
        a u = (x0 + 3 * x2 - 6 * (k : ℝ)) + u * (v0 + 3 * v2) := by
      intro u hu1 hu2
      have hzu_hi : x2 + u * v2 < (m : ℝ) + 1 := by
        have hmul : (u - s_mid) * (2 * v2) < (m : ℝ) + 1 - (x2 + s_mid * v2) :=
          (lt_div_iff₀ (by positivity : 0 < 2 * v2)).mp (by linarith)
        linarith
      dsimp only [a, sawtooth]
      rw [hfl_on u hu1 hu2, abs_of_neg (by linarith : x2 + u * v2 - 2 * (k : ℝ) < 0)]; ring
    have ha1 := ha_eq_on (s_mid + ε / 4) (by linarith) (by linarith)
    have ha2 := ha_eq_on (s_mid + ε / 4 + ε / 3) (by linarith) (by linarith)
    have ha3 := ha_eq_on (s_mid + ε / 4 + ε / 2) (by linarith) (by linarith)
    rw [ha_lin _ (by linarith) (by linarith)] at ha1
    rw [ha_lin _ (by linarith) (by linarith)] at ha2
    rw [ha_lin _ (by linarith) (by linarith)] at ha3
    have hslope0 : v0 + 3 * v2 = 0 := three_points_abs_affine_eq_one hε ha1 ha2 ha3
    have hconst_abs : |x0 + 3 * x2 - 6 * (k : ℝ)| = 1 := by
      rw [hslope0, mul_zero, add_zero] at ha1; exact ha1
    obtain ⟨s_jump, hs_jump_eq⟩ : ∃ s_jump, s_jump = (2 * (k : ℝ) + 1 - x2) / v2 := ⟨_, rfl⟩
    have hs_jump_pos : 0 < s_jump := by rw [hs_jump_eq]; exact div_pos (by nlinarith) hv2
    have hz_jump : x2 + s_jump * v2 = 2 * (k : ℝ) + 1 := by
      rw [hs_jump_eq, div_mul_cancel₀ _ hv2.ne']; ring
    have ha_jump : a s_jump = (x0 + 3 * x2 - 6 * (k : ℝ)) - 6 := by
      dsimp only [a]; rw [hz_jump, sawtooth_two_mul_int_add_one]
      have hv0 : v0 = -3 * v2 := by linarith
      rw [hs_jump_eq, hv0, mul_comm (-3) v2, ← mul_assoc, div_mul_cancel₀ _ hv2.ne']; ring
    have hjump_gt : 1 < |a s_jump| := by
      rw [ha_jump]; rcases eq_or_eq_neg_of_abs_eq hconst_abs with hc | hc <;> rw [hc] <;> norm_num
    exact hno_a_gt s_jump hs_jump_pos hjump_gt

private lemma unboundedPrism3D_subset_nonsemiconvexityPoints :
    unboundedPrism3D ⊆ nonsemiconvexityPoints unboundedExample3D := by
  intro x hx
  rcases hx with ⟨hx2, hx0, hx1⟩
  rw [mem_nonsemiconvexityPoints_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rintro (⟨_, hlt⟩ | ⟨_, _, _, hor⟩)
    · linarith
    · rcases hor with h0 | h1 <;> linarith
  · rcases lt_trichotomy (α 2) 0 with hneg | hzero | hpos
    · obtain ⟨t, ht, hlo, hhi⟩ := ray_hits_lower_slab hx2 hneg
      exact ⟨t • α + x, add_smul_mem_ray x α ht, Or.inl ⟨hlo, hhi⟩⟩
    · have hv : α 0 ≠ 0 ∨ α 1 ≠ 0 := by
        by_contra h; push Not at h
        have h0 : α = 0 := euc3_ext h.1 h.2 hzero
        simp [h0] at hα
      obtain ⟨t, ht_pos, _, _, hn0, hn1, hor⟩ := exists_time_2D hx0 hx1 hv
      refine ⟨t • α + x, add_smul_mem_ray x α ht_pos.le, Or.inr ?_⟩
      have hz2 : (t • α + x) 2 = x 2 := by simp [hzero]
      have hz0 : (t • α + x) 0 - 3 * sawtooth ((t • α + x) 2) =
          (x 0 - 3 * sawtooth (x 2)) + t * α 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz2]; ring
      have hz1 : (t • α + x) 1 = x 1 + t * α 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hz2] at hz0; rw [hz2, hz0, hz1]; exact ⟨hx2, hn0, hn1, hor⟩
    · obtain ⟨t, ht_pos, hin⟩ := exists_escape_sawtooth_ray hx0 hx1 hpos
      refine ⟨t • α + x, add_smul_mem_ray x α ht_pos.le, Or.inr ⟨?_, ?_⟩⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · have hz0 : (t • α + x) 0 = x 0 + t * α 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hz1 : (t • α + x) 1 = x 1 + t * α 1 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hz2 : (t • α + x) 2 = x 2 + t * α 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hz0, hz1, hz2]; exact hin

private lemma exists_line_disjoint_unboundedExample3D {z : Euc 3}
    (hzE : z ∉ unboundedExample3D) (hzP : z ∉ unboundedPrism3D) :
    ∃ α ∈ unitSphere 3, Disjoint (line z α) unboundedExample3D := by
  by_cases h2 : z 2 ≤ -1
  · refine ⟨mk3 1 0 0, by simp [norm_mk3_e0], Set.disjoint_left.mpr ?_⟩
    intro y hy_line hyE; rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
    have hy2 : (t • mk3 1 0 0 + z) 2 = z 2 := by simp
    rcases hyE with ⟨hgt, hlt⟩ | ⟨hgt, _⟩
    · rw [hy2] at hgt hlt; exact hzE (Or.inl ⟨hgt, hlt⟩)
    · rw [hy2] at hgt; linarith
  · push Not at h2
    by_cases h0 : |z 0 - 3 * sawtooth (z 2)| = 1
    · refine ⟨mk3 0 1 0, by simp [norm_mk3_e1], Set.disjoint_left.mpr ?_⟩
      intro y hy_line hyE; rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
      have hy0 : (t • mk3 0 1 0 + z) 0 = z 0 := by simp
      have hy2 : (t • mk3 0 1 0 + z) 2 = z 2 := by simp
      rcases hyE with ⟨_, hlt⟩ | ⟨_, hn0, _⟩
      · rw [hy2] at hlt; linarith
      · rw [hy0, hy2] at hn0; exact hn0 h0
    · by_cases h1 : |z 1| = 1
      · refine ⟨mk3 1 0 0, by simp [norm_mk3_e0], Set.disjoint_left.mpr ?_⟩
        intro y hy_line hyE; rcases mem_line_iff.mp hy_line with ⟨t, rfl⟩
        have hy1 : (t • mk3 1 0 0 + z) 1 = z 1 := by simp
        have hy2 : (t • mk3 1 0 0 + z) 2 = z 2 := by simp
        rcases hyE with ⟨_, hlt⟩ | ⟨_, _, hn1, _⟩
        · rw [hy2] at hlt; linarith
        · rw [hy1] at hn1; exact hn1 h1
      · exfalso
        by_cases hlt0 : |z 0 - 3 * sawtooth (z 2)| < 1
        · by_cases hlt1 : |z 1| < 1
          · exact hzP ⟨h2, hlt0, hlt1⟩
          · exact hzE (Or.inr ⟨h2, h0, h1, Or.inr (lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm h1))⟩)
        · exact hzE (Or.inr ⟨h2, h0, h1, Or.inl (lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h0))⟩)

/-- The $1$-nonconvexity-point set of `unboundedExample3D` equals `unboundedPrism3D`. -/
theorem nonconvexityPoints_unboundedExample3D :
    nonconvexityPoints unboundedExample3D = unboundedPrism3D := by
  apply Set.Subset.antisymm
  · intro z hz; rw [mem_nonconvexityPoints_iff] at hz; by_contra hzP
    obtain ⟨α, hα, hdisj⟩ := exists_line_disjoint_unboundedExample3D hz.1 hzP
    exact Set.not_disjoint_iff_nonempty_inter.mpr (hz.2 α hα) hdisj
  · exact unboundedPrism3D_subset_nonsemiconvexityPoints.trans
      (nonsemiconvexityPoints_subset_nonconvexityPoints unboundedExample3D)

/-- The $1$-nonsemiconvexity-point set of `unboundedExample3D` equals `unboundedPrism3D`. -/
theorem nonsemiconvexityPoints_unboundedExample3D :
    nonsemiconvexityPoints unboundedExample3D = unboundedPrism3D :=
  Set.Subset.antisymm
    ((nonsemiconvexityPoints_subset_nonconvexityPoints unboundedExample3D).trans
      nonconvexityPoints_unboundedExample3D.le)
    unboundedPrism3D_subset_nonsemiconvexityPoints

/-- `unboundedExample3D` is open weakly $1$-convex ($\mathbf{WC}^3_1$). -/
theorem isWeaklyMConvexOpen_unboundedExample3D : IsWeaklyMConvexOpen 1 unboundedExample3D := by
  rw [isWeaklyMConvexOpen_one_iff]
  refine ⟨isOpen_unboundedExample3D, fun z hz ↦ ?_⟩
  have hz_not : z ∉ unboundedExample3D := by
    rw [← isOpen_unboundedExample3D.interior_eq]; exact hz.2
  let K : Set (Euc 3) := {y : Euc 3 | -3 / 2 ≤ y 2} ∩
    ({y : Euc 3 | y 2 ≤ -1} ∪ {y : Euc 3 | 1 ≤ |y 0 - 3 * sawtooth (y 2)|} ∪
      {y : Euc 3 | 1 ≤ |y 1|})
  have hK_closed : IsClosed K := by
    have hc2 : Continuous (fun y : Euc 3 ↦ y 2) := continuous_coord 2
    have hs0 : Continuous (fun y : Euc 3 ↦ |y 0 - 3 * sawtooth (y 2)|) :=
      continuous_abs.comp ((continuous_coord 0).sub
        (continuous_const.mul (continuous_sawtooth.comp hc2)))
    exact (isClosed_le continuous_const hc2).inter
      (((isClosed_le hc2 continuous_const).union (isClosed_le continuous_const hs0)).union
        (isClosed_le continuous_const (continuous_abs.comp (continuous_coord 1))))
  have hsub : unboundedExample3D ⊆ K := by
    intro y hy; simp only [K, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    rcases hy with ⟨hgt, hlt⟩ | ⟨hgt, _, _, hor⟩
    · exact ⟨hgt.le, Or.inl (Or.inl hlt.le)⟩
    · refine ⟨by linarith, ?_⟩; rcases hor with h0 | h1
      · exact Or.inl (Or.inr h0.le)
      · exact Or.inr h1.le
  have hzK := closure_minimal hsub hK_closed hz.1
  simp only [K, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq] at hzK
  have hzP : z ∉ unboundedPrism3D := by
    rintro ⟨h2, h0, h1⟩; rcases hzK.2 with (hle | hge0) | hge1 <;> linarith
  exact exists_line_disjoint_unboundedExample3D hz_not hzP

/-- `unboundedExample3D` is open weakly $1$-semiconvex ($\mathbf{WS}^3_1$). -/
theorem isWeaklyMSemiconvexOpen_unboundedExample3D : IsWeaklyMSemiconvexOpen 1 unboundedExample3D :=
  isWeaklyMConvexOpen_one_imp_semiconvex isWeaklyMConvexOpen_unboundedExample3D

private lemma not_isBounded_unboundedPrism3D : ¬ Bornology.IsBounded unboundedPrism3D := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  have hR_lt : R < 2 * (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [le_max_left R 0, le_max_right R 0]
  let z : Euc 3 := mk3 0 0 (2 * (n : ℝ))
  have hz_mem : z ∈ unboundedPrism3D := by
    simp only [unboundedPrism3D, Set.mem_ofPred_eq, z, mk3_zero, mk3_one, mk3_two]
    have hst : sawtooth (2 * (n : ℝ)) = 0 := by
      have : (n : ℝ) = ((n : ℤ) : ℝ) := by norm_cast
      rw [this, sawtooth_two_mul_int]
    rw [hst]; constructor <;> [linarith [Nat.cast_nonneg (α := ℝ) n]; constructor <;> norm_num]
  have hnorm : 2 * (n : ℝ) ≤ ‖z‖ := by
    have hle := PiLp.norm_apply_le z 2
    simp only [z, mk3_two, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))] at hle
    exact hle
  linarith [hR z hz_mem]

private lemma isConnected_unboundedPrism3D : IsConnected unboundedPrism3D := by
  let S : Set (ℝ × ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1 ×ˢ Set.Ioi (-1)
  let f : ℝ × ℝ × ℝ → Euc 3 := fun p ↦ mk3 (p.1 + 3 * sawtooth p.2.2) p.2.1 p.2.2
  have hf_cont : Continuous f :=
    continuous_mk3.comp
      ((continuous_fst.add
        (continuous_const.mul
          (continuous_sawtooth.comp (continuous_snd.comp continuous_snd)))).prodMk
        continuous_snd)
  have himg : f '' S = unboundedPrism3D := by
    ext z; simp only [Set.mem_image, S, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioi, f]; constructor
    · rintro ⟨⟨u, v, w⟩, ⟨hu, hv, hw⟩, rfl⟩; dsimp only [f]
      exact ⟨hw, by simpa using abs_lt.mpr hu, abs_lt.mpr hv⟩
    · rintro ⟨h2, h0, h1⟩
      exact ⟨(z 0 - 3 * sawtooth (z 2), z 1, z 2), ⟨abs_lt.mp h0, abs_lt.mp h1, h2⟩,
        euc3_ext (by simp) (by simp) (by simp)⟩
  rw [← himg]
  exact ((isConnected_Ioo (by norm_num)).prod
    ((isConnected_Ioo (by norm_num)).prod isConnected_Ioi)).image f hf_cont.continuousOn

private lemma not_convex_unboundedPrism3D : ¬ Convex ℝ unboundedPrism3D := by
  intro hconv
  have hp1 : mk3 3 0 1 ∈ unboundedPrism3D := by
    simp only [unboundedPrism3D, Set.mem_ofPred_eq, mk3_zero, mk3_one, mk3_two]
    have hst : sawtooth 1 = 1 := by simpa using sawtooth_two_mul_int_add_one 0
    rw [hst]; norm_num
  have hp3 : mk3 3 0 3 ∈ unboundedPrism3D := by
    simp only [unboundedPrism3D, Set.mem_ofPred_eq, mk3_zero, mk3_one, mk3_two]
    have hst : sawtooth 3 = 1 := by
      have : (3 : ℝ) = 2 * ((1 : ℤ) : ℝ) + 1 := by norm_num
      rw [this, sawtooth_two_mul_int_add_one]
    rw [hst]; norm_num
  rcases hconv hp1 hp3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) with ⟨_, h0, _⟩
  have hmid0 : ((1 / 2 : ℝ) • mk3 3 0 1 + (1 / 2 : ℝ) • mk3 3 0 3) 0 = 3 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_zero]; norm_num
  have hmid2 : ((1 / 2 : ℝ) • mk3 3 0 1 + (1 / 2 : ℝ) • mk3 3 0 3) 2 = 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_two]; norm_num
  have hst2 : sawtooth 2 = 0 := by
    have : (2 : ℝ) = 2 * ((1 : ℤ) : ℝ) := by norm_num
    rw [this, sawtooth_two_mul_int]
  rw [hmid0, hmid2, hst2] at h0; norm_num at h0

/-- Lemma 3: there exists an open set
$E^3 \in (\mathbf{WS}^3_1 \setminus \mathbf{S}^3_1) \cap (\mathbf{WC}^3_1 \setminus \mathbf{C}^3_1)$
such that $(E^3)^\diamondsuit = (E^3)^\triangle$ is unbounded, connected, and non-convex. -/
theorem lemm7 :
    ∃ E : Set (Euc 3),
      IsWeaklyMSemiconvexOpen 1 E ∧ (nonsemiconvexityPoints E).Nonempty ∧
      IsWeaklyMConvexOpen 1 E ∧ (nonconvexityPoints E).Nonempty ∧
      nonsemiconvexityPoints E = nonconvexityPoints E ∧
      ¬ Bornology.IsBounded (nonconvexityPoints E) ∧
      IsConnected (nonconvexityPoints E) ∧
      ¬ Convex ℝ (nonconvexityPoints E) := by
  have h0_mem : (0 : Euc 3) ∈ unboundedPrism3D := by
    simp only [unboundedPrism3D, Set.mem_ofPred_eq, PiLp.zero_apply]
    have hst0 : sawtooth 0 = 0 := by simpa using sawtooth_two_mul_int 0
    rw [hst0]; norm_num
  refine ⟨unboundedExample3D, isWeaklyMSemiconvexOpen_unboundedExample3D,
    ⟨0, by rw [nonsemiconvexityPoints_unboundedExample3D]; exact h0_mem⟩,
    isWeaklyMConvexOpen_unboundedExample3D,
    ⟨0, by rw [nonconvexityPoints_unboundedExample3D]; exact h0_mem⟩,
    nonsemiconvexityPoints_unboundedExample3D.trans nonconvexityPoints_unboundedExample3D.symm, ?_,
    ?_, ?_⟩
  · rw [nonconvexityPoints_unboundedExample3D]; exact not_isBounded_unboundedPrism3D
  · rw [nonconvexityPoints_unboundedExample3D]; exact isConnected_unboundedPrism3D
  · rw [nonconvexityPoints_unboundedExample3D]; exact not_convex_unboundedPrism3D

end Papers.arxiv_2412_01022
