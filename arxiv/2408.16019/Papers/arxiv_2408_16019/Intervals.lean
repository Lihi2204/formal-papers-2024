module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "A piecewise contractive
   map on triangles", arXiv:2408.16019, https://arxiv.org/abs/2408.16019. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2408_16019.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orbit Boundedness, Preimage Divergence, Continuity Intervals, and Trapping Intervals
Dynamical and topological properties of the piecewise contractive projection map $T$ on
three-line arrangements in $\mathbb{R}^2$, formalized under standard Lean axioms: acute-cosine
contraction bounds (`maxCosLineAngle`, `absorbingRadius`), forward orbit boundedness on $X$ and
$X'$, two-line and exterior backward preimage divergence alongside a period-$3$ bounded backward
sequence on `equilateralArrangement`, continuity intervals $U$ (`omegaComponents`,
`openOmegaIntervals`), unconditional interval image inclusion $T(I_a) \subseteq I_b$ (`Ib ≠ Ia`),
trapping intervals (`IsTrappingInterval`, `minReturnPeriod`), finite orbit covers and existence of
trapping intervals under `HasLocallyFiniteOmega`, and `keplerRightArrangement` where $\Omega = X$.
## Main declarations
* `TriangleArrangement.maxCosLineAngle`, `TriangleArrangement.absorbingRadius`,
  `TriangleArrangement.orbit_isBounded`, `TriangleArrangement.tendsto_twoLine_backward_atTop`,
  `TriangleArrangement.tendsto_norm_backwardSeq_atTop_of_absorbingRadius_lt`,
  `counterexample_lem2_equilateral_bounded_preimages`.
* `TriangleArrangement.omegaComponents`, `TriangleArrangement.exists_omegaComponent_mapsTo`,
  `TriangleArrangement.IsTrappingInterval`, `TriangleArrangement.minReturnPeriod`,
  `TriangleArrangement.exists_trappingInterval_of_periodicPt`.
* `TriangleArrangement.HasLocallyFiniteOmega`, `equilateralArrangement_hasLocallyFiniteOmega`,
  `TriangleArrangement.exists_finset_omegaComponents_orbit_subset`,
  `TriangleArrangement.exists_trappingInterval`, `keplerRightArrangement`,
  `keplerRightArrangement_preimageClosure_eq_space`,
  `not_exists_isTrappingInterval_keplerRightArrangement`.
## Source correspondence
* `main.tex` (`\label{sec1}`, lines 96--139): `\label{lem2}`,
  continuity intervals $U$ (lines 103--107), and `\label{lem5}`.
## Formalization Notes
* `\label{lem2}` (`main.tex` lines 96--101): Forward orbits in $X$ are bounded; backward preimages
  need not diverge from every $x \in X'$ (`equilateralPeriodicPoint` on `equilateralArrangement`),
  while diverging along two-line alternating chains and outside `absorbingRadius`.
* `\label{lem5}` (`main.tex` lines 133--138): On `keplerRightArrangement` with vertices $(0, 0)$,
  $(1, 0)$, $(0, \sqrt{\varphi})$ ($\varphi = (\sqrt{5} - 1) / 2$), $\Omega = X$ and no trapping
  interval exists; existence holds under `HasLocallyFiniteOmega` or from a periodic point ($n > 1$).
-/

public section
noncomputable section
open Affine EuclideanGeometry Filter Function Metric Module Set
open scoped EuclideanGeometry Real RealInnerProductSpace Topology
namespace Papers.arxiv_2408_16019
namespace TriangleArrangement
variable {A : TriangleArrangement}

/-! ### Contraction bound, absorbing ball, and forward orbit boundedness -/
/-- Maximum cosine $\max_{i < j} \cos \theta_{ij}$ of the acute line-intersection angles of `A`. -/
def maxCosLineAngle (A : TriangleArrangement) : ℝ :=
  max (Real.cos (A.lineAngle 0 1)) (max (Real.cos (A.lineAngle 0 2)) (Real.cos (A.lineAngle 1 2)))
theorem maxCosLineAngle_def : A.maxCosLineAngle = max (Real.cos (A.lineAngle 0 1))
    (max (Real.cos (A.lineAngle 0 2)) (Real.cos (A.lineAngle 1 2))) := by rfl
/-- Every distinct pair of arrangement lines has acute-angle cosine at most `maxCosLineAngle`. -/
theorem cos_lineAngle_le_maxCosLineAngle {i j : Fin 3} (hij : i ≠ j) :
    Real.cos (A.lineAngle i j) ≤ A.maxCosLineAngle := by
  fin_cases i <;> fin_cases j <;> simp_all [maxCosLineAngle_def, A.lineAngle_comm 1 0,
    A.lineAngle_comm 2 0, A.lineAngle_comm 2 1, le_max_iff]
/-- The maximum acute-angle cosine across line pairs is strictly less than $1$. -/
theorem maxCosLineAngle_lt_one (A : TriangleArrangement) : A.maxCosLineAngle < 1 := by
  rw [maxCosLineAngle_def, max_lt_iff, max_lt_iff]
  exact ⟨A.cos_lineAngle_lt_one (by decide), A.cos_lineAngle_lt_one (by decide),
    A.cos_lineAngle_lt_one (by decide)⟩
/-- At least two interior angles of $Q$ are strictly acute, so `0 < A.maxCosLineAngle`. -/
theorem maxCosLineAngle_pos (A : TriangleArrangement) : 0 < A.maxCosLineAngle := by
  have hsum := A.sum_interiorAngle_eq_pi; rw [Fin.sum_univ_three] at hsum
  have haux : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → A.interiorAngle k < π / 2 →
      0 < A.maxCosLineAngle := fun i j k hij hik hjk hk ↦ by
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [A.interiorAngle_pos k, Real.pi_pos], hk⟩
    have heq := A.cos_lineAngle_eq_abs_cos_interiorAngle hij hik hjk
    exact lt_of_lt_of_le (by rwa [heq, abs_of_pos hcos]) (A.cos_lineAngle_le_maxCosLineAngle hij)
  rcases lt_or_ge (A.interiorAngle 0) (π / 2) with h0 | h0
  · exact haux 1 2 0 (by decide) (by decide) (by decide) h0
  · exact haux 0 2 1 (by decide) (by decide) (by decide) (by linarith [A.interiorAngle_pos 2])
private theorem one_sub_maxCosLineAngle_pos : 0 < 1 - A.maxCosLineAngle :=
  sub_pos.mpr A.maxCosLineAngle_lt_one
/-- Maximum side length $\max_i |V_{i+1} V_{i+2}|$ of the arrangement triangle $Q$. -/
def vertexDiam (A : TriangleArrangement) : ℝ :=
  max (A.sideLength 0) (max (A.sideLength 1) (A.sideLength 2))
theorem vertexDiam_def :
    A.vertexDiam = max (A.sideLength 0) (max (A.sideLength 1) (A.sideLength 2)) := by rfl
private theorem sideLength_le_vertexDiam (i : Fin 3) : A.sideLength i ≤ A.vertexDiam := by
  rw [vertexDiam_def]; fin_cases i <;> [exact le_max_left _ _;
    exact (le_max_left _ _).trans (le_max_right _ _);
    exact (le_max_right _ _).trans (le_max_right _ _)]
/-- Positivity of `A.vertexDiam`. -/
theorem vertexDiam_pos (A : TriangleArrangement) : 0 < A.vertexDiam :=
  (A.sideLength_pos 0).trans_le (A.sideLength_le_vertexDiam 0)
private theorem dist_vertex_eq_sideLength {i j : Fin 3} (hij : i ≠ j) :
    dist (A.vertex i) (A.vertex j) = A.sideLength (-(i + j)) := by
  rcases (by decide : ∀ a b : Fin 3, a ≠ b →
      ((-(a + b)) + 1 = a ∧ (-(a + b)) + 2 = b) ∨ ((-(a + b)) + 1 = b ∧ (-(a + b)) + 2 = a))
    i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [A.sideLength_def, h1, h2]
  · rw [A.sideLength_def, h1, h2, dist_comm]
private theorem dist_vertex_le_vertexDiam (i j : Fin 3) :
    dist (A.vertex i) (A.vertex j) ≤ A.vertexDiam := by
  by_cases hij : i = j
  · subst hij; simp [A.vertexDiam_pos.le]
  · rw [A.dist_vertex_eq_sideLength hij]; exact A.sideLength_le_vertexDiam _
/-- Maximum Euclidean distance from `x` to the three arrangement vertices. -/
def maxVertexDist (A : TriangleArrangement) (x : Plane2D) : ℝ :=
  max (dist x (A.vertex 0)) (max (dist x (A.vertex 1)) (dist x (A.vertex 2)))
theorem maxVertexDist_def (x : Plane2D) : A.maxVertexDist x =
    max (dist x (A.vertex 0)) (max (dist x (A.vertex 1)) (dist x (A.vertex 2))) := by rfl
private theorem dist_vertex_le_maxVertexDist (x : Plane2D) (i : Fin 3) :
    dist x (A.vertex i) ≤ A.maxVertexDist x := by
  rw [maxVertexDist_def]; fin_cases i <;> [exact le_max_left _ _;
    exact (le_max_left _ _).trans (le_max_right _ _);
    exact (le_max_right _ _).trans (le_max_right _ _)]
theorem maxVertexDist_le_iff {x : Plane2D} {R : ℝ} :
    A.maxVertexDist x ≤ R ↔ ∀ i : Fin 3, dist x (A.vertex i) ≤ R := by
  rw [maxVertexDist_def, max_le_iff, max_le_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
private theorem norm_le_maxVertexDist_add (x : Plane2D) :
    ‖x‖ ≤ A.maxVertexDist x + ‖A.vertex 0‖ := by
  have htri := dist_triangle 0 (A.vertex 0) x
  rw [dist_zero_left, dist_zero_left, dist_comm (A.vertex 0) x] at htri
  linarith [A.dist_vertex_le_maxVertexDist x 0]
private theorem maxVertexDist_le_norm_add (x : Plane2D) :
    A.maxVertexDist x ≤ ‖x‖ + max ‖A.vertex 0‖ (max ‖A.vertex 1‖ ‖A.vertex 2‖) := by
  rw [maxVertexDist_le_iff]; intro i
  have hi : ‖A.vertex i‖ ≤ max ‖A.vertex 0‖ (max ‖A.vertex 1‖ ‖A.vertex 2‖) := by
    fin_cases i <;> [exact le_max_left _ _; exact (le_max_left _ _).trans (le_max_right _ _);
      exact (le_max_right _ _).trans (le_max_right _ _)]
  linarith [dist_le_norm_add_norm x (A.vertex i)]
/-- Absorbing radius $D / (1 - c) > 0$ for `maxVertexDist` under `projMap`. -/
def absorbingRadius (A : TriangleArrangement) : ℝ := A.vertexDiam / (1 - A.maxCosLineAngle)
theorem absorbingRadius_def :
    A.absorbingRadius = A.vertexDiam / (1 - A.maxCosLineAngle) := by rfl
/-- Positivity of `A.absorbingRadius`. -/
theorem absorbingRadius_pos (A : TriangleArrangement) : 0 < A.absorbingRadius :=
  div_pos A.vertexDiam_pos A.one_sub_maxCosLineAngle_pos
private theorem maxCosLineAngle_mul_absorbingRadius_add_vertexDiam :
    A.maxCosLineAngle * A.absorbingRadius + A.vertexDiam = A.absorbingRadius := by
  rw [absorbingRadius_def]; field_simp [A.one_sub_maxCosLineAngle_pos.ne']; ring
private theorem exists_ne_projMap_eq_lineProj_of_mem_line {i : Fin 3} {x : Plane2D}
    (hx : x ∈ A.line i) (hne : A.projMap x ≠ x) :
    ∃ j : Fin 3, j ≠ i ∧ A.projMap x = A.lineProj j x ∧
      A.lineDist (-(i + j)) x < A.lineDist j x := by
  have hij : i ≠ i + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) i
  have hik : i ≠ i + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) i
  have hproj := A.projMap_of_mem_line hij hik (succ_one_ne_succ_two i) hx
  split_ifs at hproj with h1 h2
  · exact ⟨i + 1, hij.symm, hproj, by rwa [(by decide : ∀ m : Fin 3, -(m + (m + 1)) = m + 2) i]⟩
  · exact ⟨i + 2, hik.symm, hproj, by rwa [(by decide : ∀ m : Fin 3, -(m + (m + 2)) = m + 1) i]⟩
  · exact (hne hproj).elim
/-- One-step contraction-plus-diameter bound for non-fixed points in $X$. -/
theorem maxVertexDist_projMap_le_of_ne {x : Plane2D} (hx : x ∈ A.space) (hne : A.projMap x ≠ x) :
    A.maxVertexDist (A.projMap x) ≤ A.maxCosLineAngle * A.maxVertexDist x + A.vertexDiam := by
  rcases A.mem_space_iff.mp hx with ⟨i, hxi⟩
  rcases A.exists_ne_projMap_eq_lineProj_of_mem_line hxi hne with ⟨j, hji, hproj, _⟩
  let k : Fin 3 := -(i + j)
  have hinter : (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) = {A.vertex k} :=
    A.inter_line_eq_singleton_vertex ((by decide : ∀ a b : Fin 3, b ≠ a → -(a + b) ≠ a) i j hji)
      ((by decide : ∀ a b : Fin 3, b ≠ a → -(a + b) ≠ b) i j hji) hji.symm
  have hdist_z : dist (A.projMap x) (A.vertex k) ≤ A.maxCosLineAngle * A.maxVertexDist x := by
    rw [hproj, A.dist_lineProj_inter_eq_cos_lineAngle_mul_dist hxi hinter]
    exact mul_le_mul (A.cos_lineAngle_le_maxCosLineAngle hji.symm)
      (A.dist_vertex_le_maxVertexDist x k) dist_nonneg A.maxCosLineAngle_pos.le
  rw [maxVertexDist_le_iff]; intro r
  exact (dist_triangle (A.projMap x) (A.vertex k) (A.vertex r)).trans
    (add_le_add hdist_z (A.dist_vertex_le_vertexDiam k r))
private theorem maxVertexDist_projMap_le_max {x : Plane2D} (hx : x ∈ A.space) :
    A.maxVertexDist (A.projMap x) ≤ max (A.maxVertexDist x) A.absorbingRadius := by
  by_cases hne : A.projMap x = x
  · rw [hne]; exact le_max_left _ _
  · nlinarith [A.maxVertexDist_projMap_le_of_ne hx hne,
      le_max_left (A.maxVertexDist x) A.absorbingRadius,
      le_max_right (A.maxVertexDist x) A.absorbingRadius,
      A.maxCosLineAngle_mul_absorbingRadius_add_vertexDiam,
      A.maxCosLineAngle_pos, A.one_sub_maxCosLineAngle_pos]
/-- Absorbing-ball bound along all forward iterates `T^[n] x` of `x ∈ A.space`. -/
theorem maxVertexDist_iterate_projMap_le {x : Plane2D} (hx : x ∈ A.space) (n : ℕ) :
    A.maxVertexDist (A.projMap^[n] x) ≤ max (A.maxVertexDist x) A.absorbingRadius := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.maxVertexDist_projMap_le_max (A.iterate_projMap_mem_space hx n)).trans
      (max_le ih (le_max_right _ _))
/-- Forward boundedness: every forward orbit $\mathcal{O}(x)$ starting in $X$ is bounded. -/
theorem orbit_isBounded {x : Plane2D} (hx : x ∈ A.space) : Bornology.IsBounded (A.orbit x) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (A.maxVertexDist x) A.absorbingRadius + ‖A.vertex 0‖, fun y hy ↦ ?_⟩
  rcases A.mem_orbit_iff.mp hy with ⟨n, rfl⟩
  linarith [A.norm_le_maxVertexDist_add (A.projMap^[n] x), A.maxVertexDist_iterate_projMap_le hx n]
/-- Forward iterates of `T` from any `x ∈ A.space` do not diverge in norm. -/
theorem not_tendsto_norm_iterate_projMap_atTop {x : Plane2D} (hx : x ∈ A.space) :
    ¬Tendsto (fun n : ℕ ↦ ‖A.projMap^[n] x‖) atTop atTop := by
  intro htend; let B := max (A.maxVertexDist x) A.absorbingRadius + ‖A.vertex 0‖
  rcases (tendsto_atTop.mp htend (B + 1)).exists with ⟨n, hn⟩
  linarith [A.norm_le_maxVertexDist_add (A.projMap^[n] x), A.maxVertexDist_iterate_projMap_le hx n]
/-- Every forward orbit starting in `A.activeSpace` is bounded. -/
theorem orbit_isBounded_of_mem_activeSpace {x : Plane2D} (hx : x ∈ A.activeSpace) :
    Bornology.IsBounded (A.orbit x) := A.orbit_isBounded (A.activeSpace_subset_space hx)

/-! ### Two-line forward convergence and backward preimage divergence -/
/-- Alternating forward projections between `A.line i` and `A.line j` converge to `{z}`. -/
theorem tendsto_twoLine_forward_inter {i j : Fin 3} (hij : i ≠ j) {z : Plane2D}
    (hz : (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) = {z}) {seq : ℕ → Plane2D}
    (hstep : ∀ n, (seq n ∈ A.line i ∧ seq (n + 1) = A.lineProj j (seq n)) ∨
      (seq n ∈ A.line j ∧ seq (n + 1) = A.lineProj i (seq n))) : Tendsto seq atTop (𝓝 z) := by
  have hz_ji : (A.line j : Set Plane2D) ∩ (A.line i : Set Plane2D) = {z} := by rwa [inter_comm]
  have hdist : ∀ n, dist (seq n) z = Real.cos (A.lineAngle i j) ^ n * dist (seq 0) z := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases hstep n with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
      · rw [heq, A.dist_lineProj_inter_eq_cos_lineAngle_mul_dist hmem hz, ih, pow_succ']; ring
      · rw [heq, A.dist_lineProj_inter_eq_cos_lineAngle_mul_dist hmem hz_ji,
          A.lineAngle_comm j i, ih, pow_succ']; ring
  rw [tendsto_iff_dist_tendsto_zero, ← zero_mul (dist (seq 0) z)]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (A.cos_lineAngle_nonneg i j)
    (A.cos_lineAngle_lt_one hij)).mul_const _).congr fun n ↦ (hdist n).symm
/-- Alternating backward preimages between `A.line i` and `A.line j` from `seq 0 ≠ z` diverge. -/
theorem tendsto_twoLine_backward_atTop {i j : Fin 3} (hij : i ≠ j) {z : Plane2D}
    (hz : (A.line i : Set Plane2D) ∩ (A.line j : Set Plane2D) = {z}) {seq : ℕ → Plane2D}
    (hne : seq 0 ≠ z) (hstep : ∀ n, (seq (n + 1) ∈ A.line i ∧ A.lineProj j (seq (n + 1)) = seq n) ∨
      (seq (n + 1) ∈ A.line j ∧ A.lineProj i (seq (n + 1)) = seq n)) :
    Tendsto (fun n ↦ dist (seq n) z) atTop atTop := by
  have hz_ji : (A.line j : Set Plane2D) ∩ (A.line i : Set Plane2D) = {z} := by rwa [inter_comm]
  have hrel : ∀ n, dist (seq n) z = Real.cos (A.lineAngle i j) * dist (seq (n + 1)) z := fun n ↦ by
    rcases hstep n with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
    · rw [← heq, A.dist_lineProj_inter_eq_cos_lineAngle_mul_dist hmem hz]
    · rw [← heq, A.dist_lineProj_inter_eq_cos_lineAngle_mul_dist hmem hz_ji, A.lineAngle_comm j i]
  have hd0 : 0 < dist (seq 0) z := dist_pos.mpr hne
  have hcos_pos : 0 < Real.cos (A.lineAngle i j) := by
    rcases eq_or_lt_of_le (A.cos_lineAngle_nonneg i j) with hzero | hpos
    · linarith [hrel 0, show Real.cos (A.lineAngle i j) * dist (seq 1) z = 0 by rw [← hzero]; ring]
    · exact hpos
  have hdist : ∀ n, dist (seq n) z = (Real.cos (A.lineAngle i j))⁻¹ ^ n * dist (seq 0) z := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hn := hrel n; rw [pow_succ', mul_assoc, ← ih]; field_simp [hcos_pos.ne']; linarith
  have hone_lt := one_lt_inv₀ hcos_pos |>.mpr (A.cos_lineAngle_lt_one hij)
  exact ((tendsto_pow_atTop_atTop_of_one_lt hone_lt).atTop_mul_const hd0).congr
    fun n ↦ (hdist n).symm
private theorem maxVertexDist_backwardSeq_ge {seq : ℕ → Plane2D} (hmem : ∀ n, seq n ∈ A.space)
    (hback : ∀ n, A.projMap (seq (n + 1)) = seq n) (hnfix : seq 0 ∉ A.fixedSet) (n : ℕ) :
    (A.maxCosLineAngle⁻¹) ^ n * (A.maxVertexDist (seq 0) - A.absorbingRadius) ≤
      A.maxVertexDist (seq n) - A.absorbingRadius := by
  have hiter : ∀ m, A.projMap^[m] (seq m) = seq 0 :=
    Nat.rec rfl fun m ih ↦ by rw [Function.iterate_succ_apply, hback m, ih]
  have hne : ∀ m, A.projMap (seq (m + 1)) ≠ seq (m + 1) := fun m heq ↦ hnfix <| by
    have hfix_m : A.IsFixedPt (seq (m + 1)) := A.isFixedPt_iff.mpr ⟨hmem (m + 1), heq⟩
    have h0 : seq 0 = seq (m + 1) := by rw [← hiter (m + 1), hfix_m.iterate_eq (m + 1)]
    exact h0 ▸ A.mem_fixedSet_iff.mpr hfix_m
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := A.maxVertexDist_projMap_le_of_ne (hmem (n + 1)) (hne n); rw [hback n] at hstep
    have hsub : A.maxVertexDist (seq n) - A.absorbingRadius ≤
        A.maxCosLineAngle * (A.maxVertexDist (seq (n + 1)) - A.absorbingRadius) := by
      linarith [A.maxCosLineAngle_mul_absorbingRadius_add_vertexDiam]
    have hc_pos := A.maxCosLineAngle_pos; have hinv_pos := inv_pos.mpr hc_pos
    have hmul := (mul_le_mul_of_nonneg_left hsub hinv_pos.le).trans_eq
      (inv_mul_cancel_left₀ hc_pos.ne' _)
    rw [pow_succ', mul_assoc]; exact (mul_le_mul_of_nonneg_left ih hinv_pos.le).trans hmul
/-- Backward preimage sequences in $X$ outside `fixedSet` and `absorbingRadius` diverge in norm. -/
theorem tendsto_norm_backwardSeq_atTop_of_absorbingRadius_lt {seq : ℕ → Plane2D}
    (hmem : ∀ n, seq n ∈ A.space) (hback : ∀ n, A.projMap (seq (n + 1)) = seq n)
    (hnfix : seq 0 ∉ A.fixedSet) (hgt : A.absorbingRadius < A.maxVertexDist (seq 0)) :
    Tendsto (fun n ↦ ‖seq n‖) atTop atTop := by
  have hone_lt := one_lt_inv₀ A.maxCosLineAngle_pos |>.mpr A.maxCosLineAngle_lt_one
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hone_lt).atTop_mul_const (sub_pos.mpr hgt)
  let C := max ‖A.vertex 0‖ (max ‖A.vertex 1‖ ‖A.vertex 2‖)
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right atTop (A.absorbingRadius - C) hpow)
  linarith [A.maxVertexDist_backwardSeq_ge hmem hback hnfix n, A.maxVertexDist_le_norm_add (seq n)]

/-! ### Continuity intervals $U$, unconditional image inclusion, and trapping intervals -/
/-- The 1D parameter subset `{t : ℝ | A.lineAt i t ∉ A.preimageClosure}` of `A.line i`. -/
def nonOmegaParams (A : TriangleArrangement) (i : Fin 3) : Set ℝ :=
  {t : ℝ | A.lineAt i t ∉ A.preimageClosure}
theorem nonOmegaParams_def (i : Fin 3) :
    A.nonOmegaParams i = {t : ℝ | A.lineAt i t ∉ A.preimageClosure} := by rfl
@[simp] theorem mem_nonOmegaParams_iff {i : Fin 3} {t : ℝ} :
    t ∈ A.nonOmegaParams i ↔ A.lineAt i t ∉ A.preimageClosure := by rfl
private theorem compl_nonOmegaParams (i : Fin 3) :
    (A.nonOmegaParams i)ᶜ = {t : ℝ | A.lineAt i t ∈ A.preimageClosure} := by ext t; simp
private abbrev paramComp (A : TriangleArrangement) (i : Fin 3) (t : ℝ) : Set ℝ :=
  connectedComponentIn (A.nonOmegaParams i) t
/-- Continuity components $U$ of $X \setminus \Omega$ along the three arrangement lines. -/
def omegaComponents (A : TriangleArrangement) : Set (Set Plane2D) :=
  {I : Set Plane2D | ∃ i : Fin 3, ∃ t ∈ A.nonOmegaParams i,
    I = A.lineAt i '' connectedComponentIn (A.nonOmegaParams i) t}
theorem omegaComponents_def : A.omegaComponents = {I : Set Plane2D | ∃ i : Fin 3,
    ∃ t ∈ A.nonOmegaParams i, I = A.lineAt i '' connectedComponentIn (A.nonOmegaParams i) t} := by
  rfl
@[simp] theorem mem_omegaComponents_iff {I : Set Plane2D} : I ∈ A.omegaComponents ↔
    ∃ i : Fin 3, ∃ t ∈ A.nonOmegaParams i,
      I = A.lineAt i '' connectedComponentIn (A.nonOmegaParams i) t := by rfl
/-- Subfamily of `omegaComponents` arising from open 1D connected components of `nonOmegaParams`. -/
def openOmegaIntervals (A : TriangleArrangement) : Set (Set Plane2D) :=
  {I : Set Plane2D | ∃ i : Fin 3, ∃ t ∈ A.nonOmegaParams i,
    IsOpen (connectedComponentIn (A.nonOmegaParams i) t) ∧
      I = A.lineAt i '' connectedComponentIn (A.nonOmegaParams i) t}
theorem openOmegaIntervals_def : A.openOmegaIntervals = {I : Set Plane2D | ∃ i : Fin 3,
    ∃ t ∈ A.nonOmegaParams i, IsOpen (connectedComponentIn (A.nonOmegaParams i) t) ∧
      I = A.lineAt i '' connectedComponentIn (A.nonOmegaParams i) t} := by rfl
@[simp] theorem mem_openOmegaIntervals_iff {I : Set Plane2D} : I ∈ A.openOmegaIntervals ↔
    ∃ i : Fin 3, ∃ t ∈ A.nonOmegaParams i, IsOpen (connectedComponentIn (A.nonOmegaParams i) t) ∧
      I = A.lineAt i '' connectedComponentIn (A.nonOmegaParams i) t := by rfl
/-- `openOmegaIntervals` is a subfamily of `omegaComponents`. -/
theorem openOmegaIntervals_subset_omegaComponents : A.openOmegaIntervals ⊆ A.omegaComponents :=
  fun _ ⟨i, t, ht, _, hI⟩ ↦ ⟨i, t, ht, hI⟩
private theorem isOpen_connectedComponentIn_real {U : Set ℝ} (hU : IsOpen U) (t : ℝ) :
    IsOpen (connectedComponentIn U t) := by
  rw [Metric.isOpen_iff]; intro s hs
  rcases Metric.isOpen_iff.mp hU s (connectedComponentIn_subset U t hs) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩; rw [Real.ball_eq_Ioo] at hball ⊢; rw [connectedComponentIn_eq hs]
  exact isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hball
/-- Whenever `A.nonOmegaParams i` is open for all `i`, `openOmegaIntervals = omegaComponents`. -/
theorem openOmegaIntervals_eq_omegaComponents (hopen : ∀ i : Fin 3, IsOpen (A.nonOmegaParams i)) :
    A.openOmegaIntervals = A.omegaComponents :=
  Subset.antisymm A.openOmegaIntervals_subset_omegaComponents fun _ ⟨i, t, ht, hI⟩ ↦
    ⟨i, t, ht, isOpen_connectedComponentIn_real (hopen i) t, hI⟩
/-- Every continuity component in `A.omegaComponents` is nonempty. -/
theorem omegaComponent_nonempty {I : Set Plane2D} (hI : I ∈ A.omegaComponents) : I.Nonempty := by
  rcases hI with ⟨i, t, ht, rfl⟩; exact ⟨A.lineAt i t, t, mem_connectedComponentIn ht, rfl⟩
/-- Every continuity component in `A.omegaComponents` lies on one of the three lines. -/
theorem omegaComponent_subset_line {I : Set Plane2D} (hI : I ∈ A.omegaComponents) :
    ∃ i : Fin 3, I ⊆ (A.line i : Set Plane2D) := by
  rcases hI with ⟨i, _, _, rfl⟩; exact ⟨i, by rintro _ ⟨s, _, rfl⟩; exact A.lineAt_mem_line i s⟩
/-- Every continuity component in `A.omegaComponents` is contained in `A.nonPreimageSpace`. -/
theorem omegaComponent_subset_nonPreimageSpace {I : Set Plane2D} (hI : I ∈ A.omegaComponents) :
    I ⊆ A.nonPreimageSpace := by
  rcases hI with ⟨i, _, _, rfl⟩; rintro _ ⟨s, hs, rfl⟩
  exact A.mem_nonPreimageSpace_iff.mpr
    ⟨A.line_subset_space i (A.lineAt_mem_line i s), connectedComponentIn_subset _ _ hs⟩
/-- Every continuity component in `A.omegaComponents` is disjoint from `A.preimageClosure`. -/
theorem disjoint_omegaComponent_preimageClosure {I : Set Plane2D} (hI : I ∈ A.omegaComponents) :
    Disjoint I A.preimageClosure := disjoint_left.mpr fun _ hx ↦
  (A.mem_nonPreimageSpace_iff.mp (A.omegaComponent_subset_nonPreimageSpace hI hx)).2
/-- Every continuity component in `A.omegaComponents` is disjoint from `A.fixedSet`. -/
theorem disjoint_omegaComponent_fixedSet {I : Set Plane2D} (hI : I ∈ A.omegaComponents) :
    Disjoint I A.fixedSet :=
  (A.disjoint_omegaComponent_preimageClosure hI).mono_right A.fixedSet_subset_preimageClosure
/-- Every continuity component in `A.omegaComponents` is connected. -/
theorem isConnected_omegaComponent {I : Set Plane2D} (hI : I ∈ A.omegaComponents) :
    IsConnected I := by
  rcases hI with ⟨i, t, ht, rfl⟩
  exact (isConnected_connectedComponentIn_iff.mpr ht).image _ (A.continuous_lineAt i).continuousOn
/-- Every continuity component in `A.omegaComponents` is preconnected. -/
theorem isPreconnected_omegaComponent {I : Set Plane2D} (hI : I ∈ A.omegaComponents) :
    IsPreconnected I := (A.isConnected_omegaComponent hI).isPreconnected
/-- The 1D frontier of any component of `nonOmegaParams i` lies in the closure of $\Omega$. -/
theorem frontier_connectedComponentIn_nonOmegaParams_subset (i : Fin 3) (t : ℝ) :
    frontier (connectedComponentIn (A.nonOmegaParams i) t) ⊆
      closure {u : ℝ | A.lineAt i u ∈ A.preimageClosure} := by
  intro s ⟨hs_cl, hs_nint⟩; rw [← A.compl_nonOmegaParams i]; by_contra hs_ncl
  have hs_int : s ∈ interior (A.nonOmegaParams i) := by rwa [interior_eq_compl_closure_compl]
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs_int) with ⟨δ, hδ, hball⟩
  rcases Metric.mem_closure_iff.mp hs_cl δ hδ with ⟨u, huJ, hud⟩
  have hu_ball : u ∈ Ioo (s - δ) (s + δ) := by rwa [← Real.ball_eq_Ioo, mem_ball, dist_comm]
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Ioo (s - δ) (s + δ) ⊆ connectedComponentIn (A.nonOmegaParams i) t := by
    rw [connectedComponentIn_eq huJ]
    exact isPreconnected_Ioo.subset_connectedComponentIn hu_ball hball
  exact hs_nint (mem_interior.mpr
    ⟨Ioo (s - δ) (s + δ), hsub, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩)
private theorem lineMap_lineAt (i : Fin 3) (a b r : ℝ) :
    AffineMap.lineMap (A.lineAt i a) (A.lineAt i b) r = A.lineAt i ((1 - r) * a + r * b) := by
  simp only [A.lineAt_def, AffineMap.lineMap_apply_module']; ext k; simp; ring
/-- Every $\Omega$-free open segment between $\Omega$ endpoints lies in `openOmegaIntervals`. -/
theorem openSegment_mem_openOmegaIntervals {i : Fin 3} {s t : ℝ} (hst : s < t)
    (hs : A.lineAt i s ∈ A.preimageClosure) (ht : A.lineAt i t ∈ A.preimageClosure)
    (hmid : ∀ u ∈ Ioo s t, A.lineAt i u ∉ A.preimageClosure) :
    openSegment ℝ (A.lineAt i s) (A.lineAt i t) = A.lineAt i '' Ioo s t ∧
      openSegment ℝ (A.lineAt i s) (A.lineAt i t) ∈ A.openOmegaIntervals := by
  have hseg : openSegment ℝ (A.lineAt i s) (A.lineAt i t) = A.lineAt i '' Ioo s t := by
    rw [openSegment_eq_image_lineMap]; ext p; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      exact ⟨(1 - r) * s + r * t, ⟨by nlinarith, by nlinarith⟩, (A.lineMap_lineAt i s t r).symm⟩
    · rintro ⟨u, ⟨hus, hut⟩, rfl⟩
      refine ⟨(u - s) / (t - s), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [A.lineMap_lineAt]; congr 1; field_simp [show t - s ≠ 0 by linarith]; ring
  let m := (s + t) / 2; have hm : m ∈ Ioo s t := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_non : m ∈ A.nonOmegaParams i := hmid m hm
  have hcomp : connectedComponentIn (A.nonOmegaParams i) m = Ioo s t := by
    refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn hm hmid)
    intro u hu; have hconn := isPreconnected_connectedComponentIn (x := m) (F := A.nonOmegaParams i)
    have hm_mem := mem_connectedComponentIn hm_non
    refine ⟨by by_contra hus; exact (connectedComponentIn_subset _ _
        (hconn.Icc_subset hu hm_mem ⟨le_of_not_gt hus, hm.1.le⟩)) hs,
      by by_contra hut; exact (connectedComponentIn_subset _ _
        (hconn.Icc_subset hm_mem hu ⟨hm.2.le, le_of_not_gt hut⟩)) ht⟩
  exact ⟨hseg, i, m, hm_non, hcomp ▸ isOpen_Ioo, by rw [hseg, hcomp]⟩
/-- On preconnected `S ⊆ A.line i` (`S.Nonempty`) disjoint from `fixedSet`, `T = lineProj j`. -/
theorem exists_ne_projMap_eq_lineProj_of_isPreconnected {i : Fin 3} {S : Set Plane2D}
    (hS_ne : S.Nonempty) (hS_conn : IsPreconnected S) (hS_line : S ⊆ (A.line i : Set Plane2D))
    (hS_nfix : Disjoint S A.fixedSet) :
    ∃ j : Fin 3, j ≠ i ∧ ∀ x ∈ S, A.projMap x = A.lineProj j x := by
  let g : Plane2D → ℝ := fun x ↦ A.lineDist (i + 1) x - A.lineDist (i + 2) x
  have hg_img : IsPreconnected (g '' S) := hS_conn.image g
    ((A.continuous_lineDist (i + 1)).sub (A.continuous_lineDist (i + 2))).continuousOn
  have hg_ne : ∀ x ∈ S, g x ≠ 0 := fun x hx hz ↦ disjoint_left.mp hS_nfix hx
    (A.mem_fixedSet_iff.mpr ((A.isFixedPt_of_mem_line_iff (hS_line hx)).mpr (sub_eq_zero.mp hz)))
  have hij : i ≠ i + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) i
  have hik : i ≠ i + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) i
  rcases hS_ne with ⟨x₀, hx₀⟩; rcases lt_or_gt_of_ne (hg_ne x₀ hx₀) with hneg | hpos
  · refine ⟨i + 2, hik.symm, fun x hx ↦ A.projMap_of_gt hik hij (succ_one_ne_succ_two i).symm
      (hS_line hx) (sub_neg.mp ?_)⟩
    by_contra hge; rcases hg_img.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩
      ⟨hneg.le, (lt_of_le_of_ne (not_lt.mp hge) (hg_ne x hx).symm).le⟩ with ⟨y, hy, hy0⟩
    exact hg_ne y hy hy0
  · refine ⟨i + 1, hij.symm, fun x hx ↦ A.projMap_of_gt hij hik (succ_one_ne_succ_two i)
      (hS_line hx) (sub_pos.mp ?_)⟩
    by_contra hle; rcases hg_img.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
      ⟨(lt_of_le_of_ne (not_lt.mp hle) (hg_ne x hx)).le, hpos.le⟩ with ⟨y, hy, hy0⟩
    exact hg_ne y hy hy0
private theorem lineProj_branch_unique_of_notMem_fixedSet {q : Plane2D} (hq_sp : q ∈ A.space)
    (hq_nfix : q ∉ A.fixedSet) {j₁ j₂ : Fin 3} (h1 : A.projMap q = A.lineProj j₁ q)
    (h2 : A.projMap q = A.lineProj j₂ q) : j₁ = j₂ := by
  by_contra hne
  have hmem : q -ᵥ A.projMap q ∈ ((A.line j₁).direction ⊔ (A.line j₂).direction)ᗮ := by
    rw [(Submodule.orthogonal_gc ℝ Plane2D).l_sup]
    exact ⟨by simpa [h1] using A.vsub_lineProj_mem_orthogonal j₁ q,
      by simpa [h2] using A.vsub_lineProj_mem_orthogonal j₂ q⟩
  rw [codisjoint_iff.mp (A.isCompl_direction hne).2, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
  exact hq_nfix (A.mem_fixedSet_iff.mpr (A.isFixedPt_iff.mpr ⟨hq_sp, hmem.symm⟩))
/-- Every continuity component `Ia ∈ A.omegaComponents` is disjoint from `A.projMap '' Ia`. -/
theorem disjoint_image_projMap_omegaComponent {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) :
    Disjoint (A.projMap '' Ia) Ia := by
  rcases A.omegaComponent_subset_line hIa with ⟨i, hIa_line⟩
  rcases A.exists_ne_projMap_eq_lineProj_of_isPreconnected (A.omegaComponent_nonempty hIa)
    (A.isPreconnected_omegaComponent hIa) hIa_line (A.disjoint_omegaComponent_fixedSet hIa) with
    ⟨j, _, hbranch⟩
  refine disjoint_left.mpr ?_; rintro _ ⟨x, hx, rfl⟩ hmem
  have hj_mem : A.projMap x ∈ A.line j := by rw [hbranch x hx]; exact A.lineProj_mem_line j x
  have hfix : A.projMap (A.projMap x) = A.projMap x := by
    rw [hbranch (A.projMap x) hmem, A.lineProj_of_mem_line hj_mem]
  exact disjoint_left.mp (A.disjoint_omegaComponent_fixedSet hIa) hmem
    (A.mem_fixedSet_iff.mpr (A.isFixedPt_iff.mpr ⟨A.line_subset_space i (hIa_line hmem), hfix⟩))
/-- Local agreement of `projMap` with a unique `lineProj m` near `q ∈ A.space \ A.fixedSet`. -/
theorem eventually_projMap_eq_lineProj_of_notMem_fixedSet {q : Plane2D} (hq_sp : q ∈ A.space)
    (hq_nfix : q ∉ A.fixedSet) :
    ∃ m : Fin 3, (∀ r : Fin 3, r ≠ m → A.lineDist r q < A.lineDist m q) ∧
      (∀ᶠ x in 𝓝 q, A.projMap x = A.lineProj m x) := by
  rcases A.mem_space_iff.mp hq_sp with ⟨i, hqi⟩
  have hne : A.projMap q ≠ q := fun heq ↦
    hq_nfix (A.mem_fixedSet_iff.mpr (A.isFixedPt_iff.mpr ⟨hq_sp, heq⟩))
  rcases A.exists_ne_projMap_eq_lineProj_of_mem_line hqi hne with ⟨m, hmi, _, hlt⟩
  have hstrict : ∀ r : Fin 3, r ≠ m → A.lineDist r q < A.lineDist m q := fun r hrm ↦ by
    rcases (by decide : ∀ a b r : Fin 3, b ≠ a → r ≠ b → r = a ∨ r = -(a + b))
      i m r hmi hrm with rfl | rfl
    · rw [A.lineDist_eq_zero_iff.mpr hqi]; exact (A.lineDist_nonneg _ q).trans_lt hlt
    · exact hlt
  let V : Set Plane2D := ⋂ r ∈ ({r : Fin 3 | r ≠ m} : Set (Fin 3)),
    {x : Plane2D | A.lineDist r x < A.lineDist m x}
  have hV_open : IsOpen V := (toFinite _).isOpen_biInter fun r _ ↦
    isOpen_lt (A.continuous_lineDist r) (A.continuous_lineDist m)
  exact ⟨m, hstrict, Filter.mem_of_superset (hV_open.mem_nhds
    (mem_iInter₂.mpr fun r hr ↦ hstrict r hr)) fun x hx ↦
      A.projMap_eq_lineProj_of_strictMax fun r hr ↦ mem_iInter₂.mp hx r hr⟩
/-- Ambient continuity of `A.projMap` at every `q ∈ A.space \ A.fixedSet`. -/
theorem continuousAt_projMap {q : Plane2D} (hq_sp : q ∈ A.space) (hq_nfix : q ∉ A.fixedSet) :
    ContinuousAt A.projMap q := by
  rcases A.eventually_projMap_eq_lineProj_of_notMem_fixedSet hq_sp hq_nfix with ⟨m, _, hev⟩
  exact (A.continuous_lineProj m).continuousAt.congr (EventuallyEq.symm hev)
/-- Forward invariance of `A.nonPreimageSpace` under `A.projMap^[s]`. -/
theorem iterate_projMap_mem_nonPreimageSpace {x : Plane2D} (hx : x ∈ A.nonPreimageSpace) (s : ℕ) :
    A.projMap^[s] x ∈ A.nonPreimageSpace := by
  induction s with
  | zero => exact hx
  | succ s ih => rw [Function.iterate_succ_apply']; exact A.projMap_mem_nonPreimageSpace ih
/-- Ambient continuity of every iterate `A.projMap^[s]` at `p ∈ A.nonPreimageSpace`. -/
theorem continuousAt_iterate_projMap_of_mem_nonPreimageSpace {p : Plane2D}
    (hp : p ∈ A.nonPreimageSpace) (s : ℕ) : ContinuousAt (A.projMap^[s]) p := by
  induction s with
  | zero => exact continuousAt_id
  | succ s ih =>
    have hs := A.iterate_projMap_mem_nonPreimageSpace hp s
    have hs_nfix : A.projMap^[s] p ∉ A.fixedSet := fun hf ↦
      (A.mem_nonPreimageSpace_iff.mp hs).2 (A.fixedSet_subset_preimageClosure hf)
    rw [Function.iterate_succ']
    exact (A.continuousAt_projMap (A.mem_nonPreimageSpace_iff.mp hs).1 hs_nfix).comp ih

/-! ### Indexed component dynamics, trapping intervals, and periodic-orbit construction -/
private def indexedComponents (A : TriangleArrangement) : Set (Set Plane2D × Fin 3) :=
  {c | ∃ t ∈ A.nonOmegaParams c.2, c.1 = A.lineAt c.2 '' A.paramComp c.2 t}
private theorem indexedComponent_fst_mem {c : Set Plane2D × Fin 3} (hc : c ∈ A.indexedComponents) :
    c.1 ∈ A.omegaComponents := let ⟨t, ht, hI⟩ := hc; ⟨c.2, t, ht, hI⟩
private theorem indexedComponent_subset_line {c : Set Plane2D × Fin 3}
    (hc : c ∈ A.indexedComponents) : c.1 ⊆ (A.line c.2 : Set Plane2D) := by
  rcases hc with ⟨_, _, hI⟩; rw [hI]; rintro _ ⟨s, _, rfl⟩; exact A.lineAt_mem_line c.2 s
private theorem indexedComponent_eq_of_mem {c : Set Plane2D × Fin 3} (hc : c ∈ A.indexedComponents)
    {x : Plane2D} (hx : x ∈ c.1) : A.lineCoord c.2 x ∈ A.nonOmegaParams c.2 ∧
      c.1 = A.lineAt c.2 '' A.paramComp c.2 (A.lineCoord c.2 x) := by
  rcases hc with ⟨t, _, hI⟩
  rcases (hI ▸ hx : x ∈ A.lineAt c.2 '' A.paramComp c.2 t) with ⟨s, hs, rfl⟩
  rw [A.lineCoord_lineAt]
  exact ⟨connectedComponentIn_subset _ _ hs, by rw [hI, paramComp, connectedComponentIn_eq hs]⟩
private def nextIndexedComponent (A : TriangleArrangement) (c : Set Plane2D × Fin 3) :
    Set Plane2D × Fin 3 := by
  classical
  exact if hc : c ∈ A.indexedComponents then
    let hI := A.indexedComponent_fst_mem hc
    let hstep := A.exists_ne_projMap_eq_lineProj_of_isPreconnected (A.omegaComponent_nonempty hI)
      (A.isPreconnected_omegaComponent hI) (A.indexedComponent_subset_line hc)
      (A.disjoint_omegaComponent_fixedSet hI)
    let j := hstep.choose; let x₀ := (A.omegaComponent_nonempty hI).some
    (A.lineAt j '' A.paramComp j (A.lineCoord j (A.projMap x₀)), j)
  else c
private theorem nextIndexedComponent_spec {c : Set Plane2D × Fin 3}
    (hc : c ∈ A.indexedComponents) :
    let c' := A.nextIndexedComponent c
    c' ∈ A.indexedComponents ∧ c'.2 ≠ c.2 ∧ (∀ x ∈ c.1, A.projMap x = A.lineProj c'.2 x) ∧
      A.projMap '' c.1 ⊆ c'.1 ∧
      (∀ x ∈ c.1, c'.1 = A.lineAt c'.2 '' A.paramComp c'.2 (A.lineCoord c'.2 (A.projMap x))) := by
  classical
  dsimp only [nextIndexedComponent]; split_ifs; let hI := A.indexedComponent_fst_mem hc
  let hstep := A.exists_ne_projMap_eq_lineProj_of_isPreconnected (A.omegaComponent_nonempty hI)
    (A.isPreconnected_omegaComponent hI) (A.indexedComponent_subset_line hc)
    (A.disjoint_omegaComponent_fixedSet hI)
  let j := hstep.choose; have hbranch := hstep.choose_spec.2
  let x₀ := (A.omegaComponent_nonempty hI).some
  have hx₀ : x₀ ∈ c.1 := (A.omegaComponent_nonempty hI).some_mem
  let K := (fun x ↦ A.lineCoord j (A.lineProj j x)) '' c.1
  have hK_conn : IsPreconnected K := (A.isPreconnected_omegaComponent hI).image _
    ((A.continuous_lineCoord j).comp (A.continuous_lineProj j)).continuousOn
  have hK_sub : K ⊆ A.nonOmegaParams j := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hy_non := A.projMap_mem_nonPreimageSpace (A.omegaComponent_subset_nonPreimageSpace hI hx)
    rw [mem_nonOmegaParams_iff, A.lineCoord_lineProj, ← A.lineProj_eq_lineAt_lineCoord j x,
      ← hbranch x hx]
    exact (A.mem_nonPreimageSpace_iff.mp hy_non).2
  have hs₀ : A.lineCoord j (A.projMap x₀) ∈ K := by rw [hbranch x₀ hx₀]; exact ⟨x₀, hx₀, rfl⟩
  have hcomp_eq : ∀ x ∈ c.1,
      A.paramComp j (A.lineCoord j (A.projMap x₀)) = A.paramComp j (A.lineCoord j (A.projMap x)) :=
    fun x hx ↦ connectedComponentIn_eq (hK_conn.subset_connectedComponentIn hs₀ hK_sub
      (by rw [hbranch x hx]; exact ⟨x, hx, rfl⟩))
  refine ⟨⟨A.lineCoord j (A.projMap x₀), hK_sub hs₀, rfl⟩, hstep.choose_spec.1, hbranch, ?_,
    fun x hx ↦ by rw [hcomp_eq x hx]⟩
  rintro _ ⟨x, hx, rfl⟩; rw [hcomp_eq x hx]
  have hsx : A.lineCoord j (A.projMap x) ∈ A.nonOmegaParams j := by
    rw [hbranch x hx]; exact hK_sub ⟨x, hx, rfl⟩
  have hpx : A.projMap x ∈ A.line j := by rw [hbranch x hx]; exact A.lineProj_mem_line j x
  exact ⟨A.lineCoord j (A.projMap x), mem_connectedComponentIn hsx, A.lineAt_lineCoord hpx⟩
/-- Every `Ia ∈ A.omegaComponents` maps under `projMap` into a distinct `Ib ∈ A.omegaComponents`. -/
theorem exists_omegaComponent_mapsTo {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) :
    ∃ Ib ∈ A.omegaComponents, A.projMap '' Ia ⊆ Ib ∧ Ib ≠ Ia := by
  rcases hIa with ⟨i, t, ht, hIa_eq⟩; have hc : (Ia, i) ∈ A.indexedComponents := ⟨t, ht, hIa_eq⟩
  have hs := A.nextIndexedComponent_spec hc
  rcases A.omegaComponent_nonempty (A.indexedComponent_fst_mem hc) with ⟨x₀, hx₀⟩
  exact ⟨(A.nextIndexedComponent (Ia, i)).1, A.indexedComponent_fst_mem hs.1, hs.2.2.2.1, fun heq ↦
    disjoint_left.mp (A.disjoint_image_projMap_omegaComponent (A.indexedComponent_fst_mem hc))
      ⟨x₀, hx₀, rfl⟩ (heq ▸ hs.2.2.2.1 ⟨x₀, hx₀, rfl⟩)⟩
/-- Every iterate `A.projMap^[s] '' Ia` of `Ia ∈ A.omegaComponents` lies in a single component. -/
theorem exists_omegaComponent_iterate_mapsTo {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents)
    (s : ℕ) : ∃ Ib ∈ A.omegaComponents, A.projMap^[s] '' Ia ⊆ Ib := by
  induction s with
  | zero => exact ⟨Ia, hIa, by simp⟩
  | succ s ih =>
    rcases ih with ⟨Ic, hIc, hmaps_c⟩
    rcases A.exists_omegaComponent_mapsTo hIc with ⟨Ib, hIb, hmaps_b, _⟩; refine ⟨Ib, hIb, ?_⟩
    rw [Function.iterate_succ', image_comp]; exact (image_mono hmaps_c).trans hmaps_b
private theorem iterate_nextIndexedComponent_mem {c : Set Plane2D × Fin 3}
    (hc : c ∈ A.indexedComponents) (m : ℕ) :
    (A.nextIndexedComponent^[m] c) ∈ A.indexedComponents ∧
      A.projMap^[m] '' c.1 ⊆ (A.nextIndexedComponent^[m] c).1 := by
  induction m with
  | zero => exact ⟨hc, by simp⟩
  | succ m ih =>
    have hspec := A.nextIndexedComponent_spec ih.1
    rw [Function.iterate_succ' A.nextIndexedComponent, Function.iterate_succ' A.projMap,
      Function.comp_apply, image_comp]
    exact ⟨hspec.1, (image_mono ih.2).trans hspec.2.2.2.1⟩
private theorem dist_lineProj_le (j : Fin 3) (x y : Plane2D) :
    dist (A.lineProj j x) (A.lineProj j y) ≤ dist x y := by
  rw [A.lineProj_def, A.lineProj_def, dist_eq_norm, vadd_eq_add, vadd_eq_add,
    add_sub_add_right_eq_sub, ← map_sub]
  exact (Submodule.norm_starProjection_apply_le _ _).trans_eq
    (by rw [dist_eq_norm, vsub_eq_sub, vsub_eq_sub]; congr 1; abel)
private theorem dist_iterate_projMap_le_on_indexedComponent {c : Set Plane2D × Fin 3}
    (hc : c ∈ A.indexedComponents) {m : ℕ} (hm : 1 ≤ m) {x y : Plane2D} (hx : x ∈ c.1)
    (hy : y ∈ c.1) : dist (A.projMap^[m] x) (A.projMap^[m] y) ≤ A.maxCosLineAngle * dist x y := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have h0 := A.nextIndexedComponent_spec hc
  have hd1 : dist (A.projMap x) (A.projMap y) ≤ A.maxCosLineAngle * dist x y := by
    rw [h0.2.2.1 x hx, h0.2.2.1 y hy, A.dist_lineProj_eq_cos_lineAngle_mul_dist
      (A.indexedComponent_subset_line hc hx) (A.indexedComponent_subset_line hc hy)]
    exact mul_le_mul_of_nonneg_right (A.cos_lineAngle_le_maxCosLineAngle h0.2.1.symm) dist_nonneg
  suffices haux : ∀ r : ℕ, ∀ c₁ ∈ A.indexedComponents, ∀ u ∈ c₁.1, ∀ v ∈ c₁.1,
      dist (A.projMap^[r] u) (A.projMap^[r] v) ≤ dist u v by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (haux k _ h0.1 _ (h0.2.2.2.1 ⟨x, hx, rfl⟩) _ (h0.2.2.2.1 ⟨y, hy, rfl⟩)).trans hd1
  intro r; induction r with
  | zero => intro _ _ _ _ _ _; simp
  | succ r ih =>
    intro c₁ hc₁ u hu v hv; have hs1 := A.nextIndexedComponent_spec hc₁
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (ih _ hs1.1 _ (hs1.2.2.2.1 ⟨u, hu, rfl⟩) _ (hs1.2.2.2.1 ⟨v, hv, rfl⟩)).trans
      (by rw [hs1.2.2.1 u hu, hs1.2.2.1 v hv]; exact A.dist_lineProj_le _ u v)
private theorem nextIndexedComponent_eq_of_inter_nonempty {c₁ c₂ : Set Plane2D × Fin 3}
    (hc₁ : c₁ ∈ A.indexedComponents) (hc₂ : c₂ ∈ A.indexedComponents) (hne_idx : c₁.2 ≠ c₂.2)
    (hinter : (c₁.1 ∩ c₂.1).Nonempty) : A.nextIndexedComponent c₁ = A.nextIndexedComponent c₂ := by
  rcases hinter with ⟨v, hv1, hv2⟩; let k : Fin 3 := -(c₁.2 + c₂.2)
  have hv_eq : v = A.vertex k := A.eq_vertex_of_mem_lines
    ((by decide : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a) c₁.2 c₂.2 hne_idx)
    ((by decide : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ b) c₁.2 c₂.2 hne_idx) hne_idx
    (A.indexedComponent_subset_line hc₁ hv1) (A.indexedComponent_subset_line hc₂ hv2)
  have hs1 := A.nextIndexedComponent_spec hc₁; have hs2 := A.nextIndexedComponent_spec hc₂
  have hv_sp : v ∈ A.space := A.line_subset_space c₁.2 (A.indexedComponent_subset_line hc₁ hv1)
  have hv_nfix : v ∉ A.fixedSet := hv_eq ▸ A.vertex_notMem_fixedSet k
  have hproj_v : A.projMap v = A.lineProj k v := by rw [hv_eq, A.projMap_vertex]
  have hj1 := A.lineProj_branch_unique_of_notMem_fixedSet hv_sp hv_nfix (hs1.2.2.1 v hv1) hproj_v
  have hj2 := A.lineProj_branch_unique_of_notMem_fixedSet hv_sp hv_nfix (hs2.2.2.1 v hv2) hproj_v
  exact Prod.ext (by rw [hs1.2.2.2.2 v hv1, hs2.2.2.2.2 v hv2, hj1, hj2]) (hj1.trans hj2.symm)
/-- Trapping interval: `I ∈ omegaComponents` with `T^[n] '' I ⊆ I` (`n > 1`) and prior disjoint. -/
def IsTrappingInterval (A : TriangleArrangement) (I : Set Plane2D) : Prop :=
  I ∈ A.omegaComponents ∧ ∃ n > 1, A.projMap^[n] '' I ⊆ I ∧
    ∀ r, 1 ≤ r → r < n → Disjoint (A.projMap^[r] '' I) I
theorem isTrappingInterval_def (I : Set Plane2D) :
    A.IsTrappingInterval I = (I ∈ A.omegaComponents ∧ ∃ n > 1, A.projMap^[n] '' I ⊆ I ∧
      ∀ r, 1 ≤ r → r < n → Disjoint (A.projMap^[r] '' I) I) := by rfl
theorem isTrappingInterval_iff {I : Set Plane2D} :
    A.IsTrappingInterval I ↔ I ∈ A.omegaComponents ∧ ∃ n > 1, A.projMap^[n] '' I ⊆ I ∧
      ∀ r, 1 ≤ r → r < n → Disjoint (A.projMap^[r] '' I) I := by rfl
/-- Uniqueness of the minimal return period of a trapping interval. -/
theorem IsTrappingInterval.returnPeriod_unique {I : Set Plane2D} (hI : I ∈ A.omegaComponents)
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) (hsub₁ : A.projMap^[n₁] '' I ⊆ I)
    (hdisj₁ : ∀ r, 1 ≤ r → r < n₁ → Disjoint (A.projMap^[r] '' I) I)
    (hsub₂ : A.projMap^[n₂] '' I ⊆ I)
    (hdisj₂ : ∀ r, 1 ≤ r → r < n₂ → Disjoint (A.projMap^[r] '' I) I) : n₁ = n₂ := by
  rcases A.omegaComponent_nonempty hI with ⟨x, hx⟩; rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · exact (disjoint_left.mp (hdisj₂ n₁ (by omega) hlt) ⟨x, hx, rfl⟩ (hsub₁ ⟨x, hx, rfl⟩)).elim
  · exact heq
  · exact (disjoint_left.mp (hdisj₁ n₂ (by omega) hgt) ⟨x, hx, rfl⟩ (hsub₂ ⟨x, hx, rfl⟩)).elim
/-- Minimal return period `n > 1` of a trapping interval `I` ($0$ if `I` is not trapping). -/
def minReturnPeriod (A : TriangleArrangement) (I : Set Plane2D) : ℕ := by
  classical exact if h : A.IsTrappingInterval I then (A.isTrappingInterval_iff.mp h).2.choose else 0
theorem minReturnPeriod_def (I : Set Plane2D) : A.minReturnPeriod I = by
    classical
    exact if h : A.IsTrappingInterval I then (A.isTrappingInterval_iff.mp h).2.choose else 0 := by
  rfl
private theorem IsTrappingInterval.minReturnPeriod_spec {I : Set Plane2D}
    (h : A.IsTrappingInterval I) : 1 < A.minReturnPeriod I ∧
      A.projMap^[A.minReturnPeriod I] '' I ⊆ I ∧
      ∀ r, 1 ≤ r → r < A.minReturnPeriod I → Disjoint (A.projMap^[r] '' I) I := by
  classical rw [minReturnPeriod_def]; split_ifs; exact (A.isTrappingInterval_iff.mp h).2.choose_spec
/-- Every trapping interval has minimal return period strictly greater than $1$. -/
theorem IsTrappingInterval.one_lt_minReturnPeriod {I : Set Plane2D} (h : A.IsTrappingInterval I) :
    1 < A.minReturnPeriod I := h.minReturnPeriod_spec.1
/-- `A.projMap^[A.minReturnPeriod I]` maps a trapping interval `I` into itself. -/
theorem IsTrappingInterval.image_iterate_minReturnPeriod_subset {I : Set Plane2D}
    (h : A.IsTrappingInterval I) : A.projMap^[A.minReturnPeriod I] '' I ⊆ I :=
  h.minReturnPeriod_spec.2.1
/-- Positive iterates strictly before `minReturnPeriod` map `I` disjointly from `I`. -/
theorem IsTrappingInterval.disjoint_image_iterate_of_lt {I : Set Plane2D}
    (h : A.IsTrappingInterval I) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < A.minReturnPeriod I) :
    Disjoint (A.projMap^[r] '' I) I := h.minReturnPeriod_spec.2.2 r hr1 hrn
/-- Characterization of `A.minReturnPeriod I` by return inclusion and earlier disjointness. -/
theorem IsTrappingInterval.minReturnPeriod_eq_of_spec {I : Set Plane2D}
    (h : A.IsTrappingInterval I) {n : ℕ} (hn : 1 < n) (hsub : A.projMap^[n] '' I ⊆ I)
    (hdisj : ∀ r, 1 ≤ r → r < n → Disjoint (A.projMap^[r] '' I) I) : A.minReturnPeriod I = n :=
  IsTrappingInterval.returnPeriod_unique (A.isTrappingInterval_iff.mp h).1 h.one_lt_minReturnPeriod
    hn h.image_iterate_minReturnPeriod_subset (fun _ ↦ h.disjoint_image_iterate_of_lt) hsub hdisj
/-- Pointwise characterization of trapping intervals matching `n = min {r > 1 : T^r(x) ∈ I}`. -/
theorem isTrappingInterval_iff_forall_mem {I : Set Plane2D} :
    A.IsTrappingInterval I ↔ I ∈ A.omegaComponents ∧ ∃ n > 1, ∀ x ∈ I,
      A.projMap^[n] x ∈ I ∧ ∀ r, 1 < r → r < n → A.projMap^[r] x ∉ I := by
  refine ⟨fun ⟨hI, n, hn, hsub, hdisj⟩ ↦ ⟨hI, n, hn, fun x hx ↦ ⟨hsub ⟨x, hx, rfl⟩,
    fun r hr1 hrn hmem ↦ disjoint_left.mp (hdisj r (by omega) hrn) ⟨x, hx, rfl⟩ hmem⟩⟩, ?_⟩
  rintro ⟨hI, n, hn, hpt⟩; refine ⟨hI, n, hn, by rintro _ ⟨x, hx, rfl⟩; exact (hpt x hx).1, ?_⟩
  intro r hr1 hrn; rcases eq_or_lt_of_le hr1 with rfl | hr_gt1
  · simpa using A.disjoint_image_projMap_omegaComponent hI
  · exact disjoint_left.mpr (by rintro _ ⟨x, hx, rfl⟩ hmem; exact (hpt x hx).2 r hr_gt1 hrn hmem)
private theorem isTrappingInterval_of_periodic_indexedComponent {c : Set Plane2D × Fin 3}
    (hc : c ∈ A.indexedComponents) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hper₀ : A.nextIndexedComponent^[n₀] c = c) :
    ∃ d ≤ n₀, 1 ≤ d ∧ A.nextIndexedComponent^[d] c = c ∧
      A.IsTrappingInterval c.1 ∧ A.minReturnPeriod c.1 = d := by
  classical
  let P : ℕ → Prop := fun d ↦ 1 ≤ d ∧ A.nextIndexedComponent^[d] c = c
  have hexP : ∃ d, P d := ⟨n₀, hn₀, hper₀⟩
  let d := Nat.find hexP; have hd1 : 1 ≤ d := (Nat.find_spec hexP).1
  have hper : A.nextIndexedComponent^[d] c = c := (Nat.find_spec hexP).2
  have hmin : ∀ r, 1 ≤ r → r < d → A.nextIndexedComponent^[r] c ≠ c :=
    fun r hr1 hrd heq ↦ Nat.find_min hexP hrd ⟨hr1, heq⟩
  have hd_gt1 : 1 < d := by
    rcases eq_or_lt_of_le hd1 with h1 | hgt
    · rw [← h1, Function.iterate_one] at hper
      exact ((A.nextIndexedComponent_spec hc).2.1 (congrArg Prod.snd hper)).elim
    · exact hgt
  have hsub : A.projMap^[d] '' c.1 ⊆ c.1 := by
    have hm := (A.iterate_nextIndexedComponent_mem hc d).2; rwa [hper] at hm
  have hdisj : ∀ r, 1 ≤ r → r < d → Disjoint (A.projMap^[r] '' c.1) c.1 := by
    intro r hr1 hrd; by_contra hndisj; rw [not_disjoint_iff_nonempty_inter] at hndisj
    let cr := A.nextIndexedComponent^[r] c; have hcr := A.iterate_nextIndexedComponent_mem hc r
    have hinter_cr : (cr.1 ∩ c.1).Nonempty := hndisj.mono (inter_subset_inter_left _ hcr.2)
    by_cases hidx : cr.2 = c.2
    · rcases hinter_cr with ⟨v, hv_cr, hv_c⟩
      have heq1 := (A.indexedComponent_eq_of_mem hcr.1 hv_cr).2
      have heq2 := (A.indexedComponent_eq_of_mem hc hv_c).2
      rw [hidx] at heq1; exact hmin r hr1 hrd (Prod.ext (heq1.trans heq2.symm) hidx)
    · have hiter_eq := congrArg (A.nextIndexedComponent^[d - 1])
        (A.nextIndexedComponent_eq_of_inter_nonempty hcr.1 hc hidx hinter_cr)
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        show (d - 1).succ = d by omega, ← Function.iterate_add_apply, add_comm d r,
        Function.iterate_add_apply, hper] at hiter_eq
      exact hmin r hr1 hrd hiter_eq
  have htrap : A.IsTrappingInterval c.1 := ⟨A.indexedComponent_fst_mem hc, d, hd_gt1, hsub, hdisj⟩
  exact ⟨d, Nat.find_min' hexP ⟨hn₀, hper₀⟩, hd1, hper, htrap,
    htrap.minReturnPeriod_eq_of_spec hd_gt1 hsub hdisj⟩
private theorem exists_ball_iterate_nonexpansive {p : Plane2D} (hp : p ∈ A.nonPreimageSpace)
    (s : ℕ) : ∃ δ > 0, ∀ x ∈ ball p δ, (∀ r < s, A.projMap^[r] x ∉ A.fixedSet) ∧
      dist (A.projMap^[s] x) (A.projMap^[s] p) ≤ dist x p := by
  induction s with
  | zero => exact ⟨1, zero_lt_one, fun x _ ↦ ⟨fun _ hr ↦ by omega, by simp⟩⟩
  | succ s ih =>
    rcases ih with ⟨δ₀, hδ₀, hih⟩; have hs := A.iterate_projMap_mem_nonPreimageSpace hp s
    have hs_nfix : A.projMap^[s] p ∉ A.fixedSet := fun hf ↦
      (A.mem_nonPreimageSpace_iff.mp hs).2 (A.fixedSet_subset_preimageClosure hf)
    rcases A.eventually_projMap_eq_lineProj_of_notMem_fixedSet
      (A.mem_nonPreimageSpace_iff.mp hs).1 hs_nfix with ⟨m, _, hev⟩
    rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem (A.fixedSet_finite.isClosed.isOpen_compl.mem_nhds hs_nfix) hev) with
      ⟨δ₁, hδ₁, hball₁⟩
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx ↦ ?_⟩
    have hx₀ : x ∈ ball p δ₀ := mem_ball.mpr ((mem_ball.mp hx).trans_le (min_le_left _ _))
    have hxs : A.projMap^[s] x ∈ ball (A.projMap^[s] p) δ₁ := mem_ball.mpr
      ((hih x hx₀).2.trans_lt ((mem_ball.mp hx).trans_le (min_le_right _ _)))
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl <;>
        [exact (hih x hx₀).1 r hlt; exact (hball₁ hxs).1]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (hball₁ hxs).2,
        (hball₁ (mem_ball_self hδ₁)).2]
      exact (A.dist_lineProj_le m _ _).trans (hih x hx₀).2
/-- Every periodic point `p ∈ A.space` of minimal period `n > 1` generates a trapping interval. -/
theorem exists_trappingInterval_of_periodicPt {p : Plane2D} (hp_sp : p ∈ A.space) {n : ℕ}
    (hmin : minimalPeriod A.projMap p = n) (hn : 1 < n) :
    p ∈ A.nonPreimageSpace ∧ ∃ I ∈ A.omegaComponents, p ∈ I ∧ I.Nontrivial ∧
      A.IsTrappingInterval I ∧ A.minReturnPeriod I = n := by
  have hper : IsPeriodicPt A.projMap n p := hmin ▸ isPeriodicPt_minimalPeriod A.projMap p
  have hp_non : p ∈ A.nonPreimageSpace := by
    rw [A.mem_nonPreimageSpace_iff]; refine ⟨hp_sp, fun hpre ↦ ?_⟩
    rcases (A.mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
    have hfix_k : A.IsFixedPt (A.projMap^[k] p) := A.mem_fixedSet_iff.mp hk
    have hnk : (n * k - k) + k = n * k := Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (by omega))
    have hp_eq : p = A.projMap^[k] p := (hper.mul_const k).eq.symm.trans
      (by rw [← hnk, Function.iterate_add_apply]; exact hfix_k.iterate_eq _)
    have hper1 : IsPeriodicPt A.projMap 1 p := by
      change A.projMap p = p; rw [hp_eq]; exact (A.isFixedPt_iff.mp hfix_k).2
    have := hper1.minimalPeriod_le zero_lt_one; omega
  let q := A.projMap^[n - 1] p; have hq_non := A.iterate_projMap_mem_nonPreimageSpace hp_non (n - 1)
  have hq_sp := (A.mem_nonPreimageSpace_iff.mp hq_non).1
  have hq_nfix : q ∉ A.fixedSet := fun hf ↦
    (A.mem_nonPreimageSpace_iff.mp hq_non).2 (A.fixedSet_subset_preimageClosure hf)
  rcases A.eventually_projMap_eq_lineProj_of_notMem_fixedSet hq_sp hq_nfix with ⟨i, _, hev_q⟩
  have hp_eq_proj : A.projMap q = p := by
    rw [(Function.iterate_succ_apply' A.projMap (n - 1) p).symm, show (n - 1).succ = n by omega]
    exact hper.eq
  have hproj_q : A.projMap q = A.lineProj i q := hev_q.self_of_nhds
  have hp_line : p ∈ A.line i := by rw [← hp_eq_proj, hproj_q]; exact A.lineProj_mem_line i q
  let t₀ := A.lineCoord i p
  have ht₀_non : t₀ ∈ A.nonOmegaParams i := by
    rw [mem_nonOmegaParams_iff, A.lineAt_lineCoord hp_line]
    exact (A.mem_nonPreimageSpace_iff.mp hp_non).2
  let I := A.lineAt i '' A.paramComp i t₀
  let c₀ : Set Plane2D × Fin 3 := (I, i); have hc₀ : c₀ ∈ A.indexedComponents := ⟨t₀, ht₀_non, rfl⟩
  have hp_I : p ∈ I := by
    rw [← A.lineAt_lineCoord hp_line]; exact ⟨t₀, mem_connectedComponentIn ht₀_non, rfl⟩
  have hcn_eq : A.nextIndexedComponent^[n] c₀ = c₀ := by
    let cl := A.nextIndexedComponent^[n - 1] c₀
    have hcl := A.iterate_nextIndexedComponent_mem hc₀ (n - 1)
    have hq_mem : q ∈ cl.1 := hcl.2 ⟨p, hp_I, rfl⟩; have hsl := A.nextIndexedComponent_spec hcl.1
    have hidx_eq : (A.nextIndexedComponent cl).2 = i :=
      A.lineProj_branch_unique_of_notMem_fixedSet hq_sp hq_nfix (hsl.2.2.1 q hq_mem) hproj_q
    have hsucc : A.nextIndexedComponent cl = c₀ :=
      Prod.ext (by rw [hsl.2.2.2.2 q hq_mem, hidx_eq, hp_eq_proj]) hidx_eq
    rwa [(Function.iterate_succ_apply' A.nextIndexedComponent (n - 1) c₀).symm,
      show (n - 1).succ = n by omega] at hsucc
  rcases A.isTrappingInterval_of_periodic_indexedComponent hc₀ (by omega) hcn_eq with
    ⟨d, hd_le_n, hd1, hd_per, htrap, hmin_ret⟩
  have hd_eq_n : d = n := by
    have hsub_d : A.projMap^[d] '' I ⊆ I := by
      have hm := (A.iterate_nextIndexedComponent_mem hc₀ d).2; rwa [hd_per] at hm
    have hbound := A.dist_iterate_projMap_le_on_indexedComponent hc₀
      (by nlinarith : 1 ≤ n * d) hp_I (hsub_d ⟨p, hp_I, rfl⟩)
    have hnd_p : A.projMap^[n * d] p = p := (hper.mul_const d).eq
    have hnd_pd : A.projMap^[n * d] (A.projMap^[d] p) = A.projMap^[d] p := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hnd_p]
    rw [hnd_p, hnd_pd] at hbound
    have hper_d : IsPeriodicPt A.projMap d p := (dist_eq_zero.mp
      (by nlinarith [dist_nonneg (x := p) (y := A.projMap^[d] p), A.maxCosLineAngle_lt_one])).symm
    have := hmin ▸ hper_d.minimalPeriod_le hd1; omega
  rcases A.exists_ball_iterate_nonexpansive hp_non n with ⟨δ, hδ, hball⟩
  have hball_inv : ∀ x ∈ ball p δ, A.projMap^[n] x ∈ ball p δ := fun x hx ↦ by
    have h := (hball x hx).2; rw [hper.eq] at h; exact mem_ball.mpr (h.trans_lt (mem_ball.mp hx))
  have hball_nfix : ∀ x ∈ ball p δ, ∀ k : ℕ, A.projMap^[k] x ∉ A.fixedSet := fun x hx k ↦ by
    have hiter : ∀ m : ℕ, A.projMap^[m * n] x ∈ ball p δ := Nat.rec (by simpa using hx)
      fun m ih ↦ by rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]; exact hball_inv _ ih
    have hk := (hball _ (hiter (k / n))).1 (k % n) (Nat.mod_lt k (by omega))
    rwa [← Function.iterate_add_apply, add_comm, mul_comm, Nat.div_add_mod] at hk
  let ε := δ / (2 * A.sideLength i)
  have hε : 0 < ε := div_pos hδ (mul_pos zero_lt_two (A.sideLength_pos i))
  have hIcc_sub : Icc t₀ (t₀ + ε) ⊆ A.nonOmegaParams i := fun t ⟨ht1, ht2⟩ hpre ↦ by
    rcases (A.mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
    have hmem_ball : A.lineAt i t ∈ ball p δ := by
      rw [mem_ball, ← A.lineAt_lineCoord hp_line, A.dist_lineAt, show A.lineCoord i p = t₀ from rfl,
        abs_of_nonneg (sub_nonneg.mpr ht1)]
      have hle : (t - t₀) * A.sideLength i ≤ ε * A.sideLength i :=
        mul_le_mul_of_nonneg_right (by linarith) (A.sideLength_pos i).le
      have heq : ε * A.sideLength i = δ / 2 := by dsimp [ε]; field_simp [(A.sideLength_pos i).ne']
      linarith
    exact hball_nfix _ hmem_ball k hk
  have hmid_mem : A.lineAt i (t₀ + ε) ∈ I := ⟨t₀ + ε,
    isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, by linarith⟩ hIcc_sub
      ⟨by linarith, le_rfl⟩, rfl⟩
  have hI_nontriv : I.Nontrivial := ⟨p, hp_I, A.lineAt i (t₀ + ε), hmid_mem, fun heq ↦ by
    have := (A.lineAt_injective i) (heq.symm.trans (A.lineAt_lineCoord hp_line).symm)
    dsimp [t₀] at this; linarith⟩
  exact ⟨hp_non, I, A.indexedComponent_fst_mem hc₀, hp_I, hI_nontriv, htrap, hmin_ret.trans hd_eq_n⟩

/-! ### Locally finite $\Omega$, finite orbit interval cover, and trapping interval existence -/
/-- Local finiteness of $\Omega$: every closed ball contains finitely many points of $\Omega$. -/
def HasLocallyFiniteOmega (A : TriangleArrangement) : Prop :=
  ∀ R : ℝ, (A.preimageClosure ∩ closedBall 0 R).Finite
theorem hasLocallyFiniteOmega_def :
    A.HasLocallyFiniteOmega = ∀ R : ℝ, (A.preimageClosure ∩ closedBall 0 R).Finite := by rfl
/-- Under `HasLocallyFiniteOmega`, every compact parameter interval meets $\Omega$ finitely. -/
theorem HasLocallyFiniteOmega.finite_omegaParams_inter_Icc (hfin : A.HasLocallyFiniteOmega)
    (i : Fin 3) (a b : ℝ) : {t ∈ Icc a b | A.lineAt i t ∈ A.preimageClosure}.Finite := by
  rcases isBounded_iff_subset_closedBall 0 |>.mp
    (isCompact_Icc.image (A.continuous_lineAt i)).isBounded with ⟨R, hR⟩
  exact ((hfin R).preimage (A.lineAt_injective i).injOn).subset
    fun t ⟨ht_Icc, ht_pre⟩ ↦ ⟨ht_pre, hR ⟨t, ht_Icc, rfl⟩⟩
/-- Under `HasLocallyFiniteOmega`, each parameter complement `A.nonOmegaParams i` is open. -/
theorem HasLocallyFiniteOmega.isOpen_nonOmegaParams (hfin : A.HasLocallyFiniteOmega) (i : Fin 3) :
    IsOpen (A.nonOmegaParams i) := by
  rw [isOpen_iff_mem_nhds]; intro t ht
  let F := {s ∈ Icc (t - 1) (t + 1) | A.lineAt i s ∈ A.preimageClosure}
  have hopen : IsOpen (Ioo (t - 1) (t + 1) \ F) :=
    isOpen_Ioo.sdiff (hfin.finite_omegaParams_inter_Icc i (t - 1) (t + 1)).isClosed
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨⟨by linarith, by linarith⟩,
    fun ⟨_, hpre⟩ ↦ ht hpre⟩) ?_
  rintro s ⟨⟨hs1, hs2⟩, hsF⟩ hpre; exact hsF ⟨⟨hs1.le, hs2.le⟩, hpre⟩
/-- Under `HasLocallyFiniteOmega`, `openOmegaIntervals` coincides with `omegaComponents`. -/
theorem HasLocallyFiniteOmega.openOmegaIntervals_eq_omegaComponents
    (hfin : A.HasLocallyFiniteOmega) : A.openOmegaIntervals = A.omegaComponents :=
  TriangleArrangement.openOmegaIntervals_eq_omegaComponents hfin.isOpen_nonOmegaParams
/-- Under `HasLocallyFiniteOmega`, `A.nonPreimageSpace` is nonempty. -/
theorem HasLocallyFiniteOmega.nonPreimageSpace_nonempty (hfin : A.HasLocallyFiniteOmega) :
    A.nonPreimageSpace.Nonempty := by
  rcases ((Icc_infinite zero_lt_one).sdiff
    (hfin.finite_omegaParams_inter_Icc 0 0 1)).nonempty with ⟨t, ht_Icc, ht_nF⟩
  exact ⟨A.lineAt 0 t, A.mem_nonPreimageSpace_iff.mpr
    ⟨A.line_subset_space 0 (A.lineAt_mem_line 0 t), fun hpre ↦ ht_nF ⟨ht_Icc, hpre⟩⟩⟩
/-- Under `HasLocallyFiniteOmega`, `A.omegaComponents` is nonempty. -/
theorem HasLocallyFiniteOmega.omegaComponents_nonempty (hfin : A.HasLocallyFiniteOmega) :
    A.omegaComponents.Nonempty := by
  rcases hfin.nonPreimageSpace_nonempty with ⟨x, hx⟩
  rcases A.mem_space_iff.mp (A.mem_nonPreimageSpace_iff.mp hx).1 with ⟨i, hxi⟩
  refine ⟨A.lineAt i '' A.paramComp i (A.lineCoord i x), i, A.lineCoord i x, ?_, rfl⟩
  rw [mem_nonOmegaParams_iff, A.lineAt_lineCoord hxi]; exact (A.mem_nonPreimageSpace_iff.mp hx).2
private theorem HasLocallyFiniteOmega.finite_indexedComponents_inter_closedBall
    (hfin : A.HasLocallyFiniteOmega) (R : ℝ) :
    {c ∈ A.indexedComponents | (c.1 ∩ closedBall 0 R).Nonempty}.Finite := by
  classical
  have hline_fin : ∀ i : Fin 3,
      {I : Set Plane2D | (I, i) ∈ A.indexedComponents ∧ (I ∩ closedBall 0 R).Nonempty}.Finite := by
    intro i; have hs_pos := A.sideLength_pos i
    let M := (max R 0 + ‖A.vertex (i + 1)‖) / A.sideLength i + 1
    have hpre_sub : (A.lineAt i) ⁻¹' closedBall 0 R ⊆ Icc (-M) M := fun t ht ↦ by
      rw [mem_preimage, mem_closedBall, dist_zero_right] at ht
      have hdist : dist (A.lineAt i t) (A.lineAt i 0) ≤ max R 0 + ‖A.vertex (i + 1)‖ := by
        rw [A.lineAt_zero]; linarith [dist_le_norm_add_norm (A.lineAt i t) (A.vertex (i + 1)),
          le_max_left R 0]
      rw [A.dist_lineAt, sub_zero] at hdist
      have hdiv := (le_div_iff₀ hs_pos).mpr hdist; exact abs_le.mp (by dsimp [M]; linarith)
    let F := {s ∈ Icc (-M) M | A.lineAt i s ∈ A.preimageClosure}
    have hF_fin : F.Finite := hfin.finite_omegaParams_inter_Icc i (-M) M
    let C : Set (Set ℝ) :=
      {J | (∃ t ∈ A.nonOmegaParams i, J = connectedComponentIn (A.nonOmegaParams i) t) ∧
        (J ∩ Icc (-M) M).Nonempty}
    let pt : Set ℝ → ℝ := fun J ↦ if h : (J ∩ Icc (-M) M).Nonempty then h.some else 0
    have hp_mem : ∀ J, (J ∩ Icc (-M) M).Nonempty → pt J ∈ J ∩ Icc (-M) M := fun J h ↦ by
      dsimp [pt]; split_ifs; exact h.some_mem
    let cut : Set ℝ → Set ℝ := fun J ↦ {z ∈ F | z < pt J}
    have hcut_eq : ∀ a b : ℝ, a ∈ A.nonOmegaParams i → b ∈ A.nonOmegaParams i →
        a ∈ Icc (-M) M → b ∈ Icc (-M) M → {z ∈ F | z < a} = {z ∈ F | z < b} → a ≤ b →
        connectedComponentIn (A.nonOmegaParams i) a =
          connectedComponentIn (A.nonOmegaParams i) b := fun a b ha hb haI hbI heq hab ↦ by
      have hsub : Icc a b ⊆ A.nonOmegaParams i := fun z hz hpre ↦ by
        have hza : a < z := lt_of_le_of_ne hz.1 fun h ↦ ha (h ▸ hpre)
        have hzb : z < b := lt_of_le_of_ne hz.2 fun h ↦ hb (h.symm ▸ hpre)
        have hz_in : z ∈ {w ∈ F | w < b} := ⟨⟨⟨haI.1.trans hz.1, hz.2.trans hbI.2⟩, hpre⟩, hzb⟩
        rw [← heq] at hz_in; exact lt_irrefl _ (hza.trans hz_in.2)
      exact connectedComponentIn_eq
        (isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, hab⟩ hsub ⟨hab, le_rfl⟩)
    have hcut_inj : Set.InjOn cut C := by
      rintro J₁ ⟨⟨t₁, _, rfl⟩, hne₁⟩ J₂ ⟨⟨t₂, _, rfl⟩, hne₂⟩ heq
      have hp₁ := hp_mem _ hne₁; have hp₂ := hp_mem _ hne₂
      rw [connectedComponentIn_eq hp₁.1, connectedComponentIn_eq hp₂.1]
      rcases le_total (pt (connectedComponentIn (A.nonOmegaParams i) t₁))
        (pt (connectedComponentIn (A.nonOmegaParams i) t₂)) with hle | hge
      · exact hcut_eq _ _ (connectedComponentIn_subset _ _ hp₁.1)
          (connectedComponentIn_subset _ _ hp₂.1) hp₁.2 hp₂.2 heq hle
      · exact (hcut_eq _ _ (connectedComponentIn_subset _ _ hp₂.1)
          (connectedComponentIn_subset _ _ hp₁.1) hp₂.2 hp₁.2 heq.symm hge).symm
    have hC_fin : C.Finite := (hF_fin.powerset.subset
      (by rintro _ ⟨J, _, rfl⟩ z hz; exact hz.1)).of_finite_image hcut_inj
    refine (hC_fin.image (fun J ↦ A.lineAt i '' J)).subset ?_
    rintro I ⟨⟨t, ht, hI⟩, ⟨p, hpI, hpB⟩⟩; dsimp only at ht hI
    rw [hI] at hpI; rcases hpI with ⟨s, hs, rfl⟩
    exact ⟨connectedComponentIn (A.nonOmegaParams i) t,
      ⟨⟨t, ht, rfl⟩, ⟨s, hs, hpre_sub hpB⟩⟩, hI.symm⟩
  exact (finite_iUnion fun i ↦ (hline_fin i).image (fun I ↦ (I, i))).subset
    fun ⟨I, i⟩ hc ↦ mem_iUnion.mpr ⟨i, I, hc, rfl⟩
/-- Under `HasLocallyFiniteOmega`, every closed ball meets finitely many `omegaComponents`. -/
theorem HasLocallyFiniteOmega.finite_omegaComponents_inter_closedBall
    (hfin : A.HasLocallyFiniteOmega) (R : ℝ) :
    {I ∈ A.omegaComponents | (I ∩ closedBall 0 R).Nonempty}.Finite := by
  refine ((hfin.finite_indexedComponents_inter_closedBall R).image Prod.fst).subset ?_
  rintro I ⟨⟨i, t, ht, hI⟩, hinter⟩; exact ⟨(I, i), ⟨⟨t, ht, hI⟩, hinter⟩, rfl⟩
/-- Finite interval orbit cover under `HasLocallyFiniteOmega`. -/
theorem exists_finset_omegaComponents_orbit_subset (hfin : A.HasLocallyFiniteOmega)
    {Ia : Set Plane2D} (hIa : Ia ∈ A.omegaComponents) {x : Plane2D} (hx : x ∈ Ia) :
    ∃ S : Finset (Set Plane2D), (↑S : Set (Set Plane2D)) ⊆ A.omegaComponents ∧
      A.orbit x ⊆ ⋃ I ∈ S, I := by
  have hx_non := A.omegaComponent_subset_nonPreimageSpace hIa hx
  rcases isBounded_iff_subset_closedBall 0 |>.mp
    (A.orbit_isBounded (A.mem_nonPreimageSpace_iff.mp hx_non).1) with ⟨R, hR⟩
  have hS_fin := hfin.finite_omegaComponents_inter_closedBall R
  refine ⟨hS_fin.toFinset, fun I hI ↦ (hS_fin.mem_toFinset.mp hI).1, fun y hy ↦ ?_⟩
  rcases A.mem_orbit_iff.mp hy with ⟨m, rfl⟩
  have hm_non := A.iterate_projMap_mem_nonPreimageSpace hx_non m
  rcases A.mem_space_iff.mp (A.mem_nonPreimageSpace_iff.mp hm_non).1 with ⟨i, hmi⟩
  let t := A.lineCoord i (A.projMap^[m] x)
  have ht : t ∈ A.nonOmegaParams i := by
    rw [mem_nonOmegaParams_iff, A.lineAt_lineCoord hmi]
    exact (A.mem_nonPreimageSpace_iff.mp hm_non).2
  have hIm_mem : A.projMap^[m] x ∈ A.lineAt i '' A.paramComp i t := by
    rw [← A.lineAt_lineCoord hmi]; exact ⟨t, mem_connectedComponentIn ht, rfl⟩
  exact mem_biUnion (hS_fin.mem_toFinset.mpr
    ⟨⟨i, t, ht, rfl⟩, ⟨A.projMap^[m] x, hIm_mem, hR (A.mem_orbit_iff.mpr ⟨m, rfl⟩)⟩⟩) hIm_mem
/-- Under `HasLocallyFiniteOmega`, every `x ∈ A.nonPreimageSpace` enters a trapping interval. -/
theorem exists_iterate_mem_trappingInterval (hfin : A.HasLocallyFiniteOmega) {x : Plane2D}
    (hx : x ∈ A.nonPreimageSpace) :
    ∃ k : ℕ, ∃ Ia, A.IsTrappingInterval Ia ∧ A.projMap^[k] x ∈ Ia := by
  have hx_sp := (A.mem_nonPreimageSpace_iff.mp hx).1
  rcases A.mem_space_iff.mp hx_sp with ⟨i₀, hxi₀⟩
  rcases isBounded_iff_subset_closedBall 0 |>.mp (A.orbit_isBounded hx_sp) with ⟨R, hR⟩
  let t₀ := A.lineCoord i₀ x
  have ht₀ : t₀ ∈ A.nonOmegaParams i₀ := by
    rw [mem_nonOmegaParams_iff, A.lineAt_lineCoord hxi₀]; exact (A.mem_nonPreimageSpace_iff.mp hx).2
  let c₀ : Set Plane2D × Fin 3 := (A.lineAt i₀ '' A.paramComp i₀ t₀, i₀)
  have hc₀ : c₀ ∈ A.indexedComponents := ⟨t₀, ht₀, rfl⟩
  have hx_c₀ : x ∈ c₀.1 := by
    rw [← A.lineAt_lineCoord hxi₀]; exact ⟨t₀, mem_connectedComponentIn ht₀, rfl⟩
  let F := {c ∈ A.indexedComponents | (c.1 ∩ closedBall 0 R).Nonempty}
  have : Finite F := (hfin.finite_indexedComponents_inter_closedBall R).to_subtype
  let seqF : ℕ → F := fun m ↦ ⟨A.nextIndexedComponent^[m] c₀,
    let hm := A.iterate_nextIndexedComponent_mem hc₀ m
    ⟨hm.1, ⟨A.projMap^[m] x, hm.2 ⟨x, hx_c₀, rfl⟩, hR (A.mem_orbit_iff.mpr ⟨m, rfl⟩)⟩⟩⟩
  rcases Finite.exists_ne_map_eq_of_infinite seqF with ⟨a, b, hab_ne, hab_eq⟩
  have hex_per : ∃ k d : ℕ, 1 ≤ d ∧
      A.nextIndexedComponent^[d] (A.nextIndexedComponent^[k] c₀) =
        A.nextIndexedComponent^[k] c₀ := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨a, b - a, by omega, ?_⟩; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact (congrArg Subtype.val hab_eq).symm
    · refine ⟨b, a - b, by omega, ?_⟩; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      exact congrArg Subtype.val hab_eq
  rcases hex_per with ⟨k, d₀, hd₀, hper₀⟩
  rcases A.isTrappingInterval_of_periodic_indexedComponent
    (A.iterate_nextIndexedComponent_mem hc₀ k).1 hd₀ hper₀ with ⟨_, _, _, _, htrap, _⟩
  exact ⟨k, (A.nextIndexedComponent^[k] c₀).1, htrap,
    (A.iterate_nextIndexedComponent_mem hc₀ k).2 ⟨x, hx_c₀, rfl⟩⟩
/-- Existence of trapping intervals under `HasLocallyFiniteOmega`. -/
theorem exists_trappingInterval (hfin : A.HasLocallyFiniteOmega) :
    ∃ Ia ∈ A.omegaComponents, A.IsTrappingInterval Ia := by
  rcases hfin.nonPreimageSpace_nonempty with ⟨x, hx⟩
  rcases A.exists_iterate_mem_trappingInterval hfin hx with ⟨_, Ia, htrap, _⟩
  exact ⟨Ia, (A.isTrappingInterval_iff.mp htrap).1, htrap⟩
end TriangleArrangement
open TriangleArrangement

/-! ### Equilateral 1D projection formulas, bounded backward preimages, and local finiteness -/
private abbrev eqArr : TriangleArrangement := equilateralArrangement
private theorem equilateral_dist_vertex_ne {a b : Fin 3} (hab : a ≠ b) :
    dist (eqArr.vertex a) (eqArr.vertex b) = 1 := by
  rw [eqArr.dist_vertex_eq_sideLength hab, equilateralArrangement_sideLength]
private theorem equilateral_inner_vertex_vsub {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ⟪eqArr.vertex a -ᵥ eqArr.vertex c, eqArr.vertex b -ᵥ eqArr.vertex c⟫ = 1 / 2 := by
  have hsq := norm_sub_sq_real (eqArr.vertex a -ᵥ eqArr.vertex c) (eqArr.vertex b -ᵥ eqArr.vertex c)
  have h1 : ‖eqArr.vertex a -ᵥ eqArr.vertex c‖ = 1 := by
    rw [← dist_eq_norm_vsub]; exact equilateral_dist_vertex_ne hac
  have h2 : ‖eqArr.vertex b -ᵥ eqArr.vertex c‖ = 1 := by
    rw [← dist_eq_norm_vsub]; exact equilateral_dist_vertex_ne hbc
  have h3 : ‖(eqArr.vertex a -ᵥ eqArr.vertex c) - (eqArr.vertex b -ᵥ eqArr.vertex c)‖ = 1 := by
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub]; exact equilateral_dist_vertex_ne hab
  rw [h1, h2, h3] at hsq; linarith
@[simp] theorem equilateralArrangement_bisectorRatio (i : Fin 3) :
    equilateralArrangement.bisectorRatio i = 1 / 2 := by
  rw [bisectorRatio_def, equilateral_dist_vertex_ne ((by decide : ∀ m : Fin 3, m ≠ m + 1) i),
    equilateral_dist_vertex_ne ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)]; ring
private theorem equilateral_lineProj_vertex_self (j : Fin 3) :
    eqArr.lineProj j (eqArr.vertex j) = eqArr.lineAt j (1 / 2) := by
  rw [eqArr.lineProj_eq_lineAt_lineCoord]; congr 1
  rw [eqArr.lineCoord_def, equilateralArrangement_sideLength,
    equilateral_inner_vertex_vsub ((by decide : ∀ m : Fin 3, m ≠ m + 2) j)
      ((by decide : ∀ m : Fin 3, m ≠ m + 1) j) (succ_one_ne_succ_two j).symm]; ring
private theorem equilateral_lineProj_succ_one_lineAt (i : Fin 3) (t : ℝ) :
    eqArr.lineProj (i + 1) (eqArr.lineAt i t) = eqArr.lineAt (i + 1) ((1 - t) / 2) := by
  have hc0 : eqArr.lineProj (i + 1) (eqArr.vertex (i + 2)) = eqArr.lineAt (i + 1) 0 := by
    rw [eqArr.lineAt_zero, (by decide : ∀ m : Fin 3, (m + 1) + 1 = m + 2) i,
      eqArr.lineProj_of_mem_line (vertex_mem_line.mpr (succ_one_ne_succ_two i))]
  rw [eqArr.lineAt_def i t, eqArr.lineProj_lineMap, equilateral_lineProj_vertex_self, hc0,
    eqArr.lineMap_lineAt]; congr 1; ring
private theorem equilateral_lineProj_succ_two_lineAt (i : Fin 3) (t : ℝ) :
    eqArr.lineProj (i + 2) (eqArr.lineAt i t) = eqArr.lineAt (i + 2) (1 - t / 2) := by
  have hc0 : eqArr.lineProj (i + 2) (eqArr.vertex (i + 1)) = eqArr.lineAt (i + 2) 1 := by
    rw [eqArr.lineAt_one, (by decide : ∀ m : Fin 3, (m + 2) + 2 = m + 1) i,
      eqArr.lineProj_of_mem_line (vertex_mem_line.mpr ((by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) i))]
  rw [eqArr.lineAt_def i t, eqArr.lineProj_lineMap, hc0, equilateral_lineProj_vertex_self,
    eqArr.lineMap_lineAt]; congr 1; ring
/-- Exact 1D action of `equilateralArrangement.projMap` along `lineAt i t`. -/
theorem equilateralArrangement_projMap_lineAt (i : Fin 3) (t : ℝ) :
    equilateralArrangement.projMap (equilateralArrangement.lineAt i t) =
      if t < 1 / 2 then equilateralArrangement.lineAt (i + 1) ((1 - t) / 2)
      else if 1 / 2 < t then equilateralArrangement.lineAt (i + 2) (1 - t / 2)
      else equilateralArrangement.lineAt i t := by
  have hij : i ≠ i + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) i
  have hik : i ≠ i + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) i
  have hjk := succ_one_ne_succ_two i; have hsin := eqArr.sin_interiorAngle_pos i
  have hd1 : eqArr.lineDist (i + 1) (eqArr.lineAt i t) =
      |1 - t| * Real.sin (eqArr.interiorAngle i) := by
    rw [eqArr.lineDist_succ_one_lineAt, eqArr.lineDist_succ_one_vertex,
      equilateral_dist_vertex_ne hij, mul_one]
  have hd2 : eqArr.lineDist (i + 2) (eqArr.lineAt i t) =
      |t| * Real.sin (eqArr.interiorAngle i) := by
    rw [eqArr.lineDist_succ_two_lineAt, eqArr.lineDist_succ_two_vertex,
      equilateral_dist_vertex_ne hik, mul_one]
  split_ifs with hlt hgt
  · rw [eqArr.projMap_of_gt hij hik hjk (eqArr.lineAt_mem_line i t)
      (by rw [hd1, hd2]; exact mul_lt_mul_of_pos_right (sq_lt_sq.mp (by nlinarith)) hsin),
      equilateral_lineProj_succ_one_lineAt]
  · rw [eqArr.projMap_of_gt hik hij hjk.symm (eqArr.lineAt_mem_line i t)
      (by rw [hd1, hd2]; exact mul_lt_mul_of_pos_right (sq_lt_sq.mp (by nlinarith)) hsin),
      equilateral_lineProj_succ_two_lineAt]
  · have ht : t = 1 / 2 := by linarith
    subst ht; exact eqArr.projMap_of_eq hij hik hjk (eqArr.lineAt_mem_line i _)
      (by rw [hd1, hd2]; norm_num)
private theorem equilateral_omega_param_dyadic {k : ℕ} {i : Fin 3} {t : ℝ}
    (hk : eqArr.projMap^[k] (eqArr.lineAt i t) ∈ eqArr.fixedSet) :
    t = 1 / 2 ∨ ∃ m < k, t = 1 - (2 : ℝ) ^ m ∨ t = (2 : ℝ) ^ m := by
  induction k generalizing i t with
  | zero =>
    have hmem : eqArr.lineAt i t ∈ eqArr.fixedSet ∩ (eqArr.line i : Set Plane2D) :=
      ⟨hk, eqArr.lineAt_mem_line i t⟩
    rw [eqArr.fixedSet_inter_line i,
      equilateral_dist_vertex_ne ((by decide : ∀ m : Fin 3, m ≠ m + 1) i),
      equilateral_dist_vertex_ne ((by decide : ∀ m : Fin 3, m ≠ m + 2) i)] at hmem
    simp only [↓reduceIte, mem_singleton_iff, eqArr.bisectorPoint_def,
      equilateralArrangement_bisectorRatio, eqArr.lineAt_eq_lineAt_iff] at hmem
    exact .inl hmem
  | succ k ih =>
    rw [Function.iterate_succ_apply, equilateralArrangement_projMap_lineAt] at hk
    split_ifs at hk with hlt hgt
    · rcases ih hk with hhalf | ⟨m, hmk, hm1 | hm2⟩
      · exact .inr ⟨0, Nat.succ_pos k, .inl (by norm_num; linarith)⟩
      · linarith [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
      · exact .inr ⟨m + 1, Nat.succ_lt_succ hmk, .inl (by rw [pow_succ]; linarith)⟩
    · rcases ih hk with hhalf | ⟨m, hmk, hm1 | hm2⟩
      · exact .inr ⟨0, Nat.succ_pos k, .inr (by norm_num; linarith)⟩
      · exact .inr ⟨m + 1, Nat.succ_lt_succ hmk, .inr (by rw [pow_succ]; linarith)⟩
      · linarith [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
    · exact .inl (by linarith)
/-- Period-$3$ orbit points $p_i = \mathrm{lineAt}_i(2 / 3)$ on `equilateralArrangement`. -/
def equilateralPeriodicPoint (i : Fin 3) : Plane2D := equilateralArrangement.lineAt i (2 / 3)
theorem equilateralPeriodicPoint_def (i : Fin 3) :
    equilateralPeriodicPoint i = equilateralArrangement.lineAt i (2 / 3) := by rfl
@[simp] theorem projMap_equilateralPeriodicPoint (i : Fin 3) :
    equilateralArrangement.projMap (equilateralPeriodicPoint i) =
      equilateralPeriodicPoint (i + 2) := by
  rw [equilateralPeriodicPoint_def, equilateralArrangement_projMap_lineAt]; split_ifs with h1 h2
  · linarith
  · rw [equilateralPeriodicPoint_def]; congr 1; ring
  · linarith
private theorem equilateralPeriodicPoint_notMem_range_vertex (i : Fin 3) :
    equilateralPeriodicPoint i ∉ range equilateralArrangement.vertex := by
  rintro ⟨j, hj⟩
  have hmem : eqArr.vertex j ∈ eqArr.line i := by
    rw [hj, equilateralPeriodicPoint_def]; exact eqArr.lineAt_mem_line i _
  rcases (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2) i j
      (vertex_mem_line.mp hmem) with rfl | rfl
  · rw [← eqArr.lineAt_zero i, equilateralPeriodicPoint_def, eqArr.lineAt_eq_lineAt_iff] at hj
    norm_num at hj
  · rw [← eqArr.lineAt_one i, equilateralPeriodicPoint_def, eqArr.lineAt_eq_lineAt_iff] at hj
    norm_num at hj
/-- Every `equilateralPeriodicPoint i` lies in `equilateralArrangement.nonPreimageSpace`. -/
theorem equilateralPeriodicPoint_mem_nonPreimageSpace (i : Fin 3) :
    equilateralPeriodicPoint i ∈ equilateralArrangement.nonPreimageSpace := by
  rw [equilateralPeriodicPoint_def, mem_nonPreimageSpace_iff]
  refine ⟨eqArr.line_subset_space i (eqArr.lineAt_mem_line i _), fun hpre ↦ ?_⟩
  rcases (mem_preimageClosure_iff.mp hpre).2 with ⟨k, hk⟩
  rcases equilateral_omega_param_dyadic hk with h | ⟨m, _, h | h⟩
  · norm_num at h
  · linarith [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
  · linarith [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
/-- Every `equilateralPeriodicPoint i` lies in `equilateralArrangement.activeSpace`. -/
theorem equilateralPeriodicPoint_mem_activeSpace (i : Fin 3) :
    equilateralPeriodicPoint i ∈ equilateralArrangement.activeSpace :=
  mem_activeSpace_iff.mpr
    (.inl (mem_nonPreimageSpace_iff.mp (equilateralPeriodicPoint_mem_nonPreimageSpace i)))
/-- Periodic backward preimage sequence $n \mapsto p_{n \bmod 3}$ on `equilateralArrangement`. -/
def equilateralBackwardSeq (n : ℕ) : Plane2D :=
  equilateralPeriodicPoint ⟨n % 3, Nat.mod_lt n (by decide)⟩
theorem equilateralBackwardSeq_def (n : ℕ) :
    equilateralBackwardSeq n = equilateralPeriodicPoint ⟨n % 3, Nat.mod_lt n (by decide)⟩ := by rfl
@[simp] theorem equilateralBackwardSeq_zero :
    equilateralBackwardSeq 0 = equilateralPeriodicPoint 0 := by rfl
@[simp] theorem projMap_equilateralBackwardSeq_succ (n : ℕ) :
    equilateralArrangement.projMap (equilateralBackwardSeq (n + 1)) = equilateralBackwardSeq n := by
  rw [equilateralBackwardSeq_def, equilateralBackwardSeq_def, projMap_equilateralPeriodicPoint]
  exact congrArg equilateralPeriodicPoint (Fin.ext (by simp [Fin.add_def]; omega))
private theorem isBounded_range_equilateralBackwardSeq :
    Bornology.IsBounded (range equilateralBackwardSeq) :=
  ((finite_range equilateralPeriodicPoint).subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)).isBounded
private theorem not_tendsto_norm_equilateralBackwardSeq_atTop :
    ¬Tendsto (fun n : ℕ ↦ ‖equilateralBackwardSeq n‖) atTop atTop := by
  intro htend
  rcases isBounded_iff_forall_norm_le.mp isBounded_range_equilateralBackwardSeq with ⟨B, hB⟩
  rcases (tendsto_atTop.mp htend (B + 1)).exists with ⟨n, hn⟩
  linarith [hB (equilateralBackwardSeq n) ⟨n, rfl⟩]
/-- Bounded backward preimage sequence from a non-vertex point in `equilateralArrangement`. -/
theorem counterexample_lem2_equilateral_bounded_preimages :
    equilateralPeriodicPoint 0 ∈ equilateralArrangement.nonPreimageSpace ∧
      equilateralPeriodicPoint 0 ∈ equilateralArrangement.activeSpace ∧
      equilateralPeriodicPoint 0 ∉ range equilateralArrangement.vertex ∧
      equilateralBackwardSeq 0 = equilateralPeriodicPoint 0 ∧
      (∀ n : ℕ, equilateralBackwardSeq n ∈ equilateralArrangement.nonPreimageSpace ∧
        equilateralArrangement.projMap (equilateralBackwardSeq (n + 1)) =
          equilateralBackwardSeq n) ∧
      Bornology.IsBounded (range equilateralBackwardSeq) ∧
      ¬Tendsto (fun n : ℕ ↦ ‖equilateralBackwardSeq n‖) atTop atTop :=
  ⟨equilateralPeriodicPoint_mem_nonPreimageSpace 0, equilateralPeriodicPoint_mem_activeSpace 0,
    equilateralPeriodicPoint_notMem_range_vertex 0, rfl, fun n ↦
      ⟨equilateralPeriodicPoint_mem_nonPreimageSpace _, projMap_equilateralBackwardSeq_succ n⟩,
    isBounded_range_equilateralBackwardSeq, not_tendsto_norm_equilateralBackwardSeq_atTop⟩
/-- Concrete instantiation: `equilateralArrangement` satisfies `HasLocallyFiniteOmega`. -/
theorem equilateralArrangement_hasLocallyFiniteOmega :
    equilateralArrangement.HasLocallyFiniteOmega := by
  intro R
  have hline : ∀ i : Fin 3,
      (eqArr.preimageClosure ∩ (eqArr.line i : Set Plane2D) ∩ closedBall 0 R).Finite := fun i ↦ by
    let M := max R 0 + ‖eqArr.vertex (i + 1)‖ + 1; let N := ⌈M + 1⌉₊
    let S : Finset ℝ := insert (1 / 2 : ℝ)
      ((Finset.range N).image (fun m : ℕ ↦ 1 - (2 : ℝ) ^ m) ∪
        (Finset.range N).image (fun m : ℕ ↦ (2 : ℝ) ^ m))
    have hmN : ∀ m : ℕ, (2 : ℝ) ^ m < M + 1 → m ∈ Finset.range N := fun m hpow ↦
      Finset.mem_range.mpr (Nat.lt_ceil.mpr
        ((by exact_mod_cast Nat.lt_two_pow_self : (m : ℝ) < (2 : ℝ) ^ m).trans hpow))
    refine (S.finite_toSet.image (eqArr.lineAt i)).subset ?_; rintro x ⟨⟨hx_pre, hx_line⟩, hx_ball⟩
    let t := eqArr.lineCoord i x; have hxt : eqArr.lineAt i t = x := eqArr.lineAt_lineCoord hx_line
    rw [mem_closedBall, dist_zero_right] at hx_ball
    have hdist : dist (eqArr.lineAt i t) (eqArr.lineAt i 0) ≤ max R 0 + ‖eqArr.vertex (i + 1)‖ := by
      rw [hxt, eqArr.lineAt_zero]
      linarith [dist_le_norm_add_norm x (eqArr.vertex (i + 1)), le_max_left R 0]
    rw [eqArr.dist_lineAt, sub_zero, equilateralArrangement_sideLength, mul_one] at hdist
    have ht_abs : |t| < M := by dsimp [M]; linarith
    rcases (mem_preimageClosure_iff.mp (hxt ▸ hx_pre)).2 with ⟨k, hk⟩; refine ⟨t, ?_, hxt⟩
    rcases equilateral_omega_param_dyadic hk with ht_eq | ⟨m, _, ht_eq | ht_eq⟩
    · rw [ht_eq]; exact Finset.mem_insert_self _ _
    · rw [ht_eq] at ht_abs ⊢; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨m, hmN m (by linarith [(abs_lt.mp ht_abs).1]), rfl⟩))
    · rw [ht_eq] at ht_abs ⊢; exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨m, hmN m (by linarith [(abs_lt.mp ht_abs).2]), rfl⟩))
  refine (finite_iUnion hline).subset fun x ⟨hx_pre, hx_ball⟩ ↦ ?_
  rcases mem_space_iff.mp (mem_preimageClosure_iff.mp hx_pre).1 with ⟨i, hxi⟩
  exact mem_iUnion.mpr ⟨i, ⟨hx_pre, hxi⟩, hx_ball⟩

/-! ### Golden-ratio Kepler right-triangle counterexample ($\Omega = X$, $U = \emptyset$) -/
/-- Golden-ratio conjugate $\varphi = (\sqrt{5} - 1) / 2 \in (0, 1)$ ($\varphi^2 + \varphi = 1$). -/
def keplerPhi : ℝ := (√5 - 1) / 2
theorem keplerPhi_def : keplerPhi = (√5 - 1) / 2 := by rfl
/-- Defining quadratic identity `keplerPhi ^ 2 + keplerPhi = 1`. -/
theorem keplerPhi_sq_add : keplerPhi ^ 2 + keplerPhi = 1 := by
  rw [keplerPhi_def]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
private theorem keplerPhi_bounds : 618 / 1000 < keplerPhi ∧ keplerPhi < 619 / 1000 := by
  have h1 : (2236 / 1000 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : √5 < (2238 / 1000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [keplerPhi_def]; constructor <;> linarith
/-- Positivity `0 < keplerPhi`. -/
theorem keplerPhi_pos : 0 < keplerPhi := by linarith [keplerPhi_bounds.1]
/-- Upper bound `keplerPhi < 1`. -/
theorem keplerPhi_lt_one : keplerPhi < 1 := by linarith [keplerPhi_bounds.2]
private theorem keplerPhi_sq_bounds : 381 / 1000 < keplerPhi ^ 2 ∧ keplerPhi ^ 2 < 383 / 1000 :=
  ⟨by linarith [keplerPhi_sq_add, keplerPhi_bounds.2],
    by linarith [keplerPhi_sq_add, keplerPhi_bounds.1]⟩
private def keplerVertices : Fin 3 → Plane2D := ![pt2 0 0, pt2 1 0, pt2 0 (√keplerPhi)]
private theorem affineIndependent_keplerVertices : AffineIndependent ℝ keplerVertices := by
  have hs : 0 < √keplerPhi := Real.sqrt_pos.mpr keplerPhi_pos
  rw [affineIndependent_iff_linearIndependent_vsub ℝ keplerVertices 0,
    Fintype.linearIndependent_iff]; intro g hg i
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩; let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hsum : g i₁ • (pt2 1 0 -ᵥ pt2 0 0) + g i₂ • (pt2 0 (√keplerPhi) -ᵥ pt2 0 0) = 0 := by
    rwa [(by decide : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂}),
      Finset.sum_pair (by decide : i₁ ≠ i₂)] at hg
  rw [← pt2_zero] at hsum; simp only [pt2_vsub, smul_pt2, pt2_add, pt2_eq_iff] at hsum
  rcases i with ⟨x, hx⟩; fin_cases x
  · exact (hx rfl).elim
  · change g i₁ = 0; linarith [hsum.1]
  · change g i₂ = 0; nlinarith [hsum.2, hs]
/-- Kepler right-triangle arrangement with vertices $(0, 0), (1, 0), (0, \sqrt{\varphi})$. -/
def keplerRightArrangement : TriangleArrangement :=
  TriangleArrangement.ofTriangle ⟨keplerVertices, affineIndependent_keplerVertices⟩
@[simp] theorem keplerRightArrangement_vertex_zero :
    keplerRightArrangement.vertex 0 = pt2 0 0 := by simp [keplerRightArrangement, keplerVertices]
@[simp] theorem keplerRightArrangement_vertex_one :
    keplerRightArrangement.vertex 1 = pt2 1 0 := by simp [keplerRightArrangement, keplerVertices]
@[simp] theorem keplerRightArrangement_vertex_two :
    keplerRightArrangement.vertex 2 = pt2 0 (√keplerPhi) := by
  simp [keplerRightArrangement, keplerVertices]
private abbrev kepArr : TriangleArrangement := keplerRightArrangement
private abbrev φ : ℝ := keplerPhi
private theorem kepler_lineAt_zero (t : ℝ) : kepArr.lineAt 0 t = pt2 (1 - t) (t * √φ) := by
  simp [lineAt_def, AffineMap.lineMap_apply_module', show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl]; ring
private theorem kepler_lineAt_one (t : ℝ) : kepArr.lineAt 1 t = pt2 0 ((1 - t) * √φ) := by
  simp [lineAt_def, AffineMap.lineMap_apply_module', show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl]; ring
private theorem kepler_lineAt_two (t : ℝ) : kepArr.lineAt 2 t = pt2 t 0 := by
  simp [lineAt_def, AffineMap.lineMap_apply_module', show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
private theorem kepler_pt2_zero_mem_line1 (y : ℝ) : pt2 0 y ∈ kepArr.line 1 := by
  have hs_ne : √φ ≠ 0 := (Real.sqrt_pos.mpr keplerPhi_pos).ne'
  have h := kepArr.lineAt_mem_line 1 (1 - y / √φ)
  rwa [kepler_lineAt_one, show (1 - (1 - y / √φ)) * √φ = y by field_simp [hs_ne]; ring] at h
private theorem kepler_lineProj_dist_of_ortho {i : Fin 3} {p q : Plane2D} (hq : q ∈ kepArr.line i)
    (horth : ⟪p -ᵥ q, kepArr.vertex (i + 2) -ᵥ kepArr.vertex (i + 1)⟫ = 0) :
    kepArr.lineProj i p = q ∧ kepArr.lineDist i p = dist p q := by
  have hp : kepArr.lineProj i p = q := kepArr.lineProj_eq_iff.mpr ⟨hq, by
    rw [kepArr.direction_line_eq_span i, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact horth⟩
  exact ⟨hp, by rw [lineDist_def, hp]⟩
private theorem kepler_lineProj_and_dist (x y : ℝ) :
    kepArr.lineProj 1 (pt2 x y) = pt2 0 y ∧ kepArr.lineDist 1 (pt2 x y) = |x| ∧
      kepArr.lineProj 2 (pt2 x y) = pt2 x 0 ∧ kepArr.lineDist 2 (pt2 x y) = |y| ∧
      kepArr.lineProj 0 (pt2 x y) = kepArr.lineAt 0 (((1 - x) + y * √φ) * φ) ∧
      kepArr.lineDist 0 (pt2 x y) = |φ * (x - 1) + √φ * y| := by
  have hsq_s : √φ ^ 2 = φ := Real.sq_sqrt keplerPhi_pos.le
  rcases kepler_lineProj_dist_of_ortho (i := 1) (p := pt2 x y) (kepler_pt2_zero_mem_line1 y) (by
    simp [vsub_eq_sub, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]) with
    ⟨hp1, hd1⟩
  rcases kepler_lineProj_dist_of_ortho (i := 2) (p := pt2 x y)
    (kepler_lineAt_two x ▸ kepArr.lineAt_mem_line 2 x) (by
    simp [vsub_eq_sub, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]) with
    ⟨hp2, hd2⟩
  let t0 := ((1 - x) + y * √φ) * φ
  rcases kepler_lineProj_dist_of_ortho (i := 0) (p := pt2 x y) (kepArr.lineAt_mem_line 0 t0) (by
    rw [kepler_lineAt_zero, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      keplerRightArrangement_vertex_one, keplerRightArrangement_vertex_two, pt2_vsub, pt2_vsub,
      inner_pt2]; dsimp [t0]
    calc
      (x - (1 - (1 - x + y * √φ) * φ)) * (0 - 1) + (y - (1 - x + y * √φ) * φ * √φ) * (√φ - 0) =
          (1 - x) * (1 - φ - (√φ ^ 2) * φ) + y * √φ * (1 - φ - φ * (√φ ^ 2)) := by ring
      _ = 0 := by rw [hsq_s]; linear_combination ((1 - x) + y * √φ) * (-keplerPhi_sq_add)) with
    ⟨hp0, hd0⟩
  have hid : (x - (1 - t0)) ^ 2 + (y - t0 * √φ) ^ 2 = (φ * (x - 1) + √φ * y) ^ 2 := by
    dsimp [t0]
    have hx_eq : x - (1 - ((1 - x) + y * √φ) * φ) = φ * (φ * (x - 1) + √φ * y) := by
      linear_combination (1 - x) * keplerPhi_sq_add
    have hy_eq : y - ((1 - x) + y * √φ) * φ * √φ = √φ * (φ * (x - 1) + √φ * y) := by
      calc y - ((1 - x) + y * √φ) * φ * √φ = y * (1 - φ * (√φ ^ 2)) + φ * (x - 1) * √φ := by ring
        _ = y * (√φ ^ 2) + φ * (x - 1) * √φ := by
            rw [hsq_s, show 1 - φ * φ = φ by nlinarith [keplerPhi_sq_add]]
        _ = √φ * (φ * (x - 1) + √φ * y) := by ring
    rw [hx_eq, hy_eq]; nlinarith [hsq_s, keplerPhi_sq_add]
  exact ⟨hp1, by rw [hd1, dist_pt2]; simpa [sub_self] using Real.sqrt_sq_eq_abs x,
    hp2, by rw [hd2, dist_pt2]; simpa [sub_self] using Real.sqrt_sq_eq_abs y,
    hp0, by rw [hd0, kepler_lineAt_zero, dist_pt2, hid, Real.sqrt_sq_eq_abs]⟩
private theorem kepler_origin_mem_preimageClosure : pt2 0 0 ∈ kepArr.preimageClosure := by
  have hs := keplerPhi_bounds
  have hp0 : kepArr.projMap (pt2 0 0) = kepArr.lineAt 0 φ := by
    rw [← keplerRightArrangement_vertex_zero, kepArr.projMap_vertex,
      keplerRightArrangement_vertex_zero, (kepler_lineProj_and_dist 0 0).2.2.2.2.1]; ring_nf
  have hp1 : kepArr.projMap (kepArr.lineAt 0 φ) = pt2 (1 - φ) 0 := by
    have hmem := kepArr.lineAt_mem_line 0 φ; rw [kepler_lineAt_zero] at hmem ⊢
    have hd := kepler_lineProj_and_dist (1 - φ) (φ * √φ)
    have hlt : |1 - φ| < |φ * √φ| := sq_lt_sq.mp (by
      nlinarith [keplerPhi_sq_add, Real.sq_sqrt keplerPhi_pos.le])
    rw [kepArr.projMap_of_gt (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hmem
      (by rwa [hd.2.1, hd.2.2.2.1]), hd.2.2.1]
  have hfix : pt2 (1 - φ) 0 ∈ kepArr.fixedSet := by
    have hmem : pt2 (1 - φ) 0 ∈ kepArr.line 2 :=
      kepler_lineAt_two (1 - φ) ▸ kepArr.lineAt_mem_line 2 _
    rw [mem_fixedSet_iff, kepArr.isFixedPt_of_mem_line_iff hmem]
    change kepArr.lineDist 0 (pt2 (1 - φ) 0) = kepArr.lineDist 1 (pt2 (1 - φ) 0)
    have hd := kepler_lineProj_and_dist (1 - φ) 0
    rw [hd.2.2.2.2.2, hd.2.1, mul_zero, add_zero, show φ * (1 - φ - 1) = -(φ ^ 2) by ring,
      abs_neg, abs_of_pos (pow_pos keplerPhi_pos 2), abs_of_pos (by linarith)]
    linarith [keplerPhi_sq_add]
  have hv0_sp := kepArr.vertex_mem_space 0; rw [keplerRightArrangement_vertex_zero] at hv0_sp
  exact mem_preimageClosure_iff.mpr ⟨hv0_sp, 2, by
    rw [Function.iterate_succ_apply', Function.iterate_one, hp0, hp1]; exact hfix⟩
private theorem kepler_mem_preimageClosure_of_projMap {p : Plane2D} (hp_sp : p ∈ kepArr.space)
    (hproj : kepArr.projMap p ∈ kepArr.preimageClosure) : p ∈ kepArr.preimageClosure :=
  (kepArr.projMap_mem_preimageClosure_iff hp_sp).mp hproj
private theorem kepler_leg_step {i j : Fin 3} {p : Plane2D} (hij : i ≠ j) (hi0 : i ≠ 0)
    (hj0 : j ≠ 0) (hp : p ∈ kepArr.line i) (hpj : kepArr.lineProj j p = pt2 0 0) :
    p ∈ kepArr.preimageClosure ∨
      (kepArr.lineDist j p < kepArr.lineDist 0 p ∧ kepArr.projMap p = kepArr.lineProj 0 p) := by
  have hsp := kepArr.line_subset_space i hp; have hproj := kepArr.projMap_of_mem_line hij hi0 hj0 hp
  split_ifs at hproj with hgt hlt
  · exact .inl (kepler_mem_preimageClosure_of_projMap hsp (by
      rw [hproj, hpj]; exact kepler_origin_mem_preimageClosure))
  · exact .inr ⟨hlt, hproj⟩
  · exact .inl (kepArr.fixedSet_subset_preimageClosure
      (mem_fixedSet_iff.mpr (isFixedPt_iff.mpr ⟨hsp, hproj⟩)))
private theorem kepler_line0_dichotomy (u : ℝ) :
    kepArr.lineAt 0 u ∈ kepArr.preimageClosure ∨
      (φ < u ∧ u < 2 + φ ∧ (kepArr.lineAt 0 (φ * u) ∈ kepArr.preimageClosure →
        kepArr.lineAt 0 u ∈ kepArr.preimageClosure)) ∨
      (u < 441 / 1000 ∧ (kepArr.lineAt 0 (φ + φ ^ 2 * u) ∈ kepArr.preimageClosure →
        kepArr.lineAt 0 u ∈ kepArr.preimageClosure)) := by
  have hmem := kepArr.lineAt_mem_line 0 u; have hsp := kepArr.line_subset_space 0 hmem
  have hd := kepler_lineProj_and_dist (1 - u) (u * √φ); have hphi_pos : 0 < φ := keplerPhi_pos
  have hs_sq : √φ * √φ = φ := Real.mul_self_sqrt hphi_pos.le
  have hs_pow : √φ ^ 2 = φ := Real.sq_sqrt hphi_pos.le
  rcases lt_trichotomy (|1 - u|) (|u * √φ|) with hlt | heq | hgt
  · have hp0 : kepArr.projMap (kepArr.lineAt 0 u) = pt2 (1 - u) 0 := by
      rw [kepArr.projMap_of_gt (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hmem
        (by rw [kepler_lineAt_zero, hd.2.1, hd.2.2.2.1]; exact hlt), kepler_lineAt_zero, hd.2.2.1]
    have hmem2 : pt2 (1 - u) 0 ∈ kepArr.line 2 := kepler_lineAt_two _ ▸ kepArr.lineAt_mem_line 2 _
    have hd2 := kepler_lineProj_and_dist (1 - u) 0
    rcases kepler_leg_step (i := 2) (j := 1) (by decide) (by decide) (by decide) hmem2 hd2.1 with
      hpre | ⟨hlt2, hp2⟩
    · exact .inl (kepler_mem_preimageClosure_of_projMap hsp (hp0 ▸ hpre))
    · right; left; rw [hd2.2.1, hd2.2.2.2.2.2, mul_zero, add_zero] at hlt2
      have hprod : 0 < φ * ((u - φ) * (2 + φ - u)) := by
        have hid : φ * ((u - φ) * (2 + φ - u)) - ((φ * (1 - u - 1)) ^ 2 - (1 - u) ^ 2) =
            (2 * u - u ^ 2 - φ - 1) * (φ ^ 2 + φ - 1) := by ring
        rw [keplerPhi_sq_add, sub_self, mul_zero] at hid; linarith [sq_lt_sq.mpr hlt2]
      have hprod2 : 0 < (u - φ) * (2 + φ - u) := by nlinarith
      refine ⟨by nlinarith, by nlinarith, fun hn ↦
        kepler_mem_preimageClosure_of_projMap hsp (hp0 ▸ kepler_mem_preimageClosure_of_projMap
          (kepArr.line_subset_space 2 hmem2)
          (by rw [hp2, hd2.2.2.2.2.1]; convert hn using 2; ring))⟩
  · exact .inl (kepArr.fixedSet_subset_preimageClosure (mem_fixedSet_iff.mpr
      (isFixedPt_iff.mpr ⟨hsp, kepArr.projMap_of_eq (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide) hmem
        (by rw [kepler_lineAt_zero, hd.2.1, hd.2.2.2.1]; exact heq)⟩)))
  · have hp0 : kepArr.projMap (kepArr.lineAt 0 u) = pt2 0 (u * √φ) := by
      rw [kepArr.projMap_of_gt (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hmem
        (by rw [kepler_lineAt_zero, hd.2.1, hd.2.2.2.1]; exact hgt), kepler_lineAt_zero, hd.1]
    have hm1 := kepler_pt2_zero_mem_line1 (u * √φ); have hd1 := kepler_lineProj_and_dist 0 (u * √φ)
    rcases kepler_leg_step (i := 1) (j := 2) (by decide) (by decide) (by decide) hm1 hd1.2.2.1
      with hpre | ⟨hlt1, hp1⟩
    · exact .inl (kepler_mem_preimageClosure_of_projMap hsp (hp0 ▸ hpre))
    · right; right; rw [hd1.2.2.2.1, hd1.2.2.2.2.2] at hlt1
      have hsq : u ^ 2 < φ * (u - 1) ^ 2 := by
        have h1 := sq_lt_sq.mpr hlt1
        have hrew : φ * (0 - 1) + √φ * (u * √φ) = φ * (u - 1) := by
          calc φ * (0 - 1) + √φ * (u * √φ) = -φ + u * (√φ * √φ) := by ring
            _ = φ * (u - 1) := by rw [hs_sq]; ring
        rw [mul_pow, hs_pow, hrew] at h1; nlinarith
      have hu_lt : u < 441 / 1000 := by
        by_contra hge; have hu_sq : (441 / 1000 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
        nlinarith [keplerPhi_bounds, keplerPhi_sq_bounds, keplerPhi_sq_add]
      refine ⟨hu_lt, fun hn ↦
        kepler_mem_preimageClosure_of_projMap hsp (hp0 ▸ kepler_mem_preimageClosure_of_projMap
          (kepArr.line_subset_space 1 hm1)
          (by rw [hp1, hd1.2.2.2.2.1]; convert hn using 2; rw [mul_assoc, hs_sq]; ring))⟩
private theorem kepler_lineAt_zero_mem_preimageClosure (t : ℝ) :
    kepArr.lineAt 0 t ∈ kepArr.preimageClosure := by
  have hp_b : 618 / 1000 < φ ∧ φ < 619 / 1000 := keplerPhi_bounds
  have hp2_b : 381 / 1000 < φ ^ 2 ∧ φ ^ 2 < 383 / 1000 := keplerPhi_sq_bounds
  have hphi_sq : φ ^ 2 + φ = 1 := keplerPhi_sq_add
  have htier2 : ∀ u, φ ^ 2 < u → u ≤ φ → kepArr.lineAt 0 u ∈ kepArr.preimageClosure := by
    intro u hu1 hu2; rcases kepler_line0_dichotomy u with hpre | ⟨hgt, _⟩ | ⟨hlt, hstepB⟩
    · exact hpre
    · linarith
    · apply hstepB; let u2 := φ + φ ^ 2 * u
      rcases kepler_line0_dichotomy u2 with hpre2 | ⟨_, _, hstepA⟩ | ⟨hlt2, _⟩
      · exact hpre2
      · apply hstepA; rcases kepler_line0_dichotomy (φ * u2) with h3 | ⟨h3, _⟩ | ⟨h3, _⟩
        · exact h3
        · dsimp [u2] at h3; nlinarith
        · dsimp [u2] at h3; nlinarith
      · dsimp [u2] at hlt2; nlinarith
  have htier3 : ∀ u, φ ^ 2 < u → kepArr.lineAt 0 u ∈ kepArr.preimageClosure := by
    have hind : ∀ k : ℕ, ∀ u : ℝ, φ ^ 2 < u → u * φ ^ k ≤ φ →
        kepArr.lineAt 0 u ∈ kepArr.preimageClosure := fun k ↦ by
      induction k with
      | zero => intro u hu1 hu2; rw [pow_zero, mul_one] at hu2; exact htier2 u hu1 hu2
      | succ k ih =>
        intro u hu1 hu2; rcases le_or_gt u φ with hle | hgt
        · exact htier2 u hu1 hle
        · rcases kepler_line0_dichotomy u with hpre | ⟨_, _, hstepA⟩ | ⟨hlt, _⟩
          · exact hpre
          · exact hstepA (ih (φ * u) (by nlinarith) (by rw [pow_succ'] at hu2; linarith))
          · linarith
    intro u hu1; rcases lt_or_ge u (2 + φ) with hlt2 | hge2
    · refine hind 3 u hu1 ?_; have h2p : (2 + φ) * φ ^ 2 = 1 := by nlinarith
      have hmul := mul_lt_mul_of_pos_right hlt2 (pow_pos keplerPhi_pos 3)
      change u * φ ^ 3 < (2 + φ) * φ ^ 3 at hmul
      rw [show (2 + φ) * φ ^ 3 = (2 + φ) * φ ^ 2 * φ by ring, h2p, one_mul] at hmul; exact hmul.le
    · rcases kepler_line0_dichotomy u with hpre | ⟨_, hlt, _⟩ | ⟨hlt, _⟩ <;>
        [exact hpre; linarith; linarith]
  rcases lt_or_ge (φ ^ 2) t with hgt | hle
  · exact htier3 t hgt
  · have hind5 : ∀ k : ℕ, ∀ u < 1, (1 - u) * (φ ^ 2) ^ k ≤ 1 - φ ^ 2 →
        kepArr.lineAt 0 u ∈ kepArr.preimageClosure := by
      intro k; induction k with
      | zero =>
        intro u _ hgap; rw [pow_zero, mul_one] at hgap; rcases lt_or_ge (φ ^ 2) u with hgt | _
        · exact htier3 u hgt
        · rcases kepler_line0_dichotomy u with hpre | ⟨_, _⟩ | ⟨_, hB⟩ <;>
            [exact hpre; linarith; exact hB (htier3 _ (by nlinarith))]
      | succ k ih =>
        intro u _ hgap; rcases lt_or_ge (φ ^ 2) u with hgt | _
        · exact htier3 u hgt
        · rcases kepler_line0_dichotomy u with hpre | ⟨_, _⟩ | ⟨_, hB⟩
          · exact hpre
          · linarith
          · refine hB (ih _ (by nlinarith) ?_)
            rw [show 1 - (φ + φ ^ 2 * u) = φ ^ 2 * (1 - u) by nlinarith]
            rw [pow_succ] at hgap; linarith
    have h1t_pos : 0 < 1 - t := by linarith
    rcases exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < 1 - φ ^ 2) h1t_pos)
      (by linarith : φ ^ 2 < 1) with ⟨k, hk⟩
    exact hind5 k t (by linarith) (by linarith [(lt_div_iff₀ h1t_pos).mp hk])
/-- Every point of `keplerRightArrangement.space` reaches `fixedSet` in finitely many iterations. -/
theorem keplerRightArrangement_preimageClosure_eq_space :
    keplerRightArrangement.preimageClosure = keplerRightArrangement.space := by
  refine Subset.antisymm (fun _ hx ↦ (mem_preimageClosure_iff.mp hx).1) ?_
  intro p hp; rcases kepArr.mem_space_iff.mp hp with ⟨i, hpi⟩
  rcases kepArr.exists_lineAt_of_mem_line hpi with ⟨t, rfl⟩
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) i with rfl | rfl | rfl
  · exact kepler_lineAt_zero_mem_preimageClosure t
  · have hmem := kepArr.lineAt_mem_line 1 t; rw [kepler_lineAt_one] at hmem ⊢
    have hd := kepler_lineProj_and_dist 0 ((1 - t) * √φ)
    rcases kepler_leg_step (i := 1) (j := 2) (by decide) (by decide) (by decide) hmem hd.2.2.1 with
      hpre | ⟨_, hproj⟩
    · exact hpre
    · exact kepler_mem_preimageClosure_of_projMap (kepArr.line_subset_space 1 hmem)
        (by rw [hproj, hd.2.2.2.2.1]; exact kepler_lineAt_zero_mem_preimageClosure _)
  · have hmem := kepArr.lineAt_mem_line 2 t; rw [kepler_lineAt_two] at hmem ⊢
    have hd := kepler_lineProj_and_dist t 0
    rcases kepler_leg_step (i := 2) (j := 1) (by decide) (by decide) (by decide) hmem hd.1 with
      hpre | ⟨_, hproj⟩
    · exact hpre
    · exact kepler_mem_preimageClosure_of_projMap (kepArr.line_subset_space 2 hmem)
        (by rw [hproj, hd.2.2.2.2.1]; exact kepler_lineAt_zero_mem_preimageClosure _)
@[simp] theorem keplerRightArrangement_nonPreimageSpace_eq_empty :
    keplerRightArrangement.nonPreimageSpace = ∅ := by
  rw [nonPreimageSpace_def, keplerRightArrangement_preimageClosure_eq_space, Set.sdiff_self]
@[simp] theorem keplerRightArrangement_omegaComponents_eq_empty :
    keplerRightArrangement.omegaComponents = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro I hI
  rcases keplerRightArrangement.omegaComponent_nonempty hI with ⟨x, hx⟩
  have hmem := keplerRightArrangement.omegaComponent_subset_nonPreimageSpace hI hx
  rwa [keplerRightArrangement_nonPreimageSpace_eq_empty] at hmem
/-- No trapping interval exists on `keplerRightArrangement`. -/
theorem not_exists_isTrappingInterval_keplerRightArrangement :
    ¬∃ I, keplerRightArrangement.IsTrappingInterval I := by
  rintro ⟨I, htrap⟩; have hmem := (keplerRightArrangement.isTrappingInterval_iff.mp htrap).1
  rwa [keplerRightArrangement_omegaComponents_eq_empty] at hmem
end Papers.arxiv_2408_16019
end
