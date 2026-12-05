module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2406_12537.PoleTriangleContinuity
public import Papers.arxiv_2406_12537.RefinedConstants
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Example 17 Helpers: Planar Triangle Width, Diameter, and Geodesic Limits

Provides planar triangle definitions (`triangleArea2`, `triangleHeight`, `rot90`), support-face
characterizations, and geodesic limit formulas along the arc $\gamma$ joining $\hat{u}$ and
$\hat{v}$ (`main.tex`, Section 4.3,
lines 751–770), consumed by `Papers.arxiv_2406_12537.TriangleExampleDiam`.

## Main declarations

* `Papers.arxiv_2406_12537.triangleArea2`, `triangleHeight`, `rot90`,
  `triangle_example_width_limit`, `triangle_example_diam_limit` (operating on
  `Papers.arxiv_2406_12537.triangleBody` from `PoleTriangleContinuity`).

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4.3, lines 751–770):
  `triangleArea2`, `triangleHeight`, and geodesic limit lemmas for Example 17.

## Formalization Notes

None.
-/
public section
open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace
namespace Papers.arxiv_2406_12537
private lemma fin_two_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
private lemma fin_two_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma tendsto_abs_slope_of_hasDerivAt {g : ℝ → ℝ} {t₀ g' r : ℝ} (hr : 0 < r)
    (hg_diff : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt g (deriv g t) t)
    (hg_cont : ContinuousAt (deriv g) t₀) (hg'_eq : deriv g t₀ = g') :
    Tendsto (fun p : ℝ × ℝ ↦ |g p.1 - g p.2| / |p.1 - p.2|)
      (nhdsWithin (t₀, t₀) {p : ℝ × ℝ | p.1 ≠ p.2}) (nhds |g'|) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
  refine ⟨min (min δ₁ r) r, lt_min (lt_min hδ₁ hr) hr, fun p hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  wlog hlt : p.1 < p.2 generalizing p
  · rcases lt_trichotomy p.1 p.2 with h1 | heq | hgt
    · exact absurd h1 hlt
    · exact absurd heq hp
    · simpa only [abs_sub_comm (g p.1) (g p.2), abs_sub_comm p.1 p.2] using
        this ⟨p.2, p.1⟩ hp.symm (max_comm |p.1 - t₀| |p.2 - t₀| ▸ hdist) hgt
  have hp1_lt : |p.1 - t₀| < min δ₁ r := (max_lt_iff.mp hdist).1.trans_le (min_le_left _ _)
  have hp2_lt : |p.2 - t₀| < min δ₁ r := (max_lt_iff.mp hdist).2.trans_le (min_le_left _ _)
  have h1_mem : p.1 ∈ Ioo (t₀ - r) (t₀ + r) := by
    have := abs_lt.mp (hp1_lt.trans_le (min_le_right _ _)); exact ⟨by linarith, by linarith⟩
  have h2_mem : p.2 ∈ Ioo (t₀ - r) (t₀ + r) := by
    have := abs_lt.mp (hp2_lt.trans_le (min_le_right _ _)); exact ⟨by linarith, by linarith⟩
  have hsub : Icc p.1 p.2 ⊆ Ioo (t₀ - r) (t₀ + r) := fun z hz ↦
    ⟨h1_mem.1.trans_le hz.1, hz.2.trans_lt h2_mem.2⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
    (fun z hz ↦ (hg_diff z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hg_diff z (hsub (Ioo_subset_Icc_self hz)))
  have hξ_dist : dist ξ t₀ < δ₁ := by
    have h1 := abs_lt.mp (hp1_lt.trans_le (min_le_left _ _))
    have h2 := abs_lt.mp (hp2_lt.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
  rw [Real.dist_eq, ← abs_div, ← neg_div_neg_eq (g p.1 - g p.2) (p.1 - p.2),
    neg_sub, neg_sub, ← hξ_eq, ← hg'_eq]
  have hdist_lt : |deriv g ξ - deriv g t₀| < ε := by simpa [Real.dist_eq] using hcont₁ hξ_dist
  exact abs_lt.mpr
    ⟨by have := abs_sub_abs_le_abs_sub (deriv g t₀) (deriv g ξ); rw [abs_sub_comm] at this
        linarith,
     by have := abs_sub_abs_le_abs_sub (deriv g ξ) (deriv g t₀); linarith⟩
private lemma tendsto_slerp_diffQuot_zero_eventually {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : sphere (0 : E) 1} (huv_nn : 0 ≤ inner ℝ (u : E) (v : E))
    {f : E → ℝ} {g : ℝ → ℝ} {L : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hfg : ∀ t ∈ Ioo (0 : ℝ) δ, f (Metric.slerp u v t : E) = g t)
    (hg_diff : ∀ t ∈ Ioo (-δ) δ, HasDerivAt g (deriv g t) t)
    (hg_cont : ContinuousAt (deriv g) 0)
    (hL : |deriv g 0| / Real.arccos (inner ℝ (u : E) (v : E)) = L) :
    Tendsto (fun p : ℝ × ℝ ↦ |f (Metric.slerp u v p.1 : E) - f (Metric.slerp u v p.2 : E)| /
          Metric.projSphereDist (Metric.slerp u v p.1 : E) (Metric.slerp u v p.2 : E))
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds L) := by
  set θ : ℝ := Real.arccos (inner ℝ (u : E) (v : E))
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ |g p.1 - g p.2| / |p.1 - p.2|)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds |deriv g 0|) :=
    (tendsto_abs_slope_of_hasDerivAt (t₀ := 0) hδ (by simpa using hg_diff) hg_cont rfl).mono_left
      (nhdsWithin_mono _ fun _ hp ↦ hp.2.2)
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ (|g p.1 - g p.2| / |p.1 - p.2|) / θ)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds (|deriv g 0| / θ)) := h1.div_const θ
  rw [← hL]; refine h2.congr' ?_
  have hball : Metric.ball ((0 : ℝ), (0 : ℝ)) δ ∈
      nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2} :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hdist
  have hp1_lt : p.1 < δ := (le_abs_self p.1).trans_lt (max_lt_iff.mp hdist).1
  have hp2_lt : p.2 < δ := (le_abs_self p.2).trans_lt (max_lt_iff.mp hdist).2
  rw [hfg p.1 ⟨hp.1.1, hp1_lt⟩, hfg p.2 ⟨hp.2.1.1, hp2_lt⟩,
    Metric.projSphereDist_slerp huv_nn ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.1.le, hp.2.1.2.le⟩,
    Metric.projSphereDist_of_inner_nonneg huv_nn, div_div]
/-! ### Example 17 (`triangle`): Non-Degenerate Planar Triangle $\triangle ABC$ -/
section TriangleExample
private lemma mem_triangleBody_iff (A B C x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ triangleBody A B C ↔ x ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← SetLike.mem_coe, coe_triangleBody]
/-- Twice the Euclidean area of $\triangle ABC$:
$|(A_0 - C_0)(B_1 - C_1) - (A_1 - C_1)(B_0 - C_0)|$. -/
noncomputable def triangleArea2 (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0)|
/-- Definitional unfolding of `triangleArea2`. -/
theorem triangleArea2_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    triangleArea2 A B C = |(A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0)| := (rfl)
/-- Altitude (height) of $\triangle ABC$ corresponding to a side of length $\ell$:
$h_\ell = \mathrm{triangleArea2}(A, B, C) / \ell$. -/
noncomputable def triangleHeight (A B C : EuclideanSpace ℝ (Fin 2)) (len : ℝ) : ℝ :=
  triangleArea2 A B C / len
/-- Definitional unfolding of `triangleHeight`. -/
theorem triangleHeight_def (A B C : EuclideanSpace ℝ (Fin 2)) (len : ℝ) :
    triangleHeight A B C len = triangleArea2 A B C / len := (rfl)
/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]
/-- Definitional unfolding of `rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = WithLp.toLp 2 ![-v 1, v 0] := (rfl)
lemma norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), fin_two_norm_sq, fin_two_norm_sq]
  simp [rot90]; ring
lemma inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ v (rot90 v) = 0 := by
  rw [fin_two_inner]; simp [rot90]; ring
lemma abs_inner_rot90_eq_area2 (A B C : EuclideanSpace ℝ (Fin 2)) :
    |inner ℝ (B - C) (rot90 (A - C))| = triangleArea2 A B C := by
  rw [fin_two_inner, triangleArea2]
  simp only [PiLp.sub_apply, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; ring
lemma triangleArea2_pos_of_affineIndependent {A B C : EuclideanSpace ℝ (Fin 2)}
    (hAff : AffineIndependent ℝ ![A, B, C]) : 0 < triangleArea2 A B C := by
  rw [triangleArea2, abs_pos]; intro h0
  have hlin : LinearIndependent ℝ ![A - C, B - C] := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (2 : Fin 3)).mp hAff
    have h2 : LinearIndependent ℝ (fun i : {x : Fin 3 // x ≠ 2} ↦ ![A, B, C] i.1 - C) := h1
    rw [Fintype.linearIndependent_iff] at h2 ⊢
    intro g hg
    let g' : {x : Fin 3 // x ≠ 2} → ℝ := fun i ↦ if i.1 = 0 then g 0 else g 1
    have hg' : ∑ i : {x : Fin 3 // x ≠ 2}, g' i • (![A, B, C] i.1 - C) = 0 := by
      have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 2}) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
      rw [huniv, Finset.sum_pair (by decide)]; simpa [g', Fin.sum_univ_two] using hg
    have hzero := h2 g' hg'
    intro i; fin_cases i
    · simpa [g'] using hzero ⟨0, by decide⟩
    · simpa [g'] using hzero ⟨1, by decide⟩
  have h1 : (A 0 - C 0) * (B 1 - C 1) = (A 1 - C 1) * (B 0 - C 0) := sub_eq_zero.mp h0
  by_cases hA0 : A 0 - C 0 = 0
  · by_cases hA1 : A 1 - C 1 = 0
    · exact hlin.ne_zero 0 (by ext i; fin_cases i <;> simp [hA0, hA1])
    · have hB0 : B 0 - C 0 = 0 := by
        rw [hA0, zero_mul] at h1; exact (mul_eq_zero.mp h1.symm).resolve_left hA1
      have hdep := Fintype.linearIndependent_iff.mp hlin ![-(B 1 - C 1), A 1 - C 1]
        (by rw [Fin.sum_univ_two]; ext i; fin_cases i <;> simp [hA0, hB0]; ring) 1
      exact hA1 (by simpa using hdep)
  · have hdep := Fintype.linearIndependent_iff.mp hlin ![-(B 0 - C 0), A 0 - C 0]
      (by
        have h2 : (A.ofLp 0 - C.ofLp 0) * (B.ofLp 1 - C.ofLp 1) -
            (A.ofLp 1 - C.ofLp 1) * (B.ofLp 0 - C.ofLp 0) = 0 := sub_eq_zero.mpr h1
        rw [Fin.sum_univ_two]; ext i; fin_cases i
        · simp; ring
        · simp; linear_combination h2) 1
    exact hA0 (by simpa using hdep)
lemma triangleBody_isPolytope (A B C : EuclideanSpace ℝ (Fin 2)) :
    Convex.IsPolytope (triangleBody A B C : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨{A, B, C}, by rw [coe_triangleBody]; ext x; simp⟩
private lemma convex_inner_le (w : EuclideanSpace ℝ (Fin 2)) (M : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | inner ℝ z w ≤ M} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  change inner ℝ x₁ w ≤ M at hx₁; change inner ℝ x₂ w ≤ M at hx₂
  change inner ℝ (a • x₁ + b • x₂) w ≤ M
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * inner ℝ x₁ w + b * inner ℝ x₂ w ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]
lemma triangleBody_innerSupportFun (A B C w : EuclideanSpace ℝ (Fin 2)) :
    (triangleBody A B C).innerSupportFun w =
      max (inner ℝ A w) (max (inner ℝ B w) (inner ℝ C w)) := by
  let M : ℝ := max (inner ℝ A w) (max (inner ℝ B w) (inner ℝ C w))
  refine le_antisymm ((triangleBody A B C).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [mem_triangleBody_iff] at hx
    refine convexHull_min ?_ (convex_inner_le w M) hx
    rintro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hzA | hzB | hzC
    · rw [hzA]; change inner ℝ A w ≤ M; exact le_max_left _ _
    · rw [hzB]; change inner ℝ B w ≤ M; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [hzC]; change inner ℝ C w ≤ M; exact (le_max_right _ _).trans (le_max_right _ _)
  · have hmem : ∀ P ∈ ({A, B, C} : Set _), inner ℝ P w ≤ (triangleBody A B C).innerSupportFun w :=
      fun P hP ↦ (triangleBody A B C).inner_le_innerSupportFun w
        ((mem_triangleBody_iff A B C P).mpr (subset_convexHull ℝ _ hP))
    exact max_le (hmem A (by simp)) (max_le (hmem B (by simp)) (hmem C (by simp)))
private lemma max3_sub_min3_eq_max_abs_of_le {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    max x (max y z) + max (-x) (max (-y) (-z)) = max |x - y| (max |y - z| |x - z|) := by
  have hxz : x ≤ z := hxy.trans hyz
  rw [max_eq_right hyz, max_eq_right hxz, max_eq_left (neg_le_neg hyz),
    max_eq_left (neg_le_neg hxy), abs_sub_comm x y, abs_sub_comm y z, abs_sub_comm x z,
    abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hyz),
    abs_of_nonneg (sub_nonneg.mpr hxz),
    max_eq_right (show z - y ≤ z - x by linarith),
    max_eq_right (show y - x ≤ z - x by linarith)]
  ring
private lemma max3_sub_min3_eq_max_abs (x y z : ℝ) :
    max x (max y z) + max (-x) (max (-y) (-z)) = max |x - y| (max |y - z| |x - z|) := by
  have sym12 : ∀ a b c : ℝ, max a (max b c) + max (-a) (max (-b) (-c)) =
      max b (max a c) + max (-b) (max (-a) (-c)) :=
    fun a b c ↦ by rw [max_left_comm a b c, max_left_comm (-a) (-b) (-c)]
  have sym23 : ∀ a b c : ℝ, max a (max b c) + max (-a) (max (-b) (-c)) =
      max a (max c b) + max (-a) (max (-c) (-b)) :=
    fun a b c ↦ by rw [max_comm b c, max_comm (-b) (-c)]
  have asym12 : ∀ a b c : ℝ, max |a - b| (max |b - c| |a - c|) =
      max |b - a| (max |a - c| |b - c|) :=
    fun a b c ↦ by rw [abs_sub_comm a b]; exact congrArg (max |b - a|) (max_comm |b - c| |a - c|)
  have asym23 : ∀ a b c : ℝ, max |a - b| (max |b - c| |a - c|) =
      max |a - c| (max |c - b| |a - b|) := fun a b c ↦ by
    rw [abs_sub_comm b c]; exact (congrArg (max |a - b|) (max_comm |c - b| |a - c|)).trans
      ((max_left_comm |a - b| |a - c| |c - b|).trans (congrArg (max |a - c|) (max_comm _ _)))
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · exact max3_sub_min3_eq_max_abs_of_le hxy hyz
  · exact max3_sub_min3_eq_max_abs_of_le hxy hyz
  · rw [sym23, asym23]; exact max3_sub_min3_eq_max_abs_of_le hxz hzy
  · rw [sym23, sym12, asym23, asym12]; exact max3_sub_min3_eq_max_abs_of_le hzx hxy
  · rw [sym12, asym12]; exact max3_sub_min3_eq_max_abs_of_le hyx hxz
  · rw [sym12, sym23, asym12, asym23]; exact max3_sub_min3_eq_max_abs_of_le hyz hzx
  · rw [sym23, sym12, sym23, asym23, asym12, asym23]
    exact max3_sub_min3_eq_max_abs_of_le hzy hyx
  · rw [sym23, sym12, sym23, asym23, asym12, asym23]
    exact max3_sub_min3_eq_max_abs_of_le hzy hyx
lemma triangleBody_dirWidth (A B C w : EuclideanSpace ℝ (Fin 2)) :
    dirWidth (triangleBody A B C) w =
      max |inner ℝ (A - B) w| (max |inner ℝ (B - C) w| |inner ℝ (A - C) w|) := by
  rw [dirWidth_def, (triangleBody A B C).innerWidth_def,
    triangleBody_innerSupportFun, triangleBody_innerSupportFun]
  simp only [inner_neg_right, inner_sub_left]; exact max3_sub_min3_eq_max_abs _ _ _
lemma triangle_width_ge_height_of_ordered {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h12 : inner ℝ P₁ w ≤ inner ℝ P₂ w) (h23 : inner ℝ P₂ w ≤ inner ℝ P₃ w)
    {c : ℝ} (hc_pos : 0 < c) (h12_le : ‖P₁ - P₂‖ ≤ c) (h32_le : ‖P₃ - P₂‖ ≤ c) :
    triangleArea2 P₁ P₂ P₃ / c ≤ inner ℝ (P₃ - P₁) w := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rwa [fin_two_norm_sq] at h1
  have h13 : 0 ≤ inner ℝ (P₃ - P₁) w := by rw [inner_sub_left]; linarith
  by_cases h0 : inner ℝ (P₃ - P₁) w = 0
  · have hP12 : inner ℝ (P₂ - P₁) w = 0 := by rw [inner_sub_left] at h0 ⊢; linarith
    have harea0 : triangleArea2 P₁ P₂ P₃ = 0 := by
      have hid : (P₁ 0 - P₃ 0) * (P₂ 1 - P₃ 1) - (P₁ 1 - P₃ 1) * (P₂ 0 - P₃ 0) =
          -(inner ℝ (P₃ - P₁) w * inner ℝ (P₂ - P₁) (rot90 w) -
            inner ℝ (P₂ - P₁) w * inner ℝ (P₃ - P₁) (rot90 w)) := by
        rw [fin_two_inner, fin_two_inner, fin_two_inner, fin_two_inner]
        simp only [Fin.isValue, PiLp.sub_apply, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (P₁.ofLp 0 - P₃.ofLp 0) * (P₂.ofLp 1 - P₃.ofLp 1) -
          (P₁.ofLp 1 - P₃.ofLp 1) * (P₂.ofLp 0 - P₃.ofLp 0) = _
        have hw' : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := hw_sq
        linear_combination -((P₁.ofLp 0 - P₃.ofLp 0) * (P₂.ofLp 1 - P₃.ofLp 1) -
          (P₁.ofLp 1 - P₃.ofLp 1) * (P₂.ofLp 0 - P₃.ofLp 0)) * hw'
      rw [triangleArea2, hid, abs_neg, h0, hP12, zero_mul, zero_mul, sub_self, abs_zero]
    rw [harea0, zero_div, h0]
  · have h13_pos : 0 < inner ℝ (P₃ - P₁) w := lt_of_le_of_ne h13 (Ne.symm h0)
    let t : ℝ := inner ℝ (P₂ - P₁) w / inner ℝ (P₃ - P₁) w
    have ht_nonneg : 0 ≤ t := div_nonneg (by rw [inner_sub_left]; linarith) h13_pos.le
    have ht_le_one : t ≤ 1 := by rw [div_le_one h13_pos, inner_sub_left, inner_sub_left]; linarith
    let Q : EuclideanSpace ℝ (Fin 2) := (1 - t) • P₁ + t • P₃
    have hQw : inner ℝ (Q - P₂) w = 0 := by
      have ht_mul : t * inner ℝ (P₃ - P₁) w = inner ℝ (P₂ - P₁) w := div_mul_cancel₀ _ h13_pos.ne'
      have hQ_eq : Q - P₂ = t • (P₃ - P₁) - (P₂ - P₁) := by dsimp [Q]; module
      rw [hQ_eq, inner_sub_left, real_inner_smul_left, ht_mul, sub_self]
    have hQ_norm : ‖Q - P₂‖ ≤ c := by
      have hQ_eq : Q - P₂ = (1 - t) • (P₁ - P₂) + t • (P₃ - P₂) := by dsimp [Q]; module
      calc ‖Q - P₂‖ ≤ ‖(1 - t) • (P₁ - P₂)‖ + ‖t • (P₃ - P₂)‖ :=
            by rw [hQ_eq]; exact norm_add_le _ _
        _ = (1 - t) * ‖P₁ - P₂‖ + t * ‖P₃ - P₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le_one),
              Real.norm_of_nonneg ht_nonneg]
        _ ≤ (1 - t) * c + t * c :=
            add_le_add (mul_le_mul_of_nonneg_left h12_le (sub_nonneg.mpr ht_le_one))
              (mul_le_mul_of_nonneg_left h32_le ht_nonneg)
        _ = c := by ring
    have harea_eq : triangleArea2 P₁ P₂ P₃ =
        inner ℝ (P₃ - P₁) w * |inner ℝ (Q - P₂) (rot90 w)| := by
      have hid : (P₁ 0 - P₃ 0) * (P₂ 1 - P₃ 1) - (P₁ 1 - P₃ 1) * (P₂ 0 - P₃ 0) =
          inner ℝ (P₃ - P₁) w * inner ℝ (Q - P₂) (rot90 w) := by
        have ht_mul : t * inner ℝ (P₃ - P₁) w = inner ℝ (P₂ - P₁) w := div_mul_cancel₀ _ h13_pos.ne'
        have hQ_eq : Q - P₂ = t • (P₃ - P₁) - (P₂ - P₁) := by dsimp [Q]; module
        have hmul_t : (t * inner ℝ (P₃ - P₁) w) * inner ℝ (P₃ - P₁) (rot90 w) =
            inner ℝ (P₂ - P₁) w * inner ℝ (P₃ - P₁) (rot90 w) := by rw [ht_mul]
        rw [hQ_eq, inner_sub_left (t • (P₃ - P₁)) (P₂ - P₁), real_inner_smul_left,
          mul_sub (inner ℝ (P₃ - P₁) w), ← mul_assoc,
          mul_comm (inner ℝ (P₃ - P₁) w) t, hmul_t,
          fin_two_inner, fin_two_inner, fin_two_inner, fin_two_inner]
        simp only [Fin.isValue, PiLp.sub_apply, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (P₁.ofLp 0 - P₃.ofLp 0) * (P₂.ofLp 1 - P₃.ofLp 1) -
          (P₁.ofLp 1 - P₃.ofLp 1) * (P₂.ofLp 0 - P₃.ofLp 0) = _
        have hw' : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := hw_sq
        linear_combination -((P₁.ofLp 0 - P₃.ofLp 0) * (P₂.ofLp 1 - P₃.ofLp 1) -
          (P₁.ofLp 1 - P₃.ofLp 1) * (P₂.ofLp 0 - P₃.ofLp 0)) * hw'
      rw [triangleArea2, hid, abs_mul, abs_of_pos h13_pos]
    have horth_le : |inner ℝ (Q - P₂) (rot90 w)| ≤ ‖Q - P₂‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [norm_rot90, hw_norm, mul_one])
    rw [div_le_iff₀ hc_pos, harea_eq]
    exact mul_le_mul_of_nonneg_left (horth_le.trans hQ_norm) h13_pos.le
private lemma triangleArea2_perm (A B C : EuclideanSpace ℝ (Fin 2)) :
    triangleArea2 A B C = triangleArea2 B A C ∧
    triangleArea2 A B C = triangleArea2 A C B ∧
    triangleArea2 A B C = triangleArea2 B C A ∧
    triangleArea2 A B C = triangleArea2 C A B ∧
    triangleArea2 A B C = triangleArea2 C B A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [triangleArea2] <;>
    first | (congr 1; ring; done) | (rw [← abs_neg]; congr 1; ring)
lemma triangleBody_supportFaceSet_subset_seg {A B C w : EuclideanSpace ℝ (Fin 2)}
    (hCA : inner ℝ C w < inner ℝ A w) (hCB : inner ℝ C w < inner ℝ B w) :
    Convex.supportFaceSet (triangleBody A B C : Set (EuclideanSpace ℝ (Fin 2))) w ⊆
      convexHull ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx_sf
  rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun,
    triangleBody_innerSupportFun] at hx_sf
  let M : ℝ := max (inner ℝ A w) (inner ℝ B w)
  have hM_eq : max (inner ℝ A w) (max (inner ℝ B w) (inner ℝ C w)) = M := by
    dsimp [M]
    rcases le_total (inner ℝ A w) (inner ℝ B w) with h | h
    · rw [max_eq_left hCB.le, max_eq_right h]
    · rw [max_eq_left (max_le h hCA.le), max_eq_left h]
  have hinner : inner ℝ x w = M := hx_sf.2.trans hM_eq
  have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
      insert C ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by ext z; simp; tauto
  have hx_ins : x ∈ convexHull ℝ (insert C ({A, B} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hx1 : x ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (mem_triangleBody_iff A B C x).mp hx_sf.1
    rwa [hset] at hx1
  rw [convexHull_insert ⟨A, by simp⟩, mem_convexJoin] at hx_ins
  rcases hx_ins with ⟨c, hc, y, hyAB, a, b, ha, hb, hab, rfl⟩
  rw [mem_singleton_iff] at hc; subst hc
  have hy_le : inner ℝ y w ≤ M := by
    refine convexHull_min ?_ (convex_inner_le w M) hyAB
    rintro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hzA | hzB
    · rw [hzA]; change inner ℝ A w ≤ M; exact le_max_left _ _
    · rw [hzB]; change inner ℝ B w ≤ M; exact le_max_right _ _
  have hCM : inner ℝ c w < M := hCA.trans_le (le_max_left _ _)
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hyAB
  · exfalso; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hinner
    have h1 := mul_lt_mul_of_pos_left hCM ha'; have h2 := mul_le_mul_of_nonneg_left hy_le hb
    have h3 : a * M + b * M = M := by linear_combination M * hab
    linarith
lemma triangleBody_supportFaceSet_singleton {A B C w : EuclideanSpace ℝ (Fin 2)}
    (hBA : inner ℝ B w < inner ℝ A w) (hCA : inner ℝ C w < inner ℝ A w) :
    Convex.supportFaceSet (triangleBody A B C : Set (EuclideanSpace ℝ (Fin 2))) w = {A} := by
  ext x
  rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun,
    triangleBody_innerSupportFun, max_eq_left (max_le hBA.le hCA.le), mem_singleton_iff]
  refine ⟨fun ⟨hx, hinner⟩ ↦ ?_, fun h ↦ by
    subst h
    exact ⟨(mem_triangleBody_iff x B C x).mpr (subset_convexHull ℝ _ (by simp)), rfl⟩⟩
  have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
      insert A ({B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by ext z; simp
  have hx_ins : x ∈ convexHull ℝ (insert A ({B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hx1 : x ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (mem_triangleBody_iff A B C x).mp hx
    rwa [hset] at hx1
  rw [convexHull_insert ⟨B, by simp⟩, mem_convexJoin] at hx_ins
  rcases hx_ins with ⟨a₀, ha₀, y, hyBC, a, b, ha, hb, hab, rfl⟩
  rw [mem_singleton_iff] at ha₀; subst ha₀
  have hy_lt : inner ℝ y w < inner ℝ a₀ w := by
    have hconv_lt : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | inner ℝ z w < inner ℝ a₀ w} := by
      intro x₁ hx₁ x₂ hx₂ u v hu hv huv
      change inner ℝ x₁ w < inner ℝ a₀ w at hx₁; change inner ℝ x₂ w < inner ℝ a₀ w at hx₂
      change inner ℝ (u • x₁ + v • x₂) w < inner ℝ a₀ w
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_add] at huv; subst huv; simpa using hx₂
      · have h1 := mul_lt_mul_of_pos_left hx₁ hu'
        have h2 := mul_le_mul_of_nonneg_left hx₂.le hv
        have h3 : u * inner ℝ a₀ w + v * inner ℝ a₀ w = inner ℝ a₀ w := by
          linear_combination inner ℝ a₀ w * huv
        linarith
    refine convexHull_min ?_ hconv_lt hyBC
    rintro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hzB | hzC
    · rw [hzB]; exact hBA
    · rw [hzC]; exact hCA
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp only [add_zero] at hab; subst hab; simp
  · exfalso; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hinner
    have h1 := mul_le_mul_of_nonneg_left (le_rfl : inner ℝ a₀ w ≤ inner ℝ a₀ w) ha
    have h2 := mul_lt_mul_of_pos_left hy_lt hb'
    have h3 : a * inner ℝ a₀ w + b * inner ℝ y w = (a + b) * inner ℝ a₀ w := by
      simpa [hab] using hinner
    linarith
lemma convexHull_pair_dist_le {P₁ P₂ Q X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ convexHull ℝ ({P₁, P₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖X - Q‖ ≤ max ‖P₁ - Q‖ ‖P₂ - Q‖ := by
  have hmem : X ∈ Metric.closedBall Q (max ‖P₁ - Q‖ ‖P₂ - Q‖) := by
    refine convexHull_min ?_ (convex_closedBall Q _) hX
    rintro z (rfl | h)
    · simp [dist_eq_norm]
    · rw [mem_singleton_iff.mp h]; simp [dist_eq_norm]
  simpa [dist_eq_norm] using hmem
private lemma supportSlabDiam_le_of_seg_and_singleton
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2)}
    {P₁ P₂ Q : EuclideanSpace ℝ (Fin 2)}
    (hS₁ : Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) w ⊆
      convexHull ℝ ({P₁, P₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hS₂ : Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-w) ⊆ {Q}) :
    supportSlabDiam K w ≤ max ‖P₁ - Q‖ ‖P₂ - Q‖ := by
  rw [supportSlabDiam_def]
  refine csSup_le (let ⟨x₁, hx₁⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty w
    let ⟨x₂, hx₂⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-w)
    ⟨‖x₁ - x₂‖, x₁, hx₁, x₂, hx₂, rfl⟩) ?_
  rintro r ⟨A', hA', B', hB', rfl⟩
  rw [mem_singleton_iff.mp (hS₂ hB')]
  exact convexHull_pair_dist_le (hS₁ hA')
private lemma triangle_sq_sub_height_sq_le {Δ b c : ℝ} (hΔ_pos : 0 < Δ)
    (hb_pos : 0 < b) (hbc : b ≤ c) (hΔ_lt : Δ < b * c) :
    b ^ 2 - (Δ / c) ^ 2 ≤ c ^ 2 - (Δ / b) ^ 2 := by
  have hc_pos : 0 < c := hb_pos.trans_le hbc
  have h1 : (c ^ 2 - (Δ / b) ^ 2) - (b ^ 2 - (Δ / c) ^ 2) =
      (c ^ 2 - b ^ 2) * (b ^ 2 * c ^ 2 - Δ ^ 2) / (b ^ 2 * c ^ 2) := by
    field_simp [hb_pos.ne', hc_pos.ne']
  have hnum : 0 ≤ (c ^ 2 - b ^ 2) * (b ^ 2 * c ^ 2 - Δ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith [mul_pos hb_pos hc_pos])
  have hdiv : 0 ≤ (c ^ 2 - (Δ / b) ^ 2) - (b ^ 2 - (Δ / c) ^ 2) := by
    rw [h1]; exact div_nonneg hnum (by positivity)
  linarith
lemma triangle_width_eq_height_of_perp {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (horth : inner ℝ P₁ w = inner ℝ P₂ w) (h13 : inner ℝ P₁ w ≤ inner ℝ P₃ w)
    {d : ℝ} (hd_pos : 0 < d) (h12_eq : ‖P₁ - P₂‖ = d) :
    triangleArea2 P₁ P₂ P₃ / d = inner ℝ (P₃ - P₁) w := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rwa [fin_two_norm_sq] at h1
  have h12_w : inner ℝ (P₁ - P₂) w = 0 := by rw [inner_sub_left, horth, sub_self]
  have h13_nn : 0 ≤ inner ℝ (P₃ - P₁) w := by rw [inner_sub_left]; linarith
  have hrot_sq : (inner ℝ (P₁ - P₂) (rot90 w)) ^ 2 = d ^ 2 := by
    have hid : (inner ℝ (P₁ - P₂) w) ^ 2 + (inner ℝ (P₁ - P₂) (rot90 w)) ^ 2 =
        ‖P₁ - P₂‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [fin_two_inner, fin_two_inner, fin_two_norm_sq, fin_two_norm_sq]; simp [rot90]; ring
    rw [h12_w, h12_eq, hw_norm] at hid; linarith
  have hrot_abs : |inner ℝ (P₁ - P₂) (rot90 w)| = d := by
    rw [← sq_eq_sq₀ (abs_nonneg _) hd_pos.le, sq_abs, hrot_sq]
  have harea : triangleArea2 P₁ P₂ P₃ =
      inner ℝ (P₃ - P₁) w * |inner ℝ (P₁ - P₂) (rot90 w)| := by
    have hswap : (P₁ 0 - P₃ 0) * (P₂ 1 - P₃ 1) - (P₁ 1 - P₃ 1) * (P₂ 0 - P₃ 0) =
        -((P₁ 0 - P₂ 0) * (P₃ 1 - P₁ 1) - (P₁ 1 - P₂ 1) * (P₃ 0 - P₁ 0)) := by ring
    have hid : -((P₁ 0 - P₂ 0) * (P₃ 1 - P₁ 1) - (P₁ 1 - P₂ 1) * (P₃ 0 - P₁ 0)) =
        inner ℝ (P₃ - P₁) w * inner ℝ (P₁ - P₂) (rot90 w) -
          inner ℝ (P₁ - P₂) w * inner ℝ (P₃ - P₁) (rot90 w) := by
      rw [fin_two_inner, fin_two_inner, fin_two_inner, fin_two_inner]
      simp only [PiLp.sub_apply, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
      change -((P₁.ofLp 0 - P₂.ofLp 0) * (P₃.ofLp 1 - P₁.ofLp 1) -
        (P₁.ofLp 1 - P₂.ofLp 1) * (P₃.ofLp 0 - P₁.ofLp 0)) = _
      linear_combination ((P₁.ofLp 0 - P₂.ofLp 0) * (P₃.ofLp 1 - P₁.ofLp 1) -
        (P₁.ofLp 1 - P₂.ofLp 1) * (P₃.ofLp 0 - P₁.ofLp 0)) * hw_sq
    rw [triangleArea2, hswap, hid, h12_w, zero_mul, sub_zero, abs_mul, abs_of_nonneg h13_nn]
  rw [harea, hrot_abs, mul_div_cancel_right₀ _ hd_pos.ne']
private lemma supportSlabDiam_le_of_singletons
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2)}
    {P Q : EuclideanSpace ℝ (Fin 2)}
    (hS₁ : Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) w ⊆ {P})
    (hS₂ : Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-w) ⊆ {Q}) :
    supportSlabDiam K w ≤ ‖P - Q‖ := by
  rw [supportSlabDiam_def]
  refine csSup_le (let ⟨x₁, hx₁⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty w
    let ⟨x₂, hx₂⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-w)
    ⟨‖x₁ - x₂‖, x₁, hx₁, x₂, hx₂, rfl⟩) ?_
  rintro r ⟨A', hA', B', hB', rfl⟩
  rw [mem_singleton_iff.mp (hS₁ hA'), mem_singleton_iff.mp (hS₂ hB')]
lemma exists_perm_ordered_inner (A B C w : EuclideanSpace ℝ (Fin 2)) :
    ∃ P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2), ({P₁, P₂, P₃} : Set _) = {A, B, C} ∧
      inner ℝ P₁ w ≤ inner ℝ P₂ w ∧ inner ℝ P₂ w ≤ inner ℝ P₃ w ∧
      triangleArea2 P₁ P₂ P₃ = triangleArea2 A B C ∧
      ((‖P₁ - P₂‖ = ‖B - C‖ ∧ ‖P₂ - P₃‖ = ‖A - C‖ ∧ ‖P₁ - P₃‖ = ‖A - B‖) ∨
       (‖P₁ - P₂‖ = ‖B - C‖ ∧ ‖P₂ - P₃‖ = ‖A - B‖ ∧ ‖P₁ - P₃‖ = ‖A - C‖) ∨
       (‖P₁ - P₂‖ = ‖A - C‖ ∧ ‖P₂ - P₃‖ = ‖B - C‖ ∧ ‖P₁ - P₃‖ = ‖A - B‖) ∨
       (‖P₁ - P₂‖ = ‖A - C‖ ∧ ‖P₂ - P₃‖ = ‖A - B‖ ∧ ‖P₁ - P₃‖ = ‖B - C‖) ∨
       (‖P₁ - P₂‖ = ‖A - B‖ ∧ ‖P₂ - P₃‖ = ‖B - C‖ ∧ ‖P₁ - P₃‖ = ‖A - C‖) ∨
       (‖P₁ - P₂‖ = ‖A - B‖ ∧ ‖P₂ - P₃‖ = ‖A - C‖ ∧ ‖P₁ - P₃‖ = ‖B - C‖)) := by
  obtain ⟨hperm1, hperm2, hperm3, hperm4, hperm5⟩ := triangleArea2_perm A B C
  rcases le_total (inner ℝ A w) (inner ℝ B w) with hAB | hBA <;>
    rcases le_total (inner ℝ B w) (inner ℝ C w) with hBC | hCB <;>
    rcases le_total (inner ℝ A w) (inner ℝ C w) with hAC | hCA
  · exact ⟨A, B, C, rfl, hAB, hBC, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · exact ⟨A, B, C, rfl, hAB, hBC, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · exact ⟨A, C, B, by ext z; simp; tauto, hAC, hCB, hperm2.symm,
      Or.inr (Or.inr (Or.inl ⟨rfl, norm_sub_rev C B, rfl⟩))⟩
  · exact ⟨C, A, B, by ext z; simp; tauto, hCA, hAB, hperm4.symm,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨norm_sub_rev C A, rfl, norm_sub_rev C B⟩)))⟩
  · exact ⟨B, A, C, by ext z; simp; tauto, hBA, hAC, hperm1.symm,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨norm_sub_rev B A, rfl, rfl⟩))))⟩
  · exact ⟨B, C, A, by ext z; simp; tauto, hBC, hCA, hperm3.symm,
      Or.inl ⟨rfl, norm_sub_rev C A, norm_sub_rev B A⟩⟩
  · exact ⟨C, B, A, by ext z; simp; tauto, hCB, hBA, hperm5.symm,
      Or.inr (Or.inl ⟨norm_sub_rev C B, norm_sub_rev B A, norm_sub_rev C A⟩)⟩
  · exact ⟨C, B, A, by ext z; simp; tauto, hCB, hBA, hperm5.symm,
      Or.inr (Or.inl ⟨norm_sub_rev C B, norm_sub_rev B A, norm_sub_rev C A⟩)⟩
/-- Side-length permutation predicate matching `{‖P₁ - P₂‖, ‖P₂ - P₃‖, ‖P₁ - P₃‖}` with
`{a, b, c}`. -/
def TriangleSidePerm (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ) : Prop :=
  (‖P₁ - P₂‖ = a ∧ ‖P₂ - P₃‖ = b ∧ ‖P₁ - P₃‖ = c) ∨
  (‖P₁ - P₂‖ = a ∧ ‖P₂ - P₃‖ = c ∧ ‖P₁ - P₃‖ = b) ∨
  (‖P₁ - P₂‖ = b ∧ ‖P₂ - P₃‖ = a ∧ ‖P₁ - P₃‖ = c) ∨
  (‖P₁ - P₂‖ = b ∧ ‖P₂ - P₃‖ = c ∧ ‖P₁ - P₃‖ = a) ∨
  (‖P₁ - P₂‖ = c ∧ ‖P₂ - P₃‖ = a ∧ ‖P₁ - P₃‖ = b) ∨
  (‖P₁ - P₂‖ = c ∧ ‖P₂ - P₃‖ = b ∧ ‖P₁ - P₃‖ = a)
/-- Definitional unfolding of `TriangleSidePerm`. -/
theorem triangleSidePerm_def (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ) :
    TriangleSidePerm P₁ P₂ P₃ a b c ↔
      (‖P₁ - P₂‖ = a ∧ ‖P₂ - P₃‖ = b ∧ ‖P₁ - P₃‖ = c) ∨
      (‖P₁ - P₂‖ = a ∧ ‖P₂ - P₃‖ = c ∧ ‖P₁ - P₃‖ = b) ∨
      (‖P₁ - P₂‖ = b ∧ ‖P₂ - P₃‖ = a ∧ ‖P₁ - P₃‖ = c) ∨
      (‖P₁ - P₂‖ = b ∧ ‖P₂ - P₃‖ = c ∧ ‖P₁ - P₃‖ = a) ∨
      (‖P₁ - P₂‖ = c ∧ ‖P₂ - P₃‖ = a ∧ ‖P₁ - P₃‖ = b) ∨
      (‖P₁ - P₂‖ = c ∧ ‖P₂ - P₃‖ = b ∧ ‖P₁ - P₃‖ = a) := Iff.rfl
private lemma pos_of_triangleSidePerm {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {a b c : ℝ}
    (hΔ_pos : 0 < triangleArea2 P₁ P₂ P₃) (hab : a ≤ b) (hbc : b ≤ c)
    (hside : TriangleSidePerm P₁ P₂ P₃ a b c) : 0 < a ∧ 0 < b ∧ 0 < c := by
  have ha : 0 < a := by
    rcases hside with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;>
      rw [← h] <;> exact norm_pos_iff.mpr fun h0 ↦ by
        have hP := sub_eq_zero.mp h0; rw [triangleArea2, hP] at hΔ_pos
        ring_nf at hΔ_pos; rw [abs_zero] at hΔ_pos; exact lt_irrefl _ hΔ_pos
  exact ⟨ha, ha.trans_le hab, (ha.trans_le hab).trans_le hbc⟩
private lemma sq_sub_sq_le_of_le {s₁ s₂ w₁ w₂ : ℝ} (hs0 : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (hw0 : 0 ≤ w₂) (hw : w₂ ≤ w₁) : s₁ ^ 2 - w₁ ^ 2 ≤ s₂ ^ 2 - w₂ ^ 2 :=
  sub_le_sub (sq_le_sq.mpr (by rw [abs_of_nonneg hs0, abs_of_nonneg (hs0.trans hs)]; exact hs))
    (sq_le_sq.mpr (by rw [abs_of_nonneg hw0, abs_of_nonneg (hw0.trans hw)]; exact hw))
private lemma triangle_sq_le_of_slab_le {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)} {s₁ w₁ : ℝ}
    (hs : supportSlabDiam (triangleBody P₁ P₂ P₃) w ≤ s₁) (hw0 : 0 ≤ w₁)
    (hw1 : w₁ ≤ dirWidth (triangleBody P₁ P₂ P₃) w) :
    supportSlabDiam (triangleBody P₁ P₂ P₃) w ^ 2 -
      dirWidth (triangleBody P₁ P₂ P₃) w ^ 2 ≤ s₁ ^ 2 - w₁ ^ 2 :=
  sq_sub_sq_le_of_le (supportSlabDiam_nonneg _ w) hs hw0 hw1
lemma triangleBody_perm {P₁ P₂ P₃ Q₁ Q₂ Q₃ : EuclideanSpace ℝ (Fin 2)}
    (hset : ({P₁, P₂, P₃} : Set _) = {Q₁, Q₂, Q₃}) :
    triangleBody P₁ P₂ P₃ = triangleBody Q₁ Q₂ Q₃ := by
  ext x; simp only [coe_triangleBody, hset]
private lemma triangle_ordered_sq_bound_strict {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h12 : inner ℝ P₁ w < inner ℝ P₂ w) (h23 : inner ℝ P₂ w < inner ℝ P₃ w)
    (hw_eq : dirWidth (triangleBody P₁ P₂ P₃) w = inner ℝ (P₃ - P₁) w)
    {a b c : ℝ} (hΔ_pos : 0 < triangleArea2 P₁ P₂ P₃)
    (hab : a ≤ b) (hbc : b ≤ c) (hΔ_lt : triangleArea2 P₁ P₂ P₃ < b * c)
    (hside : TriangleSidePerm P₁ P₂ P₃ a b c) :
    supportSlabDiam (triangleBody P₁ P₂ P₃) w ^ 2 -
      dirWidth (triangleBody P₁ P₂ P₃) w ^ 2 ≤ c ^ 2 - (triangleArea2 P₁ P₂ P₃ / b) ^ 2 := by
  obtain ⟨_, hb_pos, hc_pos⟩ := pos_of_triangleSidePerm hΔ_pos hab hbc hside
  have h13 : inner ℝ P₁ w < inner ℝ P₃ w := h12.trans h23
  have hsf1 : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) w ⊆ {P₃} := by
    rw [triangleBody_perm (show ({P₁, P₂, P₃} : Set _) = {P₃, P₁, P₂} by ext z; simp; tauto)]
    exact (triangleBody_supportFaceSet_singleton h13 h23).subset
  have hsf2 : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-w) ⊆ {P₁} :=
    (triangleBody_supportFaceSet_singleton (by simp only [inner_neg_right]; linarith)
      (by simp only [inner_neg_right]; linarith)).subset
  have hs_le : supportSlabDiam (triangleBody P₁ P₂ P₃) w ≤ ‖P₁ - P₃‖ := by
    rw [norm_sub_rev]; exact supportSlabDiam_le_of_singletons hsf1 hsf2
  have hw_ge : ∀ {d : ℝ}, 0 < d → ‖P₁ - P₂‖ ≤ d → ‖P₃ - P₂‖ ≤ d →
      triangleArea2 P₁ P₂ P₃ / d ≤ dirWidth (triangleBody P₁ P₂ P₃) w := fun hd h1d h3d ↦
    hw_eq ▸ triangle_width_ge_height_of_ordered hw h12.le h23.le hd h1d h3d
  have h1 := @triangle_sq_le_of_slab_le P₁ P₂ P₃ w
  have htr := triangle_sq_sub_height_sq_le hΔ_pos hb_pos hbc hΔ_lt
  rcases hside with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
      ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · exact h1 (hs_le.trans h3'.le) (div_nonneg hΔ_pos.le hb_pos.le)
      (hw_ge hb_pos (h1' ▸ hab) (by rw [norm_sub_rev, h2']))
  · exact (h1 (hs_le.trans h3'.le) (div_nonneg hΔ_pos.le hc_pos.le)
      (hw_ge hc_pos (h1' ▸ hab.trans hbc) (by rw [norm_sub_rev, h2']))).trans htr
  · exact h1 (hs_le.trans h3'.le) (div_nonneg hΔ_pos.le hb_pos.le)
      (hw_ge hb_pos h1'.le (by rw [norm_sub_rev, h2']; exact hab))
  · exact (h1 (hs_le.trans (h3' ▸ hab)) (div_nonneg hΔ_pos.le hc_pos.le)
      (hw_ge hc_pos (h1' ▸ hbc) (by rw [norm_sub_rev, h2']))).trans htr
  · exact (h1 (hs_le.trans h3'.le) (div_nonneg hΔ_pos.le hc_pos.le)
      (hw_ge hc_pos h1'.le (by rw [norm_sub_rev, h2']; exact hab.trans hbc))).trans htr
  · exact (h1 (hs_le.trans (h3' ▸ hab)) (div_nonneg hΔ_pos.le hc_pos.le)
      (hw_ge hc_pos h1'.le (by rw [norm_sub_rev, h2']; exact hbc))).trans htr
private lemma triangle_ordered_sq_bound_eq23 {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h12 : inner ℝ P₁ w < inner ℝ P₂ w) (h23_eq : inner ℝ P₂ w = inner ℝ P₃ w)
    (hw_eq : dirWidth (triangleBody P₁ P₂ P₃) w = inner ℝ (P₃ - P₁) w)
    {a b c : ℝ} (hΔ_pos : 0 < triangleArea2 P₁ P₂ P₃)
    (hab : a ≤ b) (hbc : b ≤ c) (hΔ_lt : triangleArea2 P₁ P₂ P₃ < b * c)
    (hside : TriangleSidePerm P₁ P₂ P₃ a b c) :
    supportSlabDiam (triangleBody P₁ P₂ P₃) w ^ 2 -
      dirWidth (triangleBody P₁ P₂ P₃) w ^ 2 ≤ c ^ 2 - (triangleArea2 P₁ P₂ P₃ / b) ^ 2 := by
  obtain ⟨ha_pos, hb_pos, hc_pos⟩ := pos_of_triangleSidePerm hΔ_pos hab hbc hside
  have h13 : inner ℝ P₁ w < inner ℝ P₃ w := h23_eq ▸ h12
  obtain ⟨_, _, hperm3, _, _⟩ := triangleArea2_perm P₁ P₂ P₃
  have hsf1 : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) w ⊆
      convexHull ℝ ({P₂, P₃} : Set _) := by
    rw [triangleBody_perm (show ({P₁, P₂, P₃} : Set _) = {P₂, P₃, P₁} by ext z; simp; tauto)]
    exact triangleBody_supportFaceSet_subset_seg h12 h13
  have hsf2 : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-w) ⊆ {P₁} :=
    (triangleBody_supportFaceSet_singleton (by simp only [inner_neg_right]; linarith)
      (by simp only [inner_neg_right]; linarith)).subset
  have hs_le : supportSlabDiam (triangleBody P₁ P₂ P₃) w ≤ max ‖P₁ - P₂‖ ‖P₁ - P₃‖ := by
    rw [norm_sub_rev P₁ P₂, norm_sub_rev P₁ P₃]
    exact supportSlabDiam_le_of_seg_and_singleton hsf1 hsf2
  have hperp23 : ∀ {d : ℝ}, 0 < d → ‖P₂ - P₃‖ = d →
      triangleArea2 P₁ P₂ P₃ / d = dirWidth (triangleBody P₁ P₂ P₃) w := by
    intro d hd h2d
    have h1 := triangle_width_eq_height_of_perp (w := -w) (by simpa using hw)
      (by simp only [inner_neg_right, h23_eq])
      (by simp only [inner_neg_right, neg_le_neg_iff]; exact h12.le) hd h2d
    rw [hperm3, h1, hw_eq, inner_neg_right, inner_sub_left, inner_sub_left, h23_eq]; ring
  have hha_hb : triangleArea2 P₁ P₂ P₃ / b ≤ triangleArea2 P₁ P₂ P₃ / a :=
    div_le_div_of_nonneg_left hΔ_pos.le ha_pos hab
  have h1 := @triangle_sq_le_of_slab_le P₁ P₂ P₃ w
  have htr := triangle_sq_sub_height_sq_le hΔ_pos hb_pos hbc hΔ_lt
  rcases hside with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
      ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · exact h1 (hs_le.trans (max_le (h1' ▸ hab.trans hbc) h3'.le))
      (div_nonneg hΔ_pos.le hb_pos.le) (hperp23 hb_pos h2').le
  · exact (h1 (hs_le.trans (max_le (h1' ▸ hab) h3'.le))
      (div_nonneg hΔ_pos.le hc_pos.le) (hperp23 hc_pos h2').le).trans htr
  · exact h1 (hs_le.trans (max_le (h1' ▸ hbc) h3'.le))
      (div_nonneg hΔ_pos.le hb_pos.le) (hha_hb.trans (hperp23 ha_pos h2').le)
  · exact (h1 (hs_le.trans (max_le h1'.le (h3' ▸ hab)))
      (div_nonneg hΔ_pos.le hc_pos.le) (hperp23 hc_pos h2').le).trans htr
  · exact h1 (hs_le.trans (max_le h1'.le (h3'.le.trans hbc)))
      (div_nonneg hΔ_pos.le hb_pos.le) (hha_hb.trans (hperp23 ha_pos h2').le)
  · exact h1 (hs_le.trans (max_le h1'.le (h3' ▸ hab.trans hbc)))
      (div_nonneg hΔ_pos.le hb_pos.le) (hperp23 hb_pos h2').le
private lemma triangle_ordered_sq_bound_eq12 {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h12_eq : inner ℝ P₁ w = inner ℝ P₂ w) (h23 : inner ℝ P₂ w < inner ℝ P₃ w)
    (hw_eq : dirWidth (triangleBody P₁ P₂ P₃) w = inner ℝ (P₃ - P₁) w)
    {a b c : ℝ} (hΔ_pos : 0 < triangleArea2 P₁ P₂ P₃)
    (hab : a ≤ b) (hbc : b ≤ c) (hΔ_lt : triangleArea2 P₁ P₂ P₃ < b * c)
    (hside : TriangleSidePerm P₁ P₂ P₃ a b c) :
    supportSlabDiam (triangleBody P₁ P₂ P₃) w ^ 2 -
      dirWidth (triangleBody P₁ P₂ P₃) w ^ 2 ≤ c ^ 2 - (triangleArea2 P₁ P₂ P₃ / b) ^ 2 := by
  obtain ⟨ha_pos, hb_pos, hc_pos⟩ := pos_of_triangleSidePerm hΔ_pos hab hbc hside
  have h13 : inner ℝ P₁ w < inner ℝ P₃ w := h12_eq ▸ h23
  have hsf1 : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) w ⊆ {P₃} := by
    rw [triangleBody_perm (show ({P₁, P₂, P₃} : Set _) = {P₃, P₁, P₂} by ext z; simp; tauto)]
    exact (triangleBody_supportFaceSet_singleton h13 h23).subset
  have hsf2 : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-w) ⊆
      convexHull ℝ ({P₁, P₂} : Set _) :=
    triangleBody_supportFaceSet_subset_seg (by simp only [inner_neg_right]; linarith)
      (by simp only [inner_neg_right]; linarith)
  have hs_le : supportSlabDiam (triangleBody P₁ P₂ P₃) w ≤ max ‖P₁ - P₃‖ ‖P₂ - P₃‖ := by
    have h1 := supportSlabDiam_le_of_seg_and_singleton hsf2 (by simpa [neg_neg] using hsf1)
    rwa [supportSlabDiam_neg] at h1
  have hha_hb : triangleArea2 P₁ P₂ P₃ / b ≤ triangleArea2 P₁ P₂ P₃ / a :=
    div_le_div_of_nonneg_left hΔ_pos.le ha_pos hab
  have hperp12 : ∀ {d : ℝ}, 0 < d → ‖P₁ - P₂‖ = d →
      triangleArea2 P₁ P₂ P₃ / d ≤ dirWidth (triangleBody P₁ P₂ P₃) w := fun hd h1d ↦
    hw_eq ▸ (triangle_width_eq_height_of_perp hw h12_eq h13.le hd h1d).le
  have h1 := @triangle_sq_le_of_slab_le P₁ P₂ P₃ w
  have htr := triangle_sq_sub_height_sq_le hΔ_pos hb_pos hbc hΔ_lt
  rcases hside with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
      ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · exact h1 (hs_le.trans (max_le h3'.le (h2' ▸ hbc)))
      (div_nonneg hΔ_pos.le hb_pos.le) (hha_hb.trans (hperp12 ha_pos h1'))
  · exact h1 (hs_le.trans (max_le (h3'.le.trans hbc) h2'.le))
      (div_nonneg hΔ_pos.le hb_pos.le) (hha_hb.trans (hperp12 ha_pos h1'))
  · exact h1 (hs_le.trans (max_le h3'.le (h2' ▸ hab.trans hbc)))
      (div_nonneg hΔ_pos.le hb_pos.le) (hperp12 hb_pos h1')
  · exact h1 (hs_le.trans (max_le (h3' ▸ hab.trans hbc) h2'.le))
      (div_nonneg hΔ_pos.le hb_pos.le) (hperp12 hb_pos h1')
  · exact (h1 (hs_le.trans (max_le h3'.le (h2' ▸ hab)))
      (div_nonneg hΔ_pos.le hc_pos.le) (hperp12 hc_pos h1')).trans htr
  · exact (h1 (hs_le.trans (max_le (h3' ▸ hab) h2'.le))
      (div_nonneg hΔ_pos.le hc_pos.le) (hperp12 hc_pos h1')).trans htr
lemma triangle_ordered_sq_bound {P₁ P₂ P₃ w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h12 : inner ℝ P₁ w ≤ inner ℝ P₂ w) (h23 : inner ℝ P₂ w ≤ inner ℝ P₃ w)
    (h13 : inner ℝ P₁ w < inner ℝ P₃ w)
    {a b c : ℝ} (hΔ_pos : 0 < triangleArea2 P₁ P₂ P₃)
    (hab : a ≤ b) (hbc : b ≤ c) (hΔ_lt : triangleArea2 P₁ P₂ P₃ < b * c)
    (hside : TriangleSidePerm P₁ P₂ P₃ a b c) :
    supportSlabDiam (triangleBody P₁ P₂ P₃) w ^ 2 -
      dirWidth (triangleBody P₁ P₂ P₃) w ^ 2 ≤ c ^ 2 - (triangleArea2 P₁ P₂ P₃ / b) ^ 2 := by
  have hw_eq : dirWidth (triangleBody P₁ P₂ P₃) w = inner ℝ (P₃ - P₁) w := by
    rw [triangleBody_dirWidth]
    rw [show inner ℝ (P₁ - P₂) w = -inner ℝ (P₂ - P₁) w by rw [← inner_neg_left]; congr 1; abel,
      abs_neg, abs_of_nonneg (by rw [inner_sub_left]; linarith),
      show inner ℝ (P₂ - P₃) w = -inner ℝ (P₃ - P₂) w by rw [← inner_neg_left]; congr 1; abel,
      abs_neg, abs_of_nonneg (by rw [inner_sub_left]; linarith),
      show inner ℝ (P₁ - P₃) w = -inner ℝ (P₃ - P₁) w by rw [← inner_neg_left]; congr 1; abel,
      abs_neg, abs_of_nonneg (by rw [inner_sub_left]; linarith),
      max_eq_right (le_max_of_le_right (by rw [inner_sub_left, inner_sub_left]; linarith)),
      max_eq_right (by rw [inner_sub_left, inner_sub_left]; linarith)]
  by_cases h12_lt : inner ℝ P₁ w < inner ℝ P₂ w
  · by_cases h23_lt : inner ℝ P₂ w < inner ℝ P₃ w
    · exact triangle_ordered_sq_bound_strict hw h12_lt h23_lt hw_eq hΔ_pos hab hbc hΔ_lt hside
    · exact triangle_ordered_sq_bound_eq23 hw h12_lt (le_antisymm h23 (not_lt.mp h23_lt))
        hw_eq hΔ_pos hab hbc hΔ_lt hside
  · have h12_eq : inner ℝ P₁ w = inner ℝ P₂ w := le_antisymm h12 (not_lt.mp h12_lt)
    exact triangle_ordered_sq_bound_eq12 hw h12_eq (h12_eq ▸ h13) hw_eq hΔ_pos hab hbc hΔ_lt hside
lemma triangle_example_width_limit {A B C u_hat v_hat : EuclideanSpace ℝ (Fin 2)}
    {h_b c θ : ℝ} (hc_pos : 0 < c) (hv_eq : v_hat = c⁻¹ • (A - B))
    (hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu_orth_AC : inner ℝ (A - C) u_hat = 0) (hAC_vhat_pos : 0 < inner ℝ (A - C) v_hat)
    (hAB_uhat_pos : 0 < inner ℝ (A - B) u_hat) (hCB_uhat_pos : 0 < inner ℝ (C - B) u_hat)
    (huv_pos : 0 < inner ℝ u_hat v_hat)
    (hus_ne_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⟨v_hat, hv⟩)
    (hus_ne_neg_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ -⟨v_hat, hv⟩)
    (hθ_eq : θ = Real.arccos (inner ℝ u_hat v_hat))
    (hθ_pos : 0 < θ) (hθ_lt_pi : θ < Real.pi) (hsinθ_pos : 0 < Real.sin θ)
    (hsinθ_eq : Real.sin θ = Real.sqrt (c ^ 2 - h_b ^ 2) / c) :
    Tendsto (fun p : ℝ × ℝ ↦ deltaWidth (triangleBody A B C)
          (Metric.slerp ⟨u_hat, hu⟩ ⟨v_hat, hv⟩ p.1 : EuclideanSpace ℝ (Fin 2))
          (Metric.slerp ⟨u_hat, hu⟩ ⟨v_hat, hv⟩ p.2 : EuclideanSpace ℝ (Fin 2)))
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds (Real.sqrt (c ^ 2 - h_b ^ 2))) := by
  let us : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨u_hat, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v_hat, hv⟩
  have hcont_w : ContinuousAt (fun t : ℝ ↦ (Metric.slerp us vs t).1) 0 := by
    let g : _ × _ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ (Metric.slerp p.1 p.2.1 p.2.2).1
    let f : ℝ → _ × _ × ℝ := fun t ↦ (us, (vs, t))
    have hg : ContinuousAt g (f 0) := Metric.continuousAt_coe_slerp hus_ne_neg_vs 0
    have hf : ContinuousAt f 0 :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    change ContinuousAt (g ∘ f) 0; exact hg.comp hf
  have h_ev1 : ∀ᶠ t in nhds (0 : ℝ), 0 < inner ℝ (A - B) (Metric.slerp us vs t : _) :=
    ((continuous_const.inner continuous_id).continuousAt.comp hcont_w).tendsto.eventually
      (lt_mem_nhds (by simpa [us] using hAB_uhat_pos))
  have h_ev2 : ∀ᶠ t in nhds (0 : ℝ), 0 < inner ℝ (C - B) (Metric.slerp us vs t : _) :=
    ((continuous_const.inner continuous_id).continuousAt.comp hcont_w).tendsto.eventually
      (lt_mem_nhds (by simpa [us] using hCB_uhat_pos))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (h_ev1.and h_ev2)
  have hfg : ∀ t ∈ Ioo (0 : ℝ) (min δ₁ 1),
      dirWidth (triangleBody A B C) (Metric.slerp us vs t : _) = c * Real.cos ((1 - t) * θ) := by
    intro t ht
    set w_t : EuclideanSpace ℝ (Fin 2) := (Metric.slerp us vs t : EuclideanSpace ℝ (Fin 2))
    have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    have hdist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _)
    obtain ⟨hAB_t, hCB_t⟩ := hball₁ hdist
    have hAC_t : 0 < inner ℝ (A - C) w_t := by
      dsimp [w_t]
      rw [Metric.coe_slerp_of_ne_of_ne_neg hus_ne_vs hus_ne_neg_vs t,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
      change _ * inner ℝ (A - C) u_hat + _ * inner ℝ (A - C) v_hat > 0
      rw [hu_orth_AC, mul_zero, zero_add, ← hθ_eq]
      exact mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos ht.1 hθ_pos) (by nlinarith [ht.1, ht1, hθ_pos, hθ_lt_pi])) hsinθ_pos) hAC_vhat_pos
    have hABC : inner ℝ B w_t ≤ inner ℝ C w_t ∧ inner ℝ C w_t ≤ inner ℝ A w_t := by
      rw [inner_sub_left] at hCB_t hAC_t; exact ⟨by linarith, by linarith⟩
    rw [triangleBody_dirWidth, abs_of_pos hAB_t]
    have hle1 : |inner ℝ (B - C) w_t| ≤ inner ℝ (A - B) w_t := by
      rw [inner_sub_left, abs_of_nonpos (by linarith), inner_sub_left]; linarith
    have hle2 : |inner ℝ (A - C) w_t| ≤ inner ℝ (A - B) w_t := by
      rw [abs_of_pos hAC_t, inner_sub_left, inner_sub_left]; linarith
    rw [max_eq_left (max_le hle1 hle2)]
    have hAB_c : A - B = c • v_hat := by rw [hv_eq, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    rw [hAB_c, real_inner_smul_left, real_inner_comm]
    dsimp [w_t]; rw [Metric.inner_slerp_right hus_ne_neg_vs t, ← hθ_eq]
  let g : ℝ → ℝ := fun t ↦ c * Real.cos ((1 - t) * θ)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (c * θ * Real.sin ((1 - t) * θ)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * θ) (-θ) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ
    simpa [g, mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_cos ((1 - t) * θ)).comp t h1).const_mul c
  have hderiv_eq : deriv g = fun t ↦ c * θ * Real.sin ((1 - t) * θ) :=
    funext fun t ↦ (hg_deriv t).deriv
  have hL : |deriv g 0| / Real.arccos (inner ℝ (us : EuclideanSpace ℝ (Fin 2))
      (vs : EuclideanSpace ℝ (Fin 2))) = Real.sqrt (c ^ 2 - h_b ^ 2) := by
    rw [hderiv_eq]; simp only [sub_zero, one_mul]
    rw [abs_of_pos (mul_pos (mul_pos hc_pos hθ_pos) hsinθ_pos), hsinθ_eq]
    change (c * θ * (Real.sqrt (c ^ 2 - h_b ^ 2) / c)) / Real.arccos (inner ℝ u_hat v_hat) =
      Real.sqrt (c ^ 2 - h_b ^ 2)
    rw [← hθ_eq]; field_simp [hc_pos.ne', hθ_pos.ne']
  simpa [deltaWidth_def] using tendsto_slerp_diffQuot_zero_eventually huv_pos.le
    (u := us) (v := vs) (lt_min hδ₁ zero_lt_one) hfg
    (fun t _ ↦ by rw [hderiv_eq]; exact hg_deriv t)
    (by rw [hderiv_eq]; fun_prop) hL
private lemma eq_inner_rot90_smul {u x : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hx : inner ℝ x u = 0) :
    x = inner ℝ x (rot90 u) • rot90 u := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hu, one_pow]
    rw [← real_inner_self_eq_norm_sq, fin_two_inner] at h1; linear_combination h1
  rw [fin_two_inner] at hx
  ext i; fin_cases i
  · simp [fin_two_inner, rot90]; linear_combination -x.ofLp 0 * hu2 + u.ofLp 0 * hx
  · simp [fin_two_inner, rot90]; linear_combination -x.ofLp 1 * hu2 + u.ofLp 1 * hx
private lemma triangle_diam_slerp_eq {A B C u_hat v_hat : EuclideanSpace ℝ (Fin 2)}
    (hAff : AffineIndependent ℝ ![A, B, C])
    {a b c h_b θ t : ℝ} (ha_eq : a = ‖B - C‖) (hb_eq : b = ‖A - C‖) (hc_eq : c = ‖A - B‖)
    (hb_pos : 0 < b) (hc_pos : 0 < c) (hhb_pos : 0 < h_b) (hv_eq : v_hat = c⁻¹ • (A - B))
    (hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu_orth_AC : inner ℝ (A - C) u_hat = 0) (hAC_vhat_pos : 0 < inner ℝ (A - C) v_hat)
    (hAB_uhat : inner ℝ (A - B) u_hat = h_b) (huv_inner_eq : inner ℝ u_hat v_hat = h_b / c)
    (hus_ne_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⟨v_hat, hv⟩)
    (hus_ne_neg_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ -⟨v_hat, hv⟩)
    (hθ_eq : θ = Real.arccos (inner ℝ u_hat v_hat))
    (hθ_pos : 0 < θ) (hθ_lt_pi2 : θ < Real.pi / 2) (hsinθ_pos : 0 < Real.sin θ)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hcoeff_lt_b : c - (h_b / Real.cos ((1 - t) * θ)) * (Real.sin ((1 - t) * θ) / Real.sin θ) < b) :
    dirDiam (triangleBody A B C)
      (Metric.slerp ⟨v_hat, hv⟩ ⟨u_hat, hu⟩ t : EuclideanSpace ℝ (Fin 2)) =
      h_b / Real.cos ((1 - t) * θ) := by
  let K := triangleBody A B C
  let us : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨u_hat, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v_hat, hv⟩
  have hvs_ne_neg_us : vs ≠ -us := fun h ↦
    hus_ne_neg_vs (by have h' := congrArg Neg.neg h; simpa [us, vs] using h'.symm)
  have hθ_lt_pi : θ < Real.pi := hθ_lt_pi2.trans (by linarith only [Real.pi_pos])
  set w_t : EuclideanSpace ℝ (Fin 2) := (Metric.slerp vs us t : EuclideanSpace ℝ (Fin 2))
  have hsym : w_t = (Metric.slerp us vs (1 - t) : EuclideanSpace ℝ (Fin 2)) :=
    congrArg Subtype.val (Metric.slerp_symm hus_ne_neg_vs t).symm
  have hw_t_decomp : w_t = (Real.sin (t * θ) / Real.sin θ) • u_hat +
      (Real.sin ((1 - t) * θ) / Real.sin θ) • v_hat := by
    rw [hsym, Metric.coe_slerp_of_ne_of_ne_neg hus_ne_vs hus_ne_neg_vs (1 - t), ← hθ_eq]
    simp [sub_sub_cancel]
  have hAC_t : 0 < inner ℝ (A - C) w_t := by
    rw [hw_t_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hu_orth_AC, mul_zero, zero_add]
    have h2_pos : 0 < Real.sin ((1 - t) * θ) / Real.sin θ :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr ht1) hθ_pos)
        (by nlinarith [ht0, ht1, hθ_pos, hθ_lt_pi])) hsinθ_pos
    exact mul_pos h2_pos hAC_vhat_pos
  have hcos_t_eq : inner ℝ w_t u_hat = Real.cos ((1 - t) * θ) := by
    dsimp [w_t]; rw [Metric.inner_slerp_right hvs_ne_neg_us t]
    change Real.cos ((1 - t) * Real.arccos (inner ℝ v_hat u_hat)) = _
    rw [real_inner_comm, ← hθ_eq]
  have hcos_t_pos : 0 < Real.cos ((1 - t) * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht0, ht1, hθ_pos],
      by nlinarith [ht0, ht1, hθ_pos, hθ_lt_pi2]⟩
  set d_val : ℝ := h_b / Real.cos ((1 - t) * θ)
  have hd_val_pos : 0 < d_val := div_pos hhb_pos hcos_t_pos
  have hw_t_ne : w_t ≠ 0 := fun h0 ↦ by have := (Metric.slerp vs us t).2; simp [w_t, h0] at this
  refine le_antisymm ?_ ?_
  · rw [dirDiam_def]
    refine csSup_le ⟨0, le_rfl, A,
      (mem_triangleBody_iff A B C A).mpr (subset_convexHull ℝ _ (by simp)),
      (mem_triangleBody_iff A B C _).mpr (by simpa using subset_convexHull ℝ _ (by simp))⟩ ?_
    rintro s ⟨hs0, x, hx, hxs⟩
    have hAC_eq : inner ℝ C u_hat = inner ℝ A u_hat := by
      have := hu_orth_AC; rw [inner_sub_left] at this; linarith only [this]
    have hBA_lt : inner ℝ B u_hat < inner ℝ A u_hat := by
      rw [inner_sub_left] at hAB_uhat; linarith only [hAB_uhat, hhb_pos]
    have hx_ge_B : inner ℝ B u_hat ≤ inner ℝ x u_hat := by
      have h1 := K.inner_le_innerSupportFun (-u_hat) hx
      rw [triangleBody_innerSupportFun] at h1; simp only [inner_neg_right] at h1
      rw [hAC_eq, max_eq_left (a := -inner ℝ B u_hat) (b := -inner ℝ A u_hat)
        (by linarith only [hBA_lt]), max_eq_right (by linarith only [hBA_lt])] at h1
      linarith only [h1]
    have hxs_le_A : inner ℝ (x + s • w_t) u_hat ≤ inner ℝ A u_hat := by
      have h1 := K.inner_le_innerSupportFun u_hat hxs
      rw [triangleBody_innerSupportFun] at h1
      rwa [hAC_eq, max_eq_right hBA_lt.le, max_self] at h1
    rw [inner_add_left, real_inner_smul_left, hcos_t_eq] at hxs_le_A
    have hAB_u := hAB_uhat; rw [inner_sub_left] at hAB_u
    rw [le_div_iff₀ hcos_t_pos]; linarith only [hx_ge_B, hxs_le_A, hAB_u]
  · let Q : EuclideanSpace ℝ (Fin 2) := B + d_val • w_t
    have hQ_orth : inner ℝ (Q - A) u_hat = 0 := by
      have h1 : B + d_val • w_t - A = d_val • w_t - (A - B) := by abel
      dsimp [Q]; rw [h1, inner_sub_left, real_inner_smul_left, hcos_t_eq]
      dsimp [d_val]; rw [div_mul_cancel₀ _ hcos_t_pos.ne', hAB_uhat, sub_self]
    have hAB_c : A - B = c • v_hat := by
      rw [hv_eq, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    set α : ℝ := Real.sin (t * θ) / Real.sin θ
    set β : ℝ := Real.sin ((1 - t) * θ) / Real.sin θ
    have hα_pos : 0 < α := div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hθ_pos)
      (by nlinarith [ht0, ht1, hθ_pos, hθ_lt_pi])) hsinθ_pos
    have hQA_uv : Q - A = (d_val * α) • u_hat + (d_val * β - c) • v_hat := by
      calc Q - A = d_val • w_t - (A - B) := by dsimp [Q]; abel
        _ = d_val • (α • u_hat + β • v_hat) - c • v_hat := by rw [hw_t_decomp, hAB_c]
        _ = (d_val * α) • u_hat + (d_val * β - c) • v_hat := by module
    have hcoeff_neg : d_val * β - c < 0 := by
      have h0 := hQ_orth
      rw [hQA_uv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hu, one_pow, mul_one,
        real_inner_comm, huv_inner_eq] at h0
      have h1 : 0 < d_val * α := mul_pos hd_val_pos hα_pos
      have h2 : 0 < h_b / c := div_pos hhb_pos hc_pos; nlinarith
    have hQ_on_AC : ∃ lam : ℝ, Q = (1 - lam) • C + lam • A ∧ lam ≤ 1 := by
      have hAC_ne : A - C ≠ 0 := sub_ne_zero.mpr (hAff.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      have hQA_rot_vec : Q - A = inner ℝ (Q - A) (rot90 u_hat) • rot90 u_hat :=
        eq_inner_rot90_smul hu hQ_orth
      have hAC_rot_vec : A - C = inner ℝ (A - C) (rot90 u_hat) • rot90 u_hat :=
        eq_inner_rot90_smul hu hu_orth_AC
      have hAC_r_ne : inner ℝ (A - C) (rot90 u_hat) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hAC_rot_vec; exact hAC_ne hAC_rot_vec
      let mu : ℝ := inner ℝ (Q - A) (rot90 u_hat) / inner ℝ (A - C) (rot90 u_hat)
      have hQA_eq : Q - A = mu • (A - C) := by
        conv_lhs => rw [hQA_rot_vec]
        conv_rhs => rw [hAC_rot_vec]
        dsimp [mu]; rw [smul_smul, div_mul_cancel₀ _ hAC_r_ne]
      have hmu_le0 : mu ≤ 0 := by
        have hrot_u : inner ℝ u_hat (rot90 u_hat) = 0 := inner_rot90_self u_hat
        have hQA_rot : mu * inner ℝ (A - C) (rot90 u_hat) * c =
            (d_val * β - c) * inner ℝ (A - B) (rot90 u_hat) := by
          have h1 : inner ℝ (Q - A) (rot90 u_hat) =
              (d_val * β - c) * inner ℝ v_hat (rot90 u_hat) := by
            rw [hQA_uv, inner_add_left, real_inner_smul_left, hrot_u, mul_zero, zero_add,
              real_inner_smul_left]
          have h2 : inner ℝ (Q - A) (rot90 u_hat) = mu * inner ℝ (A - C) (rot90 u_hat) := by
            rw [hQA_eq, real_inner_smul_left]
          have h3 : inner ℝ (A - B) (rot90 u_hat) = c * inner ℝ v_hat (rot90 u_hat) := by
            rw [hAB_c, real_inner_smul_left]
          linear_combination c * (h1 - h2) - (d_val * β - c) * h3
        have hcross : 2 * inner ℝ (A - C) (rot90 u_hat) *
            inner ℝ (A - B) (rot90 u_hat) = b ^ 2 + c ^ 2 - a ^ 2 := by
          have hu_sq : u_hat 0 ^ 2 + u_hat 1 ^ 2 = 1 := by
            have h2 : ‖u_hat‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hu, one_pow]
            rwa [fin_two_norm_sq] at h2
          have horth0 := hu_orth_AC; rw [fin_two_inner] at horth0
          simp only [PiLp.sub_apply] at horth0
          have hBC : B - C = (A - C) - (A - B) := by abel
          rw [fin_two_inner, fin_two_inner, ha_eq, hb_eq, hc_eq, hBC,
            fin_two_norm_sq, fin_two_norm_sq, fin_two_norm_sq]
          simp only [PiLp.sub_apply, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination (2 * ((A.ofLp 0 - C.ofLp 0) * (A.ofLp 0 - B.ofLp 0) +
              (A.ofLp 1 - C.ofLp 1) * (A.ofLp 1 - B.ofLp 1))) * hu_sq -
            (2 * ((A.ofLp 0 - B.ofLp 0) * u_hat.ofLp 0 +
              (A.ofLp 1 - B.ofLp 1) * u_hat.ofLp 1)) * horth0
        have hprod_pos : 0 < b ^ 2 + c ^ 2 - a ^ 2 := by
          have hpyth : a ^ 2 = b ^ 2 + c ^ 2 - 2 * inner ℝ (A - C) (A - B) := by
            have hBC_eq : B - C = (A - C) - (A - B) := by abel
            rw [ha_eq, hb_eq, hc_eq, hBC_eq, norm_sub_sq_real, real_inner_comm]; ring
          have hdot : 0 < inner ℝ (A - C) (A - B) := by
            rw [hAB_c, real_inner_smul_right]; exact mul_pos hc_pos hAC_vhat_pos
          linarith only [hpyth, hdot]
        have hden_pos : 0 < 2 * c * (inner ℝ (A - C) (rot90 u_hat)) ^ 2 :=
          mul_pos (mul_pos two_pos hc_pos) (sq_pos_of_ne_zero hAC_r_ne)
        have hmul_neg : mu * (2 * c * (inner ℝ (A - C) (rot90 u_hat)) ^ 2) < 0 := by
          rw [show mu * (2 * c * (inner ℝ (A - C) (rot90 u_hat)) ^ 2) =
              (d_val * β - c) * (2 * inner ℝ (A - C) (rot90 u_hat) *
                inner ℝ (A - B) (rot90 u_hat)) by
              linear_combination (2 * inner ℝ (A - C) (rot90 u_hat)) * hQA_rot, hcross]
          exact mul_neg_of_neg_of_pos hcoeff_neg hprod_pos
        exact ((mul_neg_iff.mp hmul_neg).resolve_left
          (fun h ↦ not_lt.mpr hden_pos.le h.2)).1.le
      refine ⟨1 + mu, ?_, by linarith only [hmu_le0]⟩
      calc Q = A + (Q - A) := by abel
        _ = A + mu • (A - C) := by rw [hQA_eq]
        _ = (1 - (1 + mu)) • C + (1 + mu) • A := by module
    obtain ⟨lam, hQ_lam, hlam_le1⟩ := hQ_on_AC
    have hlam_ge0 : 0 ≤ lam := by
      have h1 := congrArg (fun z ↦ inner ℝ (z - C) (A - C)) hQ_lam
      rw [show ((1 - lam) • C + lam • A) - C = lam • (A - C) by module,
        real_inner_smul_left, real_inner_self_eq_norm_sq, ← hb_eq] at h1
      have hQC_AC : inner ℝ (Q - C) (A - C) =
          b ^ 2 - ((c - d_val * β) / c) * inner ℝ (A - B) (A - C) := by
        rw [show Q - C = (Q - A) + (A - C) by abel, inner_add_left, hQA_uv, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_comm (A - C) u_hat,
          hu_orth_AC, mul_zero, zero_add, real_inner_self_eq_norm_sq, ← hb_eq,
          hv_eq, real_inner_smul_left]
        ring
      have hcs : inner ℝ (A - B) (A - C) ≤ c * b :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [← hc_eq, ← hb_eq]))
      have hrem_lt : ((c - d_val * β) / c) * inner ℝ (A - B) (A - C) < b ^ 2 := by
        calc ((c - d_val * β) / c) * inner ℝ (A - B) (A - C)
            ≤ ((c - d_val * β) / c) * (c * b) :=
              mul_le_mul_of_nonneg_left hcs (div_nonneg (by linarith only [hcoeff_neg]) hc_pos.le)
          _ = (c - d_val * β) * b := by field_simp [hc_pos.ne']
          _ < b * b := mul_lt_mul_of_pos_right (by simpa [d_val, β] using hcoeff_lt_b) hb_pos
          _ = b ^ 2 := (sq b).symm
      have hQC_pos : 0 < lam * b ^ 2 := by rw [← h1, hQC_AC]; linarith only [hrem_lt]
      exact (pos_of_mul_pos_left hQC_pos (sq_pos_of_pos hb_pos).le).le
    have hQ_mem : Q ∈ K := by
      rw [mem_triangleBody_iff, hQ_lam]
      exact (convex_convexHull ℝ ({A, B, C} : Set _))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (sub_nonneg.mpr hlam_le1) hlam_ge0 (sub_add_cancel 1 lam)
    exact le_dirDiam_of_mem hw_t_ne hd_val_pos.le
      ((mem_triangleBody_iff A B C B).mpr (subset_convexHull ℝ _ (by simp))) hQ_mem
lemma triangle_example_diam_limit {A B C u_hat v_hat : EuclideanSpace ℝ (Fin 2)}
    (hAff : AffineIndependent ℝ ![A, B, C])
    {a b c h_b θ : ℝ} (ha_eq : a = ‖B - C‖) (hb_eq : b = ‖A - C‖) (hc_eq : c = ‖A - B‖)
    (hb_pos : 0 < b) (hc_pos : 0 < c) (hhb_pos : 0 < h_b) (hv_eq : v_hat = c⁻¹ • (A - B))
    (hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu_orth_AC : inner ℝ (A - C) u_hat = 0) (hAC_vhat_pos : 0 < inner ℝ (A - C) v_hat)
    (hAB_uhat : inner ℝ (A - B) u_hat = h_b)
    (huv_inner_eq : inner ℝ u_hat v_hat = h_b / c)
    (hus_ne_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⟨v_hat, hv⟩)
    (hus_ne_neg_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ -⟨v_hat, hv⟩)
    (hθ_eq : θ = Real.arccos (inner ℝ u_hat v_hat))
    (hθ_pos : 0 < θ) (hθ_lt_pi : θ < Real.pi) (hsinθ_pos : 0 < Real.sin θ)
    (hcosθ : Real.cos θ = h_b / c)
    (hsinθ_eq : Real.sin θ = Real.sqrt (c ^ 2 - h_b ^ 2) / c) :
    Tendsto (fun p : ℝ × ℝ ↦ deltaDiam (triangleBody A B C)
          (Metric.slerp ⟨v_hat, hv⟩ ⟨u_hat, hu⟩ p.1 : EuclideanSpace ℝ (Fin 2))
          (Metric.slerp ⟨v_hat, hv⟩ ⟨u_hat, hu⟩ p.2 : EuclideanSpace ℝ (Fin 2)))
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds ((c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2))) := by
  let us : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨u_hat, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v_hat, hv⟩
  have hvu_nn : 0 ≤ inner ℝ (vs : EuclideanSpace ℝ (Fin 2)) (us : EuclideanSpace ℝ (Fin 2)) := by
    rw [real_inner_comm]; change 0 ≤ inner ℝ u_hat v_hat; rw [huv_inner_eq]
    exact div_nonneg hhb_pos.le hc_pos.le
  have hvs_ne_neg_us : vs ≠ -us := fun h ↦
    hus_ne_neg_vs (by have h' := congrArg Neg.neg h; simpa [us, vs] using h'.symm)
  have hθ_lt_pi2 : θ < Real.pi / 2 := by
    by_contra hpi2; push Not at hpi2
    have hle0 := Real.cos_nonpos_of_pi_div_two_le_of_le hpi2
      (by linarith only [hθ_lt_pi, Real.pi_pos])
    have hpos := div_pos hhb_pos hc_pos; linarith only [hle0, hcosθ, hpos]
  have hcos0 : Real.cos θ ≠ 0 := by
    have hpos := div_pos hhb_pos hc_pos; linarith only [hcosθ, hpos]
  have h_ev2 : ∀ᶠ t in nhds (0 : ℝ),
      c - (h_b / Real.cos ((1 - t) * θ)) * (Real.sin ((1 - t) * θ) / Real.sin θ) < b := by
    have hcont_f : ContinuousAt (fun t : ℝ ↦
        c - (h_b / Real.cos ((1 - t) * θ)) * (Real.sin ((1 - t) * θ) / Real.sin θ)) 0 := by
      refine ContinuousAt.sub continuousAt_const (ContinuousAt.mul ?_ ?_)
      · exact ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using hcos0)
      · fun_prop
    refine hcont_f.tendsto.eventually (Iio_mem_nhds ?_)
    simp only [sub_zero, one_mul, div_self hsinθ_pos.ne', mul_one, hcosθ]
    have h1 : h_b / (h_b / c) = c := by field_simp [hhb_pos.ne', hc_pos.ne']
    linarith only [h1, hb_pos]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp h_ev2
  have hfg : ∀ t ∈ Ioo (0 : ℝ) (min δ₁ 1),
      dirDiam (triangleBody A B C) (Metric.slerp vs us t : EuclideanSpace ℝ (Fin 2)) =
        h_b / Real.cos ((1 - t) * θ) := fun t ht ↦
    triangle_diam_slerp_eq hAff ha_eq hb_eq hc_eq hb_pos hc_pos hhb_pos hv_eq hu hv
      hu_orth_AC hAC_vhat_pos hAB_uhat huv_inner_eq hus_ne_vs hus_ne_neg_vs hθ_eq
      hθ_pos hθ_lt_pi2 hsinθ_pos ht.1 (ht.2.trans_le (min_le_right _ _))
      (hball₁ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _)))
  let g : ℝ → ℝ := fun t ↦ h_b / Real.cos ((1 - t) * θ)
  set δ₀ : ℝ := min (1 / 2 : ℝ) ((Real.pi / 2 - θ) / θ)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos (sub_pos.mpr hθ_lt_pi2) hθ_pos)
  have hcos_ne : ∀ t ∈ Ioo (-δ₀) δ₀, Real.cos ((1 - t) * θ) ≠ 0 := by
    intro t ht
    have ht_hi : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_neg_hi : -((Real.pi / 2 - θ) / θ) < t :=
      lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1
    have hlow : -(Real.pi / 2) < (1 - t) * θ :=
      lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) (mul_pos (by linarith only [ht_hi]) hθ_pos)
    have hupper : (1 - t) * θ < Real.pi / 2 := by
      have h2 := (lt_div_iff₀ hθ_pos).mp
        (show -t < (Real.pi / 2 - θ) / θ by linarith only [ht_neg_hi])
      have h3 : (1 - t) * θ = θ + (-t) * θ := by ring
      linarith only [h2, h3]
    exact (Real.cos_pos_of_mem_Ioo ⟨hlow, hupper⟩).ne'
  have hg_deriv : ∀ t ∈ Ioo (-δ₀) δ₀, HasDerivAt g
      (-(h_b * θ * Real.sin ((1 - t) * θ) / (Real.cos ((1 - t) * θ)) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * θ) (-θ) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ
    have h2 := (Real.hasDerivAt_cos ((1 - t) * θ)).comp t h1
    have h3 := (hasDerivAt_const t h_b).div h2 (hcos_ne t ht)
    dsimp [g]; convert h3 using 1
    · funext s; simp only [Pi.div_apply, Function.comp_apply]
    · simp only [Function.comp_apply]; ring
  have hderiv_eq : ∀ t ∈ Ioo (-δ₀) δ₀,
      deriv g t = -(h_b * θ * Real.sin ((1 - t) * θ) / (Real.cos ((1 - t) * θ)) ^ 2) :=
    fun t ht ↦ (hg_deriv t ht).deriv
  have hderiv_cont : ContinuousAt (deriv g) 0 := by
    have h_eq : deriv g =ᶠ[nhds 0]
        fun t ↦ -(h_b * θ * Real.sin ((1 - t) * θ) / (Real.cos ((1 - t) * θ)) ^ 2) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ₀_pos) hδ₀_pos) hderiv_eq
    rw [continuousAt_congr h_eq]
    refine ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    simpa using pow_ne_zero 2 (hcos_ne 0 ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩)
  have hL : |deriv g 0| / Real.arccos (inner ℝ (vs : EuclideanSpace ℝ (Fin 2))
      (us : EuclideanSpace ℝ (Fin 2))) = (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2) := by
    rw [hderiv_eq 0 ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩]; simp only [sub_zero, one_mul, abs_neg]
    have hnum_pos : 0 < h_b * θ * Real.sin θ / (Real.cos θ) ^ 2 :=
      div_pos (mul_pos (mul_pos hhb_pos hθ_pos) hsinθ_pos) (sq_pos_of_ne_zero hcos0)
    rw [abs_of_pos hnum_pos, hsinθ_eq, hcosθ, real_inner_comm]
    change (h_b * θ * (Real.sqrt (c ^ 2 - h_b ^ 2) / c) / (h_b / c) ^ 2) /
      Real.arccos (inner ℝ u_hat v_hat) = (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2)
    rw [← hθ_eq]; field_simp [hhb_pos.ne', hc_pos.ne', hθ_pos.ne']
  simpa [deltaDiam_def] using tendsto_slerp_diffQuot_zero_eventually hvu_nn
    (u := vs) (v := us) (lt_min (lt_min hδ₁ hδ₀_pos) zero_lt_one)
    (fun t ht ↦ hfg t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_min_right 1 (min_le_left _ _))⟩)
    (fun t ht ↦ by
      have hle : min (min δ₁ δ₀) 1 ≤ δ₀ :=
        le_trans (min_le_min_right 1 (min_le_right _ _)) (min_le_left _ _)
      have ht' : t ∈ Ioo (-δ₀) δ₀ := ⟨lt_of_le_of_lt (neg_le_neg hle) ht.1, lt_of_lt_of_le ht.2 hle⟩
      rw [hderiv_eq t ht']; exact hg_deriv t ht')
    hderiv_cont hL
end TriangleExample
end Papers.arxiv_2406_12537
