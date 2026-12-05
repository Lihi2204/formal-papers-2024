module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Simple Polylines, Parallel Offset Tubes, and Circle-Chord Geometry

Elementary 2D Euclidean geometry in `ℂ` supporting Lemma 2.7 (`ProperPathSet.lean`) of
`arXiv:2403.04905`:

- `dot2`, `cross2`, `rot90`, `seg`, `segSet`, `openSegSet`, `segPath`;
- `IsSimplePolyline`, piecewise-linear paths `polyPath`, and `exists_simple_polyline_approx`
  (every continuous path in an open set `U ⊆ ℂ` with distinct endpoints is approximated inside `U`
  by a simple polyline without 180° foldbacks);
- radial clipping to spheres and prepending/appending radial stubs (`SimpleRadialPolyline`);
- exact bisector parallel offset lanes (`offsetLane`) with exact endpoints on the vertex circles
  `Metric.sphere z_u r` and `Metric.sphere z_v r`, pairwise disjointness across distinct lanes,
  and strict exterior containment outside `closedBall z_u r ∪ closedBall z_v r`;
- circle-chord algebra (`chord_norm_sq_sub`, `chord_not_collinear`,
  `openSeg_inter_iff_cross2`, `quad_swap_crossing_le`, and `line_inter_sphere_finite`).
-/

open scoped unitInterval

namespace Papers.arxiv_2403_04905

public section

namespace PolylineTubes

/-! ### 1. 2D Complex-Plane Primitives -/

/-- Real 2D dot product on `ℂ`. -/
@[expose] def dot2 (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- Real 2D cross product (signed parallelogram area) on `ℂ`. -/
@[expose] def cross2 (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- Counterclockwise 90° rotation in `ℂ`. -/
@[expose] def rot90 (a : ℂ) : ℂ := ⟨-a.im, a.re⟩

/-- Affine parameterization of the straight segment from `p` to `q`. -/
@[expose] noncomputable def seg (p q : ℂ) (t : ℝ) : ℂ := (1 - t) • p + t • q

/-- Closed straight line segment from `p` to `q`. -/
@[expose] noncomputable def segSet (p q : ℂ) : Set ℂ := seg p q '' Set.Icc (0 : ℝ) 1

/-- Open straight line segment from `p` to `q`. -/
@[expose] noncomputable def openSegSet (p q : ℂ) : Set ℂ := seg p q '' Set.Ioo (0 : ℝ) 1

/-- Straight line segment as a `_root_.Path p q`. -/
noncomputable def segPath (p q : ℂ) : _root_.Path p q where
  toFun t := seg p q (t : ℝ)
  continuous_toFun := by
    unfold seg
    fun_prop
  source' := by simp [seg]
  target' := by simp [seg]

lemma seg_eq_add_smul (p q : ℂ) (t : ℝ) : seg p q t = p + t • (q - p) := by
  apply Complex.ext <;> simp [seg] <;> ring

lemma seg_zero (p q : ℂ) : seg p q 0 = p := by simp [seg]

lemma seg_one (p q : ℂ) : seg p q 1 = q := by simp [seg]

lemma seg_symm (p q : ℂ) (t : ℝ) : seg p q (1 - t) = seg q p t := by
  apply Complex.ext <;> simp [seg] <;> ring

lemma segSet_symm (p q : ℂ) : segSet p q = segSet q p := by
  ext x; simp only [segSet, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨t, h, e⟩ ↦ ⟨1 - t, ⟨by linarith [h.2], by linarith [h.1]⟩, by rw [seg_symm, e]⟩,
    fun ⟨t, h, e⟩ ↦ ⟨1 - t, ⟨by linarith [h.2], by linarith [h.1]⟩, by rw [seg_symm, e]⟩⟩

lemma openSegSet_symm (p q : ℂ) : openSegSet p q = openSegSet q p := by
  ext x; simp only [openSegSet, Set.mem_image, Set.mem_Ioo]
  exact ⟨fun ⟨t, h, e⟩ ↦ ⟨1 - t, ⟨by linarith [h.2], by linarith [h.1]⟩, by rw [seg_symm, e]⟩,
    fun ⟨t, h, e⟩ ↦ ⟨1 - t, ⟨by linarith [h.2], by linarith [h.1]⟩, by rw [seg_symm, e]⟩⟩

lemma segPath_range (p q : ℂ) : Set.range (segPath p q) = segSet p q := by
  ext x; simp only [Set.mem_range, segSet, Set.mem_image, Set.mem_Icc, segPath, Path.coe_mk_mk]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩

lemma segPath_image_Ioo (p q : ℂ) : segPath p q '' Set.Ioo (0 : I) 1 = openSegSet p q := by
  ext x; simp only [Set.mem_image, Set.mem_Ioo, openSegSet, segPath, Path.coe_mk_mk]
  exact ⟨fun ⟨t, h, e⟩ ↦ ⟨t.1, h, e⟩, fun ⟨t, h, e⟩ ↦ ⟨⟨t, le_of_lt h.1, le_of_lt h.2⟩, h, e⟩⟩

lemma segPath_injective {p q : ℂ} (hpq : p ≠ q) : Function.Injective (segPath p q) := by
  intro s t hst
  apply Subtype.ext
  have h1 : (s : ℝ) • (q - p) = (t : ℝ) • (q - p) :=
    add_left_cancel (by simpa only [segPath, Path.coe_mk_mk, seg_eq_add_smul] using hst)
  have hsub : ((s : ℝ) - (t : ℝ)) • (q - p) = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp hsub with hst0 | hqp
  · linarith
  · exact (hpq (sub_eq_zero.mp hqp).symm).elim

lemma isCompact_segSet (p q : ℂ) : IsCompact (segSet p q) :=
  isCompact_Icc.image (by unfold seg; fun_prop)

lemma dot2_comm (a b : ℂ) : dot2 a b = dot2 b a := by unfold dot2; ring

lemma dot2_add_left (a b c : ℂ) : dot2 (a + b) c = dot2 a c + dot2 b c := by simp [dot2]; ring

lemma dot2_add_right (a b c : ℂ) : dot2 a (b + c) = dot2 a b + dot2 a c := by simp [dot2]; ring

lemma dot2_sub_left (a b c : ℂ) : dot2 (a - b) c = dot2 a c - dot2 b c := by simp [dot2]; ring

lemma dot2_sub_right (a b c : ℂ) : dot2 a (b - c) = dot2 a b - dot2 a c := by simp [dot2]; ring

lemma dot2_smul_left (t : ℝ) (a b : ℂ) : dot2 (t • a) b = t * dot2 a b := by simp [dot2]; ring

lemma dot2_smul_right (t : ℝ) (a b : ℂ) : dot2 a (t • b) = t * dot2 a b := by simp [dot2]; ring

lemma dot2_neg_left (a b : ℂ) : dot2 (-a) b = -dot2 a b := by simp [dot2]; ring

lemma dot2_neg_right (a b : ℂ) : dot2 a (-b) = -dot2 a b := by simp [dot2]; ring

lemma dot2_self (a : ℂ) : dot2 a a = ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; unfold dot2; ring

lemma dot2_rot90_self (a : ℂ) : dot2 (rot90 a) a = 0 := by simp [dot2, rot90]; ring

lemma dot2_self_rot90 (a : ℂ) : dot2 a (rot90 a) = 0 := by simp [dot2, rot90]; ring

lemma dot2_rot90_rot90 (a b : ℂ) : dot2 (rot90 a) (rot90 b) = dot2 a b := by
  simp [dot2, rot90]; ring

lemma dot2_rot90_eq_cross2 (a b : ℂ) : dot2 (rot90 a) b = cross2 a b := by
  simp [dot2, cross2, rot90]; ring

lemma cross2_antisymm (a b : ℂ) : cross2 a b = -cross2 b a := by unfold cross2; ring

lemma cross2_self (a : ℂ) : cross2 a a = 0 := by unfold cross2; ring

lemma cross2_add_left (a b c : ℂ) : cross2 (a + b) c = cross2 a c + cross2 b c := by
  simp [cross2]; ring

lemma cross2_add_right (a b c : ℂ) : cross2 a (b + c) = cross2 a b + cross2 a c := by
  simp [cross2]; ring

lemma cross2_sub_left (a b c : ℂ) : cross2 (a - b) c = cross2 a c - cross2 b c := by
  simp [cross2]; ring

lemma cross2_sub_right (a b c : ℂ) : cross2 a (b - c) = cross2 a b - cross2 a c := by
  simp [cross2]; ring

lemma cross2_smul_left (t : ℝ) (a b : ℂ) : cross2 (t • a) b = t * cross2 a b := by
  simp [cross2]; ring

lemma cross2_smul_right (t : ℝ) (a b : ℂ) : cross2 a (t • b) = t * cross2 a b := by
  simp [cross2]; ring

/-- 2D Cramer / Grassmann identity: `cross2 a b • c = cross2 c b • a + cross2 a c • b`. -/
lemma cross2_smul_eq (a b c : ℂ) :
    cross2 a b • c = cross2 c b • a + cross2 a c • b := by
  apply Complex.ext <;> simp [cross2] <;> ring

lemma norm_rot90 (a : ℂ) : ‖rot90 a‖ = ‖a‖ := by
  have h : ‖rot90 a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← dot2_self, ← dot2_self, dot2_rot90_rot90]
  nlinarith [norm_nonneg (rot90 a), norm_nonneg a]

lemma norm_sq_add_dot2 (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * dot2 a b + ‖b‖ ^ 2 := by
  rw [← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right, dot2_self, dot2_self,
    dot2_comm b a]; ring

lemma norm_sq_sub_dot2 (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * dot2 a b + ‖b‖ ^ 2 := by
  rw [sub_eq_add_neg, norm_sq_add_dot2, dot2_neg_right, norm_neg]; ring

lemma norm_sq_ortho_decomp (u a : ℂ) (hu : ‖u‖ = 1) :
    ‖a‖ ^ 2 = (dot2 a u) ^ 2 + (dot2 a (rot90 u)) ^ 2 := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := dot2_self u; rw [hu] at this; unfold dot2 at this; linarith
  rw [← dot2_self]
  unfold dot2 rot90
  have hident : (a.re * u.re + a.im * u.im) ^ 2 + (a.re * (-u.im) + a.im * u.re) ^ 2 =
      (a.re * a.re + a.im * a.im) * (u.re ^ 2 + u.im ^ 2) := by ring
  rw [hident, hu2, mul_one]

lemma eq_ortho_decomp (u a : ℂ) (hu : ‖u‖ = 1) :
    a = (dot2 a u) • u + (dot2 a (rot90 u)) • rot90 u := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := dot2_self u; rw [hu] at this; unfold dot2 at this; linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, dot2, rot90]
    linear_combination -a.re * hu2
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, dot2, rot90]
    linear_combination -a.im * hu2

lemma abs_dot2_le_norm_mul (a b : ℂ) : |dot2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : (dot2 a b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, ← dot2_self a, ← dot2_self b]
    unfold dot2
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b))

lemma dot2_unit_eq_neg_one_iff {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dot2 u v = -1 ↔ v = -u := by
  constructor
  · intro h
    have h0 : ‖u + v‖ ^ 2 = 0 := by
      rw [norm_sq_add_dot2, hu, hv, h]; ring
    have hsum : u + v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u + v)])
    exact eq_neg_of_add_eq_zero_right hsum
  · rintro rfl; rw [dot2_neg_right, dot2_self, hu]; norm_num

lemma seg_mem_ball_of_endpoints {z p q : ℂ} {r t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : p ∈ Metric.ball z r) (hq : q ∈ Metric.ball z r) :
    seg p q t ∈ Metric.ball z r := by
  rw [Metric.mem_ball, dist_eq_norm] at hp hq ⊢
  have hsub : seg p q t - z = (1 - t) • (p - z) + t • (q - z) := by
    apply Complex.ext <;> simp [seg] <;> ring
  rw [hsub]
  calc ‖(1 - t) • (p - z) + t • (q - z)‖
      ≤ ‖(1 - t) • (p - z)‖ + ‖t • (q - z)‖ := norm_add_le _ _
    _ = (1 - t) * ‖p - z‖ + t * ‖q - z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < (1 - t) * r + t * r := by
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · simp [hp]
        · rcases eq_or_lt_of_le ht1 with rfl | ht1'
          · simp [hq]
          · nlinarith
    _ = r := by ring

/-- Radial segment separation identity: for `a₁, a₂` on the sphere of radius `R` around `0`
and scalars `λ₁, λ₂ ≥ 0`, `‖λ₁ a₁ - λ₂ a₂‖² = (λ₁ - λ₂)² R² + λ₁ λ₂ ‖a₁ - a₂‖²`. -/
lemma radial_sep_sq {a₁ a₂ : ℂ} {R l₁ l₂ : ℝ} (h₁ : ‖a₁‖ = R) (h₂ : ‖a₂‖ = R) :
    ‖l₁ • a₁ - l₂ • a₂‖ ^ 2 = (l₁ - l₂) ^ 2 * R ^ 2 + l₁ * l₂ * ‖a₁ - a₂‖ ^ 2 := by
  rw [norm_sq_sub_dot2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    dot2_smul_left, dot2_smul_right, norm_sq_sub_dot2, h₁, h₂, mul_pow, mul_pow,
    sq_abs, sq_abs]
  ring

/-! ### 2. Simple Polylines and Piecewise-Linear Paths -/

/-- Unit direction vector of segment `j` of polyline `L`. -/
@[expose] noncomputable def segUnit (L : List ℂ) (j : ℕ) (hj : j + 1 < L.length) : ℂ :=
  (‖L[j + 1]'hj - L[j]'(Nat.lt_of_succ_lt hj)‖)⁻¹ • (L[j + 1]'hj - L[j]'(Nat.lt_of_succ_lt hj))

lemma norm_segUnit {L : List ℂ} {j : ℕ} {hj : j + 1 < L.length}
    (hne : L[j]'(Nat.lt_of_succ_lt hj) ≠ L[j + 1]'hj) :
    ‖segUnit L j hj‖ = 1 := by
  unfold segUnit
  have hpos : 0 < ‖L[j + 1]'hj - L[j]'(Nat.lt_of_succ_lt hj)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
    inv_mul_cancel₀ (ne_of_gt hpos)]

lemma norm_smul_segUnit {L : List ℂ} {j : ℕ} {hj : j + 1 < L.length}
    (hne : L[j]'(Nat.lt_of_succ_lt hj) ≠ L[j + 1]'hj) :
    ‖L[j + 1]'hj - L[j]'(Nat.lt_of_succ_lt hj)‖ • segUnit L j hj =
      L[j + 1]'hj - L[j]'(Nat.lt_of_succ_lt hj) := by
  unfold segUnit
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)), one_smul]

/-- A list `L` of vertices in `ℂ` forms a **simple polyline** (without 180° foldbacks) when it has
at least two vertices, consecutive vertices are distinct, adjacent unit directions never satisfy
`u_j = -u_{j+1}` (equivalently `0 < 1 + dot2 u_j u_{j+1}`), and non-adjacent closed segments are
pairwise disjoint. -/
@[expose] def IsSimplePolyline (L : List ℂ) : Prop :=
  2 ≤ L.length ∧
    (∀ (j : ℕ) (hj : j + 1 < L.length), L[j]'(Nat.lt_of_succ_lt hj) ≠ L[j + 1]'hj) ∧
    (∀ (j : ℕ) (hj : j + 2 < L.length),
      0 < 1 + dot2 (segUnit L j (Nat.lt_of_succ_lt hj)) (segUnit L (j + 1) hj)) ∧
    (∀ (i j : ℕ) (hi : i + 1 < L.length) (hj : j + 1 < L.length), i + 2 ≤ j →
      Disjoint (segSet (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi))
        (segSet (L[j]'(Nat.lt_of_succ_lt hj)) (L[j + 1]'hj)))

/-- Union of all closed segments of a polyline `L`. -/
@[expose] noncomputable def polyRange (L : List ℂ) : Set ℂ :=
  ⋃ (j : Fin (L.length - 1)),
    segSet (L[j.1]'(by omega)) (L[j.1 + 1]'(by omega))

/-- Adjacent segments of a simple polyline meet ONLY at their shared vertex `L[j+1]`. -/
lemma IsSimplePolyline.adj_seg_inter {L : List ℂ} (hL : IsSimplePolyline L)
    (j : ℕ) (hj : j + 2 < L.length) {x : ℂ}
    (hx₁ : x ∈ segSet (L[j]'(by omega)) (L[j + 1]'(by omega)))
    (hx₂ : x ∈ segSet (L[j + 1]'(by omega)) (L[j + 2]'hj)) :
    x = L[j + 1]'(by omega) := by
  rcases hx₁ with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hx₂ with ⟨t, ⟨ht0, ht1⟩, hst⟩
  set p := L[j]'(by omega)
  set q := L[j + 1]'(by omega)
  set r := L[j + 2]'hj
  set u₁ := segUnit L j (Nat.lt_of_succ_lt hj)
  set u₂ := segUnit L (j + 1) hj
  have hne₁ : p ≠ q := hL.2.1 j (Nat.lt_of_succ_lt hj)
  have hne₂ : q ≠ r := hL.2.1 (j + 1) hj
  have hu₁ : ‖u₁‖ = 1 := norm_segUnit hne₁
  have hu₂ : ‖u₂‖ = 1 := norm_segUnit hne₂
  have hdot : 0 < 1 + dot2 u₁ u₂ := hL.2.2.1 j hj
  set d₁ := ‖q - p‖
  set d₂ := ‖r - q‖
  have hlen₁ : 0 < d₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hne₁.symm)
  have hlen₂ : 0 < d₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hne₂.symm)
  have hqp : q - p = d₁ • u₁ := by
    change q - p = d₁ • (d₁⁻¹ • (q - p))
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hlen₁), one_smul]
  have hrq : r - q = d₂ • u₂ := by
    change r - q = d₂ • (d₂⁻¹ • (r - q))
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hlen₂), one_smul]
  have hα : seg p q s - q = (-((1 - s) * d₁)) • u₁ := by
    have h1 : seg p q s - q = (-(1 - s)) • (q - p) := by
      apply Complex.ext <;> simp [seg] <;> ring
    rw [h1, hqp, smul_smul]; congr 1; ring
  have hβ : seg q r t - q = (t * d₂) • u₂ := by
    rw [seg_eq_add_smul, add_sub_cancel_left, hrq, smul_smul]
  have heq_vec : (-((1 - s) * d₁)) • u₁ = (t * d₂) • u₂ := by
    rw [← hα, ← hβ, hst]
  have hdot_eq := congrArg (fun z ↦ dot2 z (u₁ + u₂)) heq_vec
  have hlhs : dot2 ((-((1 - s) * d₁)) • u₁) (u₁ + u₂) =
      -((1 - s) * d₁) * (1 + dot2 u₁ u₂) := by
    rw [dot2_smul_left, dot2_add_right, dot2_self, hu₁]; ring
  have hrhs : dot2 ((t * d₂) • u₂) (u₁ + u₂) =
      (t * d₂) * (1 + dot2 u₁ u₂) := by
    rw [dot2_smul_left, dot2_add_right, dot2_self, hu₂, dot2_comm u₂ u₁]; ring
  rw [hlhs, hrhs] at hdot_eq
  have h0 : (1 - s) * d₁ + t * d₂ = 0 := by nlinarith
  have hs_eq : s = 1 := by nlinarith
  rw [hs_eq, seg_one]

private lemma path_range_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : _root_.Path a b) (q : _root_.Path b c) :
    Set.range (p.trans q) = Set.range p ∪ Set.range q := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    rw [Path.trans_apply]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
      rw [Path.trans_apply]
      simp only [show (t.1 / 2 : ℝ) ≤ 1 / 2 by linarith [t.2.2], ↓reduceDIte]
      congr 1; apply Subtype.ext; dsimp; ring
    · by_cases ht0 : t = 0
      · subst ht0
        refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
        rw [Path.trans_apply]
        simp only [show (1 / 2 : ℝ) ≤ 1 / 2 from le_refl _, ↓reduceDIte]
        have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I) = 1 :=
          Subtype.ext (by norm_num)
        rw [h1, p.target, q.source]
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
        refine ⟨⟨(1 + t.1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
        rw [Path.trans_apply]
        simp only [show ¬ ((1 + t.1) / 2 ≤ 1 / 2) by linarith, ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp; ring

/-- Helper: concatenate a list of vertices into a `_root_.Path` from `a` to `(a :: L).getLast`. -/
noncomputable def polyPathAux : ∀ (a : ℂ) (L : List ℂ),
    _root_.Path a ((a :: L).getLast (List.cons_ne_nil a L))
  | a, [] => Path.refl a
  | a, [b] => segPath a b
  | a, b :: c :: rest => (segPath a b).trans (polyPathAux b (c :: rest))

lemma polyPathAux_range : ∀ (a : ℂ) (L : List ℂ), L ≠ [] →
    Set.range (polyPathAux a L) = polyRange (a :: L)
  | a, [], h => (h rfl).elim
  | a, [b], _ => by
    ext x
    change x ∈ Set.range (segPath a b) ↔ _
    rw [segPath_range]
    simp only [polyRange, List.length_cons, List.length_nil, Set.mem_iUnion]
    constructor
    · intro hx; exact ⟨⟨0, by omega⟩, hx⟩
    · rintro ⟨⟨k, hk⟩, hx⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact hx
  | a, b :: c :: rest, _ => by
    have hrec := polyPathAux_range b (c :: rest) (List.cons_ne_nil _ _)
    change Set.range ((segPath a b).trans (polyPathAux b (c :: rest))) = _
    rw [path_range_trans, segPath_range, hrec]
    ext x
    simp only [Set.mem_union, polyRange, Set.mem_iUnion]
    constructor
    · rintro (hx | ⟨⟨k, hk⟩, hx⟩)
      · exact ⟨⟨0, by simp⟩, hx⟩
      · exact ⟨⟨k + 1, by simp at hk ⊢; omega⟩, hx⟩
    · rintro ⟨⟨k, hk⟩, hx⟩
      cases k with
      | zero => exact Or.inl hx
      | succ k' => exact Or.inr ⟨⟨k', by simp at hk ⊢; omega⟩, hx⟩

lemma polyPathAux_injective : ∀ (a : ℂ) (L : List ℂ),
    IsSimplePolyline (a :: L) → Function.Injective (polyPathAux a L)
  | a, [], h => by
    have := h.1; simp at this
  | a, [b], h => segPath_injective (h.2.1 0 (by simp))
  | a, b :: c :: rest, h => by
    have htail : IsSimplePolyline (b :: c :: rest) := by
      refine ⟨by simp, fun j hj ↦ h.2.1 (j + 1) (by simpa using hj),
        fun j hj ↦ h.2.2.1 (j + 1) (by simpa using hj),
        fun i j hi hj hij ↦ h.2.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj)
          (by omega)⟩
    have hinj₁ : Function.Injective (segPath a b) := segPath_injective (h.2.1 0 (by simp))
    have hinj₂ : Function.Injective (polyPathAux b (c :: rest)) := polyPathAux_injective b _ htail
    have hmeet : ∀ x, x ∈ Set.range (segPath a b) → x ∈ Set.range (polyPathAux b (c :: rest)) →
        x = b := by
      intro x hx₁ hx₂
      rw [segPath_range] at hx₁
      rw [polyPathAux_range b (c :: rest) (List.cons_ne_nil _ _)] at hx₂
      rcases Set.mem_iUnion.mp hx₂ with ⟨⟨k, hk⟩, hxk⟩
      cases k with
      | zero => exact h.adj_seg_inter 0 (by simp) hx₁ hxk
      | succ k' =>
        have hdisj := h.2.2.2 0 (k' + 2) (by simp) (by simp at hk ⊢; omega) (by omega)
        exact (Set.disjoint_left.mp hdisj hx₁ hxk).elim
    intro s t hst
    change ((segPath a b).trans (polyPathAux b (c :: rest))) s =
      ((segPath a b).trans (polyPathAux b (c :: rest))) t at hst
    simp only [Path.trans_apply] at hst
    split_ifs at hst with hs ht ht
    · have heq := hinj₁ hst
      apply Subtype.ext
      have := congrArg Subtype.val heq
      dsimp at this; linarith
    · have hxb : (segPath a b) ⟨2 * s, by exact ⟨by linarith [s.2.1], by linarith⟩⟩ = b :=
        hmeet _ ⟨_, rfl⟩ ⟨_, hst.symm⟩
      have hs1 : (⟨2 * s, ⟨by linarith [s.2.1], by linarith⟩⟩ : I) = 1 :=
        hinj₁ (hxb.trans (segPath a b).target.symm)
      have ht0 : (⟨2 * t - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ : I) = 0 :=
        hinj₂ (hst.symm.trans (hxb.trans (polyPathAux b (c :: rest)).source.symm))
      apply Subtype.ext
      have h1 := congrArg Subtype.val hs1
      have h2 := congrArg Subtype.val ht0
      dsimp at h1 h2; linarith
    · have hxb : (segPath a b) ⟨2 * t, by exact ⟨by linarith [t.2.1], by linarith⟩⟩ = b :=
        hmeet _ ⟨_, rfl⟩ ⟨_, hst⟩
      have ht1 : (⟨2 * t, ⟨by linarith [t.2.1], by linarith⟩⟩ : I) = 1 :=
        hinj₁ (hxb.trans (segPath a b).target.symm)
      have hs0 : (⟨2 * s - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩ : I) = 0 :=
        hinj₂ (hst.trans (hxb.trans (polyPathAux b (c :: rest)).source.symm))
      apply Subtype.ext
      have h1 := congrArg Subtype.val ht1
      have h2 := congrArg Subtype.val hs0
      dsimp at h1 h2; linarith
    · have heq := hinj₂ hst
      apply Subtype.ext
      have := congrArg Subtype.val heq
      dsimp at this; linarith

/-- Piecewise-linear path associated to a simple polyline `L`. -/
noncomputable def polyPath (L : List ℂ) (hL : 2 ≤ L.length) :
    _root_.Path (L[0]'(by omega)) (L[L.length - 1]'(by omega)) :=
  match h : L with
  | [] => by simp at hL
  | a :: rest =>
    (polyPathAux a rest).cast rfl (by
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
      rw [List.getLast_eq_getElem])

lemma polyPath_range (L : List ℂ) (hL : 2 ≤ L.length) :
    Set.range (polyPath L hL) = polyRange L := by
  cases L with
  | nil => simp at hL
  | cons a rest =>
    have hrest : rest ≠ [] := by intro h0; subst h0; simp at hL
    simpa [polyPath] using polyPathAux_range a rest hrest

lemma polyPath_injective {L : List ℂ} (hL : IsSimplePolyline L) :
    Function.Injective (polyPath L hL.1) := by
  cases L with
  | nil => have := hL.1; simp at this
  | cons a rest =>
    simpa [polyPath] using polyPathAux_injective a rest hL

/-! ### 3. Simple Polyline Approximation Inside Any Open Set -/

private lemma segSet_subset_of_foldback {p q r : ℂ} (hpq : p ≠ q) (hqr : q ≠ r)
    (hfold : 1 + dot2 ((‖q - p‖)⁻¹ • (q - p)) ((‖r - q‖)⁻¹ • (r - q)) ≤ 0) :
    segSet p r ⊆ segSet p q ∪ segSet q r := by
  set u₁ := (‖q - p‖)⁻¹ • (q - p)
  set u₂ := (‖r - q‖)⁻¹ • (r - q)
  set d₁ := ‖q - p‖
  set d₂ := ‖r - q‖
  have hlen₁ : 0 < d₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hlen₂ : 0 < d₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hqr.symm)
  have hu₁ : ‖u₁‖ = 1 := by
    change ‖d₁⁻¹ • (q - p)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlen₁)),
      inv_mul_cancel₀ (ne_of_gt hlen₁)]
  have hu₂ : ‖u₂‖ = 1 := by
    change ‖d₂⁻¹ • (r - q)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlen₂)),
      inv_mul_cancel₀ (ne_of_gt hlen₂)]
  have hge : -1 ≤ dot2 u₁ u₂ := by
    have := abs_dot2_le_norm_mul u₁ u₂
    rw [hu₁, hu₂, mul_one] at this
    exact (abs_le.mp this).1
  have hdot : dot2 u₁ u₂ = -1 := by linarith
  have hu_eq : u₂ = -u₁ := (dot2_unit_eq_neg_one_iff hu₁ hu₂).mp hdot
  have hqp : q - p = d₁ • u₁ := by
    change q - p = d₁ • (d₁⁻¹ • (q - p))
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hlen₁), one_smul]
  have hrq : r - q = (-d₂) • u₁ := by
    have h1 : r - q = d₂ • u₂ := by
      change r - q = d₂ • (d₂⁻¹ • (r - q))
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hlen₂), one_smul]
    rw [h1, hu_eq, smul_neg, neg_smul]
  intro x hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  by_cases hle : d₂ ≤ d₁
  · left
    have h1 : r - p = (d₁ - d₂) • u₁ := by
      have : r - p = (r - q) + (q - p) := by ring
      rw [this, hrq, hqp, ← add_smul]; congr 1; ring
    refine ⟨t * (1 - d₂ / d₁), ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg ht0 (sub_nonneg.mpr ((div_le_one hlen₁).mpr hle))
    · have hdiv0 : 0 ≤ d₂ / d₁ := div_nonneg (le_of_lt hlen₂) (le_of_lt hlen₁)
      nlinarith
    · calc seg p q (t * (1 - d₂ / d₁))
          = p + (t * (1 - d₂ / d₁)) • (d₁ • u₁) := by rw [seg_eq_add_smul, hqp]
        _ = p + (t * (d₁ - d₂)) • u₁ := by
            rw [smul_smul]; congr 2; field_simp [ne_of_gt hlen₁]
        _ = seg p r t := by
            rw [seg_eq_add_smul, h1]
            exact congrArg (p + ·) (smul_smul t (d₁ - d₂) u₁).symm
  · right
    push Not at hle
    have h1 : r - p = (d₁ - d₂) • u₁ := by
      have : r - p = (r - q) + (q - p) := by ring
      rw [this, hrq, hqp, ← add_smul]; congr 1; ring
    refine ⟨(d₁ + t * (d₂ - d₁)) / d₂, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by nlinarith) (le_of_lt hlen₂)
    · rw [div_le_one hlen₂]; nlinarith
    · have hpq_eq : p = q - d₁ • u₁ := by rw [← hqp]; ring
      calc seg q r ((d₁ + t * (d₂ - d₁)) / d₂)
          = q + ((d₁ + t * (d₂ - d₁)) / d₂) • ((-d₂) • u₁) := by rw [seg_eq_add_smul, hrq]
        _ = q + (-(d₁ + t * (d₂ - d₁))) • u₁ := by
            rw [smul_smul]; congr 2; field_simp [ne_of_gt hlen₂]
        _ = (q - d₁ • u₁) + (t * (d₁ - d₂)) • u₁ := by
            apply Complex.ext <;> simp <;> ring
        _ = seg p r t := by
            rw [← hpq_eq, seg_eq_add_smul, h1]
            exact congrArg (p + ·) (smul_smul t (d₁ - d₂) u₁).symm

private lemma segSet_sub_left {p q x : ℂ} (hx : x ∈ segSet p q) :
    segSet p x ⊆ segSet p q := by
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩
  refine ⟨s * t, ⟨mul_nonneg hs0 ht0, by nlinarith⟩, ?_⟩
  rw [seg_eq_add_smul, seg_eq_add_smul, seg_eq_add_smul, add_sub_cancel_left, smul_smul]

private lemma segSet_sub_right {p q x : ℂ} (hx : x ∈ segSet p q) :
    segSet x q ⊆ segSet p q := by
  rw [segSet_symm p q] at hx ⊢
  rw [segSet_symm x q]
  exact segSet_sub_left hx

/-- Reduction of any polygonal chain in `U` with distinct endpoints to a simple polyline in `U`
preserving both endpoints. -/
theorem reduce_to_simple_polyline {U : Set ℂ} {a b : ℂ} (hab : a ≠ b) :
    ∀ (n : ℕ) (L : List ℂ), L.length = n → (hge2 : 2 ≤ L.length) →
      L[0]'(by omega) = a → L[L.length - 1]'(by omega) = b →
      (∀ (j : ℕ) (hj : j + 1 < L.length),
        segSet (L[j]'(Nat.lt_of_succ_lt hj)) (L[j + 1]'hj) ⊆ U) →
      ∃ (L' : List ℂ) (hL' : IsSimplePolyline L'),
        L'[0]'(by have := hL'.1; omega) = a ∧ L'[L'.length - 1]'(by have := hL'.1; omega) = b ∧
        polyRange L' ⊆ U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hlen hge2 h0 hlast hU
    -- Case 1: consecutive duplicate vertex
    by_cases hdup : ∃ (j : ℕ) (hj : j + 1 < L.length), L[j]'(Nat.lt_of_succ_lt hj) = L[j + 1]'hj
    · obtain ⟨j, hj, heq⟩ := hdup
      have hge3 : 3 ≤ L.length := by
        by_contra hlt
        have hlen2 : L.length = 2 := by omega
        have hj0 : j = 0 := by omega
        subst hj0
        have ha : L[0]'(by omega) = a := h0
        have hb : L[1]'(by omega) = b := by simpa [hlen2] using hlast
        exact hab (ha.symm.trans (heq.trans hb))
      let k := if j = 0 then 1 else j
      have hk_gt0 : 0 < k := by dsimp [k]; split_ifs <;> omega
      have hk_lt_last : k < L.length - 1 := by
        dsimp [k]; split_ifs <;> omega
      let L1 := L.eraseIdx k
      have hL1_len : L1.length = L.length - 1 := List.length_eraseIdx_of_lt (by omega)
      have hL1_ge2 : 2 ≤ L1.length := by omega
      have hL1_get : ∀ (m : ℕ) (hm : m < L1.length),
          L1[m]'hm = if h : m < k then L[m]'(by omega) else L[m + 1]'(by omega) := by
        intro m hm
        dsimp only [L1]; rw [List.getElem_eraseIdx]
      have hL1_0 : L1[0]'(by omega) = a := by
        rw [hL1_get 0 (by omega)]; simp only [hk_gt0, ↓reduceDIte]; exact h0
      have hL1_last : L1[L1.length - 1]'(by omega) = b := by
        rw [hL1_get (L1.length - 1) (by omega)]
        simp only [show ¬ (L1.length - 1 < k) by omega, ↓reduceDIte]
        convert hlast using 2; omega
      have hL1_U : ∀ (m : ℕ) (hm : m + 1 < L1.length),
          segSet (L1[m]'(Nat.lt_of_succ_lt hm)) (L1[m + 1]'hm) ⊆ U := by
        intro m hm
        rw [hL1_get m (Nat.lt_of_succ_lt hm), hL1_get (m + 1) hm]
        by_cases hm1 : m + 1 < k
        · simp only [show m < k by omega, hm1, ↓reduceDIte]; exact hU m (by omega)
        · by_cases hm0 : m < k
          · have hmk : m + 1 = k := by omega
            simp only [hm0, hm1, ↓reduceDIte]
            dsimp [k] at hmk
            split_ifs at hmk with hj0
            · have hm_eq : m = 0 := by omega
              subst hm_eq; subst hj0
              have : L[0]'(by omega) = L[1]'(by omega) := heq
              rw [this]; exact hU 1 (by omega)
            · have : L[j]'(by omega) = L[j + 1]'(by omega) := heq
              have hsame : L[m + 1 + 1]'(by omega) = L[m + 1]'(by omega) := by
                have := this.symm; convert this using 2; omega
              rw [hsame]; exact hU m (by omega)
          · simp only [hm0, hm1, ↓reduceDIte]; exact hU (m + 1) (by omega)
      exact ih L1.length (by omega) L1 rfl hL1_ge2 hL1_0 hL1_last hL1_U
    push Not at hdup
    -- Case 2: 180-degree adjacent foldback
    by_cases hfold : ∃ (j : ℕ) (hj : j + 2 < L.length),
        1 + dot2 (segUnit L j (Nat.lt_of_succ_lt hj)) (segUnit L (j + 1) hj) ≤ 0
    · obtain ⟨j, hj, hle⟩ := hfold
      let L1 := L.eraseIdx (j + 1)
      have hL1_len : L1.length = L.length - 1 := List.length_eraseIdx_of_lt (by omega)
      have hL1_ge2 : 2 ≤ L1.length := by omega
      have hL1_get : ∀ (m : ℕ) (hm : m < L1.length),
          L1[m]'hm = if h : m < j + 1 then L[m]'(by omega) else L[m + 1]'(by omega) := by
        intro m hm
        dsimp only [L1]; rw [List.getElem_eraseIdx]
      have hL1_0 : L1[0]'(by omega) = a := by
        rw [hL1_get 0 (by omega)]; simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact h0
      have hL1_last : L1[L1.length - 1]'(by omega) = b := by
        rw [hL1_get (L1.length - 1) (by omega)]
        simp only [show ¬ (L1.length - 1 < j + 1) by omega, ↓reduceDIte]
        convert hlast using 2; omega
      have hL1_U : ∀ (m : ℕ) (hm : m + 1 < L1.length),
          segSet (L1[m]'(Nat.lt_of_succ_lt hm)) (L1[m + 1]'hm) ⊆ U := by
        intro m hm
        rw [hL1_get m (Nat.lt_of_succ_lt hm), hL1_get (m + 1) hm]
        by_cases hm1 : m + 1 < j + 1
        · simp only [show m < j + 1 by omega, hm1, ↓reduceDIte]; exact hU m (by omega)
        · by_cases hm0 : m < j + 1
          · have hmj : m = j := by omega
            subst hmj
            simp only [hm0, hm1, ↓reduceDIte]
            exact (segSet_subset_of_foldback (hdup m (by omega)) (hdup (m + 1) hj) hle).trans
              (Set.union_subset (hU m (by omega)) (hU (m + 1) hj))
          · simp only [hm0, hm1, ↓reduceDIte]; exact hU (m + 1) (by omega)
      exact ih L1.length (by omega) L1 rfl hL1_ge2 hL1_0 hL1_last hL1_U
    push Not at hfold
    -- Case 3: non-adjacent segments intersect -> shortcut
    by_cases hcross : ∃ (i j : ℕ) (hi : i + 1 < L.length) (hj : j + 1 < L.length),
        i + 2 ≤ j ∧ ¬ Disjoint (segSet (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi))
          (segSet (L[j]'(Nat.lt_of_succ_lt hj)) (L[j + 1]'hj))
    · obtain ⟨i, j, hi, hj, hij, hnd⟩ := hcross
      obtain ⟨x, hxi, hxj⟩ := Set.not_disjoint_iff.mp hnd
      let L1 := L.take (i + 1) ++ (x :: L.drop (j + 1))
      have htake_len : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      have hdrop_len : (L.drop (j + 1)).length = L.length - (j + 1) := List.length_drop
      have hL1_len : L1.length = (i + 1) + 1 + (L.length - (j + 1)) := by
        simp only [L1, List.length_append, List.length_cons, htake_len, hdrop_len]; omega
      have hL1_lt : L1.length < n := by omega
      have hL1_ge2 : 2 ≤ L1.length := by omega
      have hL1_get : ∀ (m : ℕ) (hm : m < L1.length),
          L1[m]'hm =
            if h1 : m < i + 1 then L[m]'(by omega)
            else if h2 : m = i + 1 then x
            else L[m - (i + 2) + (j + 1)]'(by omega) := by
        intro m hm
        dsimp only [L1]
        by_cases h1 : m < i + 1
        · simp only [h1, ↓reduceDIte]
          rw [List.getElem_append_left (by omega), List.getElem_take]
        · simp only [h1, ↓reduceDIte]
          rw [List.getElem_append_right (by omega)]
          by_cases h2 : m = i + 1
          · simp only [h2, ↓reduceDIte]
            have hidx : i + 1 - (L.take (i + 1)).length = 0 := by omega
            simp only [hidx, List.getElem_cons_zero]
          · simp only [h2, ↓reduceDIte]
            have hidx : m - (L.take (i + 1)).length = (m - (i + 2)) + 1 := by omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
      have hL1_0 : L1[0]'(by omega) = a := by
        rw [hL1_get 0 (by omega)]; simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact h0
      have hL1_last : L1[L1.length - 1]'(by omega) = b := by
        rw [hL1_get (L1.length - 1) (by omega)]
        simp only [show ¬ (L1.length - 1 < i + 1) by omega,
          show ¬ (L1.length - 1 = i + 1) by omega, ↓reduceDIte]
        convert hlast using 2; omega
      have hL1_U : ∀ (m : ℕ) (hm : m + 1 < L1.length),
          segSet (L1[m]'(Nat.lt_of_succ_lt hm)) (L1[m + 1]'hm) ⊆ U := by
        intro m hm
        rw [hL1_get m (by omega), hL1_get (m + 1) hm]
        by_cases h1 : m + 1 < i + 1
        · simp only [show m < i + 1 by omega, h1, ↓reduceDIte]; exact hU m (by omega)
        · by_cases h2 : m < i + 1
          · have hmi : m = i := by omega
            subst hmi
            simp only [h2, show ¬ (m + 1 < m + 1) by omega, ↓reduceDIte]
            exact (segSet_sub_left hxi).trans (hU m hi)
          · by_cases h3 : m = i + 1
            · subst h3
              simp only [show ¬ (i + 1 < i + 1) by omega,
                show ¬ (i + 1 + 1 < i + 1) by omega,
                show ¬ (i + 1 + 1 = i + 1) by omega, ↓reduceDIte]
              convert (segSet_sub_right hxj).trans (hU j hj) using 2
              congr 1; omega
            · simp only [h2, h3, show ¬ (m + 1 < i + 1) by omega,
                show ¬ (m + 1 = i + 1) by omega, ↓reduceDIte]
              convert hU (m - (i + 2) + (j + 1)) (by omega) using 2
              congr 1; omega
      exact ih L1.length hL1_lt L1 rfl hL1_ge2 hL1_0 hL1_last hL1_U
    push Not at hcross
    refine ⟨L, ⟨hge2, hdup, hfold, hcross⟩, h0, hlast, ?_⟩
    exact Set.iUnion_subset fun j ↦ hU j.1 (by omega)

/-- Any continuous path `c : _root_.Path a b` (`a ≠ b`) inside an open set `U ⊆ ℂ` can be
approximated inside `U` by a simple polyline from `a` to `b`. -/
theorem exists_simple_polyline_approx {a b : ℂ} (hab : a ≠ b) (c : _root_.Path a b)
    {U : Set ℂ} (hU : IsOpen U) (hcU : Set.range c ⊆ U) :
    ∃ (L : List ℂ) (hL : IsSimplePolyline L),
      L[0]'(by have := hL.1; omega) = a ∧ L[L.length - 1]'(by have := hL.1; omega) = b ∧
      polyRange L ⊆ U := by
  -- Step 1: positive margin `μ > 0` so `ball (c t) μ ⊆ U` for all `t : I`.
  have hcov : ∀ t : I, ∃ r > 0, Metric.ball (c t) (2 * r) ⊆ U := by
    intro t
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hU (c t) (hcU ⟨t, rfl⟩)
    exact ⟨ρ / 2, half_pos hρ, by simpa [show 2 * (ρ / 2) = ρ by ring] using hsub⟩
  choose r hr_pos hr_sub using hcov
  have hopen_cov : (Set.univ : Set I) ⊆ ⋃ t : I, c ⁻¹' Metric.ball (c t) (r t) := by
    intro t _; exact Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr_pos t)⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun t : I ↦ c ⁻¹' Metric.ball (c t) (r t))
    (fun t ↦ Metric.isOpen_ball.preimage c.continuous) hopen_cov
  have hS_ne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := hS (Set.mem_univ (0 : I))
    simp [h0] at this
  let μ : ℝ := S.inf' hS_ne r
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff hS_ne).mpr fun t _ ↦ hr_pos t
  have hball_U : ∀ t : I, Metric.ball (c t) μ ⊆ U := by
    intro t x hx
    have ht := hS (Set.mem_univ t)
    simp only [Set.mem_iUnion, Set.mem_preimage] at ht
    obtain ⟨s, hsS, hts⟩ := ht
    have hμ_le : μ ≤ r s := Finset.inf'_le r hsS
    apply hr_sub s
    rw [Metric.mem_ball] at hx hts ⊢
    calc dist x (c s) ≤ dist x (c t) + dist (c t) (c s) := dist_triangle _ _ _
      _ < μ + r s := add_lt_add hx hts
      _ ≤ 2 * r s := by linarith
  -- Step 2: uniform continuity of `c` on compact `I`
  have huc : UniformContinuous c := CompactSpace.uniformContinuous_of_continuous c.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc μ hμ_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos one_pos hδ_pos]
  let sample : Fin (N + 1) → I := fun k ↦
    ⟨(k.1 : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))⟩
  let L0 : List ℂ := (List.finRange (N + 1)).map (fun k ↦ c (sample k))
  have hL0_len : L0.length = N + 1 := by simp [L0]
  have hL0_ge2 : 2 ≤ L0.length := by omega
  have hL0_get : ∀ (k : ℕ) (hk : k < L0.length),
      L0[k]'hk = c (sample ⟨k, by omega⟩) := by
    intro k hk; simp [L0]
  have hL0_0 : L0[0]'(by omega) = a := by
    rw [hL0_get 0 (by omega)]
    have h0 : sample ⟨0, by omega⟩ = 0 := Subtype.ext (by simp [sample])
    rw [h0]; exact c.source
  have hL0_last : L0[L0.length - 1]'(by omega) = b := by
    rw [hL0_get (L0.length - 1) (by omega)]
    have h1 : sample ⟨L0.length - 1, by omega⟩ = 1 := Subtype.ext (by
      simp only [sample, hL0_len, Nat.add_sub_cancel]
      exact div_self (ne_of_gt (Nat.cast_pos.mpr hN_pos)))
    rw [h1]; exact c.target
  have hL0_U : ∀ (j : ℕ) (hj : j + 1 < L0.length),
      segSet (L0[j]'(Nat.lt_of_succ_lt hj)) (L0[j + 1]'hj) ⊆ U := by
    intro j hj x hx
    rw [hL0_get j (Nat.lt_of_succ_lt hj), hL0_get (j + 1) hj] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply hball_U (sample ⟨j, by omega⟩)
    apply seg_mem_ball_of_endpoints ht0 ht1 (Metric.mem_ball_self hμ_pos)
    rw [Metric.mem_ball, dist_comm]
    apply hδ
    rw [Subtype.dist_eq, Real.dist_eq]
    have hdiff : ((j : ℝ) / (N : ℝ)) - (((j + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) := by
      push_cast; ring
    change |((j : ℝ) / (N : ℝ)) - (((j + 1 : ℕ) : ℝ) / (N : ℝ))| < δ
    rw [hdiff, abs_neg, abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr hN_pos))]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  exact reduce_to_simple_polyline hab L0.length L0 rfl hL0_ge2 hL0_0 hL0_last hL0_U

/-! ### 4. Re-Clipping a Simple Polyline to Spheres and Adding Radial Stubs -/

/-- A simple polyline whose first and last segments are exact outward/inward radial stubs from
`sphere z_u r` to `sphere z_u R` and from `sphere z_v R` to `sphere z_v r` (`R = (5/4) * r`), with
all interior segments staying outside `ball z_u R ∪ ball z_v R`. -/
structure SimpleRadialPolyline (z_u z_v : ℂ) (r : ℝ) where
  /-- Vertex list `[q_u, a_u, ..., b_v, q_v]` of length `≥ 4`. -/
  L : List ℂ
  /-- Separation between endpoint centers `z_u` and `z_v`. -/
  sep : 3 * r < dist z_u z_v
  /-- `L` is a simple polyline. -/
  isSimple : IsSimplePolyline L
  /-- `L` has at least 4 vertices (`≥ 3` segments: start stub, ≥1 exterior segment, end stub). -/
  length_ge : 4 ≤ L.length
  /-- Start vertex `L[0]` lies on `sphere z_u r`. -/
  start_on_sphere : ‖L[0]'(by omega) - z_u‖ = r
  /-- Second vertex `L[1]` lies on `sphere z_u ((5 / 4) * r)`. -/
  second_on_collar : ‖L[1]'(by omega) - z_u‖ = (5 / 4) * r
  /-- First segment is outward radial: `L[0] - z_u = (4 / 5) • (L[1] - z_u)`. -/
  start_radial : L[0]'(by omega) - z_u = ((4 : ℝ) / 5) • (L[1]'(by omega) - z_u)
  /-- Penultimate vertex `L[m - 1]` lies on `sphere z_v ((5 / 4) * r)`. -/
  penult_on_collar : ‖L[L.length - 2]'(by omega) - z_v‖ = (5 / 4) * r
  /-- End vertex `L[m]` lies on `sphere z_v r`. -/
  end_on_sphere : ‖L[L.length - 1]'(by omega) - z_v‖ = r
  /-- Last segment is inward radial: `L[m] - z_v = (4 / 5) • (L[m - 1] - z_v)`. -/
  end_radial : L[L.length - 1]'(by omega) - z_v = ((4 : ℝ) / 5) • (L[L.length - 2]'(by omega) - z_v)
  /-- Every interior segment `1 ≤ j ≤ L.length - 3` lies outside `ball z_u ((5/4)*r)` and
  `ball z_v ((5/4)*r)`. -/
  interior_outside_u : ∀ (j : ℕ) (hj : j + 2 < L.length), 1 ≤ j →
    ∀ x ∈ segSet (L[j]'(by omega)) (L[j + 1]'(by omega)), (5 / 4) * r ≤ ‖x - z_u‖
  interior_outside_v : ∀ (j : ℕ) (hj : j + 2 < L.length), 1 ≤ j →
    ∀ x ∈ segSet (L[j]'(by omega)) (L[j + 1]'(by omega)), (5 / 4) * r ≤ ‖x - z_v‖

/-- Helper: drop prefix of a simple polyline before the last point in `closedBall z R`, yielding a
simple polyline starting on `sphere z R` whose remaining points all have `‖x - z‖ > R`. -/
private lemma clip_simple_polyline_from_ball {L : List ℂ} (hL : IsSimplePolyline L)
    {z : ℂ} {R : ℝ} (_hR : 0 < R)
    (h0 : ‖L[0]'(by have := hL.1; omega) - z‖ ≤ R)
    (hlast : R < ‖L[L.length - 1]'(by have := hL.1; omega) - z‖) :
    ∃ (L' : List ℂ) (hL' : IsSimplePolyline L'),
      ‖L'[0]'(by have := hL'.1; omega) - z‖ = R ∧
      L'[L'.length - 1]'(by have := hL'.1; omega) = L[L.length - 1]'(by have := hL.1; omega) ∧
      (∀ x ∈ polyRange L', x ∈ polyRange L) ∧
      (∀ (j : ℕ) (hj : j + 1 < L'.length), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (j = 0 → 0 < t) → R < ‖seg (L'[j]'(Nat.lt_of_succ_lt hj)) (L'[j + 1]'hj) t - z‖) := by
  classical
  have hL_ge2 : 2 ≤ L.length := hL.1
  have hex : ∃ k : Fin (L.length - 1),
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖seg (L[k.1]'(by omega)) (L[k.1 + 1]'(by omega)) t - z‖ ≤ R := by
    refine ⟨⟨0, by omega⟩, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    simpa [seg_zero] using h0
  let S : Finset (Fin (L.length - 1)) :=
    Finset.univ.filter (fun k ↦ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ‖seg (L[k.1]'(by omega)) (L[k.1 + 1]'(by omega)) t - z‖ ≤ R)
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hk_ex := (Finset.mem_filter.mp hk_mem).2
  set p := L[k.1]'(by omega)
  set q := L[k.1 + 1]'(by omega)
  have hq_gt : R < ‖q - z‖ := by
    by_cases hklast : k.1 + 1 = L.length - 1
    · have hq_eq : q = L[L.length - 1]'(by omega) := by simp [q, hklast]
      rwa [hq_eq]
    · by_contra hle; push Not at hle
      let k1 : Fin (L.length - 1) := ⟨k.1 + 1, by omega⟩
      have hk1_mem : k1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k1, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
        simpa [seg_zero, k1, q] using hle
      have := Finset.le_max' S k1 hk1_mem
      have : k.1 + 1 ≤ k.1 := this
      omega
  let Tset : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | ‖seg p q t - z‖ ≤ R }
  have hT_ne : Tset.Nonempty := hk_ex
  have hT_bdd : BddAbove Tset := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hT_closed : IsClosed Tset :=
    isClosed_Icc.inter (isClosed_le
      (Continuous.norm ((by unfold seg; fun_prop : Continuous fun t : ℝ ↦ seg p q t).sub
        continuous_const)) continuous_const)
  let tstar : ℝ := sSup Tset
  have htstar_mem : tstar ∈ Tset := hT_closed.csSup_mem hT_ne hT_bdd
  have htstar_lt1 : tstar < 1 := by
    rcases lt_or_eq_of_le htstar_mem.1.2 with hlt | heq
    · exact hlt
    · have := htstar_mem.2; rw [heq, seg_one] at this; linarith
  have htstar_gt : ∀ t, tstar < t → t ≤ 1 → R < ‖seg p q t - z‖ := by
    intro t ht1 ht2
    by_contra hle; push Not at hle
    have hmem : t ∈ Tset := ⟨⟨le_trans htstar_mem.1.1 (le_of_lt ht1), ht2⟩, hle⟩
    have := le_csSup hT_bdd hmem
    linarith
  have htstar_eq : ‖seg p q tstar - z‖ = R := by
    apply le_antisymm htstar_mem.2
    have hcont : Continuous (fun t : ℝ ↦ ‖seg p q t - z‖) := by unfold seg; fun_prop
    have htend : Filter.Tendsto (fun n : ℕ ↦ tstar + (1 - tstar) / ((n : ℝ) + 2))
        Filter.atTop (nhds tstar) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 - tstar) / ((n : ℝ) + 2))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    have hge : ∀ n : ℕ, R ≤ ‖seg p q (tstar + (1 - tstar) / ((n : ℝ) + 2)) - z‖ := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : tstar < tstar + (1 - tstar) / ((n : ℝ) + 2) := by
        linarith [div_pos (sub_pos.mpr htstar_lt1) hpos]
      have h2 : tstar + (1 - tstar) / ((n : ℝ) + 2) ≤ 1 := by
        have hle1 : (1 - tstar) / ((n : ℝ) + 2) ≤ 1 - tstar :=
          div_le_self (by linarith) (by linarith)
        linarith
      exact le_of_lt (htstar_gt _ h1 h2)
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall hge)
  set a := seg p q tstar
  let L' := a :: L.drop (k.1 + 1)
  have hL'_len : L'.length = L.length - k.1 := by
    simp only [L', List.length_cons, List.length_drop]; omega
  have hL'_ge2 : 2 ≤ L'.length := by omega
  have hL'_get0 : L'[0]'(by omega) = a := rfl
  have hL'_get_succ : ∀ (m : ℕ) (hm : m + 1 < L'.length),
      L'[m + 1]'hm = L[k.1 + 1 + m]'(by omega) := by
    intro m hm; simp only [L', List.getElem_cons_succ, List.getElem_drop]
  have hseg0_sub : segSet a q ⊆ segSet p q := segSet_sub_right ⟨tstar, htstar_mem.1, rfl⟩
  have hL'_seg_sub : ∀ (m : ℕ) (hm : m + 1 < L'.length),
      segSet (L'[m]'(Nat.lt_of_succ_lt hm)) (L'[m + 1]'hm) ⊆
        segSet (L[k.1 + m]'(by omega)) (L[k.1 + m + 1]'(by omega)) := by
    intro m hm
    cases m with
    | zero => simpa [hL'_get0, hL'_get_succ] using hseg0_sub
    | succ m' =>
      rw [hL'_get_succ m' (by omega), hL'_get_succ (m' + 1) hm]
      have h1 : k.1 + 1 + m' = k.1 + (m' + 1) := by omega
      have h2 : k.1 + 1 + (m' + 1) = k.1 + (m' + 1) + 1 := by omega
      simp only [h1, h2]; exact Set.Subset.rfl
  have hqa_ne : a ≠ q := by
    intro h; rw [h] at htstar_eq; linarith
  have hsegUnit0 : segUnit L' 0 (by omega) = segUnit L k.1 (by omega) := by
    unfold segUnit
    have hL'0 : L'[0]'(by omega) = a := rfl
    have hL'1 : L'[1]'(by omega) = q := by simpa [q] using hL'_get_succ 0 (by omega)
    rw [hL'0, hL'1]
    have hdiff : q - a = (1 - tstar) • (q - p) := by
      apply Complex.ext <;> simp [a, seg] <;> ring
    have h1t : 0 < 1 - tstar := sub_pos.mpr htstar_lt1
    rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt h1t), mul_inv, smul_smul]
    congr 1; field_simp [ne_of_gt h1t]; rfl
  have hL'_simple : IsSimplePolyline L' := by
    refine ⟨hL'_ge2, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [hL'_get0, hL'_get_succ] using hqa_ne
      | succ j' =>
        rw [hL'_get_succ j' (by omega), hL'_get_succ (j' + 1) hj]
        convert hL.2.1 (k.1 + 1 + j') (by omega) using 1
    · intro j hj
      cases j with
      | zero =>
        rw [hsegUnit0]
        have h1 : segUnit L' 1 hj = segUnit L (k.1 + 1) (by omega) := by
          unfold segUnit
          simp only [hL'_get_succ 0 (by omega), hL'_get_succ 1 hj]
        rw [h1]; exact hL.2.2.1 k.1 (by omega)
      | succ j' =>
        have h1 : segUnit L' (j' + 1) (Nat.lt_of_succ_lt hj) =
            segUnit L (k.1 + 1 + j') (by omega) := by
          unfold segUnit
          simp only [hL'_get_succ j' (by omega), hL'_get_succ (j' + 1) (by omega)]
          congr 2
        have h2 : segUnit L' (j' + 2) hj = segUnit L (k.1 + 1 + j' + 1) (by omega) := by
          unfold segUnit
          simp only [hL'_get_succ (j' + 1) (by omega), hL'_get_succ (j' + 2) hj]
          congr 2
        rw [h1, h2]; exact hL.2.2.1 (k.1 + 1 + j') (by omega)
    · intro i j hi hj hij
      exact (hL.2.2.2 (k.1 + i) (k.1 + j) (by omega) (by omega) (by omega)).mono
        (hL'_seg_sub i hi) (hL'_seg_sub j hj)
  refine ⟨L', hL'_simple, htstar_eq, ?_, ?_, ?_⟩
  · have hidx : L'.length - 1 = (L'.length - 2) + 1 := by omega
    have h2 : k.1 + 1 + (L'.length - 2) = L.length - 1 := by omega
    have := hL'_get_succ (L'.length - 2) (by omega)
    simpa only [← hidx, h2] using this
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨⟨j, hj⟩, hxj⟩
    exact Set.mem_iUnion.mpr ⟨⟨k.1 + j, by omega⟩, hL'_seg_sub j (by omega) hxj⟩
  · intro j hj t ht hpos
    cases j with
    | zero =>
      have ht0 : 0 < t := hpos rfl
      have hseg_eq : seg (L'[0]'(by omega)) (L'[1]'hj) t = seg p q (tstar + t * (1 - tstar)) := by
        rw [hL'_get0, hL'_get_succ 0 hj]
        apply Complex.ext <;> simp [a, seg, q] <;> ring
      rw [hseg_eq]
      exact htstar_gt _ (by nlinarith [htstar_lt1]) (by nlinarith [ht.2, htstar_lt1])
    | succ j' =>
      by_contra hle; push Not at hle
      let k' : Fin (L.length - 1) := ⟨k.1 + 1 + j', by omega⟩
      have hk'_mem : k' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k', t, ht, ?_⟩
        rw [hL'_get_succ j' (by omega), hL'_get_succ (j' + 1) hj] at hle
        exact hle
      have := Finset.le_max' S k' hk'_mem
      have : k.1 + 1 + j' ≤ k.1 := this
      omega

private lemma isSimplePolyline_reverse {L : List ℂ} (hL : IsSimplePolyline L) :
    IsSimplePolyline L.reverse := by
  have hL2 : 2 ≤ L.length := hL.1
  have hlen : L.reverse.length = L.length := List.length_reverse
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.getElem_reverse]
    have h1 : L.length - 1 - j = L.length - 2 - j + 1 := by omega
    have h2 : L.length - 1 - (j + 1) = L.length - 2 - j := by omega
    simp only [h1, h2]
    exact (hL.2.1 (L.length - 2 - j) (by omega)).symm
  · intro j hj
    have h1 : segUnit L.reverse j (Nat.lt_of_succ_lt hj) =
        -segUnit L (L.length - 2 - j) (by omega) := by
      unfold segUnit
      simp only [List.getElem_reverse]
      have hidx1 : L.length - 1 - (j + 1) = L.length - 2 - j := by omega
      have hidx2 : L.length - 1 - j = L.length - 2 - j + 1 := by omega
      simp only [hidx1, hidx2]
      rw [← neg_sub (L[L.length - 2 - j + 1]'(by omega)), norm_neg, smul_neg]
    have h2 : segUnit L.reverse (j + 1) hj =
        -segUnit L (L.length - 3 - j) (by omega) := by
      unfold segUnit
      simp only [List.getElem_reverse]
      have hidx1 : L.length - 1 - (j + 1 + 1) = L.length - 3 - j := by omega
      have hidx2 : L.length - 1 - (j + 1) = L.length - 3 - j + 1 := by omega
      simp only [hidx1, hidx2]
      rw [← neg_sub (L[L.length - 3 - j + 1]'(by omega)), norm_neg, smul_neg]
    rw [h1, h2, dot2_neg_left, dot2_neg_right, neg_neg, dot2_comm]
    have := hL.2.2.1 (L.length - 3 - j) (by omega)
    convert this using 3
    congr 1; omega
  · intro i j hi hj hij
    simp only [List.getElem_reverse]
    rw [segSet_symm, segSet_symm (L[L.length - 1 - j]'(by omega))]
    have h1 : L.length - 1 - (i + 1) = L.length - 2 - i := by omega
    have h2 : L.length - 1 - i = L.length - 2 - i + 1 := by omega
    have h3 : L.length - 1 - (j + 1) = L.length - 2 - j := by omega
    have h4 : L.length - 1 - j = L.length - 2 - j + 1 := by omega
    simp only [h1, h2, h3, h4]
    exact (hL.2.2.2 (L.length - 2 - j) (L.length - 2 - i) (by omega) (by omega) (by omega)).symm

private lemma polyRange_reverse (L : List ℂ) : polyRange L.reverse = polyRange L := by
  have hlen : L.reverse.length = L.length := List.length_reverse
  ext x; simp only [polyRange, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, hxj⟩
    have hj' : j < L.length - 1 := by omega
    simp only [List.getElem_reverse] at hxj
    rw [segSet_symm] at hxj
    have h1 : L.length - 1 - (j + 1) = L.length - 2 - j := by omega
    have h2 : L.length - 1 - j = L.length - 2 - j + 1 := by omega
    simp only [h1, h2] at hxj
    exact ⟨⟨L.length - 2 - j, by omega⟩, hxj⟩
  · rintro ⟨⟨j, hj⟩, hxj⟩
    refine ⟨⟨L.length - 2 - j, by omega⟩, ?_⟩
    simp only [List.getElem_reverse]
    rw [segSet_symm]
    have h1 : L.length - 1 - (L.length - 2 - j + 1) = j := by omega
    have h2 : L.length - 1 - (L.length - 2 - j) = j + 1 := by omega
    simp only [h1, h2]; exact hxj

/-- Derivative-at-zero lemma: if a segment `[a, p]` starts on `sphere z R` and stays outside
`closedBall z R` for all `t ∈ (0, 1]`, then `dot2 (p - a) (a - z) ≥ 0`. -/
private lemma dot2_outward_nonneg {z a p : ℂ} {R : ℝ} (ha : ‖a - z‖ = R)
    (hout : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R < ‖seg a p t - z‖) :
    0 ≤ dot2 (p - a) (a - z) := by
  have hR_nn : 0 ≤ R := ha ▸ norm_nonneg _
  by_contra hneg; push Not at hneg
  set d := dot2 (p - a) (a - z)
  set c := ‖p - a‖ ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  let t : ℝ := min (1 / 2) ((-d) / (c + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ (-d) / (c + 1) := min_le_right _ _
  have htc : t * (c + 1) ≤ -d := (le_div_iff₀ (by linarith)).mp ht_le
  have hlt : ‖seg a p t - z‖ ^ 2 < R ^ 2 := by
    have hvec : seg a p t - z = (a - z) + t • (p - a) := by
      rw [seg_eq_add_smul]; ring
    rw [hvec, norm_sq_add_dot2, ha, dot2_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht0),
      mul_pow, dot2_comm (a - z) (p - a)]
    nlinarith
  have hgt := hout t ⟨ht0, ht1⟩
  nlinarith [norm_nonneg (seg a p t - z)]

/-- Helper: prepend/append exact radial stubs `[q_u] ++ L2 ++ [q_v]` to a collar-clipped simple
polyline `L2` staying outside `ball z_u R ∪ ball z_v R`. -/
private lemma prepend_append_radial_stubs {z_u z_v : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : 3 * r < dist z_u z_v) {U : Set ℂ} {L2 : List ℂ} (hL2_s : IsSimplePolyline L2)
    (hL2_0 : ‖L2[0]'(by have := hL2_s.1; omega) - z_u‖ = (5 / 4) * r)
    (hL2_last : ‖L2[L2.length - 1]'(by have := hL2_s.1; omega) - z_v‖ = (5 / 4) * r)
    (hL2_U : polyRange L2 ⊆ U)
    (hL2_ge_u : ∀ x ∈ polyRange L2, (5 / 4) * r ≤ ‖x - z_u‖)
    (hL2_ge_v : ∀ x ∈ polyRange L2, (5 / 4) * r ≤ ‖x - z_v‖)
    (hL2_only_u : ∀ (j : ℕ) (hj : j + 1 < L2.length), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (j = 0 → 0 < t) → (5 / 4) * r < ‖seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t - z_u‖)
    (hL2_only_v : ∀ (j : ℕ) (hj : j + 1 < L2.length), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (j + 2 = L2.length → t < 1) →
      (5 / 4) * r < ‖seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t - z_v‖) :
    ∃ P : SimpleRadialPolyline z_u z_v r,
      (∀ (j : ℕ) (hj : j + 2 < P.L.length), 1 ≤ j →
        segSet (P.L[j]'(by omega)) (P.L[j + 1]'(by omega)) ⊆ U) := by
  have hL2_2 : 2 ≤ L2.length := hL2_s.1
  set R := (5 / 4 : ℝ) * r
  have hR_pos : 0 < R := by positivity
  set a_u := L2[0]'(by omega)
  set b_v := L2[L2.length - 1]'(by omega)
  set q_u := z_u + ((4 : ℝ) / 5) • (a_u - z_u)
  set q_v := z_v + ((4 : ℝ) / 5) • (b_v - z_v)
  let L := q_u :: (L2 ++ [q_v])
  have hL_len : L.length = L2.length + 2 := by simp [L]
  have hL_ge4 : 4 ≤ L.length := by omega
  have hL_get0 : L[0]'(by omega) = q_u := rfl
  have hL_get_mid : ∀ (m : ℕ) (hm : m < L2.length), L[m + 1]'(by omega) = L2[m]'hm := by
    intro m hm; simp [L, List.getElem_append_left hm]
  have hL_get_last : L[L.length - 1]'(by omega) = q_v := by
    have hidx : L.length - 1 = L2.length + 1 := by omega
    simp only [hidx, L, List.getElem_cons_succ,
      List.getElem_append_right (le_refl L2.length), Nat.sub_self, List.getElem_cons_zero]
  have hqu_rad : q_u - z_u = ((4 : ℝ) / 5) • (a_u - z_u) := by simp [q_u]
  have hqv_rad : q_v - z_v = ((4 : ℝ) / 5) • (b_v - z_v) := by simp [q_v]
  have hqu_norm : ‖q_u - z_u‖ = r := by
    rw [hqu_rad, norm_smul, Real.norm_of_nonneg (by norm_num), hL2_0]; ring
  have hqv_norm : ‖q_v - z_v‖ = r := by
    rw [hqv_rad, norm_smul, Real.norm_of_nonneg (by norm_num), hL2_last]; ring
  have hstub_u_norm : ∀ x ∈ segSet q_u a_u, ‖x - z_u‖ ≤ R := by
    rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hvec : seg q_u a_u t - z_u = ((4 : ℝ) / 5 + t / 5) • (a_u - z_u) := by
      rw [seg_eq_add_smul]; simp only [q_u]; apply Complex.ext <;> simp <;> ring
    rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith), hL2_0]; nlinarith
  have hstub_v_norm : ∀ x ∈ segSet b_v q_v, ‖x - z_v‖ ≤ R := by
    rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hvec : seg b_v q_v t - z_v = (1 - t / 5) • (b_v - z_v) := by
      rw [seg_eq_add_smul]; simp only [q_v]; apply Complex.ext <;> simp <;> ring
    rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith), hL2_last]; nlinarith
  have hau_qu : a_u - q_u = ((1 : ℝ) / 5) • (a_u - z_u) := by
    simp only [q_u]; apply Complex.ext <;> simp <;> ring
  have hqv_bv : q_v - b_v = -(((1 : ℝ) / 5) • (b_v - z_v)) := by
    simp only [q_v]; apply Complex.ext <;> simp <;> ring
  have hqu_ne_au : q_u ≠ a_u := by
    intro h; have h1 : ‖q_u - z_u‖ = R := by rw [h]; exact hL2_0
    rw [hqu_norm] at h1; dsimp [R] at h1; linarith
  have hbv_ne_qv : b_v ≠ q_v := by
    intro h; have h1 : ‖q_v - z_v‖ = R := by rw [← h]; exact hL2_last
    rw [hqv_norm] at h1; dsimp [R] at h1; linarith
  have hL_bv : L[L.length - 2]'(by omega) = b_v := by
    have hidx : L.length - 2 = (L2.length - 1) + 1 := by omega
    simp only [hidx]; exact hL_get_mid (L2.length - 1) (by omega)
  have hfold_u : (0 : ℝ) < 1 + dot2 (segUnit L 0 (by omega)) (segUnit L 1 (by omega)) := by
    have h0 : L[0]'(by omega) = q_u := hL_get0
    have h1 : L[1]'(by omega) = a_u := hL_get_mid 0 (by omega)
    have h2 : L[2]'(by omega) = L2[1]'(by omega) := hL_get_mid 1 (by omega)
    have hu0 : segUnit L 0 (by omega) = R⁻¹ • (a_u - z_u) := by
      unfold segUnit; rw [h0, h1, hau_qu, norm_smul, Real.norm_of_nonneg (by norm_num),
        hL2_0, smul_smul]; congr 1; field_simp
    have hnn : (0 : ℝ) ≤ dot2 (L2[1]'(by omega) - a_u) (a_u - z_u) :=
      dot2_outward_nonneg hL2_0 (fun t ht ↦ hL2_only_u 0 (by omega) t
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (fun _ ↦ ht.1))
    have hdot_nn : (0 : ℝ) ≤ dot2 (segUnit L 0 (by omega)) (segUnit L 1 (by omega)) := by
      rw [hu0]; unfold segUnit; rw [h1, h2, dot2_smul_left, dot2_smul_right, dot2_comm]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hnn)
    linarith
  have hfold_v : (0 : ℝ) < 1 + dot2 (segUnit L (L.length - 3) (by omega))
      (segUnit L (L.length - 2) (by omega)) := by
    have hm1 : L[L.length - 3]'(by omega) = L2[L2.length - 2]'(by omega) := by
      have hidx : L.length - 3 = (L2.length - 2) + 1 := by omega
      simp only [hidx]; exact hL_get_mid (L2.length - 2) (by omega)
    have hidx2 : L.length - 2 + 1 = L.length - 1 := by omega
    have hidx3 : L.length - 3 + 1 = L.length - 2 := by omega
    have hu_last : segUnit L (L.length - 2) (by omega) = -(R⁻¹ • (b_v - z_v)) := by
      unfold segUnit
      simp only [hidx2, hL_bv, hL_get_last, hqv_bv, norm_neg, norm_smul, hL2_last,
        smul_neg, smul_smul]
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      congr 2; field_simp
    have hnn : (0 : ℝ) ≤ dot2 (L2[L2.length - 2]'(by omega) - b_v) (b_v - z_v) := by
      refine dot2_outward_nonneg hL2_last fun t ht ↦ ?_
      rw [← seg_symm]
      have hsub : L2.length - 2 + 1 = L2.length - 1 := by omega
      have := hL2_only_v (L2.length - 2) (by omega) (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (fun _ ↦ by linarith [ht.1])
      simpa only [hsub] using this
    have hdot_nn : (0 : ℝ) ≤ dot2 (segUnit L (L.length - 3) (by omega))
        (segUnit L (L.length - 2) (by omega)) := by
      rw [hu_last]; unfold segUnit
      simp only [hidx3, hm1, hL_bv, dot2_neg_right, dot2_smul_left, dot2_smul_right]
      have hneg : b_v - L2[L2.length - 2]'(by omega) =
          -(L2[L2.length - 2]'(by omega) - b_v) := by ring
      rw [hneg, dot2_neg_left]
      have heq : -(R⁻¹ * (‖-(L2[L2.length - 2]'(by omega) - b_v)‖⁻¹ *
          -dot2 (L2[L2.length - 2]'(by omega) - b_v) (b_v - z_v))) =
          R⁻¹ * (‖-(L2[L2.length - 2]'(by omega) - b_v)‖⁻¹ *
            dot2 (L2[L2.length - 2]'(by omega) - b_v) (b_v - z_v)) := by ring
      rw [heq]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hnn)
    linarith
  have hL_simple : IsSimplePolyline L := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0; rw [hL_get0, hL_get_mid 0 (by omega)]; exact hqu_ne_au
      · by_cases hjl : j = L.length - 2
        · subst hjl
          have hidx2 : L.length - 2 + 1 = L.length - 1 := by omega
          simp only [hidx2, hL_bv, hL_get_last]; exact hbv_ne_qv
        · have hj1 : j - 1 + 1 = j := by omega
          have h1 : L[j]'(by omega) = L2[j - 1]'(by omega) := by
            have := hL_get_mid (j - 1) (by omega); simpa only [hj1] using this
          have h2 : L[j + 1]'hj = L2[j]'(by omega) := hL_get_mid j (by omega)
          rw [h1, h2]
          have := hL2_s.2.1 (j - 1) (by omega)
          simpa only [hj1] using this
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0; exact hfold_u
      · by_cases hjl : j = L.length - 3
        · subst hjl
          have hidx3 : L.length - 3 + 1 = L.length - 2 := by omega
          simpa only [hidx3] using hfold_v
        · have hj1 : j - 1 + 1 = j := by omega
          have h1 : segUnit L j (Nat.lt_of_succ_lt hj) = segUnit L2 (j - 1) (by omega) := by
            unfold segUnit
            have ha : L[j]'(by omega) = L2[j - 1]'(by omega) := by
              have := hL_get_mid (j - 1) (by omega); simpa only [hj1] using this
            have hb : L[j + 1]'(by omega) = L2[j]'(by omega) := hL_get_mid j (by omega)
            simp only [ha, hb, hj1]
          have h2 : segUnit L (j + 1) hj = segUnit L2 j (by omega) := by
            unfold segUnit
            have hb := hL_get_mid j (by omega)
            have hc := hL_get_mid (j + 1) (by omega)
            simp only [hb, hc]
          rw [h1, h2]
          have := hL2_s.2.2.1 (j - 1) (by omega)
          simpa only [hj1] using this
    · intro i j hi hj hij
      by_cases hi0 : i = 0
      · subst hi0
        rw [hL_get0, hL_get_mid 0 (by omega)]
        by_cases hjl : j = L.length - 2
        · subst hjl
          have hidx2 : L.length - 2 + 1 = L.length - 1 := by omega
          simp only [hidx2, hL_bv, hL_get_last, Set.disjoint_left]
          intro x hxu hxv
          have hu_le := hstub_u_norm x hxu
          have hv_le := hstub_v_norm x hxv
          have htri : dist z_u z_v ≤ dist z_u x + dist x z_v := dist_triangle _ _ _
          rw [dist_comm z_u x, dist_eq_norm x z_u, dist_eq_norm x z_v] at htri
          dsimp [R] at hu_le hv_le; linarith
        · have hj1 : j - 1 + 1 = j := by omega
          have h1 : L[j]'(by omega) = L2[j - 1]'(by omega) := by
            have := hL_get_mid (j - 1) (by omega); simpa only [hj1] using this
          have h2 : L[j + 1]'hj = L2[j]'(by omega) := hL_get_mid j (by omega)
          rw [h1, h2, Set.disjoint_left]
          intro x hxu hxj
          have hu_le := hstub_u_norm x hxu
          rcases hxj with ⟨t, ht, rfl⟩
          have hgt := hL2_only_u (j - 1) (by omega) t ht (fun h0 ↦ by omega)
          simp only [hj1] at hgt; linarith
      · by_cases hjl : j = L.length - 2
        · subst hjl
          have hi1 : i - 1 + 1 = i := by omega
          have h1 : L[i]'(by omega) = L2[i - 1]'(by omega) := by
            have := hL_get_mid (i - 1) (by omega); simpa only [hi1] using this
          have h2 : L[i + 1]'hi = L2[i]'(by omega) := hL_get_mid i (by omega)
          have hidx2 : L.length - 2 + 1 = L.length - 1 := by omega
          simp only [h1, h2, hidx2, hL_bv, hL_get_last, Set.disjoint_left]
          intro x hxi hxv
          have hv_le := hstub_v_norm x hxv
          rcases hxi with ⟨t, ht, rfl⟩
          have hgt := hL2_only_v (i - 1) (by omega) t ht (fun h0 ↦ by omega)
          simp only [hi1] at hgt; linarith
        · have hi1 : i - 1 + 1 = i := by omega
          have hj1 : j - 1 + 1 = j := by omega
          have ha : L[i]'(by omega) = L2[i - 1]'(by omega) := by
            have := hL_get_mid (i - 1) (by omega); simpa only [hi1] using this
          have hb : L[i + 1]'hi = L2[i]'(by omega) := hL_get_mid i (by omega)
          have hc : L[j]'(by omega) = L2[j - 1]'(by omega) := by
            have := hL_get_mid (j - 1) (by omega); simpa only [hj1] using this
          have hd : L[j + 1]'hj = L2[j]'(by omega) := hL_get_mid j (by omega)
          rw [ha, hb, hc, hd]
          have := hL2_s.2.2.2 (i - 1) (j - 1) (by omega) (by omega) (by omega)
          simpa only [hi1, hj1] using this
  have hmid_mem : ∀ (j : ℕ) (hj : j + 2 < L.length), 1 ≤ j →
      segSet (L[j]'(by omega)) (L[j + 1]'(by omega)) ⊆ polyRange L2 := by
    intro j hj hj1 x hx
    have hj' : j - 1 + 1 = j := by omega
    have h1 : L[j]'(by omega) = L2[j - 1]'(by omega) := by
      have := hL_get_mid (j - 1) (by omega); simpa only [hj'] using this
    have h2 : L[j + 1]'(by omega) = L2[j]'(by omega) := hL_get_mid j (by omega)
    rw [h1, h2] at hx
    refine Set.mem_iUnion.mpr ⟨⟨j - 1, by omega⟩, ?_⟩
    simpa only [hj'] using hx
  refine ⟨⟨L, hsep, hL_simple, hL_ge4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hL_get0]; exact hqu_norm
  · rw [hL_get_mid 0 (by omega)]; exact hL2_0
  · rw [hL_get0, hL_get_mid 0 (by omega)]; exact hqu_rad
  · rw [hL_bv]; exact hL2_last
  · rw [hL_get_last]; exact hqv_norm
  · rw [hL_get_last, hL_bv]; exact hqv_rad
  · intro j hj hj1 x hx; exact hL2_ge_u x (hmid_mem j hj hj1 hx)
  · intro j hj hj1 x hx; exact hL2_ge_v x (hmid_mem j hj hj1 hx)
  · intro j hj hj1 x hx; exact hL2_U (hmid_mem j hj hj1 hx)

/-- Construct a `SimpleRadialPolyline` from a continuous exterior path `c` between
`sphere z_u ((5/4)*r)` and `sphere z_v ((5/4)*r)` inside an open set `U`, assuming
`3 * r < dist z_u z_v`. -/
theorem exists_simpleRadialPolyline {z_u z_v p_u p_v : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : 3 * r < dist z_u z_v) (hp_u : ‖p_u - z_u‖ = (5 / 4) * r)
    (hp_v : ‖p_v - z_v‖ = (5 / 4) * r) (c : _root_.Path p_u p_v)
    {U : Set ℂ} (hU : IsOpen U) (hcU : Set.range c ⊆ U) :
    ∃ P : SimpleRadialPolyline z_u z_v r,
      (∀ (j : ℕ) (hj : j + 2 < P.L.length), 1 ≤ j →
        segSet (P.L[j]'(by omega)) (P.L[j + 1]'(by omega)) ⊆ U) := by
  set R := (5 / 4 : ℝ) * r
  have hR_pos : 0 < R := by positivity
  have hpv_far : R < ‖p_v - z_u‖ := by
    have htri : dist z_u z_v ≤ dist z_u p_v + dist p_v z_v := dist_triangle _ _ _
    rw [dist_comm z_u p_v, dist_eq_norm p_v z_u, dist_eq_norm p_v z_v, hp_v] at htri
    dsimp [R] at htri ⊢; linarith
  have hpu_ne_pv : p_u ≠ p_v := by intro h; rw [h] at hp_u; linarith
  obtain ⟨L0, hL0_s, hL0_0, hL0_last, hL0_U⟩ := exists_simple_polyline_approx hpu_ne_pv c hU hcU
  obtain ⟨L1, hL1_s, hL1_0, hL1_last, hL1_sub, hL1_out_u⟩ :=
    clip_simple_polyline_from_ball hL0_s hR_pos
      (by rw [hL0_0, hp_u]) (by rw [hL0_last]; exact hpv_far)
  have hL1_2 : 2 ≤ L1.length := hL1_s.1
  have hL1_0_far_v : R < ‖L1[0]'(by omega) - z_v‖ := by
    have htri : dist z_u z_v ≤ dist z_u (L1[0]'(by omega)) +
        dist (L1[0]'(by omega)) z_v := dist_triangle _ _ _
    rw [dist_comm z_u (L1[0]'(by omega)), dist_eq_norm (L1[0]'(by omega)) z_u,
      dist_eq_norm (L1[0]'(by omega)) z_v, hL1_0] at htri
    dsimp [R] at htri ⊢; linarith
  have hL1r_s := isSimplePolyline_reverse hL1_s
  have hL1r_0 : ‖L1.reverse[0]'(by simp; omega) - z_v‖ ≤ R := by
    simp only [List.getElem_reverse, Nat.sub_zero, hL1_last, hL0_last, hp_v]; exact le_refl R
  have hL1r_last :
      R < ‖L1.reverse[L1.reverse.length - 1]'(by simp; omega) - z_v‖ := by
    simp only [List.getElem_reverse, List.length_reverse]
    have hidx : L1.length - 1 - (L1.length - 1) = 0 := Nat.sub_self _
    simp only [hidx]; exact hL1_0_far_v
  obtain ⟨L2r, hL2r_s, hL2r_0, hL2r_last, hL2r_sub, hL2r_out_v⟩ :=
    clip_simple_polyline_from_ball hL1r_s hR_pos hL1r_0 hL1r_last
  let L2 := L2r.reverse
  have hL2_s : IsSimplePolyline L2 := isSimplePolyline_reverse hL2r_s
  have hL2_2 : 2 ≤ L2.length := hL2_s.1
  have hL2_len : L2.length = L2r.length := List.length_reverse
  have hL2_0_eq : L2[0]'(by omega) = L1[0]'(by omega) := by
    simp only [L2, List.getElem_reverse, Nat.sub_zero, hL2r_last, List.length_reverse]
    have hidx : L1.length - 1 - (L1.length - 1) = 0 := Nat.sub_self _
    simp only [hidx]
  have hL2_0 : ‖L2[0]'(by omega) - z_u‖ = R := by rw [hL2_0_eq]; exact hL1_0
  have hL2_last : ‖L2[L2.length - 1]'(by omega) - z_v‖ = R := by
    simp only [L2, List.getElem_reverse, List.length_reverse]
    have hidx : L2r.length - 1 - (L2r.length - 1) = 0 := Nat.sub_self _
    simp only [hidx]; exact hL2r_0
  have hL2_U : polyRange L2 ⊆ U := by
    intro x hx
    rw [polyRange_reverse] at hx
    have hx1 := hL2r_sub x hx
    rw [polyRange_reverse] at hx1
    exact hL0_U (hL1_sub x hx1)
  have hL2_ge_u : ∀ x ∈ polyRange L2, R ≤ ‖x - z_u‖ := by
    intro x hx
    rw [polyRange_reverse] at hx
    have hx1 := hL2r_sub x hx
    rw [polyRange_reverse] at hx1
    rcases Set.mem_iUnion.mp hx1 with ⟨⟨j, hj⟩, ⟨t, ht, rfl⟩⟩
    by_cases hj0 : j = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hj0
      rw [seg_zero]; exact le_of_eq hL1_0.symm
    · apply le_of_lt
      exact hL1_out_u j (by omega) t ht (fun hj' ↦ by
        rcases eq_or_lt_of_le ht.1 with ht0 | ht0
        · exact (hj0 ⟨hj', ht0.symm⟩).elim
        · exact ht0)
  have hL2_ge_v : ∀ x ∈ polyRange L2, R ≤ ‖x - z_v‖ := by
    intro x hx
    rw [polyRange_reverse] at hx
    rcases Set.mem_iUnion.mp hx with ⟨⟨j, hj⟩, ⟨t, ht, rfl⟩⟩
    by_cases hj0 : j = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hj0
      rw [seg_zero]; exact le_of_eq hL2r_0.symm
    · apply le_of_lt
      exact hL2r_out_v j (by omega) t ht (fun hj' ↦ by
        rcases eq_or_lt_of_le ht.1 with ht0 | ht0
        · exact (hj0 ⟨hj', ht0.symm⟩).elim
        · exact ht0)
  -- `L2` meets `closedBall z_u R` only at `L2[0]`, and `closedBall z_v R` only at `L2[last]`.
  have hL2_only_u : ∀ (j : ℕ) (hj : j + 1 < L2.length), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (j = 0 → 0 < t) → R < ‖seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t - z_u‖ := by
    intro j hj t ht hpos
    have hmem : seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t ∈ polyRange L2 :=
      Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, ⟨t, ht, rfl⟩⟩
    have hge := hL2_ge_u _ hmem
    rcases eq_or_lt_of_le hge with heq | hlt
    · exfalso
      have hmem1 : seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t ∈ polyRange L1 := by
        rw [polyRange_reverse] at hmem
        have := hL2r_sub _ hmem
        rwa [polyRange_reverse] at this
      rcases Set.mem_iUnion.mp hmem1 with ⟨⟨m, hm⟩, ⟨s, hs, hms⟩⟩
      have hms0 : m = 0 ∧ s = 0 := by
        by_contra hne
        have hgt := hL1_out_u m (by omega) s hs (fun hm0 ↦ by
          rcases eq_or_lt_of_le hs.1 with hs0 | hs0
          · exact (hne ⟨hm0, hs0.symm⟩).elim
          · exact hs0)
        rw [hms] at hgt; linarith
      obtain ⟨rfl, rfl⟩ := hms0
      have hx_eq : seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t = L2[0]'(by omega) := by
        rw [← hms, seg_zero, hL2_0_eq]
      cases j with
      | zero =>
        have ht0 : 0 < t := hpos rfl
        have := segPath_injective (hL2_s.2.1 0 hj)
          (a₁ := ⟨t, ht⟩) (a₂ := 0) (by simpa [segPath] using hx_eq)
        have h0 : t = 0 := congrArg Subtype.val this
        linarith
      | succ j' =>
        cases j' with
        | zero =>
          have hx_in0 : L2[0]'(by omega) ∈ segSet (L2[0]'(by omega)) (L2[1]'(by omega)) :=
            ⟨0, ⟨le_refl 0, zero_le_one⟩, seg_zero _ _⟩
          have hx_in1 : L2[0]'(by omega) ∈ segSet (L2[1]'(by omega)) (L2[2]'hj) :=
            ⟨t, ht, hx_eq⟩
          exact hL2_s.2.1 0 (by omega) (hL2_s.adj_seg_inter 0 hj hx_in0 hx_in1)
        | succ j'' =>
          have hdisj := hL2_s.2.2.2 0 (j'' + 2) (by omega) hj (by omega)
          have hx_in0 : L2[0]'(by omega) ∈ segSet (L2[0]'(by omega)) (L2[1]'(by omega)) :=
            ⟨0, ⟨le_refl 0, zero_le_one⟩, seg_zero _ _⟩
          have hx_inj : L2[0]'(by omega) ∈
              segSet (L2[j'' + 2]'(by omega)) (L2[j'' + 2 + 1]'hj) := ⟨t, ht, hx_eq⟩
          exact Set.disjoint_left.mp hdisj hx_in0 hx_inj
    · exact hlt
  have hL2_only_v : ∀ (j : ℕ) (hj : j + 1 < L2.length), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (j + 2 = L2.length → t < 1) →
      R < ‖seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t - z_v‖ := by
    intro j hj t ht hlt1
    have hidx : L2.length - 2 - j + 1 < L2r.length := by omega
    have h1 : L2r.length - 1 - j = L2.length - 2 - j + 1 := by omega
    have h2 : L2r.length - 1 - (j + 1) = L2.length - 2 - j := by omega
    have hseg : seg (L2[j]'(Nat.lt_of_succ_lt hj)) (L2[j + 1]'hj) t =
        seg (L2r[L2.length - 2 - j]'(Nat.lt_of_succ_lt hidx)) (L2r[L2.length - 2 - j + 1]'hidx)
          (1 - t) := by
      simp only [L2, List.getElem_reverse, h1, h2, seg_symm]
    rw [hseg]
    exact hL2r_out_v (L2.length - 2 - j) hidx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (fun h0 ↦ by linarith [hlt1 (by omega)])
  exact prepend_append_radial_stubs hr hsep hL2_s hL2_0 hL2_last hL2_U
    hL2_ge_u hL2_ge_v hL2_only_u hL2_only_v

/-- Helper: positive minimum distance between two disjoint compact sets in `ℂ`. -/
theorem exists_pos_dist_of_disjoint_compact {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hdisj : Disjoint A B) :
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · have hAB : IsCompact (A ×ˢ B) := hA.prod hB
      have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ dist p.1 p.2) (A ×ˢ B) :=
        continuous_dist.continuousOn
      obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := hAB.exists_isMinOn (hAne.prod hBne) hcont
      have hne : a₀ ≠ b₀ := fun heq ↦ Set.disjoint_left.mp hdisj ha₀ (heq ▸ hb₀)
      exact ⟨dist a₀ b₀, dist_pos.mpr hne, fun a ha b hb ↦ hmin (Set.mk_mem_prod ha hb)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBne; subst hBne; exact ⟨1, one_pos, by simp⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne; exact ⟨1, one_pos, by simp⟩

end PolylineTubes

end

end Papers.arxiv_2403_04905
