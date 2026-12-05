module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13340.PlanarEdgeBound

/-!
# Bounded Convex Polygon Geometry and Relative-Interior Contact Bound (Section 4)

Helper module for `Papers.arxiv_2402_13340.LineSeparation`, implementing the unified
bounding-box + half-plane polygon model `polySet M H`, relative-interior edge pruning
(`exists_pruned_subset`), edge parameterization (`edgeParam_interval_of_relint_nonempty`),
and the planar contact-graph bound (`relint_contact_lines_le_three_mul_sub_six`) via
`disjoint_interior_convex_contact_bound`.

## Main definitions

* `Papers.arxiv_2402_13340.HalfPlane2D`: unit-normal closed half-planes in `ℝ²`.
* `Papers.arxiv_2402_13340.polySet`, `Papers.arxiv_2402_13340.polyOpen`: closed and open
  bounded convex polygons inside `[-M, M]²`.
* `Papers.arxiv_2402_13340.polyEdge`, `Papers.arxiv_2402_13340.edgeRelint`: polygon edges and
  their 1D relative interiors.

## Main results

* `Papers.arxiv_2402_13340.exists_pruned_subset`: removing empty-`edgeRelint` half-planes
  preserves `polySet M H` and `polyOpen M H`.
* `Papers.arxiv_2402_13340.relint_contact_lines_le_three_mul_sub_six`: if every active non-box
  half-plane of `m ≥ 3` interior-disjoint polygons meets another polygon in its relative interior,
  their canonical lines number at most `3 * m - 6` and strictly separate all polygon interiors.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Part 1: Unit-Normal Half-Planes and Bounded Convex Polygons -/

/-- A closed half-plane `{ p : Point | a * p₀ + b * p₁ ≤ c }` with unit normal `a² + b² = 1`. -/
structure HalfPlane2D where
  /-- First coordinate of the unit outward normal. -/
  a : ℝ
  /-- Second coordinate of the unit outward normal. -/
  b : ℝ
  /-- Right-hand side offset of the half-plane inequality. -/
  c : ℝ
  /-- Unit-length condition `a² + b² = 1` on the outward normal. -/
  norm_sq : a ^ 2 + b ^ 2 = 1

lemma HalfPlane2D.ext_iff {h₁ h₂ : HalfPlane2D} :
    h₁ = h₂ ↔ h₁.a = h₂.a ∧ h₁.b = h₂.b ∧ h₁.c = h₂.c := by
  cases h₁; cases h₂; simp

/-- Signed distance functional `a * p₀ + b * p₁ - c` for a unit-normal half-plane. -/
@[expose] def HalfPlane2D.eval (h : HalfPlane2D) (p : Point) : ℝ :=
  h.a * p 0 + h.b * p 1 - h.c

theorem HalfPlane2D.eval_eq (h : HalfPlane2D) (p : Point) :
    h.eval p = h.a * p 0 + h.b * p 1 - h.c := rfl

/-- Unit outward normal vector `(a, b)` of a half-plane. -/
@[expose] noncomputable def HalfPlane2D.normal (h : HalfPlane2D) : Point := pt h.a h.b

/-- Unit tangent vector `(-b, a)` obtained by rotating the outward normal by `+π/2`. -/
@[expose] noncomputable def HalfPlane2D.tangent (h : HalfPlane2D) : Point := pt (-h.b) h.a

/-- Opposite half-plane `(-a, -b, -c)` bounded by the same line. -/
@[expose] def HalfPlane2D.neg (h : HalfPlane2D) : HalfPlane2D :=
  ⟨-h.a, -h.b, -h.c, by rw [neg_sq, neg_sq]; exact h.norm_sq⟩

theorem HalfPlane2D.neg_a (h : HalfPlane2D) : h.neg.a = -h.a := rfl

theorem HalfPlane2D.neg_b (h : HalfPlane2D) : h.neg.b = -h.b := rfl

theorem HalfPlane2D.neg_c (h : HalfPlane2D) : h.neg.c = -h.c := rfl

/-- Parallel translate of half-plane `h` with offset replaced by `c'`. -/
@[expose] def HalfPlane2D.withC (h : HalfPlane2D) (c' : ℝ) : HalfPlane2D :=
  ⟨h.a, h.b, c', h.norm_sq⟩

theorem HalfPlane2D.withC_a (h : HalfPlane2D) (c' : ℝ) : (h.withC c').a = h.a := rfl

theorem HalfPlane2D.withC_b (h : HalfPlane2D) (c' : ℝ) : (h.withC c').b = h.b := rfl

theorem HalfPlane2D.withC_c (h : HalfPlane2D) (c' : ℝ) : (h.withC c').c = c' := rfl

lemma HalfPlane2D.ne_zero (h : HalfPlane2D) : h.a ≠ 0 ∨ h.b ≠ 0 := by
  by_contra h0; push Not at h0
  have := h.norm_sq; rw [h0.1, h0.2] at this; norm_num at this

lemma HalfPlane2D.norm_normal (h : HalfPlane2D) : ‖h.normal‖ = 1 := by
  have hsq : ‖h.normal‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, HalfPlane2D.normal, pt_zero,
      pt_one, h.norm_sq]
  nlinarith [norm_nonneg h.normal]

lemma HalfPlane2D.norm_tangent (h : HalfPlane2D) : ‖h.tangent‖ = 1 := by
  have hsq : ‖h.tangent‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, HalfPlane2D.tangent, pt_zero,
      pt_one, neg_sq]
    have := h.norm_sq; linarith
  nlinarith [norm_nonneg h.tangent]

lemma HalfPlane2D.eval_neg (h : HalfPlane2D) (p : Point) :
    h.neg.eval p = -h.eval p := by
  simp only [HalfPlane2D.eval, HalfPlane2D.neg]; ring

lemma HalfPlane2D.eval_withC (h : HalfPlane2D) (c' : ℝ) (p : Point) :
    (h.withC c').eval p = h.eval p + (h.c - c') := by
  simp only [HalfPlane2D.eval, HalfPlane2D.withC]; ring

lemma HalfPlane2D.eval_aff (h : HalfPlane2D) {u v : ℝ} (huv : u + v = 1) (p q : Point) :
    h.eval (u • p + v • q) = u * h.eval p + v * h.eval q := by
  simp only [HalfPlane2D.eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination h.c * huv

lemma HalfPlane2D.eval_add_smul (h : HalfPlane2D) (p v : Point) (t : ℝ) :
    h.eval (p + t • v) = h.eval p + t * (h.a * v 0 + h.b * v 1) := by
  simp only [HalfPlane2D.eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma HalfPlane2D.eval_add_tangent (h : HalfPlane2D) (p : Point) (t : ℝ) :
    h.eval (p + t • h.tangent) = h.eval p := by
  rw [h.eval_add_smul]; simp only [HalfPlane2D.tangent, pt_zero, pt_one]; ring

lemma HalfPlane2D.eval_add_normal (h : HalfPlane2D) (p : Point) (t : ℝ) :
    h.eval (p + t • h.normal) = h.eval p + t := by
  rw [h.eval_add_smul]; simp only [HalfPlane2D.normal, pt_zero, pt_one]
  linear_combination t * h.norm_sq

lemma HalfPlane2D.abs_eval_sub_le (h : HalfPlane2D) (p q : Point) :
    |h.eval p - h.eval q| ≤ dist p q := by
  have h1 : h.eval p - h.eval q = h.a * (p 0 - q 0) + h.b * (p 1 - q 1) := by
    simp only [HalfPlane2D.eval]; ring
  rw [h1, dist_eq_norm]
  have hsq : (h.a * (p 0 - q 0) + h.b * (p 1 - q 1)) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (h.a * (p 1 - q 1) - h.b * (p 0 - q 0)), h.norm_sq]
  have hle : |h.a * (p 0 - q 0) + h.b * (p 1 - q 1)| ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (h.a * (p 0 - q 0) + h.b * (p 1 - q 1)), norm_nonneg (p - q)]

lemma HalfPlane2D.continuous_eval (h : HalfPlane2D) : Continuous h.eval := by
  rw [Metric.continuous_iff]
  intro p ε hε
  exact ⟨ε, hε, fun q hq ↦ lt_of_le_of_lt (by simpa [Real.dist_eq] using h.abs_eval_sub_le q p) hq⟩

lemma HalfPlane2D.eq_or_eq_neg_of_det_zero {h₁ h₂ : HalfPlane2D}
    (hdet : h₁.a * h₂.b - h₁.b * h₂.a = 0) {p : Point}
    (hp1 : h₁.eval p = 0) (hp2 : h₂.eval p = 0) : h₁ = h₂ ∨ h₁ = h₂.neg := by
  have hdot_sq : (h₁.a * h₂.a + h₁.b * h₂.b) ^ 2 = 1 := by
    have h1 := h₁.norm_sq; have h2 := h₂.norm_sq
    nlinarith [sq_nonneg (h₁.a * h₂.b - h₁.b * h₂.a)]
  have hdot : h₁.a * h₂.a + h₁.b * h₂.b = 1 ∨ h₁.a * h₂.a + h₁.b * h₂.b = -1 := by
    have hfac : (h₁.a * h₂.a + h₁.b * h₂.b - 1) * (h₁.a * h₂.a + h₁.b * h₂.b + 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  rcases hdot with hpos | hneg
  · left
    have ha : h₁.a = h₂.a := by
      nlinarith [h₁.norm_sq, h₂.norm_sq, sq_nonneg (h₁.a - h₂.a), sq_nonneg (h₁.b - h₂.b)]
    have hb : h₁.b = h₂.b := by
      nlinarith [h₁.norm_sq, h₂.norm_sq, sq_nonneg (h₁.a - h₂.a), sq_nonneg (h₁.b - h₂.b)]
    have hc : h₁.c = h₂.c := by
      simp only [HalfPlane2D.eval] at hp1 hp2; rw [ha, hb] at hp1; linarith
    exact HalfPlane2D.ext_iff.mpr ⟨ha, hb, hc⟩
  · right
    have ha : h₁.a = -h₂.a := by
      nlinarith [h₁.norm_sq, h₂.norm_sq, sq_nonneg (h₁.a + h₂.a), sq_nonneg (h₁.b + h₂.b)]
    have hb : h₁.b = -h₂.b := by
      nlinarith [h₁.norm_sq, h₂.norm_sq, sq_nonneg (h₁.a + h₂.a), sq_nonneg (h₁.b + h₂.b)]
    have hc : h₁.c = -h₂.c := by
      simp only [HalfPlane2D.eval] at hp1 hp2; rw [ha, hb] at hp1; linarith
    exact HalfPlane2D.ext_iff.mpr ⟨ha, hb, hc⟩

/-- Canonical `Line2D` associated to a unit-normal half-plane (identifying `h` and `h.neg`). -/
noncomputable def HalfPlane2D.canonLine (h : HalfPlane2D) : Line2D :=
  if 0 < h.a ∨ (h.a = 0 ∧ 0 < h.b) then ⟨h.a, h.b, h.c, h.ne_zero⟩
  else ⟨-h.a, -h.b, -h.c, by
    rcases h.ne_zero with ha | hb
    · exact Or.inl (neg_ne_zero.mpr ha)
    · exact Or.inr (neg_ne_zero.mpr hb)⟩

lemma HalfPlane2D.canonLine_eval_eq (h : HalfPlane2D) (p : Point) :
    h.canonLine.eval p = h.eval p ∨ h.canonLine.eval p = -h.eval p := by
  unfold canonLine
  split_ifs
  · left; rfl
  · right; simp only [Line2D.eval_eq, HalfPlane2D.eval]; ring

lemma HalfPlane2D.canonLine_eval_mul (h : HalfPlane2D) (p q : Point) :
    h.canonLine.eval p * h.canonLine.eval q = h.eval p * h.eval q := by
  unfold canonLine
  split_ifs
  · rfl
  · simp only [Line2D.eval_eq, HalfPlane2D.eval]; ring

lemma HalfPlane2D.canonLine_eq_iff {h₁ h₂ : HalfPlane2D} :
    h₁.canonLine = h₂.canonLine ↔ h₁ = h₂ ∨ h₁ = h₂.neg := by
  constructor
  · intro heq
    unfold canonLine at heq
    split_ifs at heq with c1 c2 c2
    · left; exact HalfPlane2D.ext_iff.mpr ⟨congr_arg Line2D.a heq, congr_arg Line2D.b heq,
        congr_arg Line2D.c heq⟩
    · right; exact HalfPlane2D.ext_iff.mpr ⟨congr_arg Line2D.a heq, congr_arg Line2D.b heq,
        congr_arg Line2D.c heq⟩
    · right
      have ha : h₁.a = -h₂.a := by have := congr_arg Line2D.a heq; dsimp at this; linarith
      have hb : h₁.b = -h₂.b := by have := congr_arg Line2D.b heq; dsimp at this; linarith
      have hc : h₁.c = -h₂.c := by have := congr_arg Line2D.c heq; dsimp at this; linarith
      exact HalfPlane2D.ext_iff.mpr ⟨ha, hb, hc⟩
    · left
      have ha : h₁.a = h₂.a := by have := congr_arg Line2D.a heq; dsimp at this; linarith
      have hb : h₁.b = h₂.b := by have := congr_arg Line2D.b heq; dsimp at this; linarith
      have hc : h₁.c = h₂.c := by have := congr_arg Line2D.c heq; dsimp at this; linarith
      exact HalfPlane2D.ext_iff.mpr ⟨ha, hb, hc⟩
  · rintro (rfl | rfl)
    · rfl
    · unfold canonLine HalfPlane2D.neg
      have hne := h₂.ne_zero
      by_cases c : 0 < h₂.a ∨ (h₂.a = 0 ∧ 0 < h₂.b)
      · have nc : ¬ (0 < -h₂.a ∨ (-h₂.a = 0 ∧ 0 < -h₂.b)) := by
          rcases c with ha | ⟨ha, hb⟩
          · push Not; exact ⟨by linarith, fun h0 ↦ by linarith⟩
          · push Not; exact ⟨by linarith, fun _ ↦ by linarith⟩
        simp only [c, nc, ↓reduceIte, neg_neg]
      · have c' : 0 < -h₂.a ∨ (-h₂.a = 0 ∧ 0 < -h₂.b) := by
          push Not at c
          rcases lt_or_eq_of_le c.1 with hlt | heq
          · left; linarith
          · right; refine ⟨by linarith, ?_⟩
            have hb_le := c.2 heq
            have hb_ne : h₂.b ≠ 0 := by
              rcases hne with ha | hb
              · exact absurd heq ha
              · exact hb
            exact lt_of_le_of_ne (by linarith) (by intro h; exact hb_ne (by linarith))
        simp only [c, c', ↓reduceIte]

/-- Normalize a nonzero planar vector `(a, b)` and threshold `c` to a unit-normal `HalfPlane2D`. -/
noncomputable def mkUnitHalfPlane (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) : HalfPlane2D :=
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by rcases hne with ha | hb <;> positivity)
  ⟨a / r, b / r, c / r, by
    have hsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hr.ne']; linarith⟩

lemma mkUnitHalfPlane_eval (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) (p : Point) :
    (mkUnitHalfPlane a b c hne).eval p =
      (a * p 0 + b * p 1 - c) / Real.sqrt (a ^ 2 + b ^ 2) := by
  simp only [mkUnitHalfPlane, HalfPlane2D.eval]; ring

/-- The 4 bounding-box half-planes `|x| ≤ M, |y| ≤ M`. -/
noncomputable def boxHPs (M : ℝ) : Finset HalfPlane2D := by
  classical
  exact {⟨1, 0, M, by norm_num⟩, ⟨-1, 0, M, by norm_num⟩,
    ⟨0, 1, M, by norm_num⟩, ⟨0, -1, M, by norm_num⟩}

/-- All constraints defining the bounded convex polygon `polySet M H`. -/
noncomputable def allHPs (M : ℝ) (H : Finset HalfPlane2D) : Finset HalfPlane2D := by
  classical exact H ∪ boxHPs M

lemma mem_allHPs_iff {M : ℝ} {H : Finset HalfPlane2D} {h : HalfPlane2D} :
    h ∈ allHPs M H ↔ h ∈ H ∨ h ∈ boxHPs M := by
  classical
  simp only [allHPs, Finset.mem_union]

lemma mem_allHPs_of_mem {M : ℝ} {H : Finset HalfPlane2D} {h : HalfPlane2D}
    (hh : h ∈ H) : h ∈ allHPs M H :=
  mem_allHPs_iff.mpr (Or.inl hh)

lemma mem_allHPs_of_box {M : ℝ} {H : Finset HalfPlane2D} {h : HalfPlane2D}
    (hh : h ∈ boxHPs M) : h ∈ allHPs M H :=
  mem_allHPs_iff.mpr (Or.inr hh)

/-- Bounded closed convex polygon `[-M, M]² ∩ ⋂_{h ∈ H} {h.eval ≤ 0}`. -/
@[expose] def polySet (M : ℝ) (H : Finset HalfPlane2D) : Set Point :=
  {p : Point | ∀ h ∈ allHPs M H, h.eval p ≤ 0}

theorem mem_polySet_iff {M : ℝ} {H : Finset HalfPlane2D} {p : Point} :
    p ∈ polySet M H ↔ ∀ h ∈ allHPs M H, h.eval p ≤ 0 := Iff.rfl

/-- Open interior `(-M, M)² ∩ ⋂_{h ∈ H} {h.eval < 0}` of `polySet M H`. -/
@[expose] def polyOpen (M : ℝ) (H : Finset HalfPlane2D) : Set Point :=
  {p : Point | ∀ h ∈ allHPs M H, h.eval p < 0}

/-- Boundary edge `polySet M H ∩ {h.eval = 0}`. -/
@[expose] def polyEdge (M : ℝ) (H : Finset HalfPlane2D) (h : HalfPlane2D) : Set Point :=
  {p : Point | p ∈ polySet M H ∧ h.eval p = 0}

/-- Relative interior of the edge along `h`: points `p ∈ polyEdge M H h` admitting a symmetric
open tangent segment `p + (-ε, ε) • h.tangent ⊆ polySet M H`. -/
@[expose] def edgeRelint (M : ℝ) (H : Finset HalfPlane2D) (h : HalfPlane2D) : Set Point :=
  {p : Point | p ∈ polyEdge M H h ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
    p + t • h.tangent ∈ polySet M H}

lemma mem_polySet_iff_box (M : ℝ) (H : Finset HalfPlane2D) (p : Point) :
    p ∈ polySet M H ↔ |p 0| ≤ M ∧ |p 1| ≤ M ∧ ∀ h ∈ H, h.eval p ≤ 0 := by
  classical
  simp only [polySet, allHPs, boxHPs, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, abs_le]
  constructor
  · intro hall
    have h1 := hall ⟨1, 0, M, by norm_num⟩ (Or.inr (Or.inl rfl))
    have h2 := hall ⟨-1, 0, M, by norm_num⟩ (Or.inr (Or.inr (Or.inl rfl)))
    have h3 := hall ⟨0, 1, M, by norm_num⟩ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h4 := hall ⟨0, -1, M, by norm_num⟩ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [HalfPlane2D.eval] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      fun h hh ↦ hall h (Or.inl hh)⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hH⟩ h (hh | rfl | rfl | rfl | rfl)
    · exact hH h hh
    · simp only [HalfPlane2D.eval]; linarith
    · simp only [HalfPlane2D.eval]; linarith
    · simp only [HalfPlane2D.eval]; linarith
    · simp only [HalfPlane2D.eval]; linarith

lemma mem_polyOpen_iff_box (M : ℝ) (H : Finset HalfPlane2D) (p : Point) :
    p ∈ polyOpen M H ↔ |p 0| < M ∧ |p 1| < M ∧ ∀ h ∈ H, h.eval p < 0 := by
  classical
  simp only [polyOpen, allHPs, boxHPs, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, abs_lt]
  constructor
  · intro hall
    have h1 := hall ⟨1, 0, M, by norm_num⟩ (Or.inr (Or.inl rfl))
    have h2 := hall ⟨-1, 0, M, by norm_num⟩ (Or.inr (Or.inr (Or.inl rfl)))
    have h3 := hall ⟨0, 1, M, by norm_num⟩ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h4 := hall ⟨0, -1, M, by norm_num⟩ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [HalfPlane2D.eval] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      fun h hh ↦ hall h (Or.inl hh)⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hH⟩ h (hh | rfl | rfl | rfl | rfl)
    · exact hH h hh
    · simp only [HalfPlane2D.eval]; linarith
    · simp only [HalfPlane2D.eval]; linarith
    · simp only [HalfPlane2D.eval]; linarith
    · simp only [HalfPlane2D.eval]; linarith

lemma polyOpen_subset_polySet (M : ℝ) (H : Finset HalfPlane2D) :
    polyOpen M H ⊆ polySet M H :=
  fun _ hp h hh ↦ (hp h hh).le

lemma polySet_anti {M : ℝ} {H₁ H₂ : Finset HalfPlane2D} (hsub : H₁ ⊆ H₂) :
    polySet M H₂ ⊆ polySet M H₁ := by
  classical
  intro p hp h hh
  exact hp h (Finset.union_subset_union_left hsub hh)

lemma polyOpen_anti {M : ℝ} {H₁ H₂ : Finset HalfPlane2D} (hsub : H₁ ⊆ H₂) :
    polyOpen M H₂ ⊆ polyOpen M H₁ := by
  classical
  intro p hp h hh
  exact hp h (Finset.union_subset_union_left hsub hh)

lemma convex_polySet (M : ℝ) (H : Finset HalfPlane2D) : Convex ℝ (polySet M H) := by
  intro p hp q hq u v hu hv huv h hh
  rw [h.eval_aff huv]
  nlinarith [hp h hh, hq h hh]

lemma isClosed_polySet (M : ℝ) (H : Finset HalfPlane2D) : IsClosed (polySet M H) := by
  have heq : polySet M H = ⋂ h ∈ allHPs M H, {p : Point | h.eval p ≤ 0} := by
    ext p; simp [polySet]
  rw [heq]
  exact isClosed_biInter fun h _ ↦ isClosed_le h.continuous_eval continuous_const

lemma isCompact_polySet {M : ℝ} (hM : 0 ≤ M) (H : Finset HalfPlane2D) :
    IsCompact (polySet M H) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Point) (2 * M))
    (isClosed_polySet M H) fun p hp ↦ ?_
  obtain ⟨hx, hy, _⟩ := (mem_polySet_iff_box M H p).mp hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    have h1 : |p 0| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (p 0)]
    have h2 : |p 1| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (p 1)]
    nlinarith
  nlinarith [norm_nonneg p]

lemma isOpen_polyOpen (M : ℝ) (H : Finset HalfPlane2D) : IsOpen (polyOpen M H) := by
  have heq : polyOpen M H = ⋂ h ∈ allHPs M H, {p : Point | h.eval p < 0} := by
    ext p; simp [polyOpen]
  rw [heq]
  exact (allHPs M H).finite_toSet.isOpen_biInter fun h _ ↦
    isOpen_lt h.continuous_eval continuous_const

lemma interior_polySet_eq (M : ℝ) (H : Finset HalfPlane2D) :
    interior (polySet M H) = polyOpen M H := by
  apply Set.Subset.antisymm
  · intro p hp h hh
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hz : p + (ε / 2) • h.normal ∈ polySet M H := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), h.norm_normal, mul_one]
      linarith
    have hle := hz h hh
    rw [h.eval_add_normal] at hle
    linarith
  · exact interior_maximal (polyOpen_subset_polySet M H) (isOpen_polyOpen M H)

lemma polyOpen_inter_polySet_empty_of_disjoint {M : ℝ} {H₁ H₂ : Finset HalfPlane2D}
    (hne₁ : (polyOpen M H₁).Nonempty)
    (hdisj : Disjoint (polyOpen M H₁) (polyOpen M H₂)) :
    Disjoint (polySet M H₁) (polyOpen M H₂) := by
  obtain ⟨O, hO⟩ := hne₁
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyOpen M H₂) p hp₂
  let d := ‖O - p‖ + 1
  let t := min (1 / 2 : ℝ) (ε / (2 * d))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z := (1 - t) • p + t • O
  have hz₁ : z ∈ polyOpen M H₁ := fun h hh ↦ by
    rw [h.eval_aff (by ring)]; nlinarith [hp₁ h hh, hO h hh]
  have hz₂ : z ∈ polyOpen M H₂ := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - p = t • (O - p) := by ext c; fin_cases c <;> (simp [z]; ring)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hle1 : t ≤ ε / (2 * d) := min_le_right _ _
    have hle2 : ‖O - p‖ < d := by dsimp only [d]; linarith
    have hmul : t * d ≤ ε / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
    nlinarith [norm_nonneg (O - p)])
  exact Set.disjoint_left.mp hdisj hz₁ hz₂

lemma polySet_insert_box {M : ℝ} {H H' : Finset HalfPlane2D}
    {h : HalfPlane2D} (hb : h ∈ boxHPs M) (hH' : ∀ g, g ∈ H' ↔ g = h ∨ g ∈ H) :
    polySet M H' = polySet M H := by
  have hall : allHPs M H' = allHPs M H := by
    ext g; simp only [mem_allHPs_iff, hH']
    constructor
    · rintro ((rfl | hg) | hg)
      · exact Or.inr hb
      · exact Or.inl hg
      · exact Or.inr hg
    · rintro (hg | hg)
      · exact Or.inl (Or.inr hg)
      · exact Or.inr hg
  simp only [polySet, hall]

/-! ### Part 2: Edge Relative Interior, Half-Disks, and Redundancy Pruning -/

/-- If `p ∈ edgeRelint M H h` (`h ∈ allHPs M H`) and `(polyOpen M H).Nonempty`, then every OTHER
constraint `g ∈ allHPs M H` (`g ≠ h`) is strictly negative at `p`. -/
lemma eval_lt_zero_of_mem_edgeRelint {M : ℝ} {H : Finset HalfPlane2D} {h : HalfPlane2D}
    (hh : h ∈ allHPs M H) (hne : (polyOpen M H).Nonempty) {p : Point}
    (hp : p ∈ edgeRelint M H h) {g : HalfPlane2D} (hg : g ∈ allHPs M H) (hgh : g ≠ h) :
    g.eval p < 0 := by
  obtain ⟨⟨hpP, hph⟩, ε, hε, hseg⟩ := hp
  have hle : g.eval p ≤ 0 := hpP g hg
  refine lt_of_le_of_ne hle fun h0 ↦ ?_
  have hp_pos := hseg (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith) g hg
  have hp_neg := hseg (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) g hg
  rw [g.eval_add_smul, h0, zero_add] at hp_pos hp_neg
  have hdet : h.a * g.b - h.b * g.a = 0 := by
    simp only [HalfPlane2D.tangent, pt_zero, pt_one] at hp_pos hp_neg
    nlinarith
  rcases HalfPlane2D.eq_or_eq_neg_of_det_zero hdet hph h0 with rfl | hneg
  · exact hgh rfl
  · obtain ⟨O, hO⟩ := hne
    have h1 : h.eval O < 0 := hO h hh
    have h2 : g.eval O < 0 := hO g hg
    rw [hneg, HalfPlane2D.eval_neg] at h1
    linarith

/-- Half-disk lemma: at any point `p ∈ edgeRelint M H h` (`h ∈ allHPs M H`, nonempty interior),
a small open half-disk `B(p, ρ) ∩ {h.eval < 0}` lies entirely in `polyOpen M H`. -/
lemma exists_halfDisk_of_mem_edgeRelint {M : ℝ} {H : Finset HalfPlane2D} {h : HalfPlane2D}
    (hh : h ∈ allHPs M H) (hne : (polyOpen M H).Nonempty) {p : Point}
    (hp : p ∈ edgeRelint M H h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Point, dist z p < ρ → h.eval z < 0 → z ∈ polyOpen M H := by
  classical
  let others := (allHPs M H).erase h
  by_cases hemp : others.Nonempty
  · obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image others (fun g ↦ -g.eval p) hemp
    have hg₀_mem := Finset.mem_erase.mp hg₀
    have hρ : 0 < -g₀.eval p := neg_pos.mpr
      (eval_lt_zero_of_mem_edgeRelint hh hne hp hg₀_mem.2 hg₀_mem.1)
    refine ⟨-g₀.eval p, hρ, fun z hz hzh g hg ↦ ?_⟩
    by_cases hgh : g = h
    · rwa [hgh]
    · have hg_oth : g ∈ others := Finset.mem_erase.mpr ⟨hgh, hg⟩
      have hle := hmin g hg_oth
      have hlip := g.abs_eval_sub_le z p
      rw [abs_le] at hlip
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨1, zero_lt_one, fun z _ hzh g hg ↦ ?_⟩
    by_cases hgh : g = h
    · rwa [hgh]
    · exfalso; exact Finset.notMem_empty g (hemp ▸ Finset.mem_erase.mpr ⟨hgh, hg⟩)

/-- Conversely, if `p ∈ polyEdge M H h` and every other constraint `g ∈ allHPs M H` (`g ≠ h`) is
strictly negative at `p`, then `p ∈ edgeRelint M H h`. -/
lemma mem_edgeRelint_of_other_lt {M : ℝ} {H : Finset HalfPlane2D} {h : HalfPlane2D}
    {p : Point} (hp : p ∈ polyEdge M H h)
    (hoth : ∀ g ∈ allHPs M H, g ≠ h → g.eval p < 0) : p ∈ edgeRelint M H h := by
  classical
  let others := (allHPs M H).erase h
  refine ⟨hp, ?_⟩
  by_cases hemp : others.Nonempty
  · obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image others (fun g ↦ -g.eval p) hemp
    have hg₀_mem := Finset.mem_erase.mp hg₀
    have hε : 0 < -g₀.eval p := neg_pos.mpr (hoth g₀ hg₀_mem.2 hg₀_mem.1)
    refine ⟨-g₀.eval p, hε, fun t ht g hg ↦ ?_⟩
    by_cases hgh : g = h
    · rw [hgh, h.eval_add_tangent, hp.2]
    · have hle := hmin g (Finset.mem_erase.mpr ⟨hgh, hg⟩)
      have hdist : dist (p + t • h.tangent) p = |t| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, h.norm_tangent, mul_one]
      have hlip := g.abs_eval_sub_le (p + t • h.tangent) p
      rw [hdist, abs_le] at hlip
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨1, zero_lt_one, fun t _ g hg ↦ ?_⟩
    by_cases hgh : g = h
    · rw [hgh, h.eval_add_tangent, hp.2]
    · exfalso; exact Finset.notMem_empty g (hemp ▸ Finset.mem_erase.mpr ⟨hgh, hg⟩)

/-- **Redundancy deletion lemma**: if `(polyOpen M H).Nonempty` and `h ∈ H` has empty relative
interior `edgeRelint M H h = ∅`, then deleting `h` from `H` leaves both `polySet` and `polyOpen`
unchanged. -/
private lemma polySet_erase_eq_of_edgeRelint_empty [DecidableEq HalfPlane2D] {M : ℝ}
    {H : Finset HalfPlane2D} (hne : (polyOpen M H).Nonempty) {h : HalfPlane2D} (hh : h ∈ H)
    (hemp : edgeRelint M H h = ∅) :
    polySet M (H.erase h) = polySet M H ∧ polyOpen M (H.erase h) = polyOpen M H := by
  have hsub_set : polySet M H ⊆ polySet M (H.erase h) := polySet_anti (Finset.erase_subset h H)
  have hset_eq : polySet M (H.erase h) = polySet M H := by
    apply Set.Subset.antisymm _ hsub_set
    intro q hq g hg
    by_cases hgh : g = h
    · rw [hgh]
      by_contra hpos; push Not at hpos
      obtain ⟨O, hO⟩ := hne
      have hOh : h.eval O < 0 := hO h (mem_allHPs_of_mem hh)
      let t := (-h.eval O) / (h.eval q - h.eval O)
      have hden : 0 < h.eval q - h.eval O := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
      let p := (1 - t) • O + t • q
      have hph : h.eval p = 0 := by
        rw [h.eval_aff (by ring)]; dsimp only [t]; field_simp [hden.ne']; ring
      have hp_oth : ∀ g' ∈ allHPs M H, g' ≠ h → g'.eval p < 0 := by
        intro g' hg' hg'ne
        have hg'_er : g' ∈ allHPs M (H.erase h) := by
          rcases mem_allHPs_iff.mp hg' with h1 | h2
          · exact mem_allHPs_of_mem (Finset.mem_erase.mpr ⟨hg'ne, h1⟩)
          · exact mem_allHPs_of_box h2
        rw [g'.eval_aff (by ring)]
        nlinarith [hO g' hg', hq g' hg'_er]
      have hp_set : p ∈ polySet M H := fun g' hg' ↦ by
        by_cases h' : g' = h
        · rw [h', hph]
        · exact (hp_oth g' hg' h').le
      have hp_rel : p ∈ edgeRelint M H h := mem_edgeRelint_of_other_lt ⟨hp_set, hph⟩ hp_oth
      rw [hemp] at hp_rel; exact hp_rel
    · apply hq
      rcases mem_allHPs_iff.mp hg with h1 | h2
      · exact mem_allHPs_of_mem (Finset.mem_erase.mpr ⟨hgh, h1⟩)
      · exact mem_allHPs_of_box h2
  refine ⟨hset_eq, ?_⟩
  rw [← interior_polySet_eq, ← interior_polySet_eq, hset_eq]

/-- Prune any `H : Finset HalfPlane2D` with nonempty interior to a subset `H' ⊆ H` having the
same `polySet` and `polyOpen` where every `h ∈ H'` has nonempty `edgeRelint M H' h`. -/
lemma exists_pruned_subset {M : ℝ} (H : Finset HalfPlane2D)
    (hne : (polyOpen M H).Nonempty) :
    ∃ H' : Finset HalfPlane2D, H' ⊆ H ∧
      polySet M H' = polySet M H ∧ polyOpen M H' = polyOpen M H ∧
      ∀ h ∈ H', (edgeRelint M H' h).Nonempty := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases hall : ∀ h ∈ H, (edgeRelint M H h).Nonempty
    · exact ⟨H, Finset.Subset.rfl, rfl, rfl, hall⟩
    · push Not at hall
      obtain ⟨h, hh, hemp⟩ := hall
      have ⟨hset, hopen⟩ := polySet_erase_eq_of_edgeRelint_empty hne hh hemp
      have hcard_lt : (H.erase h).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem hh
      obtain ⟨H', hsub, hset', hopen', hall'⟩ :=
        ih (H.erase h).card hcard_lt (H.erase h) (hopen ▸ hne) rfl
      exact ⟨H', hsub.trans (Finset.erase_subset h H), hset'.trans hset, hopen'.trans hopen, hall'⟩

/-- Signed coordinate along the tangent line of `h`: `p = (h.c + h.eval p) • n + sParam h p • t`. -/
@[expose] def sParam (h : HalfPlane2D) (p : Point) : ℝ := -h.b * p 0 + h.a * p 1

/-- Point `h.c • h.normal + s • h.tangent` on the bounding line `{h.eval = 0}`. -/
@[expose] noncomputable def linePt (h : HalfPlane2D) (s : ℝ) : Point :=
  h.c • h.normal + s • h.tangent

lemma eval_linePt (h : HalfPlane2D) (s : ℝ) : h.eval (linePt h s) = 0 := by
  simp only [linePt, HalfPlane2D.eval, HalfPlane2D.normal, HalfPlane2D.tangent, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  linear_combination h.c * h.norm_sq

lemma sParam_linePt (h : HalfPlane2D) (s : ℝ) : sParam h (linePt h s) = s := by
  simp only [sParam, linePt, HalfPlane2D.normal, HalfPlane2D.tangent, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  linear_combination s * h.norm_sq

lemma linePt_sParam_eq (h : HalfPlane2D) {p : Point} (hp : h.eval p = 0) :
    linePt h (sParam h p) = p := by
  have hc : h.a * p 0 + h.b * p 1 = h.c := by simp only [HalfPlane2D.eval] at hp; linarith
  ext k; fin_cases k
  · change h.c * h.a + (-h.b * p 0 + h.a * p 1) * (-h.b) = p 0
    rw [← hc]; linear_combination (p 0) * h.norm_sq
  · change h.c * h.b + (-h.b * p 0 + h.a * p 1) * h.a = p 1
    rw [← hc]; linear_combination (p 1) * h.norm_sq

lemma linePt_add (h : HalfPlane2D) (s t : ℝ) :
    linePt h (s + t) = linePt h s + t • h.tangent := by
  simp only [linePt, add_smul, add_assoc]

lemma sParam_add_tangent (h : HalfPlane2D) (p : Point) (t : ℝ) :
    sParam h (p + t • h.tangent) = sParam h p + t := by
  simp only [sParam, HalfPlane2D.tangent, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    pt_zero, pt_one]
  linear_combination t * h.norm_sq

/-- If `(edgeRelint M H h).Nonempty` and `0 ≤ M`, then `polyEdge M H h` corresponds to a compact
nondegenerate interval `[s_min, s_max]` (`s_min < s_max`), with `edgeRelint M H h` corresponding
precisely to the open interval `(s_min, s_max)`. -/
lemma edgeParam_interval_of_relint_nonempty {M : ℝ}
    {H : Finset HalfPlane2D} {h : HalfPlane2D} (hrel : (edgeRelint M H h).Nonempty) :
    ∃ s_min s_max : ℝ, s_min < s_max ∧
      (∀ s : ℝ, linePt h s ∈ polySet M H ↔ s ∈ Set.Icc s_min s_max) ∧
      (∀ p : Point, p ∈ edgeRelint M H h ↔
        h.eval p = 0 ∧ sParam h p ∈ Set.Ioo s_min s_max) := by
  let E : Set ℝ := {s : ℝ | linePt h s ∈ polySet M H}
  have hE_conv : Convex ℝ E := by
    intro s₁ hs₁ s₂ hs₂ u v hu hv huv
    have hcomb : linePt h (u * s₁ + v * s₂) = u • linePt h s₁ + v • linePt h s₂ := by
      ext c; fin_cases c
      · change h.c * h.a + (u * s₁ + v * s₂) * (-h.b) =
          u * (h.c * h.a + s₁ * (-h.b)) + v * (h.c * h.a + s₂ * (-h.b))
        linear_combination -(h.c * h.a) * huv
      · change h.c * h.b + (u * s₁ + v * s₂) * h.a =
          u * (h.c * h.b + s₁ * h.a) + v * (h.c * h.b + s₂ * h.a)
        linear_combination -(h.c * h.b) * huv
    change linePt h (u * s₁ + v * s₂) ∈ polySet M H
    rw [hcomb]
    exact convex_polySet M H hs₁ hs₂ hu hv huv
  have hcont_linePt : Continuous (linePt h) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hE_closed : IsClosed E := (isClosed_polySet M H).preimage hcont_linePt
  have hE_bdd : E ⊆ Set.Icc (-(2 * M)) (2 * M) := by
    intro s hs
    obtain ⟨hx, hy, _⟩ := (mem_polySet_iff_box M H (linePt h s)).mp hs
    have habs : |s| ≤ 2 * M := by
      rw [← sParam_linePt h s, sParam]
      have ha : |h.a| ≤ 1 := by nlinarith [sq_abs h.a, h.norm_sq, sq_nonneg h.b]
      have hb : |h.b| ≤ 1 := by nlinarith [sq_abs h.b, h.norm_sq, sq_nonneg h.a]
      calc |-h.b * linePt h s 0 + h.a * linePt h s 1|
          ≤ |-h.b * linePt h s 0| + |h.a * linePt h s 1| := abs_add_le _ _
        _ = |h.b| * |linePt h s 0| + |h.a| * |linePt h s 1| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * M + 1 * M := by nlinarith [abs_nonneg (linePt h s 0), abs_nonneg (linePt h s 1)]
        _ = 2 * M := by ring
    exact abs_le.mp habs
  have hE_comp : IsCompact E := isCompact_Icc.of_isClosed_subset hE_closed hE_bdd
  obtain ⟨p₀, ⟨hp₀_set, hp₀_h⟩, ε₀, hε₀, hseg₀⟩ := hrel
  let s₀ := sParam h p₀
  have hs₀_lo : s₀ - ε₀ / 2 ∈ E := by
    change linePt h (s₀ - ε₀ / 2) ∈ polySet M H
    rw [sub_eq_add_neg, linePt_add, linePt_sParam_eq h hp₀_h]
    exact hseg₀ (-(ε₀ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hs₀_hi : s₀ + ε₀ / 2 ∈ E := by
    change linePt h (s₀ + ε₀ / 2) ∈ polySet M H
    rw [linePt_add, linePt_sParam_eq h hp₀_h]
    exact hseg₀ (ε₀ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have hE_ne : E.Nonempty := ⟨s₀ + ε₀ / 2, hs₀_hi⟩
  obtain ⟨s_min, hs_min_E, hs_min_le⟩ := hE_comp.exists_isMinOn hE_ne continuousOn_id
  obtain ⟨s_max, hs_max_E, hs_max_ge⟩ := hE_comp.exists_isMaxOn hE_ne continuousOn_id
  have hlt : s_min < s_max := by
    have h1 : s_min ≤ s₀ - ε₀ / 2 := hs_min_le hs₀_lo
    have h2 : s₀ + ε₀ / 2 ≤ s_max := hs_max_ge hs₀_hi
    linarith
  have hE_iff : ∀ s : ℝ, s ∈ E ↔ s ∈ Set.Icc s_min s_max := fun s ↦ by
    constructor
    · intro hs; exact ⟨hs_min_le hs, hs_max_ge hs⟩
    · rintro ⟨h1, h2⟩
      let t := (s - s_min) / (s_max - s_min)
      have hden : 0 < s_max - s_min := by linarith
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hs_eq : s = (1 - t) * s_min + t * s_max := by
        dsimp only [t]; field_simp [hden.ne']; ring
      rw [hs_eq]
      exact hE_conv hs_min_E hs_max_E (by linarith) ht0 (by ring)
  refine ⟨s_min, s_max, hlt, hE_iff, fun p ↦ ?_⟩
  constructor
  · rintro ⟨⟨hp_set, hp_h⟩, ε, hε, hseg⟩
    refine ⟨hp_h, ?_, ?_⟩
    · have h1 : sParam h p - ε / 2 ∈ E := by
        change linePt h (sParam h p - ε / 2) ∈ polySet M H
        rw [sub_eq_add_neg, linePt_add, linePt_sParam_eq h hp_h]
        exact hseg (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      linarith [(hE_iff _).mp h1 |>.1]
    · have h2 : sParam h p + ε / 2 ∈ E := by
        change linePt h (sParam h p + ε / 2) ∈ polySet M H
        rw [linePt_add, linePt_sParam_eq h hp_h]
        exact hseg (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      linarith [(hE_iff _).mp h2 |>.2]
  · rintro ⟨hp_h, h1, h2⟩
    have hp_set : p ∈ polySet M H := by
      rw [← linePt_sParam_eq h hp_h]; exact (hE_iff _).mpr ⟨h1.le, h2.le⟩
    refine ⟨⟨hp_set, hp_h⟩, min (sParam h p - s_min) (s_max - sParam h p),
      lt_min (by linarith) (by linarith), fun t ht ↦ ?_⟩
    rw [← linePt_sParam_eq h hp_h, ← linePt_add]
    rw [abs_lt] at ht
    have hlt1 : -t < sParam h p - s_min := lt_of_lt_of_le (by linarith) (min_le_left _ _)
    have hlt2 : t < s_max - sParam h p := lt_of_lt_of_le ht.2 (min_le_right _ _)
    exact (hE_iff _).mpr ⟨by linarith, by linarith⟩

/-! ### Part 3: Planar Contact-Graph Bound for All-Blocked Configurations -/

/-- If `w ∈ edgeRelint M (H i) h ∩ polySet M (H j)` (`i ≠ j`) in a pairwise-disjoint-interior
configuration, then `h.eval ≥ 0` on all of `polySet M (H j)` (so `h` separates `P_i` and `P_j`). -/
lemma eval_nonneg_of_relint_contact {M : ℝ} {H₁ H₂ : Finset HalfPlane2D}
    {h : HalfPlane2D} (hh : h ∈ allHPs M H₁)
    (hne₁ : (polyOpen M H₁).Nonempty) (hne₂ : (polyOpen M H₂).Nonempty)
    (hdisj : Disjoint (polyOpen M H₁) (polyOpen M H₂))
    {w : Point} (hw₁ : w ∈ edgeRelint M H₁ h) (hw₂ : w ∈ polySet M H₂) :
    ∀ q ∈ polySet M H₂, 0 ≤ h.eval q := by
  obtain ⟨ρ, hρ, hdisk⟩ := exists_halfDisk_of_mem_edgeRelint hh hne₁ hw₁
  obtain ⟨O₂, hO₂⟩ := hne₂
  intro q hq
  by_contra hneg; push Not at hneg
  -- Pick `q' ∈ polyOpen M H₂` with `h.eval q' < 0` on segment `(q, O₂]`.
  let dO := |h.eval O₂ - h.eval q| + 1
  let s := min (1 / 2 : ℝ) ((-h.eval q) / (2 * dO))
  have hneg_pos : 0 < -h.eval q := by linarith
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hneg_pos (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q' := (1 - s) • q + s • O₂
  have hq'_open : q' ∈ polyOpen M H₂ := fun g hg ↦ by
    rw [g.eval_aff (by ring)]; nlinarith [hq g hg, hO₂ g hg]
  have hq'_neg : h.eval q' < 0 := by
    rw [h.eval_aff (by ring)]
    have hmul : s * dO ≤ (-h.eval q) / 2 := by
      have h1 : s ≤ (-h.eval q) / (2 * dO) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : 0 < 2 * dO)).mp h1; linarith
    have habs : h.eval O₂ - h.eval q ≤ dO := by
      have := le_abs_self (h.eval O₂ - h.eval q); dsimp only [dO]; linarith
    have hrew : (1 - s) * h.eval q + s * h.eval O₂ = h.eval q + s * (h.eval O₂ - h.eval q) := by
      ring
    rw [hrew]; nlinarith
  -- Move from `w` toward `q'` inside `B(w, ρ)`: lands in `polyOpen M H₁ ∩ polyOpen M H₂`!
  let dq := ‖q' - w‖ + 1
  let t := min (1 / 2 : ℝ) (ρ / (2 * dq))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z := (1 - t) • w + t • q'
  have hz₂ : z ∈ polyOpen M H₂ := fun g hg ↦ by
    rw [g.eval_aff (by ring)]; nlinarith [hw₂ g hg, hq'_open g hg]
  have hz_h : h.eval z < 0 := by
    rw [h.eval_aff (by ring), hw₁.1.2]; nlinarith
  have hz_ball : dist z w < ρ := by
    rw [dist_eq_norm]
    have hsub : z - w = t • (q' - w) := by ext c; fin_cases c <;> (simp [z]; ring)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have h1 : t ≤ ρ / (2 * dq) := min_le_right _ _
    have hmul : t * dq ≤ ρ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * dq)).mp h1; linarith
    have h2 : ‖q' - w‖ < dq := by dsimp only [dq]; linarith
    nlinarith [norm_nonneg (q' - w)]
  exact Set.disjoint_left.mp hdisj (hdisk z hz_ball hz_h) hz₂

/-- Two unit-normal half-planes with distinct bounding lines passing through a common point `w`
have linearly independent normals, so all 4 open sign quadrants around `w` meet any ball `B(w,
  ρ)`. -/
lemma exists_in_quadrant_of_ne_canonLine {h₁ h₂ : HalfPlane2D}
    (hne : h₁.canonLine ≠ h₂.canonLine) {w : Point}
    (hw1 : h₁.eval w = 0) (hw2 : h₂.eval w = 0) {ρ : ℝ} (hρ : 0 < ρ) (s₁ s₂ : ℝ)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    ∃ z : Point, dist z w < ρ ∧ s₁ * h₁.eval z > 0 ∧ s₂ * h₂.eval z > 0 := by
  have hdet : h₁.a * h₂.b - h₁.b * h₂.a ≠ 0 := fun h0 ↦
    hne (HalfPlane2D.canonLine_eq_iff.mpr (HalfPlane2D.eq_or_eq_neg_of_det_zero h0 hw1 hw2))
  let D := h₁.a * h₂.b - h₁.b * h₂.a
  let v := pt ((s₁ * h₂.b - s₂ * h₁.b) / D) ((h₁.a * s₂ - h₂.a * s₁) / D)
  have hv1 : h₁.a * v 0 + h₁.b * v 1 = s₁ := by
    simp only [v, pt_zero, pt_one]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff (show D ≠ 0 from hdet)]
    dsimp only [D]; ring
  have hv2 : h₂.a * v 0 + h₂.b * v 1 = s₂ := by
    simp only [v, pt_zero, pt_one]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff (show D ≠ 0 from hdet)]
    dsimp only [D]; ring
  let t := ρ / (2 * (‖v‖ + 1))
  have ht0 : 0 < t := by positivity
  refine ⟨w + t • v, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hmul : t * (‖v‖ + 1) = ρ / 2 := by
      dsimp only [t]; field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
    nlinarith [norm_nonneg v]
  · rw [h₁.eval_add_smul, hw1, zero_add, hv1]
    have : 0 < s₁ * s₁ := mul_self_pos.mpr hs₁
    nlinarith
  · rw [h₂.eval_add_smul, hw2, zero_add, hv2]
    have : 0 < s₂ * s₂ := mul_self_pos.mpr hs₂
    nlinarith

/-- **Theorem A (Planar Contact-Graph Line Bound)**: if `m ≥ 3` bounded convex polygons
`polySet M (H i)` have nonempty pairwise-disjoint interiors and every `h ∈ H i` meets some
`polySet M (H j)` (`j ≠ i`) in `edgeRelint M (H i) h`, then the set `L` of distinct canonical
bounding lines across all `H i` has cardinality at most `3 * m - 6` and strictly separates
`polyOpen M (H i)` from `polyOpen M (H j)` for all `i ≠ j`. -/
theorem relint_contact_lines_le_three_mul_sub_six {m : ℕ} (hm : 3 ≤ m) {M : ℝ}
    {H : Fin m → Finset HalfPlane2D}
    (hne : ∀ i : Fin m, (polyOpen M (H i)).Nonempty)
    (hdisj : Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H i)) (polyOpen M (H j)))
    (hblocked : ∀ (i : Fin m), ∀ h ∈ H i,
      ∃ j : Fin m, j ≠ i ∧ (edgeRelint M (H i) h ∩ polySet M (H j)).Nonempty) :
    ∃ L : Finset Line2D, L.card ≤ 3 * m - 6 ∧
      ∀ (i j : Fin m), i ≠ j → ∀ p ∈ polyOpen M (H i), ∀ q ∈ polyOpen M (H j),
        ∃ l ∈ L, l.StrictlySeparates p q := by
  classical
  let L : Finset Line2D := Finset.univ.biUnion fun i ↦ (H i).image HalfPlane2D.canonLine
  refine ⟨L, ?_, ?_⟩
  · -- For each `l ∈ L`, pick `(i_l, h_l, j_l, w_l)` with `w_l ∈ edgeRelint (H i_l) h_l ∩ P_{j_l}`.
    have hex : ∀ l ∈ L, ∃ (i j : Fin m) (h : HalfPlane2D) (w : Point),
        h ∈ H i ∧ h.canonLine = l ∧ j ≠ i ∧
        w ∈ edgeRelint M (H i) h ∧ w ∈ polySet M (H j) := by
      intro l hl
      rcases Finset.mem_biUnion.mp hl with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨h, hh, rfl⟩
      obtain ⟨j, hji, w, hw1, hw2⟩ := hblocked i h hh
      exact ⟨i, j, h, w, hh, rfl, hji, hw1, hw2⟩
    choose il jl hl wl hhl_mem hhl_eq hjl_ne hwl_rel hwl_P using
      fun l : {x // x ∈ L} ↦ hex l.1 l.2
    let pair (l : {x // x ∈ L}) : Fin m × Fin m :=
      if il l < jl l then (il l, jl l) else (jl l, il l)
    have hpair_lt : ∀ l : {x // x ∈ L}, (pair l).1 < (pair l).2 := fun l ↦ by
      dsimp only [pair]; split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) (hjl_ne l)
    -- Claim 1: `wl` is injective on `L`!
    have hwl_inj : ∀ l₁ l₂ : {x // x ∈ L}, wl l₁ = wl l₂ → l₁ = l₂ := by
      intro l₁ l₂ hw_eq
      by_contra hne_l
      have hne_c : (hl l₁).canonLine ≠ (hl l₂).canonLine := by
        rw [hhl_eq l₁, hhl_eq l₂]; exact fun h ↦ hne_l (Subtype.ext h)
      obtain ⟨ρ₁, hρ₁, hd₁⟩ := exists_halfDisk_of_mem_edgeRelint
        (Finset.mem_union_left _ (hhl_mem l₁)) (hne (il l₁)) (hwl_rel l₁)
      obtain ⟨ρ₂, hρ₂, hd₂⟩ := exists_halfDisk_of_mem_edgeRelint
        (Finset.mem_union_left _ (hhl_mem l₂)) (hne (il l₂)) (hwl_rel l₂)
      let ρ := min ρ₁ ρ₂
      have hρ : 0 < ρ := lt_min hρ₁ hρ₂
      by_cases hi_eq : il l₁ = il l₂
      · obtain ⟨z, hz, hz1, hz2⟩ := exists_in_quadrant_of_ne_canonLine hne_c
          (hwl_rel l₁).1.2 (hw_eq ▸ (hwl_rel l₂).1.2) hρ (-1) 1 (by norm_num) (by norm_num)
        have hz_open1 : z ∈ polyOpen M (H (il l₁)) :=
          hd₁ z (lt_of_lt_of_le hz (min_le_left _ _)) (by linarith)
        have hz_h2 : (hl l₂).eval z < 0 :=
          (hi_eq ▸ hz_open1) (hl l₂) (Finset.mem_union_left _ (hhl_mem l₂))
        linarith
      · obtain ⟨z, hz, hz1, hz2⟩ := exists_in_quadrant_of_ne_canonLine hne_c
          (hwl_rel l₁).1.2 (hw_eq ▸ (hwl_rel l₂).1.2) hρ (-1) (-1) (by norm_num) (by norm_num)
        have hz_open1 : z ∈ polyOpen M (H (il l₁)) :=
          hd₁ z (lt_of_lt_of_le hz (min_le_left _ _)) (by linarith)
        have hz_open2 : z ∈ polyOpen M (H (il l₂)) :=
          hd₂ z (by rw [← hw_eq]; exact lt_of_lt_of_le hz (min_le_right _ _)) (by linarith)
        exact Set.disjoint_left.mp (hdisj hi_eq) hz_open1 hz_open2
    -- Claim 2: `pair` is injective on `L`!
    have hpair_inj : Function.Injective pair := by
      intro l₁ l₂ hp_eq
      by_contra hne_l
      have hne_c : (hl l₁).canonLine ≠ (hl l₂).canonLine := by
        rw [hhl_eq l₁, hhl_eq l₂]; exact fun h ↦ hne_l (Subtype.ext h)
      have hsep₁ := eval_nonneg_of_relint_contact (Finset.mem_union_left _ (hhl_mem l₁))
        (hne (il l₁)) (hne (jl l₁)) (hdisj (hjl_ne l₁).symm) (hwl_rel l₁) (hwl_P l₁)
      have hsep₂ := eval_nonneg_of_relint_contact (Finset.mem_union_left _ (hhl_mem l₂))
        (hne (il l₂)) (hne (jl l₂)) (hdisj (hjl_ne l₂).symm) (hwl_rel l₂) (hwl_P l₂)
      have hmem_pair : ∀ (l : {x // x ∈ L}),
          wl l ∈ polySet M (H (pair l).1) ∩ polySet M (H (pair l).2) := fun l ↦ by
        dsimp only [pair]; split_ifs
        · exact ⟨(hwl_rel l).1.1, hwl_P l⟩
        · exact ⟨hwl_P l, (hwl_rel l).1.1⟩
      have hzero_on_inter : ∀ (l : {x // x ∈ L}) (x : Point),
          x ∈ polySet M (H (pair l).1) ∩ polySet M (H (pair l).2) → (hl l).eval x = 0 := by
        intro l x ⟨hx1, hx2⟩
        have hsep := eval_nonneg_of_relint_contact (Finset.mem_union_left _ (hhl_mem l))
          (hne (il l)) (hne (jl l)) (hdisj (hjl_ne l).symm) (hwl_rel l) (hwl_P l)
        dsimp only [pair] at hx1 hx2
        split_ifs at hx1 hx2
        · exact le_antisymm (hx1 (hl l) (Finset.mem_union_left _ (hhl_mem l))) (hsep x hx2)
        · exact le_antisymm (hx2 (hl l) (Finset.mem_union_left _ (hhl_mem l))) (hsep x hx1)
      have h1_w1 : (hl l₁).eval (wl l₁) = 0 := (hwl_rel l₁).1.2
      have h1_w2 : (hl l₁).eval (wl l₂) = 0 := hzero_on_inter l₁ (wl l₂) (hp_eq ▸ hmem_pair l₂)
      have h2_w1 : (hl l₂).eval (wl l₁) = 0 := hzero_on_inter l₂ (wl l₁) (hp_eq.symm ▸ hmem_pair l₁)
      have h2_w2 : (hl l₂).eval (wl l₂) = 0 := (hwl_rel l₂).1.2
      have hw_ne : wl l₁ ≠ wl l₂ := fun h ↦ hne_l (hwl_inj l₁ l₂ h)
      have hdet : (hl l₁).a * (hl l₂).b - (hl l₁).b * (hl l₂).a = 0 := by
        have d1 : (hl l₁).a * (wl l₁ 0 - wl l₂ 0) + (hl l₁).b * (wl l₁ 1 - wl l₂ 1) = 0 := by
          simp only [HalfPlane2D.eval] at h1_w1 h1_w2; linarith
        have d2 : (hl l₂).a * (wl l₁ 0 - wl l₂ 0) + (hl l₂).b * (wl l₁ 1 - wl l₂ 1) = 0 := by
          simp only [HalfPlane2D.eval] at h2_w1 h2_w2; linarith
        by_cases hx : wl l₁ 0 - wl l₂ 0 ≠ 0
        · have : ((hl l₁).a * (hl l₂).b - (hl l₁).b * (hl l₂).a) * (wl l₁ 0 - wl l₂ 0) = 0 := by
            linear_combination (hl l₂).b * d1 - (hl l₁).b * d2
          exact (mul_eq_zero.mp this).resolve_right hx
        · push Not at hx
          have hy : wl l₁ 1 - wl l₂ 1 ≠ 0 := fun hy0 ↦ hw_ne (by
            ext c; fin_cases c
            · change wl l₁ 0 = wl l₂ 0; linarith
            · change wl l₁ 1 = wl l₂ 1; linarith)
          have : ((hl l₁).a * (hl l₂).b - (hl l₁).b * (hl l₂).a) * (wl l₁ 1 - wl l₂ 1) = 0 := by
            linear_combination -(hl l₂).a * d1 + (hl l₁).a * d2
          exact (mul_eq_zero.mp this).resolve_right hy
      exact hne_c (HalfPlane2D.canonLine_eq_iff.mpr
        (HalfPlane2D.eq_or_eq_neg_of_det_zero hdet h1_w1 h2_w1))
    -- Apply `disjoint_interior_convex_contact_bound`!
    let E : Finset (Fin m × Fin m) := L.attach.image pair
    have hcard_eq : L.card = E.card := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_attach]
    let wOfPair (e : Fin m × Fin m) : Point :=
      if h : ∃ l : {x // x ∈ L}, pair l = e then wl (Classical.choose h) else 0
    have hE_lt : ∀ e ∈ E, e.1 < e.2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
      exact hpair_lt l
    have hw_mem : ∀ e ∈ E, wOfPair e ∈ polySet M (H e.1) ∩ polySet M (H e.2) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
      have hex' : ∃ l' : {x // x ∈ L}, pair l' = pair l := ⟨l, rfl⟩
      have hch : Classical.choose hex' = l := hpair_inj (Classical.choose_spec hex')
      simp only [wOfPair, hex', ↓reduceDIte, hch]
      dsimp only [pair]; split_ifs
      · exact ⟨(hwl_rel l).1.1, hwl_P l⟩
      · exact ⟨hwl_P l, (hwl_rel l).1.1⟩
    have hw_inj' : Set.InjOn wOfPair (E : Set (Fin m × Fin m)) := by
      intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨l₂, _, rfl⟩
      have hex₁ : ∃ l' : {x // x ∈ L}, pair l' = pair l₁ := ⟨l₁, rfl⟩
      have hex₂ : ∃ l' : {x // x ∈ L}, pair l' = pair l₂ := ⟨l₂, rfl⟩
      have hch₁ : Classical.choose hex₁ = l₁ := hpair_inj (Classical.choose_spec hex₁)
      have hch₂ : Classical.choose hex₂ = l₂ := hpair_inj (Classical.choose_spec hex₂)
      simp only [wOfPair, hex₁, hex₂, ↓reduceDIte, hch₁, hch₂] at heq
      rw [hwl_inj l₁ l₂ heq]
    have hbd := disjoint_interior_convex_contact_bound hm
      (C := fun i ↦ polySet M (H i))
      (fun i ↦ convex_polySet M (H i))
      (fun i ↦ by rw [interior_polySet_eq]; exact hne i)
      (fun i j hij ↦ by dsimp only; rw [interior_polySet_eq, interior_polySet_eq]; exact hdisj hij)
      hE_lt hw_mem hw_inj'
    omega
  · -- Strict separation of `polyOpen M (H i)` and `polyOpen M (H j)` for `i ≠ j`!
    intro i j hij p hp q hq
    have hq_not : q ∉ polySet M (H i) :=
      Set.disjoint_right.mp (polyOpen_inter_polySet_empty_of_disjoint (hne i) (hdisj hij)) hq
    have hq_box : |q 0| ≤ M ∧ |q 1| ≤ M :=
      ⟨((mem_polyOpen_iff_box M (H j) q).mp hq).1.le,
       ((mem_polyOpen_iff_box M (H j) q).mp hq).2.1.le⟩
    have hex_h : ∃ h ∈ H i, 0 < h.eval q := by
      by_contra hall; push Not at hall
      exact hq_not ((mem_polySet_iff_box M (H i) q).mpr ⟨hq_box.1, hq_box.2, hall⟩)
    obtain ⟨h, hh, hq_pos⟩ := hex_h
    have hp_neg : h.eval p < 0 := hp h (Finset.mem_union_left _ hh)
    refine ⟨h.canonLine, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩, ?_⟩
    rw [Line2D.strictlySeparates_iff, or_comm, ← mul_neg_iff, h.canonLine_eval_mul]
    nlinarith


end Papers.arxiv_2402_13340
