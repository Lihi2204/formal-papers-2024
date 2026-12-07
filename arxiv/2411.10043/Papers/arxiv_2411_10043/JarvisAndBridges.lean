module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.ArcCrossing
public import Papers.arxiv_2411_10043.Defs
public import Papers.arxiv_2411_10043.EulerTour
public import Papers.arxiv_2411_10043.JarvisMarch
public import Papers.arxiv_2411_10043.RayCasting

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_10043.PerimeterBounds
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.JordanCurve.Basic

/-!
# Sound Constant-Workspace Subroutines and Geometric Dichotomies (`arXiv:2411.10043`)

This module formalizes the geometric lemmas and Toussaint bridge dichotomy shared across
Sections 2, 3, and 4 of Chhabra and Inkulu, *Constant Workspace Algorithms for Computing Relative
Hulls in the Plane* (`arXiv:2411.10043`, `main.tex`), proved unconditionally under standard Lean
axioms, and re-exports `Papers.arxiv_2411_10043.EulerTour`,
`Papers.arxiv_2411_10043.JarvisMarch`, and `Papers.arxiv_2411_10043.RayCasting`.

## Main definitions

- `IsStrictExtremePoint`: strict extreme hull vertex predicate (`main.tex:223`).

## Main results

- `extreme_vertex_mem_boundary`: every strict extreme vertex of `CH(P)` lies on the boundary of
  any weakly simple polygon `R` with `P ⊆ R ⊆ CH(P)` (`main.tex:223`).
- `not_alternating_four_on_hull_of_disjoint`: using `PaperLib.Topology.JordanCurve.ArcCrossing`
  and Schoenflies interior paths, two simple polygons with disjoint relative interiors cannot
  alternate `P - Q - P - Q` on a simple hull boundary.
- `bridgeCount_eq_zero_or_two`, `jarvis_bridgeCount_eq_zero_or_two`, and
  `bridgeCount_eq_zero_or_two_of_isAlongside`: Toussaint's `0`-or-`2`-bridge dichotomy
  (`main.tex:356-358`), proved both for any simple hull `H` and directly on the Jarvis march convex
  hull `CH(P ∪ Q)` for alongside polygons `P, Q`, together with the `0`-bridge characterization
  `Q ⊆ CH(P) ∨ P ⊆ CH(Q)`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Extreme hull vertices on `bd(RH(P | Q))` (`main.tex:223`) -/

/-- A point `v ∈ S` is a **strict extreme point** of `S` if some affine half-plane separates `v`
strictly from `S \ {v}` (in particular, `v` is an extreme point of `convexHull ℝ S` and lies on
its frontier). -/
def IsStrictExtremePoint (S : Set ℂ) (v : ℂ) : Prop :=
  v ∈ S ∧ ∃ w : ℂ, w ≠ 0 ∧ ∀ x ∈ S, x ≠ v → (x * star w).re < (v * star w).re

/-- Characterization of `IsStrictExtremePoint`. -/
theorem isStrictExtremePoint_iff {S : Set ℂ} {v : ℂ} :
    IsStrictExtremePoint S v ↔
      v ∈ S ∧ ∃ w : ℂ, w ≠ 0 ∧ ∀ x ∈ S, x ≠ v → (x * star w).re < (v * star w).re := Iff.rfl

/-- A strict extreme point of `S` cannot lie in the interior of `convexHull ℝ S`. -/
theorem notMem_interior_convexHull_of_isStrictExtremePoint {S : Set ℂ} {v : ℂ}
    (hv : IsStrictExtremePoint S v) : v ∉ interior (convexHull ℝ S) := by
  obtain ⟨_, w, hw0, hw⟩ := hv
  have hle : ∀ x ∈ convexHull ℝ S, (x * star w).re ≤ (v * star w).re := by
    have hconv : Convex ℝ {x : ℂ | (x * star w).re ≤ (v * star w).re} := by
      intro x hx y hy a b ha hb hab
      change (((a : ℂ) * x + (b : ℂ) * y) * star w).re ≤ (v * star w).re
      have hlin : (((a : ℂ) * x + (b : ℂ) * y) * star w).re =
          a * (x * star w).re + b * (y * star w).re := by
        simp only [add_mul, mul_assoc, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hlin]
      have h1 : a * (x * star w).re ≤ a * (v * star w).re := mul_le_mul_of_nonneg_left hx ha
      have h2 : b * (y * star w).re ≤ b * (v * star w).re := mul_le_mul_of_nonneg_left hy hb
      have hsum : a * (v * star w).re + b * (v * star w).re = (v * star w).re := by
        linear_combination (v * star w).re * hab
      linarith
    exact convexHull_min (fun x hx ↦ if hxv : x = v then by simp [hxv] else (hw x hx hxv).le) hconv
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hεpos, hball⟩ := hint
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set δ : ℝ := ε / (2 * ‖w‖)
  have hδpos : 0 < δ := by positivity
  set z : ℂ := v + (δ : ℂ) * w
  have hzball : z ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hδpos.le, show δ * ‖w‖ = ε / 2 by
        dsimp [δ]; field_simp [ne_of_gt hw_norm]]
    linarith
  have hzle := hle z (hball hzball)
  have hcalc : (z * star w).re = (v * star w).re + δ * (w.re ^ 2 + w.im ^ 2) := by
    dsimp [z]; simp only [add_mul, Complex.add_re, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  have hw2 : 0 < w.re ^ 2 + w.im ^ 2 := by
    by_contra hle0; push Not at hle0
    exact hw0 (Complex.ext (by simp; nlinarith [sq_nonneg w.re, sq_nonneg w.im])
      (by simp; nlinarith [sq_nonneg w.re, sq_nonneg w.im]))
  linarith [mul_pos hδpos hw2]

/-- Every strict extreme vertex `v` of a simple polygon `P` belongs to the boundary `R.boundary ℝ`
of any weakly simple polygon `R` with `P ⊆ R ⊆ CH(P)` (`main.tex:223`). -/
theorem extreme_vertex_mem_boundary {P : PlanarSimplePolygon} {v : ℂ}
    (hv : IsStrictExtremePoint (polygonVertices P.toPolygon) v)
    {n : ℕ} [NeZero n] {R : Polygon ℂ n}
    (hws : IsWeaklySimple R)
    (hPR : polygonRegion P ⊆ weakRegion R)
    (hRCH : weakRegion R ⊆ convexHull ℝ (polygonRegion P)) :
    v ∈ R.boundary ℝ := by
  have hv_mem : v ∈ weakRegion R := by
    obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hv.1; exact hPR (vertex_mem_region P i)
  rcases mem_weakRegion_iff.mp hv_mem with hbd | hint
  · exact hbd
  · exfalso
    obtain ⟨hv_not, δ, hδpos, hall⟩ := mem_weakRelInterior_iff.mp hint
    have hcomp : IsCompact (R.boundary ℝ) := by
      have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
      rw [← R.range_boundaryParamCircle]; exact isCompact_range R.continuous_boundaryParamCircle
    obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn
      ⟨R ⟨0, Nat.pos_of_neZero n⟩, R.apply_mem_boundary ℝ _⟩
      (continuous_id.dist (continuous_const (y := v))).continuousOn
    have hdist_pos : 0 < dist x₀ v := dist_pos.mpr fun hxv ↦ hv_not (hxv ▸ hx₀)
    set r : ℝ := min δ (dist x₀ v / 4)
    have hrpos : 0 < r := lt_min hδpos (by linarith)
    obtain ⟨q, hq, hpq⟩ := (isWeaklySimple_iff.mp hws).2 r hrpos
    have hopen_q := hq.isJordanCurve_boundary.isOpen_jordanInside
    rw [Metric.isOpen_iff] at hopen_q
    obtain ⟨ρ, hρpos, hball_q⟩ := hopen_q v (hall q hq (fun i ↦ (hpq i).trans (min_le_left _ _)))
    set η : ℝ := min ρ (dist x₀ v / 4)
    have hball_sub : Metric.ball v η ⊆ convexHull ℝ (polygonRegion P) := fun z hz ↦ hRCH <| by
      rw [mem_weakRegion_iff]
      by_cases hzbd : z ∈ R.boundary ℝ
      · exact Or.inl hzbd
      · right
        have hz' : dist z v < η := Metric.mem_ball.mp hz
        have hε_z : ∀ x ∈ R.boundary ℝ, r < dist x z := fun x hx ↦ by
          have hmx : dist x₀ v ≤ dist x v := hmin hx
          have htri : dist x v ≤ dist x z + dist z v := dist_triangle x z v
          linarith [min_le_right (α := ℝ) δ (dist x₀ v / 4),
            min_le_right (α := ℝ) ρ (dist x₀ v / 4)]
        exact mem_weakRelInterior_of_perturbation hq hzbd hrpos hε_z hpq
          (hball_q (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))))
    have hv_int : v ∈ interior (convexHull ℝ (polygonRegion P)) :=
      mem_interior_iff_mem_nhds.mpr
        (Metric.mem_nhds_iff.mpr ⟨η, lt_min hρpos (by linarith), hball_sub⟩)
    rw [convexHull_region_eq_vertices] at hv_int
    exact notMem_interior_convexHull_of_isStrictExtremePoint hv hv_int

/-! ### Toussaint's `0`-or-`2`-bridge dichotomy (`main.tex:356-358`) -/

/-- Pure combinatorial lemma: in a cyclic `Bool`-labeling `c : Fin m → Bool`, the number of
switches (`|{i | c i ≠ c (finRotate m i)}|`) is always even, and if there is no alternating
quadruple `i₀ < i₁ < i₂ < i₃` with `c i₀ = c i₂ ≠ c i₁ = c i₃`, then the number of switches is
either `0` or `2`. -/
theorem cyclic_switch_count_zero_or_two {m : ℕ} [NeZero m] (c : Fin m → Bool)
    (hno4 : ¬ ∃ i₀ i₁ i₂ i₃ : Fin m,
      (i₀ : ℕ) < i₁ ∧ (i₁ : ℕ) < i₂ ∧ (i₂ : ℕ) < i₃ ∧
      c i₀ = c i₂ ∧ c i₁ = c i₃ ∧ c i₀ ≠ c i₁) :
    (Finset.univ.filter fun i : Fin m ↦ c i ≠ c (finRotate m i)).card = 0 ∨
    (Finset.univ.filter fun i : Fin m ↦ c i ≠ c (finRotate m i)).card = 2 := by
  set S := Finset.univ.filter fun i : Fin m ↦ c i ≠ c (finRotate m i)
  -- Helper: split into rising (`false → true`) and falling (`true → false`) switches.
  set R := Finset.univ.filter fun i : Fin m ↦ c i = false ∧ c (finRotate m i) = true
  set F := Finset.univ.filter fun i : Fin m ↦ c i = true ∧ c (finRotate m i) = false
  have hS_eq : S = R ∪ F := by
    ext i; simp only [S, R, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases h1 : c i <;> cases h2 : c (finRotate m i) <;> simp
  have hRF_disj : Disjoint R F := by
    rw [Finset.disjoint_left]; intro i hiR hiF
    simp only [R, F, Finset.mem_filter, Finset.mem_univ, true_and] at hiR hiF
    rw [hiR.1] at hiF; exact Bool.false_ne_true hiF.1
  have hScard : S.card = R.card + F.card := by rw [hS_eq, Finset.card_union_of_disjoint hRF_disj]
  -- Count `R.card = F.card` via integer telescoping `∑ (val (c (rot i)) - val (c i)) = 0`.
  have hRF_eq : R.card = F.card := by
    let f : Fin m → ℤ := fun i ↦ if c i then 1 else 0
    have hsum0 : ∑ i : Fin m, (f (finRotate m i) - f i) = 0 := by
      rw [Finset.sum_sub_distrib,
        Fintype.sum_equiv (finRotate m) (fun i ↦ f (finRotate m i)) f (fun _ ↦ rfl), sub_self]
    have hterm : ∀ i : Fin m,
        f (finRotate m i) - f i = (if i ∈ R then (1 : ℤ) else 0) - (if i ∈ F then 1 else 0) := by
      intro i
      simp only [f, R, F, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : c i <;> cases h2 : c (finRotate m i) <;> simp
    have hsum_rf : ∑ i : Fin m, (f (finRotate m i) - f i) = (R.card : ℤ) - (F.card : ℤ) := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]
      simp
    have heqZ : (R.card : ℤ) = (F.card : ℤ) := by linarith
    exact Int.ofNat.inj heqZ
  have hR_le : R.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨a, haR, b, hbR, hab⟩ := Finset.one_lt_card.mp hgt
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · exact this b hbR a haR hab.symm
        (lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hab (Fin.ext heq.symm))
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at haR hbR
    have hrot_succ : ∀ {j : Fin m} (hj : (j : ℕ) + 1 < m),
        finRotate m j = ⟨(j : ℕ) + 1, hj⟩ := fun {j} hj ↦ by
      cases m with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m' => rw [Fin.ext_iff, finRotate_apply]; simp [Fin.val_add, Nat.mod_eq_of_lt hj]
    have ha_lt_m : (a : ℕ) + 1 < m := by omega
    have hrot_a := hrot_succ ha_lt_m
    have hab1 : (a : ℕ) + 1 < (b : ℕ) := by
      by_contra hle
      have heq : finRotate m a = b := Fin.ext (by rw [hrot_a]; dsimp; omega)
      rw [← heq] at hbR; rw [haR.2] at hbR; exact Bool.noConfusion hbR.1
    by_cases hbm : (b : ℕ) + 1 < m
    · have hrot_b := hrot_succ hbm
      exact hno4 ⟨a, finRotate m a, b, finRotate m b, by rw [hrot_a]; dsimp; omega,
        by rw [hrot_a]; dsimp; omega, by rw [hrot_b]; dsimp; omega,
        by rw [haR.1, hbR.1], by rw [haR.2, hbR.2], by rw [haR.1, haR.2]; decide⟩
    · have hrot_b : finRotate m b = ⟨0, Nat.pos_of_neZero m⟩ := by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m' =>
          rw [Fin.ext_iff, finRotate_apply, Fin.val_add]; simp [show (b : ℕ) = m' by omega]
      have ha_pos : 0 < (a : ℕ) := by
        by_contra h0
        have ha0 : a = ⟨0, Nat.pos_of_neZero m⟩ := Fin.ext (by change (a : ℕ) = 0; omega)
        rw [hrot_b, ← ha0, haR.1] at hbR; exact Bool.noConfusion hbR.2
      exact hno4 ⟨⟨0, Nat.pos_of_neZero m⟩, a, finRotate m a, b, ha_pos,
        by rw [hrot_a]; dsimp; omega, by rw [hrot_a]; dsimp; omega,
        by rw [← hrot_b, hbR.2, haR.2], by rw [haR.1, hbR.1],
        by rw [← hrot_b, hbR.2, haR.1]; decide⟩
  omega

/-- Four cyclically ordered vertices `i₀ < i₁ < i₂ < i₃` of a planar simple polygon `H` satisfy
`TauCeti.CurveSeparates (H.toPolygon.boundary ℝ) (H i₀) (H i₂) (H i₁) (H i₃)`. -/
theorem curveSeparates_of_simplePolygon_ordered {H : PlanarSimplePolygon}
    {i₀ i₁ i₂ i₃ : Fin H.numVertices}
    (h01 : (i₀ : ℕ) < i₁) (h12 : (i₁ : ℕ) < i₂) (h23 : (i₂ : ℕ) < i₃) :
    TauCeti.CurveSeparates (H.toPolygon.boundary ℝ)
      (H.toPolygon i₀) (H.toPolygon i₂) (H.toPolygon i₁) (H.toPolygon i₃) := by
  have hn_pos : (0 : ℝ) < (H.numVertices : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero H.numVertices)
  let A : Set ℂ := H.toPolygon.boundaryParam '' Icc (i₀ : ℝ) (i₂ : ℝ)
  let B : Set ℂ := H.toPolygon.boundaryParam '' Icc (i₂ : ℝ) ((i₀ : ℝ) + (H.numVertices : ℝ))
  have hA_closed : IsClosed A := (isCompact_Icc.image H.toPolygon.continuous_boundaryParam).isClosed
  have hB_closed : IsClosed B := (isCompact_Icc.image H.toPolygon.continuous_boundaryParam).isClosed
  have hAB : A ∪ B = H.toPolygon.boundary ℝ := by
    apply Subset.antisymm
    · exact union_subset (by rintro x ⟨t, _, rfl⟩; exact H.toPolygon.boundaryParam_mem_boundary t)
        (by rintro x ⟨t, _, rfl⟩; exact H.toPolygon.boundaryParam_mem_boundary t)
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := H.toPolygon.exists_mem_Ico_boundaryParam_eq hx
      by_cases h1 : (i₀ : ℝ) ≤ t ∧ t ≤ (i₂ : ℝ)
      · exact Or.inl ⟨t, h1, rfl⟩
      · right
        by_cases h2 : (i₂ : ℝ) ≤ t
        · exact ⟨t, ⟨h2, by linarith [ht.2, Nat.cast_nonneg (α := ℝ) (i₀ : ℕ)]⟩, rfl⟩
        · have ht_lt : t < (i₀ : ℝ) := by
            by_contra hge; exact h1 ⟨not_lt.mp hge, le_of_lt (not_le.mp h2)⟩
          have hi2 : ((i₂ : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr i₂.isLt
          exact ⟨t + (H.numVertices : ℝ), ⟨by linarith [ht.1], by linarith⟩,
            H.toPolygon.periodic_boundaryParam t⟩
  have hinj_mod : ∀ s t : ℝ, H.toPolygon.boundaryParam s = H.toPolygon.boundaryParam t →
      ∃ k : ℤ, s - t = k * (H.numVertices : ℝ) := by
    intro s t hst
    have hq := (H.isSimple.boundaryParam_eq_boundaryParam_iff).mp hst
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    have hk' : (k : ℝ) * (H.numVertices : ℝ) = -s + t := by simpa [zsmul_eq_mul] using hk
    refine ⟨-k, ?_⟩; push_cast; linarith
  have hinter : A ∩ B ⊆ {H.toPolygon i₀, H.toPolygon i₂} := by
    rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
    obtain ⟨k, hk⟩ := hinj_mod s t hts.symm
    have hhi0 : ((i₀ : ℕ) : ℝ) < ((i₂ : ℕ) : ℝ) := Nat.cast_lt.mpr (lt_trans h01 h12)
    have hi2n : ((i₂ : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr i₂.isLt
    have hk_le0 : k ≤ 0 := by
      by_contra hgt
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      nlinarith [hs.2, ht.1]
    have hk_ge : -1 ≤ k := by
      by_contra hlt
      have hk2 : (k : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (show k ≤ -2 by omega)
      nlinarith [hs.1, ht.2]
    rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hk
      right; rw [le_antisymm hs.2 (by linarith [ht.1]), H.toPolygon.boundaryParam_natCast]; rfl
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk
      left; rw [le_antisymm (by linarith [ht.2]) hs.1, H.toPolygon.boundaryParam_natCast]
  have hne_idx : ∀ a b : Fin H.numVertices, a ≠ b → H.toPolygon a ≠ H.toPolygon b := by
    intro a b hab heq
    rw [← H.toPolygon.boundaryParam_natCast a, ← H.toPolygon.boundaryParam_natCast b] at heq
    obtain ⟨k, hk⟩ := hinj_mod (a : ℝ) (b : ℝ) heq
    have ha : ((a : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr a.isLt
    have hb : ((b : ℕ) : ℝ) < (H.numVertices : ℝ) := Nat.cast_lt.mpr b.isLt
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (a : ℕ), Nat.cast_nonneg (α := ℝ) (b : ℕ)]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (a : ℕ), Nat.cast_nonneg (α := ℝ) (b : ℕ)]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    have hcast : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by linarith
    exact hab (Fin.ext (Nat.cast_injective hcast))
  refine TauCeti.curveSeparates_of_isClosed_cover hA_closed hB_closed hAB hinter
    (H.toPolygon.apply_mem_boundary ℝ i₀) (H.toPolygon.apply_mem_boundary ℝ i₂)
    (hne_idx i₀ i₂ (fun h ↦ by have := congrArg Fin.val h; omega)) ?_ ?_ ?_ ?_
  · exact ⟨(i₁ : ℝ), ⟨Nat.cast_le.mpr (le_of_lt h01), Nat.cast_le.mpr (le_of_lt h12)⟩,
      H.toPolygon.boundaryParam_natCast i₁⟩
  · simp [hne_idx i₁ i₀ (fun h ↦ by have := congrArg Fin.val h; omega),
      hne_idx i₁ i₂ (fun h ↦ by have := congrArg Fin.val h; omega)]
  · have hi3n : ((i₃ : ℕ) : ℝ) ≤ (H.numVertices : ℝ) := Nat.cast_le.mpr (le_of_lt i₃.isLt)
    exact ⟨(i₃ : ℝ), ⟨Nat.cast_le.mpr (le_of_lt h23),
      by linarith [Nat.cast_nonneg (α := ℝ) (i₀ : ℕ)]⟩, H.toPolygon.boundaryParam_natCast i₃⟩
  · simp [hne_idx i₃ i₀ (fun h ↦ by have := congrArg Fin.val h; omega),
      hne_idx i₃ i₂ (fun h ↦ by have := congrArg Fin.val h; omega)]

/-- Every pair of vertices of a planar simple polygon `P` is joined by a continuous path inside
`P.toPolygon.boundary ℝ ⊆ polygonRegion P`. -/
theorem exists_path_in_region (P : PlanarSimplePolygon) (u v : Fin P.numVertices) :
    ∃ γ : Path (P.toPolygon u) (P.toPolygon v), Set.range γ ⊆ polygonRegion P := by
  let f : unitInterval → ℂ := fun t ↦
    P.toPolygon.boundaryParam ((1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ))
  refine ⟨⟨⟨f, P.toPolygon.continuous_boundaryParam.comp (by fun_prop)⟩,
    by simp [f, P.toPolygon.boundaryParam_natCast],
    by simp [f, P.toPolygon.boundaryParam_natCast]⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact boundary_subset_region P (P.toPolygon.boundaryParam_mem_boundary _)

/-- Every pair of distinct vertices of a planar simple polygon `A` is joined by a Schoenflies
chord whose open interior lies strictly inside `polygonRelInterior A`. -/
private theorem exists_path_relInterior_in_region (A : PlanarSimplePolygon)
    {u₀ u₂ : Fin A.numVertices} (hne : A.toPolygon u₀ ≠ A.toPolygon u₂) :
    ∃ γ : Path (A.toPolygon u₀) (A.toPolygon u₂),
      Set.range γ ⊆ polygonRegion A ∧ γ '' Ioo 0 1 ⊆ polygonRelInterior A := by
  obtain ⟨e, he_sph, he_ball, he_cball⟩ :=
    (isJordanCurve_boundary A).exists_homeomorph_image_sphere
  have hmem₀ : A.toPolygon u₀ ∈ e '' Metric.sphere 0 1 := by
    rw [he_sph]; exact A.toPolygon.apply_mem_boundary ℝ u₀
  have hmem₂ : A.toPolygon u₂ ∈ e '' Metric.sphere 0 1 := by
    rw [he_sph]; exact A.toPolygon.apply_mem_boundary ℝ u₂
  obtain ⟨z₀, hz₀, hez₀⟩ := hmem₀
  obtain ⟨z₂, hz₂, hez₂⟩ := hmem₂
  have hz_ne : z₀ ≠ z₂ := fun h ↦ hne (hez₀.symm.trans (h ▸ hez₂))
  let f : unitInterval → ℂ := fun t ↦ e ((1 - (t : ℝ)) • z₀ + (t : ℝ) • z₂)
  have hf_cont : Continuous f := e.continuous.comp
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const))
  refine ⟨⟨⟨f, hf_cont⟩, by simp [f, hez₀], by simp [f, hez₂]⟩, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [polygonRegion_eq, ← he_cball]
    refine ⟨(1 - (t : ℝ)) • z₀ + (t : ℝ) • z₂, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hn₀ : ‖z₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀
    have hn₂ : ‖z₂‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₂
    calc ‖(1 - (t : ℝ)) • z₀ + (t : ℝ) • z₂‖
        ≤ ‖(1 - (t : ℝ)) • z₀‖ + ‖(t : ℝ) • z₂‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * ‖z₀‖ + (t : ℝ) * ‖z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ = 1 := by rw [hn₀, hn₂]; ring
  · rintro _ ⟨t, ht, rfl⟩
    rw [polygonRelInterior_eq, TauCeti.jordanInside_def, ← he_ball]
    refine ⟨(1 - (t : ℝ)) • z₀ + (t : ℝ) • z₂, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hnsq₀ : z₀.re ^ 2 + z₀.im ^ 2 = 1 := by
      have h1 : ‖z₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀
      have h2 := Complex.normSq_eq_norm_sq z₀
      rw [h1, one_pow, Complex.normSq_apply] at h2
      nlinarith
    have hnsq₂ : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
      have h1 : ‖z₂‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₂
      have h2 := Complex.normSq_eq_norm_sq z₂
      rw [h1, one_pow, Complex.normSq_apply] at h2
      nlinarith
    have hdiff_pos : 0 < (z₀.re - z₂.re) ^ 2 + (z₀.im - z₂.im) ^ 2 := by
      by_contra hle; push Not at hle
      have hr : z₀.re = z₂.re := by
        nlinarith [sq_nonneg (z₀.re - z₂.re), sq_nonneg (z₀.im - z₂.im)]
      have hi : z₀.im = z₂.im := by
        nlinarith [sq_nonneg (z₀.re - z₂.re), sq_nonneg (z₀.im - z₂.im)]
      exact hz_ne (Complex.ext hr hi)
    set w : ℂ := (1 - (t : ℝ)) • z₀ + (t : ℝ) • z₂
    have hw_sq : ‖w‖ ^ 2 < 1 := by
      have h2 := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply] at h2
      have hid : 1 - (w.re * w.re + w.im * w.im) =
          (1 - (t : ℝ)) * (t : ℝ) * ((z₀.re - z₂.re) ^ 2 + (z₀.im - z₂.im) ^ 2) +
            (1 - (t : ℝ)) * (1 - (z₀.re ^ 2 + z₀.im ^ 2)) +
            (t : ℝ) * (1 - (z₂.re ^ 2 + z₂.im ^ 2)) := by
        simp [w]; ring
      rw [hnsq₀, hnsq₂, sub_self, mul_zero, mul_zero, add_zero, add_zero] at hid
      have hpos :
          0 < (1 - (t : ℝ)) * (t : ℝ) * ((z₀.re - z₂.re) ^ 2 + (z₀.im - z₂.im) ^ 2) :=
        mul_pos (mul_pos (by linarith) ht0) hdiff_pos
      linarith
    nlinarith [norm_nonneg w]

private theorem simplePolygon_vertices_injective (P : PlanarSimplePolygon) :
    Function.Injective P.toPolygon := by
  intro a b heq
  by_contra hab
  have hbp : P.toPolygon.boundaryParam (a : ℝ) = P.toPolygon.boundaryParam (b : ℝ) := by
    rw [P.toPolygon.boundaryParam_natCast, P.toPolygon.boundaryParam_natCast, heq]
  have hq := (P.isSimple.boundaryParam_eq_boundaryParam_iff).mp hbp
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
  obtain ⟨k, hk⟩ := hq
  have hk' : (k : ℝ) * (P.numVertices : ℝ) = -(a : ℝ) + (b : ℝ) := by
    simpa [zsmul_eq_mul] using hk
  have ha : ((a : ℕ) : ℝ) < (P.numVertices : ℝ) := Nat.cast_lt.mpr a.isLt
  have hb : ((b : ℕ) : ℝ) < (P.numVertices : ℝ) := Nat.cast_lt.mpr b.isLt
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (a : ℕ), Nat.cast_nonneg (α := ℝ) (b : ℕ)]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (a : ℕ), Nat.cast_nonneg (α := ℝ) (b : ℕ)]
  rw [hk0, Int.cast_zero, zero_mul] at hk'
  have hcast : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by linarith
  exact hab (Fin.ext (Nat.cast_injective hcast))

/-- **No alternating `P - Q - P - Q` hull quadruple (`main.tex:356`):** if `P` and `Q` are simple
polygons with disjoint relative interiors enclosed in a simple hull polygon `H` (allowing
boundary contact, as in `IsAlongside P Q`), then no four cyclically ordered vertices of `H` can
alternate between `P` and `Q`. Proved via `PaperLib.Topology.JordanCurve.ArcCrossing` and
Schoenflies interior chords. -/
theorem not_alternating_four_on_hull_of_disjoint {P Q H : PlanarSimplePolygon}
    (hdisj : Disjoint (polygonRelInterior P) (polygonRelInterior Q))
    (hPH : polygonRegion P ⊆ polygonRegion H)
    (hQH : polygonRegion Q ⊆ polygonRegion H)
    (label : Fin H.numVertices → Bool)
    (hlabel : ∀ i : Fin H.numVertices,
      (label i = true → ∃ u : Fin P.numVertices, H.toPolygon i = P.toPolygon u) ∧
      (label i = false → ∃ v : Fin Q.numVertices, H.toPolygon i = Q.toPolygon v)) :
    ¬ ∃ i₀ i₁ i₂ i₃ : Fin H.numVertices,
      (i₀ : ℕ) < i₁ ∧ (i₁ : ℕ) < i₂ ∧ (i₂ : ℕ) < i₃ ∧
      label i₀ = label i₂ ∧ label i₁ = label i₃ ∧ label i₀ ≠ label i₁ := by
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, h02, h13, hne⟩
  have hsep := curveSeparates_of_simplePolygon_ordered h01 h12 h23
  have hinjH := simplePolygon_vertices_injective H
  have h02_ne : H.toPolygon i₀ ≠ H.toPolygon i₂ := fun h ↦ by
    have := hinjH h; have := congrArg Fin.val this; omega
  have h13_ne : H.toPolygon i₁ ≠ H.toPolygon i₃ := fun h ↦ by
    have := hinjH h; have := congrArg Fin.val this; omega
  have hkill : ∀ (A B : PlanarSimplePolygon) (u₀ u₂ : Fin A.numVertices)
      (v₁ v₃ : Fin B.numVertices),
      A.toPolygon u₀ ≠ A.toPolygon u₂ →
      B.toPolygon v₁ ≠ B.toPolygon v₃ →
      Disjoint (polygonRelInterior A) (polygonRelInterior B) →
      polygonRegion A ⊆ polygonRegion H → polygonRegion B ⊆ polygonRegion H →
      TauCeti.CurveSeparates (H.toPolygon.boundary ℝ)
        (A.toPolygon u₀) (A.toPolygon u₂) (B.toPolygon v₁) (B.toPolygon v₃) → False := by
    intro A B u₀ u₂ v₁ v₃ hu_ne hv_ne hd hA hB hsep'
    obtain ⟨γA, -, hγA_int⟩ := exists_path_relInterior_in_region A hu_ne
    obtain ⟨γB, -, hγB_int⟩ := exists_path_relInterior_in_region B hv_ne
    have hdisjA : Disjoint (polygonRelInterior A) (H.toPolygon.boundary ℝ) := by
      rw [polygonRelInterior_eq]
      refine (isJordanCurve_boundary H).disjoint_of_isOpen_of_subset_filledHull
        (isJordanCurve_boundary A).isOpen_jordanInside ?_
      rw [← polygonRelInterior_eq, ← polygonRegion_eq]
      exact (relInterior_subset_region A).trans hA
    have hdisjB : Disjoint (polygonRelInterior B) (H.toPolygon.boundary ℝ) := by
      rw [polygonRelInterior_eq]
      refine (isJordanCurve_boundary H).disjoint_of_isOpen_of_subset_filledHull
        (isJordanCurve_boundary B).isOpen_jordanInside ?_
      rw [← polygonRelInterior_eq, ← polygonRegion_eq]
      exact (relInterior_subset_region B).trans hB
    have hγA_sdiff : γA '' Ioo 0 1 ⊆
        TauCeti.filledHull (H.toPolygon.boundary ℝ) \ H.toPolygon.boundary ℝ := fun z hz ↦
      ⟨polygonRegion_eq H ▸ hA (relInterior_subset_region A (hγA_int hz)),
        Set.disjoint_left.mp hdisjA (hγA_int hz)⟩
    have hγB_sdiff : γB '' Ioo 0 1 ⊆
        TauCeti.filledHull (H.toPolygon.boundary ℝ) \ H.toPolygon.boundary ℝ := fun z hz ↦
      ⟨polygonRegion_eq H ▸ hB (relInterior_subset_region B (hγB_int hz)),
        Set.disjoint_left.mp hdisjB (hγB_int hz)⟩
    obtain ⟨s, hs, t, ht, hst, -⟩ :=
      (isJordanCurve_boundary H).exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff
        hsep' hγA_sdiff hγB_sdiff
    exact Set.disjoint_left.mp hd (hγA_int ⟨s, hs, rfl⟩) (hst ▸ hγB_int ⟨t, ht, rfl⟩)
  cases hl0 : label i₀ with
  | true =>
    have hl1 : label i₁ = false := by cases h : label i₁ <;> simp_all
    obtain ⟨u₀, hu₀⟩ := (hlabel i₀).1 hl0; obtain ⟨u₂, hu₂⟩ := (hlabel i₂).1 (h02.symm.trans hl0)
    obtain ⟨v₁, hv₁⟩ := (hlabel i₁).2 hl1; obtain ⟨v₃, hv₃⟩ := (hlabel i₃).2 (h13.symm.trans hl1)
    exact hkill P Q u₀ u₂ v₁ v₃ (by rwa [← hu₀, ← hu₂]) (by rwa [← hv₁, ← hv₃])
      hdisj hPH hQH (by rwa [← hu₀, ← hu₂, ← hv₁, ← hv₃])
  | false =>
    have hl1 : label i₁ = true := by cases h : label i₁ <;> simp_all
    obtain ⟨v₀, hv₀⟩ := (hlabel i₀).2 hl0; obtain ⟨v₂, hv₂⟩ := (hlabel i₂).2 (h02.symm.trans hl0)
    obtain ⟨u₁, hu₁⟩ := (hlabel i₁).1 hl1; obtain ⟨u₃, hu₃⟩ := (hlabel i₃).1 (h13.symm.trans hl1)
    exact hkill Q P v₀ v₂ u₁ u₃ (by rwa [← hv₀, ← hv₂]) (by rwa [← hu₁, ← hu₃])
      hdisj.symm hQH hPH (by rwa [← hv₀, ← hv₂, ← hu₁, ← hu₃])

/-- **Toussaint's `0`-or-`2`-bridge dichotomy (`main.tex:356-358`):** for any two simple
polygons `P, Q` with disjoint relative interiors (allowing boundary contact, as in `IsAlongside`)
enclosed in a simple hull polygon `H` whose vertices come from `V(P) ∪ V(Q)`, the number of bridge
edges on `H` (edges with one endpoint in `P` and one in `Q`) is either `0` or `2`. When the
bridge count is `0`, every vertex of `H` belongs exclusively to `P` (giving `Q ⊆ CH(P)`) or
exclusively to `Q` (giving `P ⊆ CH(Q)`). -/
theorem bridgeCount_eq_zero_or_two {P Q H : PlanarSimplePolygon}
    (hdisj : Disjoint (polygonRelInterior P) (polygonRelInterior Q))
    (hPH : polygonRegion P ⊆ polygonRegion H)
    (hQH : polygonRegion Q ⊆ polygonRegion H)
    (label : Fin H.numVertices → Bool)
    (hlabel : ∀ i : Fin H.numVertices,
      (label i = true → ∃ u : Fin P.numVertices, H.toPolygon i = P.toPolygon u) ∧
      (label i = false → ∃ v : Fin Q.numVertices, H.toPolygon i = Q.toPolygon v)) :
    ((Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 0 ∨
     (Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 2) ∧
    ((Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 0 →
      (∀ i, label i = true) ∨ (∀ i, label i = false)) := by
  have hno4 := not_alternating_four_on_hull_of_disjoint hdisj hPH hQH label hlabel
  refine ⟨cyclic_switch_count_zero_or_two label hno4, fun h0 ↦ ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hstep : ∀ i : Fin H.numVertices, label (finRotate H.numVertices i) = label i := fun i ↦ by
    have hi := h0 (Finset.mem_univ i); push Not at hi; exact hi.symm
  have hrot_fn : ∀ (m : ℕ) [NeZero m] {k : ℕ} (hk : k + 1 < m) (hk' : k < m),
      finRotate m ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := fun m _ {k} hk hk' ↦ by
    cases m with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m' => rw [Fin.ext_iff, finRotate_apply]; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
  have hconst : ∀ k : ℕ, (hk : k < H.numVertices) →
      label ⟨k, hk⟩ = label ⟨0, Nat.pos_of_neZero H.numVertices⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < H.numVertices := Nat.lt_of_succ_lt hk
      rw [← hrot_fn H.numVertices hk hk', hstep, ih hk']
  cases hbase : label ⟨0, Nat.pos_of_neZero H.numVertices⟩ with
  | true => left; intro i; rw [hconst i.val i.isLt, hbase]
  | false => right; intro i; rw [hconst i.val i.isLt, hbase]

/-- Every strictly counterclockwise convex polygon with at least `3` vertices is simple. -/
private theorem isSimple_of_ccw_convex {k : ℕ} (hk3 : 3 ≤ k) (poly : Polygon ℂ k)
    (hccw : ∀ i j : Fin k, j ≠ i → j ≠ finRotate k i →
      0 < cross2D (poly i) (poly (finRotate k i)) (poly j)) :
    poly.IsSimple ℝ := by
  have : NeZero k := ⟨by omega⟩
  have hrot_rot_ne : ∀ i : Fin k, finRotate k (finRotate k i) ≠ i := fun i h ↦ by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        have h1 : 1 % (k'' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        have hval := congrArg Fin.val h
        rw [finRotate_apply, finRotate_apply, Fin.val_add, Fin.val_add] at hval
        simp only [Fin.val_one] at hval
        rcases lt_or_ge (i.1 + 1) (k'' + 2) with hi1 | hi1
        · rw [Nat.mod_eq_of_lt hi1] at hval
          rcases lt_or_ge (i.1 + 2) (k'' + 2) with hi2 | hi2
          · rw [Nat.mod_eq_of_lt hi2] at hval; omega
          · have heq : i.1 + 2 = k'' + 2 := by omega
            rw [heq, Nat.mod_self] at hval; omega
        · have heq : i.1 + 1 = k'' + 2 := by omega
          rw [heq, Nat.mod_self, zero_add, h1] at hval; omega
  have hnondeg : poly.HasNondegenerateEdges := by
    intro i heq
    have hex : ∃ j : Fin k, j ≠ i ∧ j ≠ finRotate k i := by
      have hcard : ({i, finRotate k i} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ ({i, finRotate k i} : Finset (Fin k))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hj
      exact ⟨j, hj.1, hj.2⟩
    obtain ⟨j, hji, hjr⟩ := hex
    have hpos := hccw i j hji hjr
    rw [heq, cross2D_self_left] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hnondeg, ?_⟩
  intro i j x hij ⟨s, hs, hsx⟩ ⟨t, ht, htx⟩
  have hcross0 : cross2D (poly i) (poly (finRotate k i)) x = 0 := by
    rw [← hsx, cross2D_lineMap, cross2D_self_right, cross2D_self_mid]
    ring
  rw [← htx, cross2D_lineMap] at hcross0
  have hj_ge : 0 ≤ cross2D (poly i) (poly (finRotate k i)) (poly j) := by
    by_cases hjr : j = finRotate k i
    · rw [hjr, cross2D_self_mid]
    · exact (hccw i j hij.symm hjr).le
  have hjr_ge : 0 ≤ cross2D (poly i) (poly (finRotate k i)) (poly (finRotate k j)) := by
    by_cases hri : finRotate k j = i
    · rw [hri, cross2D_self_right]
    · exact (hccw i (finRotate k j) hri (fun h ↦ hij ((finRotate k).injective h).symm)).le
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hcj0 : cross2D (poly i) (poly (finRotate k i)) (poly j) = 0 := by linarith
    have hjr : j = finRotate k i := by
      by_contra hne
      linarith [hccw i j hij.symm hne]
    exact Or.inl ⟨hjr, by simpa using htx.symm⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hcr0 : cross2D (poly i) (poly (finRotate k i)) (poly (finRotate k j)) = 0 := by
        linarith
      have hri : finRotate k j = i := by
        by_contra hne
        linarith [hccw i (finRotate k j) hne (fun h ↦ hij ((finRotate k).injective h).symm)]
      exact Or.inr ⟨hri.symm, by simpa [hri] using htx.symm⟩
    · exfalso
      have hc1 : cross2D (poly i) (poly (finRotate k i)) (poly j) = 0 := by nlinarith
      have hc2 : cross2D (poly i) (poly (finRotate k i)) (poly (finRotate k j)) = 0 := by
        nlinarith
      have hjr : j = finRotate k i := by
        by_contra hne
        linarith [hccw i j hij.symm hne]
      have hri : finRotate k j = i := by
        by_contra hne
        linarith [hccw i (finRotate k j) hne (fun h ↦ hij ((finRotate k).injective h).symm)]
      exact hrot_rot_ne i (by rw [← hjr, hri])

/-- **End-to-end `0`-or-`2`-bridge theorem on the Jarvis-march convex hull `CH(P ∪ Q)`
(`main.tex:356-358`):** given two simple polygons `P, Q` with disjoint relative interiors, disjoint
vertex sets, and vertices in `GeneralPosition`, `jarvisMachine` constructs the simple convex hull
polygon `H` with `polygonRegion H = convexHull ℝ (polygonRegion P ∪ polygonRegion Q)`, auto-labels
each hull vertex by membership in `V(P)` vs `V(Q)`, and proves that the number of bridge edges is
`0` or `2` (and when `0`, `Q ⊆ CH(P) ∨ P ⊆ CH(Q)`). -/
theorem jarvis_bridgeCount_eq_zero_or_two {P Q : PlanarSimplePolygon}
    (hdisj : Disjoint (polygonRelInterior P) (polygonRelInterior Q))
    (hvdisj : Disjoint (polygonVertices P.toPolygon) (polygonVertices Q.toPolygon))
    (hgp : GeneralPosition (polygonVertices P.toPolygon ∪ polygonVertices Q.toPolygon)) :
    ∃ (H : PlanarSimplePolygon) (label : Fin H.numVertices → Bool),
      polygonRegion H = convexHull ℝ (polygonRegion P ∪ polygonRegion Q) ∧
      polygonRegion P ⊆ polygonRegion H ∧
      polygonRegion Q ⊆ polygonRegion H ∧
      (∀ i : Fin H.numVertices,
        (label i = true ↔ H.toPolygon i ∈ polygonVertices P.toPolygon) ∧
        (label i = false ↔ H.toPolygon i ∈ polygonVertices Q.toPolygon)) ∧
      ((Finset.univ.filter fun i : Fin H.numVertices ↦
          label i ≠ label (finRotate H.numVertices i)).card = 0 ∨
       (Finset.univ.filter fun i : Fin H.numVertices ↦
          label i ≠ label (finRotate H.numVertices i)).card = 2) ∧
      ((Finset.univ.filter fun i : Fin H.numVertices ↦
          label i ≠ label (finRotate H.numVertices i)).card = 0 →
        polygonRegion Q ⊆ convexHull ℝ (polygonRegion P) ∨
        polygonRegion P ⊆ convexHull ℝ (polygonRegion Q)) := by
  classical
  have hP3 : 3 ≤ P.numVertices := P.isSimple.three_le
  have hQ3 : 3 ≤ Q.numVertices := Q.isSimple.three_le
  set m : ℕ := P.numVertices + Q.numVertices
  have hm6 : 6 ≤ m := by omega
  let pts : Fin m → ℂ := fun i ↦
    if h : (i : ℕ) < P.numVertices then P.toPolygon ⟨i.1, h⟩
    else Q.toPolygon ⟨i.1 - P.numVertices, by omega⟩
  have hinjP := simplePolygon_vertices_injective P
  have hinjQ := simplePolygon_vertices_injective Q
  have hinj : Function.Injective pts := by
    intro i j heq
    dsimp [pts] at heq
    split_ifs at heq with hi hj hj
    · exact Fin.ext (by simpa using congrArg Fin.val (hinjP heq))
    · exfalso
      exact Set.disjoint_left.mp hvdisj
        (mem_polygonVertices_iff.mpr ⟨⟨i.1, hi⟩, rfl⟩)
        (mem_polygonVertices_iff.mpr ⟨⟨j.1 - P.numVertices, by omega⟩, heq.symm⟩)
    · exfalso
      exact Set.disjoint_left.mp hvdisj
        (mem_polygonVertices_iff.mpr ⟨⟨j.1, hj⟩, rfl⟩)
        (mem_polygonVertices_iff.mpr ⟨⟨i.1 - P.numVertices, by omega⟩, heq⟩)
    · have hval : i.1 - P.numVertices = j.1 - P.numVertices := by
        simpa using congrArg Fin.val (hinjQ heq)
      exact Fin.ext (by omega)
  have hrange : Set.range pts = polygonVertices P.toPolygon ∪ polygonVertices Q.toPolygon := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [pts]
      split_ifs with h
      · exact Or.inl (mem_polygonVertices_iff.mpr ⟨⟨i.1, h⟩, rfl⟩)
      · exact Or.inr (mem_polygonVertices_iff.mpr ⟨⟨i.1 - P.numVertices, by omega⟩, rfl⟩)
    · rintro (hP | hQ)
      · obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hP
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        simp [pts, i.isLt]
      · obtain ⟨j, rfl⟩ := mem_polygonVertices_iff.mp hQ
        refine ⟨⟨P.numVertices + j.1, by omega⟩, ?_⟩
        simp [pts]
  have hgp' : GeneralPosition (Set.range pts) := hgp.mono hrange.subset
  obtain ⟨out, -, -, -, -, hne, hvalid, hchain, hclosed, hnodup, -⟩ :=
    jarvisMachine_executes (n := m) (by omega) hinj hgp'
  set k := out.length
  have hk1 : 1 ≤ k := List.length_pos_iff_ne_nil.mpr hne
  have hk3 : 3 ≤ k := by
    by_contra hklt
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with hk1' | hk2'
    · have hget : out.getLast hne = out[0] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : out.head hne = out[0] := List.head_eq_getElem hne
      have h0 : (out[0]'(by omega)).2 = (out[0]'(by omega)).1 := by
        simpa [hget, hhead] using hclosed hne
      exact (isClockwiseHullEdge_iff.mp (hvalid _ (List.getElem_mem (by omega)))).1 h0.symm
    · have hc0 := hchain 0 (by omega)
      have hget : out.getLast hne = out[1] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : out.head hne = out[0] := List.head_eq_getElem hne
      have hcl : (out[1]'(by omega)).2 = (out[0]'(by omega)).1 := by
        simpa [hget, hhead] using hclosed hne
      set u := (out[0]'(by omega)).1
      set v := (out[0]'(by omega)).2
      have huv1 : IsClockwiseHullEdge pts u v := hvalid _ (List.getElem_mem (by omega))
      have huv2 : IsClockwiseHullEdge pts v u := by
        have h := hvalid _ (List.getElem_mem (by omega : 1 < out.length))
        rwa [← hc0, hcl] at h
      have hne_w : (Finset.univ \ ({u, v} : Finset (Fin m))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        have hle2 : ({u, v} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hw⟩ := hne_w
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hw
      have hle1 : cross2D (pts u) (pts v) (pts w) ≤ 0 := (isClockwiseHullEdge_iff.mp huv1).2 w
      have hle2 : cross2D (pts v) (pts u) (pts w) ≤ 0 := (isClockwiseHullEdge_iff.mp huv2).2 w
      have hswap : cross2D (pts v) (pts u) (pts w) = -cross2D (pts u) (pts v) (pts w) := by
        rw [cross2D_eq, cross2D_eq]; ring
      have h0 : cross2D (pts u) (pts v) (pts w) = 0 := by linarith
      exact hgp'.not_collinear ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
        (fun h ↦ (isClockwiseHullEdge_iff.mp huv1).1 (hinj h))
        (fun h ↦ hw.2 (hinj h).symm) (fun h ↦ hw.1 (hinj h).symm)
        ((cross2D_eq_zero_iff_collinear _ _ _).mp h0)
  have hkpos : 0 < k := by omega
  let revFst : List (Fin m) := (out.map Prod.fst).reverse
  have hrevLen : revFst.length = k := by simp [revFst, k]
  let hullIdx : Fin k → Fin m := fun i ↦ revFst[i.1]'(by rw [hrevLen]; exact i.isLt)
  have hhull_inj : Function.Injective hullIdx := by
    intro i j hij
    have hnd : revFst.Nodup := List.nodup_reverse.mpr hnodup
    have hfin : (⟨i.1, by rw [hrevLen]; exact i.isLt⟩ : Fin revFst.length) =
        ⟨j.1, by rw [hrevLen]; exact j.isLt⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hij
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hhull_get : ∀ i : Fin k,
      hullIdx i = (out[k - 1 - i.1]'(by omega)).1 := fun i ↦ by
    dsimp [hullIdx, revFst]
    rw [List.getElem_reverse]
    simp [List.length_map, k]
  have hrot_val : ∀ (n : ℕ) (i : Fin n), ((finRotate n i : Fin n) : ℕ) = (i.1 + 1) % n :=
    fun n i ↦ by
      cases n with
      | zero => exact Fin.elim0 i
      | succ m' =>
        cases m' with
        | zero => simp
        | succ m'' => rw [finRotate_apply, Fin.val_add, Fin.val_one]
  have hhull_edge : ∀ i : Fin k, (hullIdx (finRotate k i), hullIdx i) ∈ out := by
    intro i
    rcases lt_or_ge (i.1 + 1) k with hi1 | hi1
    · have hrot : finRotate k i = ⟨i.1 + 1, hi1⟩ :=
        Fin.ext (by rw [hrot_val, Nat.mod_eq_of_lt hi1])
      rw [hrot, hhull_get ⟨i.1 + 1, hi1⟩, hhull_get i]
      set r : ℕ := k - 1 - (i.1 + 1)
      have hr1 : r + 1 < out.length := by change r + 1 < k; omega
      have hc := hchain r hr1
      have hr_eq : k - 1 - i.1 = r + 1 := by omega
      simp only [hr_eq]
      rw [← hc]
      exact List.getElem_mem (Nat.lt_of_succ_lt hr1)
    · have hi_last : i.1 = k - 1 := by omega
      have hrot : finRotate k i = ⟨0, hkpos⟩ :=
        Fin.ext (by rw [hrot_val, Fin.val_mk, show i.1 + 1 = k by omega, Nat.mod_self])
      rw [hrot, hhull_get ⟨0, hkpos⟩, hhull_get i]
      simp only [Nat.sub_zero, hi_last, Nat.sub_self]
      have hget : out.getLast hne = out[k - 1]'(by omega) := List.getLast_eq_getElem hne
      have hhead : out.head hne = out[0]'(by omega) := List.head_eq_getElem hne
      have hcl : (out[k - 1]'(by omega)).2 = (out[0]'(by omega)).1 := by
        simpa [hget, hhead] using hclosed hne
      rw [← hcl]
      exact List.getElem_mem (by omega)
  let Hpoly : Polygon ℂ k := ⟨fun i ↦ pts (hullIdx i)⟩
  have hpts_nonneg : ∀ (i : Fin k) (w : Fin m),
      0 ≤ cross2D (Hpoly i) (Hpoly (finRotate k i)) (pts w) := by
    intro i w
    have hedge := hvalid _ (hhull_edge i)
    have hswap : cross2D (pts (hullIdx i)) (pts (hullIdx (finRotate k i))) (pts w) =
        -cross2D (pts (hullIdx (finRotate k i))) (pts (hullIdx i)) (pts w) := by
      rw [cross2D_eq, cross2D_eq]; ring
    change 0 ≤ cross2D (pts (hullIdx i)) (pts (hullIdx (finRotate k i))) (pts w)
    linarith [(isClockwiseHullEdge_iff.mp hedge).2 w]
  have hccw : ∀ i j : Fin k, j ≠ i → j ≠ finRotate k i →
      0 < cross2D (Hpoly i) (Hpoly (finRotate k i)) (Hpoly j) := by
    intro i j hji hjr
    have hle := hpts_nonneg i (hullIdx j)
    refine lt_of_le_of_ne hle ?_
    intro h0
    have hne1 : hullIdx i ≠ hullIdx (finRotate k i) :=
      (isClockwiseHullEdge_iff.mp (hvalid _ (hhull_edge i))).1.symm
    have hne2 : hullIdx (finRotate k i) ≠ hullIdx j := fun h ↦ hjr (hhull_inj h).symm
    have hne3 : hullIdx i ≠ hullIdx j := fun h ↦ hji (hhull_inj h).symm
    exact hgp'.not_collinear ⟨hullIdx i, rfl⟩ ⟨hullIdx (finRotate k i), rfl⟩ ⟨hullIdx j, rfl⟩
      (fun h ↦ hne1 (hinj h)) (fun h ↦ hne2 (hinj h)) (fun h ↦ hne3 (hinj h))
      ((cross2D_eq_zero_iff_collinear _ _ _).mp h0.symm)
  let H : PlanarSimplePolygon :=
    { numVertices := k
      neZero := ⟨by omega⟩
      toPolygon := Hpoly
      isSimple := isSimple_of_ccw_convex hk3 Hpoly hccw }
  obtain ⟨-, hH_reg_half, hH_reg_ch⟩ :=
    convexPolygon_relInterior_and_region H (by change 3 ≤ k; exact hk3) hccw
  have hPH : polygonRegion P ⊆ polygonRegion H := by
    have hvertP : polygonVertices P.toPolygon ⊆ polygonRegion H := by
      intro z hz
      obtain ⟨u, rfl⟩ := mem_polygonVertices_iff.mp hz
      have hmem : P.toPolygon u = pts ⟨u.1, by omega⟩ := by simp [pts, u.isLt]
      rw [hmem, hH_reg_half]
      intro i
      exact hpts_nonneg i ⟨u.1, by omega⟩
    have hconvH : Convex ℝ (polygonRegion H) := by rw [hH_reg_ch]; exact convex_convexHull ℝ _
    exact (subset_convexHull ℝ _).trans <| by
      rw [convexHull_region_eq_vertices]; exact convexHull_min hvertP hconvH
  have hQH : polygonRegion Q ⊆ polygonRegion H := by
    have hvertQ : polygonVertices Q.toPolygon ⊆ polygonRegion H := by
      intro z hz
      obtain ⟨v, rfl⟩ := mem_polygonVertices_iff.mp hz
      have hmem : Q.toPolygon v = pts ⟨P.numVertices + v.1, by omega⟩ := by simp [pts]
      rw [hmem, hH_reg_half]
      intro i
      exact hpts_nonneg i ⟨P.numVertices + v.1, by omega⟩
    have hconvH : Convex ℝ (polygonRegion H) := by rw [hH_reg_ch]; exact convex_convexHull ℝ _
    exact (subset_convexHull ℝ _).trans <| by
      rw [convexHull_region_eq_vertices]; exact convexHull_min hvertQ hconvH
  have hH_ch : polygonRegion H = convexHull ℝ (polygonRegion P ∪ polygonRegion Q) := by
    apply Subset.antisymm
    · rw [hH_reg_ch]
      refine convexHull_min (fun z hz ↦ subset_convexHull ℝ _ ?_) (convex_convexHull ℝ _)
      obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hz
      have hmem : H.toPolygon i ∈ Set.range pts := ⟨hullIdx i, rfl⟩
      rw [hrange] at hmem
      rcases hmem with hP | hQ
      · obtain ⟨u, hu⟩ := mem_polygonVertices_iff.mp hP
        exact Or.inl (hu ▸ vertex_mem_region P u)
      · obtain ⟨v, hv⟩ := mem_polygonVertices_iff.mp hQ
        exact Or.inr (hv ▸ vertex_mem_region Q v)
    · exact convexHull_min (union_subset hPH hQH) (by rw [hH_reg_ch]; exact convex_convexHull ℝ _)
  let label : Fin H.numVertices → Bool := fun i ↦ decide ((hullIdx i).1 < P.numVertices)
  have hlabel_iff : ∀ i : Fin H.numVertices,
      (label i = true ↔ H.toPolygon i ∈ polygonVertices P.toPolygon) ∧
      (label i = false ↔ H.toPolygon i ∈ polygonVertices Q.toPolygon) := by
    intro i
    dsimp [label]
    change (decide ((hullIdx i).1 < P.numVertices) = true ↔
        pts (hullIdx i) ∈ polygonVertices P.toPolygon) ∧
      (decide ((hullIdx i).1 < P.numVertices) = false ↔
        pts (hullIdx i) ∈ polygonVertices Q.toPolygon)
    by_cases hlt : (hullIdx i).1 < P.numVertices
    · have hPmem : pts (hullIdx i) ∈ polygonVertices P.toPolygon :=
        mem_polygonVertices_iff.mpr ⟨⟨(hullIdx i).1, hlt⟩, by simp [pts, hlt]⟩
      have hQnot : pts (hullIdx i) ∉ polygonVertices Q.toPolygon :=
        fun hQ ↦ Set.disjoint_left.mp hvdisj hPmem hQ
      simp [hlt, hPmem, hQnot]
    · have hQmem : pts (hullIdx i) ∈ polygonVertices Q.toPolygon :=
        mem_polygonVertices_iff.mpr
          ⟨⟨(hullIdx i).1 - P.numVertices, by omega⟩, by simp [pts, hlt]⟩
      have hPnot : pts (hullIdx i) ∉ polygonVertices P.toPolygon :=
        fun hP ↦ Set.disjoint_left.mp hvdisj hP hQmem
      simp [hlt, hQmem, hPnot]
  have hlabel' : ∀ i : Fin H.numVertices,
      (label i = true → ∃ u : Fin P.numVertices, H.toPolygon i = P.toPolygon u) ∧
      (label i = false → ∃ v : Fin Q.numVertices, H.toPolygon i = Q.toPolygon v) := fun i ↦
    ⟨fun h ↦ by
      obtain ⟨u, hu⟩ := mem_polygonVertices_iff.mp ((hlabel_iff i).1.mp h)
      exact ⟨u, hu.symm⟩,
     fun h ↦ by
      obtain ⟨v, hv⟩ := mem_polygonVertices_iff.mp ((hlabel_iff i).2.mp h)
      exact ⟨v, hv.symm⟩⟩
  obtain ⟨hdich, hzero⟩ := bridgeCount_eq_zero_or_two hdisj hPH hQH label hlabel'
  refine ⟨H, label, hH_ch, hPH, hQH, hlabel_iff, hdich, fun h0 ↦ ?_⟩
  rcases hzero h0 with hP_all | hQ_all
  · left
    have hH_sub : polygonVertices H.toPolygon ⊆ convexHull ℝ (polygonRegion P) := by
      intro z hz
      obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hz
      obtain ⟨u, hu⟩ := (hlabel' i).1 (hP_all i)
      exact subset_convexHull ℝ _ (hu ▸ vertex_mem_region P u)
    exact hQH.trans <| by rw [hH_reg_ch]; exact convexHull_min hH_sub (convex_convexHull ℝ _)
  · right
    have hH_sub : polygonVertices H.toPolygon ⊆ convexHull ℝ (polygonRegion Q) := by
      intro z hz
      obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hz
      obtain ⟨v, hv⟩ := (hlabel' i).2 (hQ_all i)
      exact subset_convexHull ℝ _ (hv ▸ vertex_mem_region Q v)
    exact hPH.trans <| by rw [hH_reg_ch]; exact convexHull_min hH_sub (convex_convexHull ℝ _)

/-- **Toussaint's `0`-or-`2`-bridge theorem for alongside polygons (`main.tex:356-358`):**
direct specialization of `jarvis_bridgeCount_eq_zero_or_two` to `IsAlongside P Q`. -/
theorem bridgeCount_eq_zero_or_two_of_isAlongside {P Q : PlanarSimplePolygon}
    (halong : IsAlongside P Q)
    (hvdisj : Disjoint (polygonVertices P.toPolygon) (polygonVertices Q.toPolygon))
    (hgp : GeneralPosition (polygonVertices P.toPolygon ∪ polygonVertices Q.toPolygon)) :
    ∃ (H : PlanarSimplePolygon) (label : Fin H.numVertices → Bool),
      polygonRegion H = convexHull ℝ (polygonRegion P ∪ polygonRegion Q) ∧
      polygonRegion P ⊆ polygonRegion H ∧
      polygonRegion Q ⊆ polygonRegion H ∧
      (∀ i : Fin H.numVertices,
        (label i = true ↔ H.toPolygon i ∈ polygonVertices P.toPolygon) ∧
        (label i = false ↔ H.toPolygon i ∈ polygonVertices Q.toPolygon)) ∧
      ((Finset.univ.filter fun i : Fin H.numVertices ↦
          label i ≠ label (finRotate H.numVertices i)).card = 0 ∨
       (Finset.univ.filter fun i : Fin H.numVertices ↦
          label i ≠ label (finRotate H.numVertices i)).card = 2) ∧
      ((Finset.univ.filter fun i : Fin H.numVertices ↦
          label i ≠ label (finRotate H.numVertices i)).card = 0 →
        polygonRegion Q ⊆ convexHull ℝ (polygonRegion P) ∨
        polygonRegion P ⊆ convexHull ℝ (polygonRegion Q)) :=
  jarvis_bridgeCount_eq_zero_or_two
    ((isAlongside_iff.mp halong).1.mono_right (relInterior_subset_region Q)) hvdisj hgp

end Papers.arxiv_2411_10043
