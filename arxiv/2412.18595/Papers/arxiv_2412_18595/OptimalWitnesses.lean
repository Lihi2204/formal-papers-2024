module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import Papers.arxiv_2412_18595.DesarguesPetersen
public import Papers.arxiv_2412_18595.Subdivision

import PaperLib.Topology.Path.Arc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses: $K_6$ and Optimal $1$-Planar $K_8 - M$

This module constructs concrete, $0$-`sorry` non-vacuity witnesses for full-crossing, locally
maximal, poppy, and optimal $1$-planar graphs from `arXiv:2412.18595v1` (*The basis number of
1-planar graphs*) under standard Lean axioms:

* **$K_6$ (`(⊤ : SimpleGraph (Fin 6))`, `ml1p.tex` Table 1 L1744)**: general-position straight-line
  $1$-plane drawing on concentric triangles (`k6Coords`), `IsLocallyMaximalOnePlanar`,
  `IsFullCrossingOnePlanar`, `IsPoppyOnePlanar`, and `basisNumber (⊤ : SimpleGraph (Fin 6)) = 3`.
* **$K_8 - M$ (`k8MinusMatching : SimpleGraph (Fin 8)`, `ml1p.tex` Section 4.1 L831–834)**: the
  $8$-vertex, $24$-edge optimal $1$-planar graph obtained by deleting a $4$-edge perfect matching
  from $K_8$, verified via smoothing a single uncrossed degree-$2$ subdivision in a $9$-vertex
  straight-line $1$-plane drawing (`IsOnePlanar`, `IsOptimalOnePlanar`, `IsFullCrossingOnePlanar`,
  and `IsPoppyOnePlanar`).

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1 L760–834
and Section 4.4 Table 1 L1744).
-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped Graph Sym2 unitInterval

/-! ### 1. $K_6$: Full-Crossing and Locally Maximal $1$-Planar Witness with `basisNumber = 3` -/

section CompleteGraphSix

private instance instDecidableRelTopFin6 : DecidableRel (⊤ : SimpleGraph (Fin 6)).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

private def k6Coords : Fin 6 → ℤ × ℤ :=
  ![(0, 6), (-6, -4), (6, -4), (0, 2), (-2, -1), (2, -1)]

private def k6AdjBool (i j : Fin 6) : Bool := decide (i ≠ j)

private lemma valid_k6Coords : validOnePlaneIntCoords 6 k6AdjBool k6Coords = true := by decide

private def k6Vertex (i : Fin 6) : ℂ := intPoint (k6Coords i)

private noncomputable def k6Arc : ∀ ⦃u v : Fin 6⦄, (⊤ : SimpleGraph (Fin 6)).Adj u v →
    _root_.Path (k6Vertex u) (k6Vertex v) :=
  fun u v _ ↦ _root_.Path.segment (k6Vertex u) (k6Vertex v)

private theorem isOnePlaneDrawing_k6 :
    IsOnePlaneDrawing (⊤ : SimpleGraph (Fin 6)) k6Vertex k6Arc :=
  isOnePlaneDrawing_segment_of_equiv_fin (Equiv.refl (Fin 6)) k6AdjBool k6Coords
    (fun _ _ h ↦ ⟨decide_eq_true h, decide_eq_true h.symm⟩) valid_k6Coords

/-- $K_6$ (`(⊤ : SimpleGraph (Fin 6))`) is $1$-planar. -/
theorem isOnePlanar_top_fin6 : IsOnePlanar (⊤ : SimpleGraph (Fin 6)) :=
  isOnePlaneDrawing_k6.isOnePlanar

/-- $K_6$ (`(⊤ : SimpleGraph (Fin 6))`) is locally maximal $1$-planar. -/
theorem isLocallyMaximalOnePlanar_top_fin6 :
    IsLocallyMaximalOnePlanar (⊤ : SimpleGraph (Fin 6)) := by
  refine ⟨k6Vertex, k6Arc, isOnePlaneDrawing_k6, fun u v w y _ _ hcr ↦ ?_⟩
  have hdisj := isOnePlaneDrawing_k6.isGoodDrawing.disjoint_of_edgePairCrosses hcr
  simp only [SimpleGraph.top_adj]
  exact ⟨fun h ↦ hdisj u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩,
    fun h ↦ hdisj u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩,
    fun h ↦ hdisj v ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩,
    fun h ↦ hdisj v ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩⟩

private lemma orient2dReal_val (a b c : ℂ) :
    orient2dReal a b c = (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := rfl

private lemma orient2dReal_self_line (a b : ℂ) (s : ℝ) :
    orient2dReal a b ((1 - s) • a + s • b) = 0 := by
  simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma orient2dReal_affine (a b c d : ℂ) (s : ℝ) :
    orient2dReal a b ((1 - s) • c + s • d) =
      (1 - s) * orient2dReal a b c + s * orient2dReal a b d := by
  simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma segStraddlesInt_true_iff (a b c d : ℤ × ℤ) :
    segStraddlesInt a b c d = true ↔
      orient2dInt a b c * orient2dInt a b d < 0 ∧ orient2dInt c d a * orient2dInt c d b < 0 :=
  decide_eq_true_iff

private lemma k6_no_collinear :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      orient2dInt (k6Coords i) (k6Coords j) (k6Coords k) ≠ 0 := by
  decide

private lemma k6_segStraddles_of_inter {a b c d : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    {z : ℂ} (hz : z ∈ (_root_.Path.segment (k6Vertex a) (k6Vertex b) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (k6Vertex c) (k6Vertex d) '' Ioo (0 : I) 1)) :
    segStraddlesInt (k6Coords a) (k6Coords b) (k6Coords c) (k6Coords d) = true := by
  obtain ⟨s, hs, hzs⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz.1
  obtain ⟨t, ht, hzt⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz.2
  have hab_lin : 0 = (1 - t) * (orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) : ℝ) +
      t * (orient2dInt (k6Coords a) (k6Coords b) (k6Coords d) : ℝ) := by
    have h1 : orient2dReal (k6Vertex a) (k6Vertex b) z = 0 :=
      hzs ▸ orient2dReal_self_line (k6Vertex a) (k6Vertex b) s
    have h2 : orient2dReal (k6Vertex a) (k6Vertex b) z =
        (1 - t) * orient2dReal (k6Vertex a) (k6Vertex b) (k6Vertex c) +
          t * orient2dReal (k6Vertex a) (k6Vertex b) (k6Vertex d) :=
      hzt ▸ orient2dReal_affine (k6Vertex a) (k6Vertex b) (k6Vertex c) (k6Vertex d) t
    rw [h1] at h2
    simpa only [k6Vertex, orient2dReal_intPoint] using h2
  have hcd_lin : 0 = (1 - s) * (orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) : ℝ) +
      s * (orient2dInt (k6Coords c) (k6Coords d) (k6Coords b) : ℝ) := by
    have h1 : orient2dReal (k6Vertex c) (k6Vertex d) z = 0 :=
      hzt ▸ orient2dReal_self_line (k6Vertex c) (k6Vertex d) t
    have h2 : orient2dReal (k6Vertex c) (k6Vertex d) z =
        (1 - s) * orient2dReal (k6Vertex c) (k6Vertex d) (k6Vertex a) +
          s * orient2dReal (k6Vertex c) (k6Vertex d) (k6Vertex b) :=
      hzs ▸ orient2dReal_affine (k6Vertex c) (k6Vertex d) (k6Vertex a) (k6Vertex b) s
    rw [h1] at h2
    simpa only [k6Vertex, orient2dReal_intPoint] using h2
  have h1c : (orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (k6_no_collinear a b c hab hac hbc)
  have h2a : (orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (k6_no_collinear c d a hcd hac.symm had.symm)
  have hp1 : ((orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) *
      orient2dInt (k6Coords a) (k6Coords b) (k6Coords d) : ℤ) : ℝ) < 0 := by
    push_cast
    have hmul : (1 - t) * (orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) : ℝ) ^ 2 +
        t * ((orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) : ℝ) *
          (orient2dInt (k6Coords a) (k6Coords b) (k6Coords d) : ℝ)) = 0 := by
      linear_combination (orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) : ℝ) * hab_lin.symm
    have hpos : 0 < (1 - t) * (orient2dInt (k6Coords a) (k6Coords b) (k6Coords c) : ℝ) ^ 2 :=
      mul_pos (by linarith [ht.2]) (sq_pos_of_ne_zero h1c)
    by_contra! hge
    linarith [mul_nonneg ht.1.le hge]
  have hp2 : ((orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) *
      orient2dInt (k6Coords c) (k6Coords d) (k6Coords b) : ℤ) : ℝ) < 0 := by
    push_cast
    have hmul : (1 - s) * (orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) : ℝ) ^ 2 +
        s * ((orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) : ℝ) *
          (orient2dInt (k6Coords c) (k6Coords d) (k6Coords b) : ℝ)) = 0 := by
      linear_combination (orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) : ℝ) * hcd_lin.symm
    have hpos : 0 < (1 - s) * (orient2dInt (k6Coords c) (k6Coords d) (k6Coords a) : ℝ) ^ 2 :=
      mul_pos (by linarith [hs.2]) (sq_pos_of_ne_zero h2a)
    by_contra! hge
    linarith [mul_nonneg hs.1.le hge]
  exact (segStraddlesInt_true_iff _ _ _ _).mpr ⟨Int.cast_lt_zero.mp hp1, Int.cast_lt_zero.mp hp2⟩

private lemma k6_straddle_cases :
    ∀ a b c d : Fin 6, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      segStraddlesInt (k6Coords a) (k6Coords b) (k6Coords c) (k6Coords d) = true →
      s(s(a, b), s(c, d)) = s(s((0 : Fin 6), 4), s((1 : Fin 6), 3)) ∨
        s(s(a, b), s(c, d)) = s(s((1 : Fin 6), 5), s((2 : Fin 6), 4)) ∨
        s(s(a, b), s(c, d)) = s(s((2 : Fin 6), 3), s((0 : Fin 6), 5)) := by
  decide

private def k6Quad (m : Fin 3) : Fin 4 → Fin 6 :=
  match m with
  | 0 => ![0, 1, 4, 3]
  | 1 => ![1, 2, 5, 4]
  | 2 => ![2, 0, 3, 5]

private lemma k6Quad_skeleton_no_straddle :
    ∀ (m : Fin 3) (i : Fin 4) (c d : Fin 6),
      c ≠ d → k6Quad m i ≠ c → k6Quad m i ≠ d → k6Quad m (i + 1) ≠ c → k6Quad m (i + 1) ≠ d →
      segStraddlesInt (k6Coords (k6Quad m i)) (k6Coords (k6Quad m (i + 1)))
        (k6Coords c) (k6Coords d) = false := by
  decide

private lemma k6Quad_skeleton_adj (m : Fin 3) (i : Fin 4) :
    (skeleton (⊤ : SimpleGraph (Fin 6)) k6Vertex k6Arc).Adj
      (k6Quad m i) (k6Quad m (i + 1)) := by
  have hne : k6Quad m i ≠ k6Quad m (i + 1) := by revert m i; decide
  refine ⟨hne, ?_⟩
  rintro ⟨e', hcr⟩
  have hm' : e' ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet :=
    IsCrossedEdge.mem_edgeSet ⟨s(k6Quad m i, k6Quad m (i + 1)), Sym2.eq_swap ▸ hcr⟩
  induction e' using Sym2.ind with | _ c d =>
  have hcd : c ≠ d := hm'
  have hdisj := isOnePlaneDrawing_k6.isGoodDrawing.disjoint_of_edgePairCrosses hcr
  obtain ⟨_, z, hz⟩ := (isOnePlaneDrawing_k6.isGoodDrawing.edgePairCrosses_mk_iff hne hcd).mp hcr
  have hstr := k6_segStraddles_of_inter hne hcd
    (fun h ↦ hdisj (k6Quad m i) ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩)
    (fun h ↦ hdisj (k6Quad m i) ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩)
    (fun h ↦ hdisj (k6Quad m (i + 1)) ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩) hz
  have hfalse := k6Quad_skeleton_no_straddle m i c d hcd
    (fun h ↦ hdisj (k6Quad m i) ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩)
    (fun h ↦ hdisj (k6Quad m i) ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩)
    (fun h ↦ hdisj (k6Quad m (i + 1)) ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩)
    (fun h ↦ hdisj (k6Quad m (i + 1)) ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩)
  exact Bool.false_ne_true (hfalse.symm.trans hstr)

private lemma k6Quad_props :
    ∀ m : Fin 3,
      (∀ i j : Fin 4, i ≠ j → k6Quad m i ≠ k6Quad m j) ∧
      (∀ i : Fin 4,
        0 < orient2dInt (k6Coords (k6Quad m i)) (k6Coords (k6Quad m (i + 1)))
              (k6Coords (k6Quad m (i + 2))) ∧
        0 < orient2dInt (k6Coords (k6Quad m i)) (k6Coords (k6Quad m (i + 1)))
              (k6Coords (k6Quad m (i - 1)))) ∧
      (∀ w : Fin 6, ∃ i : Fin 4,
        orient2dInt (k6Coords (k6Quad m i)) (k6Coords (k6Quad m (i + 1))) (k6Coords w) ≤ 0) ∧
      (∀ a b : Fin 6, a ≠ b →
        s(a, b) ≠ s(k6Quad m 0, k6Quad m 2) → s(a, b) ≠ s(k6Quad m 1, k6Quad m 3) →
        ∃ i : Fin 4,
          orient2dInt (k6Coords (k6Quad m i)) (k6Coords (k6Quad m (i + 1))) (k6Coords a) ≤ 0 ∧
          orient2dInt (k6Coords (k6Quad m i)) (k6Coords (k6Quad m (i + 1))) (k6Coords b) ≤ 0) := by
  decide

private lemma continuous_orient2dReal (a b : ℂ) : Continuous (orient2dReal a b) := by
  change Continuous fun c : ℂ ↦ (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)
  fun_prop

private lemma orient2dInt_self_left (a b : ℤ × ℤ) : orient2dInt a b a = 0 := by
  change (b.1 - a.1) * (a.2 - a.2) - (b.2 - a.2) * (a.1 - a.1) = 0
  ring

private lemma orient2dInt_self_right (a b : ℤ × ℤ) : orient2dInt a b b = 0 := by
  change (b.1 - a.1) * (b.2 - a.2) - (b.2 - a.2) * (b.1 - a.1) = 0
  ring

private lemma isFullCrossing_of_k6Quad (x : Crossing (⊤ : SimpleGraph (Fin 6)) k6Vertex k6Arc)
    (m : Fin 3) (hx_eq : x.1 = s(s(k6Quad m 0, k6Quad m 2), s(k6Quad m 1, k6Quad m 3))) :
    IsFullCrossing isOnePlaneDrawing_k6 x := by
  let u := k6Quad m
  obtain ⟨hu_inj_fn, hconv, hv_out, he_sep⟩ := k6Quad_props m
  have hu_inj : Injective u := fun i j hij ↦ by_contra fun hne ↦ hu_inj_fn i j hne hij
  have h02 : (⊤ : SimpleGraph (Fin 6)).Adj (u 0) (u 2) := hu_inj.ne (by decide)
  have h13 : (⊤ : SimpleGraph (Fin 6)).Adj (u 1) (u 3) := hu_inj.ne (by decide)
  let skirt : ∀ i : Fin 4, (skeleton (⊤ : SimpleGraph (Fin 6)) k6Vertex k6Arc).Walk
      (u i) (u (i + 1)) :=
    fun i ↦ Walk.cons (k6Quad_skeleton_adj m i) Walk.nil
  have hlist : skirtCycleList skirt = [u 0, u 1, u 2, u 3] := rfl
  have hnodup : (skirtCycleList skirt).Nodup := by
    rw [hlist]
    simp [hu_inj.ne (by decide : (0 : Fin 4) ≠ 1), hu_inj.ne (by decide : (0 : Fin 4) ≠ 2),
      hu_inj.ne (by decide : (0 : Fin 4) ≠ 3), hu_inj.ne (by decide : (1 : Fin 4) ≠ 2),
      hu_inj.ne (by decide : (1 : Fin 4) ≠ 3), hu_inj.ne (by decide : (2 : Fin 4) ≠ 3)]
  let C := ChenYuPlanar.cycleCurve k6Vertex (skeletonArc k6Arc) (skirtCycleList skirt)
  let Ω : Set ℂ := ⋂ i : Fin 4, {z : ℂ | 0 < orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) z}
  have hΩ_open : IsOpen Ω :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_orient2dReal _ _)
  have hx_inter := crossingPoint_mem_inter isOnePlaneDrawing_k6 x h02 h13 hx_eq
  obtain ⟨s₀, hs₀, hxs₀⟩ := (mem_segment_Ioo_iff_real _ _ _).mp hx_inter.1
  have hx_Ω : crossingPoint isOnePlaneDrawing_k6 x ∈ Ω := by
    rw [Set.mem_iInter]
    intro i
    change 0 < orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1)))
      (crossingPoint isOnePlaneDrawing_k6 x)
    rw [← hxs₀]
    have hlin : orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1)))
        ((1 - s₀) • k6Vertex (u 0) + s₀ • k6Vertex (u 2)) =
        (1 - s₀) * (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords (u 0)) : ℝ) +
          s₀ * (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords (u 2)) : ℝ) := by
      rw [← orient2dReal_intPoint, ← orient2dReal_intPoint]
      change orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1)))
        ((1 - s₀) • k6Vertex (u 0) + s₀ • k6Vertex (u 2)) =
        (1 - s₀) * orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) (k6Vertex (u 0)) +
          s₀ * orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) (k6Vertex (u 2))
      simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hlin]
    fin_cases i
    · change 0 < (1 - s₀) *
          (orient2dInt (k6Coords (u 0)) (k6Coords (u 1)) (k6Coords (u 0)) : ℝ) +
        s₀ * (orient2dInt (k6Coords (u 0)) (k6Coords (u 1)) (k6Coords (u 2)) : ℝ)
      have hpos : (0 : ℝ) < (orient2dInt (k6Coords (u 0)) (k6Coords (u 1)) (k6Coords (u 2)) : ℝ) :=
        Int.cast_pos.mpr (hconv 0).1
      rw [orient2dInt_self_left]; push_cast; nlinarith [hs₀.1]
    · change 0 < (1 - s₀) *
          (orient2dInt (k6Coords (u 1)) (k6Coords (u 2)) (k6Coords (u 0)) : ℝ) +
        s₀ * (orient2dInt (k6Coords (u 1)) (k6Coords (u 2)) (k6Coords (u 2)) : ℝ)
      have hpos : (0 : ℝ) < (orient2dInt (k6Coords (u 1)) (k6Coords (u 2)) (k6Coords (u 0)) : ℝ) :=
        Int.cast_pos.mpr (hconv 1).2
      rw [orient2dInt_self_right]; push_cast; nlinarith [hs₀.2]
    · change 0 < (1 - s₀) *
          (orient2dInt (k6Coords (u 2)) (k6Coords (u 3)) (k6Coords (u 0)) : ℝ) +
        s₀ * (orient2dInt (k6Coords (u 2)) (k6Coords (u 3)) (k6Coords (u 2)) : ℝ)
      have hpos : (0 : ℝ) < (orient2dInt (k6Coords (u 2)) (k6Coords (u 3)) (k6Coords (u 0)) : ℝ) :=
        Int.cast_pos.mpr (hconv 2).1
      rw [orient2dInt_self_left]; push_cast; nlinarith [hs₀.2]
    · change 0 < (1 - s₀) *
          (orient2dInt (k6Coords (u 3)) (k6Coords (u 0)) (k6Coords (u 0)) : ℝ) +
        s₀ * (orient2dInt (k6Coords (u 3)) (k6Coords (u 0)) (k6Coords (u 2)) : ℝ)
      have hpos : (0 : ℝ) < (orient2dInt (k6Coords (u 3)) (k6Coords (u 0)) (k6Coords (u 2)) : ℝ) :=
        Int.cast_pos.mpr (hconv 3).2
      rw [orient2dInt_self_right]; push_cast; nlinarith [hs₀.1]
  have hedge_in_C : ∀ i : Fin 4,
      range (_root_.Path.segment (k6Vertex (u i)) (k6Vertex (u (i + 1)))) ⊆ C := by
    intro i
    have hmem : s(u i, u (i + 1)) ∈ ChenYuPlanar.cycleEdgeSet (skirtCycleList skirt) := by
      rw [hlist]
      refine ⟨i.1, by simp, ?_⟩
      fin_cases i <;> simp
    exact ChenYuPlanar.edge_range_subset_cycleCurve
      (G := skeleton (⊤ : SimpleGraph (Fin 6)) k6Vertex k6Arc) (ν := k6Vertex)
      (γ := skeletonArc k6Arc) (k6Quad_skeleton_adj m i) hmem
  have hcl_sub : closure Ω ⊆ Ω ∪ C := by
    have hcl_le : closure Ω ⊆
        ⋂ i : Fin 4, {z : ℂ | 0 ≤ orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) z} :=
      closure_minimal
        (fun z hz ↦ Set.mem_iInter.mpr fun i ↦
          le_of_lt (show 0 < orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) z from
            Set.mem_iInter.mp hz i))
        (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_orient2dReal _ _))
    intro z hzcl
    have hge := Set.mem_iInter.mp (hcl_le hzcl)
    by_cases hall : ∀ i : Fin 4, 0 < orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) z
    · exact Or.inl (Set.mem_iInter.mpr hall)
    · push Not at hall
      obtain ⟨i, hi_le⟩ := hall
      have hi0 : orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) z = 0 :=
        le_antisymm hi_le (hge i)
      let p := k6Vertex (u i)
      let q := k6Vertex (u (i + 1))
      have hpq : p ≠ q :=
        isOnePlaneDrawing_k6.isGoodDrawing.injective_vertex.ne
          (hu_inj.ne (by fin_cases i <;> decide))
      let dx : ℝ := q.re - p.re
      let dy : ℝ := q.im - p.im
      have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
        by_contra! hle
        have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
        have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
        exact hpq (Complex.ext (by dsimp [dx] at hdx; linarith) (by dsimp [dy] at hdy; linarith))
      let t : ℝ := ((z.re - p.re) * dx + (z.im - p.im) * dy) / (dx ^ 2 + dy ^ 2)
      have hz_line : (1 - t) • p + t • q = z := by
        have ht_mul : t * (dx ^ 2 + dy ^ 2) = (z.re - p.re) * dx + (z.im - p.im) * dy :=
          div_mul_cancel₀ _ hd_pos.ne'
        have hor : dx * (z.im - p.im) - dy * (z.re - p.re) = 0 := hi0
        have hqre : q.re - p.re = dx := rfl
        have hqim : q.im - p.im = dy := rfl
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hmul : ((1 - t) * p.re + t * q.re - z.re) * (dx ^ 2 + dy ^ 2) = 0 := by
            linear_combination dx * ht_mul +
              (t * (dx ^ 2 + dy ^ 2)) * hqre + dy * hor
          rcases mul_eq_zero.mp hmul with h0 | hd0
          · linarith
          · exact (hd_pos.ne' hd0).elim
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          have hmul : ((1 - t) * p.im + t * q.im - z.im) * (dx ^ 2 + dy ^ 2) = 0 := by
            linear_combination dy * ht_mul +
              (t * (dx ^ 2 + dy ^ 2)) * hqim - dx * hor
          rcases mul_eq_zero.mp hmul with h0 | hd0
          · linarith
          · exact (hd_pos.ne' hd0).elim
      have ht0 : 0 ≤ t := by
        have hprev : 0 ≤ orient2dReal (k6Vertex (u (i - 1))) (k6Vertex (u (i - 1 + 1))) z :=
          hge (i - 1)
        rw [sub_add_cancel] at hprev
        change 0 ≤ orient2dReal (k6Vertex (u (i - 1))) p z at hprev
        rw [← hz_line] at hprev
        have hlin : orient2dReal (k6Vertex (u (i - 1))) p ((1 - t) • p + t • q) =
            t * (orient2dInt (k6Coords (u (i - 1))) (k6Coords (u i))
              (k6Coords (u (i + 1))) : ℝ) := by
          rw [← orient2dReal_intPoint]
          change orient2dReal (k6Vertex (u (i - 1))) p ((1 - t) • p + t • q) =
            t * orient2dReal (k6Vertex (u (i - 1))) p q
          simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hlin] at hprev
        have hc_pos : (0 : ℝ) < (orient2dInt (k6Coords (u (i - 1))) (k6Coords (u i))
            (k6Coords (u (i + 1))) : ℝ) := by
          have hstep : i - 1 + 1 = i := sub_add_cancel i 1
          have hstep2 : i - 1 + 2 = i + 1 := by fin_cases i <;> decide
          simpa only [hstep, hstep2] using Int.cast_pos.mpr (hconv (i - 1)).1
        nlinarith
      have ht1 : t ≤ 1 := by
        have hnext : 0 ≤ orient2dReal q (k6Vertex (u (i + 1 + 1))) z := hge (i + 1)
        rw [← hz_line] at hnext
        have hlin : orient2dReal q (k6Vertex (u (i + 1 + 1))) ((1 - t) • p + t • q) =
            (1 - t) * (orient2dInt (k6Coords (u (i + 1))) (k6Coords (u (i + 1 + 1)))
              (k6Coords (u i)) : ℝ) := by
          rw [← orient2dReal_intPoint]
          change orient2dReal q (k6Vertex (u (i + 1 + 1))) ((1 - t) • p + t • q) =
            (1 - t) * orient2dReal q (k6Vertex (u (i + 1 + 1))) p
          simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hlin] at hnext
        have hc_pos : (0 : ℝ) < (orient2dInt (k6Coords (u (i + 1))) (k6Coords (u (i + 1 + 1)))
            (k6Coords (u i)) : ℝ) := by
          have hstep : i + 1 - 1 = i := add_sub_cancel_right i 1
          simpa only [hstep] using Int.cast_pos.mpr (hconv (i + 1)).2
        nlinarith
      refine Or.inr (hedge_in_C i ⟨⟨t, ⟨ht0, ht1⟩⟩, ?_⟩)
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      exact hz_line
  have hcomp_sub : connectedComponentIn Cᶜ (crossingPoint isOnePlaneDrawing_k6 x) ⊆ Ω := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hΩ_open
      ⟨crossingPoint isOnePlaneDrawing_k6 x, ?_, hx_Ω⟩ fun z ⟨hzcl, hzcomp⟩ ↦ ?_
    · refine mem_connectedComponentIn fun hxC ↦ ?_
      obtain ⟨a, b, hab, _, hzr⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hxC
      exact crossingPoint_notMem_skeleton_planarDrawingSet isOnePlaneDrawing_k6 x
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzr⟩))
    · exact (hcl_sub hzcl).resolve_right (connectedComponentIn_subset Cᶜ _ hzcomp)
  let P : CrossingPoppy isOnePlaneDrawing_k6 x :=
    { u := u
      u_inj := hu_inj
      adj_02 := h02
      adj_13 := h13
      crossing_eq := hx_eq
      skirt := skirt
      skirt_isPath := fun i ↦
        Walk.IsPath.cons Walk.IsPath.nil (by simpa using (k6Quad_skeleton_adj m i).ne)
      nodup_surroundingCycle := hnodup
      vertex_notMem_region := fun w hw ↦ by
        have hwΩ := hcomp_sub hw
        obtain ⟨i, hi_le⟩ := hv_out w
        have hi_pos := Set.mem_iInter.mp hwΩ i
        change 0 < orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) (k6Vertex w) at hi_pos
        simp only [k6Vertex, orient2dReal_intPoint] at hi_pos
        exact not_lt_of_ge (Int.cast_nonpos.mpr hi_le) hi_pos
      edge_disjoint_region := fun a b hab hnot_mem ↦ by
        rw [Set.disjoint_left]
        intro z hzIoo hzReg
        have hzΩ := hcomp_sub hzReg
        rw [hx_eq, Sym2.mem_iff, not_or] at hnot_mem
        obtain ⟨i, ha_le, hb_le⟩ := he_sep a b hab hnot_mem.1 hnot_mem.2
        obtain ⟨t, ht, hzt⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hzIoo
        have hi_pos := Set.mem_iInter.mp hzΩ i
        change 0 < orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) z at hi_pos
        rw [← hzt] at hi_pos
        have hlin : orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1)))
            ((1 - t) • k6Vertex a + t • k6Vertex b) =
            (1 - t) * (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords a) : ℝ) +
              t * (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords b) : ℝ) := by
          rw [← orient2dReal_intPoint, ← orient2dReal_intPoint]
          change orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1)))
            ((1 - t) • k6Vertex a + t • k6Vertex b) =
            (1 - t) * orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) (k6Vertex a) +
              t * orient2dReal (k6Vertex (u i)) (k6Vertex (u (i + 1))) (k6Vertex b)
          simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hlin] at hi_pos
        have haR : (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords a) : ℝ) ≤ 0 :=
          Int.cast_nonpos.mpr ha_le
        have hbR : (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords b) : ℝ) ≤ 0 :=
          Int.cast_nonpos.mpr hb_le
        have h1 : (1 - t) *
            (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords a) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) haR
        have h2 : t *
            (orient2dInt (k6Coords (u i)) (k6Coords (u (i + 1))) (k6Coords b) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht.1.le hbR
        linarith }
  exact ⟨P, fun _ ↦ rfl⟩

/-- $K_6$ (`(⊤ : SimpleGraph (Fin 6))`) is full-crossing $1$-planar. -/
theorem isFullCrossingOnePlanar_top_fin6 :
    IsFullCrossingOnePlanar (⊤ : SimpleGraph (Fin 6)) := by
  refine ⟨k6Vertex, k6Arc, isOnePlaneDrawing_k6, fun x ↦ ?_⟩
  obtain ⟨a, b, c, d, hab, hcd, hx_eq, _, hz_ne⟩ := x.2
  have hcr : (⊤ : SimpleGraph (Fin 6)).EdgePairCrosses k6Vertex k6Arc s(s(a, b), s(c, d)) :=
    hx_eq ▸ x.2
  have hdisj := isOnePlaneDrawing_k6.isGoodDrawing.disjoint_of_edgePairCrosses hcr
  obtain ⟨z, hz⟩ := hz_ne
  have hstr := k6_segStraddles_of_inter hab hcd
    (fun h ↦ hdisj a ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩)
    (fun h ↦ hdisj a ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩)
    (fun h ↦ hdisj b ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩) hz
  rcases k6_straddle_cases a b c d hab hcd
    (fun h ↦ hdisj a ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩)
    (fun h ↦ hdisj a ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩)
    (fun h ↦ hdisj b ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩)
    (fun h ↦ hdisj b ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩) hstr with
    h0 | h1 | h2
  · exact isFullCrossing_of_k6Quad x 0 (hx_eq.trans h0)
  · exact isFullCrossing_of_k6Quad x 1 (hx_eq.trans h1)
  · exact isFullCrossing_of_k6Quad x 2 (hx_eq.trans h2)

/-- $K_6$ (`(⊤ : SimpleGraph (Fin 6))`) is poppy $1$-planar. -/
theorem isPoppyOnePlanar_top_fin6 : IsPoppyOnePlanar (⊤ : SimpleGraph (Fin 6)) :=
  isFullCrossingOnePlanar_top_fin6.isPoppyOnePlanar

private def k6TriCycle (a b c : Fin 6) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (⊤ : SimpleGraph (Fin 6)).cycleSpace :=
  closedWalkCycle (G := (⊤ : SimpleGraph (Fin 6))) <|
    Walk.cons hab <| Walk.cons hbc <| Walk.cons hca Walk.nil

private def k6BasisCycle : Fin 10 → (⊤ : SimpleGraph (Fin 6)).cycleSpace
  | 0 => k6TriCycle 0 1 4 (by decide) (by decide) (by decide)
  | 1 => k6TriCycle 0 1 5 (by decide) (by decide) (by decide)
  | 2 => k6TriCycle 0 2 3 (by decide) (by decide) (by decide)
  | 3 => k6TriCycle 0 2 4 (by decide) (by decide) (by decide)
  | 4 => k6TriCycle 0 4 5 (by decide) (by decide) (by decide)
  | 5 => k6TriCycle 1 2 5 (by decide) (by decide) (by decide)
  | 6 => k6TriCycle 1 3 5 (by decide) (by decide) (by decide)
  | 7 => k6TriCycle 2 3 4 (by decide) (by decide) (by decide)
  | 8 => k6TriCycle 2 4 5 (by decide) (by decide) (by decide)
  | 9 => k6TriCycle 3 4 5 (by decide) (by decide) (by decide)

private lemma cyclomaticNumber_top_fin6 :
    (⊤ : SimpleGraph (Fin 6)).cyclomaticNumber = 10 := by
  have hconn : (⊤ : SimpleGraph (Fin 6)).Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      rcases eq_or_ne u v with rfl | hne
      · exact .rfl
      · exact SimpleGraph.Adj.reachable hne
  have hc : Nat.card (⊤ : SimpleGraph (Fin 6)).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  have he : (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 15 := by decide
  rw [SimpleGraph.cyclomaticNumber_def, he, hc, Fintype.card_fin]

private def k6EdgePair : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)]

private def k6TriVal (a b c u v : Fin 6) : ZMod 2 :=
  if s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, a) then 1 else 0

private def k6BasisMat : Fin 10 → Fin 15 → ZMod 2 := fun i r ↦
  let p := k6EdgePair r
  match i with
  | 0 => k6TriVal 0 1 4 p.1 p.2
  | 1 => k6TriVal 0 1 5 p.1 p.2
  | 2 => k6TriVal 0 2 3 p.1 p.2
  | 3 => k6TriVal 0 2 4 p.1 p.2
  | 4 => k6TriVal 0 4 5 p.1 p.2
  | 5 => k6TriVal 1 2 5 p.1 p.2
  | 6 => k6TriVal 1 3 5 p.1 p.2
  | 7 => k6TriVal 2 3 4 p.1 p.2
  | 8 => k6TriVal 2 4 5 p.1 p.2
  | 9 => k6TriVal 3 4 5 p.1 p.2

private lemma k6EdgePair_adj (r : Fin 15) :
    (⊤ : SimpleGraph (Fin 6)).Adj (k6EdgePair r).1 (k6EdgePair r).2 := by
  revert r; decide

private lemma k6BasisCycle_apply_pair (i : Fin 10) (r : Fin 15) :
    (k6BasisCycle i).1 ⟨s((k6EdgePair r).1, (k6EdgePair r).2),
      (⊤ : SimpleGraph (Fin 6)).mem_edgeFinset.mpr (k6EdgePair_adj r)⟩ =
      k6BasisMat i r := by
  revert i r; decide

private def k6BasisInv : Fin 10 → Fin 15 → ZMod 2 :=
  ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]]

private lemma k6BasisMat_mul_inv (i j : Fin 10) :
    ∑ r : Fin 15, k6BasisMat i r * k6BasisInv j r = if i = j then 1 else 0 := by
  revert i j; decide

private lemma k6BasisMat_li :
    ∀ f : Fin 10 → ZMod 2,
      (∀ r : Fin 15, ∑ i : Fin 10, f i * k6BasisMat i r = 0) →
      ∀ j : Fin 10, f j = 0 := by
  intro f hf j
  calc f j
      = ∑ i : Fin 10, f i * (if i = j then 1 else 0) := by simp
    _ = ∑ i : Fin 10, f i * (∑ r : Fin 15, k6BasisMat i r * k6BasisInv j r) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [k6BasisMat_mul_inv]
    _ = ∑ r : Fin 15, (∑ i : Fin 10, f i * k6BasisMat i r) * k6BasisInv j r := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = 0 := by simp [hf]

private lemma k6BasisCycle_charge :
    ∀ a b : Fin 6, (hab : (⊤ : SimpleGraph (Fin 6)).Adj a b) →
      (Finset.univ.filter fun i : Fin 10 ↦
        (k6BasisCycle i).1 ⟨s(a, b), (⊤ : SimpleGraph (Fin 6)).mem_edgeFinset.mpr hab⟩ ≠ 0).card
        ≤ 3 := by
  decide

/-- Exact basis number of $K_6$: `basisNumber (⊤ : SimpleGraph (Fin 6)) = 3`. -/
theorem basisNumber_top_fin6 : basisNumber (⊤ : SimpleGraph (Fin 6)) = 3 := by
  have hle : basisNumber (⊤ : SimpleGraph (Fin 6)) ≤ 3 := by
    refine basisNumber_le_iff_exists_isKBasis.mpr ⟨Finset.univ.image k6BasisCycle, ?_⟩
    refine isKBasis_image_fin k6BasisCycle cyclomaticNumber_top_fin6.symm
      (fun f hf ↦ k6BasisMat_li f fun r ↦ ?_) (fun ⟨e, he⟩ ↦ ?_)
    · rw [← hf ⟨s((k6EdgePair r).1, (k6EdgePair r).2),
        (⊤ : SimpleGraph (Fin 6)).mem_edgeFinset.mpr (k6EdgePair_adj r)⟩]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [k6BasisCycle_apply_pair]
    · have heG : e ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet :=
        (⊤ : SimpleGraph (Fin 6)).mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ a b =>
      exact k6BasisCycle_charge a b heG
  have hge : 3 ≤ basisNumber (⊤ : SimpleGraph (Fin 6)) := by
    by_contra! hlt
    obtain ⟨B, hB⟩ :=
      (basisNumber_le_iff_exists_isKBasis (G := (⊤ : SimpleGraph (Fin 6))) (k := 2)).mp (by omega)
    have hbound := girth_mul_cyclomaticNumber_add_one_le_of_isKBasis_two
      (g := 3) SimpleGraph.three_le_egirth hB
    have he : (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 15 := by decide
    rw [cyclomaticNumber_top_fin6, he] at hbound
    omega
  omega

end CompleteGraphSix

/-! ### 2. Optimal $1$-Planar Witness $K_8 - M$ (`ml1p.tex` Section 4.1 L831–834) -/

section OptimalK8MinusMatching

/-- The $8$-vertex, $24$-edge simple graph $K_8 - M$ obtained by deleting the $4$-edge antipodal
matching `{(0, 4), (1, 5), (2, 6), (3, 7)}` from $K_8$. -/
def k8MinusMatching : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ (u.1 + 4) % 8 ≠ v.1
  symm := ⟨fun u v ⟨hne, hmod⟩ ↦ ⟨hne.symm, by revert u v hne hmod; decide⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `k8MinusMatching`. -/
instance instDecidableRelK8MinusMatchingAdj : DecidableRel k8MinusMatching.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.1 + 4) % 8 ≠ v.1))

private lemma injective_trans_of_disjoint_sdiff {a b c : ℂ}
    {p : _root_.Path a b} {q : _root_.Path b c}
    (hp : Injective p) (hq : Injective q)
    (hinter : range p ∩ range q ⊆ {b}) :
    Injective (p.trans q) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [hs, ht, ↓reduceDIte] at hst
    have hEq := congrArg Subtype.val (hp hst)
    dsimp only at hEq
    exact Subtype.ext (by linarith)
  · simp only [hs, ht, ↓reduceDIte] at hst
    have hmem : p ⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ = b :=
      Set.mem_singleton_iff.mp (hinter ⟨⟨_, rfl⟩, ⟨_, hst.symm⟩⟩)
    have ht0 := congrArg Subtype.val (hq (hst.symm.trans (hmem.trans q.source.symm)))
    dsimp only [Set.Icc.coe_zero] at ht0
    linarith
  · simp only [hs, ht, ↓reduceDIte] at hst
    have hmem : q ⟨2 * (s : ℝ) - 1, _⟩ = b :=
      Set.mem_singleton_iff.mp (hinter ⟨⟨_, hst.symm⟩, ⟨_, rfl⟩⟩)
    have hs0 := congrArg Subtype.val (hq (hmem.trans q.source.symm))
    dsimp only [Set.Icc.coe_zero] at hs0
    linarith
  · simp only [hs, ht, ↓reduceDIte] at hst
    have hEq := congrArg Subtype.val (hq hst)
    dsimp only at hEq
    exact Subtype.ext (by linarith)

/-- Smoothing a single degree-`2` subdivision `G.subdivideEdge s(u₀, v₀)` in a `1`-plane drawing
`(ν, γ)` where the first half-edge `s(Sum.inl u₀, Sum.inr ())` is uncrossed and the second
half-edge `s(Sum.inr (), Sum.inl v₀)` is interior-disjoint from edges incident to `u₀` produces a
`1`-plane drawing of `G` (hence `IsOnePlanar G`). -/
private theorem isOnePlanar_of_subdivideEdge_uncrossed {V : Type*}
    {G : SimpleGraph V} {u₀ v₀ : V} (huv₀ : G.Adj u₀ v₀)
    {ν : V ⊕ Unit → ℂ}
    {γ : ∀ ⦃x y : V ⊕ Unit⦄, (G.subdivideEdge s(u₀, v₀)).Adj x y → _root_.Path (ν x) (ν y)}
    (hD : IsOnePlaneDrawing (G.subdivideEdge s(u₀, v₀)) ν γ)
    (hunc : ¬ IsCrossedEdge (G.subdivideEdge s(u₀, v₀)) ν γ s(Sum.inl u₀, Sum.inr ()))
    (hdisj_u₀ : ∀ (c : V) (hc : (G.subdivideEdge s(u₀, v₀)).Adj (Sum.inl u₀) (Sum.inl c)),
      Disjoint (γ (show (G.subdivideEdge s(u₀, v₀)).Adj (Sum.inr ()) (Sum.inl v₀) from
        (G.subdivideEdge_adj_inr_inl s(u₀, v₀) () v₀).mpr (Sym2.mem_mk_right u₀ v₀))
        '' Ioo (0 : I) 1) (γ hc '' Ioo (0 : I) 1)) :
    IsOnePlanar G := by
  classical
  let S := G.subdivideEdge s(u₀, v₀)
  have hG_S : ∀ {a b : V}, s(a, b) ≠ s(u₀, v₀) → G.Adj a b → S.Adj (Sum.inl a) (Sum.inl b) :=
    fun {a b} hne hab ↦ (G.subdivideEdge_adj_inl_inl s(u₀, v₀) a b).mpr ⟨hab, hne⟩
  have hL : S.Adj (Sum.inl u₀) (Sum.inr ()) :=
    (G.subdivideEdge_adj_inl_inr s(u₀, v₀) u₀ ()).mpr (Sym2.mem_mk_left u₀ v₀)
  have hR : S.Adj (Sum.inr ()) (Sum.inl v₀) :=
    (G.subdivideEdge_adj_inr_inl s(u₀, v₀) () v₀).mpr (Sym2.mem_mk_right u₀ v₀)
  let p := γ hL
  let q := γ hR
  have hνS : Injective ν := hD.isGoodDrawing.injective_vertex
  let ν₀ : V → ℂ := fun a ↦ ν (Sum.inl a)
  have hν₀ : Injective ν₀ := hνS.comp Sum.inl_injective
  have hp_inj : Injective p := hD.isGoodDrawing.injective_arc hL
  have hq_inj : Injective q := hD.isGoodDrawing.injective_arc hR
  have hpq_disj_Ioo : Disjoint (p '' Ioo (0 : I) 1) (q '' Ioo (0 : I) 1) :=
    hD.isGoodDrawing.disjoint_image_Ioo_of_incident hL hR
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact nomatch h1
        · exact huv₀.ne (Sum.inl_injective h1))
      ⟨Sum.inr (), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have hpq_inter : range p ∩ range q ⊆ {ν (Sum.inr ())} := by
    rintro z ⟨hzp, hzq⟩
    by_cases hzb : z = ν (Sum.inr ())
    · exact Set.mem_singleton_iff.mpr hzb
    · exfalso
      have hza : z ≠ ν (Sum.inl u₀) := fun hEq ↦ by
        rw [hEq] at hzq
        have hmem : ν (Sum.inl u₀) ∈ range q \ {ν (Sum.inr ()), ν (Sum.inl v₀)} :=
          ⟨hzq, fun hm ↦ hm.elim (fun h ↦ Sum.inl_ne_inr (hνS h))
            (fun h ↦ huv₀.ne (Sum.inl_injective (hνS h)))⟩
        rw [_root_.Path.range_sdiff_endpoints_eq_image_Ioo hq_inj] at hmem
        exact hD.isGoodDrawing.vertex_notMem_image_Ioo hR (Sum.inl u₀) hmem
      have hzc : z ≠ ν (Sum.inl v₀) := fun hEq ↦ by
        rw [hEq] at hzp
        have hmem : ν (Sum.inl v₀) ∈ range p \ {ν (Sum.inl u₀), ν (Sum.inr ())} :=
          ⟨hzp, fun hm ↦ hm.elim (fun h ↦ huv₀.ne.symm (Sum.inl_injective (hνS h)))
            (fun h ↦ Sum.inl_ne_inr (hνS h))⟩
        rw [_root_.Path.range_sdiff_endpoints_eq_image_Ioo hp_inj] at hmem
        exact hD.isGoodDrawing.vertex_notMem_image_Ioo hL (Sum.inl v₀) hmem
      have hp_ioo : z ∈ p '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp_inj]
        exact ⟨hzp, fun hm ↦ hm.elim hza hzb⟩
      have hq_ioo : z ∈ q '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hq_inj]
        exact ⟨hzq, fun hm ↦ hm.elim hzb hzc⟩
      exact Set.disjoint_left.mp hpq_disj_Ioo hp_ioo hq_ioo
  have hpq_inj : Injective (p.trans q) :=
    injective_trans_of_disjoint_sdiff hp_inj hq_inj hpq_inter
  have hpq_ioo : (p.trans q) '' Ioo (0 : I) 1 =
      (p '' Ioo (0 : I) 1) ∪ {ν (Sum.inr ())} ∪ (q '' Ioo (0 : I) 1) := by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hpq_inj, _root_.Path.trans_range,
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp_inj,
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hq_inj]
    ext z
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hzp | hzq, hnot⟩)
      · by_cases hzb : z = ν (Sum.inr ())
        · exact Or.inl (Or.inr hzb)
        · exact Or.inl (Or.inl ⟨hzp, fun h ↦ h.elim (fun h1 ↦ hnot (Or.inl h1)) hzb⟩)
      · by_cases hzb : z = ν (Sum.inr ())
        · exact Or.inl (Or.inr hzb)
        · exact Or.inr ⟨hzq, fun h ↦ h.elim hzb (fun h2 ↦ hnot (Or.inr h2))⟩
    · rintro ((⟨hzp, hp_end⟩ | rfl) | ⟨hzq, hq_end⟩)
      · refine ⟨Or.inl hzp, ?_⟩
        rintro (rfl | rfl)
        · exact hp_end (Or.inl rfl)
        · exact hD.isGoodDrawing.vertex_notMem_image_Ioo hL (Sum.inl v₀)
            ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo hp_inj) ▸ ⟨hzp, hp_end⟩)
      · refine ⟨Or.inl ⟨1, p.target⟩, ?_⟩
        rintro (h1 | h2)
        · exact Sum.inr_ne_inl (hνS h1)
        · exact Sum.inr_ne_inl (hνS h2)
      · refine ⟨Or.inr hzq, ?_⟩
        rintro (rfl | rfl)
        · exact hD.isGoodDrawing.vertex_notMem_image_Ioo hR (Sum.inl u₀)
            ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo hq_inj) ▸ ⟨hzq, hq_end⟩)
        · exact hq_end (Or.inr rfl)
  let γ₀ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν₀ a) (ν₀ b) := fun a b hab ↦
    if h1 : a = u₀ ∧ b = v₀ then (p.trans q).cast (congrArg ν₀ h1.1) (congrArg ν₀ h1.2)
    else if h2 : a = v₀ ∧ b = u₀ then
      (p.trans q).symm.cast (congrArg ν₀ h2.1) (congrArg ν₀ h2.2)
    else
      have hne : s(a, b) ≠ s(u₀, v₀) := fun hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1 ⟨rfl, rfl⟩
        · exact h2 ⟨rfl, rfl⟩
      γ (hG_S hne hab)
  have hγ₀_inj : ∀ ⦃a b : V⦄ (hab : G.Adj a b), Injective (γ₀ hab) := fun a b hab ↦ by
    dsimp only [γ₀]
    split_ifs with h1 h2
    · exact hpq_inj
    · exact (_root_.Path.injective_symm_iff _).mpr hpq_inj
    · exact hD.isGoodDrawing.injective_arc _
  have hcast_range : ∀ {x y x' y' : ℂ} (α : _root_.Path x y) (hx : x' = x) (hy : y' = y),
      range (α.cast hx hy) = range α := by
    rintro x y _ _ α rfl rfl; rfl
  have hγ₀_range_uv : ∀ {a b : V} (hab : G.Adj a b), s(a, b) = s(u₀, v₀) →
      range (γ₀ hab) = range (p.trans q) := fun {a b} hab hs ↦ by
    dsimp only [γ₀]
    by_cases h1 : a = u₀ ∧ b = v₀
    · rw [dite_eq_left h1, hcast_range]
    · have h2 : a = v₀ ∧ b = u₀ := by
        rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (h1 ⟨ha, hb⟩).elim
        · exact ⟨ha, hb⟩
      rw [dite_eq_right h1, dite_eq_left h2, hcast_range, _root_.Path.symm_range]
  have hγ₀_range_ne : ∀ {a b : V} (hab : G.Adj a b) (hne : s(a, b) ≠ s(u₀, v₀)),
      range (γ₀ hab) = range (γ (hG_S hne hab)) := fun {a b} hab hne ↦ by
    dsimp only [γ₀]
    have h1 : ¬ (a = u₀ ∧ b = v₀) := fun ⟨ha, hb⟩ ↦ hne (by rw [ha, hb])
    have h2 : ¬ (a = v₀ ∧ b = u₀) := fun ⟨ha, hb⟩ ↦ hne (by rw [ha, hb, Sym2.eq_swap])
    rw [dite_eq_right h1, dite_eq_right h2]
  have hγ₀_ioo_uv : ∀ {a b : V} (hab : G.Adj a b), s(a, b) = s(u₀, v₀) →
      γ₀ hab '' Ioo (0 : I) 1 = (p.trans q) '' Ioo (0 : I) 1 := fun {a b} hab hs ↦ by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hγ₀_inj hab),
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hpq_inj, hγ₀_range_uv hab hs]
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Set.pair_comm]
  have hγ₀_ioo_ne : ∀ {a b : V} (hab : G.Adj a b) (hne : s(a, b) ≠ s(u₀, v₀)),
      γ₀ hab '' Ioo (0 : I) 1 = γ (hG_S hne hab) '' Ioo (0 : I) 1 := fun {a b} hab hne ↦ by
    dsimp only [γ₀]
    have h1 : ¬ (a = u₀ ∧ b = v₀) := fun ⟨ha, hb⟩ ↦ hne (by rw [ha, hb])
    have h2 : ¬ (a = v₀ ∧ b = u₀) := fun ⟨ha, hb⟩ ↦ hne (by rw [ha, hb, Sym2.eq_swap])
    rw [dite_eq_right h1, dite_eq_right h2]
  have hp_disj_inl : ∀ {a b : V} (h' : S.Adj (Sum.inl a) (Sum.inl b)),
      Disjoint (p '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := fun {a b} h' ↦ by
    rw [Set.disjoint_left]
    intro z hzp hzh'
    have hne : s(Sum.inl u₀, Sum.inr ()) ≠ s(Sum.inl a, Sum.inl b) := fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2
    exact hunc ⟨s(Sum.inl a, Sum.inl b),
      (hD.isGoodDrawing.edgePairCrosses_mk_iff hL h').mpr ⟨hne, z, hzp, hzh'⟩⟩
  have htrans_inter_eq : ∀ {a b : V} (h' : S.Adj (Sum.inl a) (Sum.inl b)),
      ((p.trans q) '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) =
        (q '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) := fun {a b} h' ↦ by
    rw [hpq_ioo]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨?_, hz2⟩, fun ⟨hzq, hz2⟩ ↦ ⟨Or.inr hzq, hz2⟩⟩
    rcases hz1 with (hzp | rfl) | hzq
    · exact (Set.disjoint_left.mp (hp_disj_inl h') hzp hz2).elim
    · exact (hD.isGoodDrawing.vertex_notMem_image_Ioo h' (Sum.inr ()) hz2).elim
    · exact hzq
  have hgood₀ : G.IsGoodDrawing ν₀ γ₀ := by
    refine ⟨hν₀, hγ₀_inj, fun a b hab ↦ ?_, fun a b hab w hw ↦ ?_,
      fun a₁ b₁ a₂ b₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩ ↦ ?_⟩
    · by_cases hs : s(a, b) = s(u₀, v₀)
      · have hs' : s(b, a) = s(u₀, v₀) := Sym2.eq_swap.trans hs
        rw [hγ₀_range_uv hab.symm hs', hγ₀_range_uv hab hs]
      · have hs' : s(b, a) ≠ s(u₀, v₀) := fun h ↦ hs (Sym2.eq_swap.trans h)
        rw [hγ₀_range_ne hab.symm hs', hγ₀_range_ne hab hs]
        exact hD.isGoodDrawing.range_symm (hG_S hs hab)
    · by_cases hs : s(a, b) = s(u₀, v₀)
      · rw [hγ₀_ioo_uv hab hs, hpq_ioo] at hw
        rcases hw with (hwp | hwb) | hwq
        · exact hD.isGoodDrawing.vertex_notMem_image_Ioo hL (Sum.inl w) hwp
        · exact Sum.inl_ne_inr (hνS (Set.mem_singleton_iff.mp hwb))
        · exact hD.isGoodDrawing.vertex_notMem_image_Ioo hR (Sum.inl w) hwq
      · rw [hγ₀_ioo_ne hab hs] at hw
        exact hD.isGoodDrawing.vertex_notMem_image_Ioo (hG_S hs hab) (Sum.inl w) hw
    · have hdisj_uv : ∀ {c d : V} (hcd : G.Adj c d) (hne' : s(c, d) ≠ s(u₀, v₀)),
          (w ∈ s(u₀, v₀) ∧ w ∈ s(c, d)) →
          Disjoint ((p.trans q) '' Ioo (0 : I) 1) (γ (hG_S hne' hcd) '' Ioo (0 : I) 1) := by
        intro c d hcd hne' ⟨hw_uv, hw_cd⟩
        rw [Set.disjoint_iff_inter_eq_empty, htrans_inter_eq]
        rw [← Set.disjoint_iff_inter_eq_empty]
        rcases Sym2.mem_iff.mp hw_uv with rfl | rfl
        · rcases Sym2.mem_iff.mp hw_cd with rfl | rfl
          · exact hdisj_u₀ d (hG_S hne' hcd)
          · rw [← hD.isGoodDrawing.image_Ioo_symm (hG_S hne' hcd)]
            exact hdisj_u₀ c (hG_S hne' hcd).symm
        · exact hD.isGoodDrawing.disjoint_image_Ioo_of_incident hR (hG_S hne' hcd)
            (fun hEq ↦ by rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl h)
            ⟨Sum.inl w, Sym2.mem_mk_right _ _, by
              rcases Sym2.mem_iff.mp hw_cd with rfl | rfl
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _⟩
      by_cases hs₁ : s(a₁, b₁) = s(u₀, v₀) <;> by_cases hs₂ : s(a₂, b₂) = s(u₀, v₀)
      · exact (hne (hs₁.trans hs₂.symm)).elim
      · rw [hγ₀_ioo_uv h₁ hs₁, hγ₀_ioo_ne h₂ hs₂]
        exact hdisj_uv h₂ hs₂ ⟨hs₁ ▸ hw₁, hw₂⟩
      · rw [hγ₀_ioo_ne h₁ hs₁, hγ₀_ioo_uv h₂ hs₂]
        exact (hdisj_uv h₁ hs₁ ⟨hs₂ ▸ hw₂, hw₁⟩).symm
      · rw [hγ₀_ioo_ne h₁ hs₁, hγ₀_ioo_ne h₂ hs₂]
        exact hD.isGoodDrawing.disjoint_image_Ioo_of_incident (hG_S hs₁ h₁) (hG_S hs₂ h₂)
          (fun hEq ↦ hne (Sym2.map.injective (Sum.inl_injective (β := Unit)) hEq))
          ⟨Sum.inl w, by simpa using hw₁, by simpa using hw₂⟩
  let edgeMap : ∀ {a b : V}, G.Adj a b → Sym2 (V ⊕ Unit) := fun {a b} _ ↦
    if s(a, b) = s(u₀, v₀) then s(Sum.inr (), Sum.inl v₀) else s(Sum.inl a, Sum.inl b)
  have hedgeMap_eq : ∀ {a₁ b₁ a₂ b₂ : V} (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂),
      edgeMap h₁ = edgeMap h₂ → s(a₁, b₁) = s(a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hEq
    dsimp only [edgeMap] at hEq
    by_cases hs₁ : s(a₁, b₁) = s(u₀, v₀) <;> by_cases hs₂ : s(a₂, b₂) = s(u₀, v₀)
    · exact hs₁.trans hs₂.symm
    · rw [ite_eq_left hs₁, ite_eq_right hs₂] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Sum.inr_ne_inl h).elim
    · rw [ite_eq_right hs₁, ite_eq_left hs₂] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact (Sum.inl_ne_inr h).elim
    · rw [ite_eq_right hs₁, ite_eq_right hs₂] at hEq
      exact Sym2.map.injective (Sum.inl_injective (β := Unit)) hEq
  have hinter_pair : ∀ {a₁ b₁ a₂ b₂ : V} (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂),
      s(a₁, b₁) ≠ s(a₂, b₂) →
      ∃ (x₁ y₁ x₂ y₂ : V ⊕ Unit) (hS₁ : S.Adj x₁ y₁) (hS₂ : S.Adj x₂ y₂),
        s(x₁, y₁) = edgeMap h₁ ∧ s(x₂, y₂) = edgeMap h₂ ∧ s(x₁, y₁) ≠ s(x₂, y₂) ∧
        (γ₀ h₁ '' Ioo (0 : I) 1) ∩ (γ₀ h₂ '' Ioo (0 : I) 1) =
          (γ hS₁ '' Ioo (0 : I) 1) ∩ (γ hS₂ '' Ioo (0 : I) 1) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne
    have hmap_ne : edgeMap h₁ ≠ edgeMap h₂ := fun h ↦ hne (hedgeMap_eq h₁ h₂ h)
    by_cases hs₁ : s(a₁, b₁) = s(u₀, v₀) <;> by_cases hs₂ : s(a₂, b₂) = s(u₀, v₀)
    · exact (hne (hs₁.trans hs₂.symm)).elim
    · have hm₁ : edgeMap h₁ = s(Sum.inr (), Sum.inl v₀) := ite_eq_left hs₁
      have hm₂ : edgeMap h₂ = s(Sum.inl a₂, Sum.inl b₂) := ite_eq_right hs₂
      refine ⟨Sum.inr (), Sum.inl v₀, Sum.inl a₂, Sum.inl b₂, hR, hG_S hs₂ h₂,
        hm₁.symm, hm₂.symm, by rwa [← hm₁, ← hm₂], ?_⟩
      rw [hγ₀_ioo_uv h₁ hs₁, hγ₀_ioo_ne h₂ hs₂, htrans_inter_eq]
    · have hm₁ : edgeMap h₁ = s(Sum.inl a₁, Sum.inl b₁) := ite_eq_right hs₁
      have hm₂ : edgeMap h₂ = s(Sum.inr (), Sum.inl v₀) := ite_eq_left hs₂
      refine ⟨Sum.inl a₁, Sum.inl b₁, Sum.inr (), Sum.inl v₀, hG_S hs₁ h₁, hR,
        hm₁.symm, hm₂.symm, by rwa [← hm₁, ← hm₂], ?_⟩
      rw [hγ₀_ioo_ne h₁ hs₁, hγ₀_ioo_uv h₂ hs₂, Set.inter_comm, htrans_inter_eq, Set.inter_comm]
    · have hm₁ : edgeMap h₁ = s(Sum.inl a₁, Sum.inl b₁) := ite_eq_right hs₁
      have hm₂ : edgeMap h₂ = s(Sum.inl a₂, Sum.inl b₂) := ite_eq_right hs₂
      refine ⟨Sum.inl a₁, Sum.inl b₁, Sum.inl a₂, Sum.inl b₂, hG_S hs₁ h₁, hG_S hs₂ h₂,
        hm₁.symm, hm₂.symm, by rwa [← hm₁, ← hm₂], ?_⟩
      rw [hγ₀_ioo_ne h₁ hs₁, hγ₀_ioo_ne h₂ hs₂]
  have hsimple₀ : G.IsSimpleDrawing ν₀ γ₀ := by
    refine ⟨hgood₀, fun a₁ b₁ a₂ b₂ h₁ h₂ hne ↦ ?_,
      fun a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
    · obtain ⟨x₁, y₁, x₂, y₂, hS₁, hS₂, _, _, hneS, heq⟩ := hinter_pair h₁ h₂ hne
      rw [heq]
      exact hD.isSimpleDrawing.2.1 hS₁ hS₂ hneS
    · obtain ⟨x₁, y₁, x₂, y₂, hS₁, hS₂, he₁, he₂, hne12, heq12⟩ := hinter_pair h₁ h₂ h12
      obtain ⟨x₁', y₁', x₃, y₃, hS₁', hS₃, he₁', he₃, hne13, heq13⟩ := hinter_pair h₁ h₃ h13
      have hsame₁ : γ hS₁' '' Ioo (0 : I) 1 = γ hS₁ '' Ioo (0 : I) 1 :=
        hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hS₁' hS₁ (he₁'.trans he₁.symm)
      have hne23S : s(x₂, y₂) ≠ s(x₃, y₃) := fun hEq ↦
        h23 (hedgeMap_eq h₂ h₃ (he₂.symm.trans (hEq.trans he₃)))
      have hne13S : s(x₁, y₁) ≠ s(x₃, y₃) := (he₁.trans he₁'.symm) ▸ hne13
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz12, hz3⟩
      have hz12' : z ∈ (γ hS₁ '' Ioo (0 : I) 1) ∩ (γ hS₂ '' Ioo (0 : I) 1) := heq12 ▸ hz12
      have hz13' : z ∈ (γ hS₁' '' Ioo (0 : I) 1) ∩ (γ hS₃ '' Ioo (0 : I) 1) :=
        heq13 ▸ ⟨hz12.1, hz3⟩
      have hem := hD.isSimpleDrawing.2.2 hS₁ hS₂ hS₃ hne12 hne13S hne23S
      exact Set.eq_empty_iff_forall_notMem.mp hem z ⟨hz12', hz13'.2⟩
  have hcross_trans : ∀ {a₂ b₂ : V} (h₂ : G.Adj a₂ b₂) (hs₂ : s(a₂, b₂) ≠ s(u₀, v₀)) {z : ℂ},
      z ∈ ((p.trans q) '' Ioo (0 : I) 1) ∩ (γ (hG_S hs₂ h₂) '' Ioo (0 : I) 1) →
      ArcsCrossAt (p.trans q) (γ (hG_S hs₂ h₂)) z := by
    intro a₂ b₂ h₂ hs₂ z hz
    rw [htrans_inter_eq] at hz
    have hneS : s(Sum.inr (), Sum.inl v₀) ≠ s(Sum.inl a₂, Sum.inl b₂) := fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl h
    have hcrS : ArcsCrossAt q (γ (hG_S hs₂ h₂)) z := hD.arcsCrossAt hR (hG_S hs₂ h₂) hneS hz
    have hz_not_p : z ∉ range p := fun hzp ↦ by
      have hzb : z = ν (Sum.inr ()) :=
        Set.mem_singleton_iff.mp (hpq_inter ⟨hzp, Set.mem_range_of_mem_image q _ hz.1⟩)
      exact hD.isGoodDrawing.vertex_notMem_image_Ioo hR (Sum.inr ()) (hzb ▸ hz.1)
    obtain ⟨U', hU', hz', φ', hU'_sub, hφ0, hφ1, hφ2⟩ :=
      hcrS.shrunk (isCompact_range p.continuous).isClosed.isOpen_compl hz_not_p
    refine ⟨U', hU', hz', φ', hφ0, fun u ↦ ?_, hφ2⟩
    rw [_root_.Path.trans_range, Set.mem_union, ← hφ1 u]
    exact ⟨fun h ↦ h.resolve_left (hU'_sub u.2), Or.inr⟩
  refine ⟨ν₀, γ₀, hsimple₀, fun a b hab ↦ ?_, fun a₁ b₁ a₂ b₂ h₁ h₂ z hne hz ↦ ?_⟩
  · rintro ⟨e₁, z₁⟩ ⟨u₁, v₁, h₁, rfl, hne₁, hz₁⟩ ⟨e₂, z₂⟩ ⟨u₂, v₂, h₂, rfl, hne₂, hz₂⟩
    obtain ⟨x₀, y₀, x₁, y₁, hS₀, hS₁, he₀, he₁, hneS₁, heq₁⟩ := hinter_pair hab h₁ hne₁
    obtain ⟨x₀', y₀', x₂, y₂, hS₀', hS₂, he₀', he₂, hneS₂, heq₂⟩ := hinter_pair hab h₂ hne₂
    have hsame₀ : γ hS₀' '' Ioo (0 : I) 1 = γ hS₀ '' Ioo (0 : I) 1 :=
      hD.isGoodDrawing.image_Ioo_eq_of_mk_eq hS₀' hS₀ (he₀'.trans he₀.symm)
    have hneS₂' : s(x₀, y₀) ≠ s(x₂, y₂) := (he₀.trans he₀'.symm) ▸ hneS₂
    have hz₁' : z₁ ∈ (γ hS₀ '' Ioo (0 : I) 1) ∩ (γ hS₁ '' Ioo (0 : I) 1) := heq₁ ▸ hz₁
    have hz₂' : z₂ ∈ (γ hS₀ '' Ioo (0 : I) 1) ∩ (γ hS₂ '' Ioo (0 : I) 1) := by
      rw [← hsame₀]; exact heq₂ ▸ hz₂
    have hEqS : (s(x₁, y₁), z₁) = (s(x₂, y₂), z₂) :=
      hD.subsingleton_crossingIncidences hS₀
        ⟨x₁, y₁, hS₁, rfl, hneS₁, hz₁'⟩ ⟨x₂, y₂, hS₂, rfl, hneS₂', hz₂'⟩
    rcases Prod.ext_iff.mp hEqS with ⟨hEqFst, hEqSnd⟩
    exact Prod.ext (hedgeMap_eq h₁ h₂ (he₁.symm.trans (hEqFst.trans he₂))) hEqSnd
  · by_cases hs₁ : s(a₁, b₁) = s(u₀, v₀) <;> by_cases hs₂ : s(a₂, b₂) = s(u₀, v₀)
    · exact (hne (hs₁.trans hs₂.symm)).elim
    · rw [hγ₀_ioo_uv h₁ hs₁, hγ₀_ioo_ne h₂ hs₂] at hz
      have hcr := hcross_trans h₂ hs₂ hz
      exact hcr.congr_range (hγ₀_range_uv h₁ hs₁).symm (hγ₀_range_ne h₂ hs₂).symm
    · rw [hγ₀_ioo_ne h₁ hs₁, hγ₀_ioo_uv h₂ hs₂, Set.inter_comm] at hz
      have hcr := (hcross_trans h₁ hs₁ hz).symm
      exact hcr.congr_range (hγ₀_range_ne h₁ hs₁).symm (hγ₀_range_uv h₂ hs₂).symm
    · rw [hγ₀_ioo_ne h₁ hs₁, hγ₀_ioo_ne h₂ hs₂] at hz
      have hneS : s(Sum.inl a₁, Sum.inl b₁) ≠ s(Sum.inl a₂, Sum.inl b₂) := fun hEq ↦
        hne (Sym2.map.injective (Sum.inl_injective (β := Unit)) hEq)
      have hcr := hD.arcsCrossAt (hG_S hs₁ h₁) (hG_S hs₂ h₂) hneS hz
      exact hcr.congr_range (hγ₀_range_ne h₁ hs₁).symm (hγ₀_range_ne h₂ hs₂).symm

private def k8SubEquivFin9 : Fin 8 ⊕ Unit ≃ Fin 9 where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr () => ⟨8, by omega⟩
  invFun j := if h : j.1 < 8 then .inl ⟨j.1, h⟩ else .inr ()
  left_inv
    | .inl i => by simp [i.2]
    | .inr () => by simp
  right_inv j := by
    by_cases h : j.1 < 8
    · simp [h]
    · have hj8 : j.1 = 8 := by omega
      ext; simp [hj8]

private def k8SubCoords : Fin 9 → ℤ × ℤ :=
  ![(-3, 19), (13, -3), (6, -6), (19, -7), (10, -3), (-9, -5), (4, 8), (-2, -2), (-14, -17)]

private instance instDecidableRelK8SubAdj :
    DecidableRel (k8MinusMatching.subdivideEdge s((0 : Fin 8), 2)).Adj := fun x y ↦
  match x, y with
  | .inl a, .inl b =>
      decidable_of_iff (k8MinusMatching.Adj a b ∧ s(a, b) ≠ s((0 : Fin 8), 2))
        (k8MinusMatching.subdivideEdge_adj_inl_inl s(0, 2) a b).symm
  | .inl a, .inr () =>
      decidable_of_iff (a = 0 ∨ a = 2)
        ((k8MinusMatching.subdivideEdge_adj_inl_inr s(0, 2) a ()).trans Sym2.mem_iff).symm
  | .inr (), .inl b =>
      decidable_of_iff (b = 0 ∨ b = 2)
        ((k8MinusMatching.subdivideEdge_adj_inr_inl s(0, 2) () b).trans Sym2.mem_iff).symm
  | .inr (), .inr () => isFalse (k8MinusMatching.subdivideEdge_adj_inr_inr s(0, 2) () ())

private def k8SubAdjBool (i j : Fin 9) : Bool :=
  decide ((k8MinusMatching.subdivideEdge s((0 : Fin 8), 2)).Adj
    (k8SubEquivFin9.symm i) (k8SubEquivFin9.symm j))

private lemma valid_k8SubCoords :
    validOnePlaneIntCoords 9 k8SubAdjBool k8SubCoords = true := by decide

private lemma k8Sub_no_collinear :
    ∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k →
      orient2dInt (k8SubCoords i) (k8SubCoords j) (k8SubCoords k) ≠ 0 := by decide

private lemma k8Sub_uncrossed_check :
    (∀ c d : Fin 9, c ≠ d → (0 : Fin 9) ≠ c → (0 : Fin 9) ≠ d → (8 : Fin 9) ≠ c → (8 : Fin 9) ≠ d →
      segStraddlesInt (k8SubCoords 0) (k8SubCoords 8) (k8SubCoords c) (k8SubCoords d) = false) ∧
    (∀ c : Fin 8, c ≠ 0 →
      segStraddlesInt (k8SubCoords 8) (k8SubCoords 2) (k8SubCoords 0)
        (k8SubCoords ⟨c.1, by omega⟩) = false) := by
  decide

private lemma k8Sub_straddles_of_inter {a b c d : Fin 9}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    {z : ℂ} (hz : z ∈ (_root_.Path.segment (intPoint (k8SubCoords a)) (intPoint (k8SubCoords b)) ''
      Ioo (0 : I) 1) ∩
      (_root_.Path.segment (intPoint (k8SubCoords c)) (intPoint (k8SubCoords d)) ''
        Ioo (0 : I) 1)) :
    segStraddlesInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) (k8SubCoords d) = true := by
  obtain ⟨s, hs, hzs⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz.1
  obtain ⟨t, ht, hzt⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz.2
  have hab_lin : 0 = (1 - t) * (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) : ℝ) +
      t * (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords d) : ℝ) := by
    have h1 : orient2dReal (intPoint (k8SubCoords a)) (intPoint (k8SubCoords b)) z = 0 := by
      rw [← hzs]
      simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2 : orient2dReal (intPoint (k8SubCoords a)) (intPoint (k8SubCoords b)) z =
        (1 - t) * orient2dReal (intPoint (k8SubCoords a)) (intPoint (k8SubCoords b))
            (intPoint (k8SubCoords c)) +
          t * orient2dReal (intPoint (k8SubCoords a)) (intPoint (k8SubCoords b))
            (intPoint (k8SubCoords d)) := by
      rw [← hzt]
      simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1, orient2dReal_intPoint, orient2dReal_intPoint] at h2
    exact h2
  have hcd_lin : 0 = (1 - s) * (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) : ℝ) +
      s * (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords b) : ℝ) := by
    have h1 : orient2dReal (intPoint (k8SubCoords c)) (intPoint (k8SubCoords d)) z = 0 := by
      rw [← hzt]
      simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2 : orient2dReal (intPoint (k8SubCoords c)) (intPoint (k8SubCoords d)) z =
        (1 - s) * orient2dReal (intPoint (k8SubCoords c)) (intPoint (k8SubCoords d))
            (intPoint (k8SubCoords a)) +
          s * orient2dReal (intPoint (k8SubCoords c)) (intPoint (k8SubCoords d))
            (intPoint (k8SubCoords b)) := by
      rw [← hzs]
      simp only [orient2dReal_val, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1, orient2dReal_intPoint, orient2dReal_intPoint] at h2
    exact h2
  have h1c : (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (k8Sub_no_collinear a b c hab hac hbc)
  have h2a : (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (k8Sub_no_collinear c d a hcd hac.symm had.symm)
  have hp1 : ((orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) *
      orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords d) : ℤ) : ℝ) < 0 := by
    push_cast
    have hmul : (1 - t) * (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) : ℝ) ^ 2 +
        t * ((orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) : ℝ) *
          (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords d) : ℝ)) = 0 := by
      linear_combination (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) : ℝ) *
        hab_lin.symm
    have hpos : 0 < (1 - t) *
        (orient2dInt (k8SubCoords a) (k8SubCoords b) (k8SubCoords c) : ℝ) ^ 2 :=
      mul_pos (by linarith [ht.2]) (sq_pos_of_ne_zero h1c)
    by_contra! hge
    linarith [mul_nonneg ht.1.le hge]
  have hp2 : ((orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) *
      orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords b) : ℤ) : ℝ) < 0 := by
    push_cast
    have hmul : (1 - s) * (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) : ℝ) ^ 2 +
        s * ((orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) : ℝ) *
          (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords b) : ℝ)) = 0 := by
      linear_combination (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) : ℝ) *
        hcd_lin.symm
    have hpos : 0 < (1 - s) *
        (orient2dInt (k8SubCoords c) (k8SubCoords d) (k8SubCoords a) : ℝ) ^ 2 :=
      mul_pos (by linarith [hs.2]) (sq_pos_of_ne_zero h2a)
    by_contra! hge
    linarith [mul_nonneg hs.1.le hge]
  exact (segStraddlesInt_true_iff _ _ _ _).mpr ⟨Int.cast_lt_zero.mp hp1, Int.cast_lt_zero.mp hp2⟩

/-- $K_8 - M$ (`k8MinusMatching`) is $1$-planar. -/
theorem isOnePlanar_k8MinusMatching : IsOnePlanar k8MinusMatching := by
  let S := k8MinusMatching.subdivideEdge s((0 : Fin 8), 2)
  let ν : Fin 8 ⊕ Unit → ℂ := fun x ↦ intPoint (k8SubCoords (k8SubEquivFin9 x))
  let γ : ∀ ⦃x y : Fin 8 ⊕ Unit⦄, S.Adj x y → _root_.Path (ν x) (ν y) :=
    fun x y _ ↦ _root_.Path.segment (ν x) (ν y)
  have hD : IsOnePlaneDrawing S ν γ :=
    isOnePlaneDrawing_segment_of_equiv_fin k8SubEquivFin9 k8SubAdjBool k8SubCoords
      (fun u v huv ↦ by simp only [k8SubAdjBool, Equiv.symm_apply_apply]; exact ⟨decide_eq_true huv,
        decide_eq_true huv.symm⟩)
      valid_k8SubCoords
  refine isOnePlanar_of_subdivideEdge_uncrossed (by decide : k8MinusMatching.Adj 0 2) hD ?_ ?_
  · rintro ⟨e', hcr⟩
    have hm' : e' ∈ S.edgeSet :=
      IsCrossedEdge.mem_edgeSet ⟨s(Sum.inl 0, Sum.inr ()), by rwa [Sym2.eq_swap]⟩
    induction e' using Sym2.ind with | _ x y =>
    have hxy : S.Adj x y := hm'
    have hL : S.Adj (Sum.inl 0) (Sum.inr ()) :=
      (k8MinusMatching.subdivideEdge_adj_inl_inr s(0, 2) 0 ()).mpr (Sym2.mem_mk_left 0 2)
    have hdisj := hD.isGoodDrawing.disjoint_of_edgePairCrosses hcr
    obtain ⟨_, z, hz⟩ := (hD.isGoodDrawing.edgePairCrosses_mk_iff hL hxy).mp hcr
    have h0x : (0 : Fin 9) ≠ k8SubEquivFin9 x := fun h ↦ by
      have hx : Sum.inl (0 : Fin 8) = x := k8SubEquivFin9.injective h
      exact hdisj (Sum.inl 0) ⟨Sym2.mem_mk_left _ _, hx ▸ Sym2.mem_mk_left _ _⟩
    have h0y : (0 : Fin 9) ≠ k8SubEquivFin9 y := fun h ↦ by
      have hy : Sum.inl (0 : Fin 8) = y := k8SubEquivFin9.injective h
      exact hdisj (Sum.inl 0) ⟨Sym2.mem_mk_left _ _, hy ▸ Sym2.mem_mk_right _ _⟩
    have h8x : (8 : Fin 9) ≠ k8SubEquivFin9 x := fun h ↦ by
      have hx : Sum.inr () = x := k8SubEquivFin9.injective h
      exact hdisj (Sum.inr ()) ⟨Sym2.mem_mk_right _ _, hx ▸ Sym2.mem_mk_left _ _⟩
    have h8y : (8 : Fin 9) ≠ k8SubEquivFin9 y := fun h ↦ by
      have hy : Sum.inr () = y := k8SubEquivFin9.injective h
      exact hdisj (Sum.inr ()) ⟨Sym2.mem_mk_right _ _, hy ▸ Sym2.mem_mk_right _ _⟩
    have hstr := k8Sub_straddles_of_inter (by decide : (0 : Fin 9) ≠ 8)
      (k8SubEquivFin9.injective.ne hxy.ne) h0x h0y h8x hz
    have hfalse := k8Sub_uncrossed_check.1 (k8SubEquivFin9 x) (k8SubEquivFin9 y)
      (k8SubEquivFin9.injective.ne hxy.ne) h0x h0y h8x h8y
    exact Bool.false_ne_true (hfalse.symm.trans hstr)
  · intro c hc
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hc0 : c ≠ 0 := fun h ↦ hc.1.ne h.symm
    have hstr := k8Sub_straddles_of_inter (by decide : (8 : Fin 9) ≠ 2)
      (fun h ↦ hc0 (Fin.ext (Fin.ext_iff.mp h).symm))
      (by decide)
      (fun h ↦ by
        have hc8 : 8 = c.1 := congrArg Fin.val h
        have hlt := c.2
        omega)
      (by decide) ⟨hz₁, hz₂⟩
    have hfalse := k8Sub_uncrossed_check.2 c hc0
    exact Bool.false_ne_true (hfalse.symm.trans hstr)

/-- Concrete witness for optimal `1`-planar graphs: `k8MinusMatching` (`K_8 - M`) has `8`
vertices, `24 = 4 * 8 - 8` edges, and is optimal `1`-planar (`IsOptimalOnePlanar`). -/
theorem isOptimalOnePlanar_k8MinusMatching : IsOptimalOnePlanar k8MinusMatching := by
  refine ⟨isOnePlanar_k8MinusMatching, ?_, ?_⟩
  · rw [Nat.card_fin]; omega
  · have hedge : k8MinusMatching.edgeFinset.card = 24 := by decide
    rw [← k8MinusMatching.coe_edgeFinset, Set.ncard_coe_finset, hedge, Nat.card_fin]

/-- $K_8 - M$ (`k8MinusMatching`) is full-crossing $1$-planar. -/
theorem isFullCrossingOnePlanar_k8MinusMatching :
    IsFullCrossingOnePlanar k8MinusMatching :=
  isOptimalOnePlanar_k8MinusMatching.isFullCrossingOnePlanar

/-- $K_8 - M$ (`k8MinusMatching`) is poppy $1$-planar. -/
theorem isPoppyOnePlanar_k8MinusMatching :
    IsPoppyOnePlanar k8MinusMatching :=
  isOptimalOnePlanar_k8MinusMatching.isPoppyOnePlanar

end OptimalK8MinusMatching

end Papers.arxiv_2412_18595
