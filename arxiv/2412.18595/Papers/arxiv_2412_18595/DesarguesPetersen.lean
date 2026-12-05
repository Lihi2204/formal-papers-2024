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

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Papers.arxiv_2412_18595.MacLanePlanarity
public import Papers.arxiv_2412_18595.OptimalFullCrossing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 2.3 ($K_{3,4}$), the Petersen Graph, and Proposition 4.20 (Desargues Graph)

This module formalizes the explicit cycle bases, non-planarity, straight-line $1$-planarity, and
local-maximality obstructions for $K_{3,4}$ (`completeBipartiteGraph (Fin 3) (Fin 4)`), the
Petersen graph (`SimpleGraph.generalizedPetersenGraph 5 2`), and the Desargues graph
(`SimpleGraph.generalizedPetersenGraph 10 3`) from `arXiv:2412.18595v1` (*The basis number of
1-planar graphs*) under standard Lean axioms:

* **Example 2.3 (`\label{babyheawood}`, `ml1p.tex` L334–365 & Table 1 L1746)**: non-planarity of
  $K_{3,4}$, explicit $6$-cycle $3$-basis and spanning-tree verification (`basisNumber = 3`),
  straight-line $1$-planarity (`IsOnePlanar`), and `¬ IsLocallyMaximalOnePlanar`.
* **Petersen graph (`SimpleGraph.generalizedPetersenGraph 5 2`, `ml1p.tex` L765, L791, L1201–1206 &
  Table 1 L1752)**: girth lower bound `5 ≤ egirth`, non-planarity, `¬ IsLocallyMaximalOnePlanar`,
  `basisNumber = 3`, and straight-line `IsOnePlanar`.
* **Proposition 4.20 (`\label{prop:des_basis}`, `ml1p.tex` L1916–1945 & Table 1 L1767)**:
  bipartiteness and girth lower bound `6 ≤ egirth` on the Desargues graph `GP(10, 3)`, lower bound
  `3 ≤ basisNumber`, the explicit $11$-cycle $3$-basis `{D_inner} ∪ {D_i}` verified via the
  spanning tree `T` of all spikes plus $9$ outer edges (`basisNumber = 3`), straight-line
  `IsOnePlanar`, and `¬ IsLocallyMaximalOnePlanar`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 2 Example 2.3
L334–365, Section 4.1 L765–791, Section 4.2 L1201–1206, Section 4.4 Table 1 L1739–1777 and
Proposition 4.20 L1916–1945).
-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped Graph Sym2 unitInterval

/-! ### 1. General-Position Integer Straight-Line 1-Plane Drawings and Cycle-Basis Helpers -/

section SharedHelpers

/-- Complex point `(p.1 : ℝ) + (p.2 : ℝ) * I` associated with integer lattice coordinates `p`. -/
@[expose] def intPoint (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

/-- Twice the signed area determinant of three integer lattice points `a, b, c`. -/
@[expose] def orient2dInt (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Twice the signed area determinant of three complex points `a, b, c`. -/
@[expose] def orient2dReal (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- `orient2dReal` on `intPoint` agrees with the cast of `orient2dInt`. -/
lemma orient2dReal_intPoint (a b c : ℤ × ℤ) :
    orient2dReal (intPoint a) (intPoint b) (intPoint c) = (orient2dInt a b c : ℝ) := by
  simp only [orient2dReal, orient2dInt, intPoint]
  push_cast
  ring

/-- Decidable strict straddling predicate for open integer segments `(a, b)` and `(c, d)`. -/
@[expose] def segStraddlesInt (a b c d : ℤ × ℤ) : Bool :=
  decide (orient2dInt a b c * orient2dInt a b d < 0 ∧
    orient2dInt c d a * orient2dInt c d b < 0)

/-- Decidable certificate that `coords : Fin n → ℤ × ℤ` places vertices in general position
(distinct points, no collinear triples) with at most one crossing per straight-line edge. -/
@[expose] def validOnePlaneIntCoords (n : ℕ) (adj : Fin n → Fin n → Bool)
    (coords : Fin n → ℤ × ℤ) : Bool :=
  let vs := List.finRange n
  let edges := vs.flatMap fun i ↦
    vs.filterMap fun j ↦ if decide (i < j) && adj i j then some (i, j) else none
  vs.all (fun i ↦ vs.all fun j ↦ !(decide (i < j)) || decide (coords i ≠ coords j)) &&
  vs.all (fun i ↦ vs.all fun j ↦ !(decide (i < j)) ||
    vs.all fun k ↦ !(decide (j < k)) ||
      decide (orient2dInt (coords i) (coords j) (coords k) ≠ 0)) &&
  edges.all fun e1 ↦
    decide ((edges.filter fun e2 ↦
      decide (e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) &&
        segStraddlesInt (coords e1.1) (coords e1.2) (coords e2.1) (coords e2.2)).length ≤ 1)

/-- Real-parameter characterization of the open straight-line segment between `p` and `q`. -/
lemma mem_segment_Ioo_iff_real (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma orient2dInt_perm_ne_zero {a b c : ℤ × ℤ} (h : orient2dInt a b c ≠ 0) :
    orient2dInt a c b ≠ 0 ∧ orient2dInt b a c ≠ 0 ∧ orient2dInt b c a ≠ 0 ∧
      orient2dInt c a b ≠ 0 ∧ orient2dInt c b a ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> apply h <;>
    simp only [orient2dInt] at h0 ⊢ <;> linarith

private lemma no_collinear_of_valid {n : ℕ} {adj : Fin n → Fin n → Bool}
    {coords : Fin n → ℤ × ℤ} (hv : validOnePlaneIntCoords n adj coords = true) :
    (∀ i j : Fin n, i ≠ j → coords i ≠ coords j) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        orient2dInt (coords i) (coords j) (coords k) ≠ 0) := by
  simp only [validOnePlaneIntCoords, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv
  obtain ⟨⟨hinj_lt, hcol_lt⟩, -⟩ := hv
  have hinj : ∀ i j : Fin n, i ≠ j → coords i ≠ coords j := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hinj_lt i trivial j trivial).resolve_left (not_not.mpr hlt)
    · exact (hij rfl).elim
    · exact ((hinj_lt j trivial i trivial).resolve_left (not_not.mpr hgt)).symm
  have hord : ∀ a b c : Fin n, a < b → b < c →
      orient2dInt (coords a) (coords b) (coords c) ≠ 0 := fun a b c hab hbc ↦
    ((hcol_lt a trivial b trivial).resolve_left (not_not.mpr hab) c trivial).resolve_left
      (not_not.mpr hbc)
  refine ⟨hinj, fun i j k hij hik hjk ↦ ?_⟩
  rcases lt_trichotomy i j with hij' | rfl | hji'
  · rcases lt_trichotomy j k with hjk' | rfl | hkj'
    · exact hord i j k hij' hjk'
    · exact (hjk rfl).elim
    · rcases lt_trichotomy i k with hik' | rfl | hki'
      · exact (orient2dInt_perm_ne_zero (hord i k j hik' hkj')).1
      · exact (hik rfl).elim
      · exact (orient2dInt_perm_ne_zero (hord k i j hki' hij')).2.2.1
  · exact (hij rfl).elim
  · rcases lt_trichotomy i k with hik' | rfl | hki'
    · exact (orient2dInt_perm_ne_zero (hord j i k hji' hik')).2.1
    · exact (hik rfl).elim
    · rcases lt_trichotomy j k with hjk' | rfl | hkj'
      · exact (orient2dInt_perm_ne_zero (hord j k i hjk' hki')).2.2.2.1
      · exact (hjk rfl).elim
      · exact (orient2dInt_perm_ne_zero (hord k j i hkj' hji')).2.2.2.2

private lemma straddles_of_inter_nonempty {a b c d : ℤ × ℤ}
    (habc : orient2dInt a b c ≠ 0) (hcda : orient2dInt c d a ≠ 0)
    {z : ℂ} (hz : z ∈ (_root_.Path.segment (intPoint a) (intPoint b) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (intPoint c) (intPoint d) '' Ioo (0 : I) 1)) :
    segStraddlesInt a b c d = true := by
  obtain ⟨s, hs, hzs⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz.1
  obtain ⟨t, ht, hzt⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz.2
  have hab_z : orient2dReal (intPoint a) (intPoint b) z = 0 := by
    rw [← hzs]
    simp only [orient2dReal, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hab_lin : orient2dReal (intPoint a) (intPoint b) z =
      (1 - t) * orient2dReal (intPoint a) (intPoint b) (intPoint c) +
        t * orient2dReal (intPoint a) (intPoint b) (intPoint d) := by
    rw [← hzt]
    simp only [orient2dReal, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcd_z : orient2dReal (intPoint c) (intPoint d) z = 0 := by
    rw [← hzt]
    simp only [orient2dReal, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcd_lin : orient2dReal (intPoint c) (intPoint d) z =
      (1 - s) * orient2dReal (intPoint c) (intPoint d) (intPoint a) +
        s * orient2dReal (intPoint c) (intPoint d) (intPoint b) := by
    rw [← hzs]
    simp only [orient2dReal, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hab_z, orient2dReal_intPoint, orient2dReal_intPoint] at hab_lin
  rw [hcd_z, orient2dReal_intPoint, orient2dReal_intPoint] at hcd_lin
  have h1c : (orient2dInt a b c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr habc
  have h2a : (orient2dInt c d a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hcda
  have hprod1_real : ((orient2dInt a b c * orient2dInt a b d : ℤ) : ℝ) < 0 := by
    push_cast
    have hmul : (1 - t) * (orient2dInt a b c : ℝ) ^ 2 +
        t * ((orient2dInt a b c : ℝ) * (orient2dInt a b d : ℝ)) = 0 := by
      linear_combination (orient2dInt a b c : ℝ) * hab_lin.symm
    have hpos : 0 < (1 - t) * (orient2dInt a b c : ℝ) ^ 2 :=
      mul_pos (by linarith [ht.2]) (sq_pos_of_ne_zero h1c)
    by_contra! hge
    linarith [mul_nonneg ht.1.le hge]
  have hprod2_real : ((orient2dInt c d a * orient2dInt c d b : ℤ) : ℝ) < 0 := by
    push_cast
    have hmul : (1 - s) * (orient2dInt c d a : ℝ) ^ 2 +
        s * ((orient2dInt c d a : ℝ) * (orient2dInt c d b : ℝ)) = 0 := by
      linear_combination (orient2dInt c d a : ℝ) * hcd_lin.symm
    have hpos : 0 < (1 - s) * (orient2dInt c d a : ℝ) ^ 2 :=
      mul_pos (by linarith [hs.2]) (sq_pos_of_ne_zero h2a)
    by_contra! hge
    linarith [mul_nonneg hs.1.le hge]
  simp only [segStraddlesInt, decide_eq_true_eq]
  exact ⟨Int.cast_lt_zero.mp hprod1_real, Int.cast_lt_zero.mp hprod2_real⟩

/-- General-position integer lattice coordinates passing `validOnePlaneIntCoords` yield a
straight-line `IsOnePlaneDrawing` of `G`. -/
theorem isOnePlaneDrawing_segment_of_equiv_fin {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (eV : V ≃ Fin n) (adj : Fin n → Fin n → Bool) (coords : Fin n → ℤ × ℤ)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → adj (eV u) (eV v) = true ∧ adj (eV v) (eV u) = true)
    (hvalid : validOnePlaneIntCoords n adj coords = true) :
    let ν : V → ℂ := fun v ↦ intPoint (coords (eV v))
    IsOnePlaneDrawing G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  intro ν
  obtain ⟨hinj_c, hcol⟩ := no_collinear_of_valid hvalid
  have hν : Injective ν := fun u v hEq ↦ by
    by_contra huv
    have hc_ne : coords (eV u) ≠ coords (eV v) := hinj_c _ _ (eV.injective.ne huv)
    have hre : ((coords (eV u)).1 : ℝ) = ((coords (eV v)).1 : ℝ) := congrArg Complex.re hEq
    have him : ((coords (eV u)).2 : ℝ) = ((coords (eV v)).2 : ℝ) := congrArg Complex.im hEq
    exact hc_ne (Prod.ext (Int.cast_injective hre) (Int.cast_injective him))
  have hno_vert : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V),
      ν w ∉ _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 := by
    intro u v h w hw
    obtain ⟨t, ht, htw⟩ := (mem_segment_Ioo_iff_real _ _ _).mp hw
    rcases eq_or_ne w u with rfl | hwu
    · have h0 : t • (ν v - ν w) = 0 := by
        calc t • (ν v - ν w) = ((1 - t) • ν w + t • ν v) - ν w := by module
          _ = ν w - ν w := by rw [htw]
          _ = 0 := sub_self _
      exact (hν.ne h.ne).symm (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ht.1.ne'))
    · rcases eq_or_ne w v with rfl | hwv
      · have h0 : (1 - t) • (ν u - ν w) = 0 := by
          calc (1 - t) • (ν u - ν w) = ((1 - t) • ν u + t • ν w) - ν w := by module
            _ = ν w - ν w := by rw [htw]
            _ = 0 := sub_self _
        have h1t : 1 - t ≠ 0 := by linarith [ht.2]
        exact (hν.ne h.ne) (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left h1t))
      · have hor : orient2dReal (ν u) (ν v) (ν w) = 0 := by
          rw [← htw]
          simp only [orient2dReal, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [show ν u = intPoint (coords (eV u)) from rfl,
          show ν v = intPoint (coords (eV v)) from rfl,
          show ν w = intPoint (coords (eV w)) from rfl, orient2dReal_intPoint] at hor
        exact hcol (eV u) (eV v) (eV w) (eV.injective.ne h.ne)
          (eV.injective.ne (Ne.symm hwu)) (eV.injective.ne (Ne.symm hwv))
          (Int.cast_eq_zero.mp hor)
  have hinc_disj_aux : ∀ {u v v' : V}, u ≠ v → u ≠ v' → v ≠ v' →
      Disjoint (_root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1)
        (_root_.Path.segment (ν u) (ν v') '' Ioo (0 : I) 1) := by
    intro u v v' huv huv' hvv'
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨s, hs, hzs⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz₁
    obtain ⟨t, _, hzt⟩ := (mem_segment_Ioo_iff_real _ _ z).mp hz₂
    have heq : s • (ν v - ν u) = t • (ν v' - ν u) := by
      calc s • (ν v - ν u) = ((1 - s) • ν u + s • ν v) - ν u := by module
        _ = ((1 - t) • ν u + t • ν v') - ν u := by rw [hzs, hzt]
        _ = t • (ν v' - ν u) := by module
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    have hor : s * orient2dReal (ν u) (ν v) (ν v') = 0 := by
      dsimp only [orient2dReal]
      linear_combination ((ν v').im - (ν u).im) * hre - ((ν v').re - (ν u).re) * him
    have hor0 : orient2dReal (ν u) (ν v) (ν v') = 0 := (mul_eq_zero.mp hor).resolve_left hs.1.ne'
    rw [show ν u = intPoint (coords (eV u)) from rfl,
      show ν v = intPoint (coords (eV v)) from rfl,
      show ν v' = intPoint (coords (eV v')) from rfl, orient2dReal_intPoint] at hor0
    exact hcol (eV u) (eV v) (eV v') (eV.injective.ne huv) (eV.injective.ne huv')
      (eV.injective.ne hvv') (Int.cast_eq_zero.mp hor0)
  have hseg_symm : ∀ a b : ℂ, _root_.Path.segment b a '' Ioo (0 : I) 1 =
      _root_.Path.segment a b '' Ioo (0 : I) 1 := by
    intro a b
    ext z
    simp only [mem_segment_Ioo_iff_real]
    refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩ <;>
    (rw [← h]; module)
  have hgood : G.IsGoodDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
    refine ⟨hν, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
      fun _ _ _ ↦ by dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      hno_vert, fun u v u' v' h h' hne ⟨w, hw, hw'⟩ ↦ ?_⟩
    dsimp only
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp hw' with rfl | rfl
    · exact hinc_disj_aux h.ne h'.ne fun hvv ↦ hne (hvv ▸ rfl)
    · rw [hseg_symm (ν w) (ν u')]
      exact hinc_disj_aux h.ne h'.symm.ne fun hvu ↦ hne (hvu ▸ Sym2.eq_swap)
    · rw [hseg_symm (ν w) (ν u)]
      exact hinc_disj_aux h.symm.ne h'.ne fun huv' ↦ hne (huv' ▸ Sym2.eq_swap)
    · rw [hseg_symm (ν w) (ν u), hseg_symm (ν w) (ν u')]
      exact hinc_disj_aux h.symm.ne h'.symm.ne fun huu ↦ hne (huu ▸ rfl)
  have hsub_inter : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ((_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1)).Subsingleton := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z₁ hz₁ z₂ hz₂
    by_cases hinc : ∃ w : V, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂)
    · exact (Set.disjoint_left.mp (hgood.disjoint_image_Ioo_of_incident h₁ h₂ hne hinc)
        hz₁.1 hz₁.2).elim
    · push Not at hinc
      have hu₁u₂ : u₁ ≠ u₂ := fun h ↦ hinc u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
      obtain ⟨s₁, _, hzs₁⟩ := (mem_segment_Ioo_iff_real _ _ z₁).mp hz₁.1
      obtain ⟨t₁, _, hzt₁⟩ := (mem_segment_Ioo_iff_real _ _ z₁).mp hz₁.2
      obtain ⟨s₂, _, hzs₂⟩ := (mem_segment_Ioo_iff_real _ _ z₂).mp hz₂.1
      obtain ⟨t₂, _, hzt₂⟩ := (mem_segment_Ioo_iff_real _ _ z₂).mp hz₂.2
      let w₁ : ℂ := ν v₁ - ν u₁
      let w₂ : ℂ := ν v₂ - ν u₂
      let det : ℝ := w₁.re * w₂.im - w₁.im * w₂.re
      have hdet_ne : det ≠ 0 := by
        intro hdet0
        have heq_z : (1 - t₁) • ν u₂ + t₁ • ν v₂ = (1 - s₁) • ν u₁ + s₁ • ν v₁ :=
          hzt₁.trans hzs₁.symm
        have hre := congrArg Complex.re heq_z
        have him := congrArg Complex.im heq_z
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero] at hre him
        have hor : orient2dReal (ν u₁) (ν v₁) (ν u₂) = 0 := by
          dsimp only [orient2dReal, det, w₁, w₂] at hdet0 ⊢
          simp only [Complex.sub_re, Complex.sub_im] at hdet0
          linear_combination -((ν v₁).im - (ν u₁).im) * hre +
            ((ν v₁).re - (ν u₁).re) * him - t₁ * hdet0
        rw [show ν u₁ = intPoint (coords (eV u₁)) from rfl,
          show ν v₁ = intPoint (coords (eV v₁)) from rfl,
          show ν u₂ = intPoint (coords (eV u₂)) from rfl, orient2dReal_intPoint] at hor
        exact hcol (eV u₁) (eV v₁) (eV u₂) (eV.injective.ne h₁.ne) (eV.injective.ne hu₁u₂)
          (eV.injective.ne fun hv₁u₂ ↦
            hinc v₁ (Sym2.mem_mk_right _ _) (hv₁u₂ ▸ Sym2.mem_mk_left _ _))
          (Int.cast_eq_zero.mp hor)
      have hdiff : (s₁ - s₂) • w₁ + (t₂ - t₁) • w₂ = 0 := by
        dsimp only [w₁, w₂]
        calc (s₁ - s₂) • (ν v₁ - ν u₁) + (t₂ - t₁) • (ν v₂ - ν u₂)
            = (((1 - s₁) • ν u₁ + s₁ • ν v₁) - ((1 - t₁) • ν u₂ + t₁ • ν v₂)) -
                (((1 - s₂) • ν u₁ + s₂ • ν v₁) - ((1 - t₂) • ν u₂ + t₂ • ν v₂)) := by module
          _ = (z₁ - z₁) - (z₂ - z₂) := by rw [hzs₁, hzs₂, hzt₁, hzt₂]
          _ = 0 := by simp
      have hre := congrArg Complex.re hdiff
      have him := congrArg Complex.im hdiff
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        zero_mul, sub_zero, add_zero] at hre him
      have hs_det : (s₁ - s₂) * det = 0 := by
        dsimp only [det]; linear_combination w₂.im * hre - w₂.re * him
      have hs_eq : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp hs_det).resolve_right hdet_ne)
      rw [← hzs₁, ← hzs₂, hs_eq]
  have hpartner_uniq : ∀ ⦃u v u₁ v₁ u₂ v₂ : V⦄ (h : G.Adj u v) (h₁ : G.Adj u₁ v₁)
      (h₂ : G.Adj u₂ v₂), s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
      ((_root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1)).Nonempty →
      ((_root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1)).Nonempty →
      s(u₁, v₁) = s(u₂, v₂) := by
    intro u v u₁ v₁ u₂ v₂ h h₁ h₂ hne₁ hne₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    let vs := List.finRange n
    let edges := vs.flatMap fun i ↦
      vs.filterMap fun j ↦ if decide (i < j) && adj i j then some (i, j) else none
    have hmem_edges : ∀ {x y : V}, G.Adj x y →
        (min (eV x) (eV y), max (eV x) (eV y)) ∈ edges := by
      intro x y hxy
      let a := min (eV x) (eV y)
      let b := max (eV x) (eV y)
      have hab_lt : a < b := by
        rcases lt_trichotomy (eV x) (eV y) with hlt | heq | hgt
        · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
        · exact (hxy.ne (eV.injective heq)).elim
        · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
      have hadj_ab : adj a b = true := by
        rcases le_total (eV x) (eV y) with hle | hle
        · simp [a, b, min_eq_left hle, max_eq_right hle, (hadj hxy).1]
        · simp [a, b, min_eq_right hle, max_eq_left hle, (hadj hxy).2]
      dsimp only [edges, vs]
      rw [List.mem_flatMap]
      refine ⟨a, List.mem_finRange a, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
      simp [hab_lt, hadj_ab, a, b]
    let e0 := (min (eV u) (eV v), max (eV u) (eV v))
    let f1 := (min (eV u₁) (eV v₁), max (eV u₁) (eV v₁))
    let f2 := (min (eV u₂) (eV v₂), max (eV u₂) (eV v₂))
    have hpair_sym : ∀ (x y : V),
        s(min (eV x) (eV y), max (eV x) (eV y)) = s(eV x, eV y) := fun x y ↦ by
      rcases le_total (eV x) (eV y) with hle | hle
      · simp [min_eq_left hle, max_eq_right hle]
      · simp [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]
    have hseg_canon : ∀ (x y : V),
        _root_.Path.segment (intPoint (coords (min (eV x) (eV y))))
          (intPoint (coords (max (eV x) (eV y)))) '' Ioo (0 : I) 1 =
        _root_.Path.segment (ν x) (ν y) '' Ioo (0 : I) 1 := fun x y ↦ by
      rcases le_total (eV x) (eV y) with hle | hle
      · simp [min_eq_left hle, max_eq_right hle, ν]
      · rw [min_eq_right hle, max_eq_left hle]
        exact hseg_symm (ν x) (ν y)
    have hin_filt : ∀ {x y : V} (hxy : G.Adj x y) (hne : s(u, v) ≠ s(x, y)) {z : ℂ},
        z ∈ (_root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν x) (ν y) '' Ioo (0 : I) 1) →
        (min (eV x) (eV y), max (eV x) (eV y)) ∈ edges.filter fun e2 ↦
          decide (e0.1 ≠ e2.1 ∧ e0.1 ≠ e2.2 ∧ e0.2 ≠ e2.1 ∧ e0.2 ≠ e2.2) &&
            segStraddlesInt (coords e0.1) (coords e0.2) (coords e2.1) (coords e2.2) := by
      intro x y hxy hne z hz
      have hdisj_v : ∀ w : V, ¬ (w ∈ s(u, v) ∧ w ∈ s(x, y)) := fun w hw ↦
        Set.disjoint_left.mp (hgood.disjoint_image_Ioo_of_incident h hxy hne ⟨w, hw⟩) hz.1 hz.2
      let f := (min (eV x) (eV y), max (eV x) (eV y))
      have hf_ne : e0.1 ≠ f.1 ∧ e0.1 ≠ f.2 ∧ e0.2 ≠ f.1 ∧ e0.2 ≠ f.2 := by
        have hmem0 : ∀ p ∈ s(e0.1, e0.2), eV.symm p ∈ s(u, v) := by
          intro p hp; rw [hpair_sym u v, Sym2.mem_iff] at hp
          rcases hp with rfl | rfl <;> simp
        have hmemf : ∀ q ∈ s(f.1, f.2), eV.symm q ∈ s(x, y) := by
          intro q hq; rw [hpair_sym x y, Sym2.mem_iff] at hq
          rcases hq with rfl | rfl <;> simp
        refine ⟨fun hEq ↦ hdisj_v (eV.symm e0.1) ⟨hmem0 _ (Sym2.mem_mk_left _ _),
            hEq ▸ hmemf _ (Sym2.mem_mk_left _ _)⟩,
          fun hEq ↦ hdisj_v (eV.symm e0.1) ⟨hmem0 _ (Sym2.mem_mk_left _ _),
            hEq ▸ hmemf _ (Sym2.mem_mk_right _ _)⟩,
          fun hEq ↦ hdisj_v (eV.symm e0.2) ⟨hmem0 _ (Sym2.mem_mk_right _ _),
            hEq ▸ hmemf _ (Sym2.mem_mk_left _ _)⟩,
          fun hEq ↦ hdisj_v (eV.symm e0.2) ⟨hmem0 _ (Sym2.mem_mk_right _ _),
            hEq ▸ hmemf _ (Sym2.mem_mk_right _ _)⟩⟩
      have he0_ne : e0.1 ≠ e0.2 := by
        dsimp only [e0]; intro hEq
        have hsym := hpair_sym u v; rw [hEq] at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h.ne (eV.injective (h1.symm.trans h2))
        · exact h.ne.symm (eV.injective (h1.symm.trans h2))
      have hf_ends_ne : f.1 ≠ f.2 := by
        dsimp only [f]; intro hEq
        have hsym := hpair_sym x y; rw [hEq] at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hxy.ne (eV.injective (h1.symm.trans h2))
        · exact hxy.ne.symm (eV.injective (h1.symm.trans h2))
      have hz_canon : z ∈ (_root_.Path.segment (intPoint (coords e0.1)) (intPoint (coords e0.2)) ''
          Ioo (0 : I) 1) ∩ (_root_.Path.segment (intPoint (coords f.1)) (intPoint (coords f.2)) ''
          Ioo (0 : I) 1) := by
        rwa [hseg_canon u v, hseg_canon x y]
      have hstr := straddles_of_inter_nonempty
        (hcol e0.1 e0.2 f.1 he0_ne hf_ne.1 hf_ne.2.2.1)
        (hcol f.1 f.2 e0.1 hf_ends_ne hf_ne.1.symm hf_ne.2.1.symm)
        hz_canon
      refine List.mem_filter.mpr ⟨hmem_edges hxy, ?_⟩
      dsimp only [f] at hf_ne hstr
      simp [hf_ne, hstr]
    have hf1_mem := hin_filt h₁ hne₁ hz₁
    have hf2_mem := hin_filt h₂ hne₂ hz₂
    have hvalid_edges : edges.all (fun e1 ↦
        decide ((edges.filter fun e2 ↦
          decide (e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) &&
            segStraddlesInt (coords e1.1) (coords e1.2) (coords e2.1) (coords e2.2)).length ≤ 1)) =
        true := by
      unfold validOnePlaneIntCoords at hvalid
      exact (Bool.and_eq_true _ _).mp hvalid |>.2
    have hlen_le1 : (edges.filter fun e2 ↦
        decide (e0.1 ≠ e2.1 ∧ e0.1 ≠ e2.2 ∧ e0.2 ≠ e2.1 ∧ e0.2 ≠ e2.2) &&
          segStraddlesInt (coords e0.1) (coords e0.2) (coords e2.1) (coords e2.2)).length ≤ 1 :=
      of_decide_eq_true (List.all_eq_true.mp hvalid_edges e0 (hmem_edges h))
    have hf_eq : f1 = f2 := by
      set L := edges.filter fun e2 ↦
        decide (e0.1 ≠ e2.1 ∧ e0.1 ≠ e2.2 ∧ e0.2 ≠ e2.1 ∧ e0.2 ≠ e2.2) &&
          segStraddlesInt (coords e0.1) (coords e0.2) (coords e2.1) (coords e2.2)
      rcases L with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · simp at hf1_mem
      · exact (List.mem_singleton.mp hf1_mem).trans (List.mem_singleton.mp hf2_mem).symm
      · simp at hlen_le1
    have hsym_eq : s(eV u₁, eV v₁) = s(eV u₂, eV v₂) := by
      rw [← hpair_sym u₁ v₁, ← hpair_sym u₂ v₂]
      exact congrArg (fun p : Fin n × Fin n ↦ s(p.1, p.2)) hf_eq
    exact Sym2.map.injective eV.injective (by simpa using hsym_eq)
  have hS : G.IsSimpleDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
    refine ⟨hgood, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ (hsub_inter h₁ h₂ hne).finite,
      fun u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    exact h23 (hpartner_uniq h₁ h₂ h₃ h12 h13 ⟨z, hz₁, hz₂⟩ ⟨z, hz₁, hz₃⟩)
  refine isOnePlaneDrawing_segment hS fun u v h e₁ he₁ e₂ he₂ ↦ ?_
  have he₁_cr : G.EdgePairCrosses ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))
      s(s(u, v), e₁) := he₁
  have he₂_cr : G.EdgePairCrosses ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))
      s(s(u, v), e₂) := he₂
  have hm₁ : e₁ ∈ G.edgeSet := IsCrossedEdge.mem_edgeSet ⟨s(u, v), Sym2.eq_swap ▸ he₁_cr⟩
  have hm₂ : e₂ ∈ G.edgeSet := IsCrossedEdge.mem_edgeSet ⟨s(u, v), Sym2.eq_swap ▸ he₂_cr⟩
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have h₁ : G.Adj a₁ b₁ := hm₁
  have h₂ : G.Adj a₂ b₂ := hm₂
  obtain ⟨hne₁, z₁, hz₁⟩ := (hgood.edgePairCrosses_mk_iff h h₁).mp he₁_cr
  obtain ⟨hne₂, z₂, hz₂⟩ := (hgood.edgePairCrosses_mk_iff h h₂).mp he₂_cr
  exact hpartner_uniq h h₁ h₂ hne₁ hne₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩

/-- Triangle-free non-planar finite simple graphs cannot be locally maximal $1$-planar: any
$1$-plane drawing of a non-planar graph has at least one crossing, whose four endpoints would induce
$K_4$ (hence triangles). -/
private theorem not_isLocallyMaximalOnePlanar_of_cliqueFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnp : ¬ G.IsTopologicallyPlanar) (htri : G.CliqueFree 3) :
    ¬ IsLocallyMaximalOnePlanar G := by
  classical
  rintro ⟨ν, γ, hD, hLM⟩
  have hpc_ne : G.pairCrossingCount ν γ ≠ 0 := fun h0 ↦
    hnp ((hD.isGoodDrawing.isPlanarDrawing_iff_pairCrossingCount_eq_zero.mpr
      h0).isTopologicallyPlanar)
  rw [SimpleGraph.pairCrossingCount_def] at hpc_ne
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero hpc_ne
  have hp' : G.EdgePairCrosses ν γ p := hp
  obtain ⟨u, v, w, y, huv, hwy, rfl, -⟩ := hp
  obtain ⟨huw, -, hvw, -⟩ := hLM huv hwy hp'
  exact htri {u, v, w} ⟨by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact huw
    · exact huv.symm
    · exact (hab rfl).elim
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact (hab rfl).elim, by
    have hnot : u ∉ ({v, w} : Finset V) := by simp [huv.ne, huw.ne]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hvw.ne]⟩

/-- Every cycle-space vector of `G` supported inside an acyclic subgraph `T ≤ G` vanishes. -/
private lemma eq_zero_of_support_subset_acyclic {V : Type*} [Finite V] [DecidableEq V]
    {G T : SimpleGraph V} [Fintype G.edgeSet] (hT : T.IsAcyclic) (c : G.cycleSpace)
    (hsupp : ∀ e : G.edgeFinset, c.1 e ≠ 0 → e.1 ∈ T.edgeSet) :
    c = 0 := by
  classical
  by_contra hc_ne
  have hcard_pos : 1 ≤ (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).card :=
    card_support_ge_of_le_egirth (g := 1)
      ((by norm_num : (1 : ℕ∞) ≤ 3).trans SimpleGraph.three_le_egirth) hc_ne
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard_pos)
  have hne₀ : c.1 e₀ ≠ 0 := (Finset.mem_filter.mp he₀).2
  let d := cycleSpaceOfSimpleGraphEquiv G c
  have hEven := (mem_multigraphCycleSpace_iff_isEven_restrict (Graph.ofSimpleGraph G) d.1).mp d.2
  have : Finite V((Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1)) := by
    rw [Graph.vertexSet_restrict]; infer_instance
  have : Finite E((Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1)) :=
    (Set.toFinite E(Graph.ofSimpleGraph G)).subset Graph.restrict_le.edgeSet_mono
  have he₀_mem : e₀.1 ∈ E((Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1)) := by
    rw [Graph.edgeSet_restrict]
    exact ⟨G.mem_edgeFinset.mp e₀.2, G.mem_edgeFinset.mp e₀.2, by simpa [d] using hne₀⟩
  obtain ⟨u, _, p, hp⟩ := hEven.exists_isCycle_of_nonempty ⟨e₀.1, he₀_mem⟩
  have hle' : (Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1) ≤
      Graph.ofSimpleGraph T := by
    refine ⟨by simp, fun f x y hf ↦ ?_⟩
    rw [Graph.restrict_isLink] at hf
    rw [Graph.ofSimpleGraph_isLink]
    obtain ⟨⟨hfG, hne⟩, hlink⟩ := hf
    rw [Graph.ofSimpleGraph_isLink] at hlink
    exact ⟨hlink.1, hsupp ⟨f, G.mem_edgeFinset.mpr hfG⟩ (by simpa [d] using hne)⟩
  exact hT (p.mapLe hle').toSimpleGraph
    ((Graph.Walk.isCycle_toSimpleGraph_iff _).mpr ((Graph.Walk.isCycle_mapLe hle' p).mpr hp))

/-- **Spanning-tree fundamental-cycle criterion**: if `T ≤ G` is an acyclic subgraph (such as a
spanning tree), `B.card = G.cyclomaticNumber`, and for every co-tree edge `f ∉ T.edgeSet` there is a
cycle `c_f ∈ span B` supported in `T.edgeSet ∪ {f}` with `c_f(f) = 1`, then `IsCycleBasis G B`. -/
private theorem isCycleBasis_of_acyclic_cotree {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [Fintype G.edgeSet] (hT : T.IsAcyclic)
    {B : Finset G.cycleSpace} (hcard : B.card = G.cyclomaticNumber)
    (hfund : ∀ f : G.edgeFinset, f.1 ∉ T.edgeSet →
      ∃ cf ∈ Submodule.span (ZMod 2) (B : Set G.cycleSpace),
        cf.1 f = 1 ∧ ∀ g : G.edgeFinset, g.1 ∉ T.edgeSet → g ≠ f → cf.1 g = 0) :
    IsCycleBasis G B := by
  classical
  rw [isCycleBasis_iff_span_and_card]
  refine ⟨eq_top_iff.mpr fun z _ ↦ ?_, hcard⟩
  let cotree : Finset G.edgeFinset := Finset.univ.filter fun f ↦ f.1 ∉ T.edgeSet
  choose cf hcf_span hcf_diag hcf_off using fun (f : cotree) ↦
    hfund f.1 (Finset.mem_filter.mp f.2).2
  let comb : G.cycleSpace := ∑ f : cotree, (z.1 f.1) • cf f
  have hcomb_mem : comb ∈ Submodule.span (ZMod 2) (B : Set G.cycleSpace) :=
    Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (hcf_span f)
  have hdiff_zero : z - comb = 0 := by
    refine eq_zero_of_support_subset_acyclic hT (z - comb) fun g hg_ne ↦ ?_
    by_contra hg_not
    let g_ct : cotree := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_not⟩⟩
    have hcomb_g : comb.1 g = z.1 g := by
      have hcoe : comb.1 g = ∑ f : cotree, z.1 f.1 * (cf f).1 g := by
        have hsub : comb.1 = G.cycleSpace.subtype (∑ f : cotree, (z.1 f.1) • cf f) := rfl
        rw [hsub, map_sum, Finset.sum_apply]
        rfl
      rw [hcoe, Finset.sum_eq_single g_ct]
      · rw [hcf_diag g_ct, mul_one]
      · intro f _ hne
        rw [hcf_off f g hg_not (Subtype.coe_ne_coe.mpr hne.symm), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ g_ct)).elim
    exact hg_ne (by change z.1 g - comb.1 g = 0; rw [hcomb_g, sub_self])
  rwa [sub_eq_zero.mp hdiff_zero]

private lemma modTwoBoundary_walk_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] : ∀ {a b : V} (w : G.Walk a b) (v : V),
    G.modTwoBoundary (fun e : G.edgeFinset ↦ (w.edges.count e.1 : ZMod 2)) v =
      (if v = a then 1 else 0) + (if v = b then 1 else 0)
  | a, _, .nil, v => by
    have hzero : (fun e : G.edgeFinset ↦ ((Walk.nil : G.Walk a a).edges.count e.1 : ZMod 2)) = 0 :=
      rfl
    rw [hzero, map_zero, Pi.zero_apply, CharTwo.add_self_eq_zero]
  | a, b, @Walk.cons _ _ _ c _ hac q, v => by
    let δ : G.edgeFinset → ZMod 2 := fun e ↦ if e.1 = s(a, c) then 1 else 0
    let fq : G.edgeFinset → ZMod 2 := fun e ↦ (q.edges.count e.1 : ZMod 2)
    have hdecomp : (fun e : G.edgeFinset ↦ ((Walk.cons hac q).edges.count e.1 : ZMod 2)) =
        δ + fq := by
      ext e
      simp only [Walk.edges_cons, List.count_cons, beq_iff_eq, Pi.add_apply, δ, fq]
      by_cases heq : e.1 = s(a, c)
      · simp [heq, add_comm]
      · have hne : s(a, c) ≠ e.1 := Ne.symm heq
        simp [heq, hne]
    have hδ : G.modTwoBoundary δ v = (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
      rw [SimpleGraph.modTwoBoundary_apply]
      let e₀ : G.edgeFinset := ⟨s(a, c), G.mem_edgeFinset.mpr hac⟩
      rw [Finset.sum_eq_single e₀]
      · simp only [δ, ↓reduceIte, e₀, Sym2.mem_iff]
        by_cases hva : v = a <;> by_cases hvc : v = c
        · exact (hac.ne (hva.symm.trans hvc)).elim
        · simp [hva, hac.ne]
        · simp [hvc, hac.symm.ne]
        · simp [hva, hvc]
      · intro e _ hne
        have hne' : e.1 ≠ s(a, c) := fun h ↦ hne (Subtype.ext h)
        simp [δ, hne']
      · intro hnot; exact (hnot (Finset.mem_univ e₀)).elim
    rw [hdecomp, map_add, Pi.add_apply, hδ, modTwoBoundary_walk_count q v]
    have hcancel : ((if v = a then (1 : ZMod 2) else 0) + (if v = c then 1 else 0)) +
        ((if v = c then 1 else 0) + (if v = b then 1 else 0)) =
        (if v = a then 1 else 0) + ((if v = c then 1 else 0) + (if v = c then 1 else 0)) +
        (if v = b then 1 else 0) := by ring
    rw [hcancel, CharTwo.add_self_eq_zero, add_zero]

/-- Mod-2 cycle-space element induced by any closed walk `w : G.Walk u u`. -/
@[expose] def closedWalkCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {u : V} (w : G.Walk u u) : G.cycleSpace :=
  ⟨fun e ↦ (w.edges.count e.1 : ZMod 2),
    (SimpleGraph.mem_cycleSpace_iff_modTwoBoundary _).mpr <| by
      ext v
      rw [modTwoBoundary_walk_count w v, Pi.zero_apply, CharTwo.add_self_eq_zero]⟩

private lemma mem_targets_of_adj_gp {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n)
    {x y : ZMod n ⊕ ZMod n} (h : (SimpleGraph.generalizedPetersenGraph n k).Adj x y) :
    y ∈ (match x with
      | .inl i => ({Sum.inl (i + 1), Sum.inl (i - 1), Sum.inr i} : Set (ZMod n ⊕ ZMod n))
      | .inr i => {Sum.inr (i + (k : ZMod n)), Sum.inr (i - (k : ZMod n)), Sum.inl i}) := by
  cases x with
  | inl i =>
    have hm : y ∈ (SimpleGraph.generalizedPetersenGraph n k).neighborSet (.inl i) := h
    rwa [SimpleGraph.neighborSet_generalizedPetersenGraph_inl hn i] at hm
  | inr i =>
    have hm : y ∈ (SimpleGraph.generalizedPetersenGraph n k).neighborSet (.inr i) := h
    rwa [SimpleGraph.neighborSet_generalizedPetersenGraph_inr hk hnk i] at hm

/-- Finite `Fin m`-indexed criterion for `IsKBasis G k (Finset.univ.image c)` via `ZMod 2`-linear
independence and per-edge charge at most `k`. -/
theorem isKBasis_image_fin {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m k : ℕ} (c : Fin m → G.cycleSpace)
    (hm : m = G.cyclomaticNumber)
    (hli_dec : ∀ f : Fin m → ZMod 2,
      (∀ e : G.edgeFinset, ∑ i : Fin m, f i * (c i).1 e = 0) → ∀ i : Fin m, f i = 0)
    (hch : ∀ e : G.edgeFinset, (Finset.univ.filter fun i : Fin m ↦ (c i).1 e ≠ 0).card ≤ k) :
    IsKBasis G k (Finset.univ.image c) := by
  have hli_fn : LinearIndependent (ZMod 2) c := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    exact hli_dec f fun e ↦ by
      have h0 := congrFun (congrArg Subtype.val hf) e
      have hsub : (∑ i : Fin m, f i • c i).1 = G.cycleSpace.subtype (∑ i : Fin m, f i • c i) := rfl
      rw [hsub, map_sum, Finset.sum_apply] at h0
      exact h0
  have hinj : Injective c := hli_fn.injective
  have hcard : (Finset.univ.image c).card = G.cyclomaticNumber := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hm]
  have hli : LinearIndependent (ZMod 2) ((↑) : Finset.univ.image c → G.cycleSpace) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    let f : Fin m → ZMod 2 := fun j ↦ g ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hsum : ∑ j : Fin m, f j • c j = 0 := by
      rw [← hg]
      exact Finset.sum_bij (fun j _ ↦ ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ hinj (Subtype.ext_iff.mp h))
        (fun ⟨z, hz⟩ _ ↦
          let ⟨j, _, hj⟩ := Finset.mem_image.mp hz
          ⟨j, Finset.mem_univ j, Subtype.ext hj⟩)
        (fun _ _ ↦ rfl)
    exact Fintype.linearIndependent_iff.mp hli_fn f hsum i
  refine ⟨(isCycleBasis_iff_linearIndependent_and_card G _).mpr ⟨hli, hcard⟩, fun e ↦ ?_⟩
  rw [edgeCharge_def, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  exact hch e

end SharedHelpers

/-! ### 2. Example 2.3: $K_{3,4}$ (`\label{babyheawood}`, `ml1p.tex` L334–365 & Table 1 L1746) -/

section ExampleBabyHeawood

/-- Scoped computable decidability of adjacency on `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-- $K_{3,4}$ (`completeBipartiteGraph (Fin 3) (Fin 4)`) is not topologically planar, as it contains
$K_{3,3}$ as an induced subgraph. -/
theorem not_isTopologicallyPlanar_completeBipartiteGraph_fin3_fin4 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 4)).IsTopologicallyPlanar := by
  intro hP
  let emb : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 4 :=
    Sum.map id (Fin.castLE (by decide : 3 ≤ 4))
  have hinj : Injective emb := Sum.map_injective.mpr ⟨injective_id, Fin.castLE_injective _⟩
  have hle : completeBipartiteGraph (Fin 3) (Fin 3) ≤
      (completeBipartiteGraph (Fin 3) (Fin 4)).comap emb := by
    rintro (a | a) (b | b) h <;> simp [completeBipartiteGraph, emb] at h ⊢
  let f : Copy (completeBipartiteGraph (Fin 3) (Fin 3)) (completeBipartiteGraph (Fin 3) (Fin 4)) :=
    { toHom := ⟨emb, fun h ↦ hle h⟩, injective' := hinj }
  exact not_basisNumber_le_two_completeBipartiteGraph_fin3
    ((isTopologicallyPlanar_iff_basisNumber_le_two _).mp (f.isTopologicallyPlanar hP))

/-- Lower bound `3 ≤ basisNumber (completeBipartiteGraph (Fin 3) (Fin 4))` via MacLane's Planarity
Criterion. -/
theorem three_le_basisNumber_completeBipartiteGraph_fin3_fin4 :
    3 ≤ basisNumber (completeBipartiteGraph (Fin 3) (Fin 4)) := by
  by_contra! hlt
  exact not_isTopologicallyPlanar_completeBipartiteGraph_fin3_fin4
    ((isTopologicallyPlanar_iff_basisNumber_le_two _).mpr (by omega))

private theorem k34AdjLR (i : Fin 3) (j : Fin 4) :
    (completeBipartiteGraph (Fin 3) (Fin 4)).Adj (.inl i) (.inr j) :=
  Or.inl ⟨rfl, rfl⟩

private theorem k34AdjRL (j : Fin 4) (i : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 4)).Adj (.inr j) (.inl i) :=
  Or.inr ⟨rfl, rfl⟩

private def babyHeawoodWalk : Fin 6 →
    Σ u : Fin 3 ⊕ Fin 4, (completeBipartiteGraph (Fin 3) (Fin 4)).Walk u u
  | 0 => ⟨.inr 1,
      Walk.cons (k34AdjRL 1 2) <| Walk.cons (k34AdjLR 2 3) <| Walk.cons (k34AdjRL 3 1) <|
      Walk.cons (k34AdjLR 1 2) <| Walk.cons (k34AdjRL 2 0) <| Walk.cons (k34AdjLR 0 1) Walk.nil⟩
  | 1 => ⟨.inl 0,
      Walk.cons (k34AdjLR 0 1) <| Walk.cons (k34AdjRL 1 1) <| Walk.cons (k34AdjLR 1 2) <|
      Walk.cons (k34AdjRL 2 2) <| Walk.cons (k34AdjLR 2 3) <| Walk.cons (k34AdjRL 3 0) Walk.nil⟩
  | 2 => ⟨.inl 0,
      Walk.cons (k34AdjLR 0 1) <| Walk.cons (k34AdjRL 1 2) <|
      Walk.cons (k34AdjLR 2 2) <| Walk.cons (k34AdjRL 2 0) Walk.nil⟩
  | 3 => ⟨.inl 1,
      Walk.cons (k34AdjLR 1 2) <| Walk.cons (k34AdjRL 2 0) <|
      Walk.cons (k34AdjLR 0 0) <| Walk.cons (k34AdjRL 0 1) Walk.nil⟩
  | 4 => ⟨.inl 1,
      Walk.cons (k34AdjLR 1 0) <| Walk.cons (k34AdjRL 0 0) <|
      Walk.cons (k34AdjLR 0 3) <| Walk.cons (k34AdjRL 3 1) Walk.nil⟩
  | 5 => ⟨.inr 0,
      Walk.cons (k34AdjRL 0 1) <| Walk.cons (k34AdjLR 1 1) <|
      Walk.cons (k34AdjRL 1 2) <| Walk.cons (k34AdjLR 2 0) Walk.nil⟩

/-- Six canonical cycle-space elements of `completeBipartiteGraph (Fin 3) (Fin 4)`. -/
def babyHeawoodCycle : Fin 6 → (completeBipartiteGraph (Fin 3) (Fin 4)).cycleSpace :=
  fun k ↦ closedWalkCycle (babyHeawoodWalk k).2

/-- Explicit `6`-cycle `3`-basis finset of `completeBipartiteGraph (Fin 3) (Fin 4)`. -/
def babyHeawoodBasis : Finset (completeBipartiteGraph (Fin 3) (Fin 4)).cycleSpace :=
  Finset.univ.image babyHeawoodCycle

private lemma card_edgeFinset_k34 :
    (completeBipartiteGraph (Fin 3) (Fin 4)).edgeFinset.card = 12 := by decide

private lemma connected_k34 : (completeBipartiteGraph (Fin 3) (Fin 4)).Connected :=
  SimpleGraph.Connected.mk fun u v ↦ by
    cases u with
    | inl a =>
      cases v with
      | inl b => exact (k34AdjLR a 0).reachable.trans (k34AdjRL 0 b).reachable
      | inr b => exact (k34AdjLR a b).reachable
    | inr a =>
      cases v with
      | inl b => exact (k34AdjRL a b).reachable
      | inr b => exact (k34AdjRL a 0).reachable.trans (k34AdjLR 0 b).reachable

private lemma cyclomaticNumber_k34 :
    (completeBipartiteGraph (Fin 3) (Fin 4)).cyclomaticNumber = 6 := by
  have h1 := connected_k34.cyclomaticNumber_add_card_verts
  rw [card_edgeFinset_k34, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
  omega

/-- `babyHeawoodBasis` is a `3`-basis of `K_{3,4}`. -/
theorem isKBasis_three_babyHeawoodBasis :
    IsKBasis (completeBipartiteGraph (Fin 3) (Fin 4)) 3 babyHeawoodBasis :=
  isKBasis_image_fin babyHeawoodCycle cyclomaticNumber_k34.symm (by decide) (by decide)

/-- `K_{3,4}` has basis number `3`. -/
theorem basisNumber_completeBipartiteGraph_fin3_fin4 :
    basisNumber (completeBipartiteGraph (Fin 3) (Fin 4)) = 3 :=
  le_antisymm
    (basisNumber_le_iff_exists_isKBasis.mpr ⟨babyHeawoodBasis, isKBasis_three_babyHeawoodBasis⟩)
    three_le_basisNumber_completeBipartiteGraph_fin3_fin4

private def k34EquivFin7 : Fin 3 ⊕ Fin 4 ≃ Fin 7 := finSumFinEquiv

private def k34Coords : Fin 7 → ℤ × ℤ :=
  ![(-1, 6), (1, -6), (1, 0), (-8, 1), (-3, -1), (3, 1), (8, -1)]

private def k34AdjBool (i j : Fin 7) : Bool :=
  decide ((i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3))

private lemma valid_k34Coords : validOnePlaneIntCoords 7 k34AdjBool k34Coords = true := by decide

/-- Straight-line `1`-plane drawing of `K_{3,4}`. -/
theorem exists_straightLine_isOnePlaneDrawing_completeBipartiteGraph_fin3_fin4 :
    ∃ ν : Fin 3 ⊕ Fin 4 → ℂ,
      IsOnePlaneDrawing (completeBipartiteGraph (Fin 3) (Fin 4)) ν
        (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨fun v ↦ intPoint (k34Coords (k34EquivFin7 v)),
    isOnePlaneDrawing_segment_of_equiv_fin k34EquivFin7 k34AdjBool k34Coords
      (fun u v huv ↦ ?_) valid_k34Coords⟩
  cases u with
  | inl a =>
    cases v with
    | inl b => simp [completeBipartiteGraph] at huv
    | inr b =>
      have ha : (k34EquivFin7 (.inl a)).1 = a.1 := rfl
      have hb : (k34EquivFin7 (.inr b)).1 = 3 + b.1 := rfl
      simp only [k34AdjBool, ha, hb, decide_eq_true_eq]
      exact ⟨Or.inl ⟨a.2, by omega⟩, Or.inr ⟨by omega, a.2⟩⟩
  | inr a =>
    cases v with
    | inl b =>
      have ha : (k34EquivFin7 (.inr a)).1 = 3 + a.1 := rfl
      have hb : (k34EquivFin7 (.inl b)).1 = b.1 := rfl
      simp only [k34AdjBool, ha, hb, decide_eq_true_eq]
      exact ⟨Or.inr ⟨by omega, b.2⟩, Or.inl ⟨b.2, by omega⟩⟩
    | inr b => simp [completeBipartiteGraph] at huv

/-- `K_{3,4}` is `1`-planar. -/
theorem isOnePlanar_completeBipartiteGraph_fin3_fin4 :
    IsOnePlanar (completeBipartiteGraph (Fin 3) (Fin 4)) := by
  obtain ⟨ν, hD⟩ := exists_straightLine_isOnePlaneDrawing_completeBipartiteGraph_fin3_fin4
  exact hD.isOnePlanar

/-- `K_{3,4}` is not locally maximal `1`-planar. -/
theorem not_isLocallyMaximalOnePlanar_completeBipartiteGraph_fin3_fin4 :
    ¬ IsLocallyMaximalOnePlanar (completeBipartiteGraph (Fin 3) (Fin 4)) := by
  refine not_isLocallyMaximalOnePlanar_of_cliqueFree_three
    not_isTopologicallyPlanar_completeBipartiteGraph_fin3_fin4 ?_
  intro t ⟨hcl, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 : (completeBipartiteGraph (Fin 3) (Fin 4)).Adj a b := hcl (by simp) (by simp) hab
  have h2 : (completeBipartiteGraph (Fin 3) (Fin 4)).Adj a c := hcl (by simp) (by simp) hac
  have h3 : (completeBipartiteGraph (Fin 3) (Fin 4)).Adj b c := hcl (by simp) (by simp) hbc
  cases a <;> cases b <;> cases c <;> simp [completeBipartiteGraph] at h1 h2 h3

end ExampleBabyHeawood

/-! ### 3. The Petersen Graph (`SimpleGraph.generalizedPetersenGraph 5 2`, Table 1 L1752) -/

section PetersenGraph

private lemma card_edgeFinset_petersen :
    (SimpleGraph.generalizedPetersenGraph 5 2).edgeFinset.card = 15 := by decide

private lemma cyclomaticNumber_petersen :
    (SimpleGraph.generalizedPetersenGraph 5 2).cyclomaticNumber = 6 := by
  have hconn := SimpleGraph.connected_generalizedPetersenGraph (n := 5) (k := 2) (by omega)
  have h1 := hconn.cyclomaticNumber_add_card_verts
  have hcard : Fintype.card (ZMod 5 ⊕ ZMod 5) = 10 := by decide
  rw [card_edgeFinset_petersen, hcard] at h1
  omega

private lemma no_three_cycle_petersen {x y z : ZMod 5 ⊕ ZMod 5}
    (hxy : (SimpleGraph.generalizedPetersenGraph 5 2).Adj x y)
    (hyz : (SimpleGraph.generalizedPetersenGraph 5 2).Adj y z)
    (hzx : (SimpleGraph.generalizedPetersenGraph 5 2).Adj z x) : False := by
  let idx : ZMod 5 := match x with | .inl i => i | .inr i => i
  let φ := SimpleGraph.gpShift 5 2 (-idx)
  have hab : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (φ y) (φ z) := φ.map_rel_iff.mpr hyz
  cases x with
  | inl i =>
    have hx0 : φ (.inl i) = .inl 0 := by simp [φ, idx, SimpleGraph.gpShift_apply_inl]
    have ha : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 0) (φ y) :=
      hx0 ▸ φ.map_rel_iff.mpr hxy
    have hc : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 0) (φ z) :=
      hx0 ▸ φ.map_rel_iff.mpr hzx.symm
    rcases mem_targets_of_adj_gp (by omega) (by omega) (by omega) ha with ha' | ha' | ha' <;>
      rcases mem_targets_of_adj_gp (by omega) (by omega) (by omega) hc with hc' | hc' | hc' <;>
      (rw [ha', hc'] at hab; revert hab; decide)
  | inr i =>
    have hx0 : φ (.inr i) = .inr 0 := by simp [φ, idx, SimpleGraph.gpShift_apply_inr]
    have ha : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 0) (φ y) :=
      hx0 ▸ φ.map_rel_iff.mpr hxy
    have hc : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 0) (φ z) :=
      hx0 ▸ φ.map_rel_iff.mpr hzx.symm
    rcases mem_targets_of_adj_gp (by omega) (by omega) (by omega) ha with ha' | ha' | ha' <;>
      rcases mem_targets_of_adj_gp (by omega) (by omega) (by omega) hc with hc' | hc' | hc' <;>
      (rw [ha', hc'] at hab; revert hab; decide)

private lemma no_four_cycle_gp_at_zero {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n)
    (hcheck_inl : ∀ (a b c : ZMod n ⊕ ZMod n),
      a ∈ ({Sum.inl (0 + 1), Sum.inl (0 - 1), Sum.inr 0} : Set (ZMod n ⊕ ZMod n)) →
      c ∈ ({Sum.inl (0 + 1), Sum.inl (0 - 1), Sum.inr 0} : Set (ZMod n ⊕ ZMod n)) →
      b ∈ (match a with
        | .inl i => ({Sum.inl (i + 1), Sum.inl (i - 1), Sum.inr i} : Set (ZMod n ⊕ ZMod n))
        | .inr i => {Sum.inr (i + (k : ZMod n)), Sum.inr (i - (k : ZMod n)), Sum.inl i}) →
      (SimpleGraph.generalizedPetersenGraph n k).Adj b c →
      (Sum.inl 0 : ZMod n ⊕ ZMod n) ≠ b → a ≠ c → False)
    (hcheck_inr : ∀ (a b c : ZMod n ⊕ ZMod n),
      a ∈ ({Sum.inr (0 + (k : ZMod n)), Sum.inr (0 - (k : ZMod n)), Sum.inl 0} :
        Set (ZMod n ⊕ ZMod n)) →
      c ∈ ({Sum.inr (0 + (k : ZMod n)), Sum.inr (0 - (k : ZMod n)), Sum.inl 0} :
        Set (ZMod n ⊕ ZMod n)) →
      b ∈ (match a with
        | .inl i => ({Sum.inl (i + 1), Sum.inl (i - 1), Sum.inr i} : Set (ZMod n ⊕ ZMod n))
        | .inr i => {Sum.inr (i + (k : ZMod n)), Sum.inr (i - (k : ZMod n)), Sum.inl i}) →
      (SimpleGraph.generalizedPetersenGraph n k).Adj b c →
      (Sum.inr 0 : ZMod n ⊕ ZMod n) ≠ b → a ≠ c → False)
    (isL : Bool) {a b c : ZMod n ⊕ ZMod n}
    (ha : (SimpleGraph.generalizedPetersenGraph n k).Adj (if isL then .inl 0 else .inr 0) a)
    (hb : (SimpleGraph.generalizedPetersenGraph n k).Adj a b)
    (hc : (SimpleGraph.generalizedPetersenGraph n k).Adj b c)
    (hd : (SimpleGraph.generalizedPetersenGraph n k).Adj c (if isL then .inl 0 else .inr 0))
    (hub : (if isL then .inl 0 else .inr 0) ≠ b) (hac : a ≠ c) : False := by
  cases isL
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha hd hub
    exact hcheck_inr a b c (mem_targets_of_adj_gp hn hk hnk ha)
      (mem_targets_of_adj_gp hn hk hnk hd.symm) (mem_targets_of_adj_gp hn hk hnk hb) hc hub hac
  · simp only [↓reduceIte] at ha hd hub
    exact hcheck_inl a b c (mem_targets_of_adj_gp hn hk hnk ha)
      (mem_targets_of_adj_gp hn hk hnk hd.symm) (mem_targets_of_adj_gp hn hk hnk hb) hc hub hac

/-- The Petersen graph `SimpleGraph.generalizedPetersenGraph 5 2` has extended girth at least `5`.
-/
theorem five_le_egirth_petersen :
    (5 : ℕ∞) ≤ (SimpleGraph.generalizedPetersenGraph 5 2).egirth := by
  rw [SimpleGraph.le_egirth]
  intro u w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hne3 : w.length ≠ 3 := by
    intro hlen
    rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> simp at hlen
    exact no_three_cycle_petersen ha hb hc
  have hne4 : w.length ≠ 4 := by
    intro hlen
    let idx : ZMod 5 := match u with | .inl i => i | .inr i => i
    let φ := SimpleGraph.gpShift 5 2 (-idx)
    let w' := w.map φ.toHom
    have hw' : w'.IsCycle := hw.map φ.injective
    have hlen' : w'.length = 4 := by rw [Walk.length_map]; exact hlen
    have hu0 : φ.toHom u = (if u.isLeft then .inl 0 else .inr 0) := by
      cases u <;> simp [φ, idx, SimpleGraph.gpShift_apply_inl, SimpleGraph.gpShift_apply_inr]
    rcases hw_eq : w' with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | _⟩⟩⟩⟩
    · simp [hw_eq] at hlen'
    · simp [hw_eq] at hlen'
    · simp [hw_eq] at hlen'
    · simp [hw_eq] at hlen'
    · rename_i a b c
      have hnd := hw'.support_nodup
      rw [hw_eq] at hnd
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hub : φ.toHom u ≠ b := Ne.symm hnd.2.1.2
      have hac : a ≠ c := hnd.1.2.1
      rw [hu0] at ha hd hub
      refine no_four_cycle_gp_at_zero (n := 5) (k := 2) (by omega) (by omega) (by omega)
        (fun a b c ha' hc' hb' hbc hub' hac' ↦ ?_)
        (fun a b c ha' hc' hb' hbc hub' hac' ↦ ?_) u.isLeft ha hb hc hd hub hac
      · rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
          rcases hb' with rfl | rfl | rfl <;> (revert hbc hub' hac'; decide)
      · rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
          rcases hb' with rfl | rfl | rfl <;> (revert hbc hub' hac'; decide)
    · simp [hw_eq] at hlen'
  have h5 : 5 ≤ w.length := by omega
  exact_mod_cast h5

/-- The Petersen graph is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_petersen :
    (SimpleGraph.generalizedPetersenGraph 5 2).CliqueFree 3 := by
  intro t ⟨hcl, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  exact no_three_cycle_petersen
    (hcl (by simp) (by simp) hab)
    (hcl (by simp) (by simp) hbc)
    (hcl (by simp) (by simp) hac.symm)

/-- The Petersen graph is not topologically planar. -/
theorem not_isTopologicallyPlanar_petersen :
    ¬ (SimpleGraph.generalizedPetersenGraph 5 2).IsTopologicallyPlanar := by
  intro hP
  obtain ⟨B, hB⟩ := (isTopologicallyPlanar_iff_exists_two_basis _).mp hP
  have hbound := girth_mul_cyclomaticNumber_add_one_le_of_isKBasis_two (g := 5)
    five_le_egirth_petersen hB (by rw [cyclomaticNumber_petersen]; omega)
  rw [cyclomaticNumber_petersen, card_edgeFinset_petersen] at hbound
  omega

/-- Lower bound `3 ≤ basisNumber (SimpleGraph.generalizedPetersenGraph 5 2)`. -/
theorem three_le_basisNumber_petersen :
    3 ≤ basisNumber (SimpleGraph.generalizedPetersenGraph 5 2) := by
  by_contra! hlt
  exact not_isTopologicallyPlanar_petersen
    ((isTopologicallyPlanar_iff_basisNumber_le_two _).mpr (by omega))

/-- The Petersen graph is not locally maximal `1`-planar. -/
theorem not_isLocallyMaximalOnePlanar_petersen :
    ¬ IsLocallyMaximalOnePlanar (SimpleGraph.generalizedPetersenGraph 5 2) :=
  not_isLocallyMaximalOnePlanar_of_cliqueFree_three
    not_isTopologicallyPlanar_petersen cliqueFree_three_petersen

private def petPentagon (i : ZMod 5) : (SimpleGraph.generalizedPetersenGraph 5 2).cycleSpace :=
  closedWalkCycle <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl i) (.inl (i + 1))) <|
    Walk.cons (SimpleGraph.generalizedPetersenGraph_adj_spoke (i + 1)) <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr (i + 1)) (.inr (i + 3))) <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr (i + 3)) (.inr i)) <|
    Walk.cons (SimpleGraph.generalizedPetersenGraph_adj_spoke i).symm Walk.nil

private def petOuterCycle : (SimpleGraph.generalizedPetersenGraph 5 2).cycleSpace :=
  closedWalkCycle <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 0) (.inl 1)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 1) (.inl 2)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 2) (.inl 3)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 3) (.inl 4)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inl 4) (.inl 0))
      Walk.nil

private def petInnerCycle : (SimpleGraph.generalizedPetersenGraph 5 2).cycleSpace :=
  closedWalkCycle <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 0) (.inr 2)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 2) (.inr 4)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 4) (.inr 1)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 1) (.inr 3)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 5 2).Adj (.inr 3) (.inr 0))
      Walk.nil

/-- Explicit $6$-pentagon $3$-basis of the Petersen graph
(`SimpleGraph.generalizedPetersenGraph 5 2`). -/
def petersenBasisCycle : Fin 6 → (SimpleGraph.generalizedPetersenGraph 5 2).cycleSpace
  | 0 => petOuterCycle
  | 1 => petPentagon 0
  | 2 => petPentagon 1
  | 3 => petPentagon 2
  | 4 => petPentagon 3
  | 5 => petInnerCycle

/-- The $6$-element $3$-basis finset of the Petersen graph. -/
def petersenBasis : Finset (SimpleGraph.generalizedPetersenGraph 5 2).cycleSpace :=
  Finset.univ.image petersenBasisCycle

/-- `petersenBasis` is a $3$-basis of `SimpleGraph.generalizedPetersenGraph 5 2`. -/
theorem isKBasis_three_petersenBasis :
    IsKBasis (SimpleGraph.generalizedPetersenGraph 5 2) 3 petersenBasis :=
  isKBasis_image_fin petersenBasisCycle cyclomaticNumber_petersen.symm (by decide) (by decide)

/-- The Petersen graph `SimpleGraph.generalizedPetersenGraph 5 2` has basis number `3`. -/
theorem basisNumber_petersen :
    basisNumber (SimpleGraph.generalizedPetersenGraph 5 2) = 3 :=
  le_antisymm
    (basisNumber_le_iff_exists_isKBasis.mpr ⟨petersenBasis, isKBasis_three_petersenBasis⟩)
    three_le_basisNumber_petersen

private def zmod5SumEquivFin10 : ZMod 5 ⊕ ZMod 5 ≃ Fin 10 :=
  ((ZMod.finEquiv 5).toEquiv.symm.sumCongr (ZMod.finEquiv 5).toEquiv.symm).trans finSumFinEquiv

private def petersenCoords : Fin 10 → ℤ × ℤ :=
  ![(2, -4), (0, 0), (3, -1), (5, -6), (8, -1),
    (-6, 3), (-2, 3), (2, 8), (-8, -6), (8, 5)]

private def petersenAdjBool (i j : Fin 10) : Bool :=
  decide ((SimpleGraph.generalizedPetersenGraph 5 2).Adj
    (zmod5SumEquivFin10.symm i) (zmod5SumEquivFin10.symm j))

private lemma valid_petersenCoords :
    validOnePlaneIntCoords 10 petersenAdjBool petersenCoords = true := by decide

/-- Straight-line `1`-plane drawing of the Petersen graph
(`SimpleGraph.generalizedPetersenGraph 5 2`). -/
theorem exists_straightLine_isOnePlaneDrawing_petersen :
    ∃ ν : ZMod 5 ⊕ ZMod 5 → ℂ,
      IsOnePlaneDrawing (SimpleGraph.generalizedPetersenGraph 5 2) ν
        (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨fun v ↦ intPoint (petersenCoords (zmod5SumEquivFin10 v)),
    isOnePlaneDrawing_segment_of_equiv_fin zmod5SumEquivFin10 petersenAdjBool petersenCoords
      (fun u v huv ↦ ?_) valid_petersenCoords⟩
  simp [petersenAdjBool, huv, huv.symm]

/-- The Petersen graph (`SimpleGraph.generalizedPetersenGraph 5 2`) is `1`-planar. -/
theorem isOnePlanar_petersen :
    IsOnePlanar (SimpleGraph.generalizedPetersenGraph 5 2) := by
  obtain ⟨ν, hD⟩ := exists_straightLine_isOnePlaneDrawing_petersen
  exact hD.isOnePlanar

end PetersenGraph

/-! ### 4. Proposition 4.20: The Desargues Graph (`SimpleGraph.generalizedPetersenGraph 10 3`) -/

section DesarguesGraph

private lemma card_edgeFinset_desargues :
    (SimpleGraph.generalizedPetersenGraph 10 3).edgeFinset.card = 30 := by decide

private lemma cyclomaticNumber_desargues :
    (SimpleGraph.generalizedPetersenGraph 10 3).cyclomaticNumber = 11 := by
  have hconn := SimpleGraph.connected_generalizedPetersenGraph (n := 10) (k := 3) (by omega)
  have h1 := hconn.cyclomaticNumber_add_card_verts
  have hcard : Fintype.card (ZMod 10 ⊕ ZMod 10) = 20 := by decide
  rw [card_edgeFinset_desargues, hcard] at h1
  omega

private def desarguesParity : ZMod 10 ⊕ ZMod 10 → Bool
  | .inl i => decide (i.val % 2 = 0)
  | .inr i => decide (i.val % 2 = 1)

private lemma desarguesParity_flip {x y : ZMod 10 ⊕ ZMod 10}
    (h : (SimpleGraph.generalizedPetersenGraph 10 3).Adj x y) :
    desarguesParity x = !desarguesParity y := by
  have hm := mem_targets_of_adj_gp (by omega) (by omega) (by omega) h
  cases x with
  | inl i =>
    rcases hm with rfl | rfl | rfl <;> (revert i; decide)
  | inr i =>
    rcases hm with rfl | rfl | rfl <;> (revert i; decide)

/-- The Desargues graph `SimpleGraph.generalizedPetersenGraph 10 3` is bipartite. -/
theorem isBipartite_desargues :
    (SimpleGraph.generalizedPetersenGraph 10 3).IsBipartite := by
  refine (SimpleGraph.Coloring.mk desarguesParity ?_).colorable
  intro u v huv hEq
  have hfl := desarguesParity_flip huv
  rw [hEq] at hfl
  revert hfl
  cases desarguesParity v <;> simp

private lemma even_length_closed_walk_desargues {u : ZMod 10 ⊕ ZMod 10}
    (w : (SimpleGraph.generalizedPetersenGraph 10 3).Walk u u) : Even w.length := by
  have hpar : ∀ {x y : ZMod 10 ⊕ ZMod 10}
      (q : (SimpleGraph.generalizedPetersenGraph 10 3).Walk x y),
      (desarguesParity x = desarguesParity y) ↔ Even q.length := by
    intro x y q
    induction q with
    | nil => simp
    | @cons r s t hrs tail ih =>
      have hfl := desarguesParity_flip hrs
      rw [Walk.length_cons, Nat.even_add_one, ← ih]
      revert hfl
      cases desarguesParity r <;> cases desarguesParity s <;> cases desarguesParity t <;> simp
  exact (hpar w).mp rfl

/-- The Desargues graph `SimpleGraph.generalizedPetersenGraph 10 3` has extended girth at least `6`.
-/
theorem six_le_egirth_desargues :
    (6 : ℕ∞) ≤ (SimpleGraph.generalizedPetersenGraph 10 3).egirth := by
  rw [SimpleGraph.le_egirth]
  intro u w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  obtain ⟨m, hm⟩ := even_length_closed_walk_desargues w
  have hne4 : w.length ≠ 4 := by
    intro hlen
    let idx : ZMod 10 := match u with | .inl i => i | .inr i => i
    let φ := SimpleGraph.gpShift 10 3 (-idx)
    let w' := w.map φ.toHom
    have hw' : w'.IsCycle := hw.map φ.injective
    have hlen' : w'.length = 4 := by rw [Walk.length_map]; exact hlen
    have hu0 : φ.toHom u = (if u.isLeft then .inl 0 else .inr 0) := by
      cases u <;> simp [φ, idx, SimpleGraph.gpShift_apply_inl, SimpleGraph.gpShift_apply_inr]
    rcases hw_eq : w' with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | _⟩⟩⟩⟩
    · simp [hw_eq] at hlen'
    · simp [hw_eq] at hlen'
    · simp [hw_eq] at hlen'
    · simp [hw_eq] at hlen'
    · rename_i a b c
      have hnd := hw'.support_nodup
      rw [hw_eq] at hnd
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hub : φ.toHom u ≠ b := Ne.symm hnd.2.1.2
      have hac : a ≠ c := hnd.1.2.1
      rw [hu0] at ha hd hub
      refine no_four_cycle_gp_at_zero (n := 10) (k := 3) (by omega) (by omega) (by omega)
        (fun a b c ha' hc' hb' hbc hub' hac' ↦ ?_)
        (fun a b c ha' hc' hb' hbc hub' hac' ↦ ?_) u.isLeft ha hb hc hd hub hac
      · rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
          rcases hb' with rfl | rfl | rfl <;> (revert hbc hub' hac'; decide)
      · rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
          rcases hb' with rfl | rfl | rfl <;> (revert hbc hub' hac'; decide)
    · simp [hw_eq] at hlen'
  have h6 : 6 ≤ w.length := by omega
  exact_mod_cast h6

/-- Lower bound `3 ≤ basisNumber (SimpleGraph.generalizedPetersenGraph 10 3)` via `6 ≤ egirth` and
`girth_mul_cyclomaticNumber_le_of_isKBasis` (`6 * 11 = 66 > 60 = 2 * 30`). -/
theorem three_le_basisNumber_desargues :
    3 ≤ basisNumber (SimpleGraph.generalizedPetersenGraph 10 3) := by
  by_contra! hlt
  obtain ⟨B, hB⟩ := (basisNumber_le_iff_exists_isKBasis
    (G := SimpleGraph.generalizedPetersenGraph 10 3) (k := 2)).mp (by omega)
  have hbound := girth_mul_cyclomaticNumber_le_of_isKBasis (g := 6) six_le_egirth_desargues hB
  rw [cyclomaticNumber_desargues, card_edgeFinset_desargues] at hbound
  omega

/-- The Desargues graph is not topologically planar. -/
theorem not_isTopologicallyPlanar_desargues :
    ¬ (SimpleGraph.generalizedPetersenGraph 10 3).IsTopologicallyPlanar := by
  intro hP
  have hb := (isTopologicallyPlanar_iff_basisNumber_le_two _).mp hP
  have h3 := three_le_basisNumber_desargues
  omega

/-- The `10`-cycle `D_inner` formed by the inner edges of `GP(10, 3)`. -/
def desarguesInnerCycle : (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace :=
  closedWalkCycle <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 0) (.inr 3)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 3) (.inr 6)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 6) (.inr 9)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 9) (.inr 2)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 2) (.inr 5)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 5) (.inr 8)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 8) (.inr 1)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 1) (.inr 4)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 4) (.inr 7)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr 7) (.inr 0))
      Walk.nil

/-- The `10`-cycle `C_outer` formed by the outer edges of `GP(10, 3)`. -/
def desarguesOuterCycle : (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace :=
  closedWalkCycle <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 0) (.inl 1)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 1) (.inl 2)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 2) (.inl 3)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 3) (.inl 4)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 4) (.inl 5)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 5) (.inl 6)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 6) (.inl 7)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 7) (.inl 8)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 8) (.inl 9)) <|
    Walk.cons (by decide : (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl 9) (.inl 0))
      Walk.nil

/-- For each `i : ZMod 10`, the `6`-cycle `D_i` obtained from the inner edge
`s(.inr i, .inr (i + 3))`, its two spikes, and the three outer edges from `.inl i` to
`.inl (i + 3)`. -/
def desarguesSixCycle (i : ZMod 10) : (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace :=
  closedWalkCycle <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inr i) (.inr (i + 3))) <|
    Walk.cons (SimpleGraph.generalizedPetersenGraph_adj_spoke (i + 3)).symm <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl (i + 3)) (.inl (i + 2))) <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl (i + 2)) (.inl (i + 1))) <|
    Walk.cons (by fin_cases i <;> decide :
        (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl (i + 1)) (.inl i)) <|
    Walk.cons (SimpleGraph.generalizedPetersenGraph_adj_spoke i) Walk.nil

/-- The `11`-cycle `3`-basis `{D_inner} ∪ {D_i | i ∈ ZMod 10}` of the Desargues graph. -/
def desarguesBasis : Finset (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace :=
  insert desarguesInnerCycle (Finset.univ.image desarguesSixCycle)

/-- The spanning tree `T ≤ GP(10, 3)` consisting of all outer edges except `s(.inl 9, .inl 0)`
together with all `10` spike edges. -/
def desarguesSpanningTree : SimpleGraph (ZMod 10 ⊕ ZMod 10) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => s(i, j) ≠ s((9 : ZMod 10), (0 : ZMod 10)) ∧
        (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl i) (.inl j)
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact ⟨fun hEq ↦ h.1 (Sym2.eq_swap.trans hEq), h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h.2.ne rfl
    · exact h⟩

private instance instDecidableRelDesarguesSpanningTree :
    DecidableRel desarguesSpanningTree.Adj := fun x y ↦
  match x, y with
  | .inl i, .inl j => inferInstanceAs (Decidable (s(i, j) ≠ s((9 : ZMod 10), (0 : ZMod 10)) ∧
      (SimpleGraph.generalizedPetersenGraph 10 3).Adj (.inl i) (.inl j)))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))
  | .inr _, .inr _ => isFalse not_false

private lemma isTree_desarguesSpanningTree : desarguesSpanningTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach0 : ∀ v : ZMod 10 ⊕ ZMod 10, desarguesSpanningTree.Reachable (.inl 0) v := by
    have hstep : ∀ k : ℕ, k < 9 →
        desarguesSpanningTree.Adj (.inl (k : ZMod 10)) (.inl ((k + 1 : ℕ) : ZMod 10)) := by
      intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hinl_nat : ∀ k : ℕ, k ≤ 9 →
        desarguesSpanningTree.Reachable (.inl 0) (.inl (k : ZMod 10)) := by
      intro k hk
      induction k with
      | zero => exact .rfl
      | succ m ih =>
        exact (ih (by omega)).trans (hstep m (by omega)).reachable
    rintro (i | i)
    · have hi : (i.val : ZMod 10) = i := ZMod.natCast_zmod_val i
      have hlt : i.val ≤ 9 := by have := i.val_lt; omega
      simpa [hi] using hinl_nat i.val hlt
    · have hi : (i.val : ZMod 10) = i := ZMod.natCast_zmod_val i
      have hlt : i.val ≤ 9 := by have := i.val_lt; omega
      have hr : desarguesSpanningTree.Reachable (.inl 0) (.inl i) := by
        simpa [hi] using hinl_nat i.val hlt
      exact hr.trans (SimpleGraph.Adj.reachable (G := desarguesSpanningTree) rfl)
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v), ?_⟩
  have hcardE : desarguesSpanningTree.edgeFinset.card = 19 := by decide
  have hcardV : Nat.card (ZMod 10 ⊕ ZMod 10) = 20 :=
    SimpleGraph.card_generalizedPetersenVertex (by omega)
  rw [Nat.card_coe_set_eq, ← desarguesSpanningTree.coe_edgeFinset, Set.ncard_coe_finset,
    hcardE, hcardV]

/-- Exact algebraic relation `C_outer = D_inner + ∑_{i ∈ ZMod 10} D_i` on the Desargues graph. -/
theorem desarguesOuterCycle_eq_inner_add_sum_sixCycles :
    desarguesOuterCycle = desarguesInnerCycle + ∑ i : ZMod 10, desarguesSixCycle i := by
  ext e
  have hcoe (c : (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace) :
      c.1 = (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace.subtype c := rfl
  have hsum : (desarguesInnerCycle + ∑ i : ZMod 10, desarguesSixCycle i).1 e =
      desarguesInnerCycle.1 e + ∑ i : ZMod 10, (desarguesSixCycle i).1 e := by
    rw [hcoe, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [hsum]
  revert e
  decide

private def desarguesCotreeFund (k : Fin 11) :
    (SimpleGraph.generalizedPetersenGraph 10 3).cycleSpace :=
  if k.1 < 10 then
    if k.1 < 7 then desarguesSixCycle (k.1 : ZMod 10)
    else desarguesSixCycle (k.1 : ZMod 10) + desarguesOuterCycle
  else desarguesOuterCycle

private def desarguesCotreeFundVal (k : Fin 11)
    (e : (SimpleGraph.generalizedPetersenGraph 10 3).edgeFinset) : ZMod 2 :=
  if k.1 < 10 then
    if k.1 < 7 then (desarguesSixCycle (k.1 : ZMod 10)).1 e
    else (desarguesSixCycle (k.1 : ZMod 10)).1 e + desarguesOuterCycle.1 e
  else desarguesOuterCycle.1 e

private lemma desarguesCotreeFund_apply (k : Fin 11)
    (e : (SimpleGraph.generalizedPetersenGraph 10 3).edgeFinset) :
    (desarguesCotreeFund k).1 e = desarguesCotreeFundVal k e := by
  dsimp only [desarguesCotreeFund, desarguesCotreeFundVal]
  split_ifs <;> rfl

private lemma desargues_cotree_check :
    ∀ f : (SimpleGraph.generalizedPetersenGraph 10 3).edgeFinset,
      f.1 ∈ desarguesSpanningTree.edgeFinset ∨
        (List.finRange 11).any (fun k ↦
          decide (desarguesCotreeFundVal k f = 1 ∧
            ∀ g : (SimpleGraph.generalizedPetersenGraph 10 3).edgeFinset,
              g.1 ∉ desarguesSpanningTree.edgeFinset → g ≠ f →
                desarguesCotreeFundVal k g = 0)) = true := by
  decide

/-- `desarguesBasis` is a `3`-basis of the Desargues graph
`SimpleGraph.generalizedPetersenGraph 10 3`, verified via `desarguesSpanningTree`. -/
theorem isKBasis_three_desarguesBasis :
    IsKBasis (SimpleGraph.generalizedPetersenGraph 10 3) 3 desarguesBasis := by
  let G := SimpleGraph.generalizedPetersenGraph 10 3
  have hinj : Injective desarguesSixCycle := by
    intro i j hEq
    have hval := congrArg Subtype.val hEq
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert hval; decide)
  have hnot_mem : desarguesInnerCycle ∉ Finset.univ.image desarguesSixCycle := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hEq⟩
    have hval := congrArg Subtype.val hEq
    fin_cases i <;> (revert hval; decide)
  have hcard : desarguesBasis.card = G.cyclomaticNumber := by
    rw [desarguesBasis, Finset.card_insert_of_notMem hnot_mem,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card,
      cyclomaticNumber_desargues]
  have hD_mem : ∀ i : ZMod 10,
      desarguesSixCycle i ∈ Submodule.span (ZMod 2) (desarguesBasis : Set G.cycleSpace) :=
    fun i ↦ Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
  have hIn_mem : desarguesInnerCycle ∈
      Submodule.span (ZMod 2) (desarguesBasis : Set G.cycleSpace) :=
    Submodule.subset_span (Finset.mem_insert_self _ _)
  have hOut_mem : desarguesOuterCycle ∈
      Submodule.span (ZMod 2) (desarguesBasis : Set G.cycleSpace) := by
    rw [desarguesOuterCycle_eq_inner_add_sum_sixCycles]
    exact Submodule.add_mem _ hIn_mem (Submodule.sum_mem _ fun i _ ↦ hD_mem i)
  have hFund_mem : ∀ k : Fin 11,
      desarguesCotreeFund k ∈ Submodule.span (ZMod 2) (desarguesBasis : Set G.cycleSpace) := by
    intro k
    dsimp only [desarguesCotreeFund]
    split_ifs
    · exact hD_mem _
    · exact Submodule.add_mem _ (hD_mem _) hOut_mem
    · exact hOut_mem
  have hbasis : IsCycleBasis G desarguesBasis := by
    refine isCycleBasis_of_acyclic_cotree isTree_desarguesSpanningTree.isAcyclic hcard
      fun f hf ↦ ?_
    have hf_not : f.1 ∉ desarguesSpanningTree.edgeFinset :=
      fun hm ↦ hf (desarguesSpanningTree.mem_edgeFinset.mp hm)
    have hany := (desargues_cotree_check f).resolve_left hf_not
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hany
    obtain ⟨h1, h0⟩ := of_decide_eq_true hk
    refine ⟨desarguesCotreeFund k, hFund_mem k, ?_, fun g hg hne ↦ ?_⟩
    · rwa [desarguesCotreeFund_apply]
    · rw [desarguesCotreeFund_apply]
      exact h0 g (fun hm ↦ hg (desarguesSpanningTree.mem_edgeFinset.mp hm)) hne
  refine ⟨hbasis, fun e ↦ ?_⟩
  revert e
  decide

/-- The basis number of the Desargues graph `SimpleGraph.generalizedPetersenGraph 10 3` is `3`. -/
theorem basisNumber_desargues :
    basisNumber (SimpleGraph.generalizedPetersenGraph 10 3) = 3 :=
  le_antisymm
    (basisNumber_le_iff_exists_isKBasis.mpr ⟨desarguesBasis, isKBasis_three_desarguesBasis⟩)
    three_le_basisNumber_desargues

private def zmod10SumEquivFin20 : ZMod 10 ⊕ ZMod 10 ≃ Fin 20 :=
  ((ZMod.finEquiv 10).toEquiv.symm.sumCongr (ZMod.finEquiv 10).toEquiv.symm).trans finSumFinEquiv

private def desarguesCoords : Fin 20 → ℤ × ℤ :=
  ![(-15, -9), (-11, -14), (-1, -12), (5, -13), (0, -10),
    (-1, -8), (-2, 14), (-9, 13), (-10, 8), (-16, 16),
    (-16, -16), (-14, -1), (-2, -9), (14, -15), (-5, -10),
    (-9, -3), (2, 16), (-14, 3), (-11, 7), (-3, 13)]

private def desarguesAdjBool (i j : Fin 20) : Bool :=
  decide ((SimpleGraph.generalizedPetersenGraph 10 3).Adj
    (zmod10SumEquivFin20.symm i) (zmod10SumEquivFin20.symm j))

private lemma valid_desarguesCoords :
    validOnePlaneIntCoords 20 desarguesAdjBool desarguesCoords = true := by decide

/-- Straight-line `1`-plane drawing of the Desargues graph
(`SimpleGraph.generalizedPetersenGraph 10 3`). -/
theorem exists_straightLine_isOnePlaneDrawing_desargues :
    ∃ ν : ZMod 10 ⊕ ZMod 10 → ℂ,
      IsOnePlaneDrawing (SimpleGraph.generalizedPetersenGraph 10 3) ν
        (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨fun v ↦ intPoint (desarguesCoords (zmod10SumEquivFin20 v)),
    isOnePlaneDrawing_segment_of_equiv_fin zmod10SumEquivFin20 desarguesAdjBool desarguesCoords
      (fun u v huv ↦ ?_) valid_desarguesCoords⟩
  simp [desarguesAdjBool, huv, huv.symm]

/-- The Desargues graph (`SimpleGraph.generalizedPetersenGraph 10 3`) is `1`-planar. -/
theorem isOnePlanar_desargues :
    IsOnePlanar (SimpleGraph.generalizedPetersenGraph 10 3) := by
  obtain ⟨ν, hD⟩ := exists_straightLine_isOnePlaneDrawing_desargues
  exact hD.isOnePlanar

/-- The Desargues graph is not locally maximal `1`-planar. -/
theorem not_isLocallyMaximalOnePlanar_desargues :
    ¬ IsLocallyMaximalOnePlanar (SimpleGraph.generalizedPetersenGraph 10 3) := by
  refine not_isLocallyMaximalOnePlanar_of_cliqueFree_three not_isTopologicallyPlanar_desargues ?_
  intro t ⟨hcl, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 := desarguesParity_flip (hcl (by simp) (by simp) hab)
  have h2 := desarguesParity_flip (hcl (by simp) (by simp) hbc)
  have h3 := desarguesParity_flip (hcl (by simp) (by simp) hac)
  revert h1 h2 h3
  cases desarguesParity a <;> cases desarguesParity b <;> cases desarguesParity c <;> simp

end DesarguesGraph

end Papers.arxiv_2412_18595
