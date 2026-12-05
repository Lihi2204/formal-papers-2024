module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Agarwal, Sayan Bandyapadhyay,
   "Extraction Theorems With Small Extraction Numbers", arXiv:2411.18655,
   https://arxiv.org/abs/2411.18655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2411_18655.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Extraction Theorem for 3D Octants

This module formalizes Section 3.4 (`main.tex:334-371`) of Arjun Agarwal and Sayan Bandyapadhyay,
*Extraction Theorems With Small Extraction Numbers* (`arXiv:2411.18655`).

## Main definitions

* `Papers.arxiv_2411_18655.Octant3D`: an upper octant
  $\{(x, y, z) \in \mathbb{R}^3 \mid x \ge a,\, y \ge b,\, z \ge c\}$ containing
  $(+\infty, +\infty, +\infty)$.
* `Papers.arxiv_2411_18655.Octant3D.Dominates`: containment/dominance partial order on octants.
* `Papers.arxiv_2411_18655.octantSlice`: triangular slice of an octant on the plane
  $x + y + z = c$.
* `Papers.arxiv_2411_18655.isPlanarDrawing_twoSegment`: general two-segment polyline planarity
  criterion used for both 3D octants and 2D disks.

## Main results

* `Papers.arxiv_2411_18655.octantSlice_eq_homothetic`, `octantSlice_equilateral_sides`, and
  `octantSlice_inter_eq`: Observation 2 (`main.tex:344-346`) — slices on $x + y + z = c$ are
  positively homothetic equilateral triangles closed under pairwise intersection.
* `Papers.arxiv_2411_18655.octants_proper_four_coloring`: Lemma 6 (`\label{lem:octant}`,
  `main.tex:335-337`) — every finite set of 3D octants admits a proper 4-coloring of
  $H(\mathcal{O})$ (proved via infinitesimal perturbation, planar polyline embedding of the
  size-2 intersection graph, and `PaperLib`'s Four Color Theorem).
* `Papers.arxiv_2411_18655.exists_octants_tight_instance` and `extraction_theorem_octants`:
  Theorem (`main.tex:357-359`) — 3D octants admit an extraction number of `4`, and this bound is
  achieved on an explicit 4-octant / 6-point coplanar configuration (`main.tex:362-371`).
-/

public section

namespace Papers.arxiv_2411_18655

/-! ### Reusable two-segment polyline planar-drawing lemma -/

private lemma path_segment_eval (a b : ℂ) (t : unitInterval) :
    Path.segment a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma path_trans_segment_eval (a m b : ℂ) (t : unitInterval) :
    ((Path.segment a m).trans (Path.segment m b)) t =
      if (t : ℝ) ≤ 1 / 2 then
        (1 - 2 * (t : ℝ)) • a + (2 * (t : ℝ)) • m
      else
        (1 - (2 - 2 * (t : ℝ))) • b + (2 - 2 * (t : ℝ)) • m := by
  rw [Path.trans_apply]
  split_ifs with ht
  · rw [path_segment_eval]
  · rw [path_segment_eval]
    have h1 : (1 - (2 * (t : ℝ) - 1)) = 2 - 2 * (t : ℝ) := by ring
    have h2 : (2 * (t : ℝ) - 1) = 1 - (2 - 2 * (t : ℝ)) := by ring
    change (1 - (2 * (t : ℝ) - 1)) • m + (2 * (t : ℝ) - 1) • b = _
    rw [h1, h2, add_comm]

/-- A two-segment polyline drawing `u — m(u, v) — v` of a simple graph `G` in `ℂ` is a valid
`SimpleGraph.IsPlanarDrawing` whenever vertex positions are injective, edge bends `m` are
symmetric and distinct from endpoints, no vertex lies on any half-segment `(0, 1]`, distinct
unoriented edges have distinct bends, no open half-segment meets any bend, and open half-segments
are pairwise disjoint. -/
theorem isPlanarDrawing_twoSegment {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (m : ∀ ⦃u v : V⦄, G.Adj u v → ℂ)
    (hν : Function.Injective ν)
    (hm_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), m h.symm = m h)
    (hvertex : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V) {t : ℝ},
      0 < t → t ≤ 1 → (1 - t) • ν u + t • m h ≠ ν w)
    (hmid_disj : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      m h = m h' → s(u, v) = s(u', v'))
    (hhalf_mid : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v') {t : ℝ},
      0 < t → t < 1 → (1 - t) • ν u + t • m h ≠ m h')
    (hhalf_half : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v') {s t : ℝ},
      0 < s → s < 1 → 0 < t → t < 1 →
      (1 - s) • ν u + s • m h = (1 - t) • ν u' + t • m h' →
      u = u' ∧ v = v' ∧ s = t) :
    G.IsPlanarDrawing ν
      (fun u v h ↦ (Path.segment (ν u) (m h)).trans (Path.segment (m h) (ν v))) := by
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v) :=
    fun u v h ↦ (Path.segment (ν u) (m h)).trans (Path.segment (m h) (ν v))
  -- Characterization of points in the open interior `γ h '' Ioo 0 1`.
  have hmem_Ioo : ∀ ⦃u v : V⦄ (h : G.Adj u v) {t : unitInterval},
      t ∈ Set.Ioo (0 : unitInterval) 1 →
      (∃ s : ℝ, 0 < s ∧ s < 1 ∧ γ h t = (1 - s) • ν u + s • m h) ∨
      γ h t = m h ∨
      (∃ s : ℝ, 0 < s ∧ s < 1 ∧ γ h t = (1 - s) • ν v + s • m h.symm) := by
    intro u v h t ht
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have heval := path_trans_segment_eval (ν u) (m h) (ν v) t
    change γ h t = _ at heval
    rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
    · left
      refine ⟨2 * (t : ℝ), by linarith, by linarith, ?_⟩
      rw [heval]
      simp only [le_of_lt hlt, ↓reduceIte]
    · right; left
      rw [heval, heq]
      norm_num
    · right; right
      refine ⟨2 - 2 * (t : ℝ), by linarith, by linarith, ?_⟩
      rw [heval]
      simp only [not_le_of_gt hgt, ↓reduceIte, hm_symm h]
  refine (SimpleGraph.isPlanarDrawing_iff (G := G) (ν := ν) (γ := γ)).mpr ⟨hν, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of each edge arc `γ h`.
    intro u v h t₁ t₂ heq
    have hcases : ∀ t : unitInterval,
        t = 0 ∨ t = 1 ∨ t ∈ Set.Ioo (0 : unitInterval) 1 := by
      intro t
      by_cases h0 : t = 0
      · exact Or.inl h0
      · by_cases h1 : t = 1
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨lt_of_le_of_ne t.2.1 (fun h' ↦ h0 h'.symm),
            lt_of_le_of_ne t.2.2 (fun h' ↦ h1 h')⟩)
    have hnot_end_Ioo : ∀ {t : unitInterval}, t ∈ Set.Ioo (0 : unitInterval) 1 →
        γ h t ≠ ν u ∧ γ h t ≠ ν v := by
      intro t ht
      rcases hmem_Ioo h ht with ⟨s, hs0, hs1, hs⟩ | hm | ⟨s, hs0, hs1, hs⟩
      · exact ⟨hs ▸ hvertex h u hs0 (le_of_lt hs1), hs ▸ hvertex h v hs0 (le_of_lt hs1)⟩
      · have h1 : (1 - (1 : ℝ)) • ν u + (1 : ℝ) • m h = m h := by simp
        exact ⟨hm ▸ h1 ▸ hvertex h u zero_lt_one le_rfl,
          hm ▸ h1 ▸ hvertex h v zero_lt_one le_rfl⟩
      · exact ⟨hs ▸ hvertex h.symm u hs0 (le_of_lt hs1),
          hs ▸ hvertex h.symm v hs0 (le_of_lt hs1)⟩
    rcases hcases t₁ with rfl | rfl | ht₁ <;> rcases hcases t₂ with rfl | rfl | ht₂
    · rfl
    · simp only [Path.source, Path.target] at heq
      exact (h.ne (hν heq)).elim
    · simp only [Path.source] at heq
      exact ((hnot_end_Ioo ht₂).1 heq.symm).elim
    · simp only [Path.source, Path.target] at heq
      exact (h.ne (hν heq.symm)).elim
    · rfl
    · simp only [Path.target] at heq
      exact ((hnot_end_Ioo ht₂).2 heq.symm).elim
    · simp only [Path.source] at heq
      exact ((hnot_end_Ioo ht₁).1 heq).elim
    · simp only [Path.target] at heq
      exact ((hnot_end_Ioo ht₁).2 heq).elim
    · have ht₁0 : (0 : ℝ) < (t₁ : ℝ) := ht₁.1
      have ht₁1 : (t₁ : ℝ) < 1 := ht₁.2
      have ht₂0 : (0 : ℝ) < (t₂ : ℝ) := ht₂.1
      have ht₂1 : (t₂ : ℝ) < 1 := ht₂.2
      have hev1 := path_trans_segment_eval (ν u) (m h) (ν v) t₁
      have hev2 := path_trans_segment_eval (ν u) (m h) (ν v) t₂
      change γ h t₁ = _ at hev1
      change γ h t₂ = _ at hev2
      rcases lt_trichotomy (t₁ : ℝ) (1 / 2) with h1 | h1 | h1 <;>
      rcases lt_trichotomy (t₂ : ℝ) (1 / 2) with h2 | h2 | h2
      · have e1 : γ h t₁ = (1 - 2 * (t₁ : ℝ)) • ν u + (2 * (t₁ : ℝ)) • m h := by
          rw [hev1]; simp only [le_of_lt h1, ↓reduceIte]
        have e2 : γ h t₂ = (1 - 2 * (t₂ : ℝ)) • ν u + (2 * (t₂ : ℝ)) • m h := by
          rw [hev2]; simp only [le_of_lt h2, ↓reduceIte]
        have hts := (hhalf_half h h (by linarith) (by linarith) (by linarith) (by linarith)
          (e1.symm.trans (heq.trans e2))).2.2
        exact Subtype.ext (by linarith)
      · have e1 : γ h t₁ = (1 - 2 * (t₁ : ℝ)) • ν u + (2 * (t₁ : ℝ)) • m h := by
          rw [hev1]; simp only [le_of_lt h1, ↓reduceIte]
        have e2 : γ h t₂ = m h := by rw [hev2, h2]; norm_num
        exact (hhalf_mid h h (by linarith) (by linarith) (e1.symm.trans (heq.trans e2))).elim
      · have e1 : γ h t₁ = (1 - 2 * (t₁ : ℝ)) • ν u + (2 * (t₁ : ℝ)) • m h := by
          rw [hev1]; simp only [le_of_lt h1, ↓reduceIte]
        have e2 : γ h t₂ = (1 - (2 - 2 * (t₂ : ℝ))) • ν v + (2 - 2 * (t₂ : ℝ)) • m h.symm := by
          rw [hev2]; simp only [not_le_of_gt h2, ↓reduceIte, hm_symm h]
        exact (h.ne (hhalf_half h h.symm (by linarith) (by linarith) (by linarith) (by linarith)
          (e1.symm.trans (heq.trans e2))).1).elim
      · have e1 : γ h t₁ = m h := by rw [hev1, h1]; norm_num
        have e2 : γ h t₂ = (1 - 2 * (t₂ : ℝ)) • ν u + (2 * (t₂ : ℝ)) • m h := by
          rw [hev2]; simp only [le_of_lt h2, ↓reduceIte]
        exact (hhalf_mid h h (by linarith) (by linarith)
          (e2.symm.trans (heq.symm.trans e1))).elim
      · exact Subtype.ext (h1.trans h2.symm)
      · have e1 : γ h t₁ = m h := by rw [hev1, h1]; norm_num
        have e2 : γ h t₂ = (1 - (2 - 2 * (t₂ : ℝ))) • ν v + (2 - 2 * (t₂ : ℝ)) • m h.symm := by
          rw [hev2]; simp only [not_le_of_gt h2, ↓reduceIte, hm_symm h]
        exact (hhalf_mid h.symm h (by linarith) (by linarith)
          (e2.symm.trans (heq.symm.trans e1))).elim
      · have e1 : γ h t₁ = (1 - (2 - 2 * (t₁ : ℝ))) • ν v + (2 - 2 * (t₁ : ℝ)) • m h.symm := by
          rw [hev1]; simp only [not_le_of_gt h1, ↓reduceIte, hm_symm h]
        have e2 : γ h t₂ = (1 - 2 * (t₂ : ℝ)) • ν u + (2 * (t₂ : ℝ)) • m h := by
          rw [hev2]; simp only [le_of_lt h2, ↓reduceIte]
        exact (h.ne.symm (hhalf_half h.symm h (by linarith) (by linarith)
          (by linarith) (by linarith) (e1.symm.trans (heq.trans e2))).1).elim
      · have e1 : γ h t₁ = (1 - (2 - 2 * (t₁ : ℝ))) • ν v + (2 - 2 * (t₁ : ℝ)) • m h.symm := by
          rw [hev1]; simp only [not_le_of_gt h1, ↓reduceIte, hm_symm h]
        have e2 : γ h t₂ = m h := by rw [hev2, h2]; norm_num
        exact (hhalf_mid h.symm h (by linarith) (by linarith)
          (e1.symm.trans (heq.trans e2))).elim
      · have e1 : γ h t₁ = (1 - (2 - 2 * (t₁ : ℝ))) • ν v + (2 - 2 * (t₁ : ℝ)) • m h.symm := by
          rw [hev1]; simp only [not_le_of_gt h1, ↓reduceIte, hm_symm h]
        have e2 : γ h t₂ = (1 - (2 - 2 * (t₂ : ℝ))) • ν v + (2 - 2 * (t₂ : ℝ)) • m h.symm := by
          rw [hev2]; simp only [not_le_of_gt h2, ↓reduceIte, hm_symm h]
        have hts := (hhalf_half h.symm h.symm (by linarith) (by linarith)
          (by linarith) (by linarith) (e1.symm.trans (heq.trans e2))).2.2
        exact Subtype.ext (by linarith)
  · -- Reversal symmetry `range (γ h.symm) = range (γ h)`.
    intro u v h
    dsimp only [γ]
    rw [Path.trans_range, Path.trans_range, hm_symm h, Set.union_comm,
      ← Path.segment_symm (m h) (ν v), Path.symm_range,
      ← Path.segment_symm (ν u) (m h), Path.symm_range]
  · -- No vertex lies in any open edge interior.
    rintro u v h w ⟨t, ht, htw⟩
    rcases hmem_Ioo h ht with ⟨s, hs0, hs1, hs⟩ | hm | ⟨s, hs0, hs1, hs⟩
    · exact hvertex h w hs0 (le_of_lt hs1) (hs.symm.trans htw)
    · have h1 : (1 - (1 : ℝ)) • ν u + (1 : ℝ) • m h = m h := by simp
      exact hvertex h w zero_lt_one le_rfl (h1.trans (hm.symm.trans htw))
    · exact hvertex h.symm w hs0 (le_of_lt hs1) (hs.symm.trans htw)
  · -- Distinct unoriented edges have disjoint open interiors.
    intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    rcases hmem_Ioo h ht₁ with ⟨s₁, hs₁0, hs₁1, he₁⟩ | hm₁ | ⟨s₁, hs₁0, hs₁1, he₁⟩ <;>
    rcases hmem_Ioo h' ht₂ with ⟨s₂, hs₂0, hs₂1, he₂⟩ | hm₂ | ⟨s₂, hs₂0, hs₂1, he₂⟩
    · obtain ⟨rfl, rfl, -⟩ := hhalf_half h h' hs₁0 hs₁1 hs₂0 hs₂1
        (he₁.symm.trans (heq.symm.trans he₂))
      exact hne rfl
    · exact hhalf_mid h h' hs₁0 hs₁1 (he₁.symm.trans (heq.symm.trans hm₂))
    · obtain ⟨rfl, rfl, -⟩ := hhalf_half h h'.symm hs₁0 hs₁1 hs₂0 hs₂1
        (he₁.symm.trans (heq.symm.trans he₂))
      exact hne Sym2.eq_swap
    · exact hhalf_mid h' h hs₂0 hs₂1 (he₂.symm.trans (heq.trans hm₁))
    · exact hne (hmid_disj h h' (hm₁.symm.trans (heq.symm.trans hm₂)))
    · exact hhalf_mid h'.symm h hs₂0 hs₂1 (he₂.symm.trans (heq.trans hm₁))
    · obtain ⟨rfl, rfl, -⟩ := hhalf_half h.symm h' hs₁0 hs₁1 hs₂0 hs₂1
        (he₁.symm.trans (heq.symm.trans he₂))
      exact hne Sym2.eq_swap
    · exact hhalf_mid h.symm h' hs₁0 hs₁1 (he₁.symm.trans (heq.symm.trans hm₂))
    · obtain ⟨rfl, rfl, -⟩ := hhalf_half h.symm h'.symm hs₁0 hs₁1 hs₂0 hs₂1
        (he₁.symm.trans (heq.symm.trans he₂))
      exact hne rfl

/-! ### 3D Octants, dominance, and Observation 2 -/

/-- Helper constructor for points in `EuclideanSpace ℝ (Fin 3)`. -/
def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- First coordinate of `pt3 x y z`. -/
@[simp]
lemma pt3_zero (x y z : ℝ) : pt3 x y z 0 = x := by simp [pt3]

/-- Second coordinate of `pt3 x y z`. -/
@[simp]
lemma pt3_one (x y z : ℝ) : pt3 x y z 1 = y := by simp [pt3]

/-- Third coordinate of `pt3 x y z`. -/
@[simp]
lemma pt3_two (x y z : ℝ) : pt3 x y z 2 = z := by simp [pt3]

/-- An upper 3D octant $\{ (x, y, z) \in \mathbb{R}^3 \mid x \ge a,\, y \ge b,\, z \ge c \}$
containing $(+\infty, +\infty, +\infty)$ (`main.tex:336, 340`). -/
@[ext]
structure Octant3D where
  /-- Apex `x`-coordinate. -/
  a : ℝ
  /-- Apex `y`-coordinate. -/
  b : ℝ
  /-- Apex `z`-coordinate. -/
  c : ℝ

/-- Underlying subset of `EuclideanSpace ℝ (Fin 3)` for an octant `O`. -/
def Octant3D.toSet (O : Octant3D) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { p | O.a ≤ p 0 ∧ O.b ≤ p 1 ∧ O.c ≤ p 2 }

/-- Membership characterization for `Octant3D.toSet`. -/
@[simp]
lemma Octant3D.mem_toSet_iff {O : Octant3D} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ O.toSet ↔ O.a ≤ p 0 ∧ O.b ≤ p 1 ∧ O.c ≤ p 2 :=
  Iff.rfl

/-- Dominance relation (`main.tex:340`): `O₁` dominates `O₂` iff `O₁` contains `O₂`, equivalently
`O₁.a ≤ O₂.a ∧ O₁.b ≤ O₂.b ∧ O₁.c ≤ O₂.c`. -/
def Octant3D.Dominates (O₁ O₂ : Octant3D) : Prop :=
  O₁.a ≤ O₂.a ∧ O₁.b ≤ O₂.b ∧ O₁.c ≤ O₂.c

/-- Coordinatewise characterization of `Octant3D.Dominates`. -/
lemma Octant3D.dominates_iff {O₁ O₂ : Octant3D} :
    O₁.Dominates O₂ ↔ O₁.a ≤ O₂.a ∧ O₁.b ≤ O₂.b ∧ O₁.c ≤ O₂.c :=
  Iff.rfl

/-- Dominance of octants is equivalent to reverse inclusion (`main.tex:340`). -/
theorem Octant3D.dominates_iff_subset {O₁ O₂ : Octant3D} :
    O₁.Dominates O₂ ↔ O₂.toSet ⊆ O₁.toSet := by
  constructor
  · rintro ⟨ha, hb, hc⟩ p ⟨hp0, hp1, hp2⟩
    exact ⟨le_trans ha hp0, le_trans hb hp1, le_trans hc hp2⟩
  · intro hsub
    have hmem : pt3 O₂.a O₂.b O₂.c ∈ O₁.toSet := hsub ⟨by simp, by simp, by simp⟩
    simpa [Octant3D.Dominates] using hmem

/-- Coordinatewise join (intersection apex) of two octants (`main.tex:352`). -/
def Octant3D.join (O₁ O₂ : Octant3D) : Octant3D :=
  ⟨max O₁.a O₂.a, max O₁.b O₂.b, max O₁.c O₂.c⟩

/-- The intersection of two octants is the octant with apex `O₁.join O₂` (`main.tex:352`). -/
theorem Octant3D.inter_toSet (O₁ O₂ : Octant3D) :
    O₁.toSet ∩ O₂.toSet = (O₁.join O₂).toSet := by
  ext p
  simp only [Set.mem_inter_iff, Octant3D.mem_toSet_iff, Octant3D.join, max_le_iff]
  tauto

/-- Slice (projection) of an octant `O` on the plane $x + y + z = c$ (`main.tex:343`). -/
def octantSlice (O : Octant3D) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { p ∈ O.toSet | p 0 + p 1 + p 2 = c }

/-- The standard equilateral triangle $\{ (u_0, u_1, u_2) \ge 0 \mid u_0 + u_1 + u_2 = 1 \}$ in
$\mathbb{R}^3$. -/
def standardEquilateralTriangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 = 1 }

/-- **Observation 2 (positive homothety, `main.tex:344-346`)**: whenever `O.a + O.b + O.c < c`,
the slice `octantSlice O c` is the positively scaled translate
`apex + (c - (a + b + c)) • standardEquilateralTriangle` of the standard equilateral triangle,
so all such slices are equilateral and oriented in the same direction. -/
theorem octantSlice_eq_homothetic (O : Octant3D) {c : ℝ} (hc : O.a + O.b + O.c < c) :
    octantSlice O c =
      (fun u ↦ pt3 O.a O.b O.c + (c - (O.a + O.b + O.c)) • u) '' standardEquilateralTriangle := by
  set s := c - (O.a + O.b + O.c)
  have hs : 0 < s := sub_pos.mpr hc
  ext p
  simp only [octantSlice, Set.mem_ofPred_eq, Octant3D.mem_toSet_iff, Set.mem_image,
    standardEquilateralTriangle]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hsum⟩
    let u := pt3 ((p 0 - O.a) / s) ((p 1 - O.b) / s) ((p 2 - O.c) / s)
    refine ⟨u, ⟨div_nonneg (sub_nonneg.mpr h0) (le_of_lt hs),
      div_nonneg (sub_nonneg.mpr h1) (le_of_lt hs),
      div_nonneg (sub_nonneg.mpr h2) (le_of_lt hs), ?_⟩, ?_⟩
    · simp only [u, pt3_zero, pt3_one, pt3_two]
      field_simp [ne_of_gt hs]
      linarith
    · ext i
      fin_cases i <;>
        simp [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [ne_of_gt hs] <;> ring
  · rintro ⟨u, ⟨hu0, hu1, hu2, husum⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt3_zero, pt3_one, pt3_two]
    exact ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- **Observation 2 (equilateral side lengths, `main.tex:344-346`)**: the three corners of
`octantSlice O c` lie in `octantSlice O c` and have equal pairwise Euclidean distances
$\sqrt{2}(c - (a + b + c))$. -/
theorem octantSlice_equilateral_sides (O : Octant3D) {c : ℝ} (hc : O.a + O.b + O.c ≤ c) :
    let v₁ := pt3 (c - O.b - O.c) O.b O.c
    let v₂ := pt3 O.a (c - O.a - O.c) O.c
    let v₃ := pt3 O.a O.b (c - O.a - O.b)
    v₁ ∈ octantSlice O c ∧ v₂ ∈ octantSlice O c ∧ v₃ ∈ octantSlice O c ∧
      dist v₁ v₂ = Real.sqrt 2 * (c - (O.a + O.b + O.c)) ∧
      dist v₂ v₃ = Real.sqrt 2 * (c - (O.a + O.b + O.c)) ∧
      dist v₃ v₁ = Real.sqrt 2 * (c - (O.a + O.b + O.c)) := by
  set s := c - (O.a + O.b + O.c)
  have hs : 0 ≤ s := sub_nonneg.mpr hc
  have hdist_sq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      dist (pt3 x₁ y₁ z₁) (pt3 x₂ y₂ z₂) =
        Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [pt3_zero, pt3_one, pt3_two, Real.dist_eq, sq_abs]
  refine ⟨⟨⟨by simp; linarith, by simp, by simp⟩, by simp; ring⟩,
    ⟨⟨by simp, by simp; linarith, by simp⟩, by simp; ring⟩,
    ⟨⟨by simp, by simp, by simp; linarith⟩, by simp⟩, ?_, ?_, ?_⟩
  · rw [hdist_sq]
    have h : (c - O.b - O.c - O.a) ^ 2 + (O.b - (c - O.a - O.c)) ^ 2 + (O.c - O.c) ^ 2 =
        2 * s ^ 2 := by dsimp only [s]; ring
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs]
  · rw [hdist_sq]
    have h : (O.a - O.a) ^ 2 + (c - O.a - O.c - O.b) ^ 2 + (O.c - (c - O.a - O.b)) ^ 2 =
        2 * s ^ 2 := by dsimp only [s]; ring
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs]
  · rw [hdist_sq]
    have h : (O.a - (c - O.b - O.c)) ^ 2 + (O.b - O.b) ^ 2 + (c - O.a - O.b - O.c) ^ 2 =
        2 * s ^ 2 := by dsimp only [s]; ring
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs]

/-- **Observation 2 (intersection closure, `main.tex:344-346`)**: the intersection of two
octant slices on the plane $x + y + z = c$ is again the octant slice of their join `O₁.join O₂`. -/
theorem octantSlice_inter_eq (O₁ O₂ : Octant3D) (c : ℝ) :
    octantSlice O₁ c ∩ octantSlice O₂ c = octantSlice (O₁.join O₂) c := by
  ext p
  simp only [Set.mem_inter_iff, octantSlice, Set.mem_ofPred_eq, Octant3D.mem_toSet_iff,
    Octant3D.join, max_le_iff]
  tauto

/-! ### Planar size-2 hyperedge graph of a 3D octant antichain and Lemma 6 -/

/-- Linear projection `(a, b, c) ↦ (a - c) + (b - c)i` along the diagonal `(1, 1, 1)`. -/
private def proj3 (a b c : ℝ) : ℂ :=
  ⟨a - c, b - c⟩

private lemma proj3_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    proj3 a₁ b₁ c₁ = proj3 a₂ b₂ c₂ ↔
      ∃ d : ℝ, a₂ = a₁ + d ∧ b₂ = b₁ + d ∧ c₂ = c₁ + d := by
  constructor
  · intro h
    have hre : a₁ - c₁ = a₂ - c₂ := congrArg Complex.re h
    have him : b₁ - c₁ = b₂ - c₂ := congrArg Complex.im h
    exact ⟨c₂ - c₁, by linarith, by linarith, by linarith⟩
  · rintro ⟨d, rfl, rfl, rfl⟩
    exact Complex.ext (by simp [proj3]) (by simp [proj3])

private lemma proj3_lineMap (a₁ b₁ c₁ a₂ b₂ c₂ t : ℝ) :
    (1 - t) • proj3 a₁ b₁ c₁ + t • proj3 a₂ b₂ c₂ =
      proj3 ((1 - t) * a₁ + t * a₂) ((1 - t) * b₁ + t * b₂) ((1 - t) * c₁ + t * c₂) := by
  apply Complex.ext
  · simp [proj3, Complex.real_smul]; ring
  · simp [proj3, Complex.real_smul]; ring

/-- Size-2 hyperedge graph on a finite antichain `𝒪'` of 3D octants: two distinct octants `u, v`
are adjacent iff their join `u.join v` is dominated by no other octant in `𝒪'`. -/
private def octantDelaunayGraph (𝒪' : Finset Octant3D) :
    SimpleGraph { O : Octant3D // O ∈ 𝒪' } where
  Adj u v := u ≠ v ∧ ∀ w : { O : Octant3D // O ∈ 𝒪' },
    w.1.Dominates (u.1.join v.1) → w = u ∨ w = v
  symm := ⟨fun u v ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, fun w hw ↦ ?_⟩
    have hjoin : v.1.join u.1 = u.1.join v.1 :=
      Octant3D.ext (max_comm _ _) (max_comm _ _) (max_comm _ _)
    exact (h w (hjoin ▸ hw)).symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Boundary-exclusivity lemma: on an antichain `𝒪'`, the size-2 hyperedge graph
`octantDelaunayGraph 𝒪'` is topologically planar in `ℂ`. -/
private theorem octantDelaunayGraph_isTopologicallyPlanar (𝒪' : Finset Octant3D)
    (hantichain : ∀ O₁ ∈ 𝒪', ∀ O₂ ∈ 𝒪', O₁.Dominates O₂ → O₁ = O₂) :
    (octantDelaunayGraph 𝒪').IsTopologicallyPlanar := by
  let G := octantDelaunayGraph 𝒪'
  let ν : { O : Octant3D // O ∈ 𝒪' } → ℂ := fun u ↦ proj3 u.1.a u.1.b u.1.c
  let m : ∀ ⦃u v : { O : Octant3D // O ∈ 𝒪' }⦄, G.Adj u v → ℂ :=
    fun u v _ ↦ proj3 (max u.1.a v.1.a) (max u.1.b v.1.b) (max u.1.c v.1.c)
  -- Helper: any convex combination `q(u, v, t)` along the half-segment has some zero offset
  -- relative to `u`, and for `t < 1` is dominated ONLY by `u`.
  let qpt (u v : { O : Octant3D // O ∈ 𝒪' }) (t : ℝ) : Octant3D :=
    ⟨(1 - t) * u.1.a + t * max u.1.a v.1.a,
     (1 - t) * u.1.b + t * max u.1.b v.1.b,
     (1 - t) * u.1.c + t * max u.1.c v.1.c⟩
  have hproj_q : ∀ u v t,
      (1 - t) • ν u + t • proj3 (max u.1.a v.1.a) (max u.1.b v.1.b) (max u.1.c v.1.c) =
        proj3 (qpt u v t).a (qpt u v t).b (qpt u v t).c :=
    fun u v t ↦ proj3_lineMap _ _ _ _ _ _ t
  have hq_ge : ∀ (u v : { O : Octant3D // O ∈ 𝒪' }) (t : ℝ), 0 ≤ t → u.1.Dominates (qpt u v t) := by
    intro u v t ht
    exact ⟨by nlinarith [le_max_left u.1.a v.1.a],
      by nlinarith [le_max_left u.1.b v.1.b],
      by nlinarith [le_max_left u.1.c v.1.c]⟩
  have hq_le_join : ∀ (u v : { O : Octant3D // O ∈ 𝒪' }) (t : ℝ),
      0 ≤ t → t ≤ 1 → (qpt u v t).Dominates (u.1.join v.1) := by
    intro u v t ht0 ht1
    exact ⟨by dsimp only [qpt, Octant3D.join]; nlinarith [le_max_left u.1.a v.1.a],
      by dsimp only [qpt, Octant3D.join]; nlinarith [le_max_left u.1.b v.1.b],
      by dsimp only [qpt, Octant3D.join]; nlinarith [le_max_left u.1.c v.1.c]⟩
  have hq_zero_coord : ∀ {u v : { O : Octant3D // O ∈ 𝒪' }}, u ≠ v → ∀ t,
      (qpt u v t).a = u.1.a ∨ (qpt u v t).b = u.1.b ∨ (qpt u v t).c = u.1.c := by
    intro u v hne t
    have hnot : ¬ u.1.Dominates v.1 :=
      fun hdom ↦ hne (Subtype.ext (hantichain u.1 u.2 v.1 v.2 hdom))
    simp only [Octant3D.Dominates, not_and_or, not_le] at hnot
    rcases hnot with ha | hb | hc
    · left; dsimp only [qpt]; rw [max_eq_left (le_of_lt ha)]; ring
    · right; left; dsimp only [qpt]; rw [max_eq_left (le_of_lt hb)]; ring
    · right; right; dsimp only [qpt]; rw [max_eq_left (le_of_lt hc)]; ring
  -- Key uniqueness on boundary of `u`: if two points `p, q` are `≥ u` with a zero offset each
  -- and equal `proj3`, then `p = q`.
  have hbdry_eq : ∀ {u : Octant3D} {p q : Octant3D},
      u.Dominates p → u.Dominates q →
      (p.a = u.a ∨ p.b = u.b ∨ p.c = u.c) →
      (q.a = u.a ∨ q.b = u.b ∨ q.c = u.c) →
      proj3 p.a p.b p.c = proj3 q.a q.b q.c → p = q := by
    intro u p q hp hq hp0 hq0 hproj
    rcases proj3_eq_iff.mp hproj with ⟨d, ha, hb, hc⟩
    have hd_nonpos : d ≤ 0 := by
      rcases hq0 with h | h | h <;> linarith [hp.1, hp.2.1, hp.2.2]
    have hd_nonneg : 0 ≤ d := by
      rcases hp0 with h | h | h <;> linarith [hq.1, hq.2.1, hq.2.2]
    have hd0 : d = 0 := le_antisymm hd_nonpos hd_nonneg
    exact Octant3D.ext (by linarith) (by linarith) (by linarith)
  -- Exclusivity for `t < 1`: only `u` dominates `qpt u v t`.
  have hq_only_u : ∀ {u v : { O : Octant3D // O ∈ 𝒪' }} (h : G.Adj u v) {t : ℝ},
      0 ≤ t → t < 1 → ∀ w : { O : Octant3D // O ∈ 𝒪' }, w.1.Dominates (qpt u v t) → w = u := by
    intro u v h t ht0 ht1 w hw
    have hw_join : w.1.Dominates (u.1.join v.1) := by
      have hqle := hq_le_join u v t ht0 (le_of_lt ht1)
      exact ⟨le_trans hw.1 hqle.1, le_trans hw.2.1 hqle.2.1, le_trans hw.2.2 hqle.2.2⟩
    rcases h.2 w hw_join with hwu | hwv
    · exact hwu
    · exfalso
      subst hwv
      have hdom_vu : w.1.Dominates u.1 := by
        refine ⟨?_, ?_, ?_⟩
        · by_contra hgt
          have hlt : u.1.a < w.1.a := lt_of_not_ge hgt
          have h1 := hw.1
          dsimp only [qpt] at h1
          rw [max_eq_right (le_of_lt hlt)] at h1
          nlinarith
        · by_contra hgt
          have hlt : u.1.b < w.1.b := lt_of_not_ge hgt
          have h1 := hw.2.1
          dsimp only [qpt] at h1
          rw [max_eq_right (le_of_lt hlt)] at h1
          nlinarith
        · by_contra hgt
          have hlt : u.1.c < w.1.c := lt_of_not_ge hgt
          have h1 := hw.2.2
          dsimp only [qpt] at h1
          rw [max_eq_right (le_of_lt hlt)] at h1
          nlinarith
      exact h.1 (Subtype.ext (hantichain w.1 w.2 u.1 u.2 hdom_vu)).symm
  -- Helper: comparing `proj3 p = proj3 q` implies `p.Dominates q ∨ q.Dominates p`.
  have hproj_dom : ∀ {p q : Octant3D},
      proj3 p.a p.b p.c = proj3 q.a q.b q.c → p.Dominates q ∨ q.Dominates p := by
    intro p q hproj
    rcases proj3_eq_iff.mp hproj with ⟨d, ha, hb, hc⟩
    rcases le_total 0 d with hd | hd
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  have hdom_trans : ∀ {p q r : Octant3D}, p.Dominates q → q.Dominates r → p.Dominates r :=
    fun h1 h2 ↦ ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, le_trans h1.2.2 h2.2.2⟩
  -- Apply `isPlanarDrawing_twoSegment`.
  refine SimpleGraph.IsPlanarDrawing.isTopologicallyPlanar
    (isPlanarDrawing_twoSegment G ν m ?_ ?_ ?_ ?_ ?_ ?_)
  · -- (1) Injective ν
    intro u v hproj
    rcases hproj_dom hproj with hdom | hdom
    · exact Subtype.ext (hantichain u.1 u.2 v.1 v.2 hdom)
    · exact (Subtype.ext (hantichain v.1 v.2 u.1 u.2 hdom)).symm
  · -- (2) hm_symm
    intro u v _
    dsimp only [m]
    rw [max_comm u.1.a, max_comm u.1.b, max_comm u.1.c]
  · -- (3) hvertex: no vertex lies on `(1 - t) • ν u + t • m h` for `0 < t ≤ 1`.
    intro u v h w t ht0 ht1 heq
    rw [hproj_q] at heq
    rcases eq_or_lt_of_le ht1 with rfl | htlt
    · have hq1 : qpt u v 1 = u.1.join v.1 := by ext <;> simp [qpt, Octant3D.join]
      rw [hq1] at heq
      rcases hproj_dom heq with hdom | hdom
      · have hdom_u : u.1.Dominates w.1 :=
          hdom_trans ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩ hdom
        have hdom_v : v.1.Dominates w.1 :=
          hdom_trans ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ hdom
        have huw : u = w := Subtype.ext (hantichain u.1 u.2 w.1 w.2 hdom_u)
        have hvw : v = w := Subtype.ext (hantichain v.1 v.2 w.1 w.2 hdom_v)
        exact h.1 (huw.trans hvw.symm)
      · rcases h.2 w hdom with hwu | hwv
        · subst hwu
          have heq' := hbdry_eq (hq_ge w v 1 zero_le_one) ⟨le_rfl, le_rfl, le_rfl⟩
            (hq_zero_coord h.1 1) (Or.inl rfl) (hq1.symm ▸ heq)
          have hvle : v.1.Dominates w.1 := by
            rw [hq1] at heq'
            rw [← heq']
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
          exact h.1 (Subtype.ext (hantichain v.1 v.2 w.1 w.2 hvle)).symm
        · subst hwv
          have h1v : qpt w u 1 = u.1.join w.1 := by
            ext <;> simp [qpt, Octant3D.join, max_comm]
          have heq' := hbdry_eq (hq_ge w u 1 zero_le_one) ⟨le_rfl, le_rfl, le_rfl⟩
            (hq_zero_coord h.1.symm 1) (Or.inl rfl) (h1v.symm ▸ heq)
          have hule : u.1.Dominates w.1 := by
            rw [h1v] at heq'
            rw [← heq']
            exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          exact h.1 (Subtype.ext (hantichain u.1 u.2 w.1 w.2 hule))
    · rcases hproj_dom heq with hdom | hdom
      · have huw : u = w :=
          Subtype.ext (hantichain u.1 u.2 w.1 w.2 (hdom_trans (hq_ge u v t (le_of_lt ht0)) hdom))
        subst huw
        have hqeq := hbdry_eq (hq_ge u v t (le_of_lt ht0)) ⟨le_rfl, le_rfl, le_rfl⟩
          (hq_zero_coord h.1 t) (Or.inl rfl) heq
        have hvle : v.1.Dominates u.1 := by
          have ha := congrArg Octant3D.a hqeq
          have hb := congrArg Octant3D.b hqeq
          have hc := congrArg Octant3D.c hqeq
          dsimp only [qpt] at ha hb hc
          refine ⟨?_, ?_, ?_⟩
          · have : max u.1.a v.1.a = u.1.a := by nlinarith
            exact max_eq_left_iff.mp this
          · have : max u.1.b v.1.b = u.1.b := by nlinarith
            exact max_eq_left_iff.mp this
          · have : max u.1.c v.1.c = u.1.c := by nlinarith
            exact max_eq_left_iff.mp this
        exact h.1 (Subtype.ext (hantichain v.1 v.2 u.1 u.2 hvle)).symm
      · have hwu : w = u := hq_only_u h (le_of_lt ht0) htlt w hdom
        subst hwu
        have hqeq := hbdry_eq (hq_ge w v t (le_of_lt ht0)) ⟨le_rfl, le_rfl, le_rfl⟩
          (hq_zero_coord h.1 t) (Or.inl rfl) heq
        have hvle : v.1.Dominates w.1 := by
          have ha := congrArg Octant3D.a hqeq
          have hb := congrArg Octant3D.b hqeq
          have hc := congrArg Octant3D.c hqeq
          dsimp only [qpt] at ha hb hc
          refine ⟨?_, ?_, ?_⟩
          · exact max_eq_left_iff.mp (by nlinarith)
          · exact max_eq_left_iff.mp (by nlinarith)
          · exact max_eq_left_iff.mp (by nlinarith)
        exact h.1 (Subtype.ext (hantichain v.1 v.2 w.1 w.2 hvle)).symm
  · -- (4) hmid_disj: m h = m h' → s(u, v) = s(u', v')
    intro u v u' v' h h' heq
    have heq' : proj3 (u.1.join v.1).a (u.1.join v.1).b (u.1.join v.1).c =
        proj3 (u'.1.join v'.1).a (u'.1.join v'.1).b (u'.1.join v'.1).c := heq
    rcases hproj_dom heq' with hdom | hdom
    · have hu : u = u' ∨ u = v' :=
        h'.2 u (hdom_trans ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩ hdom)
      have hv : v = u' ∨ v = v' :=
        h'.2 v (hdom_trans ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ hdom)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (h.1 rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h.1 rfl).elim
    · have hu' : u' = u ∨ u' = v :=
        h.2 u' (hdom_trans ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩ hdom)
      have hv' : v' = u ∨ v' = v :=
        h.2 v' (hdom_trans ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ hdom)
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (h'.1 rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h'.1 rfl).elim
  · -- (5) hhalf_mid: no open half-segment meets any bend `m h'`
    intro u v u' v' h h' t ht0 ht1 heq
    rw [hproj_q] at heq
    have heq' : proj3 (qpt u v t).a (qpt u v t).b (qpt u v t).c =
        proj3 (u'.1.join v'.1).a (u'.1.join v'.1).b (u'.1.join v'.1).c := heq
    rcases hproj_dom heq' with hdom | hdom
    · have hu : u = u' ∨ u = v' :=
        h'.2 u (hdom_trans (hq_ge u v t (le_of_lt ht0)) hdom)
      rcases hu with rfl | rfl
      · have hq1 : qpt u v' 1 = u.1.join v'.1 := by ext <;> simp [qpt, Octant3D.join]
        have hqeq := hbdry_eq (hq_ge u v t (le_of_lt ht0)) (hq_ge u v' 1 zero_le_one)
          (hq_zero_coord h.1 t) (hq_zero_coord h'.1 1) (hq1.symm ▸ heq)
        rw [hq1] at hqeq
        have hv'q : v'.1.Dominates (qpt u v t) := by
          rw [hqeq]; exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
        exact h'.1 (hq_only_u h (le_of_lt ht0) ht1 v' hv'q).symm
      · have hq1 : qpt u u' 1 = u'.1.join u.1 := by ext <;> simp [qpt, Octant3D.join, max_comm]
        have hqeq := hbdry_eq (hq_ge u v t (le_of_lt ht0)) (hq_ge u u' 1 zero_le_one)
          (hq_zero_coord h.1 t) (hq_zero_coord h'.1.symm 1) (hq1.symm ▸ heq)
        rw [hq1] at hqeq
        have hu'q : u'.1.Dominates (qpt u v t) := by
          rw [hqeq]; exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
        exact h'.1 (hq_only_u h (le_of_lt ht0) ht1 u' hu'q)
    · have hu' : u' = u :=
        hq_only_u h (le_of_lt ht0) ht1 u'
          (hdom_trans ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩ hdom)
      have hv' : v' = u :=
        hq_only_u h (le_of_lt ht0) ht1 v'
          (hdom_trans ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ hdom)
      exact h'.1 (hu'.trans hv'.symm)
  · -- (6) hhalf_half: open half-segments are pairwise disjoint
    intro u v u' v' h h' s t hs0 hs1 ht0 ht1 heq
    rw [hproj_q, hproj_q] at heq
    have hu_eq : u = u' := by
      rcases hproj_dom heq with hdom | hdom
      · exact hq_only_u h' (le_of_lt ht0) ht1 u (hdom_trans (hq_ge u v s (le_of_lt hs0)) hdom)
      · exact (hq_only_u h (le_of_lt hs0) hs1 u'
          (hdom_trans (hq_ge u' v' t (le_of_lt ht0)) hdom)).symm
    subst hu_eq
    have hqeq : qpt u v s = qpt u v' t :=
      hbdry_eq (hq_ge u v s (le_of_lt hs0)) (hq_ge u v' t (le_of_lt ht0))
        (hq_zero_coord h.1 s) (hq_zero_coord h'.1 t) heq
    have ha := congrArg Octant3D.a hqeq
    have hb := congrArg Octant3D.b hqeq
    have hc := congrArg Octant3D.c hqeq
    dsimp only [qpt] at ha hb hc
    have hdir : ∀ x y z : ℝ, (1 - s) * x + s * max x y = (1 - t) * x + t * max x z →
        s * (max x y - x) = t * (max x z - x) := fun _ _ _ h' ↦ by linarith
    have hsa := hdir u.1.a v.1.a v'.1.a ha
    have hsb := hdir u.1.b v.1.b v'.1.b hb
    have hsc := hdir u.1.c v.1.c v'.1.c hc
    have hv_eq : v = v' := by
      rcases le_total s t with hst | hts
      · -- `s ≤ t` implies `u.join v' ≤ u.join v`? No: `s * Δ₁ = t * Δ₂` with `s ≤ t` ⇒ `Δ₂ ≤ Δ₁`!
        have hdom_j : (u.1.join v'.1).Dominates (u.1.join v.1) := by
          dsimp only [Octant3D.join]
          refine ⟨?_, ?_, ?_⟩
          · have h0 : 0 ≤ max u.1.a v'.1.a - u.1.a := sub_nonneg.mpr (le_max_left _ _)
            nlinarith
          · have h0 : 0 ≤ max u.1.b v'.1.b - u.1.b := sub_nonneg.mpr (le_max_left _ _)
            nlinarith
          · have h0 : 0 ≤ max u.1.c v'.1.c - u.1.c := sub_nonneg.mpr (le_max_left _ _)
            nlinarith
        have hv'_dom : v'.1.Dominates (u.1.join v.1) :=
          hdom_trans ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ hdom_j
        rcases h.2 v' hv'_dom with heq' | heq'
        · exact (h'.1 heq'.symm).elim
        · exact heq'.symm
      · have hdom_j : (u.1.join v.1).Dominates (u.1.join v'.1) := by
          dsimp only [Octant3D.join]
          refine ⟨?_, ?_, ?_⟩
          · have h0 : 0 ≤ max u.1.a v.1.a - u.1.a := sub_nonneg.mpr (le_max_left _ _)
            nlinarith
          · have h0 : 0 ≤ max u.1.b v.1.b - u.1.b := sub_nonneg.mpr (le_max_left _ _)
            nlinarith
          · have h0 : 0 ≤ max u.1.c v.1.c - u.1.c := sub_nonneg.mpr (le_max_left _ _)
            nlinarith
        have hv_dom : v.1.Dominates (u.1.join v'.1) :=
          hdom_trans ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩ hdom_j
        rcases h'.2 v hv_dom with heq' | heq'
        · exact (h.1 heq'.symm).elim
        · exact heq'
    subst hv_eq
    refine ⟨rfl, rfl, ?_⟩
    have hne_join : u.1.a < v.1.a ∨ u.1.b < v.1.b ∨ u.1.c < v.1.c := by
      by_contra hnot
      push Not at hnot
      exact h.1 (Subtype.ext (hantichain v.1 v.2 u.1 u.2 hnot)).symm
    rcases hne_join with hlt | hlt | hlt
    · have hpos : 0 < max u.1.a v.1.a - u.1.a := by rw [max_eq_right (le_of_lt hlt)]; linarith
      nlinarith
    · have hpos : 0 < max u.1.b v.1.b - u.1.b := by rw [max_eq_right (le_of_lt hlt)]; linarith
      nlinarith
    · have hpos : 0 < max u.1.c v.1.c - u.1.c := by rw [max_eq_right (le_of_lt hlt)]; linarith
      nlinarith

/-- On a finite antichain `𝒪'` of 3D octants with pairwise distinct `a`-coordinates, every
hyperedge of size at least `2` contains a size-2 hyperedge (an edge of `octantDelaunayGraph 𝒪'`). -/
private lemma exists_octantDelaunay_edge_of_distinct_a (𝒪' : Finset Octant3D)
    (hdist_a : ∀ O₁ ∈ 𝒪', ∀ O₂ ∈ 𝒪', O₁.a = O₂.a → O₁ = O₂)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hnt : (incidenceSet 𝒪' Octant3D.toSet p).Nontrivial) :
    ∃ u v : { O : Octant3D // O ∈ 𝒪' },
      p ∈ u.1.toSet ∧ p ∈ v.1.toSet ∧ (octantDelaunayGraph 𝒪').Adj u v := by
  classical
  let cov (q : EuclideanSpace ℝ (Fin 3)) : Finset Octant3D := 𝒪'.filter (fun O ↦ q ∈ O.toSet)
  let le3 (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) : Prop :=
    q₁ 0 ≤ q₂ 0 ∧ q₁ 1 ≤ q₂ 1 ∧ q₁ 2 ≤ q₂ 2
  have hcov_mono : ∀ {q₁ q₂}, le3 q₁ q₂ → cov q₁ ⊆ cov q₂ := by
    intro q₁ q₂ hle O hO
    rcases Finset.mem_filter.mp hO with ⟨hO_mem, hO0, hO1, hO2⟩
    exact Finset.mem_filter.mpr ⟨hO_mem, le_trans hO0 hle.1, le_trans hO1 hle.2.1,
      le_trans hO2 hle.2.2⟩
  -- Nonempty set of cardinalities `≥ 2` achieved by `cov q` for `q ≤ p`.
  have hex_card : ∃ n : ℕ, 2 ≤ n ∧ ∃ q : EuclideanSpace ℝ (Fin 3), le3 q p ∧ (cov q).card = n := by
    refine ⟨(cov p).card, ?_, p, ⟨le_rfl, le_rfl, le_rfl⟩, rfl⟩
    rcases hnt with ⟨O₁, hO₁_inc, O₂, hO₂_inc, hne⟩
    rcases mem_incidenceSet_iff.mp hO₁_inc with ⟨hO₁, hp₁⟩
    rcases mem_incidenceSet_iff.mp hO₂_inc with ⟨hO₂, hp₂⟩
    have hsub : ({O₁, O₂} : Finset Octant3D) ⊆ cov p := by
      intro O hO
      simp only [Finset.mem_insert, Finset.mem_singleton] at hO
      rcases hO with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hO₁, hp₁⟩
      · exact Finset.mem_filter.mpr ⟨hO₂, hp₂⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  set n₀ := Nat.find hex_card
  obtain ⟨hn₀_ge2, q, hqp, hcard_q⟩ := Nat.find_spec hex_card
  have hn₀_eq2 : n₀ = 2 := by
    by_contra hne2
    have hn₀_ge3 : 3 ≤ n₀ := by omega
    have hcov_ne : (cov q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨Omax, hOmax_mem, hOmax_max⟩ := Finset.exists_max_image (cov q) Octant3D.a hcov_ne
    let S' := (cov q).erase Omax
    have hS'_card : S'.card = n₀ - 1 := by
      rw [Finset.card_erase_of_mem hOmax_mem, hcard_q]
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨O₂, hO₂_mem, hO₂_max⟩ := Finset.exists_max_image S' Octant3D.a hS'_ne
    have hO₂_ne : O₂ ≠ Omax := (Finset.mem_erase.mp hO₂_mem).1
    have hO₂_in : O₂ ∈ cov q := (Finset.mem_erase.mp hO₂_mem).2
    have hO₂_lt : O₂.a < Omax.a :=
      lt_of_le_of_ne (hOmax_max O₂ hO₂_in) fun heq ↦
        hO₂_ne (hdist_a O₂ (Finset.mem_filter.mp hO₂_in).1
          Omax (Finset.mem_filter.mp hOmax_mem).1 heq)
    let q' := pt3 O₂.a (q 1) (q 2)
    have hq'q : le3 q' q := by
      refine ⟨?_, by simp [q'], by simp [q']⟩
      have hOmax_q := (Finset.mem_filter.mp hOmax_mem).2
      simp only [q', pt3_zero]
      exact le_trans (le_of_lt hO₂_lt) hOmax_q.1
    have hq'p : le3 q' p :=
      ⟨le_trans hq'q.1 hqp.1, le_trans hq'q.2.1 hqp.2.1, le_trans hq'q.2.2 hqp.2.2⟩
    have hcov_q' : cov q' = S' := by
      ext O
      constructor
      · intro hO
        have hOq : O ∈ cov q := hcov_mono hq'q hO
        have hO_notmax : O ≠ Omax := by
          rintro rfl
          have h0 := (Finset.mem_filter.mp hO).2.1
          simp only [q', pt3_zero] at h0
          linarith
        exact Finset.mem_erase.mpr ⟨hO_notmax, hOq⟩
      · intro hO
        have hOq : O ∈ cov q := (Finset.mem_erase.mp hO).2
        rcases Finset.mem_filter.mp hOq with ⟨hO_mem, _, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨hO_mem, by simpa [q'] using hO₂_max O hO,
          by simpa [q'] using h1, by simpa [q'] using h2⟩
    have hlt_n₀ : n₀ - 1 < n₀ := by omega
    exact Nat.find_min hex_card hlt_n₀ ⟨by omega, q', hq'p, hcov_q' ▸ hS'_card⟩
  change (cov q).card = n₀ at hcard_q
  rw [hn₀_eq2] at hcard_q
  rcases Finset.card_eq_two.mp hcard_q with ⟨O₁, O₂, hne, hcov_eq⟩
  have hO₁_q : O₁ ∈ cov q := hcov_eq.symm ▸ Finset.mem_insert_self O₁ {O₂}
  have hO₂_q : O₂ ∈ cov q := hcov_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self O₂)
  have hO₁_p : O₁ ∈ cov p := hcov_mono hqp hO₁_q
  have hO₂_p : O₂ ∈ cov p := hcov_mono hqp hO₂_q
  refine ⟨⟨O₁, (Finset.mem_filter.mp hO₁_p).1⟩, ⟨O₂, (Finset.mem_filter.mp hO₂_p).1⟩,
    (Finset.mem_filter.mp hO₁_p).2, (Finset.mem_filter.mp hO₂_p).2,
    fun h ↦ hne (congrArg Subtype.val h), ?_⟩
  intro w hw
  have hw_q : w.1 ∈ cov q := by
    have h1 := (Finset.mem_filter.mp hO₁_q).2
    have h2 := (Finset.mem_filter.mp hO₂_q).2
    exact Finset.mem_filter.mpr ⟨w.2,
      le_trans hw.1 (max_le h1.1 h2.1),
      le_trans hw.2.1 (max_le h1.2.1 h2.2.1),
      le_trans hw.2.2 (max_le h1.2.2 h2.2.2)⟩
  rw [hcov_eq, Finset.mem_insert, Finset.mem_singleton] at hw_q
  rcases hw_q with h1 | h2
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext h2)

/-- Proper 4-coloring on a finite antichain `𝒪'` of 3D octants via infinitesimal `a`-perturbation
and `PaperLib`'s Four Color Theorem on `octantDelaunayGraph`. -/
private lemma octants_antichain_proper_four_coloring (𝒪' : Finset Octant3D)
    (hantichain : ∀ O₁ ∈ 𝒪', ∀ O₂ ∈ 𝒪', O₁.Dominates O₂ → O₁ = O₂) :
    ∃ col : { O : Octant3D // O ∈ 𝒪' } → Fin 4,
      ∀ (p : EuclideanSpace ℝ (Fin 3)) (O₁ : { O : Octant3D // O ∈ 𝒪' })
        (O₂ : { O : Octant3D // O ∈ 𝒪' }),
        O₁ ≠ O₂ → p ∈ O₁.1.toSet → p ∈ O₂.1.toSet →
        ∃ u₁ u₂ : { O : Octant3D // O ∈ 𝒪' },
          p ∈ u₁.1.toSet ∧ p ∈ u₂.1.toSet ∧ col u₁ ≠ col u₂ := by
  classical
  let gaps : Finset ℝ :=
    ((𝒪' ×ˢ 𝒪').filter (fun p ↦ p.1.a < p.2.a)).image (fun p ↦ p.2.a - p.1.a)
  let δ : ℝ :=
    if h : gaps.Nonempty then min 1 (gaps.min' h) / 2 else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · have hmin_pos : 0 < gaps.min' h := by
        rcases Finset.mem_image.mp (Finset.min'_mem gaps h) with ⟨⟨O₁, O₂⟩, hmem, heq⟩
        have hlt := (Finset.mem_filter.mp hmem).2
        linarith
      positivity
    · positivity
  have hδ_gap : ∀ O₁ ∈ 𝒪', ∀ O₂ ∈ 𝒪', O₁.a < O₂.a → 2 * δ ≤ O₂.a - O₁.a := by
    intro O₁ hO₁ O₂ hO₂ hlt
    have hmem : O₂.a - O₁.a ∈ gaps :=
      Finset.mem_image.mpr ⟨(O₁, O₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hO₁, hO₂⟩, hlt⟩, rfl⟩
    have hne : gaps.Nonempty := ⟨_, hmem⟩
    have hmin_le : gaps.min' hne ≤ O₂.a - O₁.a := Finset.min'_le gaps _ hmem
    dsimp only [δ]
    simp only [hne, ↓reduceDIte]
    have := min_le_right (1 : ℝ) (gaps.min' hne)
    linarith
  let e : { O : Octant3D // O ∈ 𝒪' } ≃ Fin 𝒪'.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe 𝒪'))
  let den : ℝ := ((𝒪'.card + 1 : ℕ) : ℝ)
  have hden_pos : 0 < den := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hden_ne : den ≠ 0 := ne_of_gt hden_pos
  let pert (u : { O : Octant3D // O ∈ 𝒪' }) : Octant3D :=
    ⟨u.1.a + ((e u).val : ℝ) / den * δ, u.1.b, u.1.c⟩
  have hshift_nonneg : ∀ u, 0 ≤ ((e u).val : ℝ) / den * δ := fun u ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)) (le_of_lt hδ_pos)
  have hshift_lt : ∀ u, ((e u).val : ℝ) / den * δ < δ := by
    intro u
    have hlt_n : ((e u).val : ℝ) < den := Nat.cast_lt.mpr (Nat.lt_succ_of_lt (e u).isLt)
    have hdiv : ((e u).val : ℝ) / den < 1 := (div_lt_one hden_pos).mpr hlt_n
    nlinarith
  have hpert_a_lt : ∀ u v, u.1.a < v.1.a → (pert u).a < (pert v).a := by
    intro u v hlt
    have hgap := hδ_gap u.1 u.2 v.1 v.2 hlt
    dsimp only [pert]
    linarith [hshift_lt u, hshift_nonneg v]
  have hpert_a_inj : ∀ u v, (pert u).a = (pert v).a → u = v := by
    intro u v heq
    have ha : u.1.a = v.1.a := by
      rcases lt_trichotomy u.1.a v.1.a with hlt | hEq | hgt
      · exact (ne_of_lt (hpert_a_lt u v hlt) heq).elim
      · exact hEq
      · exact (ne_of_gt (hpert_a_lt v u hgt) heq).elim
    dsimp only [pert] at heq
    rw [ha] at heq
    have hval_real : ((e u).val : ℝ) = ((e v).val : ℝ) := by
      have h1 : ((e u).val : ℝ) / den * δ = ((e v).val : ℝ) / den * δ := by linarith
      have h2 := mul_right_cancel₀ (ne_of_gt hδ_pos) h1
      exact (div_left_inj₀ hden_ne).mp h2
    exact e.injective (Fin.ext (Nat.cast_injective hval_real))
  have hpert_inj : Function.Injective pert := fun u v h ↦ hpert_a_inj u v (congrArg Octant3D.a h)
  let 𝒪tilde : Finset Octant3D := Finset.univ.image pert
  have htilde_antichain : ∀ O₁ ∈ 𝒪tilde, ∀ O₂ ∈ 𝒪tilde, O₁.Dominates O₂ → O₁ = O₂ := by
    intro O₁ hO₁ O₂ hO₂ hdom
    rcases Finset.mem_image.mp hO₁ with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v, -, rfl⟩
    have ha_le : u.1.a ≤ v.1.a := by
      by_contra hgt
      have := hpert_a_lt v u (lt_of_not_ge hgt)
      linarith [hdom.1]
    have hdom' : u.1.Dominates v.1 := ⟨ha_le, hdom.2.1, hdom.2.2⟩
    have huv : u = v := Subtype.ext (hantichain u.1 u.2 v.1 v.2 hdom')
    rw [huv]
  have htilde_dist_a : ∀ O₁ ∈ 𝒪tilde, ∀ O₂ ∈ 𝒪tilde, O₁.a = O₂.a → O₁ = O₂ := by
    intro O₁ hO₁ O₂ hO₂ ha
    rcases Finset.mem_image.mp hO₁ with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v, -, rfl⟩
    rw [hpert_a_inj u v ha]
  have hplanar := octantDelaunayGraph_isTopologicallyPlanar 𝒪tilde htilde_antichain
  obtain ⟨c⟩ := hplanar.colorable_four
  let col (u : { O : Octant3D // O ∈ 𝒪' }) : Fin 4 :=
    c ⟨pert u, Finset.mem_image_of_mem pert (Finset.mem_univ u)⟩
  refine ⟨col, fun p O₁ O₂ hne hp₁ hp₂ ↦ ?_⟩
  let S : Finset { O : Octant3D // O ∈ 𝒪' } := Finset.univ.filter (fun u ↦ p ∈ u.1.toSet)
  have hS_ne : S.Nonempty := ⟨O₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩⟩
  obtain ⟨u_x, hu_x_mem, hu_x_max⟩ := Finset.exists_max_image S (fun u ↦ u.1.a) hS_ne
  obtain ⟨u_y, hu_y_mem, hu_y_max⟩ := Finset.exists_max_image S (fun u ↦ u.1.b) hS_ne
  obtain ⟨u_z, hu_z_mem, hu_z_max⟩ := Finset.exists_max_image S (fun u ↦ u.1.c) hS_ne
  let ptilde := pt3 (u_x.1.a + δ) u_y.1.b u_z.1.c
  have htilde_mem_iff : ∀ u : { O : Octant3D // O ∈ 𝒪' }, ptilde ∈ (pert u).toSet ↔ u ∈ S := by
    intro u
    constructor
    · intro hmem
      simp only [ptilde, pert, Octant3D.mem_toSet_iff, pt3_zero, pt3_one, pt3_two] at hmem
      have ha_le : u.1.a ≤ u_x.1.a := by
        by_contra hgt
        have hgap := hδ_gap u_x.1 u_x.2 u.1 u.2 (lt_of_not_ge hgt)
        linarith [hmem.1, hshift_nonneg u]
      have hux_p := (Finset.mem_filter.mp hu_x_mem).2
      have huy_p := (Finset.mem_filter.mp hu_y_mem).2
      have huz_p := (Finset.mem_filter.mp hu_z_mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans ha_le hux_p.1, le_trans hmem.2.1 huy_p.2.1, le_trans hmem.2.2 huz_p.2.2⟩
    · intro huS
      simp only [ptilde, pert, Octant3D.mem_toSet_iff, pt3_zero, pt3_one, pt3_two]
      exact ⟨by linarith [hu_x_max u huS, hshift_lt u], hu_y_max u huS, hu_z_max u huS⟩
  have hnt_tilde : (incidenceSet 𝒪tilde Octant3D.toSet ptilde).Nontrivial := by
    refine ⟨pert O₁, mem_incidenceSet_iff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (htilde_mem_iff O₁).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩)⟩,
      pert O₂, mem_incidenceSet_iff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (htilde_mem_iff O₂).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩)⟩,
      hpert_inj.ne hne⟩
  obtain ⟨w₁, w₂, hw₁p, hw₂p, hadj⟩ :=
    exists_octantDelaunay_edge_of_distinct_a 𝒪tilde htilde_dist_a hnt_tilde
  rcases Finset.mem_image.mp w₁.2 with ⟨u₁, -, hu₁_eq⟩
  rcases Finset.mem_image.mp w₂.2 with ⟨u₂, -, hu₂_eq⟩
  have hu₁S : u₁ ∈ S := (htilde_mem_iff u₁).mp (hu₁_eq ▸ hw₁p)
  have hu₂S : u₂ ∈ S := (htilde_mem_iff u₂).mp (hu₂_eq ▸ hw₂p)
  refine ⟨u₁, u₂, (Finset.mem_filter.mp hu₁S).2, (Finset.mem_filter.mp hu₂S).2, ?_⟩
  have h1 : col u₁ = c w₁ := congrArg c (Subtype.ext hu₁_eq)
  have h2 : col u₂ = c w₂ := congrArg c (Subtype.ext hu₂_eq)
  rw [h1, h2]
  exact c.valid hadj

/-- **Lemma 6 (`\label{lem:octant}`, `main.tex:335-337`)**: every finite set `𝒪` of 3D octants
containing $(+\infty, +\infty, +\infty)$ admits a proper 4-coloring of $H(\mathcal{O})$. -/
theorem octants_proper_four_coloring (𝒪 : Finset Octant3D) :
    ∃ φ : Octant3D → Fin 4, (inducedHypergraph 𝒪 Octant3D.toSet).IsProperColoring φ := by
  classical
  -- Step 1: Extract the non-dominated antichain `𝒪'`.
  let 𝒪' := 𝒪.filter (fun O ↦ ∀ O' ∈ 𝒪, O'.Dominates O → O' = O)
  have h𝒪'_sub : 𝒪' ⊆ 𝒪 := Finset.filter_subset _ 𝒪
  have hantichain : ∀ O₁ ∈ 𝒪', ∀ O₂ ∈ 𝒪', O₁.Dominates O₂ → O₁ = O₂ := by
    intro O₁ hO₁ O₂ hO₂ hdom
    exact (Finset.mem_filter.mp hO₂).2 O₁ (h𝒪'_sub hO₁) hdom
  have hexists_dom : ∀ O ∈ 𝒪, ∃ O' ∈ 𝒪', O'.Dominates O := by
    intro O hO
    let doms := 𝒪.filter (fun O' ↦ O'.Dominates O)
    have hdoms : doms.Nonempty := ⟨O, Finset.mem_filter.mpr ⟨hO, le_rfl, le_rfl, le_rfl⟩⟩
    obtain ⟨O', hO'_mem, hO'_min⟩ :=
      Finset.exists_min_image doms (fun X : Octant3D ↦ X.a + X.b + X.c) hdoms
    rcases Finset.mem_filter.mp hO'_mem with ⟨hO'_in, hO'_dom⟩
    refine ⟨O', Finset.mem_filter.mpr ⟨hO'_in, fun O'' hO'' hdom'' ↦ ?_⟩, hO'_dom⟩
    have hO''_dom : O''.Dominates O :=
      ⟨le_trans hdom''.1 hO'_dom.1, le_trans hdom''.2.1 hO'_dom.2.1,
        le_trans hdom''.2.2 hO'_dom.2.2⟩
    have hsum_le : O'.a + O'.b + O'.c ≤ O''.a + O''.b + O''.c :=
      hO'_min O'' (Finset.mem_filter.mpr ⟨hO'', hO''_dom⟩)
    exact Octant3D.ext (by linarith [hdom''.1, hdom''.2.1, hdom''.2.2])
      (by linarith [hdom''.1, hdom''.2.1, hdom''.2.2])
      (by linarith [hdom''.1, hdom''.2.1, hdom''.2.2])
  -- Step 2: 4-color `𝒪'` and extend to dominated octants `𝒪 \ 𝒪'`.
  obtain ⟨colPrime, hcolPrime⟩ := octants_antichain_proper_four_coloring 𝒪' hantichain
  let φ : Octant3D → Fin 4 := fun O ↦
    if hO' : O ∈ 𝒪' then
      colPrime ⟨O, hO'⟩
    else if hO : O ∈ 𝒪 then
      let d := (hexists_dom O hO).choose
      let hd := (hexists_dom O hO).choose_spec.1
      colPrime ⟨d, hd⟩ + 1
    else 0
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff 𝒪 Octant3D.toSet φ).mpr ?_⟩
  intro p O₁ hO₁ O₂ hO₂ hne hp₁ hp₂
  by_cases h1' : O₁ ∈ 𝒪'
  · by_cases h2' : O₂ ∈ 𝒪'
    · obtain ⟨u₁, u₂, hu₁p, hu₂p, hcol_ne⟩ :=
        hcolPrime p ⟨O₁, h1'⟩ ⟨O₂, h2'⟩ (fun h ↦ hne (congrArg Subtype.val h)) hp₁ hp₂
      refine ⟨u₁.1, h𝒪'_sub u₁.2, u₂.1, h𝒪'_sub u₂.2, hu₁p, hu₂p, ?_⟩
      have hφ1 : φ u₁.1 = colPrime u₁ := by dsimp only [φ]; simp only [u₁.2, ↓reduceDIte]
      have hφ2 : φ u₂.1 = colPrime u₂ := by dsimp only [φ]; simp only [u₂.2, ↓reduceDIte]
      rw [hφ1, hφ2]
      exact hcol_ne
    · let d := (hexists_dom O₂ hO₂).choose
      have hd_mem : d ∈ 𝒪' := (hexists_dom O₂ hO₂).choose_spec.1
      have hd_dom : d.Dominates O₂ := (hexists_dom O₂ hO₂).choose_spec.2
      refine ⟨O₂, hO₂, d, h𝒪'_sub hd_mem, hp₂, Octant3D.dominates_iff_subset.mp hd_dom hp₂, ?_⟩
      have hφ2 : φ O₂ = colPrime ⟨d, hd_mem⟩ + 1 := by
        dsimp only [φ]; simp only [h2', hO₂, ↓reduceDIte]; rfl
      have hφd : φ d = colPrime ⟨d, hd_mem⟩ := by
        dsimp only [φ]; simp only [hd_mem, ↓reduceDIte]
      rw [hφ2, hφd]
      intro h; exact absurd (sub_eq_zero.mpr h) (by simp)
  · let d := (hexists_dom O₁ hO₁).choose
    have hd_mem : d ∈ 𝒪' := (hexists_dom O₁ hO₁).choose_spec.1
    have hd_dom : d.Dominates O₁ := (hexists_dom O₁ hO₁).choose_spec.2
    refine ⟨O₁, hO₁, d, h𝒪'_sub hd_mem, hp₁, Octant3D.dominates_iff_subset.mp hd_dom hp₁, ?_⟩
    have hφ1 : φ O₁ = colPrime ⟨d, hd_mem⟩ + 1 := by
      dsimp only [φ]; simp only [h1', hO₁, ↓reduceDIte]; rfl
    have hφd : φ d = colPrime ⟨d, hd_mem⟩ := by
      dsimp only [φ]; simp only [hd_mem, ↓reduceDIte]
    rw [hφ1, hφd]
    intro h; exact absurd (sub_eq_zero.mpr h) (by simp)

/-- Upper bound for 3D octants (`main.tex:357, 361`): octants admit an extraction number of `4`. -/
theorem hasExtractionNumber_octants : HasExtractionNumber Octant3D.toSet 4 := by
  simpa using hasExtractionNumber_of_proper_coloring (κ := 4) (by decide)
    octants_proper_four_coloring

/-! ### Explicit 4-octant / 6-point coplanar tight lower bound (`main.tex:362-371`) -/

/-- The 4 octants demonstrating tightness of extraction number `4` (`main.tex:362-371`). -/
def tightOctant : Fin 4 → Octant3D
  | 0 => ⟨3, 0, 0⟩
  | 1 => ⟨0, 3, 0⟩
  | 2 => ⟨0, 0, 3⟩
  | 3 => ⟨2, 2, 2⟩

/-- The 6 coplanar points on $x + y + z = 7$ where each pair of `tightOctant` shares a unique
point (`main.tex:363, 370`). -/
def tightOctantPoint : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => pt3 3 3 1
  | 1 => pt3 3 1 3
  | 2 => pt3 1 3 3
  | 3 => pt3 3 2 2
  | 4 => pt3 2 3 2
  | 5 => pt3 2 2 3

private lemma tightOctant_injective : Function.Injective tightOctant := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    simp only [tightOctant, Octant3D.ext_iff] at h
    norm_num at h)

/-- **Tight 4-octant / 6-point coplanar instance (`main.tex:362-371`)**: all 6 points lie on the
plane $x + y + z = 7$, each point lies in exactly 2 of the 4 octants, and every cover keeps at
least 3 of the 4 octants, so at most $1/4$ of the total weight can be extracted. -/
theorem exists_octants_tight_instance :
    ∃ (𝒪 : Finset Octant3D) (T : Finset (EuclideanSpace ℝ (Fin 3))),
      𝒪.card = 4 ∧ (∀ p ∈ T, p 0 + p 1 + p 2 = 7) ∧
      CoveredAtLeastTwice 𝒪 Octant3D.toSet (T : Set _) ∧
      ∀ sol ⊆ 𝒪, Covers sol Octant3D.toSet (T : Set _) →
        weightSum (fun _ ↦ (1 : ℝ)) 𝒪 - weightSum (fun _ ↦ (1 : ℝ)) sol ≤
          weightSum (fun _ ↦ (1 : ℝ)) 𝒪 / 4 := by
  classical
  let 𝒪 : Finset Octant3D := Finset.univ.image tightOctant
  let T : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image tightOctantPoint
  have hcard : 𝒪.card = 4 := by
    rw [Finset.card_image_of_injective _ tightOctant_injective]
    simp
  refine ⟨𝒪, T, hcard, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
    fin_cases k <;> norm_num [tightOctantPoint]
  · rw [coveredAtLeastTwice_iff]
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨k, -, rfl⟩
    fin_cases k
    · exact ⟨tightOctant 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant_injective.ne (by decide), by norm_num [tightOctant, tightOctantPoint],
        by norm_num [tightOctant, tightOctantPoint]⟩
    · exact ⟨tightOctant 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant_injective.ne (by decide), by norm_num [tightOctant, tightOctantPoint],
        by norm_num [tightOctant, tightOctantPoint]⟩
    · exact ⟨tightOctant 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant_injective.ne (by decide), by norm_num [tightOctant, tightOctantPoint],
        by norm_num [tightOctant, tightOctantPoint]⟩
    · exact ⟨tightOctant 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant 3, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant_injective.ne (by decide), by norm_num [tightOctant, tightOctantPoint],
        by norm_num [tightOctant, tightOctantPoint]⟩
    · exact ⟨tightOctant 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant 3, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant_injective.ne (by decide), by norm_num [tightOctant, tightOctantPoint],
        by norm_num [tightOctant, tightOctantPoint]⟩
    · exact ⟨tightOctant 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant 3, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        tightOctant_injective.ne (by decide), by norm_num [tightOctant, tightOctantPoint],
        by norm_num [tightOctant, tightOctantPoint]⟩
  · intro sol hsub hcov
    have hcov' := covers_iff.mp hcov
    -- Any two distinct indices `i ≠ j` cannot both be missing from `sol`.
    have hnot_two_missing : ∀ i j : Fin 4, i ≠ j →
        tightOctant i ∉ sol → tightOctant j ∉ sol → False := by
      intro i j hne hi hj
      have hcheck : ∀ (k : Fin 6) (a b : Fin 4),
          (∀ m : Fin 4, tightOctantPoint k ∈ (tightOctant m).toSet → m = a ∨ m = b) →
          tightOctant a ∉ sol → tightOctant b ∉ sol → False := by
        intro k a b hunique ha hb
        rcases hcov' (tightOctantPoint k)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) with
          ⟨O, hO_sol, hO_mem⟩
        rcases Finset.mem_image.mp (hsub hO_sol) with ⟨m, -, rfl⟩
        rcases hunique m hO_mem with rfl | rfl
        · exact ha hO_sol
        · exact hb hO_sol
      have hpair : ∀ k : Fin 6, ∀ a b : Fin 4,
          (∀ m : Fin 4, tightOctantPoint k ∈ (tightOctant m).toSet → m = a ∨ m = b) →
          tightOctant a ∉ sol → tightOctant b ∉ sol → False := hcheck
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · exact hpair 0 0 1 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hi hj
      · exact hpair 1 0 2 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hi hj
      · exact hpair 3 0 3 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hi hj
      · exact hpair 0 0 1 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hj hi
      · exact hne rfl
      · exact hpair 2 1 2 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hi hj
      · exact hpair 4 1 3 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hi hj
      · exact hpair 1 0 2 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hj hi
      · exact hpair 2 1 2 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hj hi
      · exact hne rfl
      · exact hpair 5 2 3 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hi hj
      · exact hpair 3 0 3 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hj hi
      · exact hpair 4 1 3 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hj hi
      · exact hpair 5 2 3 (fun m hm ↦ by
          fin_cases m <;> first | (norm_num [tightOctant, tightOctantPoint] at hm; done) | simp)
          hj hi
      · exact hne rfl
    have hmiss_le : (𝒪 \ sol).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun O₁ h1 O₂ h2 ↦ ?_
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h1).1 with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h2).1 with ⟨j, -, rfl⟩
      by_contra hne
      exact hnot_two_missing i j (fun h ↦ hne (congrArg tightOctant h))
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).2
    have hsol_ge3 : 3 ≤ sol.card := by
      have hsd := Finset.card_sdiff_of_subset hsub
      omega
    rw [weightSum_ones, weightSum_ones, hcard]
    have h3 : (3 : ℝ) ≤ (sol.card : ℝ) := by exact_mod_cast hsol_ge3
    linarith

/-- No `α < 4` is an extraction number for 3D octants (`main.tex:357-371`). -/
theorem not_hasExtractionNumber_octants_of_lt_four {α : ℝ} (hα : α < 4) :
    ¬ HasExtractionNumber Octant3D.toSet α := by
  intro h
  rcases exists_octants_tight_instance with ⟨𝒪, T, hcard, -, htwice, hbound⟩
  rcases h.extract (w := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) htwice with ⟨sol, hsub, hcov, hextr⟩
  have hle := hbound sol hsub hcov
  have hW : weightSum (fun _ ↦ (1 : ℝ)) 𝒪 = 4 := by rw [weightSum_ones, hcard]; norm_num
  rw [hW] at hextr hle
  have hdiv : (4 : ℝ) / 4 < (4 : ℝ) / α := div_lt_div_of_pos_left (by norm_num) h.pos hα
  linarith

/-- **Theorem (Section 3.4, `main.tex:357-359`)**: 3D octants admit an extraction number of `4`,
no `α < 4` is an extraction number, and the minimum extraction number of 3D octants is `4`. -/
theorem extraction_theorem_octants :
    HasExtractionNumber Octant3D.toSet 4 ∧
      (∀ α < 4, ¬ HasExtractionNumber Octant3D.toSet α) ∧
      sInf { α : ℝ | HasExtractionNumber Octant3D.toSet α } = 4 :=
  ⟨hasExtractionNumber_octants,
    fun _ hα ↦ not_hasExtractionNumber_octants_of_lt_four hα,
    sInf_hasExtractionNumber_eq hasExtractionNumber_octants
      (fun _ hα ↦ not_hasExtractionNumber_octants_of_lt_four hα)⟩

/-! ### Witness for the single-plane projection proof note (`main.tex:352-355`) -/

private def sliceGapOctant : Fin 6 → Octant3D
  | 0 => ⟨0, 0, 10⟩
  | 1 => ⟨0, 10, 0⟩
  | 2 => ⟨-1, 10, 11⟩
  | 3 => ⟨-1, 11, 10⟩
  | 4 => ⟨1, -1, 10⟩
  | 5 => ⟨100, 100, -100⟩

private lemma sliceGapOctant_injective : Function.Injective sliceGapOctant := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    simp only [sliceGapOctant, Octant3D.ext_iff] at h
    norm_num at h)

/-- Concrete 6-octant dominance antichain showing that a proper 4-coloring of the single-plane
slice hypergraph $H(\mathcal{T}_c)$ on $x + y + z = c$ (for every $c > c_{\max} = 100$) need not
be a proper 4-coloring of the 3D octant hypergraph $H(\mathcal{O}')$ (`main.tex:352-355`):
the point $(0, 10, 10)$ lies solely in $\{O_0, O_1\}$ (both color `0`), whereas on every plane
$x + y + z = c$ with $c > 100$ every point in $O_0 \cap O_1$ also lies in $O_2 \cup O_3 \cup O_4$.
Proved under standard Lean axioms. -/
theorem exists_octant_antichain_slice_coloring_not_proper :
    ∃ (𝒪' : Finset Octant3D) (φ : Octant3D → Fin 4),
      𝒪'.card = 6 ∧
      (∀ O₁ ∈ 𝒪', ∀ O₂ ∈ 𝒪', O₁.Dominates O₂ → O₁ = O₂) ∧
      (∀ O ∈ 𝒪', O.a + O.b + O.c ≤ 100) ∧
      (∃ O ∈ 𝒪', O.a + O.b + O.c = 100) ∧
      (∀ c : ℝ, 100 < c →
        (inducedHypergraph 𝒪' (fun O ↦ octantSlice O c)).IsProperColoring φ) ∧
      ¬ (inducedHypergraph 𝒪' Octant3D.toSet).IsProperColoring φ := by
  classical
  let 𝒪' : Finset Octant3D := Finset.univ.image sliceGapOctant
  let colFin : Fin 6 → Fin 4
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 3
    | 5 => 1
  let φ : Octant3D → Fin 4 := fun O ↦
    if h : ∃ i : Fin 6, sliceGapOctant i = O then colFin h.choose else 0
  have hφ_eq : ∀ i : Fin 6, φ (sliceGapOctant i) = colFin i := by
    intro i
    have hex : ∃ j : Fin 6, sliceGapOctant j = sliceGapOctant i := ⟨i, rfl⟩
    have hch : hex.choose = i := sliceGapOctant_injective hex.choose_spec
    dsimp only [φ]
    simp only [hex, ↓reduceDIte, hch]
  have hmem : ∀ i : Fin 6, sliceGapOctant i ∈ 𝒪' :=
    fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨𝒪', φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ sliceGapOctant_injective]
    simp
  · intro O₁ hO₁ O₂ hO₂ hdom
    rcases Finset.mem_image.mp hO₁ with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨j, -, rfl⟩
    fin_cases i <;> fin_cases j <;> first | rfl | (
      exfalso
      simp only [sliceGapOctant, Octant3D.Dominates] at hdom
      norm_num at hdom)
  · intro O hO
    rcases Finset.mem_image.mp hO with ⟨i, -, rfl⟩
    fin_cases i <;> norm_num [sliceGapOctant]
  · exact ⟨sliceGapOctant 5, hmem 5, by norm_num [sliceGapOctant]⟩
  · intro c hc
    refine (isProperColoring_inducedHypergraph_iff 𝒪' (fun O ↦ octantSlice O c) φ).mpr ?_
    intro p O₁ hO₁ O₂ hO₂ hne hp₁ hp₂
    by_cases hcol : φ O₁ ≠ φ O₂
    · exact ⟨O₁, hO₁, O₂, hO₂, hp₁, hp₂, hcol⟩
    · push Not at hcol
      rcases Finset.mem_image.mp hO₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hO₂ with ⟨j, -, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg sliceGapOctant h)
      rw [hφ_eq, hφ_eq] at hcol
      have hp_sum : p 0 + p 1 + p 2 = c := hp₁.2
      have h01 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) := by
        fin_cases i <;> fin_cases j <;> simp [colFin] at hcol hij ⊢
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h0 : 0 ≤ p 0 := hp₁.1.1
        have h1 : 10 ≤ p 1 := hp₂.1.2.1
        have h2 : 10 ≤ p 2 := hp₁.1.2.2
        by_cases hx : 1 ≤ p 0
        · exact ⟨sliceGapOctant 0, hmem 0, sliceGapOctant 4, hmem 4, hp₁,
            ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
              by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
        · by_cases hy : 11 ≤ p 1
          · exact ⟨sliceGapOctant 0, hmem 0, sliceGapOctant 3, hmem 3, hp₁,
              ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
                by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
          · exact ⟨sliceGapOctant 0, hmem 0, sliceGapOctant 2, hmem 2, hp₁,
              ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
                by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
      · have h0 : 0 ≤ p 0 := hp₂.1.1
        have h1 : 10 ≤ p 1 := hp₁.1.2.1
        have h2 : 10 ≤ p 2 := hp₂.1.2.2
        by_cases hx : 1 ≤ p 0
        · exact ⟨sliceGapOctant 0, hmem 0, sliceGapOctant 4, hmem 4, hp₂,
            ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
              by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
        · by_cases hy : 11 ≤ p 1
          · exact ⟨sliceGapOctant 0, hmem 0, sliceGapOctant 3, hmem 3, hp₂,
              ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
                by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
          · exact ⟨sliceGapOctant 0, hmem 0, sliceGapOctant 2, hmem 2, hp₂,
              ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
                by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
      · have h0 : 100 ≤ p 0 := hp₂.1.1
        have h1 : 100 ≤ p 1 := hp₂.1.2.1
        have h2 : 11 ≤ p 2 := hp₁.1.2.2
        exact ⟨sliceGapOctant 2, hmem 2, sliceGapOctant 0, hmem 0, hp₁,
          ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
            by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
      · have h0 : 100 ≤ p 0 := hp₁.1.1
        have h1 : 100 ≤ p 1 := hp₁.1.2.1
        have h2 : 11 ≤ p 2 := hp₂.1.2.2
        exact ⟨sliceGapOctant 2, hmem 2, sliceGapOctant 0, hmem 0, hp₂,
          ⟨⟨by simp only [sliceGapOctant]; linarith, by simp only [sliceGapOctant]; linarith,
            by simp only [sliceGapOctant]; linarith⟩, hp_sum⟩, by rw [hφ_eq, hφ_eq]; decide⟩
  · intro hprop
    have hprop' := (isProperColoring_inducedHypergraph_iff 𝒪' Octant3D.toSet φ).mp hprop
    have hp0 : pt3 0 10 10 ∈ (sliceGapOctant 0).toSet := by norm_num [sliceGapOctant]
    have hp1 : pt3 0 10 10 ∈ (sliceGapOctant 1).toSet := by norm_num [sliceGapOctant]
    obtain ⟨u, hu, v, hv, hup, hvp, hne_col⟩ :=
      hprop' (pt3 0 10 10) (sliceGapOctant 0) (hmem 0) (sliceGapOctant 1) (hmem 1)
        (sliceGapOctant_injective.ne (by decide)) hp0 hp1
    have hzero : ∀ O ∈ 𝒪', pt3 0 10 10 ∈ O.toSet → φ O = 0 := by
      intro O hO hpO
      rcases Finset.mem_image.mp hO with ⟨k, -, rfl⟩
      rw [hφ_eq]
      fin_cases k <;>
        first | (norm_num [sliceGapOctant] at hpO; done) | rfl
    exact hne_col ((hzero u hu hup).trans (hzero v hv hvp).symm)

end Papers.arxiv_2411_18655
