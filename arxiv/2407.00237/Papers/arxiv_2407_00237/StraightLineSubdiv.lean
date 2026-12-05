module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.Defs
public import Papers.arxiv_2407_00237.BadPairClosures

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Straight-Line Planar Drawings and Parallel-Edge Subdivision

This module proves that genuine straight-line planar drawings in `ℂ` are preserved under adding
parallel degree-2 subdivision vertices (`addParallelSubdiv`), subgraphs, and isomorphisms.
Consequently, subdividing weight-0 arcs of any planar mimicking template and applying
`extendWithDirs` both preserve `TerminalsOnCommonFace` (topological planarity of
`addCliqueAndApex`).

## Main definitions

* `Papers.arxiv_2407_00237.IsStraightLineDrawing`: straight-line `SimpleGraph.IsPlanarDrawing`
  in `ℂ` using `complexSegment`.
* `Papers.arxiv_2407_00237.TerminalsOnCommonFaceStraight`: existence of a straight-line planar
  drawing of `addCliqueAndApex G v₁ v₂ v₃`.

## Main results

* `Papers.arxiv_2407_00237.exists_straightLineDrawing_addParallelSubdiv`: adding a degree-2
  vertex parallel to any existing edge preserves straight-line planarity.
* `Papers.arxiv_2407_00237.terminalsOnCommonFaceStraight_addParallelSubdiv_list`: adding any
  finite list of parallel degree-2 vertices on existing edges of `addCliqueAndApex` preserves
  `TerminalsOnCommonFaceStraight` and hence `TerminalsOnCommonFace`.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section StraightLineSubdiv

variable {V : Type*}

/-- A straight-line planar drawing of `G` in `ℂ` with vertex positions `ν`. -/
@[expose] def IsStraightLineDrawing (G : SimpleGraph V) (ν : V → ℂ) : Prop :=
  G.IsPlanarDrawing ν (fun u v _ ↦ complexSegment (ν u) (ν v))

/-- Existence of a straight-line planar drawing of `addCliqueAndApex G v₁ v₂ v₃`. -/
@[expose] def TerminalsOnCommonFaceStraight (G : SimpleGraph V) (v₁ v₂ v₃ : V) : Prop :=
  ∃ ν : Option V → ℂ, IsStraightLineDrawing (addCliqueAndApex G v₁ v₂ v₃) ν

/-- Every straight-line drawing of `addCliqueAndApex` gives `TerminalsOnCommonFace`. -/
theorem TerminalsOnCommonFaceStraight.toTerminalsOnCommonFace {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} (h : TerminalsOnCommonFaceStraight G v₁ v₂ v₃) :
    TerminalsOnCommonFace G v₁ v₂ v₃ := by
  obtain ⟨ν, hν⟩ := h
  exact hν.isTopologicallyPlanar

/-- Monotonicity of straight-line drawings under subgraphs (`H ≤ G`). -/
theorem IsStraightLineDrawing.mono {H G : SimpleGraph V} {ν : V → ℂ} (hHG : H ≤ G)
    (hG : IsStraightLineDrawing G ν) : IsStraightLineDrawing H ν := by
  rw [IsStraightLineDrawing, SimpleGraph.isPlanarDrawing_iff] at hG ⊢
  obtain ⟨hinj, hedge_inj, hsymm, hv_disj, he_disj⟩ := hG
  exact ⟨hinj, fun _ _ h ↦ hedge_inj (hHG h), fun _ _ h ↦ hsymm (hHG h),
    fun _ _ h w ↦ hv_disj (hHG h) w,
    fun _ _ _ _ h1 h2 hne ↦ he_disj (hHG h1) (hHG h2) hne⟩

/-- Transporting a straight-line drawing along a graph isomorphism. -/
theorem IsStraightLineDrawing.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {ν : V → ℂ} (e : G ≃g H) (hG : IsStraightLineDrawing G ν) :
    IsStraightLineDrawing H (ν ∘ e.symm) := by
  rw [IsStraightLineDrawing, SimpleGraph.isPlanarDrawing_iff] at hG ⊢
  obtain ⟨hinj, hedge_inj, hsymm, hv_disj, he_disj⟩ := hG
  refine ⟨hinj.comp e.symm.injective, ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact hedge_inj (e.symm.map_rel_iff.mpr h)
  · intro u v h
    exact hsymm (e.symm.map_rel_iff.mpr h)
  · intro u v h w
    exact hv_disj (e.symm.map_rel_iff.mpr h) (e.symm w)
  · intro u v u' v' h1 h2 hne
    have hne' : s(e.symm u, e.symm v) ≠ s(e.symm u', e.symm v') := by
      intro hEq
      apply hne
      have := congrArg (Sym2.map e) hEq
      simpa using this
    exact he_disj (e.symm.map_rel_iff.mpr h1) (e.symm.map_rel_iff.mpr h2) hne'

/-- Decidable certificate `intStraightDrawingValid` on `addCliqueAndApexFin` implies
`TerminalsOnCommonFaceStraight`. -/
theorem terminalsOnCommonFaceStraight_of_intStraightDrawingValid {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₁ v₂ v₃ : Fin n) (px py : Fin (n + 1) → ℤ)
    (hvalid : intStraightDrawingValid (addCliqueAndApexFin G v₁ v₂ v₃) px py = true) :
    TerminalsOnCommonFaceStraight G v₁ v₂ v₃ := by
  have hdraw : IsStraightLineDrawing (addCliqueAndApexFin G v₁ v₂ v₃)
      (fun i ↦ ⟨(px i : ℝ), (py i : ℝ)⟩) :=
    isPlanarDrawing_of_intStraightDrawingValid hvalid
  let e : addCliqueAndApexFin G v₁ v₂ v₃ ≃g addCliqueAndApex G v₁ v₂ v₃ :=
    { toEquiv := (optionFinEquiv n).symm
      map_rel_iff' := fun {a b} ↦ by
        simp [addCliqueAndApexFin_adj] }
  exact ⟨_, hdraw.of_iso e⟩

/-- Affine similarity `z ↦ a * z + b` (`a ≠ 0`) preserves `IsStraightLineDrawing`. -/
private lemma isStraightLineDrawing_affine {G : SimpleGraph V} {ν : V → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hG : IsStraightLineDrawing G ν) : IsStraightLineDrawing G (fun x ↦ a * ν x + b) := by
  let f : ℂ → ℂ := fun z ↦ a * z + b
  have hf_inj : Function.Injective f := fun z w h ↦ by
    have h1 : a * z = a * w := add_right_cancel h
    exact mul_left_cancel₀ ha h1
  have hf_seg : ∀ z w : ℂ, ∀ t : unitInterval,
      complexSegment (f z) (f w) t = f (complexSegment z w t) := by
    intro z w t
    apply Complex.ext <;> simp [complexSegment_re, complexSegment_im, f] <;> ring
  rw [IsStraightLineDrawing, SimpleGraph.isPlanarDrawing_iff] at hG ⊢
  obtain ⟨hinj, hedge_inj, hsymm, hv_disj, he_disj⟩ := hG
  refine ⟨hf_inj.comp hinj, ?_, ?_, ?_, ?_⟩
  · intro u v h t₁ t₂ hEq
    rw [hf_seg, hf_seg] at hEq
    exact hedge_inj h (hf_inj hEq)
  · intro u v h
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      rw [hf_seg]
      have hmem : complexSegment (ν v) (ν u) t ∈ Set.range (complexSegment (ν u) (ν v)) := by
        rw [← hsymm h]; exact ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      exact ⟨s, by rw [hf_seg, hs]⟩
    · rintro ⟨t, rfl⟩
      rw [hf_seg]
      have hmem : complexSegment (ν u) (ν v) t ∈ Set.range (complexSegment (ν v) (ν u)) := by
        rw [hsymm h]; exact ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      exact ⟨s, by rw [hf_seg, hs]⟩
  · intro u v h w hmem
    obtain ⟨t, ht, hEq⟩ := hmem
    rw [hf_seg] at hEq
    exact hv_disj h w ⟨t, ht, hf_inj hEq⟩
  · intro u v u' v' h1 h2 hne
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hEq⟩
    rw [hf_seg, hf_seg] at hEq
    exact Set.disjoint_left.mp (he_disj h1 h2 hne)
      ⟨t, ht, rfl⟩ ⟨s, hs, hf_inj hEq⟩

/-- Normalized case of parallel subdivision: when `ν u = 0` and `ν v = 1`, placing `none` at
`⟨1/2, ε⟩` for a sufficiently small `ε > 0` yields a valid straight-line planar drawing of
`addParallelSubdiv G u v`. -/
private lemma exists_straightLineDrawing_addParallelSubdiv_unit [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {u v : V} (huv : G.Adj u v)
    (hG : IsStraightLineDrawing G ν) (hu0 : ν u = 0) (hv1 : ν v = 1) :
    ∃ ε : ℝ, 0 < ε ∧ IsStraightLineDrawing (addParallelSubdiv G u v)
      (fun x ↦ match x with | none => ⟨1 / 2, ε⟩ | some w => ν w) := by
  have := Fintype.ofFinite V
  classical
  have hG' := hG
  rw [IsStraightLineDrawing, SimpleGraph.isPlanarDrawing_iff] at hG'
  obtain ⟨hinj, hedge_inj, hsymm, hv_disj, he_disj⟩ := hG'
  -- Helper: any point in `S_ab = [ν a, ν b]` for an edge `{a, b}` disjoint from `{u, v}` avoids
  -- the closed interval `[0, 1] × {0}`!
  have hdisj_unit : ∀ (a b : V), G.Adj a b → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      ∀ s : unitInterval, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        complexSegment (ν a) (ν b) s ≠ ⟨r, 0⟩ := by
    intro a b hab hau hav hbu hbv s r hr0 hr1 hEq
    have hr_unit : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1⟩
    let tr : unitInterval := ⟨r, hr_unit⟩
    have hseg01 : complexSegment (ν u) (ν v) tr = ⟨r, 0⟩ := by
      apply Complex.ext <;> simp [complexSegment_re, complexSegment_im, hu0, hv1, tr]
    have h0_eq : (⟨0, 0⟩ : ℂ) = ν u := by apply Complex.ext <;> simp [hu0]
    have h1_eq : (⟨1, 0⟩ : ℂ) = ν v := by apply Complex.ext <;> simp [hv1]
    rcases eq_or_lt_of_le (s.2.1) with hs0 | hs0
    · have hsa : complexSegment (ν a) (ν b) s = ν a := by
        apply Complex.ext <;> simp [complexSegment_re, complexSegment_im, ← hs0]
      rw [hsa] at hEq
      rcases eq_or_lt_of_le hr0 with rfl | hr0'
      · exact hau (hinj (hEq.trans h0_eq))
      · rcases eq_or_lt_of_le hr1 with rfl | hr1'
        · exact hav (hinj (hEq.trans h1_eq))
        · exact hv_disj huv a ⟨tr, ⟨hr0', hr1'⟩, hseg01.trans hEq.symm⟩
    · rcases eq_or_lt_of_le (s.2.2) with hs1 | hs1
      · have hsb : complexSegment (ν a) (ν b) s = ν b := by
          apply Complex.ext <;> simp [complexSegment_re, complexSegment_im, hs1]
        rw [hsb] at hEq
        rcases eq_or_lt_of_le hr0 with rfl | hr0'
        · exact hbu (hinj (hEq.trans h0_eq))
        · rcases eq_or_lt_of_le hr1 with rfl | hr1'
          · exact hbv (hinj (hEq.trans h1_eq))
          · exact hv_disj huv b ⟨tr, ⟨hr0', hr1'⟩, hseg01.trans hEq.symm⟩
      · rcases eq_or_lt_of_le hr0 with rfl | hr0'
        · exact hv_disj hab u ⟨s, ⟨hs0, hs1⟩, hEq.trans h0_eq⟩
        · rcases eq_or_lt_of_le hr1 with rfl | hr1'
          · exact hv_disj hab v ⟨s, ⟨hs0, hs1⟩, hEq.trans h1_eq⟩
          · have hne_e : s(u, v) ≠ s(a, b) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hau rfl
              · exact hbu rfl
            exact Set.disjoint_left.mp (he_disj huv hab hne_e)
              ⟨tr, ⟨hr0', hr1'⟩, hseg01⟩ ⟨s, ⟨hs0, hs1⟩, hEq⟩
  -- For each vertex `w : V`, define a strictly positive margin `mv w`.
  let mv : V → ℝ := fun w ↦
    if 0 < (ν w).im then
      min ((ν w).im / 2)
        (min ((ν w).im / (4 * (1 + |(ν w).re|)))
             ((ν w).im / (4 * (1 + |1 - (ν w).re|))))
    else 1
  have hmv_pos : ∀ w : V, 0 < mv w := by
    intro w
    dsimp only [mv]
    split_ifs with h
    · positivity
    · norm_num
  -- For each ordered pair `(a, b) : V × V`, define a strictly positive margin `me (a, b)`.
  -- If `G.Adj a b`, `a, b ∉ {u, v}`, and `(ν a).im > 0`, `(ν b).im ≤ 0`, the crossing `x₀`
  -- of `im = 0` satisfies `x₀ < 0 ∨ 1 < x₀`!
  let me : V × V → ℝ := fun p ↦
    let a := p.1; let b := p.2
    if G.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ 0 < (ν a).im ∧ (ν b).im ≤ 0 then
      let x₀ := ((ν a).re * (-(ν b).im) + (ν b).re * (ν a).im) / ((ν a).im - (ν b).im)
      let gap := if x₀ < 0 then -x₀ else if 1 < x₀ then x₀ - 1 else 1
      gap * (ν a).im / (2 * (1 + |(ν a).re - x₀|))
    else 1
  have hme_pos : ∀ p : V × V, 0 < me p := by
    intro ⟨a, b⟩
    dsimp only [me]
    split_ifs with h h1 h2
    · have hpos1 :
          0 < -(((ν a).re * -(ν b).im + (ν b).re * (ν a).im) / ((ν a).im - (ν b).im)) :=
        neg_pos.mpr h1
      have hpos2 : 0 < (ν a).im := h.2.2.2.2.2.1
      positivity
    · have hpos1 :
          0 < ((ν a).re * -(ν b).im + (ν b).re * (ν a).im) / ((ν a).im - (ν b).im) - 1 := by
        linarith
      have hpos2 : 0 < (ν a).im := h.2.2.2.2.2.1
      positivity
    · have hpos2 : 0 < (ν a).im := h.2.2.2.2.2.1
      positivity
    · norm_num
  have hVne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
  have hV2ne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(u, v), Finset.mem_univ _⟩
  let ε : ℝ := min (1 / 2)
    (min ((Finset.univ : Finset V).inf' hVne mv)
         ((Finset.univ : Finset (V × V)).inf' hV2ne me))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · rw [Finset.lt_inf'_iff]; exact fun w _ ↦ hmv_pos w
    · rw [Finset.lt_inf'_iff]; exact fun p _ ↦ hme_pos p
  have hε_le_mv : ∀ w : V, ε ≤ mv w := fun w ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le mv (Finset.mem_univ w)))
  have hε_le_me : ∀ a b : V, ε ≤ me (a, b) := fun a b ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le me (Finset.mem_univ (a, b))))
  -- Key geometric invariant of the upper triangle `T(ε) \ {0, 1}`!
  -- Every point `z` with `0 < z.im ≤ ε`, `z.im ≤ 2 * ε * z.re`, `z.im ≤ 2 * ε * (1 - z.re)`
  -- avoids EVERY vertex `ν w` and EVERY existing open segment `(ν a, ν b)` (for `G.Adj a b`)!
  have hT_no_vert : ∀ (w : V) (z : ℂ), 0 < z.im → z.im ≤ ε → z ≠ ν w := by
    intro w z hzim hze hEq
    subst hEq
    have hpos : 0 < (ν w).im := hzim
    have hle := hε_le_mv w
    simp only [mv, hpos, ↓reduceIte] at hle
    have hle1 : ε ≤ (ν w).im / 2 := hle.trans (min_le_left _ _)
    linarith
  have hT_no_old_edge : ∀ (a b : V), G.Adj a b →
      ∀ (s : unitInterval), (0 : ℝ) < s → (s : ℝ) < 1 →
      ∀ (z : ℂ), 0 < z.im → z.im ≤ ε → z.im ≤ 2 * ε * z.re → z.im ≤ 2 * ε * (1 - z.re) →
      z ≠ complexSegment (ν a) (ν b) s := by
    intro a b hab s hs0 hs1 z hzim hze hzl hzr hEq
    have hzre0 : 0 < z.re := by nlinarith
    have hzre1 : z.re < 1 := by nlinarith
    have hzre := congrArg Complex.re hEq
    have hzim_eq := congrArg Complex.im hEq
    simp only [complexSegment_re, complexSegment_im] at hzre hzim_eq
    -- Case 1: `{a, b} = {u, v}` -> segment has `im = 0`, contradicting `hzim`.
    by_cases hsame : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu0, hv1] at hzim_eq <;> linarith
    -- Case 2: `a = u` (so `b ≠ v`) or `b = u` (so `a ≠ v`)
    by_cases hau : a = u
    · subst a
      have hbv : b ≠ v := fun h ↦ hsame (Or.inl ⟨rfl, h⟩)
      simp only [hu0, Complex.zero_re, Complex.zero_im, mul_zero, zero_add] at hzre hzim_eq
      have hbim : 0 < (ν b).im := by nlinarith
      have hle := hε_le_mv b
      simp only [mv, hbim, ↓reduceIte] at hle
      have hle2 : ε ≤ (ν b).im / (4 * (1 + |(ν b).re|)) :=
        hle.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hden : (0 : ℝ) < 4 * (1 + |(ν b).re|) := by positivity
      have hmul : ε * (4 * (1 + |(ν b).re|)) ≤ (ν b).im := (le_div_iff₀ hden).mp hle2
      have hbre : (ν b).re ≤ |(ν b).re| := le_abs_self _
      nlinarith
    by_cases hbu : b = u
    · subst b
      have hav : a ≠ v := fun h ↦ hsame (Or.inr ⟨h, rfl⟩)
      simp only [hu0, Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at hzre hzim_eq
      have haim : 0 < (ν a).im := by nlinarith
      have hle := hε_le_mv a
      simp only [mv, haim, ↓reduceIte] at hle
      have hle2 : ε ≤ (ν a).im / (4 * (1 + |(ν a).re|)) :=
        hle.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hden : (0 : ℝ) < 4 * (1 + |(ν a).re|) := by positivity
      have hmul : ε * (4 * (1 + |(ν a).re|)) ≤ (ν a).im := (le_div_iff₀ hden).mp hle2
      have hare : (ν a).re ≤ |(ν a).re| := le_abs_self _
      nlinarith
    -- Case 3: `a = v` or `b = v`
    by_cases hav : a = v
    · subst a
      simp only [hv1, Complex.one_re, Complex.one_im, mul_one, mul_zero, zero_add] at hzre hzim_eq
      have hbim : 0 < (ν b).im := by nlinarith
      have hle := hε_le_mv b
      simp only [mv, hbim, ↓reduceIte] at hle
      have hle3 : ε ≤ (ν b).im / (4 * (1 + |1 - (ν b).re|)) :=
        hle.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hden : (0 : ℝ) < 4 * (1 + |1 - (ν b).re|) := by positivity
      have hmul : ε * (4 * (1 + |1 - (ν b).re|)) ≤ (ν b).im := (le_div_iff₀ hden).mp hle3
      have hbre : 1 - (ν b).re ≤ |1 - (ν b).re| := le_abs_self _
      have h1z : 1 - z.re = (s : ℝ) * (1 - (ν b).re) := by linarith
      nlinarith
    by_cases hbv : b = v
    · subst b
      simp only [hv1, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at hzre hzim_eq
      have haim : 0 < (ν a).im := by nlinarith
      have hle := hε_le_mv a
      simp only [mv, haim, ↓reduceIte] at hle
      have hle3 : ε ≤ (ν a).im / (4 * (1 + |1 - (ν a).re|)) :=
        hle.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hden : (0 : ℝ) < 4 * (1 + |1 - (ν a).re|) := by positivity
      have hmul : ε * (4 * (1 + |1 - (ν a).re|)) ≤ (ν a).im := (le_div_iff₀ hden).mp hle3
      have hare : 1 - (ν a).re ≤ |1 - (ν a).re| := le_abs_self _
      have h1z : 1 - z.re = (1 - (s : ℝ)) * (1 - (ν a).re) := by linarith
      nlinarith
    -- Case 4: `a, b ∉ {u, v}`! Split on signs of `(ν a).im` and `(ν b).im`!
    by_cases haim : 0 < (ν a).im
    · by_cases hbim : 0 < (ν b).im
      · have hla : ε ≤ (ν a).im / 2 := by
          have h := hε_le_mv a
          simp only [mv, haim, ↓reduceIte] at h
          exact h.trans (min_le_left _ _)
        have hlb : ε ≤ (ν b).im / 2 := by
          have h := hε_le_mv b
          simp only [mv, hbim, ↓reduceIte] at h
          exact h.trans (min_le_left _ _)
        nlinarith
      · -- `(ν a).im > 0`, `(ν b).im ≤ 0`: crossing `x₀` of `im = 0` must satisfy `x₀ < 0 ∨ 1 < x₀`!
        have hbim_le : (ν b).im ≤ 0 := not_lt.mp hbim
        have hdiff_pos : 0 < (ν a).im - (ν b).im := by linarith
        let t0 : ℝ := (ν a).im / ((ν a).im - (ν b).im)
        have ht0_0 : 0 ≤ t0 := div_nonneg haim.le hdiff_pos.le
        have ht0_1 : t0 ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
        let x₀ : ℝ := ((ν a).re * (-(ν b).im) + (ν b).re * (ν a).im) / ((ν a).im - (ν b).im)
        have hseg_t0 : complexSegment (ν a) (ν b) ⟨t0, ⟨ht0_0, ht0_1⟩⟩ = ⟨x₀, 0⟩ := by
          apply Complex.ext
          · simp only [complexSegment_re, x₀, t0]
            field_simp [hdiff_pos.ne']; ring
          · simp only [complexSegment_im, t0]
            field_simp [hdiff_pos.ne']; ring
        have hx0_out : x₀ < 0 ∨ 1 < x₀ := by
          by_contra hmid
          push Not at hmid
          exact hdisj_unit a b hab hau hav hbu hbv ⟨t0, ⟨ht0_0, ht0_1⟩⟩ x₀ hmid.1 hmid.2 hseg_t0
        -- Express `z.re - x₀ = (z.im / (ν a).im) * ((ν a).re - x₀)`!
        have hlin : (ν a).im * (z.re - x₀) = z.im * ((ν a).re - x₀) := by
          have hx0_mul : x₀ * ((ν a).im - (ν b).im) =
              (ν a).re * (-(ν b).im) + (ν b).re * (ν a).im :=
            div_mul_cancel₀ _ hdiff_pos.ne'
          have hkey : ((ν a).im - (ν b).im) *
              ((ν a).im * (z.re - x₀) - z.im * ((ν a).re - x₀)) = 0 := by
            rw [hzre, hzim_eq]
            have := congrArg (fun q ↦ q * (ν a).im) hx0_mul
            nlinarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hdiff_pos.ne')
        have hcond : G.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ 0 < (ν a).im ∧ (ν b).im ≤ 0 :=
          ⟨hab, hau, hav, hbu, hbv, haim, hbim_le⟩
        have hle := hε_le_me a b
        dsimp only [me] at hle
        simp only [eq_true hcond, ↓reduceIte] at hle
        change ε ≤ (if x₀ < 0 then -x₀ else if 1 < x₀ then x₀ - 1 else 1) * (ν a).im /
            (2 * (1 + |(ν a).re - x₀|)) at hle
        have hden : (0 : ℝ) < 2 * (1 + |(ν a).re - x₀|) := by positivity
        rcases hx0_out with hx0_neg | hx0_gt1
        · simp only [eq_true hx0_neg, ↓reduceIte] at hle
          have hmul : ε * (2 * (1 + |(ν a).re - x₀|)) ≤ (-x₀) * (ν a).im :=
            (le_div_iff₀ hden).mp hle
          have habs : (ν a).re - x₀ ≤ |(ν a).re - x₀| := le_abs_self _
          nlinarith
        · have hnotneg : ¬ x₀ < 0 := by linarith
          simp only [eq_false hnotneg, eq_true hx0_gt1, ↓reduceIte] at hle
          have hmul : ε * (2 * (1 + |(ν a).re - x₀|)) ≤ (x₀ - 1) * (ν a).im :=
            (le_div_iff₀ hden).mp hle
          have habs : -((ν a).re - x₀) ≤ |(ν a).re - x₀| := neg_le_abs _
          nlinarith
    · -- `(ν a).im ≤ 0`: since `z.im > 0`, we must have `(ν b).im > 0`, symmetric to above!
      have haim_le : (ν a).im ≤ 0 := not_lt.mp haim
      have hbim : 0 < (ν b).im := by nlinarith
      have hdiff_pos : 0 < (ν b).im - (ν a).im := by linarith
      let t0 : ℝ := (ν b).im / ((ν b).im - (ν a).im)
      have ht0_0 : 0 ≤ t0 := div_nonneg hbim.le hdiff_pos.le
      have ht0_1 : t0 ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      let x₀ : ℝ := ((ν b).re * (-(ν a).im) + (ν a).re * (ν b).im) / ((ν b).im - (ν a).im)
      have hseg_t0 : complexSegment (ν b) (ν a) ⟨t0, ⟨ht0_0, ht0_1⟩⟩ = ⟨x₀, 0⟩ := by
        apply Complex.ext
        · simp only [complexSegment_re, x₀, t0]
          field_simp [hdiff_pos.ne']; ring
        · simp only [complexSegment_im, t0]
          field_simp [hdiff_pos.ne']; ring
      have hx0_out : x₀ < 0 ∨ 1 < x₀ := by
        by_contra hmid
        push Not at hmid
        exact hdisj_unit b a hab.symm hbu hbv hau hav ⟨t0, ⟨ht0_0, ht0_1⟩⟩ x₀ hmid.1 hmid.2 hseg_t0
      have hlin : (ν b).im * (z.re - x₀) = z.im * ((ν b).re - x₀) := by
        have hx0_mul : x₀ * ((ν b).im - (ν a).im) =
            (ν b).re * (-(ν a).im) + (ν a).re * (ν b).im :=
          div_mul_cancel₀ _ hdiff_pos.ne'
        have hkey : ((ν b).im - (ν a).im) *
            ((ν b).im * (z.re - x₀) - z.im * ((ν b).re - x₀)) = 0 := by
          rw [hzre, hzim_eq]
          nlinarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hdiff_pos.ne')
      have hcond : G.Adj b a ∧ b ≠ u ∧ b ≠ v ∧ a ≠ u ∧ a ≠ v ∧ 0 < (ν b).im ∧ (ν a).im ≤ 0 :=
        ⟨hab.symm, hbu, hbv, hau, hav, hbim, haim_le⟩
      have hle := hε_le_me b a
      dsimp only [me] at hle
      simp only [eq_true hcond, ↓reduceIte] at hle
      change ε ≤ (if x₀ < 0 then -x₀ else if 1 < x₀ then x₀ - 1 else 1) * (ν b).im /
          (2 * (1 + |(ν b).re - x₀|)) at hle
      have hden : (0 : ℝ) < 2 * (1 + |(ν b).re - x₀|) := by positivity
      rcases hx0_out with hx0_neg | hx0_gt1
      · simp only [eq_true hx0_neg, ↓reduceIte] at hle
        have hmul : ε * (2 * (1 + |(ν b).re - x₀|)) ≤ (-x₀) * (ν b).im :=
          (le_div_iff₀ hden).mp hle
        have habs : (ν b).re - x₀ ≤ |(ν b).re - x₀| := le_abs_self _
        nlinarith
      · have hnotneg : ¬ x₀ < 0 := by linarith
        simp only [eq_false hnotneg, eq_true hx0_gt1, ↓reduceIte] at hle
        have hmul : ε * (2 * (1 + |(ν b).re - x₀|)) ≤ (x₀ - 1) * (ν b).im :=
          (le_div_iff₀ hden).mp hle
        have habs : -((ν b).re - x₀) ≤ |(ν b).re - x₀| := neg_le_abs _
        nlinarith
  -- Now verify all 5 fields of `IsPlanarDrawing` for `pos'`:
  let pos' : Option V → ℂ := fun x ↦ match x with | none => ⟨1 / 2, ε⟩ | some w => ν w
  refine ⟨ε, hε_pos, ?_⟩
  rw [IsStraightLineDrawing, SimpleGraph.isPlanarDrawing_iff]
  have hseg_symm : ∀ z w : ℂ,
      Set.range (complexSegment z w) = Set.range (complexSegment w z) := by
    intro z w
    ext c
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, by apply Complex.ext <;> simp [unitInterval.coe_symm_eq] <;> ring⟩
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, by apply Complex.ext <;> simp [unitInterval.coe_symm_eq] <;> ring⟩
  have hseg_inj : ∀ z w : ℂ, z ≠ w → Function.Injective (complexSegment z w) := by
    intro z w hzw t₁ t₂ hEq
    have hre := congrArg Complex.re hEq
    have him := congrArg Complex.im hEq
    simp only [complexSegment_re, complexSegment_im] at hre him
    apply Subtype.ext
    by_cases hrx : z.re = w.re
    · have hry : w.im - z.im ≠ 0 := by
        intro h; apply hzw; apply Complex.ext <;> [exact hrx; linarith]
      have : ((t₁ : ℝ) - t₂) * (w.im - z.im) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hry)
    · have hrx' : w.re - z.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hrx)
      have : ((t₁ : ℝ) - t₂) * (w.re - z.re) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hrx')
  -- Helper: every open point on `(none, some u)` or `(none, some v)` satisfies the `T(ε)` bounds!
  have hnew_in_T : ∀ (x y : Option V), (addParallelSubdiv G u v).Adj x y →
      (x = none ∨ y = none) →
      ∀ (t : unitInterval), (0 : ℝ) < t → (t : ℝ) < 1 →
        let z := complexSegment (pos' x) (pos' y) t
        0 < z.im ∧ z.im ≤ ε ∧ z.im ≤ 2 * ε * z.re ∧ z.im ≤ 2 * ε * (1 - z.re) := by
    rintro (_ | a) (_ | b) hadj hnone t ht0 ht1
    · exact absurd hadj (by simp)
    · rcases hadj with rfl | rfl
      · dsimp only [pos']
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [complexSegment_re, complexSegment_im, hu0,
            Complex.zero_re, Complex.zero_im] <;>
          nlinarith
      · dsimp only [pos']
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [complexSegment_re, complexSegment_im, hv1, Complex.one_re, Complex.one_im] <;>
          nlinarith
    · rcases hadj with rfl | rfl
      · dsimp only [pos']
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [complexSegment_re, complexSegment_im, hu0,
            Complex.zero_re, Complex.zero_im] <;>
          nlinarith
      · dsimp only [pos']
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [complexSegment_re, complexSegment_im, hv1, Complex.one_re, Complex.one_im] <;>
          nlinarith
    · rcases hnone with h | h <;> cases h
  refine ⟨?_, ?_, fun x y _ ↦ hseg_symm (pos' y) (pos' x), ?_, ?_⟩
  · -- Injectivity of `pos'`
    rintro (_ | a) (_ | b) hEq
    · rfl
    · exfalso; exact hT_no_vert b ⟨1 / 2, ε⟩ hε_pos le_rfl hEq
    · exfalso; exact hT_no_vert a ⟨1 / 2, ε⟩ hε_pos le_rfl hEq.symm
    · exact congrArg some (hinj hEq)
  · -- Injectivity of each edge segment
    intro x y hadj
    refine hseg_inj (pos' x) (pos' y) ?_
    intro hEq
    rcases x with _ | a <;> rcases y with _ | b
    · exact hadj
    · exact hT_no_vert b ⟨1 / 2, ε⟩ hε_pos le_rfl hEq
    · exact hT_no_vert a ⟨1 / 2, ε⟩ hε_pos le_rfl hEq.symm
    · exact hadj.ne (congrArg some (hinj hEq))
  · -- No vertex lies on any open edge
    intro x y hadj w hmem
    obtain ⟨t, ⟨ht0, ht1⟩, hEq⟩ := hmem
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    rcases x with _ | a <;> rcases y with _ | b
    · exact hadj
    · obtain ⟨h1, h2, _, _⟩ := hnew_in_T none (some b) hadj (Or.inl rfl) t ht0' ht1'
      cases w with
      | none =>
        have him := congrArg Complex.im hEq
        rcases hadj with rfl | rfl <;>
          simp only [complexSegment_im, hu0, hv1, Complex.zero_im, Complex.one_im] at him <;>
          nlinarith
      | some c => exact hT_no_vert c _ h1 h2 hEq
    · obtain ⟨h1, h2, _, _⟩ := hnew_in_T (some a) none hadj (Or.inr rfl) t ht0' ht1'
      cases w with
      | none =>
        have him := congrArg Complex.im hEq
        rcases hadj with rfl | rfl <;>
          simp only [complexSegment_im, hu0, hv1, Complex.zero_im, Complex.one_im] at him <;>
          nlinarith
      | some c => exact hT_no_vert c _ h1 h2 hEq
    · cases w with
      | none =>
        exact hT_no_old_edge a b hadj t ht0' ht1' ⟨1 / 2, ε⟩ hε_pos le_rfl
          (by dsimp; linarith) (by dsimp; linarith) hEq.symm
      | some c => exact hv_disj hadj c ⟨t, ⟨ht0, ht1⟩, hEq⟩
  · -- Distinct edges have disjoint open interiors
    intro x y x' y' h1 h2 hne
    rw [Set.disjoint_left]
    rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨s, ⟨hs0, hs1⟩, hEq⟩
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have hs0' : (0 : ℝ) < s := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    by_cases hxy : x = none ∨ y = none
    · by_cases hx'y' : x' = none ∨ y' = none
      · -- Both edges are incident to `none` and distinct: one is `{none, u}`, one is `{none, v}`.
        -- Open points on `(none, u)` have `re < 1/2`; on `(none, v)` they have `re > 1/2`.
        have hre_split : ∀ (p q : Option V), (addParallelSubdiv G u v).Adj p q →
            (p = none ∨ q = none) →
            ∀ (r : unitInterval), (0 : ℝ) < r → (r : ℝ) < 1 →
              (s(p, q) = s(none, some u) ∧ (complexSegment (pos' p) (pos' q) r).re < 1 / 2) ∨
              (s(p, q) = s(none, some v) ∧ 1 / 2 < (complexSegment (pos' p) (pos' q) r).re) := by
          rintro (_ | a) (_ | b) hadj hn r hr0 hr1
          · exact absurd hadj (by simp)
          · rcases hadj with rfl | rfl
            · left; exact ⟨rfl, by
                simp only [pos', complexSegment_re, hu0, Complex.zero_re]; linarith⟩
            · right; exact ⟨rfl, by
                simp only [pos', complexSegment_re, hv1, Complex.one_re]; linarith⟩
          · rcases hadj with rfl | rfl
            · left; exact ⟨Sym2.eq_swap, by
                simp only [pos', complexSegment_re, hu0, Complex.zero_re]; linarith⟩
            · right; exact ⟨Sym2.eq_swap, by
                simp only [pos', complexSegment_re, hv1, Complex.one_re]; linarith⟩
          · rcases hn with h | h <;> cases h
        rcases hre_split x y h1 hxy t ht0' ht1' with ⟨he1, hlt⟩ | ⟨he1, hgt⟩ <;>
        rcases hre_split x' y' h2 hx'y' s hs0' hs1' with ⟨he2, hlt'⟩ | ⟨he2, hgt'⟩
        · exact hne (he1.trans he2.symm)
        · have := congrArg Complex.re hEq; linarith
        · have := congrArg Complex.re hEq; linarith
        · exact hne (he1.trans he2.symm)
      · -- `(x, y)` is new, `(x', y')` is an old edge `(some a, some b)`!
        push Not at hx'y'
        cases x' with | none => exact absurd rfl hx'y'.1 | some a => ?_
        cases y' with | none => exact absurd rfl hx'y'.2 | some b => ?_
        obtain ⟨hT1, hT2, hT3, hT4⟩ := hnew_in_T x y h1 hxy t ht0' ht1'
        exact hT_no_old_edge a b h2 s hs0' hs1' _ hT1 hT2 hT3 hT4 hEq.symm
    · push Not at hxy
      cases x with | none => exact absurd rfl hxy.1 | some a => ?_
      cases y with | none => exact absurd rfl hxy.2 | some b => ?_
      by_cases hx'y' : x' = none ∨ y' = none
      · obtain ⟨hT1, hT2, hT3, hT4⟩ := hnew_in_T x' y' h2 hx'y' s hs0' hs1'
        exact hT_no_old_edge a b h1 t ht0' ht1' _ hT1 hT2 hT3 hT4 hEq
      · push Not at hx'y'
        cases x' with | none => exact absurd rfl hx'y'.1 | some a' => ?_
        cases y' with | none => exact absurd rfl hx'y'.2 | some b' => ?_
        have hne' : s(a, b) ≠ s(a', b') := by
          intro h; apply hne
          have := congrArg (Sym2.map some) h
          simpa using this
        exact Set.disjoint_left.mp (he_disj h1 h2 hne')
          ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨s, ⟨hs0, hs1⟩, hEq⟩

/-- **Parallel-Subdivision Straight-Line Planarity Theorem**: adding a degree-2 vertex parallel to
any existing edge `G.Adj u v` of a finite straight-line planar graph `G` preserves straight-line
planarity in `ℂ`. -/
theorem exists_straightLineDrawing_addParallelSubdiv [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {u v : V} (huv : G.Adj u v)
    (hG : IsStraightLineDrawing G ν) :
    ∃ ν' : Option V → ℂ, IsStraightLineDrawing (addParallelSubdiv G u v) ν' := by
  have hG' := hG
  rw [IsStraightLineDrawing, SimpleGraph.isPlanarDrawing_iff] at hG'
  have hne : ν v - ν u ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv.ne (hG'.1 h.symm))
  have ha : (ν v - ν u)⁻¹ ≠ 0 := inv_ne_zero hne
  let ν0 : V → ℂ := fun x ↦ (ν v - ν u)⁻¹ * ν x + (-(ν v - ν u)⁻¹ * ν u)
  have hG0 : IsStraightLineDrawing G ν0 := isStraightLineDrawing_affine ha hG
  have hu0 : ν0 u = 0 := by simp [ν0]
  have hv1 : ν0 v = 1 := by
    simp only [ν0]
    have : (ν v - ν u)⁻¹ * ν v + -(ν v - ν u)⁻¹ * ν u = (ν v - ν u)⁻¹ * (ν v - ν u) := by ring
    rw [this, inv_mul_cancel₀ hne]
  obtain ⟨ε, _, hdraw⟩ := exists_straightLineDrawing_addParallelSubdiv_unit huv hG0 hu0 hv1
  exact ⟨_, hdraw⟩

/-- Adding a parallel degree-2 vertex on an existing edge of `addCliqueAndApex G v₁ v₂ v₃`
preserves `TerminalsOnCommonFaceStraight`. -/
theorem terminalsOnCommonFaceStraight_addParallelSubdiv [Finite V]
    {G : SimpleGraph V} {v₁ v₂ v₃ u v : V}
    (huv : (addCliqueAndApex G v₁ v₂ v₃).Adj (some u) (some v))
    (hG : TerminalsOnCommonFaceStraight G v₁ v₂ v₃) :
    TerminalsOnCommonFaceStraight (addParallelSubdiv G u v) (some v₁) (some v₂) (some v₃) := by
  obtain ⟨ν, hν⟩ := hG
  obtain ⟨ν', hν'⟩ := exists_straightLineDrawing_addParallelSubdiv huv hν
  -- Canonical equivalence `Option (Option V) ≃ Option (Option V)` swapping the two `none` layers
  -- (outer `none` = apex vs. subdivision vertex)!
  let sw : Option (Option V) ≃ Option (Option V) :=
    { toFun := fun x ↦ match x with
        | none => some none
        | some none => none
        | some (some a) => some (some a)
      invFun := fun x ↦ match x with
        | none => some none
        | some none => none
        | some (some a) => some (some a)
      left_inv := by rintro (_ | _ | a) <;> rfl
      right_inv := by rintro (_ | _ | a) <;> rfl }
  let H := (addParallelSubdiv (addCliqueAndApex G v₁ v₂ v₃) (some u) (some v)).comap sw
  have hH_draw : IsStraightLineDrawing H (ν' ∘ sw) := by
    let e : addParallelSubdiv (addCliqueAndApex G v₁ v₂ v₃) (some u) (some v) ≃g H :=
      { toEquiv := sw.symm
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    exact hν'.of_iso e
  have hle : addCliqueAndApex (addParallelSubdiv G u v) (some v₁) (some v₂) (some v₃) ≤ H := by
    rintro (_ | _ | a) (_ | _ | b) hab
    · exact absurd hab (by simp)
    · exfalso; simp [addCliqueAndApex_adj_none_some] at hab
    · simp only [H, SimpleGraph.comap_adj, sw, Equiv.coe_fn_mk, addParallelSubdiv_adj_some_some]
      simpa [addCliqueAndApex_adj_none_some] using hab
    · exfalso; simp [addCliqueAndApex_adj_some_none] at hab
    · exact absurd hab (by simp)
    · simp only [H, SimpleGraph.comap_adj, sw, Equiv.coe_fn_mk, addParallelSubdiv_adj_none_some]
      rw [addCliqueAndApex_adj_some_some] at hab
      rcases hab with ⟨_, h1 | h2⟩
      · rw [addParallelSubdiv_adj_none_some] at h1
        rcases h1 with rfl | rfl <;> simp
      · simp at h2
    · simp only [H, SimpleGraph.comap_adj, sw, Equiv.coe_fn_mk, addParallelSubdiv_adj_some_some]
      simpa [addCliqueAndApex_adj_some_none] using hab
    · simp only [H, SimpleGraph.comap_adj, sw, Equiv.coe_fn_mk, addParallelSubdiv_adj_some_none]
      rw [addCliqueAndApex_adj_some_some] at hab
      rcases hab with ⟨_, h1 | h2⟩
      · rw [addParallelSubdiv_adj_some_none] at h1
        rcases h1 with rfl | rfl <;> simp
      · simp at h2
    · simp only [H, SimpleGraph.comap_adj, sw, Equiv.coe_fn_mk, addParallelSubdiv_adj_some_some]
      simpa [addCliqueAndApex_adj_some_some, addParallelSubdiv_adj_some_some] using hab
  exact ⟨ν' ∘ sw, hH_draw.mono hle⟩

/-- Adding a finite list of parallel degree-2 subdivision vertices `pairs : List (V × V)` to `G`,
represented on `V ⊕ Fin pairs.length`, where each `Sum.inr k` is adjacent only to
`Sum.inl (pairs[k]).1` and `Sum.inl (pairs[k]).2`. -/
@[expose] def addParallelSubdivList (G : SimpleGraph V) (pairs : List (V × V)) :
    SimpleGraph (V ⊕ Fin pairs.length) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr k => a = (pairs[k]).1 ∨ a = (pairs[k]).2
    | Sum.inr k, Sum.inl b => b = (pairs[k]).1 ∨ b = (pairs[k]).2
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (a | k) (b | l) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by rintro (a | k) h <;> [exact G.loopless.irrefl a h; exact h]⟩

theorem addParallelSubdivList_adj_inl_inl (G : SimpleGraph V) (pairs : List (V × V)) (a b : V) :
    (addParallelSubdivList G pairs).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := Iff.rfl

theorem addParallelSubdivList_adj_inl_inr (G : SimpleGraph V) (pairs : List (V × V)) (a : V)
    (k : Fin pairs.length) :
    (addParallelSubdivList G pairs).Adj (Sum.inl a) (Sum.inr k) ↔
      a = (pairs[k]).1 ∨ a = (pairs[k]).2 := Iff.rfl

theorem addParallelSubdivList_adj_inr_inl (G : SimpleGraph V) (pairs : List (V × V))
    (k : Fin pairs.length) (b : V) :
    (addParallelSubdivList G pairs).Adj (Sum.inr k) (Sum.inl b) ↔
      b = (pairs[k]).1 ∨ b = (pairs[k]).2 := Iff.rfl

theorem addParallelSubdivList_adj_inr_inr (G : SimpleGraph V) (pairs : List (V × V))
    (k l : Fin pairs.length) :
    (addParallelSubdivList G pairs).Adj (Sum.inr k) (Sum.inr l) ↔ False := Iff.rfl

/-- Adding any finite list of parallel degree-2 vertices on existing edges of
`addCliqueAndApex G v₁ v₂ v₃` preserves `TerminalsOnCommonFaceStraight`. -/
theorem terminalsOnCommonFaceStraight_addParallelSubdivList [Finite V]
    {G : SimpleGraph V} {v₁ v₂ v₃ : V} (hG : TerminalsOnCommonFaceStraight G v₁ v₂ v₃)
    (pairs : List (V × V))
    (hpairs : ∀ p ∈ pairs, (addCliqueAndApex G v₁ v₂ v₃).Adj (some p.1) (some p.2)) :
    TerminalsOnCommonFaceStraight (addParallelSubdivList G pairs)
      (Sum.inl v₁) (Sum.inl v₂) (Sum.inl v₃) := by
  induction pairs with
  | nil =>
    obtain ⟨ν, hν⟩ := hG
    let e : addCliqueAndApex G v₁ v₂ v₃ ≃g
        addCliqueAndApex (addParallelSubdivList G []) (Sum.inl v₁) (Sum.inl v₂) (Sum.inl v₃) :=
      { toEquiv := Equiv.optionCongr (Equiv.sumEmpty V (Fin 0)).symm
        map_rel_iff' := by
          rintro (_ | a) (_ | b) <;>
            simp [addCliqueAndApex_adj_none_some,
              addCliqueAndApex_adj_some_none, addCliqueAndApex_adj_some_some,
              addParallelSubdivList, Equiv.sumEmpty] }
    exact ⟨_, hν.of_iso e⟩
  | cons p ps ih =>
    have hps := ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem p hq))
    have hp_adj : (addCliqueAndApex (addParallelSubdivList G ps)
        (Sum.inl v₁) (Sum.inl v₂) (Sum.inl v₃)).Adj (some (Sum.inl p.1)) (some (Sum.inl p.2)) := by
      have h0 := hpairs p List.mem_cons_self
      rw [addCliqueAndApex_adj_some_some] at h0 ⊢
      refine ⟨fun h ↦ h0.1 (Sum.inl.inj h), ?_⟩
      rcases h0.2 with h | h
      · exact Or.inl h
      · right
        rcases h with ⟨h1, h2⟩
        exact ⟨by rcases h1 with rfl | rfl | rfl <;> simp,
               by rcases h2 with rfl | rfl | rfl <;> simp⟩
    have hstep := terminalsOnCommonFaceStraight_addParallelSubdiv hp_adj hps
    -- Relabel `Option (V ⊕ Fin ps.length)` to `V ⊕ Fin (ps.length + 1)`!
    let emb : Option (V ⊕ Fin ps.length) ≃ V ⊕ Fin (p :: ps).length :=
      { toFun := fun x ↦ match x with
          | none => Sum.inr ⟨0, Nat.zero_lt_succ _⟩
          | some (Sum.inl a) => Sum.inl a
          | some (Sum.inr k) => Sum.inr k.succ
        invFun := fun x ↦ match x with
          | Sum.inl a => some (Sum.inl a)
          | Sum.inr k => k.cases none (fun k' ↦ some (Sum.inr k'))
        left_inv := by rintro (_ | a | k) <;> rfl
        right_inv := by
          rintro (a | k)
          · rfl
          · refine Fin.cases rfl (fun k' ↦ rfl) k }
    let e : addCliqueAndApex (addParallelSubdiv (addParallelSubdivList G ps)
        (Sum.inl p.1) (Sum.inl p.2)) (some (Sum.inl v₁)) (some (Sum.inl v₂)) (some (Sum.inl v₃)) ≃g
        addCliqueAndApex (addParallelSubdivList G (p :: ps))
          (Sum.inl v₁) (Sum.inl v₂) (Sum.inl v₃) :=
      { toEquiv := Equiv.optionCongr emb
        map_rel_iff' := by
          rintro (_ | _ | a | k) (_ | _ | b | l) <;>
            simp [addCliqueAndApex_adj_none_some,
              addCliqueAndApex_adj_some_none, addCliqueAndApex_adj_some_some,
              addParallelSubdiv_adj_none_some,
              addParallelSubdiv_adj_some_none, addParallelSubdiv_adj_some_some,
              addParallelSubdivList, emb] }
    obtain ⟨ν, hν⟩ := hstep
    exact ⟨_, hν.of_iso e⟩

/-- **`extendWithDirs` preserves `TerminalsOnCommonFaceStraight`** (and hence
`TerminalsOnCommonFace`): adding direct odd arcs and fresh even degree-2 paths between the three
terminals `{v 0, v 1, v 2}` preserves straight-line planarity of `addCliqueAndApex`. -/
theorem terminalsOnCommonFaceStraight_extendWithDirs [Finite V]
    {L : Digraph V} {v : Fin 3 → V} (hv : Function.Injective v)
    (extra : Fin 3 → Fin 3 → Finset (ZMod 2))
    (hL : TerminalsOnCommonFaceStraight (underlyingGraph L) (v 0) (v 1) (v 2)) :
    TerminalsOnCommonFaceStraight (underlyingGraph (extendWithDirs L v extra))
      (Sum.inl (v 0)) (Sum.inl (v 1)) (Sum.inl (v 2)) := by
  have := Fintype.ofFinite V
  classical
  -- Enumerate all fresh even vertices `e : ExtraEvenVert extra` in a `List` via `Fintype.equivFin`!
  let eqF : ExtraEvenVert extra ≃ Fin (Fintype.card (ExtraEvenVert extra)) := Fintype.equivFin _
  let pairs : List (V × V) :=
    (List.finRange (Fintype.card (ExtraEvenVert extra))).map (fun k ↦
      let e := eqF.symm k
      (v e.1.1, v e.1.2))
  have hlen : pairs.length = Fintype.card (ExtraEvenVert extra) := by simp [pairs]
  have hpairs : ∀ p ∈ pairs,
      (addCliqueAndApex (underlyingGraph L) (v 0) (v 1) (v 2)).Adj (some p.1) (some p.2) := by
    intro p hp
    simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨k, rfl⟩ := hp
    let e := eqF.symm k
    refine ⟨hv.ne e.2.1, Or.inr ⟨?_, ?_⟩⟩
    · generalize ((eqF.symm k).1).1 = i
      fin_cases i <;> simp
    · generalize ((eqF.symm k).1).2 = j
      fin_cases j <;> simp
  have hsub := terminalsOnCommonFaceStraight_addParallelSubdivList hL pairs hpairs
  let emb : V ⊕ ExtraEvenVert extra ≃ V ⊕ Fin pairs.length :=
    Equiv.sumCongr (Equiv.refl V) (eqF.trans (finCongr hlen.symm))
  obtain ⟨ν, hν⟩ := hsub
  let H := (addCliqueAndApex (addParallelSubdivList (underlyingGraph L) pairs)
      (Sum.inl (v 0)) (Sum.inl (v 1)) (Sum.inl (v 2))).comap (Equiv.optionCongr emb)
  have hH_draw : IsStraightLineDrawing H (ν ∘ Equiv.optionCongr emb) := by
    let eiso : addCliqueAndApex (addParallelSubdivList (underlyingGraph L) pairs)
        (Sum.inl (v 0)) (Sum.inl (v 1)) (Sum.inl (v 2)) ≃g H :=
      { toEquiv := (Equiv.optionCongr emb).symm
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    exact hν.of_iso eiso
  have hle : addCliqueAndApex (underlyingGraph (extendWithDirs L v extra))
      (Sum.inl (v 0)) (Sum.inl (v 1)) (Sum.inl (v 2)) ≤ H := by
    rintro (_ | a | e₁) (_ | b | e₂) hab
    · exact absurd hab (by simp)
    · simpa [H, addCliqueAndApex_adj_none_some, emb] using hab
    · exfalso; simp [addCliqueAndApex_adj_none_some] at hab
    · simpa [H, addCliqueAndApex_adj_some_none, emb] using hab
    · simp only [H, SimpleGraph.comap_adj, Equiv.optionCongr_apply, Option.map_some, emb,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, addCliqueAndApex_adj_some_some,
        addParallelSubdivList]
      rcases hab with ⟨hne, (⟨_, h1 | h2⟩ | hcl)⟩
      · refine ⟨fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), ?_⟩
        rcases h1 with hLadj | ⟨i, j, _, _, rfl, rfl⟩
        · exact Or.inl ⟨fun h ↦ hne (congrArg Sum.inl h), Or.inl hLadj⟩
        · right; refine ⟨?_, ?_⟩
          · fin_cases i <;> simp
          · fin_cases j <;> simp
      · refine ⟨fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), ?_⟩
        rcases h2 with hLadj | ⟨i, j, _, _, rfl, rfl⟩
        · exact Or.inl ⟨fun h ↦ hne (congrArg Sum.inl h), Or.inr hLadj⟩
        · right; refine ⟨?_, ?_⟩
          · fin_cases j <;> simp
          · fin_cases i <;> simp
      · refine ⟨fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), Or.inr ?_⟩
        simpa using hcl
    · simp only [H, SimpleGraph.comap_adj, Equiv.optionCongr_apply, Option.map_some, emb,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        addCliqueAndApex_adj_some_some, addParallelSubdivList]
      refine ⟨by simp, Or.inl ?_⟩
      have hget : pairs[(eqF.trans (finCongr hlen.symm)) e₂] = (v e₂.1.1, v e₂.1.2) := by
        simp [pairs]
      rw [hget]
      rcases hab with ⟨_, ⟨_, h1 | h2⟩ | hcl⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exfalso; simp at hcl
    · exfalso; simp [addCliqueAndApex_adj_some_none] at hab
    · simp only [H, SimpleGraph.comap_adj, Equiv.optionCongr_apply, Option.map_some, emb,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        addCliqueAndApex_adj_some_some, addParallelSubdivList]
      refine ⟨by simp, Or.inl ?_⟩
      have hget : pairs[(eqF.trans (finCongr hlen.symm)) e₁] = (v e₁.1.1, v e₁.1.2) := by
        simp [pairs]
      rw [hget]
      rcases hab with ⟨_, ⟨_, h1 | h2⟩ | hcl⟩
      · exact Or.inr h1
      · exact Or.inl h2
      · exfalso; simp at hcl
    · exfalso
      rcases hab with ⟨_, ⟨_, h1 | h2⟩ | hcl⟩
      · exact h1
      · exact h2
      · simp at hcl
  exact ⟨_, hH_draw.mono hle⟩

end StraightLineSubdiv

end Papers.arxiv_2407_00237
