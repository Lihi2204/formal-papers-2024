module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariángeles Gómez-Molleda, Joan-C. Lario,
   "Ruler and compass constructions in the Lemniscate and the 17-gon", arXiv:2410.14349 (v1),
   https://arxiv.org/abs/2410.14349v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Euclidean.RulerCompass.Basic
public import Papers.arxiv_2410_14349.Lemniscate

/-!
# Planar Ruler-and-Compass Constructions and Algebraic Primitives

This module develops step-aggregated planar ruler-and-compass constructibility over
`EuclideanGeometry.ConstructibleWithinSteps` on `EuclideanSpace ℝ (Fin 2)` (with base points
$O = (0, 0)$ and $I = (1, 0)$), proving closure under line-line, line-circle, and
circle-circle intersections, perpendiculars, parallels, midpoints, reflections, translations,
Thales multiplication and division, square roots, the right-angled trapezium (RAT) method for
quadratic equations, complex arithmetic, and folding segments onto the Bernoulli lemniscate.

## Main declarations

* `Papers.arxiv_2410_14349.originPoint`,
  `Papers.arxiv_2410_14349.unitXPoint`,
  `Papers.arxiv_2410_14349.negUnitXPoint`,
  `Papers.arxiv_2410_14349.unitYPoint`:
  standard reference points $O = (0, 0)$, $I = (1, 0)$, $I^* = (-1, 0)$, and $J = (0, 1)$.
* `Papers.arxiv_2410_14349.ConstructibleFrom`,
  `Papers.arxiv_2410_14349.ConstructiblePoint`,
  `Papers.arxiv_2410_14349.ConstructibleReal`,
  `Papers.arxiv_2410_14349.ConstructibleComplex`:
  finite-step planar ruler-and-compass constructibility built directly on
  `EuclideanGeometry.ConstructibleWithinSteps`.
* `Papers.arxiv_2410_14349.constructiblePoint_negUnitX`,
  `Papers.arxiv_2410_14349.constructiblePoint_unitY`,
  `Papers.arxiv_2410_14349.constructibleReal_rat_roots`,
  `Papers.arxiv_2410_14349.constructibleReal_sqrt`,
  `Papers.arxiv_2410_14349.constructibleReal_mul`,
  `Papers.arxiv_2410_14349.constructibleReal_div`,
  `Papers.arxiv_2410_14349.constructibleComplex_complexSqrt`,
  `Papers.arxiv_2410_14349.constructiblePoint_fold_onto_lemniscate`:
  field operations, square roots, the RAT quadratic root method, complex square roots, and
  folding a radius onto the Bernoulli lemniscate.

## Source correspondence

* Section 2 preamble (lines 210--248 of
  `Arxiv_main_lemniscate.tex`):
  - Reference points `O = (0,0)`, `I = (1,0)`, `I^* = (-1,0)`:
    `originPoint`, `unitXPoint`, `negUnitXPoint`.
  - RAT (right-angled trapezium) method for quadratic equations (Fig. 2):
    `constructibleReal_rat_roots`.
  - Thales multiplication/division, square roots, and folding segments onto the lemniscate:
    `constructibleReal_mul`, `constructibleReal_div`, `constructibleReal_sqrt`,
    `constructiblePoint_fold_onto_lemniscate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14349

open EuclideanGeometry Metric Real Set

/-! ### Standard reference points and finite-step constructibility -/

/-- The origin $O = (0, 0) \in \mathbb{R}^2$. -/
@[expose] def originPoint : EuclideanSpace ℝ (Fin 2) :=
  planarPoint 0 0

/-- Definitional unfolding of `originPoint`. -/
@[simp]
lemma originPoint_def : originPoint = planarPoint 0 0 :=
  rfl

/-- The unit point $I = (1, 0) \in \mathbb{R}^2$. -/
@[expose] def unitXPoint : EuclideanSpace ℝ (Fin 2) :=
  planarPoint 1 0

/-- Definitional unfolding of `unitXPoint`. -/
@[simp]
lemma unitXPoint_def : unitXPoint = planarPoint 1 0 :=
  rfl

/-- The opposite unit point $I^* = (-1, 0) \in \mathbb{R}^2$. -/
@[expose] def negUnitXPoint : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-1) 0

/-- Definitional unfolding of `negUnitXPoint`. -/
@[simp]
lemma negUnitXPoint_def : negUnitXPoint = planarPoint (-1) 0 :=
  rfl

/-- The vertical unit point $J = (0, 1) \in \mathbb{R}^2$. -/
@[expose] def unitYPoint : EuclideanSpace ℝ (Fin 2) :=
  planarPoint 0 1

/-- Definitional unfolding of `unitYPoint`. -/
@[simp]
lemma unitYPoint_def : unitYPoint = planarPoint 0 1 :=
  rfl

/-- Finite-step ruler-and-compass constructibility of a point `p` from a seed point set `P₀`
with empty background curves, defined via `EuclideanGeometry.ConstructibleWithinSteps`. -/
@[expose] def ConstructibleFrom (P₀ : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ k : ℕ, ConstructibleWithinSteps ∅ P₀ k {p}

/-- Definitional unfolding of `ConstructibleFrom`. -/
lemma constructibleFrom_def (P₀ : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    ConstructibleFrom P₀ p ↔ ∃ k : ℕ, ConstructibleWithinSteps ∅ P₀ k {p} :=
  Iff.rfl

/-- Characterization of `ConstructibleFrom`. -/
@[simp, grind =]
lemma constructibleFrom_iff {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    ConstructibleFrom P₀ p ↔ ∃ k : ℕ, ConstructibleWithinSteps ∅ P₀ k {p} :=
  Iff.rfl

/-- A planar point `p` is ruler-and-compass constructible from `{O, I}`. -/
@[expose] def ConstructiblePoint (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ConstructibleFrom {originPoint, unitXPoint} p

/-- Definitional unfolding of `ConstructiblePoint`. -/
lemma constructiblePoint_def (p : EuclideanSpace ℝ (Fin 2)) :
    ConstructiblePoint p ↔ ConstructibleFrom {originPoint, unitXPoint} p :=
  Iff.rfl

/-- Characterization of `ConstructiblePoint`. -/
@[simp, grind =]
lemma constructiblePoint_iff {p : EuclideanSpace ℝ (Fin 2)} :
    ConstructiblePoint p ↔ ConstructibleFrom {originPoint, unitXPoint} p :=
  Iff.rfl

/-- A real number `x` is ruler-and-compass constructible when `(x, 0)` is constructible. -/
@[expose] def ConstructibleReal (x : ℝ) : Prop :=
  ConstructiblePoint (planarPoint x 0)

/-- Definitional unfolding of `ConstructibleReal`. -/
lemma constructibleReal_def (x : ℝ) :
    ConstructibleReal x ↔ ConstructiblePoint (planarPoint x 0) :=
  Iff.rfl

/-- Characterization of `ConstructibleReal`. -/
@[simp, grind =]
lemma constructibleReal_iff {x : ℝ} :
    ConstructibleReal x ↔ ConstructiblePoint (planarPoint x 0) :=
  Iff.rfl

/-- A complex number `z` is ruler-and-compass constructible when `(z.re, z.im)` is
constructible. -/
@[expose] def ConstructibleComplex (z : ℂ) : Prop :=
  ConstructiblePoint (planarPoint z.re z.im)

/-- Definitional unfolding of `ConstructibleComplex`. -/
lemma constructibleComplex_def (z : ℂ) :
    ConstructibleComplex z ↔ ConstructiblePoint (planarPoint z.re z.im) :=
  Iff.rfl

/-- Characterization of `ConstructibleComplex`. -/
@[simp, grind =]
lemma constructibleComplex_iff {z : ℂ} :
    ConstructibleComplex z ↔ ConstructiblePoint (planarPoint z.re z.im) :=
  Iff.rfl

/-! ### Step-composition and intersection closure for `ConstructibleFrom` -/

/-- Any seed point `p ∈ P₀` is constructible from `P₀` in `0` steps. -/
theorem ConstructibleFrom.of_mem {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P₀) : ConstructibleFrom P₀ p :=
  ⟨0, constructibleWithinSteps_zero_iff.mpr (Set.singleton_subset_iff.mpr hp)⟩

private lemma isConstructionCurve_mono {S₁ S₂ C : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : S₁ ⊆ S₂) (hC : IsConstructionCurve S₁ C) : IsConstructionCurve S₂ C := by
  rw [isConstructionCurve_iff] at hC ⊢
  rcases hC with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨c, hc, p, hp, hcp, rfl⟩
  · exact Or.inl ⟨p, hsub hp, q, hsub hq, hpq, rfl⟩
  · exact Or.inr ⟨c, hsub hc, p, hsub hp, hcp, rfl⟩

private lemma isConstructibleState_union_base
    {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ Q : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState G P₀ k P 𝒞) :
    IsConstructibleState G (P₀ ∪ Q) k (P ∪ Q) 𝒞 := by
  induction h with
  | base => exact IsConstructibleState.base
  | @step m Pm 𝒞m C _ hC ih =>
    have hstep := IsConstructibleState.step ih (isConstructionCurve_mono subset_union_left hC)
    convert hstep using 1
    ext x
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro ((hxP | ⟨L, hL, hne, hxCL⟩) | hxQ)
      · exact Or.inl (Or.inl hxP)
      · exact Or.inr ⟨L, hL, hne, hxCL⟩
      · exact Or.inl (Or.inr hxQ)
    · rintro ((hxP | hxQ) | ⟨L, hL, hne, hxCL⟩)
      · exact Or.inl (Or.inl hxP)
      · exact Or.inr hxQ
      · exact Or.inl (Or.inr ⟨L, hL, hne, hxCL⟩)

/-- Monotonicity of `ConstructibleFrom` in the seed set. -/
theorem ConstructibleFrom.mono {P₀ P₁ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : P₀ ⊆ P₁)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ConstructibleFrom P₀ p) :
    ConstructibleFrom P₁ p := by
  obtain ⟨k, hk⟩ := hp
  rw [constructibleWithinSteps_iff] at hk
  obtain ⟨m, hm, P, 𝒞, hstate, hpP⟩ := hk
  have h1 : P₀ ∪ P₁ = P₁ := union_eq_right.mpr hsub
  have hstate' := isConstructibleState_union_base (Q := P₁) hstate
  rw [h1] at hstate'
  exact ⟨k, constructibleWithinSteps_iff.mpr
    ⟨m, hm, P ∪ P₁, 𝒞, hstate', hpP.trans subset_union_left⟩⟩

private lemma isConstructibleState_append_empty
    {P₀ P₁ : Set (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ}
    {𝒞₁ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₂ : Set (EuclideanSpace ℝ (Fin 2))} {𝒞₂ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h₁ : IsConstructibleState ∅ P₀ k₁ P₁ 𝒞₁)
    (h₂ : IsConstructibleState ∅ P₁ k₂ P₂ 𝒞₂) :
    ∃ P₂' 𝒞₂', IsConstructibleState ∅ P₀ (k₁ + k₂) P₂' 𝒞₂' ∧ P₂ ⊆ P₂' ∧ 𝒞₁ ∪ 𝒞₂ ⊆ 𝒞₂' := by
  induction h₂ with
  | base =>
    exact ⟨P₁, 𝒞₁, by simpa using h₁, Subset.rfl, by simp⟩
  | @step m Pm 𝒞m C _ hC ih =>
    obtain ⟨Pm', 𝒞m', hstate', hPsub, h𝒞sub⟩ := ih
    have hstep := IsConstructibleState.step hstate' (isConstructionCurve_mono hPsub hC)
    refine ⟨_, _, hstep, ?_, ?_⟩
    · intro x hx
      rcases hx with hxP | ⟨L, hL, hLC, hxCL⟩
      · exact Or.inl (hPsub hxP)
      · refine Or.inr ⟨L, ?_, hLC, hxCL⟩
        simp only [empty_union] at hL ⊢
        exact h𝒞sub (Or.inr hL)
    · intro L hL
      rcases hL with hL₁ | hL₂
      · exact mem_insert_of_mem _ (h𝒞sub (Or.inl hL₁))
      · rcases mem_insert_iff.mp hL₂ with rfl | hLm
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (h𝒞sub (Or.inr hLm))

/-- Adjoining a single constructible point to the seed set preserves constructibility. -/
theorem ConstructibleFrom.trans_singleton {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ConstructibleFrom P₀ a) (hb : ConstructibleFrom (insert a P₀) b) :
    ConstructibleFrom P₀ b := by
  obtain ⟨_, ha'⟩ := ha
  rw [constructibleWithinSteps_iff] at ha'
  obtain ⟨k₁, _, P₁, 𝒞₁, hstate₁, haP₁⟩ := ha'
  obtain ⟨_, hb'⟩ := hb
  rw [constructibleWithinSteps_iff] at hb'
  obtain ⟨k₂, _, P₂, 𝒞₂, hstate₂, hbP₂⟩ := hb'
  have hins : insert a P₀ ⊆ P₁ := insert_subset (haP₁ (mem_singleton a)) hstate₁.base_subset
  have hstate₂' := isConstructibleState_union_base (Q := P₁) hstate₂
  rw [union_eq_right.mpr hins] at hstate₂'
  obtain ⟨P₂', 𝒞₂', hstate', hPsub, _⟩ := isConstructibleState_append_empty hstate₁ hstate₂'
  exact ⟨k₁ + k₂, constructibleWithinSteps_iff.mpr
    ⟨k₁ + k₂, le_rfl, P₂', 𝒞₂', hstate', hbP₂.trans (subset_union_left.trans hPsub)⟩⟩

/-- Adjoining two constructible points to the seed set preserves constructibility. -/
theorem ConstructibleFrom.trans_pair {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : ConstructibleFrom P₀ a) (hb : ConstructibleFrom P₀ b)
    (hc : ConstructibleFrom ({a, b} ∪ P₀) c) :
    ConstructibleFrom P₀ c := by
  apply ha.trans_singleton
  apply (hb.mono (subset_insert a P₀)).trans_singleton
  refine hc.mono ?_
  intro x hx
  simp only [mem_insert_iff, mem_union, mem_singleton_iff] at hx ⊢
  tauto

/-- Adjoining three constructible points to the seed set preserves constructibility. -/
theorem ConstructibleFrom.trans_triple {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : ConstructibleFrom P₀ a) (hb : ConstructibleFrom P₀ b)
    (hc : ConstructibleFrom P₀ c) (hd : ConstructibleFrom ({a, b, c} ∪ P₀) d) :
    ConstructibleFrom P₀ d := by
  apply ha.trans_singleton
  apply (hb.mono (subset_insert a P₀)).trans_singleton
  apply (hc.mono ((subset_insert a P₀).trans (subset_insert b _))).trans_singleton
  refine hd.mono ?_
  intro x hx
  simp only [mem_insert_iff, mem_union, mem_singleton_iff] at hx ⊢
  tauto

/-- Adjoining four constructible points to the seed set preserves constructibility. -/
theorem ConstructibleFrom.trans_quad {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {a b c d e : EuclideanSpace ℝ (Fin 2)}
    (ha : ConstructibleFrom P₀ a) (hb : ConstructibleFrom P₀ b)
    (hc : ConstructibleFrom P₀ c) (hd : ConstructibleFrom P₀ d)
    (he : ConstructibleFrom ({a, b, c, d} ∪ P₀) e) :
    ConstructibleFrom P₀ e := by
  apply ha.trans_singleton
  apply (hb.mono (subset_insert a P₀)).trans_singleton
  apply (hc.mono ((subset_insert a P₀).trans (subset_insert b _))).trans_singleton
  apply (hd.mono (((subset_insert a P₀).trans (subset_insert b _)).trans
    (subset_insert c _))).trans_singleton
  refine he.mono ?_
  intro x hx
  simp only [mem_insert_iff, mem_union, mem_singleton_iff] at hx ⊢
  tauto

/-- Any intersection point of two distinct construction curves over `P₀` is constructible
from `P₀` in at most `2` steps. -/
theorem ConstructibleFrom.inter_curves {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hC₁ : IsConstructionCurve P₀ C₁) (hC₂ : IsConstructionCurve P₀ C₂)
    (hne : C₁ ≠ C₂) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C₁ ∩ C₂) :
    ConstructibleFrom P₀ x := by
  refine ⟨2, constructibleWithinSteps_two_iff.mpr ?_⟩
  refine Or.inr (Or.inr ⟨C₁, C₂, hC₁, isConstructionCurve_mono subset_union_left hC₂, ?_⟩)
  refine singleton_subset_iff.mpr (Or.inr ⟨C₁, ?_, hne, ⟨hx.2, hx.1⟩⟩)
  exact Or.inr (mem_singleton C₁)

/-- Intersection of two distinct constructible lines. -/
theorem ConstructibleFrom.inter_line_line {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {p₁ q₁ p₂ q₂ x : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : ConstructibleFrom P₀ p₁) (hq₁ : ConstructibleFrom P₀ q₁)
    (hp₂ : ConstructibleFrom P₀ p₂) (hq₂ : ConstructibleFrom P₀ q₂)
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (hne : rulerLine p₁ q₁ ≠ rulerLine p₂ q₂)
    (hx : x ∈ rulerLine p₁ q₁ ∩ rulerLine p₂ q₂) :
    ConstructibleFrom P₀ x := by
  apply ConstructibleFrom.trans_quad hp₁ hq₁ hp₂ hq₂
  refine ConstructibleFrom.inter_curves
    (isConstructionCurve_iff.mpr (Or.inl ⟨p₁, by simp, q₁, by simp, h₁, rfl⟩))
    (isConstructionCurve_iff.mpr (Or.inl ⟨p₂, by simp, q₂, by simp, h₂, rfl⟩))
    hne hx

/-- Intersection of a constructible line and a constructible circle. -/
theorem ConstructibleFrom.inter_line_circle {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {p q c r x : EuclideanSpace ℝ (Fin 2)}
    (hp : ConstructibleFrom P₀ p) (hq : ConstructibleFrom P₀ q)
    (hc : ConstructibleFrom P₀ c) (hr : ConstructibleFrom P₀ r)
    (hpq : p ≠ q) (hcr : c ≠ r)
    (hx : x ∈ rulerLine p q ∩ compassCircle c r) :
    ConstructibleFrom P₀ x := by
  apply ConstructibleFrom.trans_quad hp hq hc hr
  refine ConstructibleFrom.inter_curves
    (isConstructionCurve_iff.mpr (Or.inl ⟨p, by simp, q, by simp, hpq, rfl⟩))
    (isConstructionCurve_iff.mpr (Or.inr ⟨c, by simp, r, by simp, hcr, rfl⟩))
    (rulerLine_ne_compassCircle hpq) hx

/-- Intersection of two distinct constructible circles. -/
theorem ConstructibleFrom.inter_circle_circle {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {c₁ r₁ c₂ r₂ x : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : ConstructibleFrom P₀ c₁) (hr₁ : ConstructibleFrom P₀ r₁)
    (hc₂ : ConstructibleFrom P₀ c₂) (hr₂ : ConstructibleFrom P₀ r₂)
    (h₁ : c₁ ≠ r₁) (h₂ : c₂ ≠ r₂) (hne : compassCircle c₁ r₁ ≠ compassCircle c₂ r₂)
    (hx : x ∈ compassCircle c₁ r₁ ∩ compassCircle c₂ r₂) :
    ConstructibleFrom P₀ x := by
  apply ConstructibleFrom.trans_quad hc₁ hr₁ hc₂ hr₂
  refine ConstructibleFrom.inter_curves
    (isConstructionCurve_iff.mpr (Or.inr ⟨c₁, by simp, r₁, by simp, h₁, rfl⟩))
    (isConstructionCurve_iff.mpr (Or.inr ⟨c₂, by simp, r₂, by simp, h₂, rfl⟩))
    hne hx

/-! ### Seed points, perpendiculars, parallels, and coordinate operations -/

private lemma planarPoint_ne_of_fst {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    planarPoint x₁ y₁ ≠ planarPoint x₂ y₂ := by
  intro heq
  exact h (planarPoint_inj.mp heq).1

private lemma planarPoint_ne_of_snd {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    planarPoint x₁ y₁ ≠ planarPoint x₂ y₂ := by
  intro heq
  exact h (planarPoint_inj.mp heq).2

private lemma compassCircle_ne_of_center_ne {c₁ c₂ p : EuclideanSpace ℝ (Fin 2)}
    (hc : c₁ ≠ c₂) (hcp : c₁ ≠ p) :
    compassCircle c₁ p ≠ compassCircle c₂ p := by
  intro heq
  set dx : ℝ := p 0 - c₁ 0
  set dy : ℝ := p 1 - c₁ 1
  set ux : ℝ := c₂ 0 - c₁ 0
  set uy : ℝ := c₂ 1 - c₁ 1
  have hq1 : planarPoint (c₁ 0 - dx) (c₁ 1 - dy) ∈ compassCircle c₁ p := by
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, dx, dy]
    ring
  have hq2 : planarPoint (c₁ 0 - dy) (c₁ 1 + dx) ∈ compassCircle c₁ p := by
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, dx, dy]
    ring
  rw [heq, mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq] at hq1 hq2
  simp only [planarPoint_apply_zero, planarPoint_apply_one] at hq1 hq2
  have hdot : dx * ux + dy * uy = 0 := by
    have : (c₁ 0 - dx - c₂ 0) ^ 2 + (c₁ 1 - dy - c₂ 1) ^ 2 -
        ((c₂ 0 - p 0) ^ 2 + (c₂ 1 - p 1) ^ 2) = 4 * (dx * ux + dy * uy) := by
      dsimp [dx, dy, ux, uy]; ring
    linarith
  have hcross : dy * ux - dx * uy = 0 := by
    have : (c₁ 0 - dy - c₂ 0) ^ 2 + (c₁ 1 + dx - c₂ 1) ^ 2 -
        ((c₂ 0 - p 0) ^ 2 + (c₂ 1 - p 1) ^ 2) =
        2 * (dx * ux + dy * uy) + 2 * (dy * ux - dx * uy) := by
      dsimp [dx, dy, ux, uy]; ring
    linarith
  have hprod : (dx ^ 2 + dy ^ 2) * (ux ^ 2 + uy ^ 2) = 0 := by
    calc (dx ^ 2 + dy ^ 2) * (ux ^ 2 + uy ^ 2)
        = (dx * ux + dy * uy) ^ 2 + (dy * ux - dx * uy) ^ 2 := by ring
      _ = 0 := by rw [hdot, hcross]; ring
  have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
    by_contra h0
    push Not at h0
    have hdx : dx = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg dx, sq_nonneg dy])
    have hdy : dy = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg dx, sq_nonneg dy])
    apply hcp
    ext i
    fin_cases i <;> dsimp
    · dsimp [dx] at hdx; linarith
    · dsimp [dy] at hdy; linarith
  have hu0 : ux ^ 2 + uy ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hd_pos.ne'
  have hux : ux = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg ux, sq_nonneg uy])
  have huy : uy = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg ux, sq_nonneg uy])
  apply hc
  ext i
  fin_cases i <;> dsimp
  · dsimp [ux] at hux; linarith
  · dsimp [uy] at huy; linarith

/-- The origin `O = (0, 0)` is constructible. -/
theorem constructiblePoint_origin : ConstructiblePoint originPoint :=
  ConstructibleFrom.of_mem (by simp)

/-- The unit point `I = (1, 0)` is constructible. -/
theorem constructiblePoint_unitX : ConstructiblePoint unitXPoint :=
  ConstructibleFrom.of_mem (by simp)

/-- The opposite unit point `I* = (-1, 0)` is constructible from any seed set containing `O` and
`I`. -/
theorem constructibleFrom_negUnitX {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint) :
    ConstructibleFrom P₀ negUnitXPoint := by
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  refine ConstructibleFrom.inter_line_circle hO hI hO hI hO_ne_I hO_ne_I ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hO_ne_I]
    simp
  · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp

/-- The opposite unit point `I* = (-1, 0)` is constructible. -/
theorem constructiblePoint_negUnitX : ConstructiblePoint negUnitXPoint :=
  constructibleFrom_negUnitX constructiblePoint_origin constructiblePoint_unitX

/-- The vertical unit point `J = (0, 1)` is constructible from any seed set containing `O` and
`I`. -/
theorem constructibleFrom_unitY {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint) :
    ConstructibleFrom P₀ unitYPoint := by
  have hIstar : ConstructibleFrom P₀ negUnitXPoint := constructibleFrom_negUnitX hO hI
  have hIstar_ne_I : negUnitXPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  have hC_ne : compassCircle negUnitXPoint unitXPoint ≠ compassCircle unitXPoint negUnitXPoint := by
    intro heq
    have hp : negUnitXPoint ∈ compassCircle negUnitXPoint unitXPoint := by
      rw [heq]
      exact snd_mem_compassCircle _ _
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq] at hp
    simp at hp
    norm_num at hp
  let topY : EuclideanSpace ℝ (Fin 2) := planarPoint 0 (√3)
  have htopY : ConstructibleFrom P₀ topY := by
    refine ConstructibleFrom.inter_circle_circle
      hIstar hI hI hIstar hIstar_ne_I hIstar_ne_I.symm hC_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp [topY, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp [topY, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
  have hO_ne_topY : originPoint ≠ topY :=
    planarPoint_ne_of_snd (by have : 0 < √3 := Real.sqrt_pos.mpr (by norm_num); linarith)
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  refine ConstructibleFrom.inter_line_circle hO htopY hO hI hO_ne_topY hO_ne_I ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hO_ne_topY]
    simp [topY]
  · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp

/-- The vertical unit point `J = (0, 1)` is constructible. -/
theorem constructiblePoint_unitY : ConstructiblePoint unitYPoint :=
  constructibleFrom_unitY constructiblePoint_origin constructiblePoint_unitX

/-- Construction of `(a + b, 0)` from `(a, 0)` and `(b, 0)` relative to `P₀`. -/
theorem constructibleFrom_real_add {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {a b : ℝ} (ha : ConstructibleFrom P₀ (planarPoint a 0))
    (hb : ConstructibleFrom P₀ (planarPoint b 0)) :
    ConstructibleFrom P₀ (planarPoint (a + b) 0) := by
  by_cases hb0 : b = 0
  · simpa [hb0] using ha
  by_cases ha0 : a = 0
  · simpa [ha0] using hb
  by_cases hab : a = -b
  · have : a + b = 0 := by linarith
    simpa [this] using hO
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  have hb_ne_O : planarPoint b 0 ≠ originPoint := planarPoint_ne_of_fst hb0
  have h2b : ConstructibleFrom P₀ (planarPoint (2 * b) 0) := by
    refine ConstructibleFrom.inter_line_circle hO hI hb hO hO_ne_I hb_ne_O ⟨?_, ?_⟩
    · rw [mem_rulerLine_iff_det hO_ne_I]
      simp
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp
      ring
  by_cases heq_ab : a = b
  · subst heq_ab
    simpa [two_mul] using h2b
  · let P : EuclideanSpace ℝ (Fin 2) := planarPoint a 0
    let Q : EuclideanSpace ℝ (Fin 2) := planarPoint b 0
    have hPQ : P ≠ Q := planarPoint_ne_of_fst heq_ab
    have hCPQ_ne : compassCircle P Q ≠ compassCircle Q P := by
      intro heq
      have hP : P ∈ compassCircle P Q := by
        rw [heq]
        exact snd_mem_compassCircle Q P
      rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq] at hP
      simp only [P, Q, planarPoint_apply_zero, planarPoint_apply_one, sub_self, zero_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at hP
      exact heq_ab (sub_eq_zero.mp (sq_eq_zero_iff.mp hP.symm))
    let y₀ : ℝ := √3 / 2 * (b - a)
    have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.mpr (Ne.symm heq_ab))
    let M₁ : EuclideanSpace ℝ (Fin 2) := planarPoint ((a + b) / 2) y₀
    let M₂ : EuclideanSpace ℝ (Fin 2) := planarPoint ((a + b) / 2) (-y₀)
    have hM₁ : ConstructibleFrom P₀ M₁ := by
      refine ConstructibleFrom.inter_circle_circle ha hb hb ha hPQ hPQ.symm hCPQ_ne ⟨?_, ?_⟩
      · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
        simp only [M₁, y₀, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc ((a + b) / 2 - a) ^ 2 + (√3 / 2 * (b - a)) ^ 2
            = ((b - a) / 2) ^ 2 + (√3 : ℝ) ^ 2 / 4 * (b - a) ^ 2 := by ring
          _ = ((b - a) / 2) ^ 2 + 3 / 4 * (b - a) ^ 2 := by rw [h3]
          _ = (a - b) ^ 2 + 0 ^ 2 := by ring
      · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
        simp only [M₁, y₀, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc ((a + b) / 2 - b) ^ 2 + (√3 / 2 * (b - a)) ^ 2
            = ((b - a) / 2) ^ 2 + (√3 : ℝ) ^ 2 / 4 * (b - a) ^ 2 := by ring
          _ = ((b - a) / 2) ^ 2 + 3 / 4 * (b - a) ^ 2 := by rw [h3]
          _ = (b - a) ^ 2 + 0 ^ 2 := by ring
    have hM₂ : ConstructibleFrom P₀ M₂ := by
      refine ConstructibleFrom.inter_circle_circle ha hb hb ha hPQ hPQ.symm hCPQ_ne ⟨?_, ?_⟩
      · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
        simp only [M₂, y₀, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc ((a + b) / 2 - a) ^ 2 + (-(√3 / 2 * (b - a))) ^ 2
            = ((b - a) / 2) ^ 2 + (√3 : ℝ) ^ 2 / 4 * (b - a) ^ 2 := by ring
          _ = ((b - a) / 2) ^ 2 + 3 / 4 * (b - a) ^ 2 := by rw [h3]
          _ = (a - b) ^ 2 + 0 ^ 2 := by ring
      · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
        simp only [M₂, y₀, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc ((a + b) / 2 - b) ^ 2 + (-(√3 / 2 * (b - a))) ^ 2
            = ((b - a) / 2) ^ 2 + (√3 : ℝ) ^ 2 / 4 * (b - a) ^ 2 := by ring
          _ = ((b - a) / 2) ^ 2 + 3 / 4 * (b - a) ^ 2 := by rw [h3]
          _ = (b - a) ^ 2 + 0 ^ 2 := by ring
    have hM12 : M₁ ≠ M₂ := planarPoint_ne_of_snd (by intro h; apply hy₀_ne; linarith)
    have hperp_ne : rulerLine M₁ M₂ ≠ rulerLine originPoint unitXPoint := by
      intro heq
      have hO' : originPoint ∈ rulerLine M₁ M₂ := heq ▸ left_mem_rulerLine _ _
      rw [mem_rulerLine_iff_det hM12] at hO'
      simp only [M₁, M₂, originPoint_def, planarPoint_apply_zero, planarPoint_apply_one,
        zero_sub] at hO'
      have hprod : (a + b) * y₀ = 0 := by linear_combination hO'
      rcases mul_eq_zero.mp hprod with hab' | hy0
      · exact hab (by linarith)
      · exact hy₀_ne hy0
    have hmid : ConstructibleFrom P₀ (planarPoint ((a + b) / 2) 0) := by
      refine ConstructibleFrom.inter_line_line hM₁ hM₂ hO hI hM12 hO_ne_I hperp_ne ⟨?_, ?_⟩
      · rw [mem_rulerLine_iff_det hM12]
        simp [M₁, M₂]
      · rw [mem_rulerLine_iff_det hO_ne_I]
        simp
    have hmid_ne_O : planarPoint ((a + b) / 2) 0 ≠ originPoint :=
      planarPoint_ne_of_fst (by intro h; apply hab; linarith)
    refine ConstructibleFrom.inter_line_circle hO hI hmid hO hO_ne_I hmid_ne_O ⟨?_, ?_⟩
    · rw [mem_rulerLine_iff_det hO_ne_I]
      simp
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp
      ring

/-- Construction of `(a + b, 0)` from `(a, 0)` and `(b, 0)` via the perpendicular bisector
midpoint reflection in the plane. -/
theorem constructibleReal_add {a b : ℝ} (ha : ConstructibleReal a) (hb : ConstructibleReal b) :
    ConstructibleReal (a + b) :=
  constructibleFrom_real_add constructiblePoint_origin constructiblePoint_unitX ha hb

/-- Negation `(-a, 0)` from `(a, 0)` relative to `P₀`. -/
theorem constructibleFrom_real_neg {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {a : ℝ} (ha : ConstructibleFrom P₀ (planarPoint a 0)) :
    ConstructibleFrom P₀ (planarPoint (-a) 0) := by
  by_cases ha0 : a = 0
  · simpa [ha0] using hO
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  refine ConstructibleFrom.inter_line_circle
    hO hI hO ha hO_ne_I (planarPoint_ne_of_fst (Ne.symm ha0)) ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hO_ne_I]
    simp
  · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp

/-- Negation `-a` of a constructible real number `a` is constructible. -/
theorem constructibleReal_neg {a : ℝ} (ha : ConstructibleReal a) : ConstructibleReal (-a) :=
  constructibleFrom_real_neg constructiblePoint_origin constructiblePoint_unitX ha

/-- Subtraction `(a - b, 0)` from `(a, 0)` and `(b, 0)` relative to `P₀`. -/
theorem constructibleFrom_real_sub {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {a b : ℝ} (ha : ConstructibleFrom P₀ (planarPoint a 0))
    (hb : ConstructibleFrom P₀ (planarPoint b 0)) :
    ConstructibleFrom P₀ (planarPoint (a - b) 0) := by
  rw [sub_eq_add_neg]
  exact constructibleFrom_real_add hO hI ha (constructibleFrom_real_neg hO hI hb)

/-- Subtraction `a - b` of constructible real numbers is constructible. -/
theorem constructibleReal_sub {a b : ℝ} (ha : ConstructibleReal a) (hb : ConstructibleReal b) :
    ConstructibleReal (a - b) :=
  constructibleFrom_real_sub constructiblePoint_origin constructiblePoint_unitX ha hb

/-! ### Coordinate projections, RAT quadratic roots, square roots, and Thales field operations -/

/-- Lifting `(y, 0)` to `(0, y)` on the vertical axis relative to `P₀`. -/
theorem constructibleFrom_zero_y {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {y : ℝ} (hy : ConstructibleFrom P₀ (planarPoint y 0)) :
    ConstructibleFrom P₀ (planarPoint 0 y) := by
  by_cases hy0 : y = 0
  · simpa [hy0] using hO
  have hJ : ConstructibleFrom P₀ unitYPoint := constructibleFrom_unitY hO hI
  have hO_ne_J : originPoint ≠ unitYPoint := planarPoint_ne_of_snd (by norm_num)
  refine ConstructibleFrom.inter_line_circle
    hO hJ hO hy hO_ne_J (planarPoint_ne_of_fst (Ne.symm hy0)) ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hO_ne_J]
    simp
  · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp

/-- Lifting a constructible real `y` to `(0, y)` on the vertical axis. -/
theorem constructiblePoint_zero_y {y : ℝ} (hy : ConstructibleReal y) :
    ConstructiblePoint (planarPoint 0 y) :=
  constructibleFrom_zero_y constructiblePoint_origin constructiblePoint_unitX hy

/-- Projecting `(0, y)` on the vertical axis to `(y, 0)` relative to `P₀`. -/
theorem constructibleFrom_real_of_zero_y {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {y : ℝ} (hy : ConstructibleFrom P₀ (planarPoint 0 y)) :
    ConstructibleFrom P₀ (planarPoint y 0) := by
  by_cases hy0 : y = 0
  · simpa [hy0] using hO
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  refine ConstructibleFrom.inter_line_circle
    hO hI hO hy hO_ne_I (planarPoint_ne_of_snd (Ne.symm hy0)) ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hO_ne_I]
    simp
  · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp

/-- Projecting a point `(0, y)` on the vertical axis to `(y, 0)` on the horizontal axis. -/
theorem constructibleReal_of_zero_y {y : ℝ} (hy : ConstructiblePoint (planarPoint 0 y)) :
    ConstructibleReal y :=
  constructibleFrom_real_of_zero_y constructiblePoint_origin constructiblePoint_unitX hy

/-- Combining `(x, 0)` and `(0, y)` into `(x, y)` relative to `P₀`. -/
theorem constructibleFrom_of_coords {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {x y : ℝ} (hx : ConstructibleFrom P₀ (planarPoint x 0))
    (hy : ConstructibleFrom P₀ (planarPoint y 0)) :
    ConstructibleFrom P₀ (planarPoint x y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using constructibleFrom_zero_y hO hI hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hxm1 : ConstructibleFrom P₀ (planarPoint (x - 1) 0) := constructibleFrom_real_sub hO hI hx hI
  have hxp1 : ConstructibleFrom P₀ (planarPoint (x + 1) 0) := constructibleFrom_real_add hO hI hx hI
  have hxm_ne : planarPoint (x - 1) 0 ≠ planarPoint (x + 1) 0 :=
    planarPoint_ne_of_fst (by linarith)
  have hCx_ne : compassCircle (planarPoint (x - 1) 0) (planarPoint (x + 1) 0) ≠
      compassCircle (planarPoint (x + 1) 0) (planarPoint (x - 1) 0) := by
    intro heq
    have hp : planarPoint (x - 1) 0 ∈
        compassCircle (planarPoint (x - 1) 0) (planarPoint (x + 1) 0) := by
      rw [heq]
      exact snd_mem_compassCircle _ _
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq] at hp
    simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_self, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at hp
    have : x - 1 - (x + 1) = 0 := sq_eq_zero_iff.mp hp.symm
    linarith
  have hx_top : ConstructibleFrom P₀ (planarPoint x (√3)) := by
    refine ConstructibleFrom.inter_circle_circle hxm1 hxp1 hxp1 hxm1
      hxm_ne hxm_ne.symm hCx_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (x - (x - 1)) ^ 2 + (√3) ^ 2 = 1 + 3 := by rw [h3]; ring
        _ = (x - 1 - (x + 1)) ^ 2 + 0 ^ 2 := by ring
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (x - (x + 1)) ^ 2 + (√3) ^ 2 = 1 + 3 := by rw [h3]; ring
        _ = (x + 1 - (x - 1)) ^ 2 + 0 ^ 2 := by ring
  have hx_bot : ConstructibleFrom P₀ (planarPoint x (-√3)) := by
    refine ConstructibleFrom.inter_circle_circle hxm1 hxp1 hxp1 hxm1
      hxm_ne hxm_ne.symm hCx_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (x - (x - 1)) ^ 2 + (-√3) ^ 2 = 1 + 3 := by linear_combination h3
        _ = (x - 1 - (x + 1)) ^ 2 + 0 ^ 2 := by ring
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (x - (x + 1)) ^ 2 + (-√3) ^ 2 = 1 + 3 := by linear_combination h3
        _ = (x + 1 - (x - 1)) ^ 2 + 0 ^ 2 := by ring
  have hym1 : ConstructibleFrom P₀ (planarPoint 0 (y - 1)) :=
    constructibleFrom_zero_y hO hI (constructibleFrom_real_sub hO hI hy hI)
  have hyp1 : ConstructibleFrom P₀ (planarPoint 0 (y + 1)) :=
    constructibleFrom_zero_y hO hI (constructibleFrom_real_add hO hI hy hI)
  have hym_ne : planarPoint 0 (y - 1) ≠ planarPoint 0 (y + 1) :=
    planarPoint_ne_of_snd (by linarith)
  have hCy_ne : compassCircle (planarPoint 0 (y - 1)) (planarPoint 0 (y + 1)) ≠
      compassCircle (planarPoint 0 (y + 1)) (planarPoint 0 (y - 1)) := by
    intro heq
    have hp : planarPoint 0 (y - 1) ∈
        compassCircle (planarPoint 0 (y - 1)) (planarPoint 0 (y + 1)) := by
      rw [heq]
      exact snd_mem_compassCircle _ _
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq] at hp
    simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_self, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add] at hp
    have : y - 1 - (y + 1) = 0 := sq_eq_zero_iff.mp hp.symm
    linarith
  have hy_right : ConstructibleFrom P₀ (planarPoint (√3) y) := by
    refine ConstructibleFrom.inter_circle_circle hym1 hyp1 hyp1 hym1
      hym_ne hym_ne.symm hCy_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (√3) ^ 2 + (y - (y - 1)) ^ 2 = 3 + 1 := by rw [h3]; ring
        _ = 0 ^ 2 + (y - 1 - (y + 1)) ^ 2 := by ring
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (√3) ^ 2 + (y - (y + 1)) ^ 2 = 3 + 1 := by rw [h3]; ring
        _ = 0 ^ 2 + (y + 1 - (y - 1)) ^ 2 := by ring
  have hy_left : ConstructibleFrom P₀ (planarPoint (-√3) y) := by
    refine ConstructibleFrom.inter_circle_circle hym1 hyp1 hyp1 hym1
      hym_ne hym_ne.symm hCy_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (-√3) ^ 2 + (y - (y - 1)) ^ 2 = 3 + 1 := by linear_combination h3
        _ = 0 ^ 2 + (y - 1 - (y + 1)) ^ 2 := by ring
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
      calc (-√3) ^ 2 + (y - (y + 1)) ^ 2 = 3 + 1 := by linear_combination h3
        _ = 0 ^ 2 + (y + 1 - (y - 1)) ^ 2 := by ring
  have hv_ne : planarPoint x (√3) ≠ planarPoint x (-√3) :=
    planarPoint_ne_of_snd (by linarith)
  have hh_ne : planarPoint (√3) y ≠ planarPoint (-√3) y :=
    planarPoint_ne_of_fst (by linarith)
  have hL_ne : rulerLine (planarPoint x (√3)) (planarPoint x (-√3)) ≠
      rulerLine (planarPoint (√3) y) (planarPoint (-√3) y) := by
    intro heq
    have hpt : planarPoint x (√3) ∈ rulerLine (planarPoint (√3) y) (planarPoint (-√3) y) :=
      heq ▸ left_mem_rulerLine _ _
    rw [mem_rulerLine_iff_det hh_ne] at hpt
    simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_self, mul_zero] at hpt
    have : √3 = y := by
      have hmul : (√3 - y) * (-√3 - √3) = 0 := hpt.symm
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact sub_eq_zero.mp h1
      · linarith
    have hpt2 : planarPoint x (-√3) ∈ rulerLine (planarPoint (√3) y) (planarPoint (-√3) y) :=
      heq ▸ right_mem_rulerLine _ _
    rw [mem_rulerLine_iff_det hh_ne] at hpt2
    simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_self, mul_zero] at hpt2
    have hmul2 : (-√3 - y) * (-√3 - √3) = 0 := hpt2.symm
    rcases mul_eq_zero.mp hmul2 with h1 | h2
    · linarith
    · linarith
  refine ConstructibleFrom.inter_line_line hx_top hx_bot hy_right hy_left hv_ne hh_ne hL_ne ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hv_ne]
    simp
  · rw [mem_rulerLine_iff_det hh_ne]
    simp

/-- Combining constructible coordinates `(x, 0)` and `(0, y)` into `(x, y)` by intersecting
the vertical line through `(x, 0)` and the horizontal line through `(0, y)`. -/
theorem constructiblePoint_of_coords {x y : ℝ}
    (hx : ConstructibleReal x) (hy : ConstructibleReal y) :
    ConstructiblePoint (planarPoint x y) :=
  constructibleFrom_of_coords constructiblePoint_origin constructiblePoint_unitX hx hy

/-- First coordinate projection `(p 0, 0)` of a point constructible from `P₀`. -/
theorem constructibleFrom_real_fst {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ConstructibleFrom P₀ p) :
    ConstructibleFrom P₀ (planarPoint (p 0) 0) := by
  by_cases hy0 : p 1 = 0
  · have heq : planarPoint (p 0) 0 = p := by
      ext i
      fin_cases i <;> simp [hy0]
    simpa [heq] using hp
  have hp_refl : ConstructibleFrom P₀ (planarPoint (p 0) (-p 1)) := by
    have hO_ne_p : originPoint ≠ p := by
      intro h
      have h1 := congr_arg (fun q ↦ q 1) h
      simp at h1
      exact hy0 h1.symm
    have hI_ne_p : unitXPoint ≠ p := by
      intro h
      have h1 := congr_arg (fun q ↦ q 1) h
      simp at h1
      exact hy0 h1.symm
    have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
    have hC_ne : compassCircle originPoint p ≠ compassCircle unitXPoint p :=
      compassCircle_ne_of_center_ne hO_ne_I hO_ne_p
    refine ConstructibleFrom.inter_circle_circle hO hp hI hp hO_ne_p hI_ne_p hC_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp
      ring
  have hp_ne_refl : p ≠ planarPoint (p 0) (-p 1) := by
    intro h
    have : p 1 = -p 1 := by simpa using congr_arg (fun q ↦ q 1) h
    apply hy0
    linarith
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  have hL_ne : rulerLine p (planarPoint (p 0) (-p 1)) ≠ rulerLine originPoint unitXPoint := by
    intro heq
    have hp_on : p ∈ rulerLine originPoint unitXPoint := heq ▸ left_mem_rulerLine _ _
    rw [mem_rulerLine_iff_det hO_ne_I] at hp_on
    simp at hp_on
    exact hy0 hp_on.symm
  refine ConstructibleFrom.inter_line_line hp hp_refl hO hI hp_ne_refl hO_ne_I hL_ne ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hp_ne_refl]
    simp
  · rw [mem_rulerLine_iff_det hO_ne_I]
    simp

/-- The first coordinate of a constructible planar point is a constructible real. -/
theorem constructibleReal_fst {p : EuclideanSpace ℝ (Fin 2)} (hp : ConstructiblePoint p) :
    ConstructibleReal (p 0) :=
  constructibleFrom_real_fst constructiblePoint_origin constructiblePoint_unitX hp

/-- Second coordinate projection `(p 1, 0)` of a point constructible from `P₀`. -/
theorem constructibleFrom_real_snd {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ConstructibleFrom P₀ p) :
    ConstructibleFrom P₀ (planarPoint (p 1) 0) := by
  by_cases hx0 : p 0 = 0
  · have heq : planarPoint 0 (p 1) = p := by
      ext i
      fin_cases i <;> simp [hx0]
    exact constructibleFrom_real_of_zero_y hO hI (by convert hp using 1)
  have hJ : ConstructibleFrom P₀ unitYPoint := constructibleFrom_unitY hO hI
  have hp_refl : ConstructibleFrom P₀ (planarPoint (-p 0) (p 1)) := by
    have hO_ne_p : originPoint ≠ p := by
      intro h
      have h0 := congr_arg (fun q ↦ q 0) h
      simp at h0
      exact hx0 h0.symm
    have hJ_ne_p : unitYPoint ≠ p := by
      intro h
      have h0 := congr_arg (fun q ↦ q 0) h
      simp at h0
      exact hx0 h0.symm
    have hO_ne_J : originPoint ≠ unitYPoint := planarPoint_ne_of_snd (by norm_num)
    have hC_ne : compassCircle originPoint p ≠ compassCircle unitYPoint p :=
      compassCircle_ne_of_center_ne hO_ne_J hO_ne_p
    refine ConstructibleFrom.inter_circle_circle hO hp hJ hp hO_ne_p hJ_ne_p hC_ne ⟨?_, ?_⟩
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp
    · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
      simp
      ring
  have hp_ne_refl : p ≠ planarPoint (-p 0) (p 1) := by
    intro h
    have : p 0 = -p 0 := by simpa using congr_arg (fun q ↦ q 0) h
    apply hx0
    linarith
  have hO_ne_J : originPoint ≠ unitYPoint := planarPoint_ne_of_snd (by norm_num)
  have hL_ne : rulerLine p (planarPoint (-p 0) (p 1)) ≠ rulerLine originPoint unitYPoint := by
    intro heq
    have hp_on : p ∈ rulerLine originPoint unitYPoint := heq ▸ left_mem_rulerLine _ _
    rw [mem_rulerLine_iff_det hO_ne_J] at hp_on
    have hx0' : p 0 = 0 := by simpa using hp_on
    exact hx0 hx0'
  have h0y : ConstructibleFrom P₀ (planarPoint 0 (p 1)) := by
    refine ConstructibleFrom.inter_line_line hp hp_refl hO hJ hp_ne_refl hO_ne_J hL_ne ⟨?_, ?_⟩
    · rw [mem_rulerLine_iff_det hp_ne_refl]
      simp
    · rw [mem_rulerLine_iff_det hO_ne_J]
      simp
  exact constructibleFrom_real_of_zero_y hO hI h0y

/-- The second coordinate of a constructible planar point is a constructible real. -/
theorem constructibleReal_snd {p : EuclideanSpace ℝ (Fin 2)} (hp : ConstructiblePoint p) :
    ConstructibleReal (p 1) :=
  constructibleFrom_real_snd constructiblePoint_origin constructiblePoint_unitX hp

/-- Characterization of `ConstructibleFrom P₀ p` in terms of Cartesian coordinates. -/
theorem constructibleFrom_iff_coords {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {p : EuclideanSpace ℝ (Fin 2)} :
    ConstructibleFrom P₀ p ↔
      ConstructibleFrom P₀ (planarPoint (p 0) 0) ∧
        ConstructibleFrom P₀ (planarPoint (p 1) 0) := by
  refine ⟨fun hp ↦ ⟨constructibleFrom_real_fst hO hI hp, constructibleFrom_real_snd hO hI hp⟩,
    fun ⟨hx, hy⟩ ↦ ?_⟩
  have heq : planarPoint (p 0) (p 1) = p := by
    ext i
    fin_cases i <;> simp
  exact heq ▸ constructibleFrom_of_coords hO hI hx hy

/-- Characterization of `ConstructiblePoint` in terms of its two Cartesian coordinates. -/
theorem constructiblePoint_iff_coords {p : EuclideanSpace ℝ (Fin 2)} :
    ConstructiblePoint p ↔ ConstructibleReal (p 0) ∧ ConstructibleReal (p 1) :=
  constructibleFrom_iff_coords constructiblePoint_origin constructiblePoint_unitX

/-- **Right-Angled Trapezium (RAT) quadratic root construction** relative to `P₀`:
if `(p, 0), (q, 0)` are constructible from `P₀`, then every real root `x` of `x^2 + p x + q = 0`
is constructible from `P₀`. -/
theorem constructibleFrom_real_rat_roots {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {p q x : ℝ} (hp : ConstructibleFrom P₀ (planarPoint p 0))
    (hq : ConstructibleFrom P₀ (planarPoint q 0)) (hroot : x ^ 2 + p * x + q = 0) :
    ConstructibleFrom P₀ (planarPoint x 0) := by
  suffices hy : ConstructibleFrom P₀ (planarPoint (-x) 0) by
    simpa using constructibleFrom_real_neg hO hI hy
  set y : ℝ := -x
  have hy_root : y ^ 2 - p * y + q = 0 := by
    dsimp [y]
    linear_combination hroot
  have hJ : ConstructibleFrom P₀ unitYPoint := constructibleFrom_unitY hO hI
  have hhalf_any : ∀ a : ℝ, ConstructibleFrom P₀ (planarPoint a 0) →
      ConstructibleFrom P₀ (planarPoint (a / 2) 0) := by
    intro a ha
    by_cases ha0 : a = 0
    · have h0 : a / 2 = 0 := by simp [ha0]
      rw [h0]
      exact hO
    have ha1 : ConstructibleFrom P₀ (planarPoint a 1) :=
      constructibleFrom_of_coords hO hI ha hI
    have hJ_ne_a0 : unitYPoint ≠ planarPoint a 0 := planarPoint_ne_of_snd (by norm_num)
    have hO_ne_a1 : originPoint ≠ planarPoint a 1 := planarPoint_ne_of_snd (by norm_num)
    have hL1_ne : rulerLine unitYPoint (planarPoint a 0) ≠
        rulerLine originPoint (planarPoint a 1) := by
      intro heq
      have hO' : originPoint ∈ rulerLine unitYPoint (planarPoint a 0) :=
        heq ▸ left_mem_rulerLine _ _
      rw [mem_rulerLine_iff_det hJ_ne_a0] at hO'
      have ha0' : a = 0 := by simpa using hO'
      exact ha0 ha0'
    have hmid_pt : ConstructibleFrom P₀ (planarPoint (a / 2) (1 / 2)) := by
      refine ConstructibleFrom.inter_line_line
        hJ ha hO ha1 hJ_ne_a0 hO_ne_a1 hL1_ne ⟨?_, ?_⟩
      · rw [mem_rulerLine_iff_det hJ_ne_a0]
        simp
        ring
      · rw [mem_rulerLine_iff_det hO_ne_a1]
        simp
        ring
    have hneg1 : ConstructibleFrom P₀ (planarPoint (-1) 0) := by
      simpa using constructibleFrom_real_neg hO hI hI
    have haneg1 : ConstructibleFrom P₀ (planarPoint a (-1)) :=
      constructibleFrom_of_coords hO hI ha hneg1
    have h0neg1 : ConstructibleFrom P₀ (planarPoint 0 (-1)) :=
      constructibleFrom_zero_y hO hI hneg1
    have h0n1_ne_a0 : planarPoint 0 (-1) ≠ planarPoint a 0 := planarPoint_ne_of_snd (by norm_num)
    have hO_ne_an1 : originPoint ≠ planarPoint a (-1) := planarPoint_ne_of_snd (by norm_num)
    have hL2_ne : rulerLine (planarPoint 0 (-1)) (planarPoint a 0) ≠
        rulerLine originPoint (planarPoint a (-1)) := by
      intro heq
      have hO' : originPoint ∈ rulerLine (planarPoint 0 (-1)) (planarPoint a 0) :=
        heq ▸ left_mem_rulerLine _ _
      rw [mem_rulerLine_iff_det h0n1_ne_a0] at hO'
      have ha0' : 0 = a := by simpa using hO'
      exact ha0 ha0'.symm
    have hmid_neg : ConstructibleFrom P₀ (planarPoint (a / 2) (-1 / 2)) := by
      refine ConstructibleFrom.inter_line_line
        h0neg1 ha hO haneg1 h0n1_ne_a0 hO_ne_an1 hL2_ne ⟨?_, ?_⟩
      · rw [mem_rulerLine_iff_det h0n1_ne_a0]
        simp
        ring
      · rw [mem_rulerLine_iff_det hO_ne_an1]
        simp
        ring
    have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
    have hm1_ne_m2 : planarPoint (a / 2) (1 / 2) ≠ planarPoint (a / 2) (-1 / 2) :=
      planarPoint_ne_of_snd (by norm_num)
    have hvert_ne : rulerLine (planarPoint (a / 2) (1 / 2)) (planarPoint (a / 2) (-1 / 2)) ≠
        rulerLine originPoint unitXPoint := by
      intro heq
      have htop : planarPoint (a / 2) (1 / 2) ∈ rulerLine originPoint unitXPoint :=
        heq ▸ left_mem_rulerLine _ _
      rw [mem_rulerLine_iff_det hO_ne_I] at htop
      simp at htop
    refine ConstructibleFrom.inter_line_line hmid_pt hmid_neg
      hO hI hm1_ne_m2 hO_ne_I hvert_ne ⟨?_, ?_⟩
    · rw [mem_rulerLine_iff_det hm1_ne_m2]
      simp
    · rw [mem_rulerLine_iff_det hO_ne_I]
      simp
  let M : EuclideanSpace ℝ (Fin 2) := planarPoint (p / 2) ((1 + q) / 2)
  have hM : ConstructibleFrom P₀ M :=
    constructibleFrom_of_coords hO hI (hhalf_any p hp)
      (hhalf_any (1 + q) (constructibleFrom_real_add hO hI hI hq))
  by_cases hM_eq_J : M = unitYPoint
  · have hp0 : p / 2 = 0 := (planarPoint_inj.mp hM_eq_J).1
    have hq1 : (1 + q) / 2 = 1 := (planarPoint_inj.mp hM_eq_J).2
    have hp' : p = 0 := by linarith
    have hq' : q = 1 := by linarith
    rw [hp', hq'] at hy_root
    nlinarith [sq_nonneg y]
  have hO_ne_I : originPoint ≠ unitXPoint := planarPoint_ne_of_fst (by norm_num)
  refine ConstructibleFrom.inter_line_circle hO hI hM hJ hO_ne_I hM_eq_J ⟨?_, ?_⟩
  · rw [mem_rulerLine_iff_det hO_ne_I]
    simp
  · rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp only [M, unitYPoint_def, planarPoint_apply_zero, planarPoint_apply_one, zero_sub]
    linear_combination hy_root

/-- **Right-Angled Trapezium (RAT) quadratic root construction** (Section 2, Fig. 2):
if $p, q \in \mathbb{R}$ are constructible and $p^2 - 4q \ge 0$, then every real root $x$ of
$x^2 + p x + q = 0$ is constructible. -/
theorem constructibleReal_rat_roots {p q x : ℝ}
    (hp : ConstructibleReal p) (hq : ConstructibleReal q)
    (hroot : x ^ 2 + p * x + q = 0) :
    ConstructibleReal x :=
  constructibleFrom_real_rat_roots constructiblePoint_origin constructiblePoint_unitX hp hq hroot

/-- **Square root construction** relative to `P₀`. -/
theorem constructibleFrom_real_sqrt {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ConstructibleFrom P₀ (planarPoint r 0)) :
    ConstructibleFrom P₀ (planarPoint (√r) 0) := by
  refine constructibleFrom_real_rat_roots hO hI hO (constructibleFrom_real_neg hO hI hr) ?_
  rw [Real.sq_sqrt hr0]
  ring

/-- **Square root construction** (Section 2 & Section 3.2): if $r \ge 0$ is constructible, then
$\sqrt{r}$ is constructible. -/
theorem constructibleReal_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr : ConstructibleReal r) :
    ConstructibleReal (√r) :=
  constructibleFrom_real_sqrt constructiblePoint_origin constructiblePoint_unitX hr0 hr

/-- **Thales multiplication** relative to `P₀`. -/
theorem constructibleFrom_real_mul {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {a b : ℝ} (ha : ConstructibleFrom P₀ (planarPoint a 0))
    (hb : ConstructibleFrom P₀ (planarPoint b 0)) :
    ConstructibleFrom P₀ (planarPoint (a * b) 0) := by
  by_cases ha0 : a = 0
  · simpa [ha0] using hO
  by_cases hb0 : b = 0
  · simpa [hb0] using hO
  have ha1 : ConstructibleFrom P₀ (planarPoint a 1) :=
    constructibleFrom_of_coords hO hI ha hI
  have h0b : ConstructibleFrom P₀ (planarPoint 0 b) := constructibleFrom_zero_y hO hI hb
  have h1b : ConstructibleFrom P₀ (planarPoint 1 b) :=
    constructibleFrom_of_coords hO hI hI hb
  have hO_ne_a1 : originPoint ≠ planarPoint a 1 := planarPoint_ne_of_snd (by norm_num)
  have h0b_ne_1b : planarPoint 0 b ≠ planarPoint 1 b := planarPoint_ne_of_fst (by norm_num)
  have hL_ne : rulerLine originPoint (planarPoint a 1) ≠
      rulerLine (planarPoint 0 b) (planarPoint 1 b) := by
    intro heq
    have hO' : originPoint ∈ rulerLine (planarPoint 0 b) (planarPoint 1 b) :=
      heq ▸ left_mem_rulerLine _ _
    rw [mem_rulerLine_iff_det h0b_ne_1b] at hO'
    have hb0' : b = 0 := by simpa using hO'
    exact hb0 hb0'
  have hab_pt : ConstructibleFrom P₀ (planarPoint (a * b) b) := by
    refine ConstructibleFrom.inter_line_line
      hO ha1 h0b h1b hO_ne_a1 h0b_ne_1b hL_ne ⟨?_, ?_⟩
    · rw [mem_rulerLine_iff_det hO_ne_a1]
      simp
      ring
    · rw [mem_rulerLine_iff_det h0b_ne_1b]
      simp
  simpa using constructibleFrom_real_fst hO hI hab_pt

/-- **Thales multiplication** (Section 2 & Section 3.2): the product $a b$ of constructible real
numbers is constructible. -/
theorem constructibleReal_mul {a b : ℝ} (ha : ConstructibleReal a) (hb : ConstructibleReal b) :
    ConstructibleReal (a * b) :=
  constructibleFrom_real_mul constructiblePoint_origin constructiblePoint_unitX ha hb

/-- **Thales division** relative to `P₀` (`b ≠ 0`). -/
theorem constructibleFrom_real_div {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {a b : ℝ} (ha : ConstructibleFrom P₀ (planarPoint a 0))
    (hb : ConstructibleFrom P₀ (planarPoint b 0)) (hb0 : b ≠ 0) :
    ConstructibleFrom P₀ (planarPoint (a / b) 0) := by
  by_cases ha0 : a = 0
  · simpa [ha0] using hO
  have hJ : ConstructibleFrom P₀ unitYPoint := constructibleFrom_unitY hO hI
  have hab : ConstructibleFrom P₀ (planarPoint a b) := constructibleFrom_of_coords hO hI ha hb
  have h11 : ConstructibleFrom P₀ (planarPoint 1 1) :=
    constructibleFrom_of_coords hO hI hI hI
  have hO_ne_ab : originPoint ≠ planarPoint a b := planarPoint_ne_of_snd (Ne.symm hb0)
  have hJ_ne_11 : unitYPoint ≠ planarPoint 1 1 := planarPoint_ne_of_fst (by norm_num)
  have hL_ne : rulerLine originPoint (planarPoint a b) ≠
      rulerLine unitYPoint (planarPoint 1 1) := by
    intro heq
    have hO' : originPoint ∈ rulerLine unitYPoint (planarPoint 1 1) :=
      heq ▸ left_mem_rulerLine _ _
    rw [mem_rulerLine_iff_det hJ_ne_11] at hO'
    simp at hO'
  have hdiv_pt : ConstructibleFrom P₀ (planarPoint (a / b) 1) := by
    refine ConstructibleFrom.inter_line_line
      hO hab hJ h11 hO_ne_ab hJ_ne_11 hL_ne ⟨?_, ?_⟩
    · rw [mem_rulerLine_iff_det hO_ne_ab]
      simp only [originPoint_def, planarPoint_apply_zero, planarPoint_apply_one, sub_zero, one_mul]
      exact div_mul_cancel₀ _ hb0
    · rw [mem_rulerLine_iff_det hJ_ne_11]
      simp
  simpa using constructibleFrom_real_fst hO hI hdiv_pt

/-- **Thales division** (Section 2 & Section 3.2): for constructible reals $a, b$ with $b \ne 0$,
the quotient $a / b$ is constructible. -/
theorem constructibleReal_div {a b : ℝ} (ha : ConstructibleReal a) (hb : ConstructibleReal b)
    (hb0 : b ≠ 0) : ConstructibleReal (a / b) :=
  constructibleFrom_real_div constructiblePoint_origin constructiblePoint_unitX ha hb hb0

/-- Every rational number is a constructible real number. -/
theorem constructibleReal_rat (q : ℚ) : ConstructibleReal (q : ℝ) := by
  have hnat : ∀ n : ℕ, ConstructibleReal (n : ℝ) := by
    intro n
    induction n with
    | zero => simpa using constructiblePoint_origin
    | succ n ih =>
      simpa [Nat.cast_succ] using constructibleReal_add ih constructiblePoint_unitX
  have hint : ∀ z : ℤ, ConstructibleReal (z : ℝ) := by
    intro z
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simpa using hnat n
    · simpa using constructibleReal_neg (hnat n)
  rw [Rat.cast_def]
  exact constructibleReal_div (hint q.num) (hnat q.den) (Nat.cast_ne_zero.mpr q.den_ne_zero)

/-! ### Complex arithmetic, polar coordinates, and folding segments onto the lemniscate -/

/-- Characterization of `ConstructibleComplex z` via real and imaginary parts. -/
theorem constructibleComplex_iff_re_im {z : ℂ} :
    ConstructibleComplex z ↔ ConstructibleReal z.re ∧ ConstructibleReal z.im := by
  rw [constructibleComplex_iff, constructiblePoint_iff_coords]
  simp

/-- Every rational complex number is constructible. -/
theorem constructibleComplex_rat (q : ℚ) : ConstructibleComplex (q : ℂ) :=
  constructibleComplex_iff_re_im.mpr
    ⟨by simpa using constructibleReal_rat q, by simpa using constructiblePoint_origin⟩

/-- The imaginary unit `i` is constructible. -/
theorem constructibleComplex_I : ConstructibleComplex Complex.I :=
  constructibleComplex_iff_re_im.mpr
    ⟨by simpa using constructiblePoint_origin, by simpa using constructiblePoint_unitX⟩

/-- Sum of two constructible complex numbers is constructible. -/
theorem constructibleComplex_add {z w : ℂ}
    (hz : ConstructibleComplex z) (hw : ConstructibleComplex w) :
    ConstructibleComplex (z + w) := by
  obtain ⟨hzr, hzi⟩ := constructibleComplex_iff_re_im.mp hz
  obtain ⟨hwr, hwi⟩ := constructibleComplex_iff_re_im.mp hw
  exact constructibleComplex_iff_re_im.mpr
    ⟨by simpa using constructibleReal_add hzr hwr, by simpa using constructibleReal_add hzi hwi⟩

/-- Negation of a constructible complex number is constructible. -/
theorem constructibleComplex_neg {z : ℂ} (hz : ConstructibleComplex z) :
    ConstructibleComplex (-z) := by
  obtain ⟨hzr, hzi⟩ := constructibleComplex_iff_re_im.mp hz
  exact constructibleComplex_iff_re_im.mpr
    ⟨by simpa using constructibleReal_neg hzr, by simpa using constructibleReal_neg hzi⟩

/-- Difference of two constructible complex numbers is constructible. -/
theorem constructibleComplex_sub {z w : ℂ}
    (hz : ConstructibleComplex z) (hw : ConstructibleComplex w) :
    ConstructibleComplex (z - w) := by
  rw [sub_eq_add_neg]
  exact constructibleComplex_add hz (constructibleComplex_neg hw)

/-- Complex conjugate of a constructible complex number is constructible. -/
theorem constructibleComplex_conj {z : ℂ} (hz : ConstructibleComplex z) :
    ConstructibleComplex (starRingEnd ℂ z) := by
  obtain ⟨hzr, hzi⟩ := constructibleComplex_iff_re_im.mp hz
  exact constructibleComplex_iff_re_im.mpr
    ⟨by simpa using hzr, by simpa using constructibleReal_neg hzi⟩

/-- Product of two constructible complex numbers is constructible. -/
theorem constructibleComplex_mul {z w : ℂ}
    (hz : ConstructibleComplex z) (hw : ConstructibleComplex w) :
    ConstructibleComplex (z * w) := by
  obtain ⟨hzr, hzi⟩ := constructibleComplex_iff_re_im.mp hz
  obtain ⟨hwr, hwi⟩ := constructibleComplex_iff_re_im.mp hw
  refine constructibleComplex_iff_re_im.mpr ⟨?_, ?_⟩
  · simpa [Complex.mul_re] using
      constructibleReal_sub (constructibleReal_mul hzr hwr) (constructibleReal_mul hzi hwi)
  · simpa [Complex.mul_im] using
      constructibleReal_add (constructibleReal_mul hzr hwi) (constructibleReal_mul hzi hwr)

/-- Quotient of two constructible complex numbers (`w ≠ 0`) is constructible. -/
theorem constructibleComplex_div {z w : ℂ}
    (hz : ConstructibleComplex z) (hw : ConstructibleComplex w) (hw0 : w ≠ 0) :
    ConstructibleComplex (z / w) := by
  have hzw := constructibleComplex_mul hz (constructibleComplex_conj hw)
  obtain ⟨hnum_r, hnum_i⟩ := constructibleComplex_iff_re_im.mp hzw
  obtain ⟨hwr, hwi⟩ := constructibleComplex_iff_re_im.mp hw
  have hnsq : ConstructibleReal (Complex.normSq w) := by
    rw [Complex.normSq_apply]
    exact constructibleReal_add (constructibleReal_mul hwr hwr) (constructibleReal_mul hwi hwi)
  have hnsq_ne : Complex.normSq w ≠ 0 := (Complex.normSq_pos.mpr hw0).ne'
  refine constructibleComplex_iff_re_im.mpr ⟨?_, ?_⟩
  · convert constructibleReal_div hnum_r hnsq hnsq_ne using 2
    simp only [Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  · convert constructibleReal_div hnum_i hnsq hnsq_ne using 2
    simp only [Complex.div_im, Complex.normSq_apply, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring

/-- The modulus `‖z‖` of a constructible complex number is a constructible real. -/
theorem constructibleComplex_norm {z : ℂ} (hz : ConstructibleComplex z) :
    ConstructibleReal ‖z‖ := by
  obtain ⟨hzr, hzi⟩ := constructibleComplex_iff_re_im.mp hz
  have hsq : ConstructibleReal (z.re ^ 2 + z.im ^ 2) := by
    simpa [sq] using
      constructibleReal_add (constructibleReal_mul hzr hzr) (constructibleReal_mul hzi hzi)
  have hnorm : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  rw [hnorm]
  exact constructibleReal_sqrt (by positivity) hsq

/-- Principal complex square root of `z : ℂ` in the closed right half-plane. -/
@[expose] noncomputable def complexSqrt (z : ℂ) : ℂ :=
  ⟨√((‖z‖ + z.re) / 2),
    if 0 ≤ z.im then √((‖z‖ - z.re) / 2) else -√((‖z‖ - z.re) / 2)⟩

/-- Definitional unfolding of `complexSqrt`. -/
lemma complexSqrt_def (z : ℂ) :
    complexSqrt z = ⟨√((‖z‖ + z.re) / 2),
      if 0 ≤ z.im then √((‖z‖ - z.re) / 2) else -√((‖z‖ - z.re) / 2)⟩ :=
  rfl

/-- Real part of `complexSqrt z` is nonnegative. -/
lemma complexSqrt_re_nonneg (z : ℂ) : 0 ≤ (complexSqrt z).re :=
  Real.sqrt_nonneg _

/-- Squaring `complexSqrt z` recovers `z`. -/
theorem complexSqrt_sq (z : ℂ) : complexSqrt z ^ 2 = z := by
  have hre_nn : 0 ≤ (‖z‖ + z.re) / 2 := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have him_nn : 0 ≤ (‖z‖ - z.re) / 2 := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).2]
  have hre_sq : (√((‖z‖ + z.re) / 2)) ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt hre_nn
  have him_sq : (√((‖z‖ - z.re) / 2)) ^ 2 = (‖z‖ - z.re) / 2 := Real.sq_sqrt him_nn
  have hprod_sq : (2 * √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2)) ^ 2 = z.im ^ 2 := by
    calc (2 * √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2)) ^ 2
        = 4 * (√((‖z‖ + z.re) / 2)) ^ 2 * (√((‖z‖ - z.re) / 2)) ^ 2 := by ring
      _ = 4 * ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) := by rw [hre_sq, him_sq]
      _ = ‖z‖ ^ 2 - z.re ^ 2 := by ring
      _ = (z.re ^ 2 + z.im ^ 2) - z.re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ = z.im ^ 2 := by ring
  refine Complex.ext_iff.mpr ⟨?_, ?_⟩
  · simp only [sq, Complex.mul_re, complexSqrt_def]
    split_ifs <;> linarith [hre_sq, him_sq]
  · simp only [sq, Complex.mul_im, complexSqrt_def]
    split_ifs with him
    · have hprod_nn : 0 ≤ 2 * √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) := by positivity
      have heq : 2 * √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = z.im :=
        (sq_eq_sq₀ hprod_nn him).mp hprod_sq
      linarith
    · push Not at him
      have hprod_nn : 0 ≤ 2 * √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) := by positivity
      have heq : 2 * √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = -z.im :=
        (sq_eq_sq₀ hprod_nn (by linarith)).mp (by linear_combination hprod_sq)
      linarith

/-- `complexSqrt z` is constructible whenever `z` is constructible. -/
theorem constructibleComplex_complexSqrt {z : ℂ} (hz : ConstructibleComplex z) :
    ConstructibleComplex (complexSqrt z) := by
  obtain ⟨hzr, _⟩ := constructibleComplex_iff_re_im.mp hz
  have hnorm := constructibleComplex_norm hz
  have htwo : ConstructibleReal 2 := by
    convert constructibleReal_add constructiblePoint_unitX constructiblePoint_unitX using 2
    norm_num
  have hre_sq : 0 ≤ (‖z‖ + z.re) / 2 := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have him_sq : 0 ≤ (‖z‖ - z.re) / 2 := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).2]
  have hre_c : ConstructibleReal (√((‖z‖ + z.re) / 2)) :=
    constructibleReal_sqrt hre_sq
      (constructibleReal_div (constructibleReal_add hnorm hzr) htwo (by norm_num))
  have him_c : ConstructibleReal (√((‖z‖ - z.re) / 2)) :=
    constructibleReal_sqrt him_sq
      (constructibleReal_div (constructibleReal_sub hnorm hzr) htwo (by norm_num))
  refine constructibleComplex_iff_re_im.mpr ⟨hre_c, ?_⟩
  rw [complexSqrt_def]
  dsimp only
  split_ifs
  · exact him_c
  · exact constructibleReal_neg him_c

/-- **Polar coordinate construction** (Section 2 & Section 3.2): if $r \in \mathbb{R}$ and
$\cos\theta, \sin\theta \in \mathbb{R}$ are constructible, then $r_\theta = (r\cos\theta,
r\sin\theta)$ is constructible. -/
theorem constructiblePoint_polar {r θ : ℝ}
    (hr : ConstructibleReal r) (hcos : ConstructibleReal (Real.cos θ))
    (hsin : ConstructibleReal (Real.sin θ)) :
    ConstructiblePoint (polarLemniscatePoint r θ) := by
  rw [polarLemniscatePoint_def]
  exact constructiblePoint_of_coords (constructibleReal_mul hr hcos) (constructibleReal_mul hr hsin)

/-- **Folding a radius onto the Bernoulli lemniscate** (Section 2.1, Step 3, Fig. 6,
and Section 3.2, Step 7, Fig. 14): given any constructible real $r \in [-1, 1]$,
there is a constructible point $p \in \mathbb{R}^2$ on the Bernoulli lemniscate at distance
$|r|$ from the origin with $p_0 \ge 0$, $p_1 \ge 0$, and $p_0^2 + p_1^2 = r^2$. -/
theorem constructiblePoint_fold_onto_lemniscate {r : ℝ} (hr : ConstructibleReal r)
    (hr_le : |r| ≤ 1) :
    ∃ p : EuclideanSpace ℝ (Fin 2),
      ConstructiblePoint p ∧ p ∈ lemniscateSet ∧ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧
        p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
  have hr2_le : r ^ 2 ≤ 1 := by
    have h1 : |r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr_le 2
    rwa [sq_abs, one_pow] at h1
  have hr4_le : r ^ 4 ≤ r ^ 2 := by
    calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr2_le (sq_nonneg r)
      _ = r ^ 2 := mul_one _
  have hr2_c : ConstructibleReal (r ^ 2) := by
    simpa [sq] using constructibleReal_mul hr hr
  have hr4_c : ConstructibleReal (r ^ 4) := by
    have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    rw [this]
    exact constructibleReal_mul hr2_c hr2_c
  have htwo : ConstructibleReal 2 := by
    convert constructibleReal_add constructiblePoint_unitX constructiblePoint_unitX using 2
    norm_num
  set x : ℝ := √((r ^ 2 + r ^ 4) / 2)
  set y : ℝ := √((r ^ 2 - r ^ 4) / 2)
  have hx_c : ConstructibleReal x :=
    constructibleReal_sqrt (by positivity)
      (constructibleReal_div (constructibleReal_add hr2_c hr4_c) htwo (by norm_num))
  have hy_c : ConstructibleReal y :=
    constructibleReal_sqrt (by linarith)
      (constructibleReal_div (constructibleReal_sub hr2_c hr4_c) htwo (by norm_num))
  refine ⟨planarPoint x y, constructiblePoint_of_coords hx_c hy_c, ?_, ?_, ?_, ?_⟩
  · rw [mem_lemniscateSet_iff]
    simp only [planarPoint_apply_zero, planarPoint_apply_one]
    have hx2 : x ^ 2 = (r ^ 2 + r ^ 4) / 2 := Real.sq_sqrt (by positivity)
    have hy2 : y ^ 2 = (r ^ 2 - r ^ 4) / 2 := Real.sq_sqrt (by linarith)
    rw [hx2, hy2]
    ring
  · simp only [planarPoint_apply_zero]
    exact Real.sqrt_nonneg _
  · simp only [planarPoint_apply_one]
    exact Real.sqrt_nonneg _
  · simp only [planarPoint_apply_zero, planarPoint_apply_one]
    have hx2 : x ^ 2 = (r ^ 2 + r ^ 4) / 2 := Real.sq_sqrt (by positivity)
    have hy2 : y ^ 2 = (r ^ 2 - r ^ 4) / 2 := Real.sq_sqrt (by linarith)
    rw [hx2, hy2]
    ring

end Papers.arxiv_2410_14349
