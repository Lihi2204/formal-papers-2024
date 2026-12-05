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

public import Papers.arxiv_2411_18655.AxisSegments

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extraction Theorems for Axis-Parallel Rays in 2D

This module formalizes Section 3.3 (`main.tex:272-332`) of Arjun Agarwal and Sayan Bandyapadhyay,
*Extraction Theorems With Small Extraction Numbers* (`arXiv:2411.18655`).

## Main definitions

* `Papers.arxiv_2411_18655.RayOrientation`: the four axis-parallel ray orientations (`east` = 1,
  `west` = 2, `north` = 3, `south` = 4; `main.tex:274-275`).
* `Papers.arxiv_2411_18655.AxisRay`: an axis-parallel ray in `EuclideanSpace ℝ (Fin 2)` with
  orientation and starting point `(x, y)`.
* `Papers.arxiv_2411_18655.HasAtMostRayTypes`: predicate expressing that a finite ray family
  uses at most `i` orientations (`main.tex:276`).
* `Papers.arxiv_2411_18655.type3LowerRays` and `kBoxRays`: explicit tight lower-bound
  configurations for type-3 (`3k` rays, `main.tex:305`) and type-4 (`4k^2` rays, `main.tex:326`).

## Main results

* `Papers.arxiv_2411_18655.type2Rays_proper_two_coloring`: Lemma 3 (`\label{lem:type2ray}`,
  `main.tex:278-280`).
* `Papers.arxiv_2411_18655.type3Rays_proper_three_coloring`: Lemma 4 (`\label{lem:type3ray}`,
  `main.tex:292-294`).
* `Papers.arxiv_2411_18655.type4Rays_proper_four_coloring`: Lemma 5 (`\label{lem:type4ray}`,
  `main.tex:314-316`).
* `Papers.arxiv_2411_18655.type3LowerRays_extract_card_le`: independence/extraction bound
  $|I| \le k + 1$ for the $3k$-ray type-3 lower-bound family (`main.tex:305`).
* `Papers.arxiv_2411_18655.kBoxRays_extract_card_le`: independence/extraction bound
  $|I| \le k^2 + 3k$ for the $4k^2$-ray type-4 lower-bound family (`main.tex:326`).
* `Papers.arxiv_2411_18655.extraction_theorem_axisRays`: Theorem (`\label{thm:typeiray}`,
  `main.tex:330-332`) — axis-parallel rays of type `i` (`1 < i ≤ 4`) admit an extraction number of
  `i`, and no `α < i` suffices.
-/

public section

namespace Papers.arxiv_2411_18655

/-- The four axis-parallel ray orientations (`main.tex:274-275`):
`east` (orientation 1, `+x`), `west` (orientation 2, `-x`),
`north` (orientation 3, `+y`), and `south` (orientation 4, `-y`). -/
inductive RayOrientation where
  /-- Orientation 1: parallel to the $x$-axis, unbounded toward $+\infty$. -/
  | east
  /-- Orientation 2: parallel to the $x$-axis, unbounded toward $-\infty$. -/
  | west
  /-- Orientation 3: parallel to the $y$-axis, unbounded toward $+\infty$. -/
  | north
  /-- Orientation 4: parallel to the $y$-axis, unbounded toward $-\infty$. -/
  | south
  deriving DecidableEq

/-- An axis-parallel ray in $\mathbb{R}^2$ specified by its orientation and starting endpoint
`(x, y)`. -/
@[ext]
structure AxisRay where
  /-- Direction in which the ray is unbounded. -/
  orientation : RayOrientation
  /-- First coordinate of the starting point. -/
  x : ℝ
  /-- Second coordinate of the starting point. -/
  y : ℝ

/-- Underlying point set of an axis-parallel ray in `EuclideanSpace ℝ (Fin 2)`. -/
def AxisRay.toSet (r : AxisRay) : Set (EuclideanSpace ℝ (Fin 2)) :=
  match r.orientation with
  | .east => { p | p 1 = r.y ∧ r.x ≤ p 0 }
  | .west => { p | p 1 = r.y ∧ p 0 ≤ r.x }
  | .north => { p | p 0 = r.x ∧ r.y ≤ p 1 }
  | .south => { p | p 0 = r.x ∧ p 1 ≤ r.y }

/-- Membership in an east-pointing ray. -/
@[simp]
lemma AxisRay.mem_east_iff {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (AxisRay.mk .east x y).toSet ↔ p 1 = y ∧ x ≤ p 0 :=
  Iff.rfl

/-- Membership in a west-pointing ray. -/
@[simp]
lemma AxisRay.mem_west_iff {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (AxisRay.mk .west x y).toSet ↔ p 1 = y ∧ p 0 ≤ x :=
  Iff.rfl

/-- Membership in a north-pointing ray. -/
@[simp]
lemma AxisRay.mem_north_iff {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (AxisRay.mk .north x y).toSet ↔ p 0 = x ∧ y ≤ p 1 :=
  Iff.rfl

/-- Membership in a south-pointing ray. -/
@[simp]
lemma AxisRay.mem_south_iff {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (AxisRay.mk .south x y).toSet ↔ p 0 = x ∧ p 1 ≤ y :=
  Iff.rfl

/-- A finite set `ℛ` of rays has at most `i` orientation types (`main.tex:276`). -/
def HasAtMostRayTypes (ℛ : Finset AxisRay) (i : ℕ) : Prop :=
  (ℛ.image AxisRay.orientation).card ≤ i

/-- Semantic characterization of `HasAtMostRayTypes`. -/
lemma hasAtMostRayTypes_iff {ℛ : Finset AxisRay} {i : ℕ} :
    HasAtMostRayTypes ℛ i ↔ (ℛ.image AxisRay.orientation).card ≤ i :=
  Iff.rfl

/-- Supporting line coordinate of a ray (`y` for horizontal, `x` for vertical). -/
private def AxisRay.lineCoord (r : AxisRay) : ℝ :=
  match r.orientation with
  | .east | .west => r.y
  | .north | .south => r.x

/-- Extremal key coordinate minimized by the dominating ray in each collinear same-orientation
fiber: smaller `keyCoord` means a larger ray. -/
private def AxisRay.keyCoord (r : AxisRay) : ℝ :=
  match r.orientation with
  | .east => r.x
  | .west => -r.x
  | .north => r.y
  | .south => -r.y

private lemma AxisRay.ext_of_line_key {r₁ r₂ : AxisRay}
    (ho : r₁.orientation = r₂.orientation)
    (hl : r₁.lineCoord = r₂.lineCoord)
    (hk : r₁.keyCoord = r₂.keyCoord) : r₁ = r₂ := by
  cases r₁ with | mk o₁ x₁ y₁ =>
  cases r₂ with | mk o₂ x₂ y₂ =>
  dsimp only at ho
  subst ho
  cases o₁ <;> simp only [AxisRay.lineCoord, AxisRay.keyCoord] at hl hk
  · exact AxisRay.ext rfl hk hl
  · exact AxisRay.ext rfl (by linarith) hl
  · exact AxisRay.ext rfl hl hk
  · exact AxisRay.ext rfl hl (by linarith)

private lemma AxisRay.lineCoord_eq_of_mem {r₁ r₂ : AxisRay} {p : EuclideanSpace ℝ (Fin 2)}
    (ho : r₁.orientation = r₂.orientation) (hp₁ : p ∈ r₁.toSet) (hp₂ : p ∈ r₂.toSet) :
    r₁.lineCoord = r₂.lineCoord := by
  cases r₁ with | mk o₁ x₁ y₁ =>
  cases r₂ with | mk o₂ x₂ y₂ =>
  dsimp only at ho
  subst ho
  cases o₁ <;> simp only [AxisRay.toSet, Set.mem_ofPred_eq, AxisRay.lineCoord] at hp₁ hp₂ ⊢
  · exact hp₁.1.symm.trans hp₂.1
  · exact hp₁.1.symm.trans hp₂.1
  · exact hp₁.1.symm.trans hp₂.1
  · exact hp₁.1.symm.trans hp₂.1

private lemma AxisRay.subset_of_keyCoord_le {r₁ r₂ : AxisRay}
    (ho : r₁.orientation = r₂.orientation) (hl : r₁.lineCoord = r₂.lineCoord)
    (hk : r₁.keyCoord ≤ r₂.keyCoord) : r₂.toSet ⊆ r₁.toSet := by
  cases r₁ with | mk o₁ x₁ y₁ =>
  cases r₂ with | mk o₂ x₂ y₂ =>
  dsimp only at ho
  subst ho
  intro p hp
  cases o₁ <;> simp only [AxisRay.toSet, Set.mem_ofPred_eq, AxisRay.lineCoord,
    AxisRay.keyCoord] at hl hk hp ⊢
  · exact ⟨hp.1.trans hl.symm, le_trans hk hp.2⟩
  · exact ⟨hp.1.trans hl.symm, by linarith⟩
  · exact ⟨hp.1.trans hl.symm, le_trans hk hp.2⟩
  · exact ⟨hp.1.trans hl.symm, by linarith⟩

/-- A ray `r ∈ ℛ` is *dominating* in `ℛ` if it contains every collinear ray of the same
orientation in `ℛ` (`main.tex:283`). -/
private def IsDominatingRay (ℛ : Finset AxisRay) (r : AxisRay) : Prop :=
  r ∈ ℛ ∧ ∀ r' ∈ ℛ, r'.orientation = r.orientation → r'.lineCoord = r.lineCoord →
    r.keyCoord ≤ r'.keyCoord

private lemma exists_dominatingRay (ℛ : Finset AxisRay) {r : AxisRay} (hr : r ∈ ℛ) :
    ∃ d ∈ ℛ, IsDominatingRay ℛ d ∧ d.orientation = r.orientation ∧
      d.lineCoord = r.lineCoord ∧ r.toSet ⊆ d.toSet := by
  classical
  let fiber := ℛ.filter (fun r' ↦ r'.orientation = r.orientation ∧ r'.lineCoord = r.lineCoord)
  have hfiber : fiber.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, rfl, rfl⟩⟩
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image fiber AxisRay.keyCoord hfiber
  rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_o, hd_l⟩
  refine ⟨d, hd_mem, ⟨hd_mem, fun r' hr' ho' hl' ↦ ?_⟩, hd_o, hd_l, ?_⟩
  · exact hmin r' (Finset.mem_filter.mpr ⟨hr', ho'.trans hd_o, hl'.trans hd_l⟩)
  · exact AxisRay.subset_of_keyCoord_le hd_o hd_l
      (hmin r (Finset.mem_filter.mpr ⟨hr, rfl, rfl⟩))

private lemma isDominatingRay_unique {ℛ : Finset AxisRay} {d₁ d₂ : AxisRay}
    (h1 : IsDominatingRay ℛ d₁) (h2 : IsDominatingRay ℛ d₂)
    (ho : d₁.orientation = d₂.orientation) (hl : d₁.lineCoord = d₂.lineCoord) : d₁ = d₂ :=
  AxisRay.ext_of_line_key ho hl
    (le_antisymm (h1.2 d₂ h2.1 ho.symm hl.symm) (h2.2 d₁ h1.1 ho hl))

/-- Two distinct rays of the same orientation sharing a point `p` always include a dominating ray
and a non-dominating ray of the same orientation covering `p`. -/
private lemma exists_dom_and_nondom_of_same_orientation (ℛ : Finset AxisRay)
    {r₁ r₂ : AxisRay} (hr₁ : r₁ ∈ ℛ) (hr₂ : r₂ ∈ ℛ) (hne : r₁ ≠ r₂)
    (ho : r₁.orientation = r₂.orientation) {p : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p ∈ r₁.toSet) (hp₂ : p ∈ r₂.toSet) :
    ∃ d ∈ ℛ, ∃ r ∈ ℛ, d.orientation = r₁.orientation ∧ r.orientation = r₁.orientation ∧
      IsDominatingRay ℛ d ∧ ¬ IsDominatingRay ℛ r ∧ p ∈ d.toSet ∧ p ∈ r.toSet := by
  obtain ⟨d, hd_mem, hd_dom, hd_o, hd_l, hd_sub⟩ := exists_dominatingRay ℛ hr₁
  have hl12 : r₁.lineCoord = r₂.lineCoord := AxisRay.lineCoord_eq_of_mem ho hp₁ hp₂
  by_cases h1 : r₁ = d
  · refine ⟨d, hd_mem, r₂, hr₂, hd_o, ho.symm, hd_dom, ?_, hd_sub hp₁, hp₂⟩
    intro h2_dom
    have heq := isDominatingRay_unique h2_dom hd_dom (ho.symm.trans hd_o.symm)
      (hl12.symm.trans hd_l.symm)
    exact hne (h1.trans heq.symm)
  · refine ⟨d, hd_mem, r₁, hr₁, hd_o, rfl, hd_dom, ?_, hd_sub hp₁, hp₁⟩
    intro h1_dom
    exact h1 (isDominatingRay_unique h1_dom hd_dom hd_o.symm hd_l.symm)

/-- **Lemma 3 (`\label{lem:type2ray}`, `main.tex:278-280`)** (orientation-pair form):
any finite set `ℛ` of rays using only orientations `o₁, o₂` admits a proper 2-coloring of
$H(\mathcal{R})$. -/
theorem type2Rays_proper_two_coloring_of_subset (ℛ : Finset AxisRay)
    (o₁ o₂ : RayOrientation) (hsub : ∀ r ∈ ℛ, r.orientation = o₁ ∨ r.orientation = o₂) :
    ∃ φ : AxisRay → Fin 2, (inducedHypergraph ℛ AxisRay.toSet).IsProperColoring φ := by
  classical
  let φ : AxisRay → Fin 2 := fun r ↦
    if r.orientation = o₁ then
      if IsDominatingRay ℛ r then 0 else 1
    else
      if IsDominatingRay ℛ r then 1 else 0
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff ℛ AxisRay.toSet φ).mpr ?_⟩
  intro p r₁ hr₁ r₂ hr₂ hne hp₁ hp₂
  by_cases ho_eq : r₁.orientation = r₂.orientation
  · rcases exists_dom_and_nondom_of_same_orientation ℛ hr₁ hr₂ hne ho_eq hp₁ hp₂ with
      ⟨d, hd, r, hr, hdo, hro, hdom, hnondom, hpd, hpr⟩
    refine ⟨d, hd, r, hr, hpd, hpr, ?_⟩
    dsimp only [φ]
    rw [hdo, hro]
    by_cases h1 : r₁.orientation = o₁ <;>
      simp only [h1, hdom, hnondom, ↓reduceIte] <;> decide
  · obtain ⟨d₁, hd₁, hdom₁, ho₁, -, hsub₁⟩ := exists_dominatingRay ℛ hr₁
    obtain ⟨d₂, hd₂, hdom₂, ho₂, -, hsub₂⟩ := exists_dominatingRay ℛ hr₂
    refine ⟨d₁, hd₁, d₂, hd₂, hsub₁ hp₁, hsub₂ hp₂, ?_⟩
    dsimp only [φ]
    rw [ho₁, ho₂]
    rcases hsub r₁ hr₁ with h1 | h1 <;> rcases hsub r₂ hr₂ with h2 | h2
    · exact (ho_eq (h1.trans h2.symm)).elim
    · have hne12 : o₂ ≠ o₁ := fun h ↦ ho_eq (h1.trans (h2.trans h).symm)
      simp only [h1, h2, hne12, hdom₁, hdom₂, ↓reduceIte]; decide
    · have hne12 : o₂ ≠ o₁ := fun h ↦ ho_eq ((h1.trans h).trans h2.symm)
      simp only [h1, h2, hne12, hdom₁, hdom₂, ↓reduceIte]; decide
    · exact (ho_eq (h1.trans h2.symm)).elim

/-- **Lemma 3 (`\label{lem:type2ray}`, `main.tex:278-280`)**: every finite set `ℛ` of axis-parallel
rays of type at most `2` admits a proper 2-coloring of $H(\mathcal{R})$. -/
theorem type2Rays_proper_two_coloring (ℛ : Finset AxisRay) (h2 : HasAtMostRayTypes ℛ 2) :
    ∃ φ : AxisRay → Fin 2, (inducedHypergraph ℛ AxisRay.toSet).IsProperColoring φ := by
  have hlen : (ℛ.image AxisRay.orientation).toList.length ≤ 2 := by
    rw [Finset.length_toList]
    exact h2
  rcases hL : (ℛ.image AxisRay.orientation).toList with _ | ⟨o₁, _ | ⟨o₂, _ | _⟩⟩
  · refine type2Rays_proper_two_coloring_of_subset ℛ .east .west fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simp at hm
  · refine type2Rays_proper_two_coloring_of_subset ℛ o₁ o₁ fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simp only [List.mem_singleton] at hm
    exact Or.inl hm
  · refine type2Rays_proper_two_coloring_of_subset ℛ o₁ o₂ fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
  · rw [hL] at hlen
    simp only [List.length_cons] at hlen
    omega

/-- **Lemma 4 (`\label{lem:type3ray}`, `main.tex:292-294`)** (orientation-triple form):
any finite set `ℛ` of rays using at most three orientations `o₁, o₂, o₃` admits a proper
3-coloring of $H(\mathcal{R})$. -/
theorem type3Rays_proper_three_coloring_of_subset (ℛ : Finset AxisRay)
    (o₁ o₂ o₃ : RayOrientation)
    (hsub : ∀ r ∈ ℛ, r.orientation = o₁ ∨ r.orientation = o₂ ∨ r.orientation = o₃) :
    ∃ φ : AxisRay → Fin 3, (inducedHypergraph ℛ AxisRay.toSet).IsProperColoring φ := by
  classical
  let ℛ₁₂ := ℛ.filter (fun r ↦ r.orientation = o₁ ∨ r.orientation = o₂)
  obtain ⟨φ₁₂, hφ₁₂⟩ := type2Rays_proper_two_coloring_of_subset ℛ₁₂ o₁ o₂
    (fun r hr ↦ (Finset.mem_filter.mp hr).2)
  let φ : AxisRay → Fin 3 := fun r ↦
    if r.orientation = o₁ ∨ r.orientation = o₂ then
      ⟨(φ₁₂ r).val, by omega⟩
    else
      if IsDominatingRay ℛ r then 2 else 0
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff ℛ AxisRay.toSet φ).mpr ?_⟩
  intro p r₁ hr₁ r₂ hr₂ hne hp₁ hp₂
  by_cases h1 : r₁.orientation = o₁ ∨ r₁.orientation = o₂ <;>
  by_cases h2 : r₂.orientation = o₁ ∨ r₂.orientation = o₂
  · have hprop := (isProperColoring_inducedHypergraph_iff ℛ₁₂ AxisRay.toSet φ₁₂).mp hφ₁₂ p
      r₁ (Finset.mem_filter.mpr ⟨hr₁, h1⟩) r₂ (Finset.mem_filter.mpr ⟨hr₂, h2⟩) hne hp₁ hp₂
    rcases hprop with ⟨u, hu, v, hv, hpu, hpv, hcol⟩
    rcases Finset.mem_filter.mp hu with ⟨huR, hu12⟩
    rcases Finset.mem_filter.mp hv with ⟨hvR, hv12⟩
    refine ⟨u, huR, v, hvR, hpu, hpv, ?_⟩
    intro heq
    apply hcol
    have hval := congrArg Fin.val heq
    dsimp only [φ] at hval
    simp only [hu12, hv12, ↓reduceIte] at hval
    exact Fin.ext hval
  · obtain ⟨d₂, hd₂, hdom₂, ho₂, -, hsub₂⟩ := exists_dominatingRay ℛ hr₂
    refine ⟨r₁, hr₁, d₂, hd₂, hp₁, hsub₂ hp₂, ?_⟩
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [φ] at hval
    rw [ho₂] at hval
    simp only [h1, h2, hdom₂, ↓reduceIte] at hval
    have hlt := (φ₁₂ r₁).isLt
    omega
  · obtain ⟨d₁, hd₁, hdom₁, ho₁, -, hsub₁⟩ := exists_dominatingRay ℛ hr₁
    refine ⟨d₁, hd₁, r₂, hr₂, hsub₁ hp₁, hp₂, ?_⟩
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [φ] at hval
    rw [ho₁] at hval
    simp only [h1, h2, hdom₁, ↓reduceIte] at hval
    have hlt := (φ₁₂ r₂).isLt
    omega
  · have ho1_eq : r₁.orientation = o₃ := by
      rcases hsub r₁ hr₁ with h | h | h
      · exact (h1 (Or.inl h)).elim
      · exact (h1 (Or.inr h)).elim
      · exact h
    have ho2_eq : r₂.orientation = o₃ := by
      rcases hsub r₂ hr₂ with h | h | h
      · exact (h2 (Or.inl h)).elim
      · exact (h2 (Or.inr h)).elim
      · exact h
    rcases exists_dom_and_nondom_of_same_orientation ℛ hr₁ hr₂ hne
        (ho1_eq.trans ho2_eq.symm) hp₁ hp₂ with
      ⟨d, hd, r, hr, hdo, hro, hdom, hnondom, hpd, hpr⟩
    refine ⟨d, hd, r, hr, hpd, hpr, ?_⟩
    dsimp only [φ]
    rw [hdo, hro]
    simp only [h1, hdom, hnondom, ↓reduceIte]
    decide

/-- **Lemma 4 (`\label{lem:type3ray}`, `main.tex:292-294`)**: every finite set `ℛ` of axis-parallel
rays of type at most `3` admits a proper 3-coloring of $H(\mathcal{R})$. -/
theorem type3Rays_proper_three_coloring (ℛ : Finset AxisRay) (h3 : HasAtMostRayTypes ℛ 3) :
    ∃ φ : AxisRay → Fin 3, (inducedHypergraph ℛ AxisRay.toSet).IsProperColoring φ := by
  have hlen : (ℛ.image AxisRay.orientation).toList.length ≤ 3 := by
    rw [Finset.length_toList]
    exact h3
  rcases hL : (ℛ.image AxisRay.orientation).toList with _ | ⟨o₁, _ | ⟨o₂, _ | ⟨o₃, _ | _⟩⟩⟩
  · refine type3Rays_proper_three_coloring_of_subset ℛ .east .west .north fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simp at hm
  · refine type3Rays_proper_three_coloring_of_subset ℛ o₁ o₁ o₁ fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simp only [List.mem_singleton] at hm
    exact Or.inl hm
  · refine type3Rays_proper_three_coloring_of_subset ℛ o₁ o₂ o₂ fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine type3Rays_proper_three_coloring_of_subset ℛ o₁ o₂ o₃ fun r hr ↦ ?_
    have hm : r.orientation ∈ (ℛ.image AxisRay.orientation).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hr)
    rw [hL] at hm
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
  · rw [hL] at hlen
    simp only [List.length_cons] at hlen
    omega

/-- **Lemma 5 (`\label{lem:type4ray}`, `main.tex:314-316`)**: every finite set `ℛ` of axis-parallel
rays (all four orientations) admits a proper 4-coloring of $H(\mathcal{R})$. -/
theorem type4Rays_proper_four_coloring (ℛ : Finset AxisRay) :
    ∃ φ : AxisRay → Fin 4, (inducedHypergraph ℛ AxisRay.toSet).IsProperColoring φ := by
  classical
  let ℛH := ℛ.filter (fun r ↦ r.orientation = .east ∨ r.orientation = .west)
  let ℛV := ℛ.filter (fun r ↦ r.orientation = .north ∨ r.orientation = .south)
  obtain ⟨φH, hφH⟩ := type2Rays_proper_two_coloring_of_subset ℛH .east .west
    (fun r hr ↦ (Finset.mem_filter.mp hr).2)
  obtain ⟨φV, hφV⟩ := type2Rays_proper_two_coloring_of_subset ℛV .north .south
    (fun r hr ↦ (Finset.mem_filter.mp hr).2)
  let φ : AxisRay → Fin 4 := fun r ↦
    match r.orientation with
    | .east | .west => ⟨(φH r).val, by omega⟩
    | .north | .south => ⟨(φV r).val + 2, by omega⟩
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff ℛ AxisRay.toSet φ).mpr ?_⟩
  intro p r₁ hr₁ r₂ hr₂ hne hp₁ hp₂
  have hor_or_ver : ∀ r : AxisRay,
      (r.orientation = .east ∨ r.orientation = .west) ∨
      (r.orientation = .north ∨ r.orientation = .south) := by
    intro r; cases r.orientation <;> simp
  rcases hor_or_ver r₁ with h1 | h1 <;> rcases hor_or_ver r₂ with h2 | h2
  · have hprop := (isProperColoring_inducedHypergraph_iff ℛH AxisRay.toSet φH).mp hφH p
      r₁ (Finset.mem_filter.mpr ⟨hr₁, h1⟩) r₂ (Finset.mem_filter.mpr ⟨hr₂, h2⟩) hne hp₁ hp₂
    rcases hprop with ⟨u, hu, v, hv, hpu, hpv, hcol⟩
    rcases Finset.mem_filter.mp hu with ⟨huR, huH⟩
    rcases Finset.mem_filter.mp hv with ⟨hvR, hvH⟩
    refine ⟨u, huR, v, hvR, hpu, hpv, ?_⟩
    intro heq
    apply hcol
    have hval := congrArg Fin.val heq
    rcases huH with hu | hu <;> rcases hvH with hv | hv <;>
      simp only [φ, hu, hv] at hval <;> exact Fin.ext hval
  · refine ⟨r₁, hr₁, r₂, hr₂, hp₁, hp₂, ?_⟩
    intro heq
    have hval := congrArg Fin.val heq
    have hlt := (φH r₁).isLt
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [φ, h1, h2] at hval <;> omega
  · refine ⟨r₁, hr₁, r₂, hr₂, hp₁, hp₂, ?_⟩
    intro heq
    have hval := congrArg Fin.val heq
    have hlt := (φH r₂).isLt
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [φ, h1, h2] at hval <;> omega
  · have hprop := (isProperColoring_inducedHypergraph_iff ℛV AxisRay.toSet φV).mp hφV p
      r₁ (Finset.mem_filter.mpr ⟨hr₁, h1⟩) r₂ (Finset.mem_filter.mpr ⟨hr₂, h2⟩) hne hp₁ hp₂
    rcases hprop with ⟨u, hu, v, hv, hpu, hpv, hcol⟩
    rcases Finset.mem_filter.mp hu with ⟨huR, huV⟩
    rcases Finset.mem_filter.mp hv with ⟨hvR, hvV⟩
    refine ⟨u, huR, v, hvR, hpu, hpv, ?_⟩
    intro heq
    apply hcol
    have hval := congrArg Fin.val heq
    rcases huV with hu | hu <;> rcases hvV with hv | hv <;>
      simp only [φ, hu, hv] at hval <;> exact Fin.ext (by omega)

/-! ### Tight lower-bound configurations for types 2, 3, and 4 -/

/-- Tight 2-ray instance for type-2 rays (`main.tex:289`). -/
theorem not_hasExtractionNumber_type2Rays_of_lt_two {α : ℝ} (hα : α < 2) :
    ¬ HasExtractionNumberOn (HasAtMostRayTypes · 2) AxisRay.toSet α := by
  classical
  intro h
  let r₁ : AxisRay := ⟨.east, 0, 0⟩
  let r₂ : AxisRay := ⟨.north, 0, 0⟩
  have hne : r₁ ≠ r₂ := fun heq ↦ absurd (congrArg AxisRay.orientation heq) (by decide)
  let ℛ : Finset AxisRay := {r₁, r₂}
  have htype : HasAtMostRayTypes ℛ 2 := by
    rw [hasAtMostRayTypes_iff]
    calc
      (ℛ.image AxisRay.orientation).card ≤ ℛ.card := Finset.card_image_le
      _ = 2 := Finset.card_pair hne
  have htwice : CoveredAtLeastTwice ℛ AxisRay.toSet ({pt2 0 0} : Finset _) := by
    rw [coveredAtLeastTwice_iff]
    intro p hp
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨r₁, by simp [ℛ], r₂, by simp [ℛ], hne, by simp [r₁], by simp [r₂]⟩
  rcases h.extract htype (w := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) htwice with
    ⟨sol, hsub, hcov, hextr⟩
  rcases (covers_iff.mp hcov) (pt2 0 0) (by simp) with ⟨r, hr_sol, -⟩
  have hsol_pos : (1 : ℝ) ≤ (sol.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨r, hr_sol⟩
  have hR_card : ℛ.card = 2 := Finset.card_pair hne
  rw [weightSum_ones, weightSum_ones, hR_card] at hextr
  have hdiv : (2 : ℝ) / 2 < (2 : ℝ) / α := div_lt_div_of_pos_left (by norm_num) h.pos hα
  linarith

/-- Helper: an integer never equals an integer plus `1/2`. -/
private lemma natCast_ne_natCast_add_half (m n : ℕ) : (m : ℝ) ≠ (n : ℝ) + 1 / 2 := by
  intro h
  have h2 : (2 * m : ℕ) = 2 * n + 1 := by
    have hr : ((2 * m : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  omega

/-- The `3k` rays in the type-3 lower-bound configuration (`main.tex:305`, Figure 2):
`0` = west (orientation 2), `1` = east (orientation 1), `2` = north (orientation 3). -/
noncomputable def type3LowerRay (k : ℕ) : Fin 3 × Fin k → AxisRay
  | (0, r) => ⟨.west, (r.val : ℝ) + 1 / 2, (r.val : ℝ)⟩
  | (1, r) => ⟨.east, (r.val : ℝ) + 1 / 2, (r.val : ℝ)⟩
  | (2, s) => ⟨.north, (s.val : ℝ), -1⟩

/-- Injectivity of `type3LowerRay k`. -/
lemma type3LowerRay_injective (k : ℕ) : Function.Injective (type3LowerRay k) := by
  rintro ⟨d₁, r₁⟩ ⟨d₂, r₂⟩ heq
  fin_cases d₁ <;> fin_cases d₂ <;> simp only [type3LowerRay] at heq
  · have hy : (r₁.val : ℝ) = (r₂.val : ℝ) := congrArg AxisRay.y heq
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast hy))
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · have hy : (r₁.val : ℝ) = (r₂.val : ℝ) := congrArg AxisRay.y heq
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast hy))
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · have hx : (r₁.val : ℝ) = (r₂.val : ℝ) := congrArg AxisRay.x heq
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast hx))

/-- The finite family of `3k` type-3 rays (`main.tex:305`). -/
noncomputable def type3LowerRays (k : ℕ) : Finset AxisRay := by
  classical
  exact Finset.univ.image (type3LowerRay k)

/-- The intersection points of `type3LowerRays k`. -/
noncomputable def type3LowerPoints (k : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact
    (Finset.univ.image fun r : Fin k ↦ pt2 ((r.val : ℝ) + 1 / 2) (r.val : ℝ)) ∪
    (Finset.univ.image fun p : Fin k × Fin k ↦ pt2 (p.2.val : ℝ) (p.1.val : ℝ))

/-- `type3LowerRays k` has cardinality `3k`. -/
lemma card_type3LowerRays (k : ℕ) : (type3LowerRays k).card = 3 * k := by
  classical
  dsimp only [type3LowerRays]
  rw [Finset.card_image_of_injective _ (type3LowerRay_injective k)]
  simp [Fintype.card_prod]

/-- `type3LowerRays k` uses at most `3` orientations (`west`, `east`, `north`). -/
lemma type3LowerRays_hasAtMostRayTypes (k : ℕ) : HasAtMostRayTypes (type3LowerRays k) 3 := by
  classical
  rw [hasAtMostRayTypes_iff]
  have hsub : (type3LowerRays k).image AxisRay.orientation ⊆ {.west, .east, .north} := by
    intro o ho
    rcases Finset.mem_image.mp ho with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨⟨d, idx⟩, -, rfl⟩
    fin_cases d <;> simp [type3LowerRay]
  exact le_trans (Finset.card_le_card hsub) (by decide)

/-- Every point of `type3LowerPoints k` is covered by at least two distinct rays of
`type3LowerRays k`. -/
theorem type3LowerRays_coveredAtLeastTwice (k : ℕ) :
    CoveredAtLeastTwice (type3LowerRays k) AxisRay.toSet (type3LowerPoints k : Set _) := by
  classical
  rw [coveredAtLeastTwice_iff]
  intro p hp
  simp only [Finset.mem_coe, type3LowerPoints, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hp
  rcases hp with ⟨r, rfl⟩ | ⟨⟨r, s⟩, rfl⟩
  · refine ⟨type3LowerRay k (0, r), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      type3LowerRay k (1, r), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (type3LowerRay_injective k).ne (by simp), ?_, ?_⟩
    · simp [type3LowerRay]
    · simp [type3LowerRay]
  · by_cases hsr : s.val ≤ r.val
    · refine ⟨type3LowerRay k (0, r), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        type3LowerRay k (2, s), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (type3LowerRay_injective k).ne (by simp), ?_, ?_⟩
      · simp only [type3LowerRay, AxisRay.mem_west_iff, pt2_zero, pt2_one, true_and]
        have hle : (s.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hsr
        linarith
      · simp only [type3LowerRay, AxisRay.mem_north_iff, pt2_zero, pt2_one, true_and]
        linarith [Nat.cast_nonneg (α := ℝ) r.val]
    · have hrs : r.val + 1 ≤ s.val := by omega
      refine ⟨type3LowerRay k (1, r), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        type3LowerRay k (2, s), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (type3LowerRay_injective k).ne (by simp), ?_, ?_⟩
      · simp only [type3LowerRay, AxisRay.mem_east_iff, pt2_zero, pt2_one, true_and]
        have hle : (r.val : ℝ) + 1 ≤ (s.val : ℝ) := by exact_mod_cast hrs
        linarith
      · simp only [type3LowerRay, AxisRay.mem_north_iff, pt2_zero, pt2_one, true_and]
        linarith [Nat.cast_nonneg (α := ℝ) r.val]

/-- **Type-3 independence/extraction bound (`main.tex:305`)**: for any cover
`sol ⊆ type3LowerRays k` of `type3LowerPoints k`, at most `k + 1` rays can be extracted
(equivalently, `sol.card ≥ 2k - 1`). -/
theorem type3LowerRays_extract_card_le (k : ℕ) {sol : Finset AxisRay}
    (hsub : sol ⊆ type3LowerRays k)
    (hcov : Covers sol AxisRay.toSet (type3LowerPoints k : Set _)) :
    (type3LowerRays k).card - sol.card ≤ k + 1 := by
  classical
  let E := type3LowerRays k \ sol
  have hE_card : E.card = (type3LowerRays k).card - sol.card := Finset.card_sdiff_of_subset hsub
  rw [← hE_card]
  let A (d : Fin 3) : Finset (Fin k) := Finset.univ.filter (fun r ↦ type3LowerRay k (d, r) ∈ E)
  have hE_eq : E.card = (A 0).card + (A 1).card + (A 2).card := by
    have hpre : E = (Finset.univ.filter (fun idx : Fin 3 × Fin k ↦
        type3LowerRay k idx ∈ E)).image (type3LowerRay k) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hr).1 with ⟨idx, -, rfl⟩
        exact ⟨idx, hr, rfl⟩
      · rintro ⟨idx, hidx, rfl⟩
        exact hidx
    rw [hpre, Finset.card_image_of_injective _ (type3LowerRay_injective k)]
    have hbi := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 3)))
      (t := fun d ↦ (A d).image (fun r ↦ (d, r)))
      (fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm)
    have hunion : Finset.univ.biUnion (fun d ↦ (A d).image (fun r ↦ (d, r))) =
        Finset.univ.filter (fun idx : Fin 3 × Fin k ↦ type3LowerRay k idx ∈ E) := by
      ext ⟨d, r⟩
      simp [A]
    rw [hunion] at hbi
    rw [hbi]
    have hsum : ∑ d : Fin 3, ((A d).image (fun r ↦ (d, r))).card = ∑ d : Fin 3, (A d).card :=
      Finset.sum_congr rfl fun d _ ↦
        Finset.card_image_of_injective (A d) (fun _ _ h ↦ by simpa using congrArg Prod.snd h)
    rw [hsum, Fin.sum_univ_three]
  rw [hE_eq]
  have hcov' := covers_iff.mp hcov
  have hnot_both : ∀ (q : EuclideanSpace ℝ (Fin 2)), q ∈ type3LowerPoints k →
      ∀ (idx₁ idx₂ : Fin 3 × Fin k),
        (∀ idx, q ∈ (type3LowerRay k idx).toSet → idx = idx₁ ∨ idx = idx₂) →
        type3LowerRay k idx₁ ∈ E → type3LowerRay k idx₂ ∈ E → False := by
    intro q hq idx₁ idx₂ hunique h1 h2
    rcases hcov' q (Finset.mem_coe.mpr hq) with ⟨r, hr_sol, hqr⟩
    rcases Finset.mem_image.mp (hsub hr_sol) with ⟨idx, -, rfl⟩
    rcases hunique idx hqr with rfl | rfl
    · exact (Finset.mem_sdiff.mp h1).2 hr_sol
    · exact (Finset.mem_sdiff.mp h2).2 hr_sol
  have hLR : Disjoint (A 0) (A 1) := by
    refine Finset.disjoint_left.mpr fun r hL hR ↦ ?_
    have hq : pt2 ((r.val : ℝ) + 1 / 2) (r.val : ℝ) ∈ type3LowerPoints k := by
      simp only [type3LowerPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨r, rfl⟩
    refine hnot_both _ hq (0, r) (1, r) ?_ (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
    rintro ⟨d, r'⟩ hmem
    fin_cases d <;> simp only [type3LowerRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · exact Or.inl (Prod.ext rfl (Fin.ext (by exact_mod_cast hmem.1.symm)))
    · exact Or.inr (Prod.ext rfl (Fin.ext (by exact_mod_cast hmem.1.symm)))
    · exact (natCast_ne_natCast_add_half r'.val r.val hmem.1.symm).elim
  have hLU : ∀ r s : Fin k, r ∈ A 0 → s ∈ A 2 → r.val < s.val := by
    intro r s hL hU
    by_contra hge
    have hsr : s.val ≤ r.val := Nat.le_of_not_lt hge
    have hq : pt2 (s.val : ℝ) (r.val : ℝ) ∈ type3LowerPoints k := by
      simp only [type3LowerPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨(r, s), rfl⟩
    refine hnot_both _ hq (0, r) (2, s) ?_ (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, r'⟩ hmem
    fin_cases d <;> simp only [type3LowerRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · exact Or.inl (Prod.ext rfl (Fin.ext (by exact_mod_cast hmem.1.symm)))
    · have hr' : r'.val = r.val := by exact_mod_cast hmem.1.symm
      have hle : (s.val : ℝ) ≤ (r'.val : ℝ) := by exact_mod_cast (hr' ▸ hsr)
      linarith [hmem.2]
    · exact Or.inr (Prod.ext rfl (Fin.ext (by exact_mod_cast hmem.1.symm)))
  have hRU : ∀ r s : Fin k, r ∈ A 1 → s ∈ A 2 → s.val ≤ r.val := by
    intro r s hR hU
    by_contra hgt
    have hrs : r.val + 1 ≤ s.val := by omega
    have hq : pt2 (s.val : ℝ) (r.val : ℝ) ∈ type3LowerPoints k := by
      simp only [type3LowerPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨(r, s), rfl⟩
    refine hnot_both _ hq (1, r) (2, s) ?_ (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, r'⟩ hmem
    fin_cases d <;> simp only [type3LowerRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · have hr' : r'.val = r.val := by exact_mod_cast hmem.1.symm
      have h1 : (r'.val : ℝ) + 1 ≤ (s.val : ℝ) := by exact_mod_cast (hr' ▸ hrs)
      linarith [hmem.2]
    · exact Or.inl (Prod.ext rfl (Fin.ext (by exact_mod_cast hmem.1.symm)))
    · exact Or.inr (Prod.ext rfl (Fin.ext (by exact_mod_cast hmem.1.symm)))
  -- Follow the exact case split on max(A 0) and min(A 1) from main.tex:305.
  by_cases hA0 : (A 0).Nonempty
  · obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image (A 0) Fin.val hA0
    have hA0_le : (A 0).card ≤ i.val + 1 := by
      have hsub0 : A 0 ⊆ Finset.univ.filter (fun x : Fin k ↦ x.val ≤ i.val) :=
        fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max x hx⟩
      have hcard_f : (Finset.univ.filter (fun x : Fin k ↦ x.val ≤ i.val)).card ≤ i.val + 1 := by
        have hsub_nat : (Finset.univ.filter (fun x : Fin k ↦ x.val ≤ i.val)).image Fin.val ⊆
            Finset.range (i.val + 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
        have := Finset.card_le_card hsub_nat
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
        exact this
      exact le_trans (Finset.card_le_card hsub0) hcard_f
    by_cases hA1 : (A 1).Nonempty
    · obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image (A 1) Fin.val hA1
      by_cases hij : j.val ≤ i.val
      · have hA2_empty : A 2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro s hs
          have h1 := hLU i s hi_mem hs
          have h2 := hRU j s hj_mem hs
          omega
        rw [hA2_empty, Finset.card_empty, ← Finset.card_union_of_disjoint hLR]
        have hu : (A 0 ∪ A 1).card ≤ k := by simpa using Finset.card_le_univ (A 0 ∪ A 1)
        omega
      · have hij_lt : i.val < j.val := Nat.lt_of_not_le hij
        have hA1_le : (A 1).card ≤ k - j.val := by
          have hsub1 : (A 1).image Fin.val ⊆ Finset.Ico j.val k := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
            exact Finset.mem_Ico.mpr ⟨hj_min x hx, x.isLt⟩
          have := Finset.card_le_card hsub1
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at this
          exact this
        have hA2_le : (A 2).card ≤ j.val - i.val := by
          have hsub2 : (A 2).image Fin.val ⊆ Finset.Ico (i.val + 1) (j.val + 1) := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
            exact Finset.mem_Ico.mpr ⟨hLU i s hi_mem hs, Nat.lt_succ_of_le (hRU j s hj_mem hs)⟩
          have := Finset.card_le_card hsub2
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at this
          omega
        have hj_lt : j.val < k := j.isLt
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA1, Finset.card_empty]
      have hA2_le : (A 2).card ≤ k - (i.val + 1) := by
        have hsub2 : (A 2).image Fin.val ⊆ Finset.Ico (i.val + 1) k := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
          exact Finset.mem_Ico.mpr ⟨hLU i s hi_mem hs, s.isLt⟩
        have := Finset.card_le_card hsub2
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at this
        exact this
      have hi_lt : i.val < k := i.isLt
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA0, Finset.card_empty]
    by_cases hA1 : (A 1).Nonempty
    · obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image (A 1) Fin.val hA1
      have hA1_le : (A 1).card ≤ k - j.val := by
        have hsub1 : (A 1).image Fin.val ⊆ Finset.Ico j.val k := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
          exact Finset.mem_Ico.mpr ⟨hj_min x hx, x.isLt⟩
        have := Finset.card_le_card hsub1
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at this
        exact this
      have hA2_le : (A 2).card ≤ j.val + 1 := by
        have hsub2 : (A 2).image Fin.val ⊆ Finset.range (j.val + 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hRU j s hj_mem hs))
        have := Finset.card_le_card hsub2
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
        exact this
      have hj_lt : j.val < k := j.isLt
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA1, Finset.card_empty]
      have h2 : (A 2).card ≤ k := by simpa using Finset.card_le_univ (A 2)
      omega

/-- No `α < 3` is an extraction number for type-3 axis-parallel rays (`main.tex:305`). -/
theorem not_hasExtractionNumber_type3Rays_of_lt_three {α : ℝ} (hα : α < 3) :
    ¬ HasExtractionNumberOn (HasAtMostRayTypes · 3) AxisRay.toSet α := by
  intro h
  have hα_pos : 0 < α := h.pos
  have hden : 0 < 3 - α := sub_pos.mpr hα
  obtain ⟨k, hk⟩ := exists_nat_gt (α / (3 - α))
  have hk_mul : α < (k : ℝ) * (3 - α) := (div_lt_iff₀ hden).mp hk
  rcases h.extract (type3LowerRays_hasAtMostRayTypes k) (w := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (type3LowerRays_coveredAtLeastTwice k) with ⟨sol, hsub, hcov, hextr⟩
  have hcard_le := type3LowerRays_extract_card_le k hsub hcov
  have hcard_sol : sol.card ≤ (type3LowerRays k).card := Finset.card_le_card hsub
  have hsub_real : ((type3LowerRays k).card : ℝ) - (sol.card : ℝ) ≤ (k : ℝ) + 1 := by
    have hcast : (((type3LowerRays k).card - sol.card : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_sub hcard_sol] at hcast
    push_cast at hcast
    exact hcast
  rw [weightSum_ones, weightSum_ones, card_type3LowerRays] at hextr
  rw [card_type3LowerRays] at hsub_real
  push_cast at hextr hsub_real
  have hcomb : 3 * (k : ℝ) / α ≤ (k : ℝ) + 1 := le_trans hextr hsub_real
  have hmul : 3 * (k : ℝ) ≤ α * ((k : ℝ) + 1) := (div_le_iff₀' hα_pos).mp hcomb
  nlinarith

/-- The $4k^2$ rays obtained by extending the diagonal $k$-box segments into rays
(`main.tex:326`). -/
noncomputable def kBoxRay (k : ℕ) : Fin 4 × (Fin k × Fin k) → AxisRay
  | (0, (i, r)) => ⟨.west, kBoxX k i r + 1 / 3, kBoxY k i r⟩
  | (1, (i, r)) => ⟨.east, kBoxX k i r + 1 / 3, kBoxY k i r⟩
  | (2, (i, r)) => ⟨.south, kBoxX k i r, kBoxY k i r + 1 / 3⟩
  | (3, (i, r)) => ⟨.north, kBoxX k i r, kBoxY k i r + 1 / 3⟩

/-- Injectivity of `kBoxRay k`. -/
lemma kBoxRay_injective (k : ℕ) : Function.Injective (kBoxRay k) := by
  rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ heq
  fin_cases d₁ <;> fin_cases d₂ <;> simp only [kBoxRay] at heq
  · exact Prod.ext rfl (kBoxY_injective k (congrArg AxisRay.y heq))
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact Prod.ext rfl (kBoxY_injective k (congrArg AxisRay.y heq))
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact Prod.ext rfl (kBoxX_injective k (congrArg AxisRay.x heq))
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact absurd (congrArg AxisRay.orientation heq) (by simp)
  · exact Prod.ext rfl (kBoxX_injective k (congrArg AxisRay.x heq))

/-- The finite family of $4k^2$ type-4 rays (`main.tex:326`). -/
noncomputable def kBoxRays (k : ℕ) : Finset AxisRay := by
  classical
  exact Finset.univ.image (kBoxRay k)

/-- `kBoxRays k` has cardinality $4k^2$. -/
lemma card_kBoxRays (k : ℕ) : (kBoxRays k).card = 4 * (k * k) := by
  classical
  dsimp only [kBoxRays]
  rw [Finset.card_image_of_injective _ (kBoxRay_injective k)]
  simp [Fintype.card_prod]

/-- Every ray family uses at most `4` orientations. -/
lemma hasAtMostRayTypes_four (ℛ : Finset AxisRay) : HasAtMostRayTypes ℛ 4 := by
  classical
  rw [hasAtMostRayTypes_iff]
  have hsub : ℛ.image AxisRay.orientation ⊆ {.east, .west, .north, .south} := by
    intro o _
    cases o <;> simp
  exact le_trans (Finset.card_le_card hsub) (by decide)

/-- Every point of `kBoxPoints k` is covered by at least two distinct rays of `kBoxRays k`. -/
theorem kBoxRays_coveredAtLeastTwice (k : ℕ) :
    CoveredAtLeastTwice (kBoxRays k) AxisRay.toSet (kBoxPoints k : Set _) := by
  classical
  rw [coveredAtLeastTwice_iff]
  intro p hp
  rcases (coveredAtLeastTwice_iff.mp (kBoxSegments_coveredAtLeastTwice k)) p hp with
    ⟨s₁, hs₁, s₂, hs₂, hne, hp₁, hp₂⟩
  rcases mem_kBoxSegments_iff.mp hs₁ with ⟨idx₁, rfl⟩
  rcases mem_kBoxSegments_iff.mp hs₂ with ⟨idx₂, rfl⟩
  have hidx_ne : idx₁ ≠ idx₂ := fun h ↦ hne (congrArg (kBoxSeg k) h)
  have hseg_sub_ray : ∀ idx, (kBoxSeg k idx).toSet ⊆ (kBoxRay k idx).toSet := by
    rintro ⟨d, ⟨i, r⟩⟩ q hq
    have hq' := kBoxSeg_mem_toSet_imp hq
    fin_cases d <;> exact hq'
  exact ⟨kBoxRay k idx₁, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    kBoxRay k idx₂, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    (kBoxRay_injective k).ne hidx_ne, hseg_sub_ray idx₁ hp₁, hseg_sub_ray idx₂ hp₂⟩

/-- **Type-4 extraction bound (`main.tex:326`)**: for any cover `sol ⊆ kBoxRays k` of
`kBoxPoints k`, at most $k^2 + 3k$ rays can be extracted. -/
theorem kBoxRays_extract_card_le (k : ℕ) {sol : Finset AxisRay}
    (hsub : sol ⊆ kBoxRays k)
    (hcov : Covers sol AxisRay.toSet (kBoxPoints k : Set _)) :
    (kBoxRays k).card - sol.card ≤ k * k + 3 * k := by
  classical
  let E := kBoxRays k \ sol
  have hE_card : E.card = (kBoxRays k).card - sol.card := Finset.card_sdiff_of_subset hsub
  rw [← hE_card]
  let A (d : Fin 4) : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ kBoxRay k (d, p) ∈ E)
  have hE_eq : E.card = (A 0).card + (A 1).card + (A 2).card + (A 3).card := by
    have hpre : E = (Finset.univ.filter (fun idx : Fin 4 × (Fin k × Fin k) ↦
        kBoxRay k idx ∈ E)).image (kBoxRay k) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hr).1 with ⟨idx, -, rfl⟩
        exact ⟨idx, hr, rfl⟩
      · rintro ⟨idx, hidx, rfl⟩
        exact hidx
    rw [hpre, Finset.card_image_of_injective _ (kBoxRay_injective k)]
    have hbi := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4)))
      (t := fun d ↦ (A d).image (fun p ↦ (d, p)))
      (fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm)
    have hunion : Finset.univ.biUnion (fun d ↦ (A d).image (fun p ↦ (d, p))) =
        Finset.univ.filter (fun idx : Fin 4 × (Fin k × Fin k) ↦ kBoxRay k idx ∈ E) := by
      ext ⟨d, p⟩
      simp [A]
    rw [hunion] at hbi
    rw [hbi]
    have hsum : ∑ d : Fin 4, ((A d).image (fun p ↦ (d, p))).card = ∑ d : Fin 4, (A d).card :=
      Finset.sum_congr rfl fun d _ ↦
        Finset.card_image_of_injective (A d) (fun _ _ h ↦ by simpa using congrArg Prod.snd h)
    rw [hsum, Fin.sum_univ_four]
  rw [hE_eq]
  have hcov' := covers_iff.mp hcov
  have hnot_both : ∀ (q : EuclideanSpace ℝ (Fin 2)), q ∈ kBoxPoints k →
      ∀ (idx₁ idx₂ : Fin 4 × (Fin k × Fin k)),
        (∀ idx, q ∈ (kBoxRay k idx).toSet → idx = idx₁ ∨ idx = idx₂) →
        kBoxRay k idx₁ ∈ E → kBoxRay k idx₂ ∈ E → False := by
    intro q hq idx₁ idx₂ hunique h1 h2
    rcases hcov' q (Finset.mem_coe.mpr hq) with ⟨r, hr_sol, hqr⟩
    rcases Finset.mem_image.mp (hsub hr_sol) with ⟨idx, -, rfl⟩
    rcases hunique idx hqr with rfl | rfl
    · exact (Finset.mem_sdiff.mp h1).2 hr_sol
    · exact (Finset.mem_sdiff.mp h2).2 hr_sol
  refine kBox_indep_card_le (A 0) (A 1) (A 2) (A 3) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Finset.disjoint_left.mpr fun ⟨i, r⟩ hL hR ↦ ?_
    refine hnot_both _ (mem_kBoxPoints_hsplit i r) (0, (i, r)) (1, (i, r)) ?_
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;> simp only [kBoxRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_south_iff, AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · exact Or.inl (Prod.ext rfl (kBoxY_injective k hmem.1.symm))
    · exact Or.inr (Prod.ext rfl (kBoxY_injective k hmem.1.symm))
    · rw [kBoxX_eq, kBoxX_eq] at hmem
      exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
    · rw [kBoxX_eq, kBoxX_eq] at hmem
      exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
  · refine Finset.disjoint_left.mpr fun ⟨i, r⟩ hD hU ↦ ?_
    refine hnot_both _ (mem_kBoxPoints_vsplit i r) (2, (i, r)) (3, (i, r)) ?_
      (Finset.mem_filter.mp hD).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;> simp only [kBoxRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_south_iff, AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · rw [kBoxY_eq, kBoxY_eq] at hmem
      exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
    · rw [kBoxY_eq, kBoxY_eq] at hmem
      exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
    · exact Or.inl (Prod.ext rfl (kBoxX_injective k hmem.1.symm))
    · exact Or.inr (Prod.ext rfl (kBoxX_injective k hmem.1.symm))
  · intro i r s hL hD
    by_contra hge
    have hslr : s.val ≤ r.val := Nat.le_of_not_lt hge
    refine hnot_both _ (mem_kBoxPoints_grid i r i s) (0, (i, r)) (2, (i, s)) ?_
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hD).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;> simp only [kBoxRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_south_iff, AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · exact Or.inl (Prod.ext rfl (kBoxY_injective k hmem.1.symm))
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxX k i s ≤ kBoxX k i r := by
        rw [kBoxX_eq, kBoxX_eq]; exact_mod_cast Nat.add_le_add_left hslr (i.val * k)
      linarith [hmem.2]
    · exact Or.inr (Prod.ext rfl (kBoxX_injective k hmem.1.symm))
    · have hp : (i', r') = (i, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxY k i r ≤ kBoxY k i s := by
        rw [kBoxY_eq, kBoxY_eq]
        exact_mod_cast Nat.add_le_add_left (Nat.sub_le_sub_left hslr (k - 1)) (i.val * k)
      linarith [hmem.2]
  · intro i r s hR hU
    by_contra hgt
    have hrls : r.val < s.val := Nat.lt_of_not_le hgt
    refine hnot_both _ (mem_kBoxPoints_grid i r i s) (1, (i, r)) (3, (i, s)) ?_
      (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;> simp only [kBoxRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_south_iff, AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤ ((i.val * k + s.val : ℕ) : ℝ) := by
        exact_mod_cast (show i.val * k + r.val + 1 ≤ i.val * k + s.val by omega)
      rw [kBoxX_eq, kBoxX_eq] at hmem
      linarith [hmem.2]
    · exact Or.inl (Prod.ext rfl (kBoxY_injective k hmem.1.symm))
    · have hp : (i', r') = (i, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((i.val * k + (k - 1 - s.val) : ℕ) : ℝ) + 1 ≤
          ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by
        exact_mod_cast (show i.val * k + (k - 1 - s.val) + 1 ≤ i.val * k + (k - 1 - r.val) by
          have hs := s.isLt; omega)
      rw [kBoxY_eq, kBoxY_eq] at hmem
      linarith [hmem.2]
    · exact Or.inr (Prod.ext rfl (kBoxX_injective k hmem.1.symm))
  · intro i r j s hL hU
    by_contra hgt
    have hjlt : j.val < i.val := Nat.lt_of_not_le hgt
    refine hnot_both _ (mem_kBoxPoints_grid i r j s) (0, (i, r)) (3, (j, s)) ?_
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;> simp only [kBoxRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_south_iff, AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · exact Or.inl (Prod.ext rfl (kBoxY_injective k hmem.1.symm))
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxX k j s ≤ kBoxX k i r := by
        rw [kBoxX_eq, kBoxX_eq]
        exact_mod_cast (show j.val * k + s.val ≤ i.val * k + r.val by
          have hs := s.isLt; nlinarith)
      linarith [hmem.2]
    · have hp : (i', r') = (j, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((j.val * k + (k - 1 - s.val) : ℕ) : ℝ) + 1 ≤
          ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by
        exact_mod_cast (show j.val * k + (k - 1 - s.val) + 1 ≤ i.val * k + (k - 1 - r.val) by
          have hr : k - 1 - r.val < k := by omega
          have hs : k - 1 - s.val < k := by omega
          nlinarith)
      rw [kBoxY_eq, kBoxY_eq] at hmem
      linarith [hmem.2]
    · exact Or.inr (Prod.ext rfl (kBoxX_injective k hmem.1.symm))
  · intro i r j s hR hD
    by_contra hgt
    have hilt : i.val < j.val := Nat.lt_of_not_le hgt
    refine hnot_both _ (mem_kBoxPoints_grid i r j s) (1, (i, r)) (2, (j, s)) ?_
      (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hD).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;> simp only [kBoxRay, AxisRay.mem_west_iff, AxisRay.mem_east_iff,
      AxisRay.mem_south_iff, AxisRay.mem_north_iff, pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤ ((j.val * k + s.val : ℕ) : ℝ) := by
        exact_mod_cast (show i.val * k + r.val + 1 ≤ j.val * k + s.val by
          have hr := r.isLt; nlinarith)
      rw [kBoxX_eq, kBoxX_eq] at hmem
      linarith [hmem.2]
    · exact Or.inl (Prod.ext rfl (kBoxY_injective k hmem.1.symm))
    · exact Or.inr (Prod.ext rfl (kBoxX_injective k hmem.1.symm))
    · have hp : (i', r') = (j, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxY k i r ≤ kBoxY k j s := by
        rw [kBoxY_eq, kBoxY_eq]
        exact_mod_cast (show i.val * k + (k - 1 - r.val) ≤ j.val * k + (k - 1 - s.val) by
          have hr : k - 1 - r.val < k := by omega
          have hs : k - 1 - s.val < k := by omega
          nlinarith)
      linarith [hmem.2]

/-- No `α < 4` is an extraction number for type-4 axis-parallel rays (`main.tex:326`). -/
theorem not_hasExtractionNumber_type4Rays_of_lt_four {α : ℝ} (hα : α < 4) :
    ¬ HasExtractionNumberOn (HasAtMostRayTypes · 4) AxisRay.toSet α := by
  intro h
  have hα_pos : 0 < α := h.pos
  have hden : 0 < 4 - α := sub_pos.mpr hα
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * α / (4 - α))
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
  have hk_mul : 3 * α < (k : ℝ) * (4 - α) := (div_lt_iff₀ hden).mp hk
  rcases h.extract (hasAtMostRayTypes_four (kBoxRays k)) (w := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (kBoxRays_coveredAtLeastTwice k) with ⟨sol, hsub, hcov, hextr⟩
  have hcard_le := kBoxRays_extract_card_le k hsub hcov
  have hcard_sol : sol.card ≤ (kBoxRays k).card := Finset.card_le_card hsub
  have hsub_real :
      ((kBoxRays k).card : ℝ) - (sol.card : ℝ) ≤ (k : ℝ) * (k : ℝ) + 3 * (k : ℝ) := by
    have hcast : (((kBoxRays k).card - sol.card : ℕ) : ℝ) ≤ ((k * k + 3 * k : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_sub hcard_sol] at hcast
    push_cast at hcast
    exact hcast
  rw [weightSum_ones, weightSum_ones, card_kBoxRays] at hextr
  rw [card_kBoxRays] at hsub_real
  push_cast at hextr hsub_real
  have hcomb : 4 * ((k : ℝ) * (k : ℝ)) / α ≤ (k : ℝ) * (k : ℝ) + 3 * (k : ℝ) :=
    le_trans hextr hsub_real
  have hmul : 4 * ((k : ℝ) * (k : ℝ)) ≤ α * ((k : ℝ) * (k : ℝ) + 3 * (k : ℝ)) :=
    (div_le_iff₀' hα_pos).mp hcomb
  nlinarith

/-- **Theorem (`\label{thm:typeiray}`, `main.tex:330-332`)**: for every `i` with `1 < i ≤ 4`,
axis-parallel rays of type `i` admit an extraction number of `i`, no `α < i` suffices, and the
minimum extraction number is `i`. -/
theorem extraction_theorem_axisRays (i : ℕ) (hi1 : 1 < i) (hi4 : i ≤ 4) :
    HasExtractionNumberOn (HasAtMostRayTypes · i) AxisRay.toSet (i : ℝ) ∧
      (∀ α < (i : ℝ), ¬ HasExtractionNumberOn (HasAtMostRayTypes · i) AxisRay.toSet α) ∧
      sInf { α : ℝ | HasExtractionNumberOn (HasAtMostRayTypes · i) AxisRay.toSet α } = (i : ℝ) := by
  have hi_cases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · have hup : HasExtractionNumberOn (HasAtMostRayTypes · 2) AxisRay.toSet (2 : ℝ) := by
      simpa using hasExtractionNumberOn_of_proper_coloring (κ := 2) (by decide)
        type2Rays_proper_two_coloring
    exact ⟨hup, fun _ hα ↦ not_hasExtractionNumber_type2Rays_of_lt_two hα,
      sInf_hasExtractionNumberOn_eq hup (fun _ hα ↦ not_hasExtractionNumber_type2Rays_of_lt_two hα)⟩
  · have hup : HasExtractionNumberOn (HasAtMostRayTypes · 3) AxisRay.toSet (3 : ℝ) := by
      simpa using hasExtractionNumberOn_of_proper_coloring (κ := 3) (by decide)
        type3Rays_proper_three_coloring
    exact ⟨hup, fun _ hα ↦ not_hasExtractionNumber_type3Rays_of_lt_three hα,
      sInf_hasExtractionNumberOn_eq hup
        (fun _ hα ↦ not_hasExtractionNumber_type3Rays_of_lt_three hα)⟩
  · have hup : HasExtractionNumberOn (HasAtMostRayTypes · 4) AxisRay.toSet (4 : ℝ) := by
      simpa using hasExtractionNumberOn_of_proper_coloring (κ := 4) (by decide)
        (fun ℛ _ ↦ type4Rays_proper_four_coloring ℛ)
    exact ⟨hup, fun _ hα ↦ not_hasExtractionNumber_type4Rays_of_lt_four hα,
      sInf_hasExtractionNumberOn_eq hup
        (fun _ hα ↦ not_hasExtractionNumber_type4Rays_of_lt_four hα)⟩

end Papers.arxiv_2411_18655
