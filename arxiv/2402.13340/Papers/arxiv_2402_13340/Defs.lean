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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Euclidean.PointVisibility.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Greedy Monochromatic Island Partitions

Core mathematical definitions and basic API for the formalization of Steven van den Broek,
Wouter Meulemans, and Bettina Speckmann, *Greedy Monochromatic Island Partitions*
(`arXiv:2402.13340`).

## Main definitions

* `Papers.arxiv_2402_13340.Point`: points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2402_13340.IsMonochromatic`,
  `Papers.arxiv_2402_13340.IsMonochromaticIsland`: monochromatic islands reusing
  `EuclideanGeometry.IsIslandIn` from `PaperLib.Geometry.Euclidean.PointVisibility.Basic`.
* `Papers.arxiv_2402_13340.IsIslandPartition`, `Papers.arxiv_2402_13340.IsIslandCover`,
  `Papers.arxiv_2402_13340.optPartition`, `Papers.arxiv_2402_13340.optCover`:
  island partitions, island covers, and their minimum cardinalities `Opt_P` and `Opt_C`.
* `Papers.arxiv_2402_13340.InGeneralPosition`: no three points collinear.
* `Papers.arxiv_2402_13340.IsDisjointGreedyRun`, `Papers.arxiv_2402_13340.IsOverlapGreedyRun`:
  valid executions of the disjoint-greedy and overlap-greedy algorithms.
* `Papers.arxiv_2402_13340.AreCompatibleFamilies`,
  `Papers.arxiv_2402_13340.AreCompatibleIslands`: compatibility of island partitions with covers
  (Section 3, Definition *Compatible*, `main.tex:412-423`).
* `Papers.arxiv_2402_13340.Line2D`, `Papers.arxiv_2402_13340.LinesSeparate`,
  `Papers.arxiv_2402_13340.optLines`: separating lines and `Opt_L` (Section 4).
-/

public section

namespace Papers.arxiv_2402_13340

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def pt (x y : ℝ) : Point := WithLp.toLp 2 ![x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl

@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

@[simp] theorem pt_apply (x y : ℝ) (i : Fin 2) : pt x y i = ![x, y] i := rfl

theorem pt_eta (p : Point) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

theorem pt_inj {x₁ y₁ x₂ y₂ : ℝ} : pt x₁ y₁ = pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun p : Point ↦ p 0) h,
      by simpa using congr_arg (fun p : Point ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> simp [pt]

theorem pt_sub (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp [pt]

theorem smul_pt (t x y : ℝ) : t • pt x y = pt (t * x) (t * y) := by
  ext i
  fin_cases i <;> simp [pt]

/-! ### Monochromatic Islands, Partitions, and Covers -/

section Islands

variable {κ : Type*}

/-- A finite point set `I` is monochromatic under coloring `col` if all its points share one
color. -/
def IsMonochromatic (col : Point → κ) (I : Finset Point) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, col p = col q

theorem isMonochromatic_iff {col : Point → κ} {I : Finset Point} :
    IsMonochromatic col I ↔ ∀ p ∈ I, ∀ q ∈ I, col p = col q := Iff.rfl

theorem IsMonochromatic.eq_of_mem {col : Point → κ} {I : Finset Point}
    (hI : IsMonochromatic col I) {p q : Point} (hp : p ∈ I) (hq : q ∈ I) :
    col p = col q := hI p hp q hq

theorem isMonochromatic_singleton (col : Point → κ) (p : Point) :
    IsMonochromatic col {p} := by
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  rw [ha, hb]

theorem IsMonochromatic.subset {col : Point → κ} {I J : Finset Point}
    (hI : IsMonochromatic col I) (hsub : J ⊆ I) : IsMonochromatic col J :=
  fun p hp q hq ↦ hI p (hsub hp) q (hsub hq)

/-- A nonempty monochromatic island in `S`: `I ⊆ S`, `I` is nonempty, `CH(I) ∩ S = I`, and all
points of `I` have the same color. Reuses `EuclideanGeometry.IsIslandIn`. -/
def IsMonochromaticIsland (S : Finset Point) (col : Point → κ) (I : Finset Point) : Prop :=
  EuclideanGeometry.IsIslandIn S I ∧ I.Nonempty ∧ IsMonochromatic col I

theorem isMonochromaticIsland_iff {S : Finset Point} {col : Point → κ} {I : Finset Point} :
    IsMonochromaticIsland S col I ↔
      EuclideanGeometry.IsIslandIn S I ∧ I.Nonempty ∧ IsMonochromatic col I := Iff.rfl

theorem IsMonochromaticIsland.isIslandIn {S : Finset Point} {col : Point → κ} {I : Finset Point}
    (h : IsMonochromaticIsland S col I) : EuclideanGeometry.IsIslandIn S I := h.1

theorem IsMonochromaticIsland.subset {S : Finset Point} {col : Point → κ} {I : Finset Point}
    (h : IsMonochromaticIsland S col I) : I ⊆ S := h.1.subset_ambient

theorem IsMonochromaticIsland.nonempty {S : Finset Point} {col : Point → κ} {I : Finset Point}
    (h : IsMonochromaticIsland S col I) : I.Nonempty := h.2.1

theorem IsMonochromaticIsland.isMonochromatic {S : Finset Point} {col : Point → κ}
    {I : Finset Point} (h : IsMonochromaticIsland S col I) : IsMonochromatic col I := h.2.2

theorem IsMonochromaticIsland.mem_of_mem_convexHull {S : Finset Point} {col : Point → κ}
    {I : Finset Point} (h : IsMonochromaticIsland S col I) {p : Point}
    (hpS : p ∈ S) (hpH : p ∈ convexHull ℝ (I : Set Point)) : p ∈ I :=
  h.1.mem_of_mem_convexHull hpS hpH

theorem isMonochromaticIsland_singleton {S : Finset Point} {col : Point → κ} {p : Point}
    (hp : p ∈ S) : IsMonochromaticIsland S col {p} :=
  ⟨EuclideanGeometry.isIslandIn_singleton.mpr hp, Finset.singleton_nonempty p,
    isMonochromatic_singleton col p⟩

/-- Removing an extreme point from a monochromatic island of size `≥ 2` yields a monochromatic
island. -/
theorem IsMonochromaticIsland.erase_extreme {S : Finset Point} {col : Point → κ}
    {I : Finset Point} (hI : IsMonochromaticIsland S col I) {p : Point}
    (hcard : 2 ≤ I.card)
    (hext : p ∉ convexHull ℝ ((I.erase p : Finset Point) : Set Point)) :
    IsMonochromaticIsland S col (I.erase p) := by
  refine ⟨?_, ?_, hI.isMonochromatic.subset (Finset.erase_subset p I)⟩
  · rw [EuclideanGeometry.isIslandIn_iff_subset]
    refine ⟨(Finset.erase_subset p I).trans hI.subset, fun q hqS hqH ↦ ?_⟩
    have hqI : q ∈ I := hI.mem_of_mem_convexHull hqS
      (convexHull_mono (by exact_mod_cast Finset.erase_subset p I) hqH)
    have hqp : q ≠ p := fun h ↦ hext (h ▸ hqH)
    exact Finset.mem_erase.mpr ⟨hqp, hqI⟩
  · rw [← Finset.card_pos]
    have := Finset.card_erase_le (s := I) (a := p)
    by_cases hp : p ∈ I
    · rw [Finset.card_erase_of_mem hp]; omega
    · rw [Finset.erase_eq_of_notMem hp]; omega

/-- Intersecting a monochromatic island with a convex set (as a `Finset`) yields a monochromatic
island when nonempty. -/
theorem IsMonochromaticIsland.filter_convex {S : Finset Point} {col : Point → κ}
    {I : Finset Point} (hI : IsMonochromaticIsland S col I) {C : Set Point} (hC : Convex ℝ C)
    {J : Finset Point} (hJ : ∀ p, p ∈ J ↔ p ∈ I ∧ p ∈ C) (hne : J.Nonempty) :
    IsMonochromaticIsland S col J := by
  have hJI : J ⊆ I := fun p hp ↦ (hJ p).mp hp |>.1
  have hJC : (J : Set Point) ⊆ C := fun p hp ↦ (hJ p).mp (Finset.mem_coe.mp hp) |>.2
  refine ⟨?_, hne, hI.isMonochromatic.subset hJI⟩
  rw [EuclideanGeometry.isIslandIn_iff_subset]
  refine ⟨hJI.trans hI.subset, fun q hqS hqH ↦ ?_⟩
  have hqI : q ∈ I := hI.mem_of_mem_convexHull hqS (convexHull_mono (by exact_mod_cast hJI) hqH)
  have hqC : q ∈ C := convexHull_min hJC hC hqH
  exact (hJ q).mpr ⟨hqI, hqC⟩

/-- An island partition of `(S, col)`: a finite set of monochromatic islands covering `S` whose
convex hulls are pairwise disjoint. -/
def IsIslandPartition (S : Finset Point) (col : Point → κ)
    (P : Finset (Finset Point)) : Prop :=
  (∀ I ∈ P, IsMonochromaticIsland S col I) ∧
  P.biUnion id = S ∧
  (P : Set (Finset Point)).Pairwise fun I J ↦
    Disjoint (convexHull ℝ (I : Set Point)) (convexHull ℝ (J : Set Point))

theorem isIslandPartition_iff {S : Finset Point} {col : Point → κ}
    {P : Finset (Finset Point)} :
    IsIslandPartition S col P ↔
      (∀ I ∈ P, IsMonochromaticIsland S col I) ∧
      P.biUnion id = S ∧
      (P : Set (Finset Point)).Pairwise fun I J ↦
        Disjoint (convexHull ℝ (I : Set Point)) (convexHull ℝ (J : Set Point)) := Iff.rfl

/-- An island cover of `(S, col)`: a finite set of monochromatic islands covering `S`. -/
def IsIslandCover (S : Finset Point) (col : Point → κ)
    (C : Finset (Finset Point)) : Prop :=
  (∀ I ∈ C, IsMonochromaticIsland S col I) ∧ C.biUnion id = S

theorem isIslandCover_iff {S : Finset Point} {col : Point → κ}
    {C : Finset (Finset Point)} :
    IsIslandCover S col C ↔
      (∀ I ∈ C, IsMonochromaticIsland S col I) ∧ C.biUnion id = S := Iff.rfl

theorem IsIslandPartition.isIslandCover {S : Finset Point} {col : Point → κ}
    {P : Finset (Finset Point)} (hP : IsIslandPartition S col P) :
    IsIslandCover S col P :=
  ⟨hP.1, hP.2.1⟩

theorem isIslandPartition_singletons (S : Finset Point) (col : Point → κ) :
    IsIslandPartition S col (S.image fun p ↦ {p}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    rcases Finset.mem_image.mp hI with ⟨p, hp, rfl⟩
    exact isMonochromaticIsland_singleton hp
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
      rw [Finset.mem_singleton] at h
      exact h ▸ hq
    · intro hp
      exact ⟨{p}, ⟨p, hp, rfl⟩, Finset.mem_singleton_self p⟩
  · intro I hI J hJ hIJ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hI) with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨q, _, rfl⟩
    have hpq : p ≠ q := fun h ↦ hIJ (by rw [h])
    simp [hpq]

/-- Minimum cardinality `Opt_P` of a monochromatic island partition of `(S, col)`. -/
noncomputable def optPartition (S : Finset Point) (col : Point → κ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset (Finset Point), IsIslandPartition S col P ∧ P.card = k}

/-- Minimum cardinality `Opt_C` of a monochromatic island cover of `(S, col)`. -/
noncomputable def optCover (S : Finset Point) (col : Point → κ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Finset Point), IsIslandCover S col C ∧ C.card = k}

theorem exists_optPartition (S : Finset Point) (col : Point → κ) :
    ∃ P : Finset (Finset Point), IsIslandPartition S col P ∧ P.card = optPartition S col := by
  have hne :
      {k : ℕ | ∃ P : Finset (Finset Point), IsIslandPartition S col P ∧ P.card = k}.Nonempty :=
    ⟨(S.image fun p ↦ ({p} : Finset Point)).card, S.image fun p ↦ {p},
      isIslandPartition_singletons S col, rfl⟩
  exact Nat.sInf_mem hne

theorem optPartition_le_card {S : Finset Point} {col : Point → κ}
    {P : Finset (Finset Point)} (hP : IsIslandPartition S col P) :
    optPartition S col ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem optPartition_le_card_points (S : Finset Point) (col : Point → κ) :
    optPartition S col ≤ S.card :=
  (optPartition_le_card (isIslandPartition_singletons S col)).trans Finset.card_image_le

theorem optPartition_pos_of_nonempty {S : Finset Point} {col : Point → κ} (hne : S.Nonempty) :
    1 ≤ optPartition S col := by
  obtain ⟨P, hP, hcard⟩ := exists_optPartition S col
  rw [← hcard]
  by_contra h
  have hP0 : P = ∅ := Finset.card_eq_zero.mp (by omega)
  have hS0 : S = ∅ := by rw [← hP.2.1, hP0]; simp
  exact hne.ne_empty hS0

theorem exists_optCover (S : Finset Point) (col : Point → κ) :
    ∃ C : Finset (Finset Point), IsIslandCover S col C ∧ C.card = optCover S col := by
  have hne : {k : ℕ | ∃ C : Finset (Finset Point), IsIslandCover S col C ∧ C.card = k}.Nonempty :=
    ⟨(S.image fun p ↦ ({p} : Finset Point)).card, S.image fun p ↦ {p},
      (isIslandPartition_singletons S col).isIslandCover, rfl⟩
  exact Nat.sInf_mem hne

theorem optCover_le_card {S : Finset Point} {col : Point → κ}
    {C : Finset (Finset Point)} (hC : IsIslandCover S col C) :
    optCover S col ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

theorem optCover_le_optPartition (S : Finset Point) (col : Point → κ) :
    optCover S col ≤ optPartition S col := by
  obtain ⟨P, hP, hcard⟩ := exists_optPartition S col
  rw [← hcard]
  exact optCover_le_card hP.isIslandCover

/-- General position in the plane: no three points of `S` are collinear. Reuses
`EuclideanGeometry.HasCollinearSubset`. -/
def InGeneralPosition (S : Finset Point) : Prop :=
  ¬ EuclideanGeometry.HasCollinearSubset 3 S

theorem inGeneralPosition_iff {S : Finset Point} :
    InGeneralPosition S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
        ¬ Collinear ℝ ({p, q, r} : Set Point) := by
  unfold InGeneralPosition
  rw [EuclideanGeometry.hasCollinearSubset_iff]
  constructor
  · intro h p hp q hq r hr hpq hpr hqr hcol
    apply h
    refine ⟨{p, q, r}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hqr]
      · simp [hpq, hpr]
    · simpa using hcol
  · rintro h ⟨L, hLS, hcard, hcol⟩
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    refine h p (hLS (by simp)) q (hLS (by simp)) r (hLS (by simp)) hpq hpr hqr ?_
    simpa using hcol

/-! ### Greedy Algorithms and Compatibility -/

/-- The set of points covered by the first `t` islands of a list `L`. -/
noncomputable def coveredBefore (L : List (Finset Point)) (t : ℕ) : Finset Point :=
  (L.take t).toFinset.biUnion id

theorem mem_coveredBefore_iff {L : List (Finset Point)} {t : ℕ} {p : Point} :
    p ∈ coveredBefore L t ↔ ∃ j : ℕ, ∃ hj : j < min t L.length, p ∈ L[j] := by
  unfold coveredBefore
  simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq]
  constructor
  · rintro ⟨I, hI, hpI⟩
    rw [List.mem_iff_getElem] at hI
    rcases hI with ⟨j, hj, rfl⟩
    simp only [List.length_take] at hj
    refine ⟨j, hj, ?_⟩
    simpa [List.getElem_take] using hpI
  · rintro ⟨j, hj, hp⟩
    refine ⟨L[j], ?_, hp⟩
    rw [List.mem_iff_getElem]
    exact ⟨j, by simpa [List.length_take] using hj, by simp [List.getElem_take]⟩

/-- A valid execution `L` of the disjoint-greedy algorithm on `(S, col)`: at each step `t`, it
selects a monochromatic island disjoint from the convex hulls of all previously chosen islands
that maximizes the number of points covered, stopping once all of `S` is covered. -/
def IsDisjointGreedyRun (S : Finset Point) (col : Point → κ)
    (L : List (Finset Point)) : Prop :=
  (∀ I ∈ L, IsMonochromaticIsland S col I) ∧
  L.toFinset.biUnion id = S ∧
  (∀ (t : ℕ) (ht : t < L.length),
    (∀ (j : ℕ) (hj : j < t),
      Disjoint (convexHull ℝ (L[t] : Set Point)) (convexHull ℝ (L[j] : Set Point))) ∧
    ∀ J : Finset Point, IsMonochromaticIsland S col J →
      (∀ (j : ℕ) (hj : j < t),
        Disjoint (convexHull ℝ (J : Set Point)) (convexHull ℝ (L[j] : Set Point))) →
      J.card ≤ L[t].card)

theorem isDisjointGreedyRun_iff {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} :
    IsDisjointGreedyRun S col L ↔
      (∀ I ∈ L, IsMonochromaticIsland S col I) ∧
      L.toFinset.biUnion id = S ∧
      (∀ (t : ℕ) (ht : t < L.length),
        (∀ (j : ℕ) (hj : j < t),
          Disjoint (convexHull ℝ (L[t] : Set Point)) (convexHull ℝ (L[j] : Set Point))) ∧
        ∀ J : Finset Point, IsMonochromaticIsland S col J →
          (∀ (j : ℕ) (hj : j < t),
            Disjoint (convexHull ℝ (J : Set Point)) (convexHull ℝ (L[j] : Set Point))) →
          J.card ≤ L[t].card) := Iff.rfl

theorem IsDisjointGreedyRun.nodup {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} (hL : IsDisjointGreedyRun S col L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hdisj := (hL.2.2 j.val j.isLt).1 i.val hlt
    have hneI : L[j.val].Nonempty := (hL.1 _ (List.getElem_mem j.isLt)).nonempty
    obtain ⟨p, hp⟩ := hneI
    have hpH : p ∈ convexHull ℝ (L[j.val] : Set Point) := subset_convexHull ℝ _ hp
    exact Set.disjoint_left.mp hdisj hpH (by rw [hij]; exact hpH)
  · have hdisj := (hL.2.2 i.val i.isLt).1 j.val hgt
    have hneI : L[i.val].Nonempty := (hL.1 _ (List.getElem_mem i.isLt)).nonempty
    obtain ⟨p, hp⟩ := hneI
    have hpH : p ∈ convexHull ℝ (L[i.val] : Set Point) := subset_convexHull ℝ _ hp
    exact Set.disjoint_left.mp hdisj hpH (by rw [← hij]; exact hpH)

theorem IsDisjointGreedyRun.isIslandPartition {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} (hL : IsDisjointGreedyRun S col L) :
    IsIslandPartition S col L.toFinset := by
  refine ⟨fun I hI ↦ hL.1 I (List.mem_toFinset.mp hI), hL.2.1, ?_⟩
  intro I hI J hJ hIJ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hI))
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hJ))
  have hij : i ≠ j := fun h ↦ hIJ (by subst h; rfl)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((hL.2.2 j hj).1 i hlt).symm
  · exact (hL.2.2 i hi).1 j hgt

/-- Existence of a valid disjoint-greedy run for every finite colored point set. -/
theorem exists_isDisjointGreedyRun (S : Finset Point) (col : Point → κ) :
    ∃ L : List (Finset Point), IsDisjointGreedyRun S col L := by
  classical
  -- Build by strong induction on the number of uncovered points.
  suffices h : ∀ (m : ℕ) (L₀ : List (Finset Point)),
      (∀ I ∈ L₀, IsMonochromaticIsland S col I) →
      (∀ (t : ℕ) (ht : t < L₀.length),
        (∀ (j : ℕ) (hj : j < t),
          Disjoint (convexHull ℝ (L₀[t] : Set Point)) (convexHull ℝ (L₀[j] : Set Point))) ∧
        ∀ J : Finset Point, IsMonochromaticIsland S col J →
          (∀ (j : ℕ) (hj : j < t),
            Disjoint (convexHull ℝ (J : Set Point)) (convexHull ℝ (L₀[j] : Set Point))) →
          J.card ≤ L₀[t].card) →
      (S \ L₀.toFinset.biUnion id).card = m →
      ∃ L : List (Finset Point), IsDisjointGreedyRun S col L by
    exact h S.card [] (by simp) (by simp) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L₀ hI₀ hstep₀ hrem
    by_cases hdone : S \ L₀.toFinset.biUnion id = ∅
    · refine ⟨L₀, hI₀, ?_, hstep₀⟩
      apply Finset.Subset.antisymm
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨I, hI, hpI⟩
        exact (hI₀ I (List.mem_toFinset.mp hI)).subset hpI
      · exact Finset.sdiff_eq_empty_iff_subset.mp hdone
    · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
      have hp₀S : p₀ ∈ S := (Finset.mem_sdiff.mp hp₀).1
      have hp₀U : p₀ ∉ L₀.toFinset.biUnion id := (Finset.mem_sdiff.mp hp₀).2
      let cand : Finset (Finset Point) :=
        S.powerset.filter fun J ↦
          IsMonochromaticIsland S col J ∧
          ∀ (j : ℕ) (hj : j < L₀.length),
            Disjoint (convexHull ℝ (J : Set Point)) (convexHull ℝ (L₀[j] : Set Point))
      have hsing : {p₀} ∈ cand := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa),
          isMonochromaticIsland_singleton hp₀S, fun j hj ↦ ?_⟩
        rw [Finset.coe_singleton, convexHull_singleton, Set.disjoint_singleton_left]
        intro hmem
        have hp₀mem : p₀ ∈ L₀[j] :=
          (hI₀ _ (List.getElem_mem hj)).mem_of_mem_convexHull hp₀S hmem
        exact hp₀U (Finset.mem_biUnion.mpr ⟨L₀[j], List.mem_toFinset.mpr (List.getElem_mem hj),
          hp₀mem⟩)
      obtain ⟨Jmax, hJmax_mem, hJmax_max⟩ :=
        Finset.exists_max_image cand Finset.card ⟨{p₀}, hsing⟩
      have hJmax_prop := (Finset.mem_filter.mp hJmax_mem).2
      let L₁ := L₀ ++ [Jmax]
      have hI₁ : ∀ I ∈ L₁, IsMonochromaticIsland S col I := by
        intro I hI
        rcases List.mem_append.mp hI with hI | hI
        · exact hI₀ I hI
        · simp only [List.mem_singleton] at hI
          exact hI ▸ hJmax_prop.1
      have hstep₁ : ∀ (t : ℕ) (ht : t < L₁.length),
          (∀ (j : ℕ) (hj : j < t),
            Disjoint (convexHull ℝ (L₁[t] : Set Point)) (convexHull ℝ (L₁[j] : Set Point))) ∧
          ∀ J : Finset Point, IsMonochromaticIsland S col J →
            (∀ (j : ℕ) (hj : j < t),
              Disjoint (convexHull ℝ (J : Set Point)) (convexHull ℝ (L₁[j] : Set Point))) →
            J.card ≤ L₁[t].card := by
        intro t ht
        have hlen : L₁.length = L₀.length + 1 := by simp [L₁]
        by_cases htl : t < L₀.length
        · have hget : L₁[t] = L₀[t] := List.getElem_append_left htl
          rw [hget]
          refine ⟨fun j hj ↦ ?_, fun J hJ hdisj ↦ (hstep₀ t htl).2 J hJ fun j hj ↦ ?_⟩
          · rw [List.getElem_append_left (hj.trans htl)]
            exact (hstep₀ t htl).1 j hj
          · have h' := hdisj j hj
            rwa [show L₁[j] = L₀[j] from List.getElem_append_left (hj.trans htl)] at h'
        · have ht_eq : t = L₀.length := by omega
          subst ht_eq
          have hget : L₁[L₀.length] = Jmax := by simp [L₁]
          rw [hget]
          refine ⟨fun j hj ↦ ?_, fun J hJ hdisj ↦ ?_⟩
          · rw [List.getElem_append_left hj]
            exact hJmax_prop.2 j hj
          · refine hJmax_max J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ.subset, hJ, ?_⟩)
            intro j hj
            have h' := hdisj j hj
            rwa [show L₁[j] = L₀[j] from List.getElem_append_left hj] at h'
      have hlt_rem : (S \ L₁.toFinset.biUnion id).card < m := by
        rw [← hrem]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hx.1, fun hx0 ↦ hx.2 ?_⟩
          rcases Finset.mem_biUnion.mp hx0 with ⟨I, hI, hxI⟩
          exact Finset.mem_biUnion.mpr ⟨I,
            List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hI)), hxI⟩
        · obtain ⟨q, hq⟩ := hJmax_prop.1.nonempty
          intro heq
          have hqS : q ∈ S := hJmax_prop.1.subset hq
          have hq_in1 : q ∈ L₁.toFinset.biUnion id :=
            Finset.mem_biUnion.mpr ⟨Jmax, List.mem_toFinset.mpr (by simp [L₁]), hq⟩
          have hq_not0 : q ∉ L₀.toFinset.biUnion id := by
            intro hq0
            rcases Finset.mem_biUnion.mp hq0 with ⟨I, hI, hqI⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
            exact Set.disjoint_left.mp (hJmax_prop.2 j hj)
              (subset_convexHull ℝ _ hq) (subset_convexHull ℝ _ hqI)
          have hq_sdiff0 : q ∈ S \ L₀.toFinset.biUnion id := Finset.mem_sdiff.mpr ⟨hqS, hq_not0⟩
          rw [← heq] at hq_sdiff0
          exact (Finset.mem_sdiff.mp hq_sdiff0).2 hq_in1
      exact ih _ hlt_rem L₁ hI₁ hstep₁ rfl

/-- A valid execution `L` of the overlap-greedy algorithm on `(S, col)`: at each step `t`, it
chooses a monochromatic island maximizing the number of newly covered points, breaking ties by
minimizing the number of previously covered points (Section 3, `main.tex:400-405`). -/
def IsOverlapGreedyRun (S : Finset Point) (col : Point → κ)
    (L : List (Finset Point)) : Prop :=
  (∀ I ∈ L, IsMonochromaticIsland S col I) ∧
  L.toFinset.biUnion id = S ∧
  (∀ (t : ℕ) (ht : t < L.length),
    let U := S \ coveredBefore L t
    (L[t] ∩ U).Nonempty ∧
    ∀ J : Finset Point, IsMonochromaticIsland S col J →
      (J ∩ U).card ≤ (L[t] ∩ U).card ∧
      ((J ∩ U).card = (L[t] ∩ U).card →
        (L[t] ∩ coveredBefore L t).card ≤ (J ∩ coveredBefore L t).card))

theorem isOverlapGreedyRun_iff {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} :
    IsOverlapGreedyRun S col L ↔
      (∀ I ∈ L, IsMonochromaticIsland S col I) ∧
      L.toFinset.biUnion id = S ∧
      (∀ (t : ℕ) (ht : t < L.length),
        let U := S \ coveredBefore L t
        (L[t] ∩ U).Nonempty ∧
        ∀ J : Finset Point, IsMonochromaticIsland S col J →
          (J ∩ U).card ≤ (L[t] ∩ U).card ∧
          ((J ∩ U).card = (L[t] ∩ U).card →
            (L[t] ∩ coveredBefore L t).card ≤ (J ∩ coveredBefore L t).card)) := Iff.rfl

theorem IsOverlapGreedyRun.isIslandCover {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L) :
    IsIslandCover S col L.toFinset :=
  ⟨fun I hI ↦ hL.1 I (List.mem_toFinset.mp hI), hL.2.1⟩

theorem IsOverlapGreedyRun.nodup {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · obtain ⟨p, hp⟩ := (hL.2.2 j.val j.isLt).1
    rw [Finset.mem_inter, Finset.mem_sdiff] at hp
    have hcov : p ∈ coveredBefore L j.val :=
      mem_coveredBefore_iff.mpr ⟨i.val, lt_min hlt i.isLt, by rw [hij]; exact hp.1⟩
    exact hp.2.2 hcov
  · obtain ⟨p, hp⟩ := (hL.2.2 i.val i.isLt).1
    rw [Finset.mem_inter, Finset.mem_sdiff] at hp
    have hcov : p ∈ coveredBefore L i.val :=
      mem_coveredBefore_iff.mpr ⟨j.val, lt_min hgt j.isLt, by rw [← hij]; exact hp.1⟩
    exact hp.2.2 hcov

/-- Every extreme point of an island `L[t]` chosen by overlap-greedy is newly covered at step `t`,
i.e. it was not covered by any earlier island `L[j]` (`j < t`). -/
theorem IsOverlapGreedyRun.extreme_notMem_coveredBefore {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    {t : ℕ} (ht : t < L.length) {p : Point} (hp : p ∈ L[t])
    (hext : p ∉ convexHull ℝ (((L[t]).erase p : Finset Point) : Set Point)) :
    p ∉ coveredBefore L t := by
  intro hcov
  have hI := hL.1 _ (List.getElem_mem ht)
  by_cases hcard : 2 ≤ (L[t]).card
  · have hJ := hI.erase_extreme hcard hext
    have hU_eq : (L[t]).erase p ∩ (S \ coveredBefore L t) = L[t] ∩ (S \ coveredBefore L t) := by
      ext q
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, hq⟩, hqS, hqC⟩; exact ⟨hq, hqS, hqC⟩
      · rintro ⟨hq, hqS, hqC⟩
        refine ⟨⟨fun hqp ↦ hqC (hqp ▸ hcov), hq⟩, hqS, hqC⟩
    have htie := ((hL.2.2 t ht).2 ((L[t]).erase p) hJ).2 (by rw [hU_eq])
    have hsub : (L[t]).erase p ∩ coveredBefore L t = (L[t] ∩ coveredBefore L t).erase p := by
      ext q; simp [Finset.mem_erase]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hp, hcov⟩)] at htie
    have hpos : 0 < (L[t] ∩ coveredBefore L t).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, hcov⟩⟩
    omega
  · have hcard1 : (L[t]).card = 1 := by
      have := hI.nonempty.card_pos; omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
    have hpq : p = q := by simpa [hq] using hp
    obtain ⟨r, hr⟩ := (hL.2.2 t ht).1
    rw [hq, Finset.mem_inter, Finset.mem_singleton, Finset.mem_sdiff] at hr
    exact hr.2.2 (hr.1 ▸ hpq ▸ hcov)

/-- Adding an uncovered point `p ∈ S \ coveredBefore L t` outside `L[t]` cannot yield a
monochromatic island (greedy maximality at step `t`). -/
theorem IsOverlapGreedyRun.not_isMonochromaticIsland_insert {S : Finset Point} {col : Point → κ}
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    {t : ℕ} (ht : t < L.length) {p : Point} (hpS : p ∈ S)
    (hpU : p ∉ coveredBefore L t) (hpNot : p ∉ L[t]) :
    ¬ IsMonochromaticIsland S col (insert p L[t]) := by
  intro hJ
  have hle := ((hL.2.2 t ht).2 (insert p L[t]) hJ).1
  have hmem : p ∈ S \ coveredBefore L t := Finset.mem_sdiff.mpr ⟨hpS, hpU⟩
  have hEq : insert p L[t] ∩ (S \ coveredBefore L t) =
      insert p (L[t] ∩ (S \ coveredBefore L t)) := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hq, hqU⟩
      · left; rfl
      · right; exact ⟨hq, hqU⟩
    · rintro (rfl | ⟨hq, hqU⟩)
      · exact ⟨Or.inl rfl, hmem⟩
      · exact ⟨Or.inr hq, hqU⟩
  rw [hEq, Finset.card_insert_of_notMem (by simp [hpNot])] at hle
  omega

/-- Families `ℱ 0, ..., ℱ (m - 1)` are compatible with islands `I 0, ..., I (m - 1)`
(Section 3, Definition *Compatible*, `main.tex:412-421`). -/
def AreCompatibleFamilies {m : ℕ} (I : Fin m → Finset Point)
    (ℱ : Fin m → Finset (Finset Point)) : Prop :=
  (Finset.univ.biUnion fun k ↦ (ℱ k).biUnion id) = Finset.univ.biUnion I ∧
  (∀ i : Fin m, (ℱ i).biUnion id ⊆ I i) ∧
  ((Finset.univ.biUnion ℱ : Finset (Finset Point)) : Set (Finset Point)).Pairwise fun A B ↦
    Disjoint (convexHull ℝ (A : Set Point)) (convexHull ℝ (B : Set Point))

theorem areCompatibleFamilies_iff {m : ℕ} {I : Fin m → Finset Point}
    {ℱ : Fin m → Finset (Finset Point)} :
    AreCompatibleFamilies I ℱ ↔
      (Finset.univ.biUnion fun k ↦ (ℱ k).biUnion id) = Finset.univ.biUnion I ∧
      (∀ i : Fin m, (ℱ i).biUnion id ⊆ I i) ∧
      ((Finset.univ.biUnion ℱ : Finset (Finset Point)) : Set (Finset Point)).Pairwise fun A B ↦
        Disjoint (convexHull ℝ (A : Set Point)) (convexHull ℝ (B : Set Point)) := Iff.rfl

/-- A finite family `P'` of islands is compatible with `I 0, ..., I (m - 1)` if there exists a
partition of `P'` into families `ℱ 0, ..., ℱ (m - 1)` compatible with `I`
(Section 3, `main.tex:422`). -/
def AreCompatibleIslands {m : ℕ} (I : Fin m → Finset Point)
    (P' : Finset (Finset Point)) : Prop :=
  ∃ ℱ : Fin m → Finset (Finset Point),
    Finset.univ.biUnion ℱ = P' ∧
    Pairwise (fun i j ↦ Disjoint (ℱ i) (ℱ j)) ∧
    AreCompatibleFamilies I ℱ

theorem areCompatibleIslands_iff {m : ℕ} {I : Fin m → Finset Point}
    {P' : Finset (Finset Point)} :
    AreCompatibleIslands I P' ↔
      ∃ ℱ : Fin m → Finset (Finset Point),
        Finset.univ.biUnion ℱ = P' ∧
        Pairwise (fun i j ↦ Disjoint (ℱ i) (ℱ j)) ∧
        AreCompatibleFamilies I ℱ := Iff.rfl

/-! ### Separating Lines (Section 4) -/

/-- A line `a * x + b * y = c` in the Euclidean plane `ℝ²`, with `(a, b) ≠ (0, 0)`. -/
@[ext] structure Line2D where
  /-- Coefficient of the first coordinate `x`. -/
  a : ℝ
  /-- Coefficient of the second coordinate `y`. -/
  b : ℝ
  /-- Right-hand side constant. -/
  c : ℝ
  /-- Non-degeneracy of the normal vector `(a, b)`. -/
  ne_zero : a ≠ 0 ∨ b ≠ 0

/-- Signed affine functional `a * p₀ + b * p₁ - c` associated with a planar line. -/
@[expose] def Line2D.eval (l : Line2D) (p : Point) : ℝ :=
  l.a * p 0 + l.b * p 1 - l.c

theorem Line2D.eval_eq (l : Line2D) (p : Point) :
    l.eval p = l.a * p 0 + l.b * p 1 - l.c := rfl

/-- Line `l` strictly separates `p` and `q` if they lie in opposite open half-planes of `l`. -/
def Line2D.StrictlySeparates (l : Line2D) (p q : Point) : Prop :=
  l.eval p * l.eval q < 0

theorem Line2D.strictlySeparates_iff {l : Line2D} {p q : Point} :
    l.StrictlySeparates p q ↔
      (l.eval p < 0 ∧ 0 < l.eval q) ∨ (0 < l.eval p ∧ l.eval q < 0) := by
  unfold StrictlySeparates
  exact mul_neg_iff.trans or_comm

theorem Line2D.StrictlySeparates.symm {l : Line2D} {p q : Point}
    (h : l.StrictlySeparates p q) : l.StrictlySeparates q p := by
  unfold StrictlySeparates at h ⊢
  rwa [mul_comm]

/-- A finite set of lines avoids `S` if no point of `S` lies on any line in `L`. -/
def LinesAvoid (L : Finset Line2D) (S : Finset Point) : Prop :=
  ∀ l ∈ L, ∀ p ∈ S, l.eval p ≠ 0

theorem linesAvoid_iff {L : Finset Line2D} {S : Finset Point} :
    LinesAvoid L S ↔ ∀ l ∈ L, ∀ p ∈ S, l.eval p ≠ 0 := Iff.rfl

/-- A finite set of lines `L` separates `(S, col)` if `L` avoids `S` and every pair of points of
different colors is strictly separated by some line in `L` (Section 4, `main.tex:634-637`). -/
def LinesSeparate (S : Finset Point) (col : Point → κ) (L : Finset Line2D) : Prop :=
  LinesAvoid L S ∧
  ∀ p ∈ S, ∀ q ∈ S, col p ≠ col q → ∃ l ∈ L, l.StrictlySeparates p q

theorem linesSeparate_iff {S : Finset Point} {col : Point → κ} {L : Finset Line2D} :
    LinesSeparate S col L ↔
      LinesAvoid L S ∧
      ∀ p ∈ S, ∀ q ∈ S, col p ≠ col q → ∃ l ∈ L, l.StrictlySeparates p q := Iff.rfl

/-- Given any finite set `S` and two distinct points `p ≠ q`, there exists a line avoiding `S`
that strictly separates `p` and `q`. -/
theorem exists_line2D_avoiding_separating (S : Finset Point) {p q : Point} (hpq : p ≠ q) :
    ∃ l : Line2D, (∀ s ∈ S, l.eval s ≠ 0) ∧ l.StrictlySeparates p q := by
  let a := q 0 - p 0
  let b := q 1 - p 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    fin_cases i
    · change p 0 = q 0; linarith [h.1]
    · change p 1 = q 1; linarith [h.2]
  let f : Point → ℝ := fun s ↦ a * s 0 + b * s 1
  have hlt : f p < f q := by
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases hab with ha | hb
      · positivity
      · positivity
    have hdiff : f q - f p = a ^ 2 + b ^ 2 := by
      simp only [f, a, b]; ring
    linarith
  have hinf : (Set.Ioo (f p) (f q)).Infinite := Set.Ioo_infinite hlt
  have hfin : (S.image f : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨c, hcIoo, hcNot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨⟨a, b, c, hab⟩, fun s hs ↦ ?_, ?_⟩
  · intro heq
    have hfs : f s = c := by
      have : a * s 0 + b * s 1 - c = 0 := heq
      linarith
    exact hcNot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, hfs⟩))
  · rw [Line2D.strictlySeparates_iff]
    left
    exact ⟨by change f p - c < 0; linarith [hcIoo.1], by change 0 < f q - c; linarith [hcIoo.2]⟩

theorem exists_linesSeparate (S : Finset Point) (col : Point → κ) :
    ∃ L : Finset Line2D, LinesSeparate S col L := by
  classical
  let pairs := (S ×ˢ S).filter fun pq ↦ col pq.1 ≠ col pq.2
  have hex : ∀ pq ∈ pairs,
      ∃ l : Line2D, (∀ s ∈ S, l.eval s ≠ 0) ∧ l.StrictlySeparates pq.1 pq.2 := by
    intro pq hpq
    have hcol : col pq.1 ≠ col pq.2 := (Finset.mem_filter.mp hpq).2
    exact exists_line2D_avoiding_separating S (fun h ↦ hcol (congr_arg col h))
  choose f hf using fun pq : {x // x ∈ pairs} ↦ hex pq.1 pq.2
  refine ⟨pairs.attach.image f, ?_, ?_⟩
  · intro l hl s hs
    rcases Finset.mem_image.mp hl with ⟨pq, _, rfl⟩
    exact (hf pq).1 s hs
  · intro p hp q hq hcol
    have hpq : (p, q) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hcol⟩
    exact ⟨f ⟨(p, q), hpq⟩,
      Finset.mem_image.mpr ⟨⟨(p, q), hpq⟩, Finset.mem_attach _ _, rfl⟩,
      (hf ⟨(p, q), hpq⟩).2⟩

/-- Minimum cardinality `Opt_L` of a set of separating lines for `(S, col)`. -/
noncomputable def optLines (S : Finset Point) (col : Point → κ) : ℕ :=
  sInf {k : ℕ | ∃ L : Finset Line2D, LinesSeparate S col L ∧ L.card = k}

theorem exists_optLines (S : Finset Point) (col : Point → κ) :
    ∃ L : Finset Line2D, LinesSeparate S col L ∧ L.card = optLines S col := by
  obtain ⟨L, hL⟩ := exists_linesSeparate S col
  have hne : {k : ℕ | ∃ L' : Finset Line2D, LinesSeparate S col L' ∧ L'.card = k}.Nonempty :=
    ⟨L.card, L, hL, rfl⟩
  exact Nat.sInf_mem hne

theorem optLines_le_card {S : Finset Point} {col : Point → κ} {L : Finset Line2D}
    (hL : LinesSeparate S col L) : optLines S col ≤ L.card :=
  Nat.sInf_le ⟨L, hL, rfl⟩

end Islands

end Papers.arxiv_2402_13340
