module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmas Kravaris, "Lower Bounds for the
   Universal TSP on the Plane", arXiv:2412.16448, https://arxiv.org/abs/2412.16448, DOI:
   https://doi.org/10.1007/s00454-026-00850-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16448.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining Many Backtracks: TSP Upper Bound and Charging Argument

Formalization of Section 6 of Cosmas Kravaris, *"Lower bounds for the universal TSP on the
plane"* (`main.tex`, `arXiv:2412.16448`), analyzing Case A
where every dyadic square up to scale `r` contains a backtrack:

- `Papers.arxiv_2412_16448.OrientedLine`, `Papers.arxiv_2412_16448.PassesThrough`,
  `Papers.arxiv_2412_16448.BacktrackChoice`, `Papers.arxiv_2412_16448.badSquares`,
  `Papers.arxiv_2412_16448.backtrackSet`, and `Papers.arxiv_2412_16448.badSigma`.
- `Papers.arxiv_2412_16448.card_badSquares_le` and
  `Papers.arxiv_2412_16448.backtrackSet_card_le`.
- `Papers.arxiv_2412_16448.backtrack_tsp_le` (Lemma 6.1):
  `tsp S ≤ Real.sqrt 2 + 4 * w * badSigma`.
- `Papers.arxiv_2412_16448.backtrack_charging` (Lemma 6.2) and
  `Papers.arxiv_2412_16448.backtrack_ratio_of_sigma_gt`: three-case charging bound and
  competitive ratio lower bound `orderCost S / tsp S ≥ l / (5760 * w)`.

## Source correspondence and formalization notes

- `main.tex`, Section 6 (lines 493–618).
- Because closed dyadic squares share boundaries and a backtrack's middle strip segment can
  extend up to `4 * 2^(-ct)` from `Q` into the concentric `11×` grid neighborhood, we formalize the
  sharp constants `2^(r + 5)`, `288`, `3456 / 2^c`, and `5760 * w` (with threshold
  `37440 / w + 34560 * r / (c * 2^c)`).
-/

public section

namespace Papers.arxiv_2412_16448

/-! ### Dyadic square grid combinatorics and dilations -/

/-- Equivalence between dyadic squares at scale `t` and grid pairs `Fin (2^t) × Fin (2^t)`. -/
@[expose] def dyadicSquareEquiv (t : ℕ) : DyadicSquare t ≃ Fin (2 ^ t) × Fin (2 ^ t) where
  toFun Q := (Q.a, Q.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDyadicSquare (t : ℕ) : Fintype (DyadicSquare t) :=
  Fintype.ofEquiv (Fin (2 ^ t) × Fin (2 ^ t)) (dyadicSquareEquiv t).symm

theorem card_dyadicSquare (t : ℕ) : Fintype.card (DyadicSquare t) = 2 ^ (2 * t) := by
  rw [Fintype.card_congr (dyadicSquareEquiv t), Fintype.card_prod, Fintype.card_fin, ← pow_add,
    two_mul]

/-- Membership in the concentric `11×` grid neighborhood of a dyadic square `Q` at scale `t`. -/
@[expose] def memNineTimesDyadicSquare {t : ℕ} (Q : DyadicSquare t) (p : UnitSquare) : Prop :=
  ((Q.a.1 : ℝ) - 5) * dyadicSide t ≤ p.1 0 ∧ p.1 0 ≤ ((Q.a.1 : ℝ) + 6) * dyadicSide t ∧
  ((Q.b.1 : ℝ) - 5) * dyadicSide t ≤ p.1 1 ∧ p.1 1 ≤ ((Q.b.1 : ℝ) + 6) * dyadicSide t

theorem memNineTimesDyadicSquare_of_mem {t : ℕ} {Q : DyadicSquare t} {p : UnitSquare}
    (hp : memDyadicSquare Q p) : memNineTimesDyadicSquare Q p := by
  have hs : 0 < dyadicSide t := dyadicSide_pos t
  rcases hp with ⟨hx₁, hx₂, hy₁, hy₂⟩
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem dyadicSide_eq (t : ℕ) : dyadicSide t = (2 : ℝ) ^ (-(t : ℤ)) := rfl

private theorem normalCoord_eq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ x = -Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

private theorem tangentCoord_eq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := rfl

private theorem orderCost_eq {α : Type*} [MetricSpace α] [LinearOrder α] (S : Finset α) :
    orderCost S = pathCost (S.sort (· ≤ ·)) := rfl

@[simp] theorem dyadicSide_zero : dyadicSide 0 = 1 := by rw [dyadicSide_eq]; simp

theorem dyadicSide_anti {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : dyadicSide t₂ ≤ dyadicSide t₁ := by
  rw [dyadicSide_eq_inv_pow, dyadicSide_eq_inv_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem card_fin_sub_lt_le {N : ℕ} {c : ℝ} {K : ℕ} (S : Finset (Fin N))
    (hS : ∀ x ∈ S, |(x.1 : ℝ) - c| < (K : ℝ)) : S.card ≤ 2 * K := by
  by_cases hne : S.Nonempty
  · let x₀ : Fin N := S.min' hne
    have hx₀_bound : |(x₀.1 : ℝ) - c| < (K : ℝ) := hS x₀ (Finset.min'_mem S hne)
    have hdiff : ∀ x ∈ S, x.1 - x₀.1 < 2 * K := by
      intro x hx
      have hle : x₀.1 ≤ x.1 := Finset.min'_le S x hx
      have hxb : |(x.1 : ℝ) - c| < (K : ℝ) := hS x hx
      have hreal : ((x.1 - x₀.1 : ℕ) : ℝ) < ((2 * K : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
        linarith [(abs_lt.mp hxb).2, (abs_lt.mp hx₀_bound).1]
      exact Nat.cast_lt.mp hreal
    let f : S → Fin (2 * K) := fun x ↦ ⟨x.1.1 - x₀.1, hdiff x.1 x.2⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hval : x.1.1 - x₀.1 = y.1.1 - x₀.1 := congrArg Fin.val hxy
      have hx_ge : x₀.1 ≤ x.1.1 := Finset.min'_le S x.1 x.2
      have hy_ge : x₀.1 ≤ y.1.1 := Finset.min'_le S y.1 y.2
      ext; omega
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin (2 * K)) := Fintype.card_le_of_injective f hf_inj
      _ = 2 * K := Fintype.card_fin (2 * K)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem card_dyadicSquare_box_le (t C : ℕ) (p : UnitSquare)
    (P : DyadicSquare t → Prop)
    (hP : ∀ Q : DyadicSquare t, P Q →
      ((Q.a.1 : ℝ) - C) * dyadicSide t ≤ p.1 0 ∧
      p.1 0 ≤ ((Q.a.1 : ℝ) + (C + 1 : ℕ)) * dyadicSide t ∧
      ((Q.b.1 : ℝ) - C) * dyadicSide t ≤ p.1 1 ∧
      p.1 1 ≤ ((Q.b.1 : ℝ) + (C + 1 : ℕ)) * dyadicSide t) :
    (@Finset.filter _ P (Classical.decPred _) Finset.univ).card ≤
      (2 * (C + 1)) * (2 * (C + 1)) := by
  classical
  let S : Finset (DyadicSquare t) := @Finset.filter _ P (Classical.decPred _) Finset.univ
  have hs : 0 < dyadicSide t := dyadicSide_pos t
  have hproj : ∀ (f : DyadicSquare t → Fin (2 ^ t)) (x₀ : ℝ),
      (∀ Q ∈ S, ((f Q).1 : ℝ) - C ≤ x₀ ∧ x₀ ≤ ((f Q).1 : ℝ) + (C + 1 : ℕ)) →
      (S.image f).card ≤ 2 * (C + 1) := by
    intro f x₀ hf
    refine card_fin_sub_lt_le (c := x₀ - 1 / 2) (K := C + 1) (S.image f) ?_
    intro a ha; rcases Finset.mem_image.mp ha with ⟨Q, hQ, rfl⟩
    rcases hf Q hQ with ⟨h₁, h₂⟩
    push_cast at h₂ ⊢; rw [abs_lt]; constructor <;> linarith
  have hA : (S.image DyadicSquare.a).card ≤ 2 * (C + 1) :=
    hproj DyadicSquare.a (p.1 0 / dyadicSide t) fun Q hQ ↦ by
      rcases hP Q (Finset.mem_filter.mp hQ).2 with ⟨hx₁, hx₂, _, _⟩
      exact ⟨(le_div_iff₀ hs).mpr hx₁, (div_le_iff₀ hs).mpr hx₂⟩
  have hB : (S.image DyadicSquare.b).card ≤ 2 * (C + 1) :=
    hproj DyadicSquare.b (p.1 1 / dyadicSide t) fun Q hQ ↦ by
      rcases hP Q (Finset.mem_filter.mp hQ).2 with ⟨_, _, hy₁, hy₂⟩
      exact ⟨(le_div_iff₀ hs).mpr hy₁, (div_le_iff₀ hs).mpr hy₂⟩
  have hsub : S.image (fun Q : DyadicSquare t ↦ (Q.a, Q.b)) ⊆
      (S.image DyadicSquare.a) ×ˢ (S.image DyadicSquare.b) := by
    intro ab hab; rcases Finset.mem_image.mp hab with ⟨Q, hQ, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hQ, Finset.mem_image_of_mem _ hQ⟩
  calc S.card = (S.image (fun Q : DyadicSquare t ↦ (Q.a, Q.b))).card :=
      (Finset.card_image_of_injective S (dyadicSquareEquiv t).injective).symm
    _ ≤ ((S.image DyadicSquare.a) ×ˢ (S.image DyadicSquare.b)).card := Finset.card_le_card hsub
    _ = (S.image DyadicSquare.a).card * (S.image DyadicSquare.b).card := Finset.card_product _ _
    _ ≤ (2 * (C + 1)) * (2 * (C + 1)) := Nat.mul_le_mul hA hB

private theorem card_dyadicSquare_memNineTimes_le (t : ℕ) (p : UnitSquare) :
    (@Finset.filter _ (fun Q : DyadicSquare t ↦ memNineTimesDyadicSquare Q p)
      (Classical.decPred _) Finset.univ).card ≤ 144 := by
  refine (card_dyadicSquare_box_le t 5 p _ ?_).trans (by norm_num)
  intro Q ⟨hx₁, hx₂, hy₁, hy₂⟩
  exact ⟨by norm_num; exact hx₁, by norm_num; exact hx₂,
    by norm_num; exact hy₁, by norm_num; exact hy₂⟩

private theorem card_dyadicSquare_mem_le (t : ℕ) (p : UnitSquare) :
    (@Finset.filter _ (fun Q : DyadicSquare t ↦ memDyadicSquare Q p)
      (Classical.decPred _) Finset.univ).card ≤ 4 := by
  refine (card_dyadicSquare_box_le t 0 p _ ?_).trans (by norm_num)
  intro Q ⟨hx₁, hx₂, hy₁, hy₂⟩
  exact ⟨by simpa using hx₁, by simpa using hx₂, by simpa using hy₁, by simpa using hy₂⟩

/-! ### Oriented lines, bad squares, and backtracking sets -/

/-- An oriented line `{x ∈ ℝ^2 : normalCoord (gridAngle M angleIdx) x = offset}` of slope
`2π angleIdx / M` and normal offset `offset`. -/
structure OrientedLine (M : ℕ) where
  /-- Slope index `k ∈ ZMod M` determining angle `2π k / M`. -/
  angleIdx : ZMod M
  /-- Normal offset `b` defining the line `normalCoord θ x = b`. -/
  offset : ℝ

/-- Condition that an oriented line `L` passes through (is parallel to and within `(1/4) 2^(-t) w`
in normal offset of) a scaled backtrack `bt` at scale `t`. -/
@[expose] def PassesThrough {M t : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (_Q : DyadicSquare t)
    (bt : Backtrack M le (dyadicSide t * l) (dyadicSide t * w)) : Prop :=
  L.angleIdx = bt.angleIdx ∧ |L.offset - bt.offset| ≤ (1 / 4 : ℝ) * (dyadicSide t * w)

/-- A choice of a scaled backtrack inside every dyadic square `Q` at every scale `k ≤ r`
(Case A of Section 2 and Section 6). -/
structure BacktrackChoice (M r : ℕ) (le : LinearOrder UnitSquare) (l w : ℝ) where
  /-- Chosen backtrack inside `Q` at scale `k ≤ r`. -/
  bt : ∀ (k : ℕ), k ≤ r → DyadicSquare k →
    Backtrack M le (dyadicSide k * l) (dyadicSide k * w)
  /-- The base point `p` lies in `Q`. -/
  p_mem : ∀ (k : ℕ) (hk : k ≤ r) (Q : DyadicSquare k),
    memDyadicSquare Q (bt k hk Q).p
  /-- The full Euclidean first rectangle `R₁ ⊂ ℝ^2` lies in `Q`. -/
  rect₁_mem : ∀ (k : ℕ) (hk : k ≤ r) (Q : DyadicSquare k) (x : EuclideanSpace ℝ (Fin 2)),
    x ∈ (bt k hk Q).rect₁R → memDyadicSquareR Q x
  /-- The full Euclidean second rectangle `R₂ ⊂ ℝ^2` lies in `Q`. -/
  rect₂_mem : ∀ (k : ℕ) (hk : k ≤ r) (Q : DyadicSquare k) (x : EuclideanSpace ℝ (Fin 2)),
    x ∈ (bt k hk Q).rect₂R → memDyadicSquareR Q x

private theorem mul_le_of_mem_Icc_div {r c t : ℕ} (ht : t ∈ Finset.Icc 0 (r / c)) :
    c * t ≤ r :=
  (Nat.mul_le_mul_left c (Finset.mem_Icc.mp ht).2).trans (Nat.mul_div_le r c)

/-- The finite set `Bad_{ct}` of dyadic squares at scale `c * t` whose chosen backtrack is
aligned with `L`. -/
@[expose] noncomputable def badSquares {M r : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (c t : ℕ) (ht : c * t ≤ r)
    (choice : BacktrackChoice M r le l w) : Finset (DyadicSquare (c * t)) :=
  @Finset.filter _ (fun Q : DyadicSquare (c * t) ↦ PassesThrough L Q (choice.bt (c * t) ht Q))
    (Classical.decPred _) Finset.univ

theorem mem_badSquares_iff {M r : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    {L : OrientedLine M} {c t : ℕ} {ht : c * t ≤ r}
    {choice : BacktrackChoice M r le l w} {Q : DyadicSquare (c * t)} :
    Q ∈ badSquares L c t ht choice ↔ PassesThrough L Q (choice.bt (c * t) ht Q) := by
  simp only [badSquares, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The backtracking point set `S = ⋃_{t=0}^{⌊r/c⌋} ⋃_{Q ∈ Bad_{ct}} {p_Q}` constructed from
a line `L` and scale sparsity `c`. -/
noncomputable def backtrackSet {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w) :
    Finset UnitSquare :=
  (Finset.Icc 0 (r / c)).biUnion fun t ↦
    if ht : c * t ≤ r then
      (badSquares L c t ht choice).image fun Q ↦ (choice.bt (c * t) ht Q).p
    else ∅

theorem mem_backtrackSet_iff {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    {L : OrientedLine M} {r c : ℕ} {choice : BacktrackChoice M r le l w} {x : UnitSquare} :
    x ∈ backtrackSet L r c choice ↔
      ∃ (t : ℕ) (ht : c * t ≤ r) (Q : DyadicSquare (c * t)),
        t ≤ r / c ∧ Q ∈ badSquares L c t ht choice ∧ (choice.bt (c * t) ht Q).p = x := by
  simp only [backtrackSet, Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and]
  constructor
  · rintro ⟨t, ht_div, hx⟩
    split_ifs at hx with ht
    · rcases Finset.mem_image.mp hx with ⟨Q, hQ, rfl⟩; exact ⟨t, ht, Q, ht_div, hQ, rfl⟩
    · simp at hx
  · rintro ⟨t, ht, Q, ht_div, hQ, rfl⟩
    refine ⟨t, ht_div, ?_⟩
    simp only [ht, ↓reduceDIte]; exact Finset.mem_image.mpr ⟨Q, hQ, rfl⟩

/-- The scale-weighted bad-square sum `Σ = ∑_{t=0}^{⌊r/c⌋} ∑_{Q ∈ Bad_{ct}} 2^(-ct)`. -/
@[expose] noncomputable def badSigma {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w) : ℝ :=
  ∑ t ∈ Finset.Icc 0 (r / c),
    if ht : c * t ≤ r then ∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t) else 0

theorem badSigma_nonneg {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w) :
    0 ≤ badSigma L r c choice := by
  unfold badSigma
  refine Finset.sum_nonneg fun t _ ↦ ?_
  split_ifs with ht
  · exact Finset.sum_nonneg fun Q (_ : Q ∈ badSquares L c t ht choice) ↦
      (dyadicSide_pos (c * t)).le
  · exact le_rfl

private abbrev ScaleTIdx (r c : ℕ) := {t : ℕ // t ∈ Finset.Icc 0 (r / c)}
private abbrev ScalePair (r c : ℕ) := Σ t : ScaleTIdx r c, DyadicSquare (c * t.1)

private noncomputable def allBadPairs {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w) :
    Finset (ScalePair r c) := by
  classical
  exact (Finset.Icc 0 (r / c)).attach.biUnion fun t ↦
    (badSquares L c t.1 (mul_le_of_mem_Icc_div t.2) choice).image fun Q ↦ ⟨t, Q⟩

private theorem mem_allBadPairs_iff {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    {L : OrientedLine M} {r c : ℕ} {choice : BacktrackChoice M r le l w}
    {u : ScalePair r c} :
    u ∈ allBadPairs L r c choice ↔
      u.2 ∈ badSquares L c u.1.1 (mul_le_of_mem_Icc_div u.1.2) choice := by
  classical
  simp only [allBadPairs, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
  constructor
  · rintro ⟨t', Q', hQ', h_eq⟩
    rcases u with ⟨t₀, Q₀⟩
    have ht_eq : t' = t₀ := (Sigma.mk.inj_iff.mp h_eq).1; subst ht_eq
    have hq_eq : Q' = Q₀ := eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2; subst hq_eq; exact hQ'
  · intro hQ; exact ⟨u.1, u.2, hQ, rfl⟩

private theorem sum_allBadPairs_eq_mul_badSigma {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w) (α : ℝ) :
    ∑ u ∈ allBadPairs L r c choice, α * dyadicSide (c * u.1.1) = α * badSigma L r c choice := by
  classical
  have hdisj : ((Finset.Icc 0 (r / c)).attach : Set (ScaleTIdx r c)).PairwiseDisjoint
      (fun t ↦ (badSquares L c t.1 (mul_le_of_mem_Icc_div t.2) choice).image
        fun Q ↦ (⟨t, Q⟩ : ScalePair r c)) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun u h₁ h₂ ↦ hne ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, hq⟩
    exact (Sigma.mk.inj_iff.mp hq).1.symm
  calc
    ∑ u ∈ allBadPairs L r c choice, α * dyadicSide (c * u.1.1)
      = ∑ t ∈ (Finset.Icc 0 (r / c)).attach,
          ∑ u ∈ (badSquares L c t.1 (mul_le_of_mem_Icc_div t.2) choice).image
            (fun Q ↦ (⟨t, Q⟩ : ScalePair r c)), α * dyadicSide (c * u.1.1) :=
        Finset.sum_biUnion hdisj
    _ = ∑ t ∈ (Finset.Icc 0 (r / c)).attach,
          α * (if ht : c * t.1 ≤ r then
            ∑ _Q ∈ badSquares L c t.1 ht choice, dyadicSide (c * t.1) else 0) := by
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        have ht := mul_le_of_mem_Icc_div t'.2
        simp only [ht, ↓reduceDIte, Finset.mul_sum]
        rw [Finset.sum_image fun Q₁ _ Q₂ _ hq ↦ eq_of_heq (Sigma.mk.inj_iff.mp hq).2]
    _ = α * badSigma L r c choice := by
        unfold badSigma; rw [Finset.mul_sum]
        exact Finset.sum_attach (Finset.Icc 0 (r / c)) fun t ↦
          α * (if ht : c * t ≤ r then
            ∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t) else 0)

/-! ### Line-incidence bound and cardinality of `backtrackSet` -/

private theorem normalCoord_sub_grid_le {k : ℕ} (θ : ℝ) (Q : DyadicSquare k) {p : UnitSquare}
    (hp : memDyadicSquare Q p) :
    |normalCoord θ p.1 -
      (-Real.sin θ * ((Q.a.1 : ℝ) * dyadicSide k) +
        Real.cos θ * ((Q.b.1 : ℝ) * dyadicSide k))| ≤ 2 * dyadicSide k := by
  have hs : 0 < dyadicSide k := dyadicSide_pos k
  rcases hp with ⟨hx₁, hx₂, hy₁, hy₂⟩
  rw [show normalCoord θ p.1 -
        (-Real.sin θ * ((Q.a.1 : ℝ) * dyadicSide k) +
          Real.cos θ * ((Q.b.1 : ℝ) * dyadicSide k)) =
      -Real.sin θ * (p.1 0 - (Q.a.1 : ℝ) * dyadicSide k) +
        Real.cos θ * (p.1 1 - (Q.b.1 : ℝ) * dyadicSide k) by rw [normalCoord_eq]; ring]
  calc
    |-Real.sin θ * (p.1 0 - (Q.a.1 : ℝ) * dyadicSide k) +
        Real.cos θ * (p.1 1 - (Q.b.1 : ℝ) * dyadicSide k)|
      ≤ |Real.sin θ| * |p.1 0 - (Q.a.1 : ℝ) * dyadicSide k| +
          |Real.cos θ| * |p.1 1 - (Q.b.1 : ℝ) * dyadicSide k| := by
        simpa [abs_mul, abs_neg] using
          abs_add_le (-Real.sin θ * (p.1 0 - (Q.a.1 : ℝ) * dyadicSide k))
            (Real.cos θ * (p.1 1 - (Q.b.1 : ℝ) * dyadicSide k))
    _ ≤ 1 * dyadicSide k + 1 * dyadicSide k := by
        gcongr
        · exact Real.abs_sin_le_one θ
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · exact Real.abs_cos_le_one θ
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 2 * dyadicSide k := by ring

/-- At most `12 * 2^(c * t)` dyadic squares of scale `c * t` can have a backtrack aligned with a
fixed line `L` when `0 < w ≤ 1`. -/
theorem card_badSquares_le {M r : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (_hw₀ : 0 < w) (hw₁ : w ≤ 1) (L : OrientedLine M) (c t : ℕ) (ht : c * t ≤ r)
    (choice : BacktrackChoice M r le l w) :
    (badSquares L c t ht choice).card ≤ 12 * 2 ^ (c * t) := by
  classical
  let k := c * t
  let S := badSquares L c t ht choice
  let θ := gridAngle M L.angleIdx
  have hs : 0 < dyadicSide k := dyadicSide_pos k
  have hline_grid : ∀ Q ∈ S,
      |-Real.sin θ * (Q.a.1 : ℝ) + Real.cos θ * (Q.b.1 : ℝ) - (2 : ℝ) ^ k * L.offset| < 3 := by
    intro Q hQ
    rcases mem_badSquares_iff.mp hQ with ⟨hang, hoff⟩
    let bt := choice.bt k ht Q
    have hp_near : |normalCoord θ bt.p.1 - bt.offset| < (dyadicSide k * w) / 2 := by
      have := bt.p_near_line; rwa [← hang] at this
    have hp_line : |normalCoord θ bt.p.1 - L.offset| < (3 / 4 : ℝ) * (dyadicSide k * w) := by
      have htri := abs_sub_le (normalCoord θ bt.p.1) bt.offset L.offset
      rw [abs_sub_comm bt.offset L.offset] at htri; linarith
    have hgrid := normalCoord_sub_grid_le θ Q (choice.p_mem k ht Q)
    have hscaled :
        |-Real.sin θ * ((Q.a.1 : ℝ) * dyadicSide k) +
          Real.cos θ * ((Q.b.1 : ℝ) * dyadicSide k) - L.offset| < 3 * dyadicSide k := by
      have htri := abs_sub_le
        (-Real.sin θ * ((Q.a.1 : ℝ) * dyadicSide k) + Real.cos θ * ((Q.b.1 : ℝ) * dyadicSide k))
        (normalCoord θ bt.p.1) L.offset
      rw [abs_sub_comm (normalCoord θ bt.p.1)] at hgrid
      have hw_le : (3 / 4 : ℝ) * (dyadicSide k * w) ≤ (3 / 4 : ℝ) * dyadicSide k := by nlinarith
      linarith
    have hpow_eq : (2 : ℝ) ^ k * dyadicSide k = 1 := by
      rw [dyadicSide_eq_inv_pow, mul_one_div_cancel (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hscaled (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
    have hmul_lhs :
        (2 : ℝ) ^ k * |-Real.sin θ * ((Q.a.1 : ℝ) * dyadicSide k) +
          Real.cos θ * ((Q.b.1 : ℝ) * dyadicSide k) - L.offset| =
        |-Real.sin θ * (Q.a.1 : ℝ) + Real.cos θ * (Q.b.1 : ℝ) - (2 : ℝ) ^ k * L.offset| := by
      conv_lhs => rw [← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), ← abs_mul]
      congr 1; linear_combination
        (-Real.sin θ * (Q.a.1 : ℝ) + Real.cos θ * (Q.b.1 : ℝ)) * hpow_eq
    linarith
  have htrig : (1 / 2 : ℝ) ≤ |Real.cos θ| ∨ (1 / 2 : ℝ) ≤ |Real.sin θ| := by
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    by_cases hcos : (1 / 2 : ℝ) ≤ |Real.cos θ|
    · exact Or.inl hcos
    · right; push Not at hcos
      have hlt : |Real.cos θ| < |(1 / 2 : ℝ)| := by
        rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hcos_sq : Real.cos θ ^ 2 < 1 / 4 := by linarith [sq_lt_sq.mpr hlt]
      have hsin_sq : |(1 / 2 : ℝ)| ≤ |Real.sin θ| := sq_le_sq.mp (by linarith)
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsin_sq
  have hdiv_six : ∀ x d : ℝ, |x| < 3 → (1 / 2 : ℝ) ≤ |d| → |x / d| < (6 : ℕ) := by
    intro x d hx hd; rw [abs_div]
    calc |x| / |d| < 3 / |d| := div_lt_div_of_pos_right hx (by linarith)
      _ ≤ 3 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
      _ = (6 : ℕ) := by norm_num
  have hbound_card :
      ∀ (f g : DyadicSquare k → Fin (2 ^ k)) (c0 : Fin (2 ^ k) → ℝ),
      (∀ Q₁ Q₂, f Q₁ = f Q₂ → g Q₁ = g Q₂ → Q₁ = Q₂) →
      (∀ Q ∈ S, |((g Q).1 : ℝ) - c0 (f Q)| < (6 : ℕ)) →
      S.card ≤ 12 * 2 ^ k := by
    intro f g c0 hfg hnear
    have hfib : ∀ a : Fin (2 ^ k), (S.filter fun Q : DyadicSquare k ↦ f Q = a).card ≤ 12 := by
      intro a
      let Sa := S.filter fun Q : DyadicSquare k ↦ f Q = a
      have hinj : Set.InjOn g (Sa : Set (DyadicSquare k)) :=
        fun Q₁ h₁ Q₂ h₂ hg ↦ hfg Q₁ Q₂
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hg
      rw [← Finset.card_image_of_injOn hinj]
      refine (card_fin_sub_lt_le (c := c0 a) (K := 6) _ ?_).trans (by norm_num)
      intro b hb; rcases Finset.mem_image.mp hb with ⟨Q, hQ, rfl⟩
      rcases Finset.mem_filter.mp hQ with ⟨hQS, hfQ⟩
      simpa [hfQ] using hnear Q hQS
    calc
      S.card = ∑ a : Fin (2 ^ k), (S.filter fun Q : DyadicSquare k ↦ f Q = a).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext Q; simp
        · intro a₁ _ a₂ _ hne
          refine Finset.disjoint_left.mpr fun Q h₁ h₂ ↦ hne ?_
          exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
      _ ≤ ∑ _a : Fin (2 ^ k), 12 := Finset.sum_le_sum fun a _ ↦ hfib a
      _ = 12 * 2 ^ k := by simp [Nat.mul_comm]
  rcases htrig with hcos | hsin
  · refine hbound_card DyadicSquare.a DyadicSquare.b
      (fun a ↦ ((2 : ℝ) ^ k * L.offset + Real.sin θ * (a.1 : ℝ)) / Real.cos θ)
      (fun Q₁ Q₂ ha hb ↦ by cases Q₁; cases Q₂; simp only at ha hb; simp [ha, hb]) ?_
    intro Q hQ
    have hcos_ne : Real.cos θ ≠ 0 := by intro h; rw [h, abs_zero] at hcos; linarith
    have hdiff :
        (Q.b.1 : ℝ) - ((2 : ℝ) ^ k * L.offset + Real.sin θ * (Q.a.1 : ℝ)) / Real.cos θ =
        (-Real.sin θ * (Q.a.1 : ℝ) + Real.cos θ * (Q.b.1 : ℝ) -
          (2 : ℝ) ^ k * L.offset) / Real.cos θ := by field_simp [hcos_ne]; ring
    rw [hdiff]; exact hdiv_six _ _ (hline_grid Q hQ) hcos
  · refine hbound_card DyadicSquare.b DyadicSquare.a
      (fun b ↦ (Real.cos θ * (b.1 : ℝ) - (2 : ℝ) ^ k * L.offset) / Real.sin θ)
      (fun Q₁ Q₂ hb ha ↦ by cases Q₁; cases Q₂; simp only at ha hb; simp [ha, hb]) ?_
    intro Q hQ
    have hsin_ne : Real.sin θ ≠ 0 := by intro h; rw [h, abs_zero] at hsin; linarith
    have hdiff :
        (Q.a.1 : ℝ) - (Real.cos θ * (Q.b.1 : ℝ) - (2 : ℝ) ^ k * L.offset) / Real.sin θ =
        -((-Real.sin θ * (Q.a.1 : ℝ) + Real.cos θ * (Q.b.1 : ℝ) -
          (2 : ℝ) ^ k * L.offset) / Real.sin θ) := by field_simp [hsin_ne]; ring
    rw [hdiff, abs_neg]; exact hdiv_six _ _ (hline_grid Q hQ) hsin

private theorem sum_two_pow_le (r : ℕ) :
    ∑ k ∈ Finset.Icc 0 r, 2 ^ k ≤ 2 ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 0 (r + 1) = insert (r + 1) (Finset.Icc 0 r) := by
      ext k; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hpow : 2 ^ (r + 1) + 2 ^ (r + 1) = 2 ^ (r + 2) := by ring
    omega

private theorem sum_dyadic_scale_le {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {r c : ℕ} (hc : 1 ≤ c) (f : ℕ → α) (hf : ∀ k, 0 ≤ f k) :
    ∑ t ∈ Finset.Icc 0 (r / c), f (c * t) ≤ ∑ k ∈ Finset.Icc 0 r, f k := by
  have hinj : Set.InjOn (fun t : ℕ ↦ c * t) (Finset.Icc 0 (r / c)) :=
    fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h
  have himg : (Finset.Icc 0 (r / c)).image (fun t ↦ c * t) ⊆ Finset.Icc 0 r := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, mul_le_of_mem_Icc_div ht⟩
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ hf _

/-- The backtracking set `S` has cardinality at most `2^(r + 5)` when `0 < w ≤ 1` and `1 ≤ c`. -/
theorem backtrackSet_card_le {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (hw₁ : w ≤ 1) (L : OrientedLine M) {r c : ℕ} (hc : 1 ≤ c)
    (choice : BacktrackChoice M r le l w) :
    (backtrackSet L r c choice).card ≤ 2 ^ (r + 5) := by
  classical
  calc (backtrackSet L r c choice).card
      ≤ ∑ t ∈ Finset.Icc 0 (r / c),
          (if ht : c * t ≤ r then
            (badSquares L c t ht choice).image fun Q ↦ (choice.bt (c * t) ht Q).p
          else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.Icc 0 (r / c), 12 * 2 ^ (c * t) :=
        Finset.sum_le_sum fun t ht ↦ by
          have hct : c * t ≤ r := mul_le_of_mem_Icc_div ht
          simp only [hct, ↓reduceDIte]
          exact Finset.card_image_le.trans (card_badSquares_le hw₀ hw₁ L c t hct choice)
    _ ≤ ∑ k ∈ Finset.Icc 0 r, 12 * 2 ^ k :=
        sum_dyadic_scale_le hc (fun k ↦ 12 * 2 ^ k) (fun _ ↦ Nat.zero_le _)
    _ = 12 * ∑ k ∈ Finset.Icc 0 r, 2 ^ k := by rw [← Finset.mul_sum]
    _ ≤ 12 * 2 ^ (r + 1) := Nat.mul_le_mul_left 12 (sum_two_pow_le r)
    _ ≤ 2 ^ (r + 5) := by have : 2 ^ (r + 5) = 16 * 2 ^ (r + 1) := (by ring); omega

/-! ### TSP upper bound (Lemma 6.1) -/

private theorem tangent_normal_norm_sq (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (tangentCoord θ v) ^ 2 + (normalCoord θ v) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [tangentCoord_eq, normalCoord_eq]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem tangentCoord_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ x - tangentCoord θ y = tangentCoord θ (x - y) := by
  rw [tangentCoord_eq, tangentCoord_eq, tangentCoord_eq]; simp only [PiLp.sub_apply]; ring

private theorem normalCoord_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ x - normalCoord θ y = normalCoord θ (x - y) := by
  rw [normalCoord_eq, normalCoord_eq, normalCoord_eq]; simp only [PiLp.sub_apply]; ring

private theorem abs_tangentCoord_sub_le_dist (θ : ℝ) (p q : UnitSquare) :
    |tangentCoord θ p.1 - tangentCoord θ q.1| ≤ dist p q := by
  rw [tangentCoord_sub, dist_unitSquare_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hsq := tangent_normal_norm_sq θ (p.1 - q.1)
  simp only [PiLp.sub_apply] at hsq; linarith [sq_nonneg (normalCoord θ (p.1 - q.1))]

private theorem dist_le_abs_tangent_add_normal (θ : ℝ) (p q : UnitSquare) :
    dist p q ≤ |tangentCoord θ p.1 - tangentCoord θ q.1| +
      |normalCoord θ p.1 - normalCoord θ q.1| := by
  rw [dist_unitSquare_eq, tangentCoord_sub, normalCoord_sub]
  have hsq := tangent_normal_norm_sq θ (p.1 - q.1); simp only [PiLp.sub_apply] at hsq
  calc Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2)
      = Real.sqrt ((tangentCoord θ (p.1 - q.1)) ^ 2 + (normalCoord θ (p.1 - q.1)) ^ 2) := by
        rw [hsq]
    _ ≤ Real.sqrt ((|tangentCoord θ (p.1 - q.1)| + |normalCoord θ (p.1 - q.1)|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h1 := (sq_abs (tangentCoord θ (p.1 - q.1))).symm
        have h2 := (sq_abs (normalCoord θ (p.1 - q.1))).symm
        nlinarith [abs_nonneg (tangentCoord θ (p.1 - q.1)), abs_nonneg (normalCoord θ (p.1 - q.1))]
    _ = |tangentCoord θ (p.1 - q.1)| + |normalCoord θ (p.1 - q.1)| :=
        Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))

private noncomputable def listSpan (θ : ℝ) : List UnitSquare → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (tangentCoord θ y.1 - tangentCoord θ x.1) + listSpan θ (y :: xs)

private theorem listSpan_le_sqrt_two (θ : ℝ) (L : List UnitSquare) :
    listSpan θ L ≤ Real.sqrt 2 := by
  have hlast : ∀ (M : List UnitSquare) (hM : M ≠ []) (x : UnitSquare),
      listSpan θ (x :: M) ≤ tangentCoord θ (M.getLast hM).1 - tangentCoord θ x.1 := by
    intro M; induction M with
    | nil => intro hM; exact absurd rfl hM
    | cons u us ih =>
      intro _ x; cases us with
      | nil => simp [listSpan]
      | cons v vs =>
        have hrec := ih (List.cons_ne_nil v vs) u
        simp only [List.getLast_cons_cons, listSpan] at hrec ⊢; linarith
  cases L with
  | nil => simp [listSpan]
  | cons a ms => cases ms with
    | nil => simp [listSpan]
    | cons b bs =>
      let z := (b :: bs).getLast (List.cons_ne_nil b bs)
      calc listSpan θ (a :: b :: bs)
          ≤ tangentCoord θ z.1 - tangentCoord θ a.1 := hlast (b :: bs) (List.cons_ne_nil b bs) a
        _ ≤ |tangentCoord θ z.1 - tangentCoord θ a.1| := le_abs_self _
        _ ≤ dist z a := abs_tangentCoord_sub_le_dist θ z a
        _ ≤ Real.sqrt 2 := dist_unitSquare_le_sqrt_two z a

private theorem pathCost_sorted_tangent_le (θ b : ℝ) (L : List UnitSquare)
    (hpair : L.Pairwise fun x y : UnitSquare ↦ tangentCoord θ x.1 ≤ tangentCoord θ y.1) :
    pathCost L ≤ listSpan θ L + 2 * (L.map fun x ↦ |normalCoord θ x.1 - b|).sum := by
  have hcons : ∀ (x : UnitSquare) (xs : List UnitSquare),
      ((x :: xs).Pairwise fun u v : UnitSquare ↦ tangentCoord θ u.1 ≤ tangentCoord θ v.1) →
      pathCost (x :: xs) ≤ listSpan θ (x :: xs) +
        |normalCoord θ x.1 - b| + 2 * (xs.map fun z ↦ |normalCoord θ z.1 - b|).sum := by
    intro x xs; induction xs generalizing x with
    | nil => intro _; simp [listSpan]
    | cons y ys ih =>
      intro hp; rcases List.pairwise_cons.mp hp with ⟨hxy_all, hp_tail⟩
      have hxy : tangentCoord θ x.1 ≤ tangentCoord θ y.1 := hxy_all y (List.mem_cons_self ..)
      have ih' := ih y hp_tail; rw [pathCost_cons_cons]
      simp only [listSpan, List.map_cons, List.sum_cons] at ih' ⊢
      have hd1 := dist_le_abs_tangent_add_normal θ x y
      have hd2 := abs_sub_le (normalCoord θ x.1) b (normalCoord θ y.1)
      rw [abs_sub_comm (tangentCoord θ x.1), abs_of_nonneg (by linarith)] at hd1
      rw [abs_sub_comm b (normalCoord θ y.1)] at hd2; linarith
  cases L with
  | nil => simp [listSpan]
  | cons x xs =>
    have hx := hcons x xs hpair; simp only [List.map_cons, List.sum_cons] at hx ⊢
    linarith [abs_nonneg (normalCoord θ x.1 - b)]

/-- **Lemma 6.1** (`main.tex`, lines 510–517): sorting `backtrackSet L r c choice` along `L`
produces a Hamiltonian path of length at most `Real.sqrt 2 + 4 * w * badSigma L r c choice`. -/
theorem backtrack_tsp_le {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (L : OrientedLine M) (r c : ℕ)
    (choice : BacktrackChoice M r le l w) :
    tsp (backtrackSet L r c choice) ≤ Real.sqrt 2 + 4 * w * badSigma L r c choice := by
  classical
  let S := backtrackSet L r c choice
  let θ := gridAngle M L.angleIdx
  let rRel : UnitSquare → UnitSquare → Bool :=
    fun x y ↦ decide (tangentCoord θ x.1 ≤ tangentCoord θ y.1)
  let L_ord := S.toList.mergeSort rRel
  have hpair :
      L_ord.Pairwise (fun x y : UnitSquare ↦ tangentCoord θ x.1 ≤ tangentCoord θ y.1) := by
    simpa [L_ord, rRel] using List.pairwise_mergeSort'
      (fun x y : UnitSquare ↦ tangentCoord θ x.1 ≤ tangentCoord θ y.1) S.toList
  have hperm : L_ord.Perm S.toList := List.mergeSort_perm S.toList rRel
  have hcov : ∀ x ∈ S, x ∈ L_ord := fun x hx ↦ hperm.mem_iff.mpr (Finset.mem_toList.mpr hx)
  have htoFinset : L_ord.toFinset = S := by
    ext x; rw [List.mem_toFinset]
    exact ⟨fun hx ↦ Finset.mem_toList.mp (hperm.mem_iff.mp hx), hcov x⟩
  have hsum_eq : (L_ord.map fun x ↦ |normalCoord θ x.1 - L.offset|).sum =
      ∑ x ∈ S, |normalCoord θ x.1 - L.offset| := by
    rw [← htoFinset]; exact (List.sum_toFinset _ (hperm.nodup_iff.mpr (Finset.nodup_toList S))).symm
  let Pairs := allBadPairs L r c choice
  let proj : ScalePair r c → UnitSquare :=
    fun u ↦ (choice.bt (c * u.1.1) (mul_le_of_mem_Icc_div u.1.2) u.2).p
  have hS_sub : S ⊆ Pairs.image proj := by
    intro x hx; rcases mem_backtrackSet_iff.mp hx with ⟨t, ht, Q, ht_div, hQ, rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨⟨t, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht_div⟩⟩, Q⟩, mem_allBadPairs_iff.mpr hQ, rfl⟩
  have hsum_points :
      2 * ∑ x ∈ S, |normalCoord θ x.1 - L.offset| ≤ 4 * w * badSigma L r c choice := by
    calc 2 * ∑ x ∈ S, |normalCoord θ x.1 - L.offset|
        = ∑ x ∈ S, 2 * |normalCoord θ x.1 - L.offset| := Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ Pairs.image proj, 2 * |normalCoord θ x.1 - L.offset| :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ u ∈ Pairs, 2 * |normalCoord θ (proj u).1 - L.offset| :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ ≤ ∑ u ∈ Pairs, (4 * w) * dyadicSide (c * u.1.1) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rcases mem_badSquares_iff.mp (mem_allBadPairs_iff.mp hu) with ⟨hang, hoff⟩
          let bt := choice.bt (c * u.1.1) (mul_le_of_mem_Icc_div u.1.2) u.2
          have hp_near : |normalCoord θ bt.p.1 - bt.offset| < (dyadicSide (c * u.1.1) * w) / 2 := by
            have := bt.p_near_line; rwa [← hang] at this
          have htri := abs_sub_le (normalCoord θ bt.p.1) bt.offset L.offset
          rw [abs_sub_comm bt.offset L.offset] at htri
          have hs_pos : 0 < dyadicSide (c * u.1.1) := dyadicSide_pos (c * u.1.1)
          change 2 * |normalCoord θ bt.p.1 - L.offset| ≤ (4 * w) * dyadicSide (c * u.1.1)
          nlinarith
      _ = (4 * w) * badSigma L r c choice := sum_allBadPairs_eq_mul_badSigma L r c choice (4 * w)
  calc tsp S ≤ pathCost L_ord := tsp_le_pathCost hcov
    _ ≤ listSpan θ L_ord + 2 * (L_ord.map fun x ↦ |normalCoord θ x.1 - L.offset|).sum :=
        pathCost_sorted_tangent_le θ L.offset L_ord hpair
    _ ≤ Real.sqrt 2 + 4 * w * badSigma L r c choice := by
        rw [hsum_eq]; exact add_le_add (listSpan_le_sqrt_two θ L_ord) hsum_points

/-! ### Three-case charging argument (Lemma 6.2) and competitive ratio bound -/

private noncomputable def sortedPoints (le : LinearOrder UnitSquare)
    (S : Finset UnitSquare) : List UnitSquare :=
  @Finset.sort UnitSquare S (fun x₁ x₂ ↦ le.le x₁ x₂) le.toDecidableLE
    ⟨fun {a} {b} {c} h₁ h₂ ↦ le.le_trans a b c h₁ h₂⟩
    ⟨fun {a} {b} h₁ h₂ ↦ le.le_antisymm a b h₁ h₂⟩ ⟨le.le_total⟩

private theorem mem_sortedPoints {le : LinearOrder UnitSquare} {S : Finset UnitSquare}
    {x : UnitSquare} : x ∈ sortedPoints le S ↔ x ∈ S :=
  @Finset.mem_sort UnitSquare S (fun x₁ x₂ ↦ le.le x₁ x₂) le.toDecidableLE
    ⟨fun {a} {b} {c} h₁ h₂ ↦ le.le_trans a b c h₁ h₂⟩
    ⟨fun {a} {b} h₁ h₂ ↦ le.le_antisymm a b h₁ h₂⟩ ⟨le.le_total⟩ x

private theorem pairwise_sortedPoints (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    (sortedPoints le S).Pairwise le.le :=
  @Finset.pairwise_sort UnitSquare S (fun x₁ x₂ ↦ le.le x₁ x₂) le.toDecidableLE
    ⟨fun {a} {b} {c} h₁ h₂ ↦ le.le_trans a b c h₁ h₂⟩
    ⟨fun {a} {b} h₁ h₂ ↦ le.le_antisymm a b h₁ h₂⟩ ⟨le.le_total⟩

private theorem nodup_sortedPoints (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    (sortedPoints le S).Nodup :=
  @Finset.sort_nodup UnitSquare S (fun x₁ x₂ ↦ le.le x₁ x₂) le.toDecidableLE
    ⟨fun {a} {b} {c} h₁ h₂ ↦ le.le_trans a b c h₁ h₂⟩
    ⟨fun {a} {b} h₁ h₂ ↦ le.le_antisymm a b h₁ h₂⟩ ⟨le.le_total⟩

private theorem orderCost_eq_pathCost_sortedPoints (le : LinearOrder UnitSquare)
    (S : Finset UnitSquare) :
    @orderCost UnitSquare _ le S = pathCost (sortedPoints le S) := by
  rw [orderCost_eq, sortedPoints]

private noncomputable def middleRect {M : ℕ} {le : LinearOrder UnitSquare} {lk wk : ℝ}
    (bt : Backtrack M le lk wk) : Set UnitSquare :=
  let θ := gridAngle M bt.angleIdx
  {q : UnitSquare |
    tangentCoord θ q.1 - tangentCoord θ bt.p.1 ∈ Set.Ioo (-bt.gap₂) bt.gap₁ ∧
    |normalCoord θ q.1 - bt.offset| ≤ wk}

private theorem p_mem_middleRect {M : ℕ} {le : LinearOrder UnitSquare} {lk wk : ℝ}
    (hwk : 0 < wk) (bt : Backtrack M le lk wk) : bt.p ∈ middleRect bt := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [bt.gap₂_pos]
  · linarith [bt.gap₁_pos]
  · linarith [bt.p_near_line]

private theorem fourTimes_of_mem_middleRect {M k : ℕ} {le : LinearOrder UnitSquare}
    {lk wk : ℝ} (hwk₁ : wk ≤ dyadicSide k) (Q : DyadicSquare k)
    (bt : Backtrack M le lk wk) (hp : memDyadicSquare Q bt.p)
    (hrect₁_mem : ∀ q ∈ bt.rect₁, memDyadicSquare Q q)
    (hrect₂_mem : ∀ q ∈ bt.rect₂, memDyadicSquare Q q)
    (hrect₁_ne : bt.rect₁.Nonempty) (hrect₂_ne : bt.rect₂.Nonempty)
    {q : UnitSquare} (hq : q ∈ middleRect bt) :
    ((Q.a.1 : ℝ) - 4) * dyadicSide k ≤ q.1 0 ∧ q.1 0 ≤ ((Q.a.1 : ℝ) + 5) * dyadicSide k ∧
    ((Q.b.1 : ℝ) - 4) * dyadicSide k ≤ q.1 1 ∧ q.1 1 ≤ ((Q.b.1 : ℝ) + 5) * dyadicSide k := by
  let θ := gridAngle M bt.angleIdx
  have hs : 0 < dyadicSide k := dyadicSide_pos k
  have hmem_tan_le : ∀ r ∈ ({bt.p} : Set UnitSquare) ∪ bt.rect₁ ∪ bt.rect₂,
      |tangentCoord θ (r.1 - bt.p.1)| ≤ 2 * dyadicSide k := by
    intro r hr
    have hrQ : memDyadicSquare Q r := by
      rcases hr with (rfl | hr₁) | hr₂
      · exact hp
      · exact hrect₁_mem r hr₁
      · exact hrect₂_mem r hr₂
    rcases hp with ⟨hpx0, hpx1, hpy0, hpy1⟩; rcases hrQ with ⟨hrx0, hrx1, hry0, hry1⟩
    have hdx : |r.1 0 - bt.p.1 0| ≤ dyadicSide k := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdy : |r.1 1 - bt.p.1 1| ≤ dyadicSide k := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show tangentCoord θ (r.1 - bt.p.1) =
        Real.cos θ * (r.1 0 - bt.p.1 0) + Real.sin θ * (r.1 1 - bt.p.1 1) by
      rw [tangentCoord_eq]; simp only [PiLp.sub_apply]]
    calc
      |Real.cos θ * (r.1 0 - bt.p.1 0) + Real.sin θ * (r.1 1 - bt.p.1 1)|
        ≤ |Real.cos θ| * |r.1 0 - bt.p.1 0| + |Real.sin θ| * |r.1 1 - bt.p.1 1| := by
          simpa [abs_mul] using
            abs_add_le (Real.cos θ * (r.1 0 - bt.p.1 0)) (Real.sin θ * (r.1 1 - bt.p.1 1))
      _ ≤ 1 * dyadicSide k + 1 * dyadicSide k := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = 2 * dyadicSide k := by ring
  have hgap₁_le : bt.gap₁ ≤ 2 * dyadicSide k := by
    rcases hrect₁_ne with ⟨q₁, hq₁⟩
    have h1 := hmem_tan_le q₁ (Or.inl (Or.inr hq₁))
    rw [← tangentCoord_sub, abs_le] at h1; linarith [hq₁.1.1]
  have hgap₂_le : bt.gap₂ ≤ 2 * dyadicSide k := by
    rcases hrect₂_ne with ⟨q₂, hq₂⟩
    have h2 := hmem_tan_le q₂ (Or.inr hq₂)
    rw [← tangentCoord_sub, abs_le] at h2; linarith [hq₂.1.2]
  rcases hq with ⟨⟨ht₁, ht₂⟩, hn⟩
  have hΔT : |tangentCoord θ (q.1 - bt.p.1)| ≤ 2 * dyadicSide k := by
    rw [← tangentCoord_sub, abs_le]; exact ⟨by linarith, by linarith⟩
  have hΔN : |normalCoord θ (q.1 - bt.p.1)| ≤ (3 / 2 : ℝ) * dyadicSide k := by
    rw [← normalCoord_sub]
    have htri := abs_sub_le (normalCoord θ q.1) bt.offset (normalCoord θ bt.p.1)
    rw [abs_sub_comm bt.offset] at htri; linarith [bt.p_near_line]
  have hlin_4s : ∀ (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 →
      |a * tangentCoord θ (q.1 - bt.p.1) + b * normalCoord θ (q.1 - bt.p.1)| ≤
        4 * dyadicSide k := by
    intro a b ha hb
    calc
      |a * tangentCoord θ (q.1 - bt.p.1) + b * normalCoord θ (q.1 - bt.p.1)|
        ≤ |a| * |tangentCoord θ (q.1 - bt.p.1)| + |b| * |normalCoord θ (q.1 - bt.p.1)| := by
          simpa [abs_mul] using
            abs_add_le (a * tangentCoord θ (q.1 - bt.p.1)) (b * normalCoord θ (q.1 - bt.p.1))
      _ ≤ 1 * (2 * dyadicSide k) + 1 * ((3 / 2 : ℝ) * dyadicSide k) := by gcongr
      _ ≤ 4 * dyadicSide k := by linarith
  have hdx_bound : |q.1 0 - bt.p.1 0| ≤ 4 * dyadicSide k := by
    have hcoord0 : q.1 0 - bt.p.1 0 =
        Real.cos θ * tangentCoord θ (q.1 - bt.p.1) +
          (-Real.sin θ) * normalCoord θ (q.1 - bt.p.1) := by
      rw [tangentCoord_eq, normalCoord_eq]; simp only [PiLp.sub_apply]
      linear_combination -(q.1 0 - bt.p.1 0) * Real.sin_sq_add_cos_sq θ
    rw [hcoord0]
    exact hlin_4s _ _ (Real.abs_cos_le_one θ) (by rw [abs_neg]; exact Real.abs_sin_le_one θ)
  have hdy_bound : |q.1 1 - bt.p.1 1| ≤ 4 * dyadicSide k := by
    have hcoord1 : q.1 1 - bt.p.1 1 =
        Real.sin θ * tangentCoord θ (q.1 - bt.p.1) +
          Real.cos θ * normalCoord θ (q.1 - bt.p.1) := by
      rw [tangentCoord_eq, normalCoord_eq]; simp only [PiLp.sub_apply]
      linear_combination -(q.1 1 - bt.p.1 1) * Real.sin_sq_add_cos_sq θ
    rw [hcoord1]; exact hlin_4s _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
  rcases hp with ⟨hpx0, hpx1, hpy0, hpy1⟩
  rcases abs_le.mp hdx_bound with ⟨hdx_l, hdx_u⟩
  rcases abs_le.mp hdy_bound with ⟨hdy_l, hdy_u⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem case3_step_lower_bound {M r c : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (hw₁ : w ≤ 1) (hl₀ : 0 < l) (hl₁ : l ≤ 1)
    (L : OrientedLine M) (choice : BacktrackChoice M r le l w)
    {t : ℕ} (ht_div : t ≤ r / c) (ht : c * t ≤ r) {Q : DyadicSquare (c * t)}
    (hQ : Q ∈ badSquares L c t ht choice)
    (hnot1 : ∀ hne : sortedPoints le (backtrackSet L r c choice) ≠ [],
      ¬ memNineTimesDyadicSquare Q ((sortedPoints le (backtrackSet L r c choice)).head hne))
    (hnot2 : ¬ ∃ (τ : ℕ), τ < t ∧ ∃ (hτ : c * τ ≤ r) (Q' : DyadicSquare (c * τ)),
      Q' ∈ badSquares L c τ hτ choice ∧
        memNineTimesDyadicSquare Q (choice.bt (c * τ) hτ Q').p) :
    ∃ (i : ℕ) (hi : i + 1 < (sortedPoints le (backtrackSet L r c choice)).length),
      memNineTimesDyadicSquare Q ((sortedPoints le (backtrackSet L r c choice))[i + 1]) ∧
      l * dyadicSide (c * t) ≤
        dist ((sortedPoints le (backtrackSet L r c choice))[i])
          ((sortedPoints le (backtrackSet L r c choice))[i + 1]) := by
  classical
  let S := backtrackSet L r c choice
  obtain ⟨L_S, hL_S⟩ : ∃ L_S, L_S = sortedPoints le S := ⟨_, rfl⟩
  have hnot1' : ∀ hne : L_S ≠ [], ¬ memNineTimesDyadicSquare Q (L_S.head hne) := by
    intro hne; subst hL_S; exact hnot1 hne
  suffices ∃ (i : ℕ) (hi : i + 1 < L_S.length),
      memNineTimesDyadicSquare Q L_S[i + 1] ∧
      l * dyadicSide (c * t) ≤ dist L_S[i] L_S[i + 1] by
    simpa only [hL_S] using this
  let bt := choice.bt (c * t) ht Q
  let θ := gridAngle M bt.angleIdx
  have hs : 0 < dyadicSide (c * t) := dyadicSide_pos (c * t)
  have hwk₀ : 0 < dyadicSide (c * t) * w := mul_pos hs hw₀
  have hwk₁ : dyadicSide (c * t) * w ≤ dyadicSide (c * t) := by nlinarith
  have hp_memS : bt.p ∈ S := mem_backtrackSet_iff.mpr ⟨t, ht, Q, ht_div, hQ, rfl⟩
  have hp_memL : bt.p ∈ L_S := hL_S ▸ mem_sortedPoints.mpr hp_memS
  have hne : L_S ≠ [] := List.ne_nil_of_mem hp_memL
  have hR_sub4Q : ∀ q ∈ middleRect bt,
      ((Q.a.1 : ℝ) - 4) * dyadicSide (c * t) ≤ q.1 0 ∧
      q.1 0 ≤ ((Q.a.1 : ℝ) + 5) * dyadicSide (c * t) ∧
      ((Q.b.1 : ℝ) - 4) * dyadicSide (c * t) ≤ q.1 1 ∧
      q.1 1 ≤ ((Q.b.1 : ℝ) + 5) * dyadicSide (c * t) := fun q hq ↦
    fourTimes_of_mem_middleRect hwk₁ Q bt
      (choice.p_mem (c * t) ht Q)
      (fun q hq ↦ choice.rect₁_mem (c * t) ht Q q.1 hq)
      (fun q hq ↦ choice.rect₂_mem (c * t) ht Q q.1 hq)
      (bt.rect₁_nonempty (mul_nonneg hs.le hl₀.le) hwk₀.le)
      (bt.rect₂_nonempty (mul_nonneg hs.le hl₀.le) hwk₀.le) hq
  have hR_sub9Q : ∀ q ∈ middleRect bt, memNineTimesDyadicSquare Q q := fun q hq ↦ by
    rcases hR_sub4Q q hq with ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hex_idx : ∃ j : ℕ, ∃ hj : j < L_S.length, L_S[j] ∈ middleRect bt := by
    rcases List.getElem_of_mem hp_memL with ⟨j, hj, hjp⟩
    exact ⟨j, hj, hjp ▸ p_mem_middleRect hwk₀ bt⟩
  let j₀ := Nat.find hex_idx
  rcases Nat.find_spec hex_idx with ⟨hj₀_lt, hj₀_mem⟩
  have hj₀_ne_zero : j₀ ≠ 0 := by
    intro hzero
    have hhead_eq : L_S.head hne = L_S[j₀] := by simp [List.head_eq_getElem, hzero]
    exact hnot1' hne (hhead_eq ▸ hR_sub9Q _ hj₀_mem)
  rcases Nat.exists_eq_succ_of_ne_zero hj₀_ne_zero with ⟨i, hi_eq⟩
  have hi_lt_succ : i + 1 < L_S.length := by
    change j₀ < L_S.length at hj₀_lt; rw [hi_eq] at hj₀_lt; exact hj₀_lt
  have hi1_mem : L_S[i + 1] ∈ middleRect bt := by
    have : L_S[j₀] ∈ middleRect bt := hj₀_mem; simpa [hi_eq] using this
  have hi_not_mem : L_S[i] ∉ middleRect bt := fun hmem ↦ by
    have hle := Nat.find_min' hex_idx ⟨Nat.lt_of_succ_lt hi_lt_succ, hmem⟩; omega
  refine ⟨i, hi_lt_succ, hR_sub9Q _ hi1_mem, ?_⟩
  rcases List.getElem_of_mem hp_memL with ⟨jp, hjp_lt, hjp_eq⟩
  have hj₀_le_jp : i + 1 ≤ jp := by
    have := Nat.find_min' hex_idx ⟨hjp_lt, hjp_eq ▸ p_mem_middleRect hwk₀ bt⟩; omega
  have hpair_sort : L_S.Pairwise le.le := hL_S ▸ pairwise_sortedPoints le S
  have hnodup_sort : L_S.Nodup := hL_S ▸ nodup_sortedPoints le S
  have hsi_le_si1 : le.le L_S[i] L_S[i + 1] :=
    List.Pairwise.rel_get_of_lt (l := L_S) hpair_sort
      (a := ⟨i, Nat.lt_of_succ_lt hi_lt_succ⟩) (b := ⟨i + 1, hi_lt_succ⟩) (Nat.lt_succ_self i)
  have hsi_ne_si1 : L_S[i] ≠ L_S[i + 1] :=
    fun h ↦ absurd (hnodup_sort.getElem_inj_iff.mp h) (by omega)
  have hsi_lt_si1 : @LT.lt UnitSquare le.toLT L_S[i] L_S[i + 1] :=
    @lt_of_le_of_ne UnitSquare (@LinearOrder.toPartialOrder UnitSquare le)
      L_S[i] L_S[i + 1] hsi_le_si1 hsi_ne_si1
  have hsi1_le_p : le.le L_S[i + 1] bt.p := by
    rw [← hjp_eq]
    rcases eq_or_lt_of_le hj₀_le_jp with heq | hlt
    · simp only [heq]; exact le.le_refl _
    · exact List.Pairwise.rel_get_of_lt (l := L_S) hpair_sort
        (a := ⟨i + 1, hi_lt_succ⟩) (b := ⟨jp, hjp_lt⟩) hlt
  have hsi_lt_p : @LT.lt UnitSquare le.toLT L_S[i] bt.p :=
    @lt_of_lt_of_le UnitSquare le.toPreorder L_S[i] L_S[i + 1] bt.p hsi_lt_si1 hsi1_le_p
  by_cases hsi_9Q : memNineTimesDyadicSquare Q L_S[i]
  · have hsi_memL : L_S[i] ∈ sortedPoints le S := by
      have hm := List.getElem_mem (l := L_S) (n := i) (Nat.lt_of_succ_lt hi_lt_succ)
      rw [← hL_S]; exact hm
    have hsi_memS : L_S[i] ∈ S := mem_sortedPoints.mp hsi_memL
    rcases mem_backtrackSet_iff.mp hsi_memS with ⟨τ, hτ, Q', _, hQ', hpQ'⟩
    have ht_le_τ : t ≤ τ := by
      by_contra hlt; push Not at hlt
      exact hnot2 ⟨τ, hlt, hτ, Q', hQ', by rwa [hpQ']⟩
    have hside_le : dyadicSide (c * τ) ≤ dyadicSide (c * t) :=
      dyadicSide_anti (Nat.mul_le_mul_left c ht_le_τ)
    rcases mem_badSquares_iff.mp hQ with ⟨hangQ, hoffQ⟩
    rcases mem_badSquares_iff.mp hQ' with ⟨hangQ', hoffQ'⟩
    let bt' := choice.bt (c * τ) hτ Q'
    have hang_eq : bt'.angleIdx = bt.angleIdx := hangQ'.symm.trans hangQ
    have hnear' : |normalCoord θ bt'.p.1 - bt'.offset| < (dyadicSide (c * τ) * w) / 2 := by
      have := bt'.p_near_line
      change |normalCoord (gridAngle M bt'.angleIdx) bt'.p.1 - bt'.offset| < _ at this
      rwa [hang_eq] at this
    have hnorm_si : |normalCoord θ L_S[i].1 - bt.offset| ≤ dyadicSide (c * t) * w := by
      rw [← hpQ']
      have h1 := abs_sub_le (normalCoord θ bt'.p.1) bt'.offset bt.offset
      have h2 := abs_sub_le bt'.offset L.offset bt.offset
      rw [abs_sub_comm bt'.offset L.offset] at h2
      nlinarith [hnear'.le, hoffQ', hoffQ]
    have htan_not_oo :
        ¬ (tangentCoord θ L_S[i].1 - tangentCoord θ bt.p.1 ∈ Set.Ioo (-bt.gap₂) bt.gap₁) :=
      fun hoo ↦ hi_not_mem ⟨hoo, hnorm_si⟩
    have hnot_strip :
        ¬ (tangentCoord θ L_S[i].1 - tangentCoord θ bt.p.1 ∈
              Set.Icc bt.gap₁ (bt.gap₁ + dyadicSide (c * t) * l) ∨
            tangentCoord θ L_S[i].1 - tangentCoord θ bt.p.1 ∈
              Set.Icc (-bt.gap₂ - dyadicSide (c * t) * l) (-bt.gap₂)) := fun hmem ↦
      @lt_asymm UnitSquare le.toPreorder L_S[i] bt.p hsi_lt_p
        (bt.backtrack_order L_S[i] ⟨hmem, hnorm_si⟩)
    rcases hi1_mem with ⟨⟨hsi1_gt, hsi1_lt⟩, _⟩
    simp only [Set.mem_Ioo, not_and_or, not_lt] at htan_not_oo
    simp only [Set.mem_Icc, not_or, not_and_or, not_le] at hnot_strip
    have htan_sep : l * dyadicSide (c * t) ≤
        |tangentCoord θ L_S[i].1 - tangentCoord θ L_S[i + 1].1| := by
      rcases htan_not_oo with hle_neg | hge_pos
      · have hlt_far : tangentCoord θ L_S[i].1 - tangentCoord θ bt.p.1 <
            -bt.gap₂ - dyadicSide (c * t) * l := by
          rcases hnot_strip.2 with h1 | h2 <;> linarith
        rw [abs_sub_comm]; exact (by linarith : l * dyadicSide (c * t) ≤ _).trans (le_abs_self _)
      · have hgt_far : bt.gap₁ + dyadicSide (c * t) * l <
            tangentCoord θ L_S[i].1 - tangentCoord θ bt.p.1 := by
          rcases hnot_strip.1 with h1 | h2 <;> linarith
        exact (by linarith : l * dyadicSide (c * t) ≤ _).trans (le_abs_self _)
    exact htan_sep.trans (abs_tangentCoord_sub_le_dist θ L_S[i] L_S[i + 1])
  · rcases hR_sub4Q _ hi1_mem with ⟨hx1_l, hx1_u, hy1_l, hy1_u⟩
    unfold memNineTimesDyadicSquare at hsi_9Q; push Not at hsi_9Q
    have hgap_al : ((Q.a.1 : ℝ) - 4) * dyadicSide (c * t) -
        ((Q.a.1 : ℝ) - 5) * dyadicSide (c * t) = dyadicSide (c * t) := by ring
    have hgap_au : ((Q.a.1 : ℝ) + 6) * dyadicSide (c * t) -
        ((Q.a.1 : ℝ) + 5) * dyadicSide (c * t) = dyadicSide (c * t) := by ring
    have hgap_bl : ((Q.b.1 : ℝ) - 4) * dyadicSide (c * t) -
        ((Q.b.1 : ℝ) - 5) * dyadicSide (c * t) = dyadicSide (c * t) := by ring
    have hgap_bu : ((Q.b.1 : ℝ) + 6) * dyadicSide (c * t) -
        ((Q.b.1 : ℝ) + 5) * dyadicSide (c * t) = dyadicSide (c * t) := by ring
    have hcoord_ge : dyadicSide (c * t) ≤ |L_S[i].1 0 - L_S[i + 1].1 0| ∨
        dyadicSide (c * t) ≤ |L_S[i].1 1 - L_S[i + 1].1 1| := by
      by_cases h0 : L_S[i].1 0 < ((Q.a.1 : ℝ) - 5) * dyadicSide (c * t)
      · left; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · push Not at h0
        by_cases h1 : ((Q.a.1 : ℝ) + 6) * dyadicSide (c * t) < L_S[i].1 0
        · left; rw [abs_of_nonneg (by linarith)]; linarith
        · push Not at h1; right
          have hy_or := hsi_9Q h0 h1
          by_cases h2 : L_S[i].1 1 < ((Q.b.1 : ℝ) - 5) * dyadicSide (c * t)
          · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · push Not at h2; have h3 := hy_or h2
            rw [abs_of_nonneg (by linarith)]; linarith
    have hdist_ge : dyadicSide (c * t) ≤ dist L_S[i] L_S[i + 1] := by
      rw [dist_unitSquare_eq, ← Real.sqrt_sq hs.le]; apply Real.sqrt_le_sqrt
      rcases hcoord_ge with hc0 | hc1
      · have hsq0 := pow_le_pow_left₀ hs.le hc0 2; rw [sq_abs] at hsq0
        linarith [sq_nonneg (L_S[i].1 1 - L_S[i + 1].1 1)]
      · have hsq1 := pow_le_pow_left₀ hs.le hc1 2; rw [sq_abs] at hsq1
        linarith [sq_nonneg (L_S[i].1 0 - L_S[i + 1].1 0)]
    nlinarith

private theorem geom_sum_dyadic_le {l D : ℝ} (hl : 0 < l) (hD : 0 < D) (K : Finset ℕ)
    (hK : ∀ k ∈ K, l * dyadicSide k ≤ D) :
    ∑ k ∈ K, l * dyadicSide k ≤ 2 * D := by
  by_cases hne : K.Nonempty
  · let k₀ := K.min' hne
    have hk₀_le : l * dyadicSide k₀ ≤ D := hK k₀ (Finset.min'_mem K hne)
    let M := K.max' hne
    have hsub : K ⊆ Finset.Icc k₀ M :=
      fun k hk ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.Icc k₀ (k₀ + n), dyadicSide k ≤ 2 * dyadicSide k₀ := by
      intro n; induction n with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]; linarith [dyadicSide_pos k₀]
      | succ n ih =>
        have hsplit : Finset.Icc k₀ (k₀ + (n + 1)) =
            insert k₀ (Finset.Icc (k₀ + 1) (k₀ + (n + 1))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have himg : Finset.Icc (k₀ + 1) (k₀ + (n + 1)) =
            (Finset.Icc k₀ (k₀ + n)).image (fun k ↦ k + 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image]
          exact ⟨fun hk ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
        have hshift :
            ∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + (n + 1)), dyadicSide k =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc k₀ (k₀ + n), dyadicSide k := by
          rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [dyadicSide_eq_inv_pow, dyadicSide_eq_inv_pow, pow_succ']; ring
        rw [hshift]; linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Finset.min'_le K M (Finset.max'_mem K hne))
    calc
      ∑ k ∈ K, l * dyadicSide k
        ≤ ∑ k ∈ Finset.Icc k₀ M, l * dyadicSide k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg hl.le (dyadicSide_pos _).le
      _ = l * ∑ k ∈ Finset.Icc k₀ (k₀ + n), dyadicSide k := by rw [hn, Finset.mul_sum]
      _ ≤ l * (2 * dyadicSide k₀) := mul_le_mul_of_nonneg_left (hgeom n) hl.le
      _ ≤ 2 * D := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith

private theorem pathCost_eq_sum_fin (L : List UnitSquare) :
    pathCost L = ∑ i : Fin (L.length - 1),
      dist (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [pathCost_cons_cons, ih]
      simp only [List.length_cons]
      have hsucc := Fin.sum_univ_succ (n := ys.length)
        (fun i : Fin (ys.length + 1) ↦
          dist ((x :: y :: ys)[i.1]'(by exact Nat.lt_succ_of_lt i.2))
            ((x :: y :: ys)[i.1 + 1]'(by exact Nat.add_lt_add_right i.2 1)))
      simpa using hsucc.symm

private theorem card_pair_fiber_le {r c : ℕ}
    (F : Finset (ScalePair r c)) (t : ScaleTIdx r c) (p : UnitSquare)
    (hF : ∀ u ∈ F, u.1 = t ∧ memNineTimesDyadicSquare u.2 p) :
    F.card ≤ 144 := by
  classical
  let projQ : ScalePair r c → DyadicSquare (c * t.1) := fun u ↦
    if h : u.1 = t then h ▸ u.2 else ⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩⟩
  have hinj : Set.InjOn projQ (F : Set _) := by
    intro u₁ h₁ u₂ h₂ heq
    have ht₁ : u₁.1 = t := (hF u₁ h₁).1
    have ht₂ : u₂.1 = t := (hF u₂ h₂).1
    rcases u₁ with ⟨t₁, Q₁⟩; rcases u₂ with ⟨t₂, Q₂⟩
    dsimp at ht₁ ht₂; subst ht₁; subst ht₂
    simp only [projQ, ↓reduceDIte] at heq; rw [heq]
  have hsubQ : F.image projQ ⊆
      @Finset.filter _ (fun Q : DyadicSquare (c * t.1) ↦ memNineTimesDyadicSquare Q p)
        (Classical.decPred _) Finset.univ := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨u, hu, rfl⟩
    rcases hF u hu with ⟨hut, hm⟩
    rcases u with ⟨t', Q'⟩
    dsimp at hut; subst hut
    simp only [projQ, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hm
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsubQ).trans (card_dyadicSquare_memNineTimes_le (c * t.1) p)

private def isCase1Pair {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w)
    (u : ScalePair r c) : Prop :=
  ∃ hne : sortedPoints le (backtrackSet L r c choice) ≠ [],
    memNineTimesDyadicSquare u.2 ((sortedPoints le (backtrackSet L r c choice)).head hne)

private def isCase2Pair {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w)
    (u : ScalePair r c) : Prop :=
  ¬ isCase1Pair L r c choice u ∧
  ∃ (τ : ℕ), τ < u.1.1 ∧ ∃ (hτ : c * τ ≤ r) (Q' : DyadicSquare (c * τ)),
    Q' ∈ badSquares L c τ hτ choice ∧
      memNineTimesDyadicSquare u.2 (choice.bt (c * τ) hτ Q').p

private theorem sum_partition_by {α β : Type*} [DecidableEq β]
    (F : Finset α) (Y : Finset β) (f : α → β) (hf : ∀ u ∈ F, f u ∈ Y) (w : α → ℝ) :
    ∑ u ∈ F, w u = ∑ y ∈ Y, ∑ u ∈ F.filter (fun u ↦ f u = y), w u := by
  classical
  have hbi : F = Y.biUnion (fun y ↦ F.filter fun u ↦ f u = y) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hu ↦ ⟨f u, hf u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
  conv_lhs => rw [hbi]
  refine Finset.sum_biUnion fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun u h₁ h₂ ↦ hne ?_
  exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2

private theorem sum_fiber_const_le {α : Type*}
    (F : Finset α) (w : α → ℝ) (c B : ℝ) (hc : 0 ≤ c)
    (hw : ∀ u ∈ F, w u = c) (hcard : (F.card : ℝ) ≤ B) :
    ∑ u ∈ F, w u ≤ B * c := by
  have hconst : ∑ u ∈ F, w u = (F.card : ℝ) * c := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hw
  rw [hconst]
  exact mul_le_mul_of_nonneg_right hcard hc

private theorem backtrack_charging_case1 {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hl₀ : 0 < l) (hl₁ : l ≤ 1) (L : OrientedLine M) {r c : ℕ} (hc : 1 ≤ c)
    (choice : BacktrackChoice M r le l w) :
    ∑ u ∈ @Finset.filter _ (isCase1Pair L r c choice) (Classical.decPred _)
        (allBadPairs L r c choice),
      l * dyadicSide (c * u.1.1) ≤ 288 := by
  classical
  let Pairs₁ := @Finset.filter _ (isCase1Pair L r c choice) (Classical.decPred _)
    (allBadPairs L r c choice)
  let L_S := sortedPoints le (backtrackSet L r c choice)
  by_cases hne : L_S ≠ []
  · let s₀ := L_S.head hne
    have hpos_term : ∀ k : ℕ, 0 ≤ 144 * (l * dyadicSide k) :=
      fun k ↦ mul_nonneg (by norm_num) (mul_nonneg hl₀.le (dyadicSide_pos k).le)
    calc
      ∑ u ∈ Pairs₁, l * dyadicSide (c * u.1.1)
        = ∑ t ∈ (Finset.Icc 0 (r / c)).attach,
            ∑ u ∈ Pairs₁.filter (fun u ↦ u.1 = t), l * dyadicSide (c * u.1.1) :=
          sum_partition_by Pairs₁ _ (fun u ↦ u.1) (fun u _ ↦ Finset.mem_attach _ _) _
      _ ≤ ∑ t ∈ (Finset.Icc 0 (r / c)).attach, 144 * (l * dyadicSide (c * t.1)) := by
          refine Finset.sum_le_sum fun t _ ↦ sum_fiber_const_le _ _ _ 144
            (mul_nonneg hl₀.le (dyadicSide_pos _).le)
            (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]) ?_
          exact Nat.cast_le.mpr (card_pair_fiber_le _ t s₀ fun u hu ↦ by
            rcases Finset.mem_filter.mp hu with ⟨hu₁, hut⟩
            exact ⟨hut, (Finset.mem_filter.mp hu₁).2.choose_spec⟩)
      _ = ∑ t ∈ Finset.Icc 0 (r / c), 144 * (l * dyadicSide (c * t)) :=
          Finset.sum_attach (Finset.Icc 0 (r / c)) fun t ↦ 144 * (l * dyadicSide (c * t))
      _ ≤ ∑ k ∈ Finset.Icc 0 r, 144 * (l * dyadicSide k) :=
          sum_dyadic_scale_le hc (fun k ↦ 144 * (l * dyadicSide k)) hpos_term
      _ = 144 * ∑ k ∈ Finset.Icc 0 r, l * dyadicSide k := by rw [← Finset.mul_sum]
      _ ≤ 144 * (2 * 1) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_dyadic_le hl₀ zero_lt_one _ ?_) (by norm_num)
          intro k _
          have hs_le : dyadicSide k ≤ 1 := by simpa using dyadicSide_anti (Nat.zero_le k)
          exact (mul_le_mul_of_nonneg_left hs_le hl₀.le).trans (by linarith)
      _ = 288 := by norm_num
  · have hempty : Pairs₁ = ∅ := by
      ext u; simp only [Pairs₁, isCase1Pair, Finset.mem_filter, Finset.notMem_empty,
        iff_false, not_and]
      intro _ ⟨hne', _⟩; exact hne hne'
    change ∑ u ∈ Pairs₁, _ ≤ 288
    rw [hempty, Finset.sum_empty]; norm_num

private theorem backtrack_charging_case2 {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (hw₁ : w ≤ 1) (hl₀ : 0 < l) (L : OrientedLine M) {r c : ℕ} (hc : 1 ≤ c)
    (choice : BacktrackChoice M r le l w) :
    ∑ u ∈ @Finset.filter _ (isCase2Pair L r c choice) (Classical.decPred _)
        (allBadPairs L r c choice),
      l * dyadicSide (c * u.1.1) ≤
    l * ∑ _t ∈ Finset.Icc 0 (r / c), (3456 / (2 : ℝ) ^ c) := by
  classical
  let Pairs₂ := @Finset.filter _ (isCase2Pair L r c choice) (Classical.decPred _)
    (allBadPairs L r c choice)
  have hper_t : ∀ t : ScaleTIdx r c,
      ∑ u ∈ Pairs₂.filter (fun u ↦ u.1 = t), l * dyadicSide (c * u.1.1) ≤
      l * (3456 / (2 : ℝ) ^ c) := by
    intro t
    let AncPoints : Finset UnitSquare :=
      (Finset.range t.1).biUnion fun τ ↦
        if hτ : c * τ ≤ r then
          (badSquares L c τ hτ choice).image fun Q' ↦ (choice.bt (c * τ) hτ Q').p
        else ∅
    have hanc_card : (AncPoints.card : ℝ) ≤ 24 * ((2 : ℝ) ^ (c * t.1) / (2 : ℝ) ^ c) := by
      have hgeom_pow :
          (∑ τ ∈ Finset.range t.1, 12 * 2 ^ (c * τ)) * (2 ^ c - 1) ≤ 12 * 2 ^ (c * t.1) := by
        induction t.1 with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, mul_add, mul_one, pow_add]
          have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
          have hstep : 12 * 2 ^ (c * m) * (2 ^ c - 1) + 12 * 2 ^ (c * m) =
              12 * (2 ^ (c * m) * 2 ^ c) := by zify [h1]; ring
          linarith
      have hcard_nat : AncPoints.card ≤ ∑ τ ∈ Finset.range t.1, 12 * 2 ^ (c * τ) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
        have hτ_le : c * τ ≤ r :=
          (Nat.mul_le_mul_left c (Finset.mem_range.mp hτ).le).trans (mul_le_of_mem_Icc_div t.2)
        simp only [hτ_le, ↓reduceDIte]
        exact Finset.card_image_le.trans (card_badSquares_le hw₀ hw₁ L c τ hτ_le choice)
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have hcast : ((AncPoints.card : ℝ) * ((2 : ℝ) ^ c - 1)) ≤ 12 * (2 : ℝ) ^ (c * t.1) := by
        exact_mod_cast (Nat.mul_le_mul_right (2 ^ c - 1) hcard_nat).trans hgeom_pow
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hc
      have hmul_half : (AncPoints.card : ℝ) * ((2 : ℝ) ^ c / 2) ≤ 12 * (2 : ℝ) ^ (c * t.1) :=
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans hcast
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ c / 2)).mpr hmul_half
      calc (AncPoints.card : ℝ) ≤ 12 * (2 : ℝ) ^ (c * t.1) / ((2 : ℝ) ^ c / 2) := hdiv
        _ = 24 * ((2 : ℝ) ^ (c * t.1) / (2 : ℝ) ^ c) := by ring
    have hcov_anc : Pairs₂.filter (fun u ↦ u.1 = t) ⊆
        AncPoints.biUnion fun p' ↦
          (Pairs₂.filter (fun u ↦ u.1 = t)).filter fun u ↦ memNineTimesDyadicSquare u.2 p' := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu₂, hut⟩
      rcases (Finset.mem_filter.mp hu₂).2 with ⟨_, τ, hτ_lt, hτ, Q', hQ', hm⟩
      rw [hut] at hτ_lt
      refine Finset.mem_biUnion.mpr
        ⟨(choice.bt (c * τ) hτ Q').p, ?_, Finset.mem_filter.mpr ⟨hu, hm⟩⟩
      refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_range.mpr hτ_lt, ?_⟩
      simp only [hτ, ↓reduceDIte]; exact Finset.mem_image.mpr ⟨Q', hQ', rfl⟩
    have hcard_le :
        (Pairs₂.filter fun u : ScalePair r c ↦ u.1 = t).card ≤ AncPoints.card * 144 := by
      refine (Finset.card_le_card hcov_anc).trans (Finset.card_biUnion_le.trans ?_)
      have h144 : ∑ _p' ∈ AncPoints, 144 = AncPoints.card * 144 := by simp
      rw [← h144]
      exact Finset.sum_le_sum fun p' _ ↦ card_pair_fiber_le _ t p' fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨hu_t, hm⟩
        exact ⟨(Finset.mem_filter.mp hu_t).2, hm⟩
    have hfib2 : ((Pairs₂.filter fun u : ScalePair r c ↦ u.1 = t).card : ℝ) ≤
        3456 * ((2 : ℝ) ^ (c * t.1) / (2 : ℝ) ^ c) := by
      have h1 : ((Pairs₂.filter fun u : ScalePair r c ↦ u.1 = t).card : ℝ) ≤
          (AncPoints.card : ℝ) * 144 := by exact_mod_cast hcard_le
      nlinarith
    have hpow_eq : (2 : ℝ) ^ (c * t.1) * dyadicSide (c * t.1) = 1 := by
      rw [dyadicSide_eq_inv_pow, mul_one_div_cancel (by positivity)]
    calc
      ∑ u ∈ Pairs₂.filter (fun u ↦ u.1 = t), l * dyadicSide (c * u.1.1)
        ≤ 3456 * ((2 : ℝ) ^ (c * t.1) / (2 : ℝ) ^ c) * (l * dyadicSide (c * t.1)) :=
          sum_fiber_const_le _ _ _ _ (mul_nonneg hl₀.le (dyadicSide_pos _).le)
            (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]) hfib2
      _ = l * (3456 / (2 : ℝ) ^ c) * ((2 : ℝ) ^ (c * t.1) * dyadicSide (c * t.1)) := by ring
      _ = l * (3456 / (2 : ℝ) ^ c) := by rw [hpow_eq, mul_one]
  calc
    ∑ u ∈ Pairs₂, l * dyadicSide (c * u.1.1)
      = ∑ t ∈ (Finset.Icc 0 (r / c)).attach,
          ∑ u ∈ Pairs₂.filter (fun u ↦ u.1 = t), l * dyadicSide (c * u.1.1) :=
        sum_partition_by Pairs₂ _ (fun u ↦ u.1) (fun u _ ↦ Finset.mem_attach _ _) _
    _ ≤ ∑ _t ∈ (Finset.Icc 0 (r / c)).attach, l * (3456 / (2 : ℝ) ^ c) :=
        Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = l * ∑ _t ∈ Finset.Icc 0 (r / c), (3456 / (2 : ℝ) ^ c) := by
        rw [Finset.sum_attach (Finset.Icc 0 (r / c)) (fun _ ↦ l * (3456 / (2 : ℝ) ^ c)),
          ← Finset.mul_sum]

private theorem backtrack_charging_case3 {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (hw₁ : w ≤ 1) (hl₀ : 0 < l) (hl₁ : l ≤ 1)
    (L : OrientedLine M) {r c : ℕ} (hc : 1 ≤ c)
    (choice : BacktrackChoice M r le l w) :
    ∑ u ∈ @Finset.filter _
        (fun u ↦ ¬ isCase1Pair L r c choice u ∧ ¬ isCase2Pair L r c choice u)
        (Classical.decPred _) (allBadPairs L r c choice),
      l * dyadicSide (c * u.1.1) ≤
    288 * @orderCost UnitSquare _ le (backtrackSet L r c choice) := by
  classical
  let S := backtrackSet L r c choice
  let L_S := sortedPoints le S
  let Pairs₃ := @Finset.filter _
    (fun u ↦ ¬ isCase1Pair L r c choice u ∧ ¬ isCase2Pair L r c choice u)
    (Classical.decPred _) (allBadPairs L r c choice)
  have hmem3 : ∀ u, u ∈ Pairs₃ ↔
      u ∈ allBadPairs L r c choice ∧
        ¬ isCase1Pair L r c choice u ∧ ¬ isCase2Pair L r c choice u := by
    intro u; simp only [Pairs₃, Finset.mem_filter]
  have hstep_ex : ∀ u ∈ Pairs₃,
      ∃ i : Fin (L_S.length - 1),
        memNineTimesDyadicSquare u.2 (L_S[i.1 + 1]'(by omega)) ∧
        l * dyadicSide (c * u.1.1) ≤
          dist (L_S[i.1]'(by omega)) (L_S[i.1 + 1]'(by omega)) := by
    intro u hu
    rcases (hmem3 u).mp hu with ⟨huP, hnot1, hnot2⟩
    rcases case3_step_lower_bound hw₀ hw₁ hl₀ hl₁ L choice
      (Finset.mem_Icc.mp u.1.2).2 (mul_le_of_mem_Icc_div u.1.2) (mem_allBadPairs_iff.mp huP)
      (fun hne hm ↦ hnot1 ⟨hne, hm⟩) (fun hex ↦ hnot2 ⟨hnot1, hex⟩) with ⟨i, hi, hm9, hdist⟩
    exact ⟨⟨i, by dsimp [L_S, S]; omega⟩, hm9, hdist⟩
  let chargeIdx : {u // u ∈ Pairs₃} → Fin (L_S.length - 1) :=
    fun u ↦ Classical.choose (hstep_ex u.1 u.2)
  have hcharge_spec : ∀ u : {u // u ∈ Pairs₃},
      memNineTimesDyadicSquare u.1.2 (L_S[(chargeIdx u).1 + 1]'(by omega)) ∧
      l * dyadicSide (c * u.1.1.1) ≤
        dist (L_S[(chargeIdx u).1]'(by omega)) (L_S[(chargeIdx u).1 + 1]'(by omega)) :=
    fun u ↦ Classical.choose_spec (hstep_ex u.1 u.2)
  have hper_step : ∀ i : Fin (L_S.length - 1),
      ∑ u ∈ Pairs₃.attach.filter (fun u ↦ chargeIdx u = i), l * dyadicSide (c * u.1.1.1) ≤
      288 * dist (L_S[i.1]'(by omega)) (L_S[i.1 + 1]'(by omega)) := by
    intro i
    let F_i := Pairs₃.attach.filter (fun u ↦ chargeIdx u = i)
    let Scales_i : Finset ℕ := F_i.image fun u ↦ c * u.1.1.1
    have hdist_pos : 0 < dist (L_S[i.1]'(by omega)) (L_S[i.1 + 1]'(by omega)) :=
      dist_pos.mpr fun h ↦ absurd ((nodup_sortedPoints le S).getElem_inj_iff.mp h) (by omega)
    calc
      ∑ u ∈ F_i, l * dyadicSide (c * u.1.1.1)
        = ∑ k ∈ Scales_i,
            ∑ u ∈ F_i.filter (fun u ↦ c * u.1.1.1 = k), l * dyadicSide (c * u.1.1.1) :=
          sum_partition_by F_i Scales_i (fun u ↦ c * u.1.1.1)
            (fun u hu ↦ Finset.mem_image_of_mem _ hu) _
      _ ≤ ∑ k ∈ Scales_i, 144 * (l * dyadicSide k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_image.mp hk with ⟨u₀, _, rfl⟩
          refine sum_fiber_const_le _ _ _ 144 (mul_nonneg hl₀.le (dyadicSide_pos _).le)
            (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]) ?_
          have hcard_eq : (F_i.filter (fun u ↦ c * u.1.1.1 = c * u₀.1.1.1)).card =
              ((F_i.filter (fun u ↦ c * u.1.1.1 = c * u₀.1.1.1)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [hcard_eq]
          refine Nat.cast_le.mpr
            (card_pair_fiber_le _ u₀.1.1 (L_S[i.1 + 1]'(by omega)) fun x hx ↦ ?_)
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          rcases Finset.mem_filter.mp hu with ⟨huFi, hct⟩
          have hci : chargeIdx u = i := (Finset.mem_filter.mp huFi).2
          have hm9 := (hcharge_spec u).1
          simp only [congrArg Fin.val hci] at hm9
          exact ⟨Subtype.ext (Nat.eq_of_mul_eq_mul_left (by omega) hct), hm9⟩
      _ = 144 * ∑ k ∈ Scales_i, l * dyadicSide k := by rw [← Finset.mul_sum]
      _ ≤ 144 * (2 * dist (L_S[i.1]'(by omega)) (L_S[i.1 + 1]'(by omega))) := by
          refine mul_le_mul_of_nonneg_left
            (geom_sum_dyadic_le hl₀ hdist_pos Scales_i ?_) (by norm_num)
          intro k hk; rcases Finset.mem_image.mp hk with ⟨u, huFi, rfl⟩
          have hci : chargeIdx u = i := (Finset.mem_filter.mp huFi).2
          have hd := (hcharge_spec u).2
          simpa only [congrArg Fin.val hci] using hd
      _ = 288 * dist (L_S[i.1]'(by omega)) (L_S[i.1 + 1]'(by omega)) := by ring
  calc
    ∑ u ∈ Pairs₃, l * dyadicSide (c * u.1.1)
      = ∑ u ∈ Pairs₃.attach, l * dyadicSide (c * u.1.1.1) :=
        (Finset.sum_attach Pairs₃ fun u ↦ l * dyadicSide (c * u.1.1)).symm
    _ = ∑ i : Fin (L_S.length - 1),
          ∑ u ∈ Pairs₃.attach.filter (fun u ↦ chargeIdx u = i), l * dyadicSide (c * u.1.1.1) :=
        sum_partition_by Pairs₃.attach Finset.univ chargeIdx (fun _ _ ↦ Finset.mem_univ _) _
    _ ≤ ∑ i : Fin (L_S.length - 1),
          288 * dist (L_S[i.1]'(by omega)) (L_S[i.1 + 1]'(by omega)) :=
        Finset.sum_le_sum fun i _ ↦ hper_step i
    _ = 288 * @orderCost UnitSquare _ le S := by
        rw [orderCost_eq_pathCost_sortedPoints, ← Finset.mul_sum, pathCost_eq_sum_fin]

/-- **Lemma 6.2 (Charging argument)** (`main.tex`, lines 528–599): partitioning bad squares
into the three cases (containing `s₁`, containing a strictly larger bad-square point in `11Q`,
or charging the first entry step into the middle strip `R`) yields
`288 * orderCost S + 288 ≥ l * ∑_{t=0}^{⌊r/c⌋} (∑_{Q ∈ Bad_{ct}} 2^(-ct) - 3456 / 2^c)`. -/
theorem backtrack_charging {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (hwl : w < l) (hl₁ : l ≤ 1) (L : OrientedLine M) {r c : ℕ} (hc : 1 ≤ c)
    (choice : BacktrackChoice M r le l w) :
    288 * @orderCost UnitSquare _ le (backtrackSet L r c choice) + 288 ≥
      l * ∑ t ∈ Finset.Icc 0 (r / c),
        (if ht : c * t ≤ r then
          (∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t)) - 3456 / (2 : ℝ) ^ c
        else 0) := by
  classical
  have hw₁ : w ≤ 1 := hwl.le.trans hl₁
  have hl₀ : 0 < l := hw₀.trans hwl
  let Pairs := allBadPairs L r c choice
  let Pairs₁ := @Finset.filter _ (isCase1Pair L r c choice) (Classical.decPred _) Pairs
  let Pairs₂ := @Finset.filter _ (isCase2Pair L r c choice) (Classical.decPred _) Pairs
  let Pairs₃ := @Finset.filter _
    (fun u ↦ ¬ isCase1Pair L r c choice u ∧ ¬ isCase2Pair L r c choice u)
    (Classical.decPred _) Pairs
  have hpart : ∑ u ∈ Pairs, l * dyadicSide (c * u.1.1) =
      ∑ u ∈ Pairs₁, l * dyadicSide (c * u.1.1) + ∑ u ∈ Pairs₂, l * dyadicSide (c * u.1.1) +
      ∑ u ∈ Pairs₃, l * dyadicSide (c * u.1.1) := by
    have h1 := Finset.sum_filter_add_sum_filter_not Pairs
      (isCase1Pair L r c choice) (fun u ↦ l * dyadicSide (c * u.1.1))
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Pairs.filter fun u ↦ ¬ isCase1Pair L r c choice u)
      (isCase2Pair L r c choice) (fun u ↦ l * dyadicSide (c * u.1.1))
    have e1 : Pairs.filter (isCase1Pair L r c choice) = Pairs₁ := by
      ext u; simp only [Pairs₁, Finset.mem_filter]
    have e2 : (Pairs.filter fun u ↦ ¬ isCase1Pair L r c choice u).filter
        (isCase2Pair L r c choice) = Pairs₂ := by
      ext u; simp only [Pairs₂, isCase2Pair, Finset.mem_filter]; tauto
    have e3 : (Pairs.filter fun u ↦ ¬ isCase1Pair L r c choice u).filter
        (fun u ↦ ¬ isCase2Pair L r c choice u) = Pairs₃ := by
      ext u; simp only [Pairs₃, Finset.mem_filter]; tauto
    rw [e1] at h1; rw [e2, e3] at h2; linarith
  have hc1 := backtrack_charging_case1 hl₀ hl₁ L hc choice
  have hc2 := backtrack_charging_case2 hw₀ hw₁ hl₀ L hc choice
  have hc3 := backtrack_charging_case3 hw₀ hw₁ hl₀ hl₁ L hc choice
  have hpairs_eq := sum_allBadPairs_eq_mul_badSigma L r c choice l
  have hrhs_eq :
      l * ∑ t ∈ Finset.Icc 0 (r / c),
        (if ht : c * t ≤ r then
          (∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t)) - 3456 / (2 : ℝ) ^ c
        else 0) =
      l * badSigma L r c choice - l * ∑ _t ∈ Finset.Icc 0 (r / c), (3456 / (2 : ℝ) ^ c) := by
    unfold badSigma; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [mul_le_of_mem_Icc_div ht, ↓reduceDIte]
  rw [hrhs_eq]; linarith

/-- **Competitive ratio lower bound for backtracks** (`main.tex`, lines 601–618): when `badSigma`
exceeds `37440 / w + 34560 * r / (c * 2^c)`, the backtracking set `S` has at least two points and
achieves competitive ratio `orderCost S / tsp S ≥ l / (5760 * w)`. -/
theorem backtrack_ratio_of_sigma_gt {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₀ : 0 < w) (hwl : w < l) (hl₁ : l ≤ 1) (L : OrientedLine M) {r c : ℕ} (hc : 1 ≤ c)
    (choice : BacktrackChoice M r le l w)
    (hsigma : badSigma L r c choice >
      37440 / w + 34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c)) :
    2 ≤ (backtrackSet L r c choice).card ∧
    l / (5760 * w) ≤
      @orderCost UnitSquare _ le (backtrackSet L r c choice) /
        tsp (backtrackSet L r c choice) := by
  classical
  have hw₁ : w ≤ 1 := hwl.le.trans hl₁
  have hl₀ : 0 < l := hw₀.trans hwl
  let S := backtrackSet L r c choice
  have hsigma_gt_8 : 8 < badSigma L r c choice := by
    have h1 : (37440 : ℝ) < 37440 / w := by rw [lt_div_iff₀ hw₀]; nlinarith
    have h2 : (0 : ℝ) ≤ 34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by positivity
    linarith
  have hcard2 : 2 ≤ S.card := by
    by_contra hlt2; push Not at hlt2
    have hsigma_le_8 : badSigma L r c choice ≤ 8 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with h0 | h1
      · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
        have hzero : badSigma L r c choice = 0 := by
          unfold badSigma; refine Finset.sum_eq_zero fun t ht ↦ ?_
          have hct := mul_le_of_mem_Icc_div ht; simp only [hct, ↓reduceDIte]
          refine Finset.sum_eq_zero fun Q hQ ↦ ?_
          have hp_memS : (choice.bt (c * t) hct Q).p ∈ S :=
            mem_backtrackSet_iff.mpr ⟨t, hct, Q, (Finset.mem_Icc.mp ht).2, hQ, rfl⟩
          rw [hempty] at hp_memS; simp at hp_memS
        linarith
      · rcases Finset.card_eq_one.mp h1 with ⟨x₀, hx₀⟩
        calc
          badSigma L r c choice ≤ ∑ t ∈ Finset.Icc 0 (r / c), 4 * dyadicSide (c * t) := by
            unfold badSigma; refine Finset.sum_le_sum fun t ht ↦ ?_
            have hct := mul_le_of_mem_Icc_div ht; simp only [hct, ↓reduceDIte]
            have hsubQ : badSquares L c t hct choice ⊆
                @Finset.filter _ (fun Q : DyadicSquare (c * t) ↦ memDyadicSquare Q x₀)
                  (Classical.decPred _) Finset.univ := by
              intro Q hQ
              have hp_memS : (choice.bt (c * t) hct Q).p ∈ S :=
                mem_backtrackSet_iff.mpr ⟨t, hct, Q, (Finset.mem_Icc.mp ht).2, hQ, rfl⟩
              have hp_eq : (choice.bt (c * t) hct Q).p = x₀ := by
                rw [hx₀] at hp_memS; exact Finset.mem_singleton.mp hp_memS
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [← hp_eq]; exact choice.p_mem (c * t) hct Q
            have hc4 : ((badSquares L c t hct choice).card : ℝ) ≤ 4 := by
              exact_mod_cast (Finset.card_le_card hsubQ).trans
                (card_dyadicSquare_mem_le (c * t) x₀)
            exact sum_fiber_const_le _ _ _ 4 (dyadicSide_pos _).le (fun _ _ ↦ rfl) hc4
          _ ≤ ∑ k ∈ Finset.Icc 0 r, 4 * dyadicSide k :=
              sum_dyadic_scale_le hc (fun k ↦ 4 * dyadicSide k)
                fun k ↦ mul_nonneg (by norm_num) (dyadicSide_pos k).le
          _ = 4 * ∑ k ∈ Finset.Icc 0 r, 1 * dyadicSide k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ 4 * (2 * 1) := mul_le_mul_of_nonneg_left
              (geom_sum_dyadic_le zero_lt_one zero_lt_one _ fun k _ ↦ by
                simpa using dyadicSide_anti (Nat.zero_le k)) (by norm_num)
          _ = 8 := by norm_num
    linarith
  refine ⟨hcard2, ?_⟩
  have htsp_pos : 0 < tsp S := tsp_pos_of_two_le_card hcard2
  have htsp_le := backtrack_tsp_le hw₀ L r c choice
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have htsp_le2 : tsp S ≤ 2 + 4 * w * badSigma L r c choice := by linarith
  have hcharg := backtrack_charging hw₀ hwl hl₁ L hc choice
  have hsum_const :
      l * ∑ t ∈ Finset.Icc 0 (r / c),
        (if ht : c * t ≤ r then
          (∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t)) - 3456 / (2 : ℝ) ^ c
        else 0) =
      l * badSigma L r c choice - l * (((r / c + 1 : ℕ) : ℝ) * (3456 / (2 : ℝ) ^ c)) := by
    unfold badSigma; rw [← mul_sub]; congr 1
    have hsplit : (∑ t ∈ Finset.Icc 0 (r / c),
        if ht : c * t ≤ r then
          (∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t)) - 3456 / (2 : ℝ) ^ c
        else 0) = ∑ t ∈ Finset.Icc 0 (r / c),
          ((if ht : c * t ≤ r then ∑ _Q ∈ badSquares L c t ht choice, dyadicSide (c * t) else 0) -
            3456 / (2 : ℝ) ^ c) :=
      Finset.sum_congr rfl fun t ht ↦ by simp only [mul_le_of_mem_Icc_div ht, ↓reduceDIte]
    rw [hsplit, Finset.sum_sub_distrib]; simp [Nat.card_Icc]
  have hdiv_bound : l * (((r / c + 1 : ℕ) : ℝ) * (3456 / (2 : ℝ) ^ c)) ≤
      3456 + 3456 * l * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : ((r / c : ℕ) : ℝ) ≤ (r : ℝ) / (c : ℝ) := by
      rw [le_div_iff₀ hc_pos]; exact_mod_cast Nat.div_mul_le_self r c
    have h3456_le : 3456 / (2 : ℝ) ^ c ≤ 3456 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    push_cast
    calc l * ((((r / c : ℕ) : ℝ) + 1) * (3456 / (2 : ℝ) ^ c))
        ≤ l * (((r : ℝ) / (c : ℝ) + 1) * (3456 / (2 : ℝ) ^ c)) := by gcongr
      _ = l * (3456 / (2 : ℝ) ^ c) + 3456 * l * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by ring
      _ ≤ 1 * 3456 + 3456 * l * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by gcongr
      _ = 3456 + 3456 * l * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by ring
  have htenth :
      3744 + 3456 * l * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) ≤ (l / 10) * badSigma L r c choice := by
    have hmul := mul_lt_mul_of_pos_left hsigma (by positivity : (0 : ℝ) < l / 10)
    have hlw : 1 ≤ l / w := (one_le_div hw₀).mpr hwl.le
    have h3744 : (3744 : ℝ) ≤ (l / 10) * (37440 / w) := by
      have : (l / 10) * (37440 / w) = 3744 * (l / w) := by ring
      nlinarith
    have h3456 : 3456 * l * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) =
        (l / 10) * (34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c)) := by ring
    linarith
  have hmain : (9 / 10 : ℝ) * l * badSigma L r c choice ≤ 288 * @orderCost UnitSquare _ le S := by
    linarith [hcharg, hsum_const, hdiv_bound, htenth]
  have hwb : 1 ≤ w * badSigma L r c choice := by
    have hdist : w * (37440 / w + 34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c)) =
        37440 + w * (34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c)) := by
      rw [mul_add, mul_div_cancel₀ _ hw₀.ne']
    have hmul_w := mul_le_mul_of_nonneg_left hsigma.le hw₀.le
    have hsig_pos : 0 ≤ w * (34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c)) := by positivity
    linarith
  have h1 : (l / 10 : ℝ) ≤ (l / 10) * (w * badSigma L r c choice) := by
    simpa using mul_le_mul_of_nonneg_left hwb (by positivity : (0 : ℝ) ≤ l / 10)
  have hprod_nonneg : 0 ≤ l * (w * badSigma L r c choice) :=
    mul_nonneg hl₀.le (mul_nonneg hw₀.le (badSigma_nonneg L r c choice))
  have h3 : (l / 20) * (2 + 4 * w * badSigma L r c choice) ≤
      w * ((9 / 10 : ℝ) * l * badSigma L r c choice) := by linarith
  have hcost_ge := h3.trans (mul_le_mul_of_nonneg_left hmain hw₀.le)
  rw [div_le_div_iff₀ (by positivity) htsp_pos]
  calc l * tsp S
      ≤ l * (2 + 4 * w * badSigma L r c choice) := mul_le_mul_of_nonneg_left htsp_le2 hl₀.le
    _ = 20 * ((l / 20) * (2 + 4 * w * badSigma L r c choice)) := by ring
    _ ≤ 20 * (w * (288 * @orderCost UnitSquare _ le S)) :=
      mul_le_mul_of_nonneg_left hcost_ge (by norm_num)
    _ = @orderCost UnitSquare _ le S * (5760 * w) := by ring

end Papers.arxiv_2412_16448
