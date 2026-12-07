module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v2), https://arxiv.org/abs/2412.05190v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05190.Configurations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Locus Analysis for Normalized Planar Isosceles Sets

Locus decomposition and incidence relations for points forming isosceles triples with the
normalized base pair `(-1, 0)` and `(1, 0)` in Zoltán Kovács, *A note on Erdős's mysterious
remark* (`arXiv:2412.05190v2`, Section 3):

* **Base-pair locus decomposition** (`locus_of_isosceles_base`): every point $P$ forming an
  isosceles triple with `(-1, 0)` and `(1, 0)` lies either on the perpendicular bisector $x = 0$
  (`onBisectorLocus`), on the left circle $(x + 1)^2 + y^2 = 4$ with $x \ne 0$ (`onLeftStrict`),
  or on the right circle $(x - 1)^2 + y^2 = 4$ with $x \ne 0$ (`onRightStrict`).
* **Pure bisector and pure left-circle configurations**: `triple_on_bisector` and
  `triple_on_leftCircle` classify three additional points lying all on $x = 0$ or all on the
  left circle.
* **Cross-locus incidence relations**: `leftCircle_bisector_prop` and
  `leftCircle_rightCircle_prop` determine the exact algebraic equations relating a point on the
  left circle with a point on the bisector or on the right circle.

## Main declarations

* `Papers.arxiv_2412_05190.onBisectorLocus`, `Papers.arxiv_2412_05190.onLeftStrict`,
  `Papers.arxiv_2412_05190.onRightStrict`, `Papers.arxiv_2412_05190.leftBisectorRel`
* `Papers.arxiv_2412_05190.locus_of_isosceles_base`,
  `Papers.arxiv_2412_05190.triple_on_bisector`,
  `Papers.arxiv_2412_05190.triple_on_leftCircle`
* `Papers.arxiv_2412_05190.leftCircle_bisector_prop`,
  `Papers.arxiv_2412_05190.leftCircle_rightCircle_prop`

## Source correspondence

* `Erdos91.tex`, Section 3 (lines 59--178).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05190

open Set

private lemma pt_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by rw [eq_pt_self p, eq_pt_self q, pt_inj]; exact ⟨h0, h1⟩
private lemma eq_pt_of {p : EuclideanSpace ℝ (Fin 2)} {x y : ℝ} (h0 : p 0 = x) (h1 : p 1 = y) :
    p = pt x y := pt_ext h0 h1
private lemma set5_swap34 {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, b, d, c, e} := by congr 2; rw [Set.insert_comm]
private lemma set5_swap45 {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, b, c, e, d} := by congr 3; rw [Set.pair_comm]
private lemma set5_perm_bis {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, b, d, e, c} := by ext x; simp; tauto

private lemma sq_s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pos_s5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma lt_s5_3 : Real.sqrt 5 < 3 := by nlinarith [sq_s5, pos_s5]
private lemma sq_rp : Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)
private lemma sq_rm : Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 2 = (5 - Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by nlinarith [lt_s5_3, pos_s5])

/-! ### Base-Pair Locus Predicates -/

/-- Point `P` lies on the perpendicular bisector `x = 0` of `(-1, 0)` and `(1, 0)`. -/
def onBisectorLocus (P : EuclideanSpace ℝ (Fin 2)) : Prop := P 0 = 0

/-- Definitional characterization of `onBisectorLocus`. -/
@[simp] theorem onBisectorLocus_iff (P : EuclideanSpace ℝ (Fin 2)) :
    onBisectorLocus P ↔ P 0 = 0 := by rfl

/-- Point `P` lies on the left circle `(x + 1)^2 + y^2 = 4` away from the bisector `x = 0`. -/
def onLeftStrict (P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (P 0 + 1) ^ 2 + P 1 ^ 2 = 4 ∧ P 0 ≠ 0

/-- Definitional characterization of `onLeftStrict`. -/
@[simp] theorem onLeftStrict_iff (P : EuclideanSpace ℝ (Fin 2)) :
    onLeftStrict P ↔ (P 0 + 1) ^ 2 + P 1 ^ 2 = 4 ∧ P 0 ≠ 0 := by rfl

/-- Point `P` lies on the right circle `(x - 1)^2 + y^2 = 4` away from the bisector `x = 0`. -/
def onRightStrict (P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (P 0 - 1) ^ 2 + P 1 ^ 2 = 4 ∧ P 0 ≠ 0

/-- Definitional characterization of `onRightStrict`. -/
@[simp] theorem onRightStrict_iff (P : EuclideanSpace ℝ (Fin 2)) :
    onRightStrict P ↔ (P 0 - 1) ^ 2 + P 1 ^ 2 = 4 ∧ P 0 ≠ 0 := by rfl

/-- Squared distance from `pt (-1) 0` to `P`. -/
theorem dist_m1_sq (P : EuclideanSpace ℝ (Fin 2)) :
    dist (pt (-1) 0) P ^ 2 = (P 0 + 1) ^ 2 + P 1 ^ 2 := by rw [dist_sq_eq_coord]; simp; ring

/-- Squared distance from `pt 1 0` to `P`. -/
theorem dist_p1_sq (P : EuclideanSpace ℝ (Fin 2)) :
    dist (pt 1 0) P ^ 2 = (P 0 - 1) ^ 2 + P 1 ^ 2 := by rw [dist_sq_eq_coord]; simp; ring

/-- Every point `P` forming an isosceles triple with `(-1, 0)` and `(1, 0)` lies on the
perpendicular bisector `x = 0` or on one of the two radius-`2` circles centered at `(±1, 0)`. -/
theorem locus_of_isosceles_base {P : EuclideanSpace ℝ (Fin 2)}
    (h : IsIsoscelesTriple (pt (-1) 0) (pt 1 0) P) :
    onBisectorLocus P ∨ onLeftStrict P ∨ onRightStrict P := by
  by_cases hx0 : P 0 = 0
  · exact Or.inl hx0
  rw [isIsoscelesTriple_iff_or, dist_pt_sq, dist_comm P (pt (-1) 0), dist_m1_sq, dist_p1_sq] at h
  rcases h with h1 | h2 | h3
  exacts [Or.inr (Or.inr ⟨by linarith, hx0⟩), Or.inl (by unfold onBisectorLocus; linarith),
    Or.inr (Or.inl ⟨by linarith, hx0⟩)]

/-! ### Three Points on the Bisector or on the Left Circle -/

/-- Three distinct points on the perpendicular bisector `x = 0` forming an isosceles set with
`(±1, 0)` must be `(0, -1), (0, 0), (0, 1)`, yielding `diceFiveConfigs 0`. -/
theorem triple_on_bisector {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hP : onBisectorLocus P) (hQ : onBisectorLocus Q) (hR : onBisectorLocus R)
    (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, Q, R}) :
    {pt (-1) 0, pt 1 0, P, Q, R} = diceFiveConfigs 0 := by
  obtain ⟨yP, rfl⟩ : ∃ y, P = pt 0 y := ⟨P 1, eq_pt_of hP rfl⟩
  obtain ⟨yQ, rfl⟩ : ∃ y, Q = pt 0 y := ⟨Q 1, eq_pt_of hQ rfl⟩
  obtain ⟨yR, rfl⟩ : ∃ y, R = pt 0 y := ⟨R 1, eq_pt_of hR rfl⟩
  have hyPQ : yP ≠ yQ := fun h ↦ hPQ (congrArg (pt 0) h)
  have hyPR : yP ≠ yR := fun h ↦ hPR (congrArg (pt 0) h)
  have hyQR : yQ ≠ yR := fun h ↦ hQR (congrArg (pt 0) h)
  let bis a b c : Set (EuclideanSpace ℝ (Fin 2)) := {pt (-1) 0, pt 1 0, pt 0 a, pt 0 b, pt 0 c}
  suffices hmain : ∀ x y z : ℝ, x < y → y < z → IsIsoscelesSet (bis x y z) →
      bis x y z = diceFiveConfigs 0 by
    let s34 (a b c : ℝ) := set5_swap34 (pt (-1) 0) (pt 1 0) (pt 0 a) (pt 0 b) (pt 0 c)
    let s45 (a b c : ℝ) := set5_swap45 (pt (-1) 0) (pt 1 0) (pt 0 a) (pt 0 b) (pt 0 c)
    have hperm : ∀ a b c : ℝ, bis a b c = bis yP yQ yR → a < b → b < c →
        bis yP yQ yR = diceFiveConfigs 0 := fun a b c heq hab hbc ↦ by
      rw [← heq]; exact hmain a b c hab hbc (by rw [heq]; exact hiso)
    rcases lt_or_gt_of_ne hyPQ with h1 | h1 <;> rcases lt_or_gt_of_ne hyPR with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyQR with h3 | h3
    exacts [hperm _ _ _ rfl h1 h3, hperm _ _ _ (s45 yP yQ yR).symm h2 h3, by exfalso; linarith,
      hperm _ _ _ ((s45 yP yQ yR).trans (s34 yP yR yQ)).symm h2 h1,
      hperm _ _ _ (s34 yP yQ yR).symm h1 h2, by exfalso; linarith,
      hperm _ _ _ ((s34 yP yQ yR).trans (s45 yQ yP yR)).symm h3 h2,
      hperm _ _ _ ((s34 yP yQ yR).trans ((s45 yQ yP yR).trans (s34 yQ yR yP))).symm h3 h1]
  intro x y z hxy hyz hs; dsimp only [bis] at hs
  have hm_xz : IsIsoscelesTriple (pt (-1) 0) (pt 0 x) (pt 0 z) :=
    hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [pt_inj]; linarith)
  have hm_xy : IsIsoscelesTriple (pt (-1) 0) (pt 0 x) (pt 0 y) :=
    hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [pt_inj]; linarith)
  have hm_yz : IsIsoscelesTriple (pt (-1) 0) (pt 0 y) (pt 0 z) :=
    hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [pt_inj]; linarith)
  have hxyz : IsIsoscelesTriple (pt 0 x) (pt 0 y) (pt 0 z) := hs (by simp) (by simp) (by simp)
    (by simp [pt_inj]; linarith) (by simp [pt_inj]; linarith) (by simp [pt_inj]; linarith)
  rw [isIsoscelesTriple_iff_or] at hm_xz hm_xy hm_yz hxyz
  simp only [dist_pt_sq] at hm_xz hm_xy hm_yz hxyz
  have hz : z = 2 * y - x := by rcases hxyz with u | u | u <;> nlinarith
  subst hz
  have hy0 : y = 0 := by
    rcases hm_yz with a | a | a <;> rcases hm_xz with b | b | b <;> rcases hm_xy with c | c | c <;>
      nlinarith [sq_nonneg (x - 2 * y)]
  subst hy0
  have hx : x = -1 := by rcases hm_xy with u | u | u <;> nlinarith
  subst hx; rw [diceFiveConfigs_zero_eq]; dsimp only [bis]; norm_num
  exact set5_perm_bis _ _ _ _ _

/-- Squared-distance relation between two points on the left circle forming an isosceles triple
with `(1, 0)`. -/
theorem leftCircle_pair_rel {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : onLeftStrict P) (hQ : onLeftStrict Q) (htri : IsIsoscelesTriple (pt 1 0) P Q) :
    P 0 = Q 0 ∨ dist P Q ^ 2 = 4 - 4 * P 0 ∨ dist P Q ^ 2 = 4 - 4 * Q 0 := by
  rw [isIsoscelesTriple_iff_or, dist_comm Q (pt 1 0), dist_p1_sq, dist_p1_sq] at htri
  obtain ⟨hP, _⟩ := hP; obtain ⟨hQ, _⟩ := hQ
  rcases htri with h1 | h2 | h3
  exacts [Or.inr (Or.inl (by linarith)), Or.inr (Or.inr (by linarith)), Or.inl (by linarith)]

/-- Abscissa relation `Q 0 = (1 + P 0)^2 - 3` when `dist P Q ^ 2 = 4 - 4 * P 0` on the left
circle. -/
theorem leftCircle_chord_x {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : onLeftStrict P) (hQ : onLeftStrict Q) (hQp1 : Q ≠ pt 1 0)
    (hd : dist P Q ^ 2 = 4 - 4 * P 0) : Q 0 = (1 + P 0) ^ 2 - 3 := by
  obtain ⟨hP, _⟩ := hP; obtain ⟨hQ, _⟩ := hQ
  have hQ0ne : Q 0 ≠ 1 := fun h1 ↦ hQp1 (eq_pt_of h1 (by nlinarith))
  rw [dist_sq_eq_coord] at hd
  have hfac : 4 * (Q 0 - 1) * (Q 0 + 3 - (1 + P 0) ^ 2) = 0 := by
    nlinarith [sq_nonneg (P 1 * Q 1 - (1 + P 0) * (1 - Q 0)),
      show (P 1 * Q 1) ^ 2 = P 1 ^ 2 * Q 1 ^ 2 by ring]
  rcases mul_eq_zero.mp hfac with h0 | h0 <;> [exact absurd (by linarith) hQ0ne; linarith]

private lemma leftCircle_same_x_third {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hRp1 : R ≠ pt 1 0)
    (hP : onLeftStrict P) (hQ : onLeftStrict Q) (hR : onLeftStrict R) (hxPQ : P 0 = Q 0)
    (hPR_tri : IsIsoscelesTriple (pt 1 0) P R) (hQR_tri : IsIsoscelesTriple (pt 1 0) Q R)
    (hPQR : IsIsoscelesTriple P Q R) :
    {P, Q, R} = ({pt (-3) 0, pt (-1) 2, pt (-1) (-2)} : Set _) ∨
      {P, Q, R} ⊆ pentagonCenterConfigs 4 := by
  have hyPQ : Q 1 = -P 1 := by
    obtain ⟨hP', _⟩ := hP; obtain ⟨hQ', _⟩ := hQ; rw [← hxPQ] at hQ'
    rcases mul_eq_zero.mp (show (Q 1 - P 1) * (Q 1 + P 1) = 0 by nlinarith) with h1 | h2
    exacts [absurd (pt_ext hxPQ (sub_eq_zero.mp h1).symm) hPQ, by linarith]
  have hyP0 : P 1 ≠ 0 := fun h ↦ hPQ (pt_ext hxPQ (by linarith))
  have hxPR : P 0 ≠ R 0 := fun hx ↦ by
    obtain ⟨hP', _⟩ := hP; obtain ⟨hR', _⟩ := hR; rw [← hx] at hR'
    rcases mul_eq_zero.mp (show (R 1 - P 1) * (R 1 + P 1) = 0 by nlinarith) with h1 | h2
    exacts [hPR (pt_ext hx (sub_eq_zero.mp h1).symm),
      hQR (pt_ext (hxPQ.symm.trans hx) (by linarith))]
  have h1 := (leftCircle_pair_rel hP hR hPR_tri).resolve_left hxPR
  have h2 := (leftCircle_pair_rel hQ hR hQR_tri).resolve_left (hxPQ ▸ hxPR)
  rw [← hxPQ] at h2
  obtain ⟨hP', _⟩ := hP; obtain ⟨hQ', _⟩ := hQ; obtain ⟨hR', _⟩ := hR
  by_cases hyR : R 1 = 0
  · have hxR : R 0 = -3 := by
      rcases mul_eq_zero.mp (show (R 0 - 1) * (R 0 + 3) = 0 by nlinarith) with ha | hb
      exacts [absurd (eq_pt_of (sub_eq_zero.mp ha) hyR) hRp1, by linarith]
    have hR_eq : R = pt (-3) 0 := eq_pt_of hxR hyR
    rw [dist_sq_eq_coord, hxR, hyR] at h1
    rcases h1 with ha | hb
    · have hxP : P 0 = -1 := by linarith
      left; rcases mul_eq_zero.mp (show (P 1 - 2) * (P 1 + 2) = 0 by nlinarith) with u | v <;>
        [rw [eq_pt_of hxP (by linarith : P 1 = 2),
          eq_pt_of (hxPQ.symm.trans hxP) (by linarith : Q 1 = -2), hR_eq];
         rw [eq_pt_of hxP (by linarith : P 1 = -2),
          eq_pt_of (hxPQ.symm.trans hxP) (by linarith : Q 1 = 2), hR_eq]] <;>
        (ext; simp; tauto)
    · exact absurd (by nlinarith : P 1 = 0) hyP0
  · have hdiff : dist P R ^ 2 ≠ dist Q R ^ 2 := by
      rw [dist_sq_eq_coord, dist_sq_eq_coord, ← hxPQ, hyPQ]; intro heq
      rcases mul_eq_zero.mp (show P 1 * R 1 = 0 by linarith) with u | v <;>
        [exact hyP0 u; exact hyR v]
    have hsum : dist P R ^ 2 + dist Q R ^ 2 = 8 - 4 * P 0 - 4 * R 0 := by
      rcases h1 with a1 | a2 <;> rcases h2 with b1 | b2 <;>
        first | exact absurd (a1.trans b1.symm) hdiff | exact absurd (a2.trans b2.symm) hdiff |
          linarith
    have hsum' : dist P R ^ 2 + dist Q R ^ 2 = 12 - 4 * P 0 - 4 * R 0 - 4 * P 0 * R 0 := by
      rw [dist_sq_eq_coord, dist_sq_eq_coord, ← hxPQ, hyPQ]; linarith
    have hxprod : P 0 * R 0 = 1 := by linarith
    rw [isIsoscelesTriple_iff_or] at hPQR
    have hdPQ : dist P Q ^ 2 = 12 - 8 * P 0 - 4 * P 0 ^ 2 := by
      rw [dist_sq_eq_coord, ← hxPQ, hyPQ]; linarith
    have hPQ_mem : dist P Q ^ 2 = 4 - 4 * P 0 ∨ dist P Q ^ 2 = 4 - 4 * R 0 := by
      rcases hPQR with u1 | u2 | u3
      · rcases h2 with b1 | b2 <;> [left; right] <;> [exact u1.trans b1; exact u1.trans b2]
      · rw [dist_comm R P] at u2; exact absurd u2.symm hdiff
      · rw [dist_comm R P] at u3; rcases h1 with a1 | a2 <;> [left; right] <;>
          [exact u3.symm.trans a1; exact u3.symm.trans a2]
    rcases hPQ_mem with m1 | m2
    · exfalso
      have hsqdiff : (dist P R ^ 2 - dist Q R ^ 2) ^ 2 = (4 * P 0 - 4 * R 0) ^ 2 := by
        rcases h1 with a1 | a2 <;> rcases h2 with b1 | b2 <;>
          first | exact absurd (a1.trans b1.symm) hdiff | exact absurd (a2.trans b2.symm) hdiff |
            (rw [a1, b2]; ring) | (rw [a2, b1]; ring)
      have hsqdiff' : (dist P R ^ 2 - dist Q R ^ 2) ^ 2 = 16 * P 1 ^ 2 * R 1 ^ 2 := by
        rw [dist_sq_eq_coord, dist_sq_eq_coord, ← hxPQ, hyPQ]; ring
      have hxP2 : P 0 = -2 := by
        rcases mul_eq_zero.mp (show (P 0 - 1) * (P 0 + 2) = 0 by linarith) with u | v <;>
          [exact absurd (by nlinarith only [hP', u]) hyP0; linarith only [v]]
      have hxR2 : R 0 = -1 / 2 := by nlinarith only [hxprod, hxP2]
      nlinarith only [hsqdiff, hsqdiff', hxP2, hxR2, show P 1 ^ 2 = 3 by nlinarith only [hP', hxP2],
        show R 1 ^ 2 = 15 / 4 by nlinarith only [hR', hxR2]]
    · right
      have hquad : P 0 ^ 2 + 3 * P 0 + 1 = 0 := by
        have hmul : P 0 * (12 - 8 * P 0 - 4 * P 0 ^ 2) = P 0 * (4 - 4 * R 0) := by rw [← hdPQ, m2]
        have hfac0 : (P 0 - 1) * (P 0 ^ 2 + 3 * P 0 + 1) = 0 := by
          linear_combination -(1 / 4) * hmul + hxprod
        rcases mul_eq_zero.mp hfac0 with u | v <;>
          [exact absurd (by nlinarith only [hP', u]) hyP0; exact v]
      have hs := pos_s5; have hsq5 := sq_s5; have hsqp := sq_rp; have hsqm := sq_rm
      have mem_pm : ∀ (X : EuclideanSpace ℝ (Fin 2)) (x0 r : ℝ), X 0 = x0 → X 1 ^ 2 = r ^ 2 →
          pt x0 r ∈ pentagonCenterConfigs 4 → pt x0 (-r) ∈ pentagonCenterConfigs 4 →
          X ∈ pentagonCenterConfigs 4 := fun X x0 r hx hr hp hm ↦ by
        rcases mul_eq_zero.mp (show (X 1 - r) * (X 1 + r) = 0 by linarith only [hr]) with u | v
        exacts [(eq_pt_of hx (sub_eq_zero.mp u)).symm ▸ hp,
          (eq_pt_of hx (eq_neg_of_add_eq_zero_left v)).symm ▸ hm]
      have hfacP : (2 * P 0 + 3 - Real.sqrt 5) * (2 * P 0 + 3 + Real.sqrt 5) = 0 := by
        nlinarith only [hquad, hsq5]
      have hPR_sum : P 0 + R 0 = -3 := by
        rw [dist_sq_eq_coord, ← hxPQ, hyPQ] at m2; linarith only [hP', hquad, m2]
      have hfin_pairs : ∀ (rP rR : ℝ), P 1 ^ 2 = rP ^ 2 → R 1 ^ 2 = rR ^ 2 →
          pt (P 0) rP ∈ pentagonCenterConfigs 4 → pt (P 0) (-rP) ∈ pentagonCenterConfigs 4 →
          pt (R 0) rR ∈ pentagonCenterConfigs 4 → pt (R 0) (-rR) ∈ pentagonCenterConfigs 4 →
          {P, Q, R} ⊆ pentagonCenterConfigs 4 := by
        intro rP rR hPr hRr hP1 hP2 hR1 hR2 x hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with h | h | h <;> rw [h]
        exacts [mem_pm P _ rP rfl hPr hP1 hP2,
          mem_pm Q _ rP hxPQ.symm (by rw [hyPQ, neg_sq]; exact hPr) hP1 hP2,
          mem_pm R _ rR rfl hRr hR1 hR2]
      rcases mul_eq_zero.mp hfacP with u | v
      · have hxP : P 0 = (Real.sqrt 5 - 3) / 2 := by linarith only [u]
        have hxR : R 0 = (-Real.sqrt 5 - 3) / 2 := by linarith only [hPR_sum, hxP]
        refine hfin_pairs (Real.sqrt ((5 + Real.sqrt 5) / 2)) (Real.sqrt ((5 - Real.sqrt 5) / 2))
          (by rw [hsqp]; nlinarith only [hP', hxP, hsq5])
          (by rw [hsqm]; nlinarith only [hR', hxR, hsq5])
          (by rw [hxP]; simp) (by rw [hxP]; simp)
          (by rw [hxR]; simp) (by rw [hxR]; simp)
      · have hxP : P 0 = (-Real.sqrt 5 - 3) / 2 := by linarith only [v]
        have hxR : R 0 = (Real.sqrt 5 - 3) / 2 := by linarith only [hPR_sum, hxP]
        refine hfin_pairs (Real.sqrt ((5 - Real.sqrt 5) / 2)) (Real.sqrt ((5 + Real.sqrt 5) / 2))
          (by rw [hsqm]; nlinarith only [hP', hxP, hsq5])
          (by rw [hsqp]; nlinarith only [hR', hxR, hsq5])
          (by rw [hxP]; simp) (by rw [hxP]; simp)
          (by rw [hxR]; simp) (by rw [hxR]; simp)

/-- Three distinct points on the left circle forming an isosceles set with `(±1, 0)` yield either
`diceFiveConfigs 3` or a subset of `pentagonCenterConfigs 4`. -/
theorem triple_on_leftCircle {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPp1 : P ≠ pt 1 0) (hQp1 : Q ≠ pt 1 0) (hRp1 : R ≠ pt 1 0)
    (hP : onLeftStrict P) (hQ : onLeftStrict Q) (hR : onLeftStrict R)
    (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, Q, R}) :
    {pt (-1) 0, pt 1 0, P, Q, R} = diceFiveConfigs 3 ∨
      {pt (-1) 0, pt 1 0, P, Q, R} ⊆ pentagonCenterConfigs 4 := by
  have hfinish : ∀ A B C : EuclideanSpace ℝ (Fin 2),
      ({pt (-1) 0, pt 1 0, A, B, C} : Set _) = {pt (-1) 0, pt 1 0, P, Q, R} →
      A ≠ B → A ≠ C → B ≠ C → A ≠ pt 1 0 → B ≠ pt 1 0 → C ≠ pt 1 0 →
      onLeftStrict A → onLeftStrict B → onLeftStrict C → A 0 = B 0 →
      {pt (-1) 0, pt 1 0, P, Q, R} = diceFiveConfigs 3 ∨
        {pt (-1) 0, pt 1 0, P, Q, R} ⊆ pentagonCenterConfigs 4 := by
    intro A B C hABC hAB hAC hBC hAp1 hBp1 hCp1 hA hB hC hxAB
    have hiso' : IsIsoscelesSet {pt (-1) 0, pt 1 0, A, B, C} := hABC ▸ hiso
    rcases leftCircle_same_x_third hAB hAC hBC hCp1 hA hB hC hxAB
        (hiso' (by simp) (by simp) (by simp) hAp1.symm hCp1.symm hAC)
        (hiso' (by simp) (by simp) (by simp) hBp1.symm hCp1.symm hBC)
        (hiso' (by simp) (by simp) (by simp) hAB hAC hBC) with heq | hsub
    · left; rw [← hABC, diceFiveConfigs_three_eq]; rw [heq]
    · right; rw [← hABC]; intro x hx; rcases hx with rfl | rfl | hx
      exacts [by simp, by simp, hsub hx]
  by_cases hxPQ : P 0 = Q 0
  · exact hfinish P Q R rfl hPQ hPR hQR hPp1 hQp1 hRp1 hP hQ hR hxPQ
  by_cases hxPR : P 0 = R 0
  · exact hfinish P R Q (set5_swap45 _ _ _ _ _).symm hPR hPQ hQR.symm hPp1 hRp1 hQp1 hP hR hQ hxPR
  by_cases hxQR : Q 0 = R 0
  · exact hfinish Q R P ((set5_swap34 _ _ _ _ _).trans (set5_swap45 _ _ _ _ _)).symm
      hQR hPQ.symm hPR.symm hQp1 hRp1 hPp1 hQ hR hP hxQR
  exfalso
  have r12 := (leftCircle_pair_rel hP hQ
    (hiso (by simp) (by simp) (by simp) hPp1.symm hQp1.symm hPQ)).resolve_left hxPQ
  have r23 := (leftCircle_pair_rel hQ hR
    (hiso (by simp) (by simp) (by simp) hQp1.symm hRp1.symm hQR)).resolve_left hxQR
  have r31 := (leftCircle_pair_rel hR hP
    (hiso (by simp) (by simp) (by simp) hRp1.symm hPp1.symm hPR.symm)).resolve_left
    (Ne.symm hxPR)
  have hPQR := hiso (by simp) (by simp) (by simp) hPQ hPR hQR
  rw [Set.isIsoscelesTriple_iff_sq] at hPQR
  have hsame : ∀ A B C : EuclideanSpace ℝ (Fin 2),
      onLeftStrict A → onLeftStrict B → onLeftStrict C →
      B ≠ pt 1 0 → C ≠ pt 1 0 → B 0 ≠ C 0 →
      dist A B ^ 2 = 4 - 4 * A 0 → dist A C ^ 2 = 4 - 4 * A 0 → False := by
    intro A B C hA hB hC hBp1 hCp1 hxBC hAB hAC
    have := leftCircle_chord_x hA hB hBp1 hAB
    have := leftCircle_chord_x hA hC hCp1 hAC; exact hxBC (by linarith)
  rcases r12 with d12 | d12 <;> rcases r23 with d23 | d23 <;> rcases r31 with d31 | d31
  exacts [by rcases hPQR with u | u | u <;>
      [exact hxPQ (by linarith); exact hxQR (by linarith); exact hxPR (by linarith)],
    hsame P Q R hP hQ hR hQp1 hRp1 hxQR d12 (by rwa [dist_comm] at d31),
    hsame R P Q hR hP hQ hPp1 hQp1 hxPQ d31 (by rwa [dist_comm] at d23),
    hsame P Q R hP hQ hR hQp1 hRp1 hxQR d12 (by rwa [dist_comm] at d31),
    hsame Q P R hQ hP hR hPp1 hRp1 hxPR (by rwa [dist_comm] at d12) d23,
    hsame Q P R hQ hP hR hPp1 hRp1 hxPR (by rwa [dist_comm] at d12) d23,
    hsame R P Q hR hP hQ hPp1 hQp1 hxPQ d31 (by rwa [dist_comm] at d23),
    by rcases hPQR with u | u | u <;>
      [exact hxQR (by linarith); exact hxPR (by linarith); exact hxPQ (by linarith)]]

/-! ### Cross-Locus Algebraic Relations -/

/-- Algebraic incidence relation between a point `P` on the left circle and a bisector point
`(0, y)` forming isosceles triples with `(-1, 0)` and `(1, 0)`. -/
def leftBisectorRel (P : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : Prop :=
  (y ^ 2 = 3 ∧ ((P 0 = -2 ∧ P 1 = y) ∨ ((P 0 + 1) ^ 2 = 3 ∧ P 1 * y = 1 + P 0))) ∨
    (y ^ 2 ≠ 3 ∧ P 1 * y = 1 - P 0) ∨
    (y ^ 2 ≠ 3 ∧ y ^ 2 = 3 - 4 * P 0 ∧ P 1 * y = 1 - 3 * P 0 ∧ P 0 ^ 2 + P 0 - 1 = 0)

/-- Definitional characterization of `leftBisectorRel`. -/
@[simp] theorem leftBisectorRel_iff (P : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    leftBisectorRel P y ↔
      (y ^ 2 = 3 ∧ ((P 0 = -2 ∧ P 1 = y) ∨ ((P 0 + 1) ^ 2 = 3 ∧ P 1 * y = 1 + P 0))) ∨
        (y ^ 2 ≠ 3 ∧ P 1 * y = 1 - P 0) ∨
        (y ^ 2 ≠ 3 ∧ y ^ 2 = 3 - 4 * P 0 ∧ P 1 * y = 1 - 3 * P 0 ∧ P 0 ^ 2 + P 0 - 1 = 0) := by
  rfl

/-- Characterization of a left-circle point `P` and bisector point `(0, y)` forming isosceles
triples with `(-1, 0)` and `(1, 0)`. -/
theorem leftCircle_bisector_prop {P : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    (hP : onLeftStrict P) (hPp1 : P ≠ pt 1 0)
    (hm : IsIsoscelesTriple (pt (-1) 0) P (pt 0 y))
    (hp : IsIsoscelesTriple (pt 1 0) P (pt 0 y)) : leftBisectorRel P y := by
  obtain ⟨hP, hxP0⟩ := hP
  have hxP1 : P 0 ≠ 1 := fun h1 ↦ hPp1 (eq_pt_of h1 (by nlinarith))
  rw [isIsoscelesTriple_iff_or, dist_m1_sq, dist_comm (pt 0 y), dist_m1_sq, dist_sq_eq_coord] at hm
  rw [isIsoscelesTriple_iff_or, dist_p1_sq, dist_comm (pt 0 y), dist_p1_sq, dist_sq_eq_coord] at hp
  simp only [pt_zero, pt_one] at hm hp
  by_cases hy3 : y ^ 2 = 3
  · left; refine ⟨hy3, ?_⟩
    rcases hp with k1 | k2 | k3
    · right; exact ⟨by nlinarith [show (P 1 * y) ^ 2 = P 1 ^ 2 * y ^ 2 by ring], by linarith⟩
    · left
      have hx2 : P 0 = -2 := by
        rcases mul_eq_zero.mp (show (P 0 - 1) * (P 0 + 2) = 0 by
          nlinarith [show (P 1 * y) ^ 2 = P 1 ^ 2 * y ^ 2 by ring]) with u | v <;>
          [exact absurd (by linarith) hxP1; linarith]
      have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0] at hy3; norm_num at hy3
      exact ⟨hx2, mul_right_cancel₀ hy0 (by linarith)⟩
    · exfalso; exact hxP0 (by linarith)
  · right; rcases hm with m1 | m2 | m3
    · rcases hp with k1 | k2 | k3
      · exfalso; exact hxP0 (by linarith)
      · left; exact ⟨hy3, by linarith⟩
      · right
        rcases mul_eq_zero.mp (show 4 * (P 0 - 2) * (P 0 ^ 2 + P 0 - 1) = 0 by
          nlinarith [show (P 1 * y) ^ 2 = P 1 ^ 2 * y ^ 2 by ring]) with u | v
        · exfalso; nlinarith [sq_nonneg (P 1)]
        · exact ⟨hy3, by linarith, by linarith, v⟩
    · left; exact ⟨hy3, by linarith⟩
    · exfalso; exact hy3 (by linarith)

/-- Characterization of a left-circle point `P` and a right-circle point `Q` forming isosceles
triples with `(-1, 0)` and `(1, 0)`: either `Q = P + (2, 0)` or `Q = (-P 0, P 1)` with
`P 0 ^ 2 + P 0 - 1 = 0`. -/
theorem leftCircle_rightCircle_prop {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : onLeftStrict P) (hQ : onRightStrict Q)
    (hPp1 : P ≠ pt 1 0) (hQm1 : Q ≠ pt (-1) 0)
    (hm : IsIsoscelesTriple (pt (-1) 0) P Q) (hp : IsIsoscelesTriple (pt 1 0) P Q) :
    (Q 0 = P 0 + 2 ∧ Q 1 = P 1) ∨
      (Q 0 = -P 0 ∧ Q 1 = P 1 ∧ P 0 ^ 2 + P 0 - 1 = 0) := by
  obtain ⟨hP, hxP0⟩ := hP; obtain ⟨hQ, hxQ0⟩ := hQ
  have hxP1 : P 0 ≠ 1 := fun h1 ↦ hPp1 (eq_pt_of h1 (by nlinarith))
  have hxQm1 : Q 0 ≠ -1 := fun h1 ↦ hQm1 (eq_pt_of h1 (by nlinarith))
  rw [isIsoscelesTriple_iff_or, dist_m1_sq, dist_comm Q (pt (-1) 0), dist_m1_sq] at hm
  rw [isIsoscelesTriple_iff_or, dist_p1_sq, dist_comm Q (pt 1 0), dist_p1_sq] at hp
  have hdPQ : dist P Q ^ 2 = 4 ∨ (Q 0 = -P 0 ∧ dist P Q ^ 2 = 4 - 4 * P 0) := by
    rcases hm with m1 | m2 | m3 <;> rcases hp with k1 | k2 | k3 <;>
      first | (left; linarith) | (right; exact ⟨by linarith, by linarith⟩) |
        (exfalso; exact hxP0 (by linarith)) | (exfalso; exact hxQ0 (by linarith))
  rcases hdPQ with hd4 | ⟨hxQ, hd4x⟩
  · left; rw [dist_sq_eq_coord] at hd4
    have hfac : 4 * (1 - P 0) * (1 + Q 0) * (Q 0 - P 0 - 2) = 0 := by
      nlinarith [sq_nonneg (P 1 * Q 1 - (1 - P 0) * (1 + Q 0)),
        show (P 1 * Q 1) ^ 2 = P 1 ^ 2 * Q 1 ^ 2 by ring]
    have hxQ_eq : Q 0 = P 0 + 2 := by
      rcases mul_eq_zero.mp hfac with u | v
      · exfalso; rcases mul_eq_zero.mp u with a | b
        · rcases mul_eq_zero.mp a with c | d <;> [norm_num at c; exact hxP1 (by linarith)]
        · exact hxQm1 (by linarith)
      · linarith
    have hyP0 : P 1 ≠ 0 := fun hy0 ↦ by
      rcases mul_eq_zero.mp (show (P 0 - 1) * (P 0 + 3) = 0 by nlinarith) with a | b <;>
        [exact hxP1 (by linarith); exact hxQm1 (by linarith)]
    refine ⟨hxQ_eq, ?_⟩
    rcases mul_eq_zero.mp (show P 1 * (Q 1 - P 1) = 0 by nlinarith) with a | b <;>
      [exact absurd a hyP0; linarith]
  · right; rw [dist_sq_eq_coord, hxQ] at hd4x
    rcases mul_eq_zero.mp (show (Q 1 - P 1) * (Q 1 + P 1) = 0 by nlinarith) with hy_eq | hy_neg
    · exact ⟨hxQ, by linarith, by nlinarith⟩
    · exfalso; rcases mul_eq_zero.mp (show (P 0 - 1) * (P 0 + 3) = 0 by nlinarith) with a | b <;>
        [exact hxP1 (by linarith); nlinarith]

end Papers.arxiv_2412_05190
