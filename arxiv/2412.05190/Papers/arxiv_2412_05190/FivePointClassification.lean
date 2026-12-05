module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v1), https://arxiv.org/abs/2412.05190v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05190.LocusAnalysis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Five-Point Normalized Planar Isosceles Sets

Formalization of the main five-point classification theorem in Section 3 and Subsection 3.1 of
Zoltán Kovács, *A note on Erdős's mysterious remark* (`arXiv:2412.05190v1`, lines 59--178):
every five-point planar isosceles point set containing `(-1, 0)` and `(1, 0)` is either one of
the five normalized `\dice{5}` configurations (`diceFiveConfigs i`) or a five-point subset of one
of the six normalized regular-pentagon-with-center configurations (`pentagonCenterConfigs j`).

## Main declarations

* `Papers.arxiv_2412_05190.normalized_five_point_classification`

## Source correspondence

* `Erdos91.tex`, Section 3 (lines 59--145) and Subsection 3.1
  (lines 146--178, Figures `fig:33p`, `fig:dice5`, `fig:6sets`).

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
private lemma set5_swap12 {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {b, a, c, d, e} := by rw [Set.insert_comm]
private lemma set5_swap34 {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, b, d, c, e} := by congr 2; rw [Set.insert_comm]
private lemma set5_swap45 {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, b, c, e, d} := by congr 3; rw [Set.pair_comm]
private lemma set5_perm_bis {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, b, d, e, c} := by ext x; simp; tauto

private lemma set6_refl_symm {α : Type*} (a b c d e f : α) :
    ({b, a, c, d, f, e} : Set α) = {a, b, c, d, e, f} := by ext; simp; tauto

private noncomputable def reflectX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (p 0) (-p 1)
private noncomputable def reflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (-p 0) (p 1)
private lemma reflectX_pt (x y : ℝ) : reflectX (pt x y) = pt x (-y) := rfl
private lemma reflectY_pt (x y : ℝ) : reflectY (pt x y) = pt (-x) y := rfl
private lemma reflectY_involutive (p : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY p) = p :=
  pt_ext (neg_neg _) rfl

private lemma isometry_reflectY : Isometry reflectY := Isometry.of_dist_eq fun p q ↦ by
  have hsq : dist (reflectY p) (reflectY q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coord p q]; simp only [reflectY, dist_pt_sq]; ring
  nlinarith [dist_nonneg (x := reflectY p) (y := reflectY q), dist_nonneg (x := p) (y := q)]

private lemma areSimilar_image_reflectY (S : Set (EuclideanSpace ℝ (Fin 2))) :
    S.AreSimilar (reflectY '' S) :=
  (Set.AreCongruent.of_isometry isometry_reflectY isometry_reflectY.injective).similar

private lemma isIsoscelesTriple_reflectY {u v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsIsoscelesTriple u v w) : IsIsoscelesTriple (reflectY u) (reflectY v) (reflectY w) := by
  have e : ∀ a b, dist (reflectY a) (reflectY b) ^ 2 = dist a b ^ 2 :=
    fun a b ↦ by rw [isometry_reflectY.dist_eq]
  rw [isIsoscelesTriple_iff_or] at h ⊢; rwa [e u v, e v w, e w u]

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma sq_s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pos_s5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma lt_s5_3 : Real.sqrt 5 < 3 := by nlinarith [sq_s5, pos_s5]
private lemma sq_rp : Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)
private lemma sq_rm : Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 2 = (5 - Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by nlinarith [lt_s5_3, pos_s5])
private lemma pos_rp : 0 < Real.sqrt ((5 + Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by positivity)
private lemma pos_rm : 0 < Real.sqrt ((5 - Real.sqrt 5) / 2) :=
  Real.sqrt_pos.mpr (by nlinarith [lt_s5_3, pos_s5])

private lemma qp5_eq : Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) =
    (5 + Real.sqrt 5) / 10 * Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, sq_rp]; nlinarith [sq_s5]

private lemma qp_eq : Real.sqrt (5 + 2 * Real.sqrt 5) =
    (Real.sqrt 5 + 1) / 2 * Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, sq_rp]; nlinarith [sq_s5]

private lemma qm5_eq : Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) =
    (5 - Real.sqrt 5) / 10 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (mul_nonneg (by linarith [lt_s5_3]) (by positivity))
  rw [Real.sq_sqrt (by nlinarith [sq_s5]), mul_pow, sq_rm]; nlinarith [sq_s5]

private lemma qm_eq : Real.sqrt (5 - 2 * Real.sqrt 5) =
    (Real.sqrt 5 - 1) / 2 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity)
    (mul_nonneg (by nlinarith [sq_s5, pos_s5]) (by positivity))
  rw [Real.sq_sqrt (by nlinarith [sq_s5]), mul_pow, sq_rm]; nlinarith [sq_s5]

private lemma onBisectorLocus_reflectY {P : EuclideanSpace ℝ (Fin 2)} :
    onBisectorLocus (reflectY P) ↔ onBisectorLocus P := by simp [reflectY]

private lemma onLeftStrict_reflectY {P : EuclideanSpace ℝ (Fin 2)} :
    onLeftStrict (reflectY P) ↔ onRightStrict P := by
  simp only [onLeftStrict_iff, onRightStrict_iff, reflectY, pt_zero, pt_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, neg_ne_zero.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, neg_ne_zero.mpr h2⟩⟩

private lemma reflectY_pentagonCenterConfigs_zero_three (j : Fin 4) :
    reflectY '' pentagonCenterConfigs ⟨j.val, by omega⟩ =
      pentagonCenterConfigs ⟨j.val, by omega⟩ := by
  fin_cases j <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      show (⟨2, by omega⟩ : Fin 6) = 2 by rfl,
      show (⟨3, by omega⟩ : Fin 6) = 3 by rfl,
      pentagonCenterConfigs_zero_eq, pentagonCenterConfigs_one_eq,
      pentagonCenterConfigs_two_eq, pentagonCenterConfigs_three_eq,
      Set.image_insert_eq, Set.image_singleton, reflectY_pt, neg_neg, neg_zero] <;>
    (rw [← set6_refl_symm]; congr 4; congr 1; · rw [pt_inj]; exact ⟨by ring, rfl⟩
     congr 1; rw [pt_inj]; exact ⟨by ring, rfl⟩)

private lemma two_leftCircle_lin_pair {A B : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    (hAB : A ≠ B) (hAp1 : A ≠ pt 1 0) (hBp1 : B ≠ pt 1 0)
    (hA : (A 0 + 1) ^ 2 + A 1 ^ 2 = 4) (hB : (B 0 + 1) ^ 2 + B 1 ^ 2 = 4)
    (rAB : A 0 = B 0 ∨ dist A B ^ 2 = 4 - 4 * A 0 ∨ dist A B ^ 2 = 4 - 4 * B 0)
    (hA1 : A 1 * y = 1 - A 0) (hB1 : B 1 * y = 1 - B 0) : False := by
  have hy0 : y ≠ 0 := fun h0 ↦ hAp1 (by
    rw [h0, mul_zero] at hA1; have hx : A 0 = 1 := by linarith only [hA1]
    exact eq_pt_of hx (by nlinarith only [hA, hx]))
  have hxAB : A 0 ≠ B 0 := fun hx ↦ hAB (pt_ext hx
    (mul_right_cancel₀ hy0 (by linarith only [hx, hA1, hB1])))
  rw [dist_sq_eq_coord] at rAB
  have hside : ∀ (X Y : EuclideanSpace ℝ (Fin 2)),
      X ≠ pt 1 0 → Y ≠ pt 1 0 → (X 0 + 1) ^ 2 + X 1 ^ 2 = 4 → (Y 0 + 1) ^ 2 + Y 1 ^ 2 = 4 →
      X 1 * y = 1 - X 0 → Y 1 * y = 1 - Y 0 →
      (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = 4 - 4 * X 0 → False := by
    intro X Y hXp1 hYp1 hX hY hX1 hY1 hd
    have hX0ne : X 0 ≠ 1 := fun h1 ↦ hXp1 (eq_pt_of h1 (by nlinarith only [hX, h1]))
    have hY0ne : Y 0 ≠ 1 := fun h1 ↦ hYp1 (eq_pt_of h1 (by nlinarith only [hY, h1]))
    have h1 : (1 - X 0) ^ 2 = X 1 ^ 2 * y ^ 2 := by linear_combination -(X 1 * y + (1 - X 0)) * hX1
    have h2 : (1 - Y 0) ^ 2 = Y 1 ^ 2 * y ^ 2 := by linear_combination -(Y 1 * y + (1 - Y 0)) * hY1
    have hXYy : X 1 * Y 1 * y ^ 2 = (1 - X 0) * (1 - Y 0) := by
      linear_combination (Y 1 * y) * hX1 + (1 - X 0) * hY1
    have h5 : (1 + X 0) * y ^ 2 = 1 - X 0 := by
      rcases mul_eq_zero.mp (show (1 - Y 0) * ((1 + X 0) * y ^ 2 - (1 - X 0)) = 0 by
        nlinarith only [hX, hY, h1, h2, hXYy, hd]) with a | b <;>
        [exact absurd (by linarith only [a]) hY0ne; linarith only [b]]
    exact hX0ne (by nlinarith only [show (1 - X 0) ^ 2 = 0 by nlinarith only [hX, h1, h5]])
  rcases rAB with u | v | w
  exacts [hxAB u, hside A B hAp1 hBp1 hA hB hA1 hB1 v,
    hside B A hBp1 hAp1 hB hA hB1 hA1 (by linear_combination w)]

private lemma two_leftCircle_lin_quad {A B : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    (hAp1 : A ≠ pt 1 0) (hBp1 : B ≠ pt 1 0)
    (hA_ls : onLeftStrict A) (hB_ls : onLeftStrict B)
    (rAB : A 0 = B 0 ∨ dist A B ^ 2 = 4 - 4 * A 0 ∨ dist A B ^ 2 = 4 - 4 * B 0)
    (hy_eq : y ^ 2 = 3 - 4 * A 0) (hA1 : A 1 * y = 1 - 3 * A 0) (hq : A 0 ^ 2 + A 0 - 1 = 0)
    (hB1 : B 1 * y = 1 - B 0) : False := by
  have hA : (A 0 + 1) ^ 2 + A 1 ^ 2 = 4 := (onLeftStrict_iff A).mp hA_ls |>.1
  have hB : (B 0 + 1) ^ 2 + B 1 ^ 2 = 4 := (onLeftStrict_iff B).mp hB_ls |>.1
  have hxAB : A 0 ≠ B 0 := fun hx ↦ by
    have hB' := hB; rw [← hx] at hB'
    rcases mul_eq_zero.mp (show (B 1 - A 1) * (B 1 + A 1) = 0 by nlinarith only [hA, hB'])
      with u | v
    · exact ((onLeftStrict_iff A).mp hA_ls).2 (by
        linear_combination (1 / 2 : ℝ) * y * u + (1 / 2 : ℝ) * hA1 - (1 / 2 : ℝ) * hB1 -
          (1 / 2 : ℝ) * hx)
    · have hsum : (1 - 3 * A 0) + (1 - B 0) = 0 := by linear_combination y * v - hA1 - hB1
      nlinarith only [hx, hsum, hq]
  have h2 : (1 - B 0) ^ 2 = B 1 ^ 2 * y ^ 2 := by linear_combination -(B 1 * y + (1 - B 0)) * hB1
  rcases rAB with u | v | w
  · exact hxAB u
  · have hB0 := leftCircle_chord_x hA_ls hB_ls hBp1 v
    have hB0' : B 0 = A 0 - 1 := by linarith only [hB0, hq]
    rw [dist_sq_eq_coord, hB0'] at v; rw [hB0'] at hB
    have hAB1 : A 1 * B 1 = 1 + 2 * A 0 := by
      linear_combination -(1 / 2 : ℝ) * v + (1 / 2 : ℝ) * hA + (1 / 2 : ℝ) * hB - hq
    have hABy : A 1 * B 1 * y ^ 2 = (1 - 3 * A 0) * (1 - B 0) := by
      linear_combination (B 1 * y) * hA1 + (1 - 3 * A 0) * hB1
    rw [hAB1, hy_eq, hB0'] at hABy; nlinarith only [hABy, hq]
  · have hA0 := leftCircle_chord_x hB_ls hA_ls hAp1 (by rwa [dist_comm])
    rw [show B 1 ^ 2 = 4 - (B 0 + 1) ^ 2 by linarith only [hB], hy_eq] at h2
    have hB0sq : B 0 ^ 2 = A 0 + 2 - 2 * B 0 := by linarith only [hA0]
    have hB1' : (1 - B 0) ^ 2 = (1 - A 0) * (3 - 4 * A 0) := by
      rwa [show 4 - (B 0 + 1) ^ 2 = 1 - A 0 by linear_combination -hB0sq] at h2
    have hB_lin : B 0 = 3 * A 0 - 1 := by
      linear_combination (1 / 4 : ℝ) * hB0sq - (1 / 4 : ℝ) * hB1' - hq
    rw [hB_lin] at hB0sq; nlinarith only [hB0sq, hq]

private lemma two_leftCircle_one_bisector_impossible {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPp1 : P ≠ pt 1 0) (hQp1 : Q ≠ pt 1 0)
    (hP : onLeftStrict P) (hQ : onLeftStrict Q) (hR : onBisectorLocus R)
    (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, Q, R}) : False := by
  obtain ⟨y, rfl⟩ : ∃ y, R = pt 0 y := ⟨R 1, eq_pt_of ((onBisectorLocus_iff R).mp hR) rfl⟩
  have hm1P : pt (-1) 0 ≠ P := fun h ↦ by
    obtain ⟨hP', _⟩ := (onLeftStrict_iff P).mp hP; rw [← h] at hP'; simp at hP'
  have hm1Q : pt (-1) 0 ≠ Q := fun h ↦ by
    obtain ⟨hQ', _⟩ := (onLeftStrict_iff Q).mp hQ; rw [← h] at hQ'; simp at hQ'
  have dP := leftCircle_bisector_prop hP hPp1
    (hiso (by simp) (by simp) (by simp) hm1P (by simp) hPR)
    (hiso (by simp) (by simp) (by simp) hPp1.symm (by simp) hPR)
  have dQ := leftCircle_bisector_prop hQ hQp1
    (hiso (by simp) (by simp) (by simp) hm1Q (by simp) hQR)
    (hiso (by simp) (by simp) (by simp) hQp1.symm (by simp) hQR)
  have rPQ := leftCircle_pair_rel hP hQ (hiso (by simp) (by simp) (by simp) hPp1.symm hQp1.symm hPQ)
  have hP_ls := hP; have hQ_ls := hQ
  obtain ⟨hP, _⟩ := (onLeftStrict_iff P).mp hP
  obtain ⟨hQ, _⟩ := (onLeftStrict_iff Q).mp hQ
  rw [leftBisectorRel_iff] at dP dQ
  rcases dP with ⟨hy3, cP⟩ | ⟨hy3n, hP1⟩ | ⟨hy3n, hy_eqP, hpyP, hqP⟩ <;>
    rcases dQ with ⟨hy3', cQ⟩ | ⟨hy3n', hQ1⟩ | ⟨hy3n', hy_eqQ, hpyQ, hqQ⟩
  · have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0] at hy3; norm_num at hy3
    rw [dist_sq_eq_coord] at rPQ
    rcases cP with ⟨hxP, hyP⟩ | ⟨hxP3, hpyP⟩ <;> rcases cQ with ⟨hxQ, hyQ⟩ | ⟨hxQ3, hpyQ⟩
    · exact hPQ (pt_ext (hxP.trans hxQ.symm) (hyP.trans hyQ.symm))
    · have hd8 : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = 8 := by
        rw [hxP, hyP]; linear_combination hy3 + hQ - 2 * hpyQ
      rcases rPQ with u | v | w <;>
        [nlinarith only [hxP, hxQ3, u]; nlinarith only [hxP, hd8, v]; nlinarith only [hxQ3, hd8, w]]
    · have hd8 : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = 8 := by
        rw [hxQ, hyQ]; linear_combination hy3 + hP - 2 * hpyP
      rcases rPQ with u | v | w <;>
        [nlinarith only [hxQ, hxP3, u]; nlinarith only [hxP3, hd8, v]; nlinarith only [hxQ, hd8, w]]
    · have hxPQ : P 0 ≠ Q 0 := fun hx ↦ hPQ (pt_ext hx
        (mul_right_cancel₀ hy0 (by linarith only [hx, hpyP, hpyQ])))
      have hPQy : P 1 * Q 1 * y ^ 2 = (1 + P 0) * (1 + Q 0) := by
        linear_combination (Q 1 * y) * hpyP + (1 + P 0) * hpyQ
      have hP1_1 : P 1 ^ 2 = 1 := by linarith only [hP, hxP3]
      have hQ1_1 : Q 1 ^ 2 = 1 := by linarith only [hQ, hxQ3]
      have hsumPQ : P 0 + Q 0 = -2 := by
        rcases mul_eq_zero.mp (show (P 0 - Q 0) * (P 0 + Q 0 + 2) = 0 by
          linear_combination hxP3 - hxQ3) with u | v <;>
          [exact absurd (sub_eq_zero.mp u) hxPQ; linarith only [v]]
      have hPQ1 : P 1 * Q 1 = -1 := by
        linear_combination (1 / 3 : ℝ) * hPQy - (1 / 3 : ℝ) * (P 1 * Q 1) * hy3 -
          (1 / 3 : ℝ) * hxP3 + (1 / 3 : ℝ) * (1 + P 0) * hsumPQ
      rcases rPQ with u | v | w
      · exact hxPQ u
      · rw [show Q 0 = -2 - P 0 by linarith only [hsumPQ]] at v
        nlinarith only [v, hP1_1, hQ1_1, hPQ1, hxP3]
      · rw [show P 0 = -2 - Q 0 by linarith only [hsumPQ]] at w
        nlinarith only [w, hP1_1, hQ1_1, hPQ1, hxQ3]
  · exact hy3n' hy3
  · exact hy3n' hy3
  · exact hy3n hy3'
  · exact two_leftCircle_lin_pair hPQ hPp1 hQp1 hP hQ rPQ hP1 hQ1
  · have rQP : Q 0 = P 0 ∨ dist Q P ^ 2 = 4 - 4 * Q 0 ∨ dist Q P ^ 2 = 4 - 4 * P 0 := by
      rw [dist_comm]; rcases rPQ with a | b | c <;> tauto
    exact two_leftCircle_lin_quad hQp1 hPp1 hQ_ls hP_ls rQP hy_eqQ hpyQ hqQ hP1
  · exact hy3n hy3'
  · exact two_leftCircle_lin_quad hPp1 hQp1 hP_ls hQ_ls rPQ hy_eqP hpyP hqP hQ1
  · have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0] at hy_eqP; nlinarith only [hqP, hy_eqP]
    exact hPQ (pt_ext (by linarith only [hy_eqP, hy_eqQ])
      (mul_right_cancel₀ hy0 (by linarith only [hy_eqP, hy_eqQ, hpyP, hpyQ])))

private lemma golden_bisector_config {P : EuclideanSpace ℝ (Fin 2)}
    (hP : onLeftStrict P) (hq : P 0 ^ 2 + P 0 - 1 = 0) :
    ∃ j : Fin 4, P ∈ pentagonCenterConfigs ⟨j.val, by omega⟩ ∧
      reflectY P ∈ pentagonCenterConfigs ⟨j.val, by omega⟩ ∧
      ∀ y : ℝ, (P 1 * y = 1 - P 0 ∨ (y ^ 2 = 3 - 4 * P 0 ∧ P 1 * y = 1 - 3 * P 0)) →
        pt 0 y ∈ pentagonCenterConfigs ⟨j.val, by omega⟩ := by
  let cfg (j : Fin 4) := pentagonCenterConfigs ⟨j.val, by omega⟩
  let Goal := ∃ j : Fin 4, P ∈ cfg j ∧ reflectY P ∈ cfg j ∧
    ∀ y : ℝ, (P 1 * y = 1 - P 0 ∨ (y ^ 2 = 3 - 4 * P 0 ∧ P 1 * y = 1 - 3 * P 0)) → pt 0 y ∈ cfg j
  change Goal
  obtain ⟨hP, _⟩ := (onLeftStrict_iff P).mp hP
  have hs := pos_s5; have hsq5 := sq_s5; have hsqp := sq_rp; have hsqm := sq_rm
  have hrpp := pos_rp; have hrmp := pos_rm
  have hx_cases : P 0 = (-Real.sqrt 5 - 1) / 2 ∨ P 0 = (Real.sqrt 5 - 1) / 2 := by
    rcases mul_eq_zero.mp (show (2 * P 0 + 1 + Real.sqrt 5) * (2 * P 0 + 1 - Real.sqrt 5) = 0 by
      nlinarith only [hq, hsq5]) with u | v
    exacts [Or.inl (by linarith only [u]), Or.inr (by linarith only [v])]
  have hbranch : ∀ (j : Fin 4) (x0 y0 r1 r2 : ℝ), P 0 = x0 → P 1 = y0 → y0 ≠ 0 →
      pt x0 y0 ∈ cfg j → pt (-x0) y0 ∈ cfg j →
      y0 * r1 = 1 - x0 → pt 0 r1 ∈ cfg j → y0 * r2 = 1 - 3 * x0 → pt 0 r2 ∈ cfg j → Goal := by
    intro j x0 y0 r1 r2 hx0 hy0 hy0ne hp0 hrefl0 hr1 hmr1 hr2 hmr2
    refine ⟨j, (eq_pt_of hx0 hy0).symm ▸ hp0, ?_, fun y hy ↦ ?_⟩
    · rw [eq_pt_of hx0 hy0, reflectY_pt]; exact hrefl0
    · rcases hy with h1 | ⟨_, h2⟩
      · rw [hx0, hy0] at h1; rwa [mul_left_cancel₀ hy0ne (h1.trans hr1.symm)]
      · rw [hx0, hy0] at h2; rwa [mul_left_cancel₀ hy0ne (h2.trans hr2.symm)]
  have hpair : ∀ (jp jn : Fin 4) (x0 y0 r1 r2 : ℝ), P 0 = x0 → P 1 ^ 2 = y0 ^ 2 → 0 < y0 →
      pt x0 y0 ∈ cfg jp → pt (-x0) y0 ∈ cfg jp →
      y0 * r1 = 1 - x0 → pt 0 r1 ∈ cfg jp → y0 * r2 = 1 - 3 * x0 → pt 0 r2 ∈ cfg jp →
      pt x0 (-y0) ∈ cfg jn → pt (-x0) (-y0) ∈ cfg jn →
      pt 0 (-r1) ∈ cfg jn → pt 0 (-r2) ∈ cfg jn → Goal := by
    intro jp jn x0 y0 r1 r2 hx0 hy0sq hy0p hp1 hrefl1 hr1 hmr1 hr2 hmr2 hp2 hrefl2 hmr1' hmr2'
    rcases mul_eq_zero.mp (show (P 1 - y0) * (P 1 + y0) = 0 by linarith only [hy0sq]) with u | v
    · exact hbranch jp x0 y0 r1 r2 hx0 (by linarith only [u]) (by linarith only [hy0p])
        hp1 hrefl1 hr1 hmr1 hr2 hmr2
    · exact hbranch jn x0 (-y0) (-r1) (-r2) hx0 (by linarith only [v]) (by linarith only [hy0p])
        hp2 hrefl2 (by linear_combination hr1) hmr1' (by linear_combination hr2) hmr2'
  have heq1 : (-Real.sqrt 5 - 1) / 2 = -(Real.sqrt 5 + 1) / 2 := by ring
  have heq2 : -((-Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 + 1) / 2 := by ring
  have heq3 : -((Real.sqrt 5 - 1) / 2) = -(Real.sqrt 5 - 1) / 2 := by ring
  have heq0 : (⟨↑(0 : Fin 4), by omega⟩ : Fin 6) = 0 := rfl
  have heq1' : (⟨↑(1 : Fin 4), by omega⟩ : Fin 6) = 1 := rfl
  have heq2' : (⟨↑(2 : Fin 4), by omega⟩ : Fin 6) = 2 := rfl
  have heq3' : (⟨↑(3 : Fin 4), by omega⟩ : Fin 6) = 3 := rfl
  rcases hx_cases with hxP | hxP
  · exact hpair 0 1 _ (Real.sqrt ((5 + Real.sqrt 5) / 2))
      (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) (Real.sqrt (5 + 2 * Real.sqrt 5)) hxP
      (by rw [hsqp]; nlinarith only [hP, hxP, hsq5]) hrpp
      (by dsimp only [cfg]; rw [heq0, heq1]; simp) (by dsimp only [cfg]; rw [heq0, heq2]; simp)
      (by rw [qp5_eq]; nlinarith only [hxP, hsq5, hsqp]) (by dsimp only [cfg]; rw [heq0]; simp)
      (by rw [qp_eq]; nlinarith only [hxP, hsq5, hsqp]) (by dsimp only [cfg]; rw [heq0]; simp)
      (by dsimp only [cfg]; rw [heq1', heq1]; simp) (by dsimp only [cfg]; rw [heq1', heq2]; simp)
      (by dsimp only [cfg]; rw [heq1']; simp) (by dsimp only [cfg]; rw [heq1']; simp)
  · exact hpair 3 2 _ (Real.sqrt ((5 - Real.sqrt 5) / 2))
      (Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)) (-Real.sqrt (5 - 2 * Real.sqrt 5)) hxP
      (by rw [hsqm]; nlinarith only [hP, hxP, hsq5]) hrmp
      (by dsimp only [cfg]; rw [heq3']; simp) (by dsimp only [cfg]; rw [heq3', heq3]; simp)
      (by rw [qm5_eq]; nlinarith only [hxP, hsq5, hsqm]) (by dsimp only [cfg]; rw [heq3']; simp)
      (by rw [qm_eq]; nlinarith only [hxP, hsq5, hsqm]) (by dsimp only [cfg]; rw [heq3']; simp)
      (by dsimp only [cfg]; rw [heq2']; simp) (by dsimp only [cfg]; rw [heq2', heq3]; simp)
      (by dsimp only [cfg]; rw [heq2']; simp) (by dsimp only [cfg]; rw [heq2']; simp)

private lemma mem_pentagonCenterConfigs_insert_pair (j : Fin 4) {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ pentagonCenterConfigs ⟨j.val, by omega⟩)
    (hQ : Q ∈ pentagonCenterConfigs ⟨j.val, by omega⟩)
    (hR : R ∈ pentagonCenterConfigs ⟨j.val, by omega⟩) :
    {pt (-1) 0, pt 1 0, P, Q, R} ⊆ pentagonCenterConfigs ⟨j.val, by omega⟩ := by
  intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  exacts [by fin_cases j <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
        show (⟨2, by omega⟩ : Fin 6) = 2 by rfl,
        show (⟨3, by omega⟩ : Fin 6) = 3 by rfl,
        pentagonCenterConfigs_zero_eq, pentagonCenterConfigs_one_eq,
        pentagonCenterConfigs_two_eq, pentagonCenterConfigs_three_eq] <;> simp,
    by fin_cases j <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
        show (⟨2, by omega⟩ : Fin 6) = 2 by rfl,
        show (⟨3, by omega⟩ : Fin 6) = 3 by rfl,
        pentagonCenterConfigs_zero_eq, pentagonCenterConfigs_one_eq,
        pentagonCenterConfigs_two_eq, pentagonCenterConfigs_three_eq] <;> simp,
    hP, hQ, hR]

private lemma one_leftCircle_two_bisector {P R₁ R₂ : EuclideanSpace ℝ (Fin 2)}
    (hPR₁ : P ≠ R₁) (hPR₂ : P ≠ R₂) (hR₁R₂ : R₁ ≠ R₂)
    (hPp1 : P ≠ pt 1 0) (hP : onLeftStrict P)
    (hR₁ : onBisectorLocus R₁) (hR₂ : onBisectorLocus R₂)
    (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, R₁, R₂}) :
    ∃ j : Fin 4, {pt (-1) 0, pt 1 0, P, R₁, R₂} ⊆
      pentagonCenterConfigs ⟨j.val, by omega⟩ := by
  obtain ⟨y₁, rfl⟩ : ∃ y, R₁ = pt 0 y := ⟨R₁ 1, eq_pt_of ((onBisectorLocus_iff R₁).mp hR₁) rfl⟩
  obtain ⟨y₂, rfl⟩ : ∃ y, R₂ = pt 0 y := ⟨R₂ 1, eq_pt_of ((onBisectorLocus_iff R₂).mp hR₂) rfl⟩
  have hy12 : y₁ ≠ y₂ := fun h ↦ hR₁R₂ (congrArg (pt 0) h)
  have hm1P : pt (-1) 0 ≠ P := fun h ↦ by
    obtain ⟨hP', _⟩ := (onLeftStrict_iff P).mp hP; rw [← h] at hP'; simp at hP'
  have d1 := leftCircle_bisector_prop hP hPp1
    (hiso (by simp) (by simp) (by simp) hm1P (by simp) hPR₁)
    (hiso (by simp) (by simp) (by simp) hPp1.symm (by simp) hPR₁)
  have d2 := leftCircle_bisector_prop hP hPp1
    (hiso (by simp) (by simp) (by simp) hm1P (by simp) hPR₂)
    (hiso (by simp) (by simp) (by simp) hPp1.symm (by simp) hPR₂)
  have hP' := hP; obtain ⟨hP, _⟩ := (onLeftStrict_iff P).mp hP
  have hPy0 : P 1 ≠ 0 := fun hy0 ↦ by
    rcases mul_eq_zero.mp (show (P 0 - 1) * (P 0 + 3) = 0 by nlinarith only [hP, hy0]) with a | b
    · exact hPp1 (eq_pt_of (by linarith only [a]) hy0)
    · have hx3 : P 0 = -3 := by linarith only [b]
      simp only [leftBisectorRel_iff, hx3, hy0] at d1
      norm_num at d1
  have h1R₁R₂ : 1 + y₁ ^ 2 = (y₁ - y₂) ^ 2 ∨ (y₁ - y₂) ^ 2 = 1 + y₂ ^ 2 ∨
      1 + y₂ ^ 2 = 1 + y₁ ^ 2 := by
    have ht := hiso (mem_insert _ _) (by simp) (by simp) (by simp) (by simp) hR₁R₂
    rw [Set.isIsoscelesTriple_iff_sq, dist_pt_sq, dist_pt_sq, dist_pt_sq] at ht
    simpa [sub_zero, zero_sub] using ht
  have h3_vs_h1 : ∀ a b : ℝ, a ≠ b → a ^ 2 = 3 →
      ((P 0 = -2 ∧ P 1 = a) ∨ ((P 0 + 1) ^ 2 = 3 ∧ P 1 * a = 1 + P 0)) → P 1 * b = 1 - P 0 →
      (1 + a ^ 2 = (a - b) ^ 2 ∨ (a - b) ^ 2 = 1 + b ^ 2 ∨ 1 + b ^ 2 = 1 + a ^ 2) → False := by
    rintro a b hab ha_3 (⟨hxP, hy⟩ | ⟨hx3, hpy⟩) hlin htri
    · have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0] at ha_3; norm_num at ha_3
      rw [hy] at hlin; exact hab (mul_left_cancel₀ ha0 (by linarith only [ha_3, hlin, hxP]))
    · have hP1sq : P 1 ^ 2 = 1 := by linarith only [hP, hx3]
      have hbsq : b ^ 2 = (1 - P 0) ^ 2 := by
        calc b ^ 2 = P 1 ^ 2 * b ^ 2 := by rw [hP1sq, one_mul]
          _ = (P 1 * b) ^ 2 := by ring
          _ = (1 - P 0) ^ 2 := by rw [hlin]
      have habprod : a * b = 1 - P 0 ^ 2 := by
        linear_combination (P 1 * b) * hpy + (1 + P 0) * hlin - (a * b) * hP1sq
      rcases htri with u | u | u <;> nlinarith only [u, ha_3, hbsq, habprod, hx3, hab]
  have hq_and_y : P 0 ^ 2 + P 0 - 1 = 0 ∧
      (P 1 * y₁ = 1 - P 0 ∨ (y₁ ^ 2 = 3 - 4 * P 0 ∧ P 1 * y₁ = 1 - 3 * P 0)) ∧
      (P 1 * y₂ = 1 - P 0 ∨ (y₂ ^ 2 = 3 - 4 * P 0 ∧ P 1 * y₂ = 1 - 3 * P 0)) := by
    rw [leftBisectorRel_iff] at d1 d2
    rcases d1 with ⟨hy1_3, c1⟩ | ⟨_, h1⟩ | ⟨_, hy1_e, hp1v, hq1⟩ <;>
      rcases d2 with ⟨hy2_3, c2⟩ | ⟨_, h2⟩ | ⟨_, hy2_e, hp2v, hq2⟩
    · exfalso
      have hy21 : y₂ = -y₁ := by
        rcases mul_eq_zero.mp (show (y₂ - y₁) * (y₂ + y₁) = 0 by nlinarith only [hy1_3, hy2_3])
          with u | v <;> [exact absurd (by linarith only [u]) hy12; linarith only [v]]
      rcases c1 with c1a | c1b <;> rcases c2 with c2a | c2b
      · exact hy12 (c1a.2.symm.trans c2a.2)
      · rw [c1a.1, c1a.2, hy21] at c2b; nlinarith only [hy1_3, c2b.2]
      · rw [c2a.1, c2a.2, hy21] at c1b; nlinarith only [hy1_3, c1b.2]
      · rw [hy21] at c2b; nlinarith only [c1b.1, c1b.2, c2b.2]
    · exfalso; exact h3_vs_h1 y₁ y₂ hy12 hy1_3 c1 h2 h1R₁R₂
    · exfalso; rcases c1 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> nlinarith only [hy1_3, hy2_e, hq2, hx]
    · exfalso; refine h3_vs_h1 y₂ y₁ hy12.symm hy2_3 c2 h1 ?_
      rcases h1R₁R₂ with u | u | u
      exacts [Or.inr (Or.inl (by linear_combination -u)),
        Or.inl (by linear_combination -u), Or.inr (Or.inr u.symm)]
    · exfalso; exact hy12 (mul_left_cancel₀ hPy0 (by linarith only [h1, h2]))
    · exact ⟨hq2, Or.inl h1, Or.inr ⟨hy2_e, hp2v⟩⟩
    · exfalso; rcases c2 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> nlinarith only [hy2_3, hy1_e, hq1, hx]
    · exact ⟨hq1, Or.inr ⟨hy1_e, hp1v⟩, Or.inl h2⟩
    · exfalso; exact hy12 (mul_left_cancel₀ hPy0 (by linarith only [hp1v, hp2v]))
  obtain ⟨hq, hy1_ok, hy2_ok⟩ := hq_and_y
  obtain ⟨j, hPin, _, hY⟩ := golden_bisector_config hP' hq
  exact ⟨j, mem_pentagonCenterConfigs_insert_pair j hPin (hY y₁ hy1_ok) (hY y₂ hy2_ok)⟩

private lemma two_leftCircle_one_rightCircle_impossible {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPp1 : P ≠ pt 1 0) (hQp1 : Q ≠ pt 1 0) (hRm1 : R ≠ pt (-1) 0)
    (hP : onLeftStrict P) (hQ : onLeftStrict Q) (hR : onRightStrict R)
    (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, Q, R}) : False := by
  have hm1P : pt (-1) 0 ≠ P := fun h ↦ by
    obtain ⟨hP', _⟩ := (onLeftStrict_iff P).mp hP; rw [← h] at hP'; simp at hP'
  have hm1Q : pt (-1) 0 ≠ Q := fun h ↦ by
    obtain ⟨hQ', _⟩ := (onLeftStrict_iff Q).mp hQ; rw [← h] at hQ'; simp at hQ'
  have hp1R : pt 1 0 ≠ R := fun h ↦ by
    obtain ⟨hR', _⟩ := (onRightStrict_iff R).mp hR; rw [← h] at hR'; simp at hR'
  have dP := leftCircle_rightCircle_prop hP hR hPp1 hRm1
    (hiso (by simp) (by simp) (by simp) hm1P hRm1.symm hPR)
    (hiso (by simp) (by simp) (by simp) hPp1.symm hp1R hPR)
  have dQ := leftCircle_rightCircle_prop hQ hR hQp1 hRm1
    (hiso (by simp) (by simp) (by simp) hm1Q hRm1.symm hQR)
    (hiso (by simp) (by simp) (by simp) hQp1.symm hp1R hQR)
  have rPQ := leftCircle_pair_rel hP hQ (hiso (by simp) (by simp) (by simp) hPp1.symm hQp1.symm hPQ)
  rw [dist_sq_eq_coord] at rPQ
  rcases dP with ⟨hxP, hyP⟩ | ⟨hxP, hyP, hqP⟩ <;> rcases dQ with ⟨hxQ, hyQ⟩ | ⟨hxQ, hyQ, hqQ⟩
  exacts [hPQ (pt_ext (by linarith only [hxP, hxQ]) (by linarith only [hyP, hyQ])),
    by have hPQ0 : P 0 = -Q 0 - 2 := by linarith only [hxP, hxQ]
       have hPQ1 : P 1 = Q 1 := by linarith only [hyP, hyQ]
       rw [hPQ0, hPQ1] at rPQ
       rcases rPQ with z | z | z <;> nlinarith only [hqQ, z],
    by have hQP0 : Q 0 = -P 0 - 2 := by linarith only [hxP, hxQ]
       have hQP1 : Q 1 = P 1 := by linarith only [hyP, hyQ]
       rw [hQP0, hQP1] at rPQ
       rcases rPQ with z | z | z <;> nlinarith only [hqP, z],
    hPQ (pt_ext (by linarith only [hxP, hxQ]) (by linarith only [hyP, hyQ]))]

private lemma mixed_bisector_left_right {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPp1 : P ≠ pt 1 0) (hQm1 : Q ≠ pt (-1) 0)
    (hP : onLeftStrict P) (hQ : onRightStrict Q) (hR : onBisectorLocus R)
    (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, Q, R}) :
    {pt (-1) 0, pt 1 0, P, Q, R} = diceFiveConfigs 1 ∨
      {pt (-1) 0, pt 1 0, P, Q, R} = diceFiveConfigs 2 ∨
      ∃ j : Fin 4, {pt (-1) 0, pt 1 0, P, Q, R} ⊆
        pentagonCenterConfigs ⟨j.val, by omega⟩ := by
  obtain ⟨y, rfl⟩ : ∃ y, R = pt 0 y := ⟨R 1, eq_pt_of ((onBisectorLocus_iff R).mp hR) rfl⟩
  have hm1P : pt (-1) 0 ≠ P := fun h ↦ by
    obtain ⟨hP', _⟩ := (onLeftStrict_iff P).mp hP; rw [← h] at hP'; simp at hP'
  have hp1Q : pt 1 0 ≠ Q := fun h ↦ by
    obtain ⟨hQ', _⟩ := (onRightStrict_iff Q).mp hQ; rw [← h] at hQ'; simp at hQ'
  have dPQ := leftCircle_rightCircle_prop hP hQ hPp1 hQm1
    (hiso (by simp) (by simp) (by simp) hm1P hQm1.symm hPQ)
    (hiso (by simp) (by simp) (by simp) hPp1.symm hp1Q hPQ)
  have dPR := leftCircle_bisector_prop hP hPp1
    (hiso (by simp) (by simp) (by simp) hm1P (by simp) hPR)
    (hiso (by simp) (by simp) (by simp) hPp1.symm (by simp) hPR)
  have hrefl_pt : ∀ x : ℝ, reflectY (pt x 0) = pt (-x) 0 := fun _ ↦ rfl
  have hrefl_y : reflectY (pt 0 y) = pt 0 y := by simp [reflectY]
  have hQp1' : reflectY Q ≠ pt 1 0 := fun h ↦ hQm1 (by
    have := congrArg reflectY h; rwa [reflectY_involutive, hrefl_pt] at this)
  have hmQ : IsIsoscelesTriple (pt (-1) 0) (reflectY Q) (pt 0 y) := by
    have ht := isIsoscelesTriple_reflectY (hiso (by simp) (by simp) (by simp) hp1Q (by simp) hQR)
    rwa [hrefl_pt, hrefl_y] at ht
  have hpQ : IsIsoscelesTriple (pt 1 0) (reflectY Q) (pt 0 y) := by
    have ht := isIsoscelesTriple_reflectY
      (hiso (by simp) (by simp) (by simp) hQm1.symm (by simp) hQR)
    rwa [hrefl_pt, hrefl_y, neg_neg] at ht
  have dQR := leftCircle_bisector_prop (onLeftStrict_reflectY.mpr hQ) hQp1' hmQ hpQ
  simp only [reflectY] at dQR
  have hP' := hP
  obtain ⟨hP, hxP_ne0⟩ := (onLeftStrict_iff P).mp hP
  obtain ⟨hQ, hxQ_ne0⟩ := (onRightStrict_iff Q).mp hQ
  have hQ_refl_eq : (-Q 0 + 1) ^ 2 + Q 1 ^ 2 = 4 := by linear_combination hQ
  rcases dPQ with ⟨hxQ, hyQ⟩ | ⟨hxQ, hyQ, hq⟩
  · have hPQR := hiso (by simp) (by simp) (by simp) hPQ hPR hQR
    rw [Set.isIsoscelesTriple_iff_sq, dist_sq_eq_coord, dist_sq_eq_coord, dist_sq_eq_coord,
      hxQ, hyQ] at hPQR
    simp only [pt_zero, pt_one] at hPQR; ring_nf at hPQR
    by_cases hxPm1 : P 0 = -1
    · have hy_of : ∀ s : ℝ, P 1 = 2 * s → y = s := fun s hyP ↦ by
        have hP' := hP; rw [hxPm1, hyP] at hP'
        have hs2 : s ^ 2 = 1 := by nlinarith only [hP']
        rw [leftBisectorRel_iff] at dPR
        rcases dPR with ⟨_, ⟨hx2, _⟩ | ⟨hx3, _⟩⟩ | ⟨_, h1⟩ | ⟨_, _, _, hqP⟩
        exacts [by nlinarith only [hxPm1, hx2], by nlinarith only [hxPm1, hx3],
          by rw [hxPm1, hyP] at h1; have hsy : s * y = 1 := by linarith only [h1]
             linear_combination s * hsy - y * hs2, by nlinarith only [hxPm1, hqP]]
      rcases mul_eq_zero.mp
          (show (P 1 - 2) * (P 1 + 2) = 0 by nlinarith only [hP, hxPm1]) with u | v
      · have hyP : P 1 = 2 := by linarith only [u]
        left; rw [eq_pt_of hxPm1 hyP, eq_pt_of (by linarith only [hxQ, hxPm1] : Q 0 = 1)
          (by linarith only [hyQ, hyP] : Q 1 = 2), hy_of 1 (by linarith only [hyP])]
        rw [diceFiveConfigs_one_eq]; exact (set5_perm_bis _ _ _ _ _).symm
      · have hyP : P 1 = -2 := by linarith only [v]
        right; left; rw [eq_pt_of hxPm1 hyP, eq_pt_of (by linarith only [hxQ, hxPm1] : Q 0 = 1)
          (by linarith only [hyQ, hyP] : Q 1 = -2), hy_of (-1) (by linarith only [hyP])]
        rw [diceFiveConfigs_two_eq]; exact (set5_perm_bis _ _ _ _ _).symm
    · exfalso
      have hlin : y ^ 2 - 2 * P 1 * y = 2 * P 0 + 1 ∨ y ^ 2 - 2 * P 1 * y = -2 * P 0 - 3 := by
        rcases hPQR with u | v | w
        exacts [Or.inr (by linarith only [u, hP]), absurd (by linarith only [v]) hxPm1,
          Or.inl (by linarith only [w, hP])]
      have hsym_imp : ∀ (A0 A1 B0 B1 : ℝ), A0 ≠ 0 → B0 ≠ 0 →
          (A0 + 1) ^ 2 + A1 ^ 2 = 4 → (B0 + 1) ^ 2 + B1 ^ 2 = 4 →
          B0 = -(A0 + 2) → B1 = A1 → y ^ 2 - 2 * A1 * y = -2 * B0 - 3 →
          leftBisectorRel (pt A0 A1) y → leftBisectorRel (pt B0 B1) y → False := by
        intro A0 A1 B0 B1 hA0ne0 hB0ne0 hA hB hBA0 hBA1 hline dA dB
        simp only [leftBisectorRel_iff, pt_zero, pt_one] at dA dB
        have hy_lin_sq : ∀ (u v : ℝ), u * y = v → u ^ 2 * y ^ 2 = v ^ 2 :=
          fun u v h ↦ by linear_combination (u * y + v) * h
        rcases dA with ⟨hy3, cA⟩ | ⟨hy3n, hA1⟩ | ⟨hy3n, hy_eq, hpy, hq⟩
        · rcases cA with ⟨hA0, _⟩ | ⟨hA3, v⟩
          · exact hB0ne0 (by linarith only [hBA0, hA0])
          · have := hy_lin_sq A1 (1 + A0) v; nlinarith only [hA, hy3, hA3, v, hline, hBA0, this]
        · exact hy3n (by linarith only [hBA0, hline, hA1])
        · rcases dB with ⟨hy3, cB⟩ | ⟨_, hB1⟩ | ⟨_, _, _, hq2⟩
          · rcases cB with ⟨hx, _⟩ | ⟨hx, _⟩ <;> nlinarith only [hBA0, hq, hx]
          · have hA1sq := hy_lin_sq A1 (1 - 3 * A0) hpy; have hB1sq := hy_lin_sq B1 (1 - B0) hB1
            nlinarith only [hA, hB, hBA0, hBA1, hy_eq, hq, hA1sq, hB1sq]
          · rw [hBA0] at hq2; nlinarith only [hq, hq2]
      have dPR' : leftBisectorRel (pt (P 0) (P 1)) y := by
        simpa only [leftBisectorRel_iff, pt_zero, pt_one] using dPR
      have dQR' : leftBisectorRel (pt (-Q 0) (Q 1)) y := by
        simpa only [leftBisectorRel_iff, pt_zero, pt_one] using dQR
      rcases hlin with hl | hr
      · exact hsym_imp (P 0) (P 1) (-Q 0) (Q 1) hxP_ne0 (neg_ne_zero.mpr hxQ_ne0)
          hP hQ_refl_eq (by linarith only [hxQ]) hyQ (by linarith only [hl, hxQ]) dPR' dQR'
      · exact hsym_imp (-Q 0) (Q 1) (P 0) (P 1) (neg_ne_zero.mpr hxQ_ne0) hxP_ne0
          hQ_refl_eq hP (by linarith only [hxQ]) hyQ.symm (by rw [hyQ]; exact hr) dQR' dPR'
  · right; right
    have h12 : P 1 * y = 1 - P 0 ∨ (y ^ 2 = 3 - 4 * P 0 ∧ P 1 * y = 1 - 3 * P 0) := by
      rw [leftBisectorRel_iff] at dPR
      rcases dPR with ⟨_, ⟨hx2, _⟩ | ⟨hx3, _⟩⟩ | ⟨_, h1⟩ | ⟨_, hy_eq, hpy, _⟩
      exacts [by exfalso; nlinarith only [hq, hx2], by exfalso; nlinarith only [hq, hx3],
        Or.inl h1, Or.inr ⟨hy_eq, hpy⟩]
    obtain ⟨j, hPin, hQin, hY⟩ := golden_bisector_config hP' hq
    exact ⟨j, mem_pentagonCenterConfigs_insert_pair j hPin
      ((pt_ext hxQ hyQ : Q = reflectY P).symm ▸ hQin) (hY y h12)⟩

private def isCanonPattern (P Q R : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (onBisectorLocus P ∧ onBisectorLocus Q ∧ onBisectorLocus R) ∨
  (onLeftStrict P ∧ onBisectorLocus Q ∧ onBisectorLocus R) ∨
  (onLeftStrict P ∧ onLeftStrict Q ∧ onBisectorLocus R) ∨
  (onLeftStrict P ∧ onRightStrict Q ∧ onBisectorLocus R) ∨
  (onLeftStrict P ∧ onLeftStrict Q ∧ onLeftStrict R) ∨
  (onLeftStrict P ∧ onLeftStrict Q ∧ onRightStrict R)

private def isClassifiedFiveSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ i : Fin 5, S = diceFiveConfigs i) ∨ (∃ j : Fin 6, S ⊆ pentagonCenterConfigs j)

private lemma canon_classify {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPp1 : P ≠ pt 1 0) (hQp1 : Q ≠ pt 1 0) (hRp1 : R ≠ pt 1 0)
    (hQm1 : Q ≠ pt (-1) 0) (hRm1 : R ≠ pt (-1) 0)
    (hs : IsIsoscelesSet {pt (-1) 0, pt 1 0, P, Q, R}) (hpat : isCanonPattern P Q R) :
    isClassifiedFiveSet {pt (-1) 0, pt 1 0, P, Q, R} := by
  rcases hpat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨0, triple_on_bisector hPQ hPR hQR h1 h2 h3 hs⟩
  · obtain ⟨j, hj⟩ := one_leftCircle_two_bisector hPQ hPR hQR hPp1 h1 h2 h3 hs
    exact Or.inr ⟨⟨j.val, by omega⟩, hj⟩
  · exact absurd hs (two_leftCircle_one_bisector_impossible hPQ hPR hQR hPp1 hQp1 h1 h2 h3)
  · rcases mixed_bisector_left_right hPQ hPR hQR hPp1 hQm1 h1 h2 h3 hs with c1 | c2 | ⟨j, hj⟩
    exacts [Or.inl ⟨1, c1⟩, Or.inl ⟨2, c2⟩, Or.inr ⟨⟨j.val, by omega⟩, hj⟩]
  · rcases triple_on_leftCircle hPQ hPR hQR hPp1 hQp1 hRp1 h1 h2 h3 hs with c1 | c2
    exacts [Or.inl ⟨3, c1⟩, Or.inr ⟨4, c2⟩]
  · exact absurd hs (two_leftCircle_one_rightCircle_impossible hPQ hPR hQR hPp1 hQp1 hRm1 h1 h2 h3)

private lemma reflect_classified {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hres : isClassifiedFiveSet {pt (-1) 0, pt 1 0, reflectY P, reflectY Q, reflectY R}) :
    isClassifiedFiveSet {pt (-1) 0, pt 1 0, P, Q, R} := by
  have himg : reflectY '' {pt (-1) 0, pt 1 0, reflectY P, reflectY Q, reflectY R} =
      {pt (-1) 0, pt 1 0, P, Q, R} := by
    simp only [Set.image_insert_eq, Set.image_singleton,
      show reflectY (pt (-1) 0) = pt 1 0 by simp [reflectY],
      show reflectY (pt 1 0) = pt (-1) 0 by simp [reflectY], reflectY_involutive]
    exact set5_swap12 _ _ _ _ _
  nth_rw 1 [← himg]
  rcases hres with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]; fin_cases i <;> dsimp only
    · exact Or.inl ⟨0, by
        rw [Fin.zero_eta, diceFiveConfigs_zero_eq]
        simp only [Set.image_insert_eq, Set.image_singleton, reflectY_pt, neg_zero]
        norm_num; exact set5_swap12 _ _ _ _ _⟩
    · exact Or.inl ⟨1, by
        rw [show (⟨1, by decide⟩ : Fin 5) = 1 by rfl, diceFiveConfigs_one_eq]
        simp only [Set.image_insert_eq, Set.image_singleton, reflectY_pt, neg_zero]; norm_num
        exact (set5_swap12 _ _ _ _ _).trans (set5_swap45 _ _ _ _ _)⟩
    · exact Or.inl ⟨2, by
        rw [show (⟨2, by decide⟩ : Fin 5) = 2 by rfl, diceFiveConfigs_two_eq]
        simp only [Set.image_insert_eq, Set.image_singleton, reflectY_pt, neg_zero]; norm_num
        exact (set5_swap12 _ _ _ _ _).trans (set5_swap45 _ _ _ _ _)⟩
    · exact Or.inl ⟨4, by
        rw [show (⟨3, by decide⟩ : Fin 5) = 3 by rfl, diceFiveConfigs_three_eq,
          diceFiveConfigs_four_eq]
        simp only [Set.image_insert_eq, Set.image_singleton, reflectY_pt]; norm_num
        exact set5_swap12 _ _ _ _ _⟩
    · exact Or.inl ⟨3, by
        rw [show (⟨4, by decide⟩ : Fin 5) = 4 by rfl, diceFiveConfigs_four_eq,
          diceFiveConfigs_three_eq]
        simp only [Set.image_insert_eq, Set.image_singleton, reflectY_pt]; norm_num
        exact set5_swap12 _ _ _ _ _⟩
  · have hsub := image_mono (f := reflectY) hj
    have h45 : reflectY '' pentagonCenterConfigs 4 = pentagonCenterConfigs 5 := by
      ext p
      simp only [pentagonCenterConfigs_four_eq, pentagonCenterConfigs_five_eq,
        Set.image_insert_eq, Set.image_singleton, reflectY_pt, mem_insert_iff, mem_singleton_iff]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring))
      · exact Or.inl (by rw [pt_inj]; constructor <;> ring)
      · exact Or.inr (Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [pt_inj]; constructor <;> ring)))))
      · exact Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring))
      · exact Or.inl (by rw [pt_inj]; constructor <;> ring)
      · exact Or.inr (Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [pt_inj]; constructor <;> ring)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [pt_inj]; constructor <;> ring)))))
    have h54 : reflectY '' pentagonCenterConfigs 5 = pentagonCenterConfigs 4 := by
      rw [← h45, ← Set.image_comp]
      simp [reflectY_involutive]
    fin_cases j <;> dsimp only at hsub
    exacts [Or.inr ⟨0, hsub.trans (reflectY_pentagonCenterConfigs_zero_three 0).subset⟩,
      Or.inr ⟨1, hsub.trans (reflectY_pentagonCenterConfigs_zero_three 1).subset⟩,
      Or.inr ⟨2, hsub.trans (reflectY_pentagonCenterConfigs_zero_three 2).subset⟩,
      Or.inr ⟨3, hsub.trans (reflectY_pentagonCenterConfigs_zero_three 3).subset⟩,
      Or.inr ⟨5, hsub.trans h45.subset⟩,
      Or.inr ⟨4, hsub.trans h54.subset⟩]

private def distinctFive (P Q R : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ P ≠ pt (-1) 0 ∧ P ≠ pt 1 0 ∧ Q ≠ pt (-1) 0 ∧ Q ≠ pt 1 0 ∧
    R ≠ pt (-1) 0 ∧ R ≠ pt 1 0
private lemma distinctFive.swap34 {P Q R : EuclideanSpace ℝ (Fin 2)} (h : distinctFive P Q R) :
    distinctFive Q P R := ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.1,
  h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
private lemma distinctFive.swap45 {P Q R : EuclideanSpace ℝ (Fin 2)} (h : distinctFive P Q R) :
    distinctFive P R Q := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
  h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private lemma classify_three_extra {A B C : EuclideanSpace ℝ (Fin 2)}
    (hd : distinctFive A B C) (hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, A, B, C}) :
    isClassifiedFiveSet {pt (-1) 0, pt 1 0, A, B, C} := by
  let set5 P Q R : Set (EuclideanSpace ℝ (Fin 2)) := {pt (-1) 0, pt 1 0, P, Q, R}
  let S0 := set5 A B C
  have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have refl_m1_eq : reflectY (pt (-1) 0) = pt 1 0 := by simp [reflectY]
  have refl_p1_eq : reflectY (pt 1 0) = pt (-1) 0 := by simp [reflectY]
  let rL {X} (h : onRightStrict X) := onLeftStrict_reflectY.mpr h
  let rR {X} (h : onLeftStrict X) := onLeftStrict_reflectY.mp (by rwa [reflectY_involutive])
  let rB {X} (h : onBisectorLocus X) := onBisectorLocus_reflectY.mpr h
  let s34 P Q R := set5_swap34 (pt (-1) 0) (pt 1 0) P Q R
  let s45 P Q R := set5_swap45 (pt (-1) 0) (pt 1 0) P Q R
  let p2 {P Q R} h1 h2 h3 : isCanonPattern P Q R := Or.inr (Or.inl ⟨h1, h2, h3⟩)
  let p1L {P Q R} h1 h2 h3 : isCanonPattern P Q R := Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  let p1R {P Q R} h1 h2 h3 : isCanonPattern P Q R := Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
  let p0L {P Q R} h1 h2 h3 : isCanonPattern P Q R :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
  let p0R {P Q R} h1 h2 h3 : isCanonPattern P Q R :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
  have run_perm : ∀ {P Q R}, set5 P Q R = S0 → distinctFive P Q R →
      isCanonPattern P Q R → isClassifiedFiveSet S0 := by
    rintro P Q R heq ⟨hPQ, hPR, hQR, _, hPp1, hQm1, hQp1, hRm1, hRp1⟩ hpat
    dsimp only [set5] at heq
    rw [← heq]
    exact canon_classify hPQ hPR hQR hPp1 hQp1 hRp1 hQm1 hRm1 (by rw [heq]; exact hiso) hpat
  have run_refl : ∀ {P Q R}, set5 P Q R = S0 → distinctFive P Q R →
      isCanonPattern (reflectY P) (reflectY Q) (reflectY R) → isClassifiedFiveSet S0 := by
    rintro P Q R heq ⟨hPQ, hPR, hQR, hPm1, _, hQm1, hQp1, hRm1, hRp1⟩ hpat
    have iso_r : IsIsoscelesSet (set5 (reflectY P) (reflectY Q) (reflectY R)) := by
      convert (show IsIsoscelesSet (set5 P Q R) by rw [heq]; exact hiso).of_areSimilar
        (areSimilar_image_reflectY (set5 P Q R)) using 1
      simp only [set5, Set.image_insert_eq, Set.image_singleton, refl_m1_eq, refl_p1_eq]
      exact set5_swap12 _ _ _ _ _
    have hinj := isometry_reflectY.injective
    dsimp only [set5] at heq
    rw [← heq]; exact reflect_classified (canon_classify
      (fun h ↦ hPQ (hinj h)) (fun h ↦ hPR (hinj h)) (fun h ↦ hQR (hinj h))
      (fun h ↦ hPm1 (hinj (h.trans refl_m1_eq.symm)))
      (fun h ↦ hQm1 (hinj (h.trans refl_m1_eq.symm)))
      (fun h ↦ hRm1 (hinj (h.trans refl_m1_eq.symm)))
      (fun h ↦ hQp1 (hinj (h.trans refl_p1_eq.symm)))
      (fun h ↦ hRp1 (hinj (h.trans refl_p1_eq.symm))) iso_r hpat)
  have h2c : ∀ P Q R, set5 P Q R = S0 → distinctFive P Q R →
      (onLeftStrict P ∨ onRightStrict P) → onBisectorLocus Q → onBisectorLocus R →
      isClassifiedFiveSet S0 := fun P Q R heq hd hP hQ hR ↦ hP.elim
    (fun h ↦ run_perm heq hd (p2 h hQ hR)) (fun h ↦ run_refl heq hd (p2 (rL h) (rB hQ) (rB hR)))
  have h1c : ∀ P Q R, set5 P Q R = S0 → distinctFive P Q R →
      (onLeftStrict P ∨ onRightStrict P) → (onLeftStrict Q ∨ onRightStrict Q) →
      onBisectorLocus R → isClassifiedFiveSet S0 := fun P Q R heq hd hP hQ hR ↦ by
    rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
    exacts [run_perm heq hd (p1L hP1 hQ1 hR), run_perm heq hd (p1R hP1 hQ2 hR),
      run_perm ((s34 Q P R).trans heq) hd.swap34 (p1R hQ1 hP2 hR),
      run_refl heq hd (p1L (rL hP2) (rL hQ2) (rB hR))]
  have h0c : ∀ P Q R, set5 P Q R = S0 → distinctFive P Q R →
      (onLeftStrict P ∨ onRightStrict P) → (onLeftStrict Q ∨ onRightStrict Q) →
      (onLeftStrict R ∨ onRightStrict R) → isClassifiedFiveSet S0 := fun P Q R heq hd hP hQ hR ↦ by
    rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2 <;> rcases hR with hR1 | hR2
    exacts [run_perm heq hd (p0L hP1 hQ1 hR1), run_perm heq hd (p0R hP1 hQ1 hR2),
      run_perm ((s45 P R Q).trans heq) hd.swap45 (p0R hP1 hR1 hQ2),
      run_refl ((s45 Q R P).trans ((s34 Q P R).trans heq)) hd.swap34.swap45
        (p0R (rL hQ2) (rL hR2) (rR hP1)),
      run_perm ((s45 Q R P).trans ((s34 Q P R).trans heq)) hd.swap34.swap45 (p0R hQ1 hR1 hP2),
      run_refl ((s45 P R Q).trans heq) hd.swap45 (p0R (rL hP2) (rL hR2) (rR hQ1)),
      run_refl heq hd (p0R (rL hP2) (rL hQ2) (rR hR1)),
      run_refl heq hd (p0L (rL hP2) (rL hQ2) (rL hR2))]
  have ⟨_, _, _, hAm1, hAp1, hBm1, hBp1, hCm1, hCp1⟩ := hd
  let loc {X} (hX : X ∈ S0) hm hp :=
    locus_of_isosceles_base (hiso (by simp) (by simp) hX hm1p1 hm hp)
  rcases loc (by simp [S0, set5]) hAm1.symm hAp1.symm with hAL | hAS <;>
    rcases loc (by simp [S0, set5]) hBm1.symm hBp1.symm with hBL | hBS <;>
    rcases loc (by simp [S0, set5]) hCm1.symm hCp1.symm with hCL | hCS
  exacts [run_perm rfl hd (Or.inl ⟨hAL, hBL, hCL⟩),
    h2c C A B ((s45 A B C).trans (s34 A C B)).symm hd.swap45.swap34 hCS hAL hBL,
    h2c B A C (s34 A B C).symm hd.swap34 hBS hAL hCL,
    h1c B C A ((s34 A B C).trans (s45 B A C)).symm hd.swap34.swap45 hBS hCS hAL,
    h2c A B C rfl hd hAS hBL hCL, h1c A C B (s45 A B C).symm hd.swap45 hAS hCS hBL,
    h1c A B C rfl hd hAS hBS hCL, h0c A B C rfl hd hAS hBS hCS]

/-- **Classification of five-point normalized planar isosceles sets** (Section 3, line 177):
every five-point planar isosceles point set `S'` containing `(-1, 0)` and `(1, 0)` is either one
of the five $\dice{5}$ configurations `diceFiveConfigs i` or a subset of one of the six
regular-pentagon-with-center configurations `pentagonCenterConfigs j`. -/
theorem normalized_five_point_classification {S' : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S'.Finite) (hcard : S'.ncard = 5) (hm1 : pt (-1) 0 ∈ S') (hp1 : pt 1 0 ∈ S')
    (hiso : IsIsoscelesSet S') :
    (∃ i : Fin 5, S' = diceFiveConfigs i) ∨
      (∃ j : Fin 6, S' ⊆ pentagonCenterConfigs j) := by
  have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have hsub : ({pt (-1) 0, pt 1 0} : Set _) ⊆ S' := by rintro x (rfl | rfl) <;> assumption
  have hdiff_card : (S' \ {pt (-1) 0, pt 1 0}).ncard = 3 := by
    have h1 := ncard_sdiff_add_ncard_of_subset hsub hfin; rw [ncard_pair hm1p1, hcard] at h1
    omega
  obtain ⟨A, B, C, hAB, hAC, hBC, hdiff_eq⟩ := Set.ncard_eq_three.mp hdiff_card
  have hnot : ∀ X ∈ ({A, B, C} : Set _), ∀ p ∈ ({pt (-1) 0, pt 1 0} : Set _), X ≠ p :=
    fun X hX p hp h ↦ (hdiff_eq ▸ hX).2 (h ▸ hp)
  rw [← union_sdiff_cancel hsub, hdiff_eq,
    show {pt (-1) 0, pt 1 0} ∪ ({A, B, C} : Set _) = {pt (-1) 0, pt 1 0, A, B, C} by
      ext; simp; tauto] at hiso ⊢
  exact classify_three_extra ⟨hAB, hAC, hBC, hnot A (by simp) _ (by simp),
    hnot A (by simp) _ (by simp), hnot B (by simp) _ (by simp), hnot B (by simp) _ (by simp),
    hnot C (by simp) _ (by simp), hnot C (by simp) _ (by simp)⟩ hiso

end Papers.arxiv_2412_05190
