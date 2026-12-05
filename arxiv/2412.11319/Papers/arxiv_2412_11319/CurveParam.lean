module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11319.ProuhetThueMorse

/-!
# Rational Parametrization and Integral Points of the Zero-Locus Curves `C_i`

This module formalizes the rationality over `ℚ` of the plane curves `C_i : d_i(a, b) = 0` from the
final sentence of Remark 3.3 (`Binary_meet_Fibonacci.tex:259`,
`arXiv:2412.11319v2`) and the integral zero-locus classification `C_6(ℤ) = {(0, 0)}` (line 256).

Setting `b = t * a ^ 2` linearizes `metaFibBaseSeq a b (i + 1)` in `a` after factoring out `a ^ i`:
`metaFibBaseSeq a (t * a ^ 2) (i + 1) = a ^ i * (F_{i+1}(t) + a * t * F_i(t))`, where
`F_0(t) = 0`, `F_1(t) = 1`, `F_{k+2}(t) = F_{k+1}(t) + t * F_k(t)` (`curveParamPoly`). Solving for
`a` yields an explicit rational bijection `curveParamMap i : t ↦ (a_i(t), t * a_i(t)^2)` with
rational inverse `(a, b) ↦ b / a ^ 2` between `{t : ℚ | t * F_i(t) ≠ 0 ∧ F_{i+1}(t) ≠ 0}` and the
open locus `{(a, b) ∈ ℚ² | a ≠ 0 ∧ d_i(a, b) = 0}` for every `i ≥ 1`, and in particular for every
curve `C_1, ..., C_6` defined by `ptmAuxPoly`. An elementary divisibility argument also shows
`C_6(ℤ) = {(0, 0)}` (`eval_ptmAuxPoly_seven_eq_zero_iff`).

## Main declarations

* `curveParamPoly`: auxiliary polynomial sequence `F_k(t)` governing the substitution
  `b = t * a ^ 2`.
* `metaFibBaseSeq_mul_sq`: universal factorization
  `metaFibBaseSeq a (t * a ^ 2) (i + 1) = a ^ i * (F_{i+1}(t) + a * t * F_i(t))` over any
  commutative ring.
* `curveParamMap`, `metaFibBaseSeq_curveParamMap`, `curveParamMap_bijOn_and_invOn`: explicit
  rational parametrization of `metaFibBaseSeq a b (i + 1) = 0` over `ℚ` and its mutual rational
  inverse `(a, b) ↦ b / a ^ 2` for every `i ≥ 1`.
* `ptmAuxPoly_curveParamMap_bijOn`: specialization to each PTM curve `C_i : d_i(a, b) = 0`
  (`1 ≤ i ≤ 6`, indexed by `k = i + 1 : Fin 8` with `2 ≤ k.1`).
* `eval_ptmAuxPoly_seven_eq_zero_iff`: exact integer zero locus `C_6(ℤ) = {(0, 0)}` of
  `d_6(a, b) = 0`.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 3
  `\label{sec:PTM}`, Remark 3.3, lines 256 and 259.

## Formalization notes

* At `i = 6` (`Binary_meet_Fibonacci.tex:256`, `arXiv:2412.11319v2`), Remark 3.3 cites Runge's
  method for `C_6(ℤ) = {(0, 0)}` and omits the details; `eval_ptmAuxPoly_seven_eq_zero_iff`
  establishes `C_6(ℤ) = {(0, 0)}` directly via integer divisibility.
-/

public section

namespace Papers.arxiv_2412_11319

/-- Auxiliary polynomial sequence `F_0(t) = 0`, `F_1(t) = 1`, `F_{k+2}(t) = F_{k+1}(t) + t F_k(t)`
governing the substitution `b = t * a ^ 2` in `metaFibBaseSeq a b (i + 1)`. -/
def curveParamPoly {R : Type*} [CommRing R] (t : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | k + 2 => curveParamPoly t (k + 1) + t * curveParamPoly t k

/-- Value of `curveParamPoly` at `0`. -/
@[simp] theorem curveParamPoly_zero {R : Type*} [CommRing R] (t : R) :
    curveParamPoly t 0 = 0 := by rfl

/-- Value of `curveParamPoly` at `1`. -/
@[simp] theorem curveParamPoly_one {R : Type*} [CommRing R] (t : R) :
    curveParamPoly t 1 = 1 := by rfl

/-- Recurrence step of `curveParamPoly`. -/
@[simp] theorem curveParamPoly_add_two {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    curveParamPoly t (k + 2) = curveParamPoly t (k + 1) + t * curveParamPoly t k := by rfl

/-- Substituting `b = t * a ^ 2` linearizes `metaFibBaseSeq a b (i + 1)` in `a` after factoring out
`a ^ i`: `metaFibBaseSeq a (t * a ^ 2) (i + 1) = a ^ i * (F_{i+1}(t) + a * t * F_i(t))`. -/
theorem metaFibBaseSeq_mul_sq {R : Type*} [CommRing R] (a t : R) (i : ℕ) :
    metaFibBaseSeq a (t * a ^ 2) (i + 1) =
      a ^ i * (curveParamPoly t (i + 1) + a * t * curveParamPoly t i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp [metaFibBaseSeq_add_two]; ring
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, metaFibBaseSeq_add_two, ih1, ih0]
    simp only [curveParamPoly_add_two]; ring

/-- Rational parametrization `t ↦ (a_i(t), t * a_i(t)^2)` of the curve `d_i(a, b) = 0` obtained by
setting `b = t * a ^ 2` and solving `F_{i+1}(t) + a * t * F_i(t) = 0` for `a`. -/
def curveParamMap (i : ℕ) (t : ℚ) : ℚ × ℚ :=
  let a := -curveParamPoly t (i + 1) / (t * curveParamPoly t i)
  (a, t * a ^ 2)

/-- Definitional unfolding of `curveParamMap`. -/
theorem curveParamMap_def (i : ℕ) (t : ℚ) :
    curveParamMap i t =
      (-curveParamPoly t (i + 1) / (t * curveParamPoly t i),
        t * (-curveParamPoly t (i + 1) / (t * curveParamPoly t i)) ^ 2) := by rfl

private lemma curveParamPoly_at_zero {k : ℕ} (hk : 1 ≤ k) : curveParamPoly (0 : ℚ) k = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' => simp [ih (by omega)]

private lemma curveParamPoly_not_both_zero {t : ℚ} (ht : t ≠ 0) (k : ℕ) :
    ¬ (curveParamPoly t k = 0 ∧ curveParamPoly t (k + 1) = 0) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rintro ⟨h1, h2⟩
    rw [curveParamPoly_add_two, h1, zero_add, mul_eq_zero] at h2
    exact ih ⟨h2.resolve_left ht, h1⟩

/-- Every parameter `t ∈ ℚ` with `t * F_i(t) ≠ 0` maps under `curveParamMap i` into the zero locus
`metaFibBaseSeq a b (i + 1) = 0`. -/
theorem metaFibBaseSeq_curveParamMap {i : ℕ} {t : ℚ} (ht : t * curveParamPoly t i ≠ 0) :
    metaFibBaseSeq (curveParamMap i t).1 (curveParamMap i t).2 (i + 1) = 0 := by
  rw [curveParamMap_def, metaFibBaseSeq_mul_sq]
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
  have hFi : curveParamPoly t i ≠ 0 := right_ne_zero_of_mul ht
  have hlin : curveParamPoly t (i + 1) +
      (-curveParamPoly t (i + 1) / (t * curveParamPoly t i)) * t * curveParamPoly t i = 0 := by
    field_simp [ht0, hFi]; ring
  rw [hlin, mul_zero]

/-- For every `i ≥ 1`, `curveParamMap i` and `(a, b) ↦ b / a ^ 2` are mutual rational inverses
between `{t : ℚ | t * F_i(t) ≠ 0 ∧ F_{i+1}(t) ≠ 0}` and
`{(a, b) : ℚ × ℚ | a ≠ 0 ∧ metaFibBaseSeq a b (i + 1) = 0}`, establishing rationality over `ℚ`. -/
theorem curveParamMap_bijOn_and_invOn {i : ℕ} (hi : 1 ≤ i) :
    Set.BijOn (curveParamMap i)
      {t : ℚ | t * curveParamPoly t i ≠ 0 ∧ curveParamPoly t (i + 1) ≠ 0}
      {p : ℚ × ℚ | p.1 ≠ 0 ∧ metaFibBaseSeq p.1 p.2 (i + 1) = 0} ∧
    Set.InvOn (fun p : ℚ × ℚ ↦ p.2 / p.1 ^ 2) (curveParamMap i)
      {t : ℚ | t * curveParamPoly t i ≠ 0 ∧ curveParamPoly t (i + 1) ≠ 0}
      {p : ℚ × ℚ | p.1 ≠ 0 ∧ metaFibBaseSeq p.1 p.2 (i + 1) = 0} := by
  have hmaps : Set.MapsTo (curveParamMap i)
      {t : ℚ | t * curveParamPoly t i ≠ 0 ∧ curveParamPoly t (i + 1) ≠ 0}
      {p : ℚ × ℚ | p.1 ≠ 0 ∧ metaFibBaseSeq p.1 p.2 (i + 1) = 0} := fun t ⟨ht1, ht2⟩ ↦
    ⟨div_ne_zero (neg_ne_zero.mpr ht2) ht1, metaFibBaseSeq_curveParamMap ht1⟩
  have hleft : Set.LeftInvOn (fun p : ℚ × ℚ ↦ p.2 / p.1 ^ 2) (curveParamMap i)
      {t : ℚ | t * curveParamPoly t i ≠ 0 ∧ curveParamPoly t (i + 1) ≠ 0} := fun t ht ↦ by
    have ha : (curveParamMap i t).1 ≠ 0 := (hmaps ht).1
    change t * (curveParamMap i t).1 ^ 2 / (curveParamMap i t).1 ^ 2 = t
    exact mul_div_cancel_right₀ t (pow_ne_zero 2 ha)
  have hright_aux : ∀ p ∈ {p : ℚ × ℚ | p.1 ≠ 0 ∧ metaFibBaseSeq p.1 p.2 (i + 1) = 0},
      (p.2 / p.1 ^ 2) ∈ {t : ℚ | t * curveParamPoly t i ≠ 0 ∧ curveParamPoly t (i + 1) ≠ 0} ∧
        curveParamMap i (p.2 / p.1 ^ 2) = p := by
    rintro ⟨a, b⟩ ⟨ha, hzero⟩
    set t : ℚ := b / a ^ 2
    have hb : b = t * a ^ 2 := (div_mul_cancel₀ b (pow_ne_zero 2 ha)).symm
    have hlin : curveParamPoly t (i + 1) + a * t * curveParamPoly t i = 0 := by
      rw [hb, metaFibBaseSeq_mul_sq, mul_eq_zero] at hzero
      exact hzero.resolve_left (pow_ne_zero i ha)
    have ht0 : t ≠ 0 := fun h ↦ by
      rw [h, mul_zero, zero_mul, add_zero, curveParamPoly_at_zero (by omega)] at hlin
      exact one_ne_zero hlin
    have hFi : curveParamPoly t i ≠ 0 := fun h ↦
      curveParamPoly_not_both_zero ht0 i ⟨h, by simpa [h] using hlin⟩
    have htFi : t * curveParamPoly t i ≠ 0 := mul_ne_zero ht0 hFi
    have hFi1 : curveParamPoly t (i + 1) ≠ 0 := fun h ↦ by
      rw [h, zero_add, mul_assoc, mul_eq_zero] at hlin
      exact htFi (hlin.resolve_left ha)
    have ha_eq : -curveParamPoly t (i + 1) / (t * curveParamPoly t i) = a := by
      rw [div_eq_iff htFi]; linarith
    refine ⟨⟨htFi, hFi1⟩, ?_⟩
    rw [curveParamMap_def, ha_eq, ← hb]
  exact ⟨⟨hmaps, hleft.injOn, fun p hp ↦ ⟨p.2 / p.1 ^ 2, (hright_aux p hp).1, (hright_aux p hp).2⟩⟩,
    ⟨hleft, fun p hp ↦ (hright_aux p hp).2⟩⟩

/-- Each curve `C_i : d_i(a, b) = 0` (`1 ≤ i ≤ 6`, indexed by `k = i + 1 : Fin 8` with `2 ≤ k.1`)
is rational over `ℚ` via the parametrization `b = t * a ^ 2` (`curveParamMap (k.1 - 1)`) with
rational inverse `(a, b) ↦ b / a ^ 2`. -/
theorem ptmAuxPoly_curveParamMap_bijOn {k : Fin 8} (hk : 2 ≤ k.1) :
    Set.BijOn (curveParamMap (k.1 - 1))
      {t : ℚ | t * curveParamPoly t (k.1 - 1) ≠ 0 ∧ curveParamPoly t k.1 ≠ 0}
      {p : ℚ × ℚ | p.1 ≠ 0 ∧ MvPolynomial.eval ![p.1, p.2] (ptmAuxPoly k) = 0} ∧
    Set.InvOn (fun p : ℚ × ℚ ↦ p.2 / p.1 ^ 2) (curveParamMap (k.1 - 1))
      {t : ℚ | t * curveParamPoly t (k.1 - 1) ≠ 0 ∧ curveParamPoly t k.1 ≠ 0}
      {p : ℚ × ℚ | p.1 ≠ 0 ∧ MvPolynomial.eval ![p.1, p.2] (ptmAuxPoly k) = 0} := by
  have heval : ∀ p : ℚ × ℚ, MvPolynomial.eval ![p.1, p.2] (ptmAuxPoly k) =
      metaFibBaseSeq p.1 p.2 k.1 := fun p ↦ by
    rw [ptmAuxPoly_eq_metaFibBaseSeq, map_metaFibBaseSeq]
    simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [heval, show k.1 - 1 + 1 = k.1 by omega] using
    curveParamMap_bijOn_and_invOn (i := k.1 - 1) (by omega)

private lemma int_dvd_one_of_gcd_one_of_dvd_pow {a b : ℤ} (hgcd : a.gcd b = 1) :
    ∀ {k : ℕ}, a ∣ b ^ k → a ∣ 1
  | 0, h => by simpa using h
  | k + 1, h => by
    rw [pow_succ] at h
    exact int_dvd_one_of_gcd_one_of_dvd_pow hgcd (Int.dvd_of_dvd_mul_left_of_gcd_one h hgcd)

private lemma int_eq_one_or_neg_one_of_dvd_one {a : ℤ} (h : a ∣ 1) : a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp (isUnit_of_dvd_one h)

private lemma exists_mul_of_gcd_one_dvd_pow {a b : ℤ} {k : ℕ} (ha : a ≠ 0)
    (hdvd : ∀ (g : ℕ) (a₁ b₁ : ℤ), 0 < g → a₁.gcd b₁ = 1 → a = a₁ * g → b = b₁ * g →
      a₁ ∣ b₁ ^ k) :
    ∃ u : ℤ, b = u * a := by
  obtain ⟨g, a₁, b₁, hg_pos, hgcd, ha_eq, hb_eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b ha)
  have h1 := int_eq_one_or_neg_one_of_dvd_one
    (int_dvd_one_of_gcd_one_of_dvd_pow hgcd (hdvd g a₁ b₁ hg_pos hgcd ha_eq hb_eq))
  refine ⟨a₁ * b₁, ?_⟩
  rcases h1 with rfl | rfl <;> (rw [ha_eq, hb_eq]; ring)

/-- Exact integer zero locus of `d_6(a, b) = a^6 + b (a^5 + 5a^4 + 4a^3 b + 6a^2 b + 3a b^2 + b^2)`:
the only solution in `ℤ²` is `(0, 0)`. -/
theorem eval_ptmAuxPoly_seven_eq_zero_iff (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly 7) = 0 ↔ a = 0 ∧ b = 0 := by
  have heval : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly 7) = 0 ↔
      metaFibBaseSeq a b 7 = 0 := by
    rw [ptmAuxPoly_eq_metaFibBaseSeq, map_metaFibBaseSeq]
    simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcast := map_metaFibBaseSeq (Int.castRingHom ℚ) a b (7 : Fin 8).1
    simp only [eq_intCast] at hcast
    rw [← hcast, Int.cast_eq_zero]
    rfl
  rw [heval]
  simp only [metaFibBaseSeq_add_two, Nat.zero_add, metaFibBaseSeq_zero, metaFibBaseSeq_one]
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      exact ⟨rfl, eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h)⟩
    · exfalso
      obtain ⟨u, rfl⟩ : ∃ u : ℤ, b = u * a := by
        refine exists_mul_of_gcd_one_dvd_pow (k := 3) ha fun g a₁ b₁ hg _ ha_eq hb_eq ↦ ?_
        have hg3 : ((g : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hg.ne')
        have h' := h; rw [ha_eq, hb_eq] at h'
        have hdiv :
            a₁ * (a₁ ^ 5 * g ^ 3 + a₁ ^ 4 * b₁ * g ^ 3 + 5 * a₁ ^ 3 * b₁ * g ^ 2 +
              4 * a₁ ^ 2 * b₁ ^ 2 * g ^ 2 + 6 * a₁ * b₁ ^ 2 * g + 3 * b₁ ^ 3 * g) +
              b₁ ^ 3 = 0 :=
          mul_right_cancel₀ hg3 (by linear_combination h')
        exact ⟨-(a₁ ^ 5 * g ^ 3 + a₁ ^ 4 * b₁ * g ^ 3 + 5 * a₁ ^ 3 * b₁ * g ^ 2 +
          4 * a₁ ^ 2 * b₁ ^ 2 * g ^ 2 + 6 * a₁ * b₁ ^ 2 * g + 3 * b₁ ^ 3 * g),
          by linear_combination hdiv⟩
      have h0 :
          a ^ 3 * ((u + 1) * a ^ 3 + (4 * u ^ 2 + 5 * u) * a ^ 2 +
            (3 * u ^ 3 + 6 * u ^ 2) * a + u ^ 3) = 0 := by
        linear_combination h
      have hQ := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 ha)
      obtain ⟨g', a', u', hg'_pos, hgcd', ha'_eq, hu'_eq⟩ :=
        Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left u ha)
      have hg'3 : ((g' : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hg'_pos.ne')
      have hQ' := hQ; rw [ha'_eq, hu'_eq] at hQ'
      have hred :
          (a' ^ 3 + 5 * u' * a' ^ 2 + 6 * u' ^ 2 * a' + u' ^ 3) +
            g' * u' * a' * (a' ^ 2 + 4 * u' * a' + 3 * u' ^ 2) = 0 :=
        mul_right_cancel₀ hg'3 (by linear_combination hQ')
      have ha'_unit := int_eq_one_or_neg_one_of_dvd_one
        (int_dvd_one_of_gcd_one_of_dvd_pow hgcd' (k := 3)
          ⟨-(a' ^ 2 + 5 * u' * a' + 6 * u' ^ 2 + g' * u' * (a' ^ 2 + 4 * u' * a' + 3 * u' ^ 2)),
            by linear_combination hred⟩)
      have hu'_unit := int_eq_one_or_neg_one_of_dvd_one
        (int_dvd_one_of_gcd_one_of_dvd_pow (by rwa [Int.gcd_comm]) (k := 3)
          ⟨-(5 * a' ^ 2 + 6 * u' * a' + u' ^ 2 + g' * a' * (a' ^ 2 + 4 * u' * a' + 3 * u' ^ 2)),
            by linear_combination hred⟩)
      have hua : u = a ∨ u = -a := by
        rcases ha'_unit with rfl | rfl <;> rcases hu'_unit with rfl | rfl
        · left; rw [ha'_eq, hu'_eq]
        · right; rw [ha'_eq, hu'_eq]; ring
        · right; rw [ha'_eq, hu'_eq]; ring
        · left; rw [ha'_eq, hu'_eq]
      rcases hua with hua | hua
      · rw [hua] at hQ
        have hfac : a ^ 3 * (8 * a + 13) = 0 := by linear_combination hQ
        have hlin := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 ha)
        omega
      · rw [hua] at hQ
        exact ha (eq_zero_of_pow_eq_zero (n := 3) (by linear_combination hQ))
  · rintro ⟨rfl, rfl⟩; ring

end Papers.arxiv_2412_11319
