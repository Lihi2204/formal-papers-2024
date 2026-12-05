module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Boutry, Stéphane Kastenbaum, Clément
   Saintier, "Towards an Independent Version of Tarski's System of Geometry", arXiv:2401.11904,
   https://arxiv.org/abs/2401.11904, DOI: https://doi.org/10.4204/EPTCS.398.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11904.CartesianPlane

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RealClosure.Sqrt

/-!
# Klein's Disk Model and Independence of Euclid's / Proclus' Parallel Postulates

This module formalizes Section 4 (`\label{klein}`, `main.tex:387-454`) of Boutry, Kastenbaum,
and Saintier (`arXiv:2401.11904`):

- Section 4.1 (`main.tex:393-422`): Klein's model on the open unit ball
  `KleinPoint R n := { p : Fin (n + 1) → R // p ⬝ᵥ p < 1 }`, with Euclidean betweenness
  `kleinBet` (`bet'`) and Cayley–Klein congruence `kleinCong` (`cong'`, via `omdV` and `congV`).
- Complete verification that Klein's model over any real closed field `R` (`IsRealClosed R`)
  satisfies all axioms of planar neutral geometry (`klein_tarskiNeutral` for `A0`–`A9` and
  `klein_variantNeutral` for `A0, A1, A2', A3–A5, A7', A8, A9', A14, A15`), and over `ℝ` also
  satisfies second-order continuity (`klein_continuity_real` for `A11` and
  `klein_continuity'_real` for `A11'`).
- Section 4.2 (`main.tex:424-454`):
  - `klein_not_euclid` (`Lemma euclid`, `main.tex:430`): axiom `A10` fails in Klein's model over
    any linearly ordered field `R`, following the paper's proof with `(0,0)`, `(0,1/2)`,
    `(1/2,0)`, `(1/4,1/4)`, `(1/2,1/2)`.
  - `klein_not_proclus` (**Theorem 1**, `main.tex:435-437`): axiom
    `A10'` (Proclus' postulate) fails in Klein's model over any linearly ordered field `R`.
  - Unconditional metatheoretic independence theorems (`euclid_independent_of_tarskiNeutral`,
    `proclus_independent_of_variantNeutral`, and their continuities over `ℝ`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_11904

section KleinDefinitions

/-- Points of Klein's `(n + 1)`-dimensional open unit ball model (`Point`, `main.tex:402`). -/
@[ext] structure KleinPoint (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) where
  /-- Underlying coordinate vector (`#` projection, `main.tex:403`). -/
  val : Fin (n + 1) → R
  /-- Strict membership in the open unit ball (`p ⬝ᵥ p < 1`). -/
  norm_sq_lt_one : val ⬝ᵥ val < 1

/-- Origin point of Klein's model, witnessing non-emptiness. -/
def KleinPoint.origin {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) : KleinPoint R n where
  val := 0
  norm_sq_lt_one := by rw [zero_dotProduct]; exact zero_lt_one

instance {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    Inhabited (KleinPoint R n) :=
  ⟨KleinPoint.origin n⟩

/-- Betweenness in Klein's model (`bet'`, `main.tex:408`): inherited from Cartesian betweenness
on coordinate vectors. -/
@[expose] def kleinBet {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (a b c : KleinPoint R n) : Prop :=
  cartBet a.val b.val c.val

/-- One minus dot product (`omd_v`, `main.tex:410`). -/
@[expose] def omdV {R : Type*} [Field R] {n : ℕ} (v w : Fin (n + 1) → R) : R :=
  1 - v ⬝ᵥ w

/-- Cayley–Klein congruence predicate on vectors (`cong_v`, `main.tex:411-413`). -/
@[expose] def congV {R : Type*} [Field R] {n : ℕ} (v w x y : Fin (n + 1) → R) : Prop :=
  (omdV v w) ^ 2 / (omdV v v * omdV w w) = (omdV x y) ^ 2 / (omdV x x * omdV y y)

/-- Congruence in Klein's model (`cong'`, `main.tex:414`). -/
@[expose] def kleinCong {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (a b c d : KleinPoint R n) : Prop :=
  congV a.val b.val c.val d.val

end KleinDefinitions

section OpenBallAlgebra

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Cauchy–Schwarz inequality for `dotProduct` over any linearly ordered field. -/
theorem sq_dotProduct_le_mul {m : ℕ} (u v : Fin m → R) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  by_cases hu : u = 0
  · subst hu; simp [zero_dotProduct]
  · have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos hu
    let w : Fin m → R := (u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u
    have hw : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg w
    have hexpand : w ⬝ᵥ w = (u ⬝ᵥ u) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm v u]
      ring
    rw [hexpand] at hw
    have hdiff : 0 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 :=
      nonneg_of_mul_nonneg_right hw hupos
    linarith

/-- Convexity of the open unit ball `{v | v ⬝ᵥ v < 1}`. -/
theorem dotProduct_convex_lt_one {m : ℕ} {u v : Fin m → R} {k : R}
    (hu : u ⬝ᵥ u < 1) (hv : v ⬝ᵥ v < 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    (u + k • (v - u)) ⬝ᵥ (u + k • (v - u)) < 1 := by
  have hwrite : u + k • (v - u) = (1 - k) • u + k • v := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hwrite]
  have hexpand : ((1 - k) • u + k • v) ⬝ᵥ ((1 - k) • u + k • v) =
      (1 - k) ^ 2 * (u ⬝ᵥ u) + 2 * k * (1 - k) * (u ⬝ᵥ v) + k ^ 2 * (v ⬝ᵥ v) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm v u]
    ring
  rw [hexpand]
  have hsub : 0 ≤ (u - v) ⬝ᵥ (u - v) := dotProduct_self_nonneg (u - v)
  have h2uv : 2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
    have h1 : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
      ring
    linarith
  have hk1k : 0 ≤ k * (1 - k) := mul_nonneg hk0 (sub_nonneg.mpr hk1)
  have hle : (1 - k) ^ 2 * (u ⬝ᵥ u) + 2 * k * (1 - k) * (u ⬝ᵥ v) + k ^ 2 * (v ⬝ᵥ v) ≤
      (1 - k) * (u ⬝ᵥ u) + k * (v ⬝ᵥ v) := by
    nlinarith
  have hlt : (1 - k) * (u ⬝ᵥ u) + k * (v ⬝ᵥ v) < 1 := by
    have h1 : (1 - k) * (1 - u ⬝ᵥ u) + k * (1 - v ⬝ᵥ v) > 0 := by
      by_cases hkzero : k = 0
      · subst hkzero; linarith
      · have hkpos : 0 < k := lt_of_le_of_ne hk0 (Ne.symm hkzero)
        have hterm1 : 0 ≤ (1 - k) * (1 - u ⬝ᵥ u) :=
          mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hu.le)
        have hterm2 : 0 < k * (1 - v ⬝ᵥ v) := mul_pos hkpos (sub_pos.mpr hv)
        linarith
    linarith
  exact lt_of_le_of_lt hle hlt

/-- For any point `a` in Klein's ball, `omdV a.val a.val > 0`. -/
theorem omdV_self_pos {n : ℕ} (a : KleinPoint R n) : 0 < omdV a.val a.val :=
  sub_pos.mpr a.norm_sq_lt_one

/-- For any two points `a, b` in Klein's ball, `omdV a.val b.val > 0`. -/
theorem omdV_pos {n : ℕ} (a b : KleinPoint R n) : 0 < omdV a.val b.val := by
  have hcs : (a.val ⬝ᵥ b.val) ^ 2 ≤ (a.val ⬝ᵥ a.val) * (b.val ⬝ᵥ b.val) :=
    sq_dotProduct_le_mul a.val b.val
  have hprod : (a.val ⬝ᵥ a.val) * (b.val ⬝ᵥ b.val) < 1 := by
    have : 0 ≤ a.val ⬝ᵥ a.val := dotProduct_self_nonneg a.val
    have : 0 ≤ b.val ⬝ᵥ b.val := dotProduct_self_nonneg b.val
    nlinarith [a.norm_sq_lt_one, b.norm_sq_lt_one]
  have hlt1 : a.val ⬝ᵥ b.val < 1 := by nlinarith
  exact sub_pos.mpr hlt1

/-- Core algebraic inequality for the Cayley–Klein metric:
`omdV a a * omdV b b ≤ (omdV a b) ^ 2`, with equality iff `a = b`. -/
theorem omdV_mul_le_sq_and_eq_iff {n : ℕ} (a b : KleinPoint R n) :
    omdV a.val a.val * omdV b.val b.val ≤ (omdV a.val b.val) ^ 2 ∧
    (omdV a.val a.val * omdV b.val b.val = (omdV a.val b.val) ^ 2 ↔ a = b) := by
  set x := a.val ⬝ᵥ a.val
  set y := b.val ⬝ᵥ b.val
  set z := a.val ⬝ᵥ b.val
  have hx0 : 0 ≤ x := dotProduct_self_nonneg a.val
  have hy0 : 0 ≤ y := dotProduct_self_nonneg b.val
  have hx1 : 0 < 1 - x := sub_pos.mpr a.norm_sq_lt_one
  have hcs : 0 ≤ x * y - z ^ 2 := sub_nonneg.mpr (sq_dotProduct_le_mul a.val b.val)
  have hkey : x * ((1 - z) ^ 2 - (1 - x) * (1 - y)) =
      (x - z) ^ 2 + (1 - x) * (x * y - z ^ 2) := by ring
  have hge : 0 ≤ (1 - z) ^ 2 - (1 - x) * (1 - y) := by
    rcases eq_or_lt_of_le hx0 with hxzero | hxpos
    · have ha0 : a.val = 0 := dotProduct_self_eq_zero.mp hxzero.symm
      have hz0 : z = 0 := by simp [z, ha0, zero_dotProduct]
      rw [← hxzero, hz0]
      linarith
    · have hrhs : 0 ≤ (x - z) ^ 2 + (1 - x) * (x * y - z ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hx1.le hcs)
      rw [← hkey] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs hxpos
  refine ⟨by change (1 - x) * (1 - y) ≤ (1 - z) ^ 2; linarith, ?_⟩
  constructor
  · intro heq
    have hdiff0 : (1 - z) ^ 2 - (1 - x) * (1 - y) = 0 := by
      change (1 - x) * (1 - y) = (1 - z) ^ 2 at heq
      linarith
    apply KleinPoint.ext
    rcases eq_or_lt_of_le hx0 with hxzero | hxpos
    · have ha0 : a.val = 0 := dotProduct_self_eq_zero.mp hxzero.symm
      have hz0 : z = 0 := by simp [z, ha0, zero_dotProduct]
      rw [← hxzero, hz0] at hdiff0
      have hyzero : y = 0 := by linarith
      have hb0 : b.val = 0 := dotProduct_self_eq_zero.mp hyzero
      rw [ha0, hb0]
    · rw [hdiff0, mul_zero] at hkey
      have hxz : x - z = 0 := by
        have h1 : (x - z) ^ 2 ≤ 0 := by
          have := mul_nonneg hx1.le hcs
          linarith
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
      have hcs0 : x * y - z ^ 2 = 0 := by
        have h1 : (1 - x) * (x * y - z ^ 2) = 0 := by
          have : (x - z) ^ 2 = 0 := by rw [hxz]; ring
          linarith
        exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hx1)
      have : y = x := by
        have hzx : z = x := by linarith
        rw [hzx] at hcs0
        have : x * (y - x) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hxpos)
        linarith
      have hsub : (a.val - b.val) ⬝ᵥ (a.val - b.val) = 0 := by
        have h1 : (a.val - b.val) ⬝ᵥ (a.val - b.val) = x + y - 2 * z := by
          simp only [x, y, z, sub_dotProduct, dotProduct_sub, dotProduct_comm b.val a.val]
          ring
        linarith
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hsub)
  · rintro rfl
    change (1 - x) * (1 - x) = (1 - x) ^ 2
    ring

end OpenBallAlgebra

section KleinBasicAxioms

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Axiom `A0` in Klein's model. -/
theorem klein_pointEqDec : PointEqDec (KleinPoint R n) :=
  fun x y ↦ eq_or_ne x y

/-- Axiom `A1` (symmetry of congruence) in Klein's model. -/
theorem klein_congSymm : CongSymm (kleinCong (R := R) (n := n)) := by
  intro a b
  change (omdV a.val b.val) ^ 2 / (omdV a.val a.val * omdV b.val b.val) =
    (omdV b.val a.val) ^ 2 / (omdV b.val b.val * omdV a.val a.val)
  have hcomm : omdV a.val b.val = omdV b.val a.val := by
    simp only [omdV, dotProduct_comm]
  rw [hcomm, mul_comm (omdV a.val a.val)]

/-- Axiom `A2` (pseudo-transitivity) in Klein's model. -/
theorem klein_congPseudoTrans : CongPseudoTrans (kleinCong (R := R) (n := n)) :=
  fun _ _ _ _ _ _ h1 h2 ↦ h1.symm.trans h2

/-- Axiom `A2'` (Gupta's pseudo-transitivity) in Klein's model. -/
theorem klein_congPseudoTrans' : CongPseudoTrans' (kleinCong (R := R) (n := n)) :=
  fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2.symm

/-- Axiom `A3` (congruence identity) in Klein's model. -/
theorem klein_congId : CongId (kleinCong (R := R) (n := n)) := by
  intro a b c h
  have hcpos : 0 < omdV c.val c.val := omdV_self_pos c
  have hden_ab : 0 < omdV a.val a.val * omdV b.val b.val :=
    mul_pos (omdV_self_pos a) (omdV_self_pos b)
  have hrhs : (omdV c.val c.val) ^ 2 / (omdV c.val c.val * omdV c.val c.val) = 1 := by
    rw [← sq]
    exact div_self (ne_of_gt (pow_pos hcpos 2))
  change (omdV a.val b.val) ^ 2 / (omdV a.val a.val * omdV b.val b.val) =
    (omdV c.val c.val) ^ 2 / (omdV c.val c.val * omdV c.val c.val) at h
  rw [hrhs, div_eq_one_iff_eq (ne_of_gt hden_ab)] at h
  exact (omdV_mul_le_sq_and_eq_iff a b).2.mp h.symm

/-- Axiom `A6` (betweenness identity) in Klein's model. -/
theorem klein_betId : BetId (kleinBet (R := R) (n := n)) :=
  fun a b h ↦ KleinPoint.ext (cart_betId a.val b.val h)

/-- Axiom `A14` (betweenness symmetry) in Klein's model. -/
theorem klein_betSymm : BetSymm (kleinBet (R := R) (n := n)) :=
  fun a b c h ↦ cart_betSymm a.val b.val c.val h

/-- Axiom `A15` (betweenness inner transitivity) in Klein's model. -/
theorem klein_betInnerTrans : BetInnerTrans (kleinBet (R := R) (n := n)) :=
  fun a b c d h1 h2 ↦ cart_betInnerTrans a.val b.val c.val d.val h1 h2

/-- Axiom `A7` (inner Pasch) in Klein's model, using convexity of the open unit ball. -/
theorem klein_innerPasch : InnerPasch (kleinBet (R := R) (n := n)) := by
  intro a b c p q hapc hbqc
  obtain ⟨x, hpxb, hqxa⟩ := cart_innerPasch a.val b.val c.val p.val q.val hapc hbqc
  obtain ⟨k, hk0, hk1, hxp⟩ := (cartBet_iff_exists p.val x b.val).mp hpxb
  have hx_eq : x = p.val + k • (b.val - p.val) := eq_add_of_sub_eq' hxp
  have hx_lt : x ⬝ᵥ x < 1 := by
    rw [hx_eq]
    exact dotProduct_convex_lt_one p.norm_sq_lt_one b.norm_sq_lt_one hk0 hk1
  exact ⟨⟨x, hx_lt⟩, hpxb, hqxa⟩

/-- Axiom `A7'` (non-degenerate inner Pasch) in Klein's model. -/
theorem klein_innerPasch' : InnerPasch' (kleinBet (R := R) (n := n)) :=
  innerPasch'_of_innerPasch klein_innerPasch

/-- Helper constructor for 2D Klein disk points from `(x, y)` with `x^2 + y^2 < 1`. -/
def kleinPt2 (x y : R) (h : x ^ 2 + y ^ 2 < 1) : KleinPoint R 1 where
  val := row2 x y
  norm_sq_lt_one := by
    change ∑ i : Fin 2, row2 x y i * row2 x y i < 1
    rw [Fin.sum_univ_two, row2_zero, row2_one, ← sq, ← sq]
    exact h

/-- Axiom `A8` (lower 2-dimensional axiom) in the 2D Klein disk via `(0, 0)`, `(1/2, 0)`,
`(0, 1/2)`. -/
theorem klein_lowerDim_2D : LowerDim (kleinBet (R := R) (n := 1)) := by
  have hhalf_sq : ((1 / 2 : R)) ^ 2 < 1 := by
    have h4 : (0 : R) < 4 := by positivity
    have : (1 / 2 : R) ^ 2 = 1 / 4 := by norm_num
    rw [this]
    exact (div_lt_one h4).mpr (by linarith)
  let a : KleinPoint R 1 := kleinPt2 0 0 (by linarith [zero_lt_one' R])
  let b : KleinPoint R 1 := kleinPt2 (1 / 2) 0 (by simpa using hhalf_sq)
  let c : KleinPoint R 1 := kleinPt2 0 (1 / 2) (by simpa using hhalf_sq)
  have hnotcol : ¬ Col (kleinBet (R := R) (n := 1)) a b c := by
    intro h
    have hdet := (col_2D_iff a.val b.val c.val).mp h
    simp only [a, b, c, kleinPt2, row2_zero, row2_one] at hdet
    have : (0 : R) < 1 / 4 := by positivity
    linarith
  exact ⟨a, b, c, fun h ↦ hnotcol (Or.inl h),
    fun h ↦ hnotcol (Or.inr (Or.inl h)), fun h ↦ hnotcol (Or.inr (Or.inr h))⟩

end KleinBasicAxioms

section KleinRealClosedNeutral

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Normalized hyperbolic inner product `H(a, b) = (1 - a·b) / √((1 - a·a)(1 - b·b))` used in
the Lorentz-form proofs of `A5` and `A9` in Klein's model. -/
private noncomputable def hypInner {n : ℕ} (a b : KleinPoint R n) : R :=
  omdV a.val b.val /
    (TauCeti.RealClosure.nonnegSqrt (omdV_self_pos a).le *
      TauCeti.RealClosure.nonnegSqrt (omdV_self_pos b).le)

private theorem nonnegSqrt_omdV_pos {n : ℕ} (a : KleinPoint R n) :
    0 < TauCeti.RealClosure.nonnegSqrt (omdV_self_pos a).le := by
  have hge := TauCeti.RealClosure.nonnegSqrt_nonneg (omdV_self_pos a).le
  have hsq := TauCeti.RealClosure.sq_nonnegSqrt (omdV_self_pos a).le
  have hpos := omdV_self_pos a
  rcases eq_or_lt_of_le hge with h0 | hp
  · exfalso
    rw [← h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    linarith
  · exact hp

private theorem hypInner_pos {n : ℕ} (a b : KleinPoint R n) : 0 < hypInner a b :=
  div_pos (omdV_pos a b) (mul_pos (nonnegSqrt_omdV_pos a) (nonnegSqrt_omdV_pos b))

private theorem hypInner_sq {n : ℕ} (a b : KleinPoint R n) :
    (hypInner a b) ^ 2 = (omdV a.val b.val) ^ 2 / (omdV a.val a.val * omdV b.val b.val) := by
  simp only [hypInner, div_pow, mul_pow, TauCeti.RealClosure.sq_nonnegSqrt]

private theorem hypInner_eq_iff_kleinCong {n : ℕ} (a b c d : KleinPoint R n) :
    hypInner a b = hypInner c d ↔ kleinCong a b c d := by
  constructor
  · intro h
    change (omdV a.val b.val) ^ 2 / (omdV a.val a.val * omdV b.val b.val) =
      (omdV c.val d.val) ^ 2 / (omdV c.val c.val * omdV d.val d.val)
    rw [← hypInner_sq, ← hypInner_sq, h]
  · intro h
    have hsq : (hypInner a b) ^ 2 = (hypInner c d) ^ 2 := by
      rw [hypInner_sq, hypInner_sq]
      exact h
    have ha := hypInner_pos a b
    have hc := hypInner_pos c d
    have hdiff : (hypInner a b - hypInner c d) * (hypInner a b + hypInner c d) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · linarith

private theorem hypInner_self {n : ℕ} (a : KleinPoint R n) : hypInner a a = 1 := by
  have hden : 0 < omdV a.val a.val := omdV_self_pos a
  have hsq : (hypInner a a) ^ 2 = 1 := by
    rw [hypInner_sq, ← sq]
    exact div_self (ne_of_gt (pow_pos hden 2))
  have hpos := hypInner_pos a a
  nlinarith

private theorem hypInner_comm {n : ℕ} (a b : KleinPoint R n) : hypInner a b = hypInner b a := by
  simp only [hypInner, omdV, dotProduct_comm, mul_comm]

private theorem one_lt_hypInner_sq_of_ne {n : ℕ} {a b : KleinPoint R n} (hab : a ≠ b) :
    1 < (hypInner a b) ^ 2 := by
  rw [hypInner_sq]
  have hden : 0 < omdV a.val a.val * omdV b.val b.val :=
    mul_pos (omdV_self_pos a) (omdV_self_pos b)
  rw [one_lt_div hden]
  have ⟨hle, heq_iff⟩ := omdV_mul_le_sq_and_eq_iff a b
  exact lt_of_le_of_ne hle (mt heq_iff.mp hab)

/-- Axiom `A4` (segment construction) holds in Klein's `(n + 1)`-dimensional model over any
real closed field. -/
theorem klein_segmentConstruction {n : ℕ} :
    SegmentConstruction (kleinBet (R := R) (n := n)) (kleinCong (R := R) (n := n)) := by
  classical
  intro a b c d
  by_cases hcd : c = d
  · subst hcd
    refine ⟨b, cartBet_of_cartBetE ((cartBetE_iff a.val b.val b.val).mpr (Or.inr rfl)), ?_⟩
    change (omdV b.val b.val) ^ 2 / (omdV b.val b.val * omdV b.val b.val) =
      (omdV c.val c.val) ^ 2 / (omdV c.val c.val * omdV c.val c.val)
    rw [← sq, ← sq, div_self (ne_of_gt (pow_pos (omdV_self_pos b) 2)),
      div_self (ne_of_gt (pow_pos (omdV_self_pos c) 2))]
  · set K := (omdV c.val d.val) ^ 2 / (omdV c.val c.val * omdV d.val d.val)
    have hKgt1 : 1 < K := by
      have := one_lt_hypInner_sq_of_ne hcd
      rwa [hypInner_sq] at this
    have hKpos : 0 < K := lt_trans zero_lt_one hKgt1
    -- Pick a nonzero ray direction `v` extending `ab` (or `e₀` when `a = b`).
    let v : Fin (n + 1) → R := if a = b then Pi.single (0 : Fin (n + 1)) (1 : R) else b.val - a.val
    have hvne : v ≠ 0 := by
      by_cases hab : a = b
      · simp only [v, hab, ↓reduceIte]
        intro h0
        have := congr_fun h0 0
        simp only [Pi.single_eq_same, Pi.zero_apply] at this
        exact one_ne_zero this
      · simp only [v, hab, ↓reduceIte]
        exact sub_ne_zero.mpr fun h ↦ hab (KleinPoint.ext h.symm)
    set α := omdV b.val b.val
    set β := b.val ⬝ᵥ v
    set γ := v ⬝ᵥ v
    have hα : 0 < α := omdV_self_pos b
    have hγ : 0 < γ := dotProduct_self_pos hvne
    have hApos : 0 < β ^ 2 + K * α * γ := by positivity
    have hbg_pos : 0 < β ^ 2 + α * γ := by positivity
    have hdisc_pos : 0 < α ^ 2 * K * (K - 1) * (β ^ 2 + α * γ) := by
      have : 0 < K - 1 := sub_pos.mpr hKgt1
      positivity
    set s := TauCeti.RealClosure.nonnegSqrt hdisc_pos.le
    have hs_sq : s ^ 2 = α ^ 2 * K * (K - 1) * (β ^ 2 + α * γ) :=
      TauCeti.RealClosure.sq_nonnegSqrt hdisc_pos.le
    have hs_pos : 0 < s := by
      have hs0 : 0 ≤ s := TauCeti.RealClosure.nonnegSqrt_nonneg hdisc_pos.le
      rcases eq_or_lt_of_le hs0 with h0 | hp
      · exfalso
        rw [← h0, zero_pow (by decide : 2 ≠ 0)] at hs_sq
        linarith
      · exact hp
    set t := (s - α * β * (K - 1)) / (β ^ 2 + K * α * γ)
    have ht_pos : 0 < t := by
      apply div_pos _ hApos
      have hsq_lt : (α * β * (K - 1)) ^ 2 < s ^ 2 := by
        rw [hs_sq]
        have : α ^ 2 * K * (K - 1) * (β ^ 2 + α * γ) - (α * β * (K - 1)) ^ 2 =
            α ^ 2 * (K - 1) * (β ^ 2 + K * α * γ) := by ring
        have : 0 < K - 1 := sub_pos.mpr hKgt1
        have : 0 < α ^ 2 * (K - 1) * (β ^ 2 + K * α * γ) := by positivity
        linarith
      nlinarith
    -- `t` solves the quadratic equation `(α - β t)^2 = K α (α - 2 β t - γ t^2)`.
    have hquad : (α - β * t) ^ 2 = K * α * (α - 2 * β * t - γ * t ^ 2) := by
      have hAne : β ^ 2 + K * α * γ ≠ 0 := ne_of_gt hApos
      have h1 : (β ^ 2 + K * α * γ) * t + α * β * (K - 1) = s := by
        simp only [t]
        field_simp [hAne]
        ring
      have h2 : ((β ^ 2 + K * α * γ) * t + α * β * (K - 1)) ^ 2 = s ^ 2 := by rw [h1]
      rw [hs_sq] at h2
      have hfact : (β ^ 2 + K * α * γ) *
          ((β ^ 2 + K * α * γ) * t ^ 2 + 2 * α * β * (K - 1) * t - α ^ 2 * (K - 1)) = 0 := by
        linarith
      have h0 := (mul_eq_zero.mp hfact).resolve_left hAne
      linarith
    let eVal : Fin (n + 1) → R := b.val + t • v
    have homd_ee : omdV eVal eVal = α - 2 * β * t - γ * t ^ 2 := by
      simp only [omdV, eVal, α, β, γ, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dotProduct_comm v b.val]
      ring
    have homd_be : omdV b.val eVal = α - β * t := by
      simp only [omdV, eVal, α, β, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have he_omd_pos : 0 < omdV eVal eVal := by
      rw [homd_ee]
      have hne0 : α - β * t ≠ 0 := by
        intro h0
        have hright : K * α * (α - 2 * β * t - γ * t ^ 2) = 0 := by
          rw [← hquad, h0]; ring
        have hzero : α - 2 * β * t - γ * t ^ 2 = 0 :=
          (mul_eq_zero.mp hright).resolve_left (ne_of_gt (mul_pos hKpos hα))
        have : β * t = α := by linarith
        have : 0 ≤ γ * t ^ 2 := mul_nonneg hγ.le (sq_nonneg t)
        linarith
      have hsqpos : 0 < (α - β * t) ^ 2 := sq_pos_of_ne_zero hne0
      rw [hquad] at hsqpos
      exact pos_of_mul_pos_right hsqpos (mul_pos hKpos hα).le
    have he_lt1 : eVal ⬝ᵥ eVal < 1 := sub_pos.mp he_omd_pos
    let e : KleinPoint R n := ⟨eVal, he_lt1⟩
    refine ⟨e, ?_, ?_⟩
    · by_cases hab : a = b
      · subst hab
        exact cartBet_of_cartBetE ((cartBetE_iff a.val a.val e.val).mpr (Or.inl rfl))
      · rw [kleinBet, cartBet_iff_exists]
        have h1t : 0 < 1 + t := by linarith
        refine ⟨(1 + t)⁻¹, (inv_pos.mpr h1t).le, inv_le_one_of_one_le₀ (by linarith), ?_⟩
        funext i
        have hv_eq : v = b.val - a.val := by simp [v, hab]
        simp only [e, eVal, hv_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h1tne : 1 + t ≠ 0 := ne_of_gt h1t
        field_simp [h1tne]
        ring
    · change (omdV b.val e.val) ^ 2 / (omdV b.val b.val * omdV e.val e.val) = K
      change (omdV b.val eVal) ^ 2 / (α * omdV eVal eVal) = K
      rw [homd_be, homd_ee, hquad]
      have hα_ne : α ≠ 0 := ne_of_gt hα
      have he_ne : α - 2 * β * t - γ * t ^ 2 ≠ 0 := by
        rw [← homd_ee]
        exact ne_of_gt he_omd_pos
      rw [mul_assoc, mul_div_cancel_right₀ K (mul_ne_zero hα_ne he_ne)]

/-- Axiom `A5` (five-segment axiom) holds in Klein's `(n + 1)`-dimensional model over any
real closed field, via the normalized hyperbolic inner product `hypInner`. -/
theorem klein_fiveSegment {n : ℕ} :
    FiveSegment (kleinBet (R := R) (n := n)) (kleinCong (R := R) (n := n)) := by
  intro a b c d a' b' c' d' hab hbc had hbd hbet hbet' hne
  have hne' : a' ≠ b' := by
    intro h
    subst h
    exact hne (klein_congId a b a' hab)
  -- Express `c = (1 - λ) a + λ b` with `λ ≥ 1`, and similarly for `c'`.
  have haffine : ∀ {u v w : KleinPoint R n},
      kleinBet u v w → u ≠ v →
      ∃ α β : R, α ≤ 0 ∧
        (∀ x : KleinPoint R n, hypInner w x = α * hypInner u x + β * hypInner v x) := by
    intro u v w huvw huv
    obtain ⟨k, hk0, hk1, hvu⟩ := (cartBet_iff_exists u.val v.val w.val).mp huvw
    have hkpos : 0 < k := by
      rcases eq_or_lt_of_le hk0 with h0 | hp
      · exfalso
        rw [← h0, zero_smul] at hvu
        exact huv (KleinPoint.ext (sub_eq_zero.mp hvu).symm)
      · exact hp
    have hkne : k ≠ 0 := ne_of_gt hkpos
    set lam := k⁻¹
    have hlam1 : 1 ≤ lam := (one_le_inv₀ hkpos).mpr hk1
    have hw_eq : w.val = (1 - lam) • u.val + lam • v.val := by
      funext i
      have hi : v.val i - u.val i = k * (w.val i - u.val i) := congr_fun hvu i
      simp only [lam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hwi : w.val i - u.val i = k⁻¹ * (v.val i - u.val i) := by
        rw [hi, ← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
      linarith
    set su := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos u).le
    set sv := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos v).le
    set sw := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos w).le
    have hsu : 0 < su := nonnegSqrt_omdV_pos u
    have hsv : 0 < sv := nonnegSqrt_omdV_pos v
    have hsw : 0 < sw := nonnegSqrt_omdV_pos w
    refine ⟨(1 - lam) * (su / sw), lam * (sv / sw), ?_, ?_⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hsu.le hsw.le)
    · intro x
      set sx := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos x).le
      have hsx : 0 < sx := nonnegSqrt_omdV_pos x
      have homd_lin : omdV w.val x.val = (1 - lam) * omdV u.val x.val + lam * omdV v.val x.val := by
        simp only [omdV, hw_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      change omdV w.val x.val / (sw * sx) =
        (1 - lam) * (su / sw) * (omdV u.val x.val / (su * sx)) +
        lam * (sv / sw) * (omdV v.val x.val / (sv * sx))
      rw [homd_lin]
      have hsu_ne : su ≠ 0 := ne_of_gt hsu
      have hsv_ne : sv ≠ 0 := ne_of_gt hsv
      have hsw_ne : sw ≠ 0 := ne_of_gt hsw
      have hsx_ne : sx ≠ 0 := ne_of_gt hsx
      field_simp [hsu_ne, hsv_ne, hsw_ne, hsx_ne]
  obtain ⟨α, β, hα0, hlin⟩ := haffine hbet hne
  obtain ⟨α', β', hα'0, hlin'⟩ := haffine hbet' hne'
  -- Deduce `α = α'` and `β = β'` from `hypInner a b = hypInner a' b'` and `hypInner b c = ...`.
  have hHab : hypInner a b = hypInner a' b' := (hypInner_eq_iff_kleinCong a b a' b').mpr hab
  have hHbc : hypInner b c = hypInner b' c' := (hypInner_eq_iff_kleinCong b c b' c').mpr hbc
  have hHad : hypInner a d = hypInner a' d' := (hypInner_eq_iff_kleinCong a d a' d').mpr had
  have hHbd : hypInner b d = hypInner b' d' := (hypInner_eq_iff_kleinCong b d b' d').mpr hbd
  have hcoef : ∀ {u v w : KleinPoint R n} {p q : R},
      (∀ x, hypInner w x = p * hypInner u x + q * hypInner v x) →
      q = hypInner v w - p * hypInner u v ∧
      p ^ 2 * ((hypInner u v) ^ 2 - 1) = (hypInner v w) ^ 2 - 1 := by
    intro u v w p q hL
    have hv := hL v
    rw [hypInner_comm w v, hypInner_self v] at hv
    have hq : q = hypInner v w - p * hypInner u v := by linarith
    have hu := hL u
    rw [hypInner_self u, hypInner_comm v u] at hu
    have hw := hL w
    rw [hypInner_self w, hypInner_comm u w, hypInner_comm v w] at hw
    have hnorm : 1 = p ^ 2 + 2 * p * q * hypInner u v + q ^ 2 := by
      calc
        1 = p * hypInner w u + q * hypInner w v := hw
        _ = p * (p * 1 + q * hypInner u v) + q * (p * hypInner u v + q * 1) := by
          rw [hu, hypInner_comm w v, hv]
        _ = p ^ 2 + 2 * p * q * hypInner u v + q ^ 2 := by ring
    refine ⟨hq, ?_⟩
    rw [hq] at hnorm
    linarith
  obtain ⟨hβ, hαsq⟩ := hcoef hlin
  obtain ⟨hβ', hα'sq⟩ := hcoef hlin'
  have hHab1 : 1 < (hypInner a b) ^ 2 := one_lt_hypInner_sq_of_ne hne
  have hα_eq : α = α' := by
    have hsq_eq : α ^ 2 * ((hypInner a b) ^ 2 - 1) = α' ^ 2 * ((hypInner a b) ^ 2 - 1) := by
      rw [hαsq, hHab, hHbc, ← hα'sq]
    have hsq : α ^ 2 = α' ^ 2 := mul_right_cancel₀ (ne_of_gt (sub_pos.mpr hHab1)) hsq_eq
    have hdiff : (α - α') * (α + α') = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · linarith
  have hβ_eq : β = β' := by rw [hβ, hβ', hHbc, hα_eq, hHab]
  rw [← hypInner_eq_iff_kleinCong]
  rw [hlin d, hlin' d', hα_eq, hβ_eq, hHad, hHbd]

/-- Axiom `A9` (upper 2-dimensional axiom) holds in the 2D Klein disk over any real closed
field, via the Lorentz-orthogonality vector `w = p̃ - q̃`. -/
theorem klein_upperDim_2D :
    UpperDim (kleinBet (R := R) (n := 1)) (kleinCong (R := R) (n := 1)) := by
  intro a b c p q hap hbp hcp hpq
  set sp := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos p).le
  set sq_ := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos q).le
  have hsp : 0 < sp := nonnegSqrt_omdV_pos p
  have hsq : 0 < sq_ := nonnegSqrt_omdV_pos q
  set w0 : R := p.val 0 / sp - q.val 0 / sq_
  set w1 : R := p.val 1 / sp - q.val 1 / sq_
  set w2 : R := 1 / sp - 1 / sq_
  -- `kleinCong x p x q` means `w2 - w0 * x 0 - w1 * x 1 = 0`.
  have heq_lin : ∀ x : KleinPoint R 1,
      kleinCong x p x q → w2 - w0 * x.val 0 - w1 * x.val 1 = 0 := by
    intro x hxpq
    have hH : hypInner x p = hypInner x q := (hypInner_eq_iff_kleinCong x p x q).mpr hxpq
    set sx := TauCeti.RealClosure.nonnegSqrt (omdV_self_pos x).le
    have hsx : 0 < sx := nonnegSqrt_omdV_pos x
    change omdV x.val p.val / (sx * sp) = omdV x.val q.val / (sx * sq_) at hH
    have homdp : omdV x.val p.val = 1 - (x.val 0 * p.val 0 + x.val 1 * p.val 1) := by
      change 1 - ∑ i : Fin 2, x.val i * p.val i = 1 - (x.val 0 * p.val 0 + x.val 1 * p.val 1)
      rw [Fin.sum_univ_two]
    have homdq : omdV x.val q.val = 1 - (x.val 0 * q.val 0 + x.val 1 * q.val 1) := by
      change 1 - ∑ i : Fin 2, x.val i * q.val i = 1 - (x.val 0 * q.val 0 + x.val 1 * q.val 1)
      rw [Fin.sum_univ_two]
    rw [homdp, homdq] at hH
    have hsx_ne : sx ≠ 0 := ne_of_gt hsx
    have hsp_ne : sp ≠ 0 := ne_of_gt hsp
    have hsq_ne : sq_ ≠ 0 := ne_of_gt hsq
    simp only [w0, w1, w2]
    field_simp [hsx_ne, hsp_ne, hsq_ne] at hH ⊢
    linarith
  have ha := heq_lin a hap
  have hb := heq_lin b hbp
  have hc := heq_lin c hcp
  have h1 : w0 * (a.val 0 - b.val 0) + w1 * (a.val 1 - b.val 1) = 0 := by linarith
  have h2 : w0 * (b.val 0 - c.val 0) + w1 * (b.val 1 - c.val 1) = 0 := by linarith
  -- Show `(w0, w1) ≠ (0, 0)` since `p ≠ q`.
  have hw_ne : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hw2_0 : w2 = 0 := by
      rw [hboth.1, hboth.2] at ha
      linarith
    have hspq : sp = sq_ := by
      have hsp_ne : sp ≠ 0 := ne_of_gt hsp
      have hsq_ne : sq_ ≠ 0 := ne_of_gt hsq
      simp only [w2] at hw2_0
      field_simp [hsp_ne, hsq_ne] at hw2_0
      linarith
    apply hpq
    apply KleinPoint.ext
    funext i
    fin_cases i
    · have h0 := hboth.1
      simp only [w0, hspq] at h0
      have : (p.val 0 - q.val 0) / sq_ = 0 := by linarith [sub_div (p.val 0) (q.val 0) sq_]
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right (ne_of_gt hsq))
    · have h1' := hboth.2
      simp only [w1, hspq] at h1'
      have : (p.val 1 - q.val 1) / sq_ = 0 := by linarith [sub_div (p.val 1) (q.val 1) sq_]
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right (ne_of_gt hsq))
  apply col_2D a.val b.val c.val
  rcases hw_ne with hw0 | hw1
  · have hmul : w0 * ((a.val 0 - b.val 0) * (b.val 1 - c.val 1) -
        (a.val 1 - b.val 1) * (b.val 0 - c.val 0)) = 0 := by
      calc
        w0 * ((a.val 0 - b.val 0) * (b.val 1 - c.val 1) -
            (a.val 1 - b.val 1) * (b.val 0 - c.val 0))
            = (w0 * (a.val 0 - b.val 0) + w1 * (a.val 1 - b.val 1)) * (b.val 1 - c.val 1) -
              (w0 * (b.val 0 - c.val 0) + w1 * (b.val 1 - c.val 1)) * (a.val 1 - b.val 1) := by
          ring
        _ = 0 := by rw [h1, h2]; ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left hw0
    linarith
  · have hmul : w1 * ((a.val 0 - b.val 0) * (b.val 1 - c.val 1) -
        (a.val 1 - b.val 1) * (b.val 0 - c.val 0)) = 0 := by
      calc
        w1 * ((a.val 0 - b.val 0) * (b.val 1 - c.val 1) -
            (a.val 1 - b.val 1) * (b.val 0 - c.val 0))
            = (w0 * (b.val 0 - c.val 0) + w1 * (b.val 1 - c.val 1)) * (a.val 0 - b.val 0) -
              (w0 * (a.val 0 - b.val 0) + w1 * (a.val 1 - b.val 1)) * (b.val 0 - c.val 0) := by
          ring
        _ = 0 := by rw [h1, h2]; ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left hw1
    linarith

/-- Axiom `A9'` holds in the 2D Klein disk over any real closed field. -/
theorem klein_upperDim'_2D :
    UpperDim' (kleinBet (R := R) (n := 1)) (kleinCong (R := R) (n := 1)) :=
  (upperDim_iff_upperDim'
    (fun (a b : KleinPoint R 1) ↦
      cartBet_of_cartBetE ((cartBetE_iff a.val a.val b.val).mpr (Or.inl rfl)))
    (fun (a b : KleinPoint R 1) ↦
      cartBet_of_cartBetE ((cartBetE_iff a.val b.val b.val).mpr (Or.inr rfl)))).mp
    klein_upperDim_2D

/-- Klein's 2D disk over any real closed field `R` is a model of Tarski's planar neutral
geometry (`A0`–`A9`, `main.tex:440`). -/
theorem klein_tarskiNeutral :
    TarskiNeutral (KleinPoint R 1)
      (kleinBet (R := R) (n := 1)) (kleinCong (R := R) (n := 1)) where
  point_eq_dec := klein_pointEqDec
  cong_symm := klein_congSymm
  cong_pseudo_trans := klein_congPseudoTrans
  cong_id := klein_congId
  segment_construction := klein_segmentConstruction
  five_segment := klein_fiveSegment
  bet_id := klein_betId
  inner_pasch := klein_innerPasch
  lower_dim := klein_lowerDim_2D
  upper_dim := klein_upperDim_2D

/-- Klein's 2D disk over any real closed field `R` satisfies the entire neutral fragment of the
Section 2.3 variant system (`A0, A1, A2', A3–A5, A7', A8, A9', A14, A15`). -/
theorem klein_variantNeutral :
    VariantNeutral (KleinPoint R 1)
      (kleinBet (R := R) (n := 1)) (kleinCong (R := R) (n := 1)) :=
  tarskiNeutral_to_variantNeutral klein_tarskiNeutral

end KleinRealClosedNeutral

section KleinContinuityReal

/-- Axiom `A11` (second-order continuity) holds in Klein's `(n + 1)`-dimensional model over `ℝ`
by Cartesian continuity and convexity of the open unit ball. -/
theorem klein_continuity_real {n : ℕ} :
    ContinuityAxiom (kleinBet (R := ℝ) (n := n)) := by
  intro Ξ Υ ⟨a, ha⟩
  by_cases hΞ : ∃ x, Ξ x
  · by_cases hΥ : ∃ y, Υ y
    · obtain ⟨x₀, hx₀⟩ := hΞ
      obtain ⟨y₀, hy₀⟩ := hΥ
      let Ξ' : (Fin (n + 1) → ℝ) → Prop := fun v ↦ ∃ x : KleinPoint ℝ n, Ξ x ∧ x.val = v
      let Υ' : (Fin (n + 1) → ℝ) → Prop := fun w ↦ ∃ y : KleinPoint ℝ n, Υ y ∧ y.val = w
      have hA' : ∃ a' : Fin (n + 1) → ℝ, ∀ v w, Ξ' v → Υ' w → cartBet a' v w := by
        refine ⟨a.val, fun v w ⟨x, hx, hxv⟩ ⟨y, hy, hyw⟩ ↦ ?_⟩
        rw [← hxv, ← hyw]
        exact ha x y hx hy
      obtain ⟨bVal, hbVal⟩ := cart_continuity_real Ξ' Υ' hA'
      have hb0 : cartBet x₀.val bVal y₀.val :=
        hbVal x₀.val y₀.val ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩
      obtain ⟨k, hk0, hk1, hbx⟩ := (cartBet_iff_exists x₀.val bVal y₀.val).mp hb0
      have hb_eq : bVal = x₀.val + k • (y₀.val - x₀.val) := eq_add_of_sub_eq' hbx
      have hb_lt1 : bVal ⬝ᵥ bVal < 1 := by
        rw [hb_eq]
        exact dotProduct_convex_lt_one x₀.norm_sq_lt_one y₀.norm_sq_lt_one hk0 hk1
      refine ⟨⟨bVal, hb_lt1⟩, fun x y hx hy ↦ ?_⟩
      exact hbVal x.val y.val ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    · exact ⟨KleinPoint.origin n, fun _ y _ hy ↦ absurd ⟨y, hy⟩ hΥ⟩
  · exact ⟨KleinPoint.origin n, fun x _ hx _ ↦ absurd ⟨x, hx⟩ hΞ⟩

/-- Axiom `A11'` holds in Klein's `(n + 1)`-dimensional model over `ℝ`. -/
theorem klein_continuity'_real {n : ℕ} :
    ContinuityAxiom' (kleinBet (R := ℝ) (n := n)) :=
  (continuity_iff_continuity'
    (fun (a b : KleinPoint ℝ n) ↦
      cartBet_of_cartBetE ((cartBetE_iff a.val a.val b.val).mpr (Or.inl rfl)))
    (fun (a b : KleinPoint ℝ n) ↦
      cartBet_of_cartBetE ((cartBetE_iff a.val b.val b.val).mpr (Or.inr rfl)))).mp
    klein_continuity_real

end KleinContinuityReal

section KleinIndependence

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `Lemma euclid` (`main.tex:430`, proof `main.tex:441-453`): Euclid's parallel postulate `A10`
does not hold in Klein's 2D model over any linearly ordered field `R`. -/
theorem klein_not_euclid : ¬ EuclidAxiom (kleinBet (R := R) (n := 1)) := by
  intro heuclid
  let a : KleinPoint R 1 := kleinPt2 0 0 (by norm_num)
  let b : KleinPoint R 1 := kleinPt2 0 (1 / 2) (by norm_num)
  let c : KleinPoint R 1 := kleinPt2 (1 / 2) 0 (by norm_num)
  let d : KleinPoint R 1 := kleinPt2 (1 / 4) (1 / 4) (by norm_num)
  let t : KleinPoint R 1 := kleinPt2 (1 / 2) (1 / 2) (by norm_num)
  have hadt : kleinBet a d t := by
    rw [kleinBet, cartBet_iff_exists]
    refine ⟨1 / 2, by positivity, by norm_num, ?_⟩
    funext i
    fin_cases i <;> simp only [a, d, t, kleinPt2, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, row2_zero, row2_one] <;> ring
  have hbdc : kleinBet b d c := by
    rw [kleinBet, cartBet_iff_exists]
    refine ⟨1 / 2, by positivity, by norm_num, ?_⟩
    funext i
    fin_cases i <;> simp only [b, d, c, kleinPt2, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, row2_zero, row2_one] <;> ring
  have had_ne : a ≠ d := by
    intro h
    have h0 : a.val 0 = d.val 0 := congr_arg (fun p : KleinPoint R 1 ↦ p.val 0) h
    simp only [a, d, kleinPt2, row2_zero] at h0
    have : (0 : R) < 1 / 4 := by positivity
    linarith
  obtain ⟨x, y, habx, hacy, hxty⟩ := heuclid a b c d t hadt hbdc had_ne
  -- From `Bet a b x`, deduce `x.val 0 = 0` and `1/2 ≤ x.val 1 < 1`.
  obtain ⟨kx, hkx0, hkx1, hbx⟩ := (cartBet_iff_exists a.val b.val x.val).mp habx
  have hbx0 : (0 : R) = kx * x.val 0 := by
    have h0 := congr_fun hbx 0
    simp only [a, b, kleinPt2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      row2_zero, sub_zero] at h0
    exact h0
  have hbx1 : (1 / 2 : R) = kx * x.val 1 := by
    have h1 := congr_fun hbx 1
    simp only [a, b, kleinPt2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      row2_one, sub_zero] at h1
    exact h1
  have hkx_pos : 0 < kx := by
    rcases eq_or_lt_of_le hkx0 with h0 | hp
    · exfalso
      rw [← h0, zero_mul] at hbx1
      have : (0 : R) < 1 / 2 := by positivity
      linarith
    · exact hp
  have hx0 : x.val 0 = 0 := (mul_eq_zero.mp hbx0.symm).resolve_left (ne_of_gt hkx_pos)
  have hx1_ge : 1 / 2 ≤ x.val 1 := by nlinarith
  have hx1_lt : x.val 1 < 1 := by
    have hxnorm : x.val 0 ^ 2 + x.val 1 ^ 2 < 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using x.norm_sq_lt_one
    rw [hx0] at hxnorm
    nlinarith
  -- From `Bet a c y`, deduce `y.val 1 = 0` and `1/2 ≤ y.val 0 < 1`.
  obtain ⟨ky, hky0, hky1, hcy⟩ := (cartBet_iff_exists a.val c.val y.val).mp hacy
  have hcy0 : (1 / 2 : R) = ky * y.val 0 := by
    have h0 := congr_fun hcy 0
    simp only [a, c, kleinPt2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      row2_zero, sub_zero] at h0
    exact h0
  have hcy1 : (0 : R) = ky * y.val 1 := by
    have h1 := congr_fun hcy 1
    simp only [a, c, kleinPt2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      row2_one, sub_zero] at h1
    exact h1
  have hky_pos : 0 < ky := by
    rcases eq_or_lt_of_le hky0 with h0 | hp
    · exfalso
      rw [← h0, zero_mul] at hcy0
      have : (0 : R) < 1 / 2 := by positivity
      linarith
    · exact hp
  have hy1 : y.val 1 = 0 := (mul_eq_zero.mp hcy1.symm).resolve_left (ne_of_gt hky_pos)
  have hy0_ge : 1 / 2 ≤ y.val 0 := by nlinarith
  have hy0_lt : y.val 0 < 1 := by
    have hynorm : y.val 0 ^ 2 + y.val 1 ^ 2 < 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using y.norm_sq_lt_one
    rw [hy1] at hynorm
    nlinarith
  -- From `Bet x t y`, apply the algebraic characterization of collinearity (`col_2D_iff`).
  have hdet := (col_2D_iff x.val t.val y.val).mp (Or.inl hxty)
  simp only [t, kleinPt2, row2_zero, row2_one, hx0, hy1] at hdet
  -- `hdet` forces `(x.val 1 - 1/2) * (y.val 0 - 1/2) = 1/4`, impossible since both factors `< 1/2`.
  have : (x.val 1 - 1 / 2) * (y.val 0 - 1 / 2) = 1 / 4 := by linarith
  have : (x.val 1 - 1 / 2) * (y.val 0 - 1 / 2) < 1 / 4 := by nlinarith
  linarith

/-- **Theorem 1** (`\label{klein-parallel}`, `main.tex:435-437`): Axiom `A10'` (Proclus'
parallel postulate) does not hold in Klein's 2D model over any linearly ordered field `R`. -/
theorem klein_not_proclus : ¬ ProclusAxiom (kleinBet (R := R) (n := 1)) := by
  intro hproclus
  let a : KleinPoint R 1 := kleinPt2 0 0 (by norm_num)
  let b : KleinPoint R 1 := kleinPt2 (1 / 2) 0 (by norm_num)
  let c : KleinPoint R 1 := kleinPt2 0 (1 / 2) (by norm_num)
  let d : KleinPoint R 1 := kleinPt2 (1 / 2) (1 / 2) (by norm_num)
  let m : KleinPoint R 1 := kleinPt2 (1 / 4) (1 / 4) (by norm_num)
  let q : KleinPoint R 1 := kleinPt2 (1 / 2) (1 / 8) (by norm_num)
  have hpar : Par (kleinBet (R := R) (n := 1)) a b c d := by
    left
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h0 : a.val 0 = b.val 0 := congr_arg (fun p : KleinPoint R 1 ↦ p.val 0) h
      simp only [a, b, kleinPt2, row2_zero] at h0
      have : (0 : R) < 1 / 2 := by positivity
      linarith
    · intro h
      have h0 : c.val 0 = d.val 0 := congr_arg (fun p : KleinPoint R 1 ↦ p.val 0) h
      simp only [c, d, kleinPt2, row2_zero] at h0
      have : (0 : R) < 1 / 2 := by positivity
      linarith
    · -- Coplanarity witness `m = (1/4, 1/4)` lies on both diagonals `ad` and `bc`.
      refine ⟨m, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · exact (col_2D_iff a.val d.val m.val).mpr (by
          simp only [a, d, m, kleinPt2, row2_zero, row2_one])
      · exact (col_2D_iff b.val c.val m.val).mpr (by
          simp only [b, c, m, kleinPt2, row2_zero, row2_one]; ring)
    · rintro ⟨x, hxab, hxcd⟩
      have h1 := (col_2D_iff x.val a.val b.val).mp hxab
      have h2 := (col_2D_iff x.val c.val d.val).mp hxcd
      simp only [a, b, c, d, kleinPt2, row2_zero, row2_one] at h1 h2
      have : (0 : R) < 1 / 4 := by positivity
      linarith
  have habp : Col (kleinBet (R := R) (n := 1)) a b a :=
    Or.inr (Or.inr (cartBet_of_cartBetE ((cartBetE_iff a.val a.val b.val).mpr (Or.inl rfl))))
  have hnabq : ¬ Col (kleinBet (R := R) (n := 1)) a b q := by
    intro h
    have hdet := (col_2D_iff a.val b.val q.val).mp h
    simp only [a, b, q, kleinPt2, row2_zero, row2_one] at hdet
    have : (0 : R) < 1 / 16 := by positivity
    linarith
  obtain ⟨y, hcdy, haqy⟩ := hproclus a b c d a q hpar habp hnabq
  have h1 := (col_2D_iff c.val d.val y.val).mp hcdy
  have h2 := (col_2D_iff a.val q.val y.val).mp haqy
  simp only [a, c, d, q, kleinPt2, row2_zero, row2_one] at h1 h2
  have hy1 : y.val 1 = 1 / 2 := by linarith
  have hy0 : y.val 0 = 2 := by linarith
  have hynorm : y.val 0 ^ 2 + y.val 1 ^ 2 < 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using y.norm_sq_lt_one
  rw [hy0, hy1] at hynorm
  have : (1 : R) ≤ 2 ^ 2 + (1 / 2 : R) ^ 2 := by
    have : (0 : R) < 1 := zero_lt_one
    linarith
  linarith

/-- Formal independence of Euclid's parallel postulate `A10` from Tarski's planar neutral
geometry plus second-order continuity `A11` (Section 4, `main.tex:387-454`). -/
theorem euclid_independent_of_tarskiNeutral :
    ¬ (∀ (Point : Type) (Bet : Point → Point → Point → Prop)
        (Cong : Point → Point → Point → Point → Prop),
        TarskiNeutral Point Bet Cong → ContinuityAxiom Bet → EuclidAxiom Bet) := by
  intro hall
  exact klein_not_euclid (R := ℝ)
    (hall (KleinPoint ℝ 1) (kleinBet (R := ℝ) (n := 1)) (kleinCong (R := ℝ) (n := 1))
      klein_tarskiNeutral klein_continuity_real)

/-- Formal independence of Proclus' parallel postulate `A10'` from the neutral axioms of the
Section 2.3 variant system plus Gupta's continuity axiom `A11'` (Theorem 1 / Section 4,
`main.tex:435-454`). -/
theorem proclus_independent_of_variantNeutral :
    ¬ (∀ (Point : Type) (Bet : Point → Point → Point → Prop)
        (Cong : Point → Point → Point → Point → Prop),
        VariantNeutral Point Bet Cong → ContinuityAxiom' Bet → ProclusAxiom Bet) := by
  intro hall
  exact klein_not_proclus (R := ℝ)
    (hall (KleinPoint ℝ 1) (kleinBet (R := ℝ) (n := 1)) (kleinCong (R := ℝ) (n := 1))
      klein_variantNeutral klein_continuity'_real)

end KleinIndependence

end Papers.arxiv_2401_11904
