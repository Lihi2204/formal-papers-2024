module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.AnsatzSolutions
public import Papers.arxiv_2406_12855.TypeOneAnsatz
import Papers.arxiv_2406_12855.MovingFrameCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type 2 Spin Field Coefficient Extraction (Section 3.2)

This module formalizes the unique coefficient extraction theorem for Type 2 spin fields
$\psi = f + \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$ from Section 3.2 of Shou-Jyun Zou,
*Moving frame and spin field representations of submanifolds in flat space* (`arXiv:2406.12855v1`),
together with a non-degenerate witness showing non-vanishing extrinsic curvature and normal
connection.

## Main declarations

- `type2SpinField_killing_coefficients`: if a normalized differentiable Type 2 spin field
  $\psi = f + \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$ with $f \neq 0$ solves the Killing spin field
  equation with antisymmetric $\omega, A$, then $\omega = 0$, $H = \mathrm{type2Extrinsic}(f, f_1)$,
  and $A = \mathrm{type2NormalConnection}(f, f_1)$.
- `type2SpinField_nonvacuity`: unconditional non-degenerate witness on an open neighborhood
  $U \subseteq \mathbb{R}^{1,3}$ with non-constant $f, f_1$ and non-vanishing $H$ and $A$.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Section 3.2 (lines 621–669), `arXiv:2406.12855v1`.

## Formalization notes

None in Section 3.2.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-! ### Shared Multivector Coordinate and Algebraic Helpers -/

private theorem sum_univ_congr {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ h i

private theorem sum_pair_antidiag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (g : ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, g a b *
      (if a = i ∧ b = j then (1 : ℝ) else if a = j ∧ b = i then -1 else 0)) =
    g i j - g j i := by simpa [smul_eq_mul, mul_comm] using ansatzSumPairAntidiagSmul hij g

private theorem eHat_tangent1_sq : eHat (tangentIdx 1) * eHat (tangentIdx 1) = 1 := by
  rw [eHat_mul_self, show (1 : Fin 4) = Fin.succ 0 from rfl, eta_tangentIdx_succ, map_one]

private theorem multivectorCoords_eHat_mul_eHat_eq_zero_of_card_ne_two
    {s : Finset (Fin 10)} (hs : s.card ≠ 2) {I J : Fin 10} (hIJ : I ≠ J) :
    multivectorCoords (eHat I * eHat J) s = 0 := by
  rcases lt_trichotomy I J with hlt | rfl | hgt
  · rw [ansatzMultivectorCoordsEHatMulEHatOfLt hlt, Pi.single_eq_of_ne]
    intro h; rw [h, Finset.card_pair hIJ] at hs; exact hs rfl
  · exact absurd rfl hIJ
  · rw [eHat_mul_eHat_of_ne hIJ, map_neg, Pi.neg_apply,
      ansatzMultivectorCoordsEHatMulEHatOfLt hgt, Pi.single_eq_of_ne, neg_zero]
    intro h; rw [h, Finset.card_pair hIJ.symm] at hs; exact hs rfl

private theorem multivectorCoords_eHat_mul_eHat_pair
    {A B : Fin 10} (hAB : A < B) (I J : Fin 10) :
    multivectorCoords (eHat I * eHat J) {A, B} =
      if I = A ∧ J = B then 1 else if I = B ∧ J = A then -1 else 0 := by
  have hneq {X Y : Fin 10} (h1 : ¬(X = A ∧ Y = B)) (h2 : ¬(X = B ∧ Y = A)) :
      ({A, B} : Finset (Fin 10)) ≠ {X, Y} := fun heq ↦ by
    have ha : A ∈ ({X, Y} : Finset (Fin 10)) := heq ▸ Finset.mem_insert_self _ _
    have hb : B ∈ ({X, Y} : Finset (Fin 10)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact hAB.ne rfl | exact h1 ⟨rfl, rfl⟩ | exact h2 ⟨rfl, rfl⟩
  rcases lt_trichotomy I J with hlt | rfl | hgt
  · rw [ansatzMultivectorCoordsEHatMulEHatOfLt hlt, Pi.single_apply]
    have hp2 : ¬(I = B ∧ J = A) := fun ⟨hi, hj⟩ ↦ hAB.asymm (hi ▸ hj ▸ hlt)
    by_cases hp1 : I = A ∧ J = B <;> simp [hp1, hp2, hneq]
  · simp [show ¬(I = A ∧ I = B) from fun ⟨ha, hb⟩ ↦ hAB.ne (ha.symm.trans hb),
      show ¬(I = B ∧ I = A) from fun ⟨ha, hb⟩ ↦ hAB.ne (hb.symm.trans ha), eHat_mul_self,
      Algebra.algebraMap_eq_smul_one, ansatzMultivectorCoordsOne]
  · rw [eHat_mul_eHat_of_ne hgt.ne', map_neg, Pi.neg_apply,
      ansatzMultivectorCoordsEHatMulEHatOfLt hgt, Pi.single_apply]
    have hp1 : ¬(I = A ∧ J = B) := fun ⟨hi, hj⟩ ↦ hAB.asymm (hi ▸ hj ▸ hgt)
    by_cases hp2 : I = B ∧ J = A
    · obtain ⟨rfl, rfl⟩ := hp2; simp [hp1]
    · simp [hp1, hp2, show ({A, B} : Finset (Fin 10)) ≠ {J, I} from
        fun h ↦ hneq hp1 hp2 (h.trans (Finset.pair_comm J I))]

private theorem multivectorCoords_eHat_quad_eq_zero_of_card_ne_four
    {s : Finset (Fin 10)} (hs : s.card ≠ 4) {a b c d : Fin 10}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    multivectorCoords (eHat a * eHat b * eHat c * eHat d) s = 0 := by
  let inv (p q r u : Fin 10) : ℕ :=
    (if q < p then 1 else 0) + (if r < p then 1 else 0) + (if u < p then 1 else 0) +
    (if r < q then 1 else 0) + (if u < q then 1 else 0) + (if u < r then 1 else 0)
  suffices hmain : ∀ n p q r u, p ≠ q → p ≠ r → p ≠ u → q ≠ r → q ≠ u → r ≠ u →
      inv p q r u = n → multivectorCoords (eHat p * eHat q * eHat r * eHat u) s = 0 from
    hmain (inv a b c d) a b c d hab hac had hbc hbd hcd rfl
  intro n; induction n with
  | zero =>
    intro p q r u hpq hpr hpu hqr hqu hru hinv
    have hz {x y : Fin 10} (hne : x ≠ y) (h : (if y < x then 1 else 0) = 0) : x < y :=
      lt_of_le_of_ne (not_lt.mp fun hlt ↦ by simp [hlt] at h) hne
    rw [ansatzMultivectorCoordsEHatQuadOfLt (hz hpq (by dsimp [inv] at hinv; omega))
      (hz hqr (by dsimp [inv] at hinv; omega)) (hz hru (by dsimp [inv] at hinv; omega)),
      Pi.single_eq_of_ne]
    intro h; have hc : ({p, q, r, u} : Finset (Fin 10)).card = 4 := by
      simp [hpq, hpr, hpu, hqr, hqu, hru]
    rw [h, hc] at hs; exact hs rfl
  | succ n ih =>
    intro p q r u hpq hpr hpu hqr hqu hru hinv
    by_cases hqp : q < p
    · rw [show eHat p * eHat q * eHat r * eHat u = -(eHat q * eHat p * eHat r * eHat u) from by
        rw [eHat_mul_eHat_of_ne hpq, neg_mul, neg_mul], map_neg, Pi.neg_apply, neg_eq_zero]
      exact ih q p r u hpq.symm hqr hqu hpr hpu hru
        (by dsimp [inv] at hinv ⊢; simp [hqp, hqp.asymm] at hinv ⊢; omega)
    · by_cases hrq : r < q
      · rw [show eHat p * eHat q * eHat r * eHat u = -(eHat p * eHat r * eHat q * eHat u) from by
          rw [mul_assoc (eHat p), eHat_mul_eHat_of_ne hqr, mul_neg, neg_mul, ← mul_assoc],
          map_neg, Pi.neg_apply, neg_eq_zero]
        exact ih p r q u hpr hpq hpu hqr.symm hru hqu
          (by dsimp [inv] at hinv ⊢; simp [hrq, hrq.asymm] at hinv ⊢; omega)
      · have hur : u < r := by
          have h1 := lt_of_le_of_ne (not_lt.mp hqp) hpq
          have h2 := lt_of_le_of_ne (not_lt.mp hrq) hqr
          by_contra h; have h3 := lt_of_le_of_ne (not_lt.mp h) hru
          dsimp [inv] at hinv; simp [hqp, hrq, h, (h1.trans h2).asymm,
            ((h1.trans h2).trans h3).asymm, (h2.trans h3).asymm] at hinv
        rw [show eHat p * eHat q * eHat r * eHat u = -(eHat p * eHat q * eHat u * eHat r) from by
          rw [mul_assoc (eHat p * eHat q), eHat_mul_eHat_of_ne hru, mul_neg, ← mul_assoc],
          map_neg, Pi.neg_apply, neg_eq_zero]
        exact ih p q u r hpq hpu hpr hqu hqr hru.symm
          (by dsimp [inv] at hinv ⊢; simp [hur, hur.asymm] at hinv ⊢; omega)

private theorem eHat_mul_cancel_mid (x y : Cl19) (I : Fin 10) :
    (x * eHat I) * (eHat I * y) = eta I • (x * y) := by
  rw [mul_assoc, ← mul_assoc (eHat I), eHat_mul_self, Algebra.algebraMap_eq_smul_one,
    Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]

private theorem eHat_swap_mid (x y : Cl19) {I J : Fin 10} (hIJ : I ≠ J) :
    x * eHat I * eHat J * y = -(x * eHat J * eHat I * y) := by
  rw [mul_assoc x, eHat_mul_eHat_of_ne hIJ, mul_neg, neg_mul, ← mul_assoc]

/-! ### Section 3.2: Type 2 Coefficient Extraction -/

private theorem type2_coords_omega {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (f1 : Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha : Fin 4) {s : Finset (Fin 10)} (hs4 : s.card ≠ 4) :
    (∑ k : Fin 6, ∑ mu : Fin 4, ∑ nu : Fin 4, f1 k * (1 / 4 * (omega x alpha mu nu *
        multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu) *
          (eHat (tangentIdx 1) * eHat (normalIdx k))) s))) =
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ k : Fin 6, omega x alpha mu 1 * f1 k *
        multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx k)) s := by
  have hu1 := eHat_tangent1_sq; have heta1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
  let g : Fin 4 → Fin 4 → ℝ := fun a b ↦ (1 / 4 : ℝ) * (omega x alpha a b *
    (∑ k : Fin 6, f1 k * multivectorCoords (eHat (tangentIdx a) * eHat (normalIdx k)) s))
  have hpull (mu nu : Fin 4) : (∑ k : Fin 6, f1 k * (1 / 4 * (omega x alpha mu nu *
        multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu) *
          (eHat (tangentIdx 1) * eHat (normalIdx k))) s))) =
      (if nu = 1 then g mu 1 else 0) + (if mu = 1 then g nu 1 else 0) := by
    by_cases hmunu : mu = nu
    · subst hmunu; have h0 : omega x alpha mu mu = 0 := by linarith [homega x alpha mu mu]
      rcases eq_or_ne mu 1 with rfl | hm1
      · simp [g, h0]
      · simp [g, h0, hm1]
    · by_cases hn1 : nu = 1
      · subst hn1; simp only [g, ↓reduceIte, hmunu, add_zero, Finset.mul_sum]
        exact sum_univ_congr fun k ↦ by rw [eHat_mul_cancel_mid, heta1, one_smul]; ring
      · by_cases hm1 : mu = 1
        · subst hm1; simp only [g, hn1, ↓reduceIte, zero_add, Finset.mul_sum]
          refine sum_univ_congr fun k ↦ ?_
          rw [show eHat (tangentIdx 1) * eHat (tangentIdx nu) * (eHat (tangentIdx 1) *
              eHat (normalIdx k)) = -(eHat (tangentIdx nu) * eHat (normalIdx k)) from by
            rw [← mul_assoc, eHat_swap_mid _ _ (tangentIdx_inj.ne.mpr hn1), hu1, one_mul],
            map_neg, Pi.neg_apply, homega x alpha 1 nu]; ring
        · simp only [hn1, hm1, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← mul_assoc (eHat (tangentIdx mu) * eHat (tangentIdx nu)),
            multivectorCoords_eHat_quad_eq_zero_of_card_ne_four hs4 (tangentIdx_inj.ne.mpr hmunu)
              (tangentIdx_inj.ne.mpr hm1) (tangentIdx_ne_normalIdx mu k)
              (tangentIdx_inj.ne.mpr hn1) (tangentIdx_ne_normalIdx nu k)
              (tangentIdx_ne_normalIdx 1 k), mul_zero, mul_zero, mul_zero]
  rw [Finset.sum_comm]; refine (sum_univ_congr fun mu ↦ Finset.sum_comm).trans ?_
  simp only [hpull, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_irrel, Finset.sum_const_zero, ← two_mul, g, Finset.mul_sum]
  exact sum_univ_congr fun mu ↦ sum_univ_congr fun k ↦ by ring

private theorem type2_coords_H {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    (f1 : Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha : Fin 4) {s : Finset (Fin 10)} (hs4 : s.card ≠ 4) :
    (∑ k : Fin 6, ∑ mu : Fin 4, ∑ i : Fin 6, f1 k * (1 / 2 * (H x alpha mu i *
        multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i) *
          (eHat (tangentIdx 1) * eHat (normalIdx k))) s))) =
      (if s = ∅ then -(1 / 2 : ℝ) * ∑ k : Fin 6, H x alpha 1 k * f1 k else 0) -
      (1 / 2 : ℝ) * ∑ k : Fin 6, ∑ i ∈ Finset.univ.erase k, H x alpha 1 i * f1 k *
        multivectorCoords (eHat (normalIdx i) * eHat (normalIdx k)) s +
      (1 / 2 : ℝ) * ∑ mu ∈ Finset.univ.erase (1 : Fin 4), ∑ k : Fin 6, H x alpha mu k * f1 k *
        multivectorCoords (eHat (tangentIdx 1) * eHat (tangentIdx mu)) s := by
  have hu1 := eHat_tangent1_sq
  let t0 : Fin 6 → ℝ := fun k ↦ -(1 / 2 : ℝ) * (H x alpha 1 k * f1 k) * (if s = ∅ then 1 else 0)
  let t1 : Fin 6 → Fin 6 → ℝ := fun k i ↦ (1 / 2 : ℝ) * (H x alpha 1 i * f1 k *
    multivectorCoords (eHat (normalIdx i) * eHat (normalIdx k)) s)
  let t2 : Fin 6 → Fin 4 → ℝ := fun k mu ↦ (1 / 2 : ℝ) * (H x alpha mu k * f1 k *
    multivectorCoords (eHat (tangentIdx 1) * eHat (tangentIdx mu)) s)
  have hterm (k : Fin 6) (mu : Fin 4) (i : Fin 6) : f1 k * (1 / 2 * (H x alpha mu i *
        multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i) *
          (eHat (tangentIdx 1) * eHat (normalIdx k))) s)) =
      if mu = 1 then if i = k then t0 k else -t1 k i
      else if i = k then t2 k mu else 0 := by
    by_cases hm1 : mu = 1
    · subst hm1; by_cases hik : i = k
      · subst hik
        rw [show eHat (tangentIdx 1) * eHat (normalIdx i) * (eHat (tangentIdx 1) *
            eHat (normalIdx i)) = (-1 : ℝ) • (1 : Cl19) from by
          rw [eHat_mul_eHat_sq_of_ne (tangentIdx_ne_normalIdx 1 i), eta_normalIdx, mul_one,
            show (1 : Fin 4) = Fin.succ 0 from rfl, eta_tangentIdx_succ, map_one,
            ← Algebra.algebraMap_eq_smul_one, map_neg, map_one],
          map_smul, Pi.smul_apply, smul_eq_mul, ansatzMultivectorCoordsOne, Pi.single_apply]
        simp only [t0, ↓reduceIte]; split_ifs <;> simp; ring
      · rw [show eHat (tangentIdx 1) * eHat (normalIdx i) * (eHat (tangentIdx 1) *
            eHat (normalIdx k)) = -(eHat (normalIdx i) * eHat (normalIdx k)) from by
          rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx i 1), hu1, one_mul],
          map_neg, Pi.neg_apply]; simp only [t1, ↓reduceIte, hik]; ring
    · by_cases hik : i = k
      · subst hik
        rw [show eHat (tangentIdx mu) * eHat (normalIdx i) * (eHat (tangentIdx 1) *
            eHat (normalIdx i)) = eHat (tangentIdx 1) * eHat (tangentIdx mu) from by
          rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx i 1),
            mul_assoc (eHat (tangentIdx mu) * eHat (tangentIdx 1)), eHat_mul_self, eta_normalIdx,
            map_one, mul_one, eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr hm1), neg_neg]]
        simp only [t2, hm1, ↓reduceIte]; ring
      · simp only [hm1, hik, ↓reduceIte, ← mul_assoc (eHat (tangentIdx mu) * eHat (normalIdx i))]
        rw [multivectorCoords_eHat_quad_eq_zero_of_card_ne_four hs4 (tangentIdx_ne_normalIdx mu i)
          (tangentIdx_inj.ne.mpr hm1) (tangentIdx_ne_normalIdx mu k) (normalIdx_ne_tangentIdx i 1)
          (normalIdx_inj.ne.mpr hik) (tangentIdx_ne_normalIdx 1 k), mul_zero, mul_zero, mul_zero]
  have hsplit_mu (k : Fin 6) : (∑ mu : Fin 4, ∑ i : Fin 6, if mu = 1 then
        if i = k then t0 k else -t1 k i else if i = k then t2 k mu else 0) =
      (t0 k - ∑ i ∈ Finset.univ.erase k, t1 k i) + ∑ mu ∈ Finset.univ.erase (1 : Fin 4),
        t2 k mu := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 4)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, sub_eq_add_neg]; congr 1
    · congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    · exact Finset.sum_congr rfl fun mu hmu ↦ by simp [(Finset.mem_erase.mp hmu).1]
  simp only [hterm, hsplit_mu, t0, t1, t2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase (1 : Fin 4))]
  simp_rw [← Finset.sum_mul]; split_ifs <;> ring

private theorem type2_coords_A {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (f1 : Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha : Fin 4) {s : Finset (Fin 10)} (hs4 : s.card ≠ 4) :
    (∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, f1 k * (1 / 4 * (A x alpha i j *
        multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j) *
          (eHat (tangentIdx 1) * eHat (normalIdx k))) s))) =
      (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ k : Fin 6, A x alpha i k * f1 k *
        multivectorCoords (eHat (tangentIdx 1) * eHat (normalIdx i)) s := by
  let c : Fin 6 → Fin 6 → ℝ := fun i k ↦ (1 / 4 : ℝ) * (A x alpha i k * f1 k *
    multivectorCoords (eHat (tangentIdx 1) * eHat (normalIdx i)) s)
  have hterm (k i j : Fin 6) : f1 k * (1 / 4 * (A x alpha i j *
        multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j) *
          (eHat (tangentIdx 1) * eHat (normalIdx k))) s)) =
      (if j = k then c i k else 0) + (if i = k then c j k else 0) := by
    by_cases hij : i = j
    · subst hij; have h0 : A x alpha i i = 0 := by linarith [hA x alpha i i]
      rcases eq_or_ne i k with rfl | hik
      · simp [c, h0]
      · simp [c, h0, hik]
    · by_cases hjk : j = k
      · subst hjk
        rw [show eHat (normalIdx i) * eHat (normalIdx j) * (eHat (tangentIdx 1) *
            eHat (normalIdx j)) = eHat (tangentIdx 1) * eHat (normalIdx i) from by
          rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx j 1),
            mul_assoc (eHat (normalIdx i) * eHat (tangentIdx 1)), eHat_mul_self, eta_normalIdx,
            map_one, mul_one, eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx i 1), neg_neg]]
        simp only [↓reduceIte, hij, add_zero, c]; ring
      · by_cases hik : i = k
        · subst hik
          rw [show eHat (normalIdx i) * eHat (normalIdx j) * (eHat (tangentIdx 1) *
              eHat (normalIdx i)) = -(eHat (tangentIdx 1) * eHat (normalIdx j)) from by
            rw [← mul_assoc, eHat_swap_mid _ _ (normalIdx_ne_tangentIdx j 1),
              eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx i 1), neg_mul, neg_mul, neg_neg,
              mul_assoc (eHat (tangentIdx 1) * eHat (normalIdx i)),
              eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hij)), mul_neg,
              ← mul_assoc (eHat (tangentIdx 1) * eHat (normalIdx i)),
              mul_assoc (eHat (tangentIdx 1)), eHat_mul_self, eta_normalIdx, map_one, mul_one],
            map_neg, Pi.neg_apply, hA x alpha i j]; simp only [hjk, ↓reduceIte, zero_add, c]; ring
        · simp only [hjk, hik, ↓reduceIte, add_zero,
            ← mul_assoc (eHat (normalIdx i) * eHat (normalIdx j))]
          rw [multivectorCoords_eHat_quad_eq_zero_of_card_ne_four hs4 (normalIdx_inj.ne.mpr hij)
            (normalIdx_ne_tangentIdx i 1) (normalIdx_inj.ne.mpr hik) (normalIdx_ne_tangentIdx j 1)
            (normalIdx_inj.ne.mpr hjk) (tangentIdx_ne_normalIdx 1 k), mul_zero, mul_zero, mul_zero]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show (∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, if i = k then c j k else 0) =
      ∑ k : Fin 6, ∑ j : Fin 6, c j k from sum_univ_congr fun k ↦ by rw [Finset.sum_comm]; simp,
    ← two_mul, Finset.sum_comm (f := fun k i ↦ c i k)]
  simp only [c, Finset.mul_sum]; exact sum_univ_congr fun i ↦ sum_univ_congr fun k ↦ by ring

private theorem sum_mul_const_pull {α β : Type*} [Fintype α] [Fintype β]
    (f c : ℝ) (g h : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f * (c * (g a b * h a b))) = c * ∑ a : α, ∑ b : β, g a b * f * h a b := by
  simp only [Finset.mul_sum]
  exact sum_univ_congr fun _ ↦ sum_univ_congr fun _ ↦ by ring

private theorem sum_antisymm_empty_zero {ι : Type*} [Fintype ι]
    (c : ι → ι → ℝ) (hc : ∀ a b, c a b = -c b a) (f : ℝ)
    (idx : ι → Fin 10) (hidx : Function.Injective idx) :
    (∑ a : ι, ∑ b : ι, c a b * f * multivectorCoords (eHat (idx a) * eHat (idx b)) ∅) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
    rcases eq_or_ne a b with rfl | hab
    · simp [show c a a = 0 by linarith [hc a a]]
    · rw [multivectorCoords_eHat_mul_eHat_eq_zero_of_card_ne_two (by simp) (hidx.ne hab),
        mul_zero]

private theorem killingBivector_mul_type2_coords
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (f : ℝ) (f1 : Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha : Fin 4)
    {s : Finset (Fin 10)} (hs : s.card ≤ 2) :
    multivectorCoords (killingBivector omega H A x alpha * type2SpinField f f1) s =
      (if s = ∅ then -(1 / 2 : ℝ) * ∑ k : Fin 6, H x alpha 1 k * f1 k else 0) +
      (1 / 4 : ℝ) * ∑ mu : Fin 4, ∑ nu : Fin 4, omega x alpha mu nu * f *
        multivectorCoords (eHat (tangentIdx mu) * eHat (tangentIdx nu)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ i : Fin 6, H x alpha mu i * f *
        multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx i)) s +
      (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, A x alpha i j * f *
        multivectorCoords (eHat (normalIdx i) * eHat (normalIdx j)) s +
      (1 / 2 : ℝ) * ∑ mu : Fin 4, ∑ k : Fin 6, omega x alpha mu 1 * f1 k *
        multivectorCoords (eHat (tangentIdx mu) * eHat (normalIdx k)) s -
      (1 / 2 : ℝ) * ∑ k : Fin 6, ∑ i ∈ Finset.univ.erase k, H x alpha 1 i * f1 k *
        multivectorCoords (eHat (normalIdx i) * eHat (normalIdx k)) s +
      (1 / 2 : ℝ) * ∑ mu ∈ Finset.univ.erase (1 : Fin 4), ∑ k : Fin 6, H x alpha mu k * f1 k *
        multivectorCoords (eHat (tangentIdx 1) * eHat (tangentIdx mu)) s +
      (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ k : Fin 6, A x alpha i k * f1 k *
        multivectorCoords (eHat (tangentIdx 1) * eHat (normalIdx i)) s := by
  have hs4 : s.card ≠ 4 := by omega
  conv_lhs =>
    rw [killingBivector_def, type2SpinField_def]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_one, map_add, map_sum, map_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [type2_coords_omega homega f1 x alpha hs4, type2_coords_H f1 x alpha hs4,
    type2_coords_A hA f1 x alpha hs4, sum_mul_const_pull f (1 / 4 : ℝ),
    sum_mul_const_pull f (1 / 2 : ℝ), sum_mul_const_pull f (1 / 4 : ℝ)]
  split_ifs <;> ring

private theorem sum_fin4_fin6_pair_eq (mu : Fin 4) (i : Fin 6) (g : Fin 4 → Fin 6 → ℝ) :
    (∑ rho : Fin 4, ∑ j : Fin 6, g rho j * (if rho = mu ∧ j = i then (1 : ℝ) else 0)) =
      g mu i := by
  rw [Finset.sum_eq_single mu (fun rho _ hrho ↦ by simp [hrho])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Type 2 Component Extraction Theorem (Section 3.2, eqs. 641–660): if a normalized Type 2
spin field with $f \neq 0$ solves the Killing spin field equation with antisymmetric $\omega, A$,
then $\omega$, $H$, and $A$ are uniquely determined as `0`, `type2Extrinsic`, and
`type2NormalConnection`. -/
theorem type2SpinField_killing_coefficients {U : Set (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {f1 : (Fin 4 → ℝ) → Fin 6 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf1 : ∀ x ∈ U, ∀ k : Fin 6, DifferentiableAt ℝ (fun y ↦ f1 y k) x)
    (hf_ne : ∀ x ∈ U, f x ≠ 0) (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ k : Fin 6, (f1 x k) ^ 2 = 1)
    (hsol : SatisfiesKillingSpinEq U (fun x ↦ type2SpinField (f x) (f1 x)) omega H A) :
    ∀ x ∈ U, omega x = 0 ∧ H x = type2Extrinsic f f1 x ∧ A x = type2NormalConnection f f1 x := by
  rw [satisfiesKillingSpinEq_iff] at hsol; intro x hx; have hfn : f x ≠ 0 := hf_ne x hx
  have hlhs_coords (alpha : Fin 4) (s : Finset (Fin 10)) :
      multivectorCoords (partialCl alpha (fun y ↦ type2SpinField (f y) (f1 y)) x) s =
        fderiv ℝ f x (Pi.single alpha 1) * multivectorCoords (1 : Cl19) s +
          ∑ k : Fin 6, fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1) *
            multivectorCoords (eHat (tangentIdx 1) * eHat (normalIdx k)) s := by
    simp only [type2SpinField_def]
    rw [ansatzPartialClScalarAddSumSmul _ (hf x hx) (hf1 x hx) alpha,
      Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_sum]
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have heq (alpha : Fin 4) := congrArg multivectorCoords (hsol.2 x hx alpha)
  have hzero_pair {I J : Fin 10} (hIJ : I ≠ J) : multivectorCoords (eHat I * eHat J) ∅ = 0 :=
    multivectorCoords_eHat_mul_eHat_eq_zero_of_card_ne_two (by simp) hIJ
  let δ : Fin 10 → Fin 10 → Fin 10 → Fin 10 → ℝ := fun I J A0 B0 ↦
    if I = A0 ∧ J = B0 then 1 else if I = B0 ∧ J = A0 then -1 else 0
  have hpair (alpha : Fin 4) {A0 B0 : Fin 10} (hAB : A0 < B0) :
      ∑ k : Fin 6, fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1) *
        δ (tangentIdx 1) (normalIdx k) A0 B0 =
      (1 / 4 : ℝ) * ∑ m : Fin 4, ∑ n : Fin 4,
        omega x alpha m n * f x * δ (tangentIdx m) (tangentIdx n) A0 B0 +
      (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ i : Fin 6,
        H x alpha m i * f x * δ (tangentIdx m) (normalIdx i) A0 B0 +
      (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6,
        A x alpha i j * f x * δ (normalIdx i) (normalIdx j) A0 B0 +
      (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ k : Fin 6,
        omega x alpha m 1 * f1 x k * δ (tangentIdx m) (normalIdx k) A0 B0 -
      (1 / 2 : ℝ) * ∑ k : Fin 6, ∑ i ∈ Finset.univ.erase k,
        H x alpha 1 i * f1 x k * δ (normalIdx i) (normalIdx k) A0 B0 +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.univ.erase (1 : Fin 4), ∑ k : Fin 6,
        H x alpha m k * f1 x k * δ (tangentIdx 1) (tangentIdx m) A0 B0 +
      (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ k : Fin 6,
        A x alpha i k * f1 x k * δ (tangentIdx 1) (normalIdx i) A0 B0 := by
    have h0 := congrFun (heq alpha) {A0, B0}
    have hne : ({A0, B0} : Finset (Fin 10)) ≠ ∅ := Finset.insert_ne_empty _ _
    rw [hlhs_coords alpha {A0, B0}, killingBivector_mul_type2_coords homega hA (f x) (f1 x)
      x alpha (Finset.card_pair hAB.ne).le] at h0
    simp only [ansatzMultivectorCoordsOne, Pi.single_eq_of_ne hne,
      multivectorCoords_eHat_mul_eHat_pair hAB, hne, ↓reduceIte, mul_zero, zero_add] at h0
    exact h0
  have heq0 (alpha : Fin 4) : fderiv ℝ f x (Pi.single alpha 1) =
      -(1 / 2 : ℝ) * ∑ k : Fin 6, H x alpha 1 k * f1 x k := by
    have h0 := congrFun (heq alpha) ∅; rw [hlhs_coords alpha ∅,
      killingBivector_mul_type2_coords homega hA (f x) (f1 x) x alpha (by simp)] at h0
    simp only [ansatzMultivectorCoordsOne, Pi.single_eq_same, mul_one, ↓reduceIte,
      hzero_pair (tangentIdx_ne_normalIdx _ _), mul_zero, Finset.sum_const_zero, add_zero] at h0
    rw [sum_antisymm_empty_zero (omega x alpha) (homega x alpha) (f x) tangentIdx
        (fun _ _ h ↦ tangentIdx_inj.mp h),
      sum_antisymm_empty_zero (A x alpha) (hA x alpha) (f x) normalIdx
        (fun _ _ h ↦ normalIdx_inj.mp h),
      Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun _ hi ↦ by
        rw [hzero_pair (normalIdx_inj.ne.mpr (Finset.mem_erase.mp hi).1), mul_zero]),
      Finset.sum_eq_zero (fun _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [hzero_pair (tangentIdx_inj.ne.mpr (Finset.mem_erase.mp hm).1.symm), mul_zero])] at h0
    linarith
  have heq_f1 (alpha : Fin 4) (k : Fin 6) : fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1) =
      (1 / 2 : ℝ) * H x alpha 1 k * f x + (1 / 2 : ℝ) * ∑ j : Fin 6, A x alpha k j * f1 x j := by
    have h0 := hpair alpha (A0 := tangentIdx 1) (B0 := normalIdx k)
      (Fin.lt_def.mpr (by simp only [tangentIdx_val, normalIdx_val]; omega))
    simp only [δ, tangentIdx_inj, normalIdx_inj, tangentIdx_ne_normalIdx, normalIdx_ne_tangentIdx,
      and_false, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      sub_zero, true_and] at h0
    rw [sum_fin4_fin6_pair_eq 1 k (fun r i ↦ H x alpha r i * f x),
      sum_fin4_fin6_pair_eq 1 k (fun r j ↦ omega x alpha r 1 * f1 x j),
      show omega x alpha 1 1 = 0 by linarith [homega x alpha 1 1], zero_mul, mul_zero, add_zero]
      at h0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    rw [show ∑ i : Fin 6, ∑ j : Fin 6, (if i = k then A x alpha i j * f1 x j else 0) =
      ∑ j : Fin 6, A x alpha k j * f1 x j from by rw [Finset.sum_comm]; simp] at h0; linarith
  have heq_omega_1 (alpha mu : Fin 4) (hm1 : mu ≠ 1) :
      0 = (1 / 2 : ℝ) * omega x alpha 1 mu * f x +
        (1 / 2 : ℝ) * ∑ k : Fin 6, H x alpha mu k * f1 x k := by
    have hsum_single (c : ℝ) : (∑ r ∈ Finset.univ.erase (1 : Fin 4), ∑ k : Fin 6,
          H x alpha r k * f1 x k * (if r = mu then c else 0)) =
        c * ∑ k : Fin 6, H x alpha mu k * f1 x k := by
      rw [Finset.sum_eq_single mu (fun r _ hr ↦ by simp [hr])
        (fun hni ↦ absurd (Finset.mem_erase.mpr ⟨hm1, Finset.mem_univ mu⟩) hni), Finset.mul_sum]
      exact sum_univ_congr fun k ↦ by simp [mul_comm c]
    rcases lt_or_gt_of_ne (Ne.symm hm1) with hlt | hgt
    · have h0 := hpair alpha (A0 := tangentIdx 1) (B0 := tangentIdx mu)
        (Fin.lt_def.mpr (by simp only [tangentIdx_val]; exact Fin.lt_def.mp hlt))
      simp only [δ, tangentIdx_inj, normalIdx_ne_tangentIdx, and_false, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, sub_zero, true_and, hm1.symm, false_and] at h0
      rw [sum_pair_antidiag_mul hlt.ne (fun a b ↦ omega x alpha a b * f x), homega x alpha mu 1,
        hsum_single 1, one_mul] at h0; linarith
    · have h0 := hpair alpha (A0 := tangentIdx mu) (B0 := tangentIdx 1)
        (Fin.lt_def.mpr (by simp only [tangentIdx_val]; exact Fin.lt_def.mp hgt))
      simp only [δ, tangentIdx_inj, normalIdx_ne_tangentIdx, and_false, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, sub_zero, true_and, hm1.symm, false_and] at h0
      rw [sum_pair_antidiag_mul hgt.ne (fun a b ↦ omega x alpha a b * f x), homega x alpha mu 1,
        hsum_single (-1)] at h0; linarith
  have heq_omega_other (alpha : Fin 4) : ∀ m n : Fin 4, m ≠ 1 → n ≠ 1 → omega x alpha m n = 0 := by
    suffices hlt : ∀ m n : Fin 4, m < n → m ≠ 1 → n ≠ 1 → omega x alpha m n = 0 by
      intro m n hm1 hn1; rcases lt_trichotomy m n with h1 | rfl | h1
      · exact hlt m n h1 hm1 hn1
      · linarith [homega x alpha m m]
      · rw [homega x alpha m n, hlt n m h1 hn1 hm1, neg_zero]
    intro m n hmn hm1 hn1
    have h0 := hpair alpha (A0 := tangentIdx m) (B0 := tangentIdx n)
      (Fin.lt_def.mpr (by simp only [tangentIdx_val]; exact Fin.lt_def.mp hmn))
    simp only [δ, tangentIdx_inj, normalIdx_ne_tangentIdx, Ne.symm hm1, Ne.symm hn1, and_false,
      false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h0
    rw [sum_pair_antidiag_mul hmn.ne (fun a b ↦ omega x alpha a b * f x), homega x alpha n m] at h0
    exact (mul_eq_zero.mp (by linarith)).resolve_right hfn
  have heq_H_other (alpha mu : Fin 4) (i : Fin 6) (hm1 : mu ≠ 1) :
      H x alpha mu i = (1 / f x) * omega x alpha 1 mu * f1 x i := by
    have h0 := hpair alpha (A0 := tangentIdx mu) (B0 := normalIdx i)
      (Fin.lt_def.mpr (by simp only [tangentIdx_val, normalIdx_val]; omega))
    simp only [δ, tangentIdx_inj, normalIdx_inj, tangentIdx_ne_normalIdx, normalIdx_ne_tangentIdx,
      Ne.symm hm1, false_and, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
      sub_zero] at h0
    rw [sum_fin4_fin6_pair_eq mu i (fun r j ↦ H x alpha r j * f x),
      sum_fin4_fin6_pair_eq mu i (fun r k ↦ omega x alpha r 1 * f1 x k), homega x alpha mu 1] at h0
    have h2 : H x alpha mu i * f x = omega x alpha 1 mu * f1 x i := by linarith
    field_simp [hfn] at h2 ⊢; linarith
  have heq_A (alpha : Fin 4) : ∀ i j : Fin 6, A x alpha i j =
      (1 / f x) * (H x alpha 1 i * f1 x j - H x alpha 1 j * f1 x i) := by
    suffices hlt : ∀ i j : Fin 6, i < j →
        A x alpha i j = (1 / f x) * (H x alpha 1 i * f1 x j - H x alpha 1 j * f1 x i) by
      intro i j; rcases lt_trichotomy i j with h1 | rfl | h1
      · exact hlt i j h1
      · simp [show A x alpha i i = 0 by linarith [hA x alpha i i]]
      · rw [hA x alpha i j, hlt j i h1]; ring
    intro i j hij
    have h0 := hpair alpha (A0 := normalIdx i) (B0 := normalIdx j)
      (Fin.lt_def.mpr (by simp only [normalIdx_val]; have := Fin.lt_def.mp hij; omega))
    simp only [δ, normalIdx_inj, tangentIdx_ne_normalIdx, and_false, false_and, ↓reduceIte,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h0
    rw [Finset.sum_congr rfl fun k _ ↦ show (∑ p ∈ Finset.univ.erase k, H x alpha 1 p * f1 x k *
          (if p = i ∧ k = j then (1 : ℝ) else if p = j ∧ k = i then -1 else 0)) =
          ∑ p : Fin 6, H x alpha 1 p * f1 x k *
            (if p = i ∧ k = j then (1 : ℝ) else if p = j ∧ k = i then -1 else 0) from by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        split_ifs with h1 h2
        · exact absurd (h1.1.symm.trans h1.2) hij.ne
        · exact absurd (h2.1.symm.trans h2.2) hij.ne.symm
        · simp,
      sum_pair_antidiag_mul hij.ne (fun a b ↦ A x alpha a b * f x), Finset.sum_comm,
      sum_pair_antidiag_mul hij.ne (fun p k ↦ H x alpha 1 p * f1 x k), hA x alpha j i] at h0
    have h2 : A x alpha i j * f x = H x alpha 1 i * f1 x j - H x alpha 1 j * f1 x i := by linarith
    field_simp [hfn] at h2 ⊢; linarith
  have homega_eq : omega x = 0 := by
    ext alpha mu nu
    have hom1 (rho : Fin 4) (hr1 : rho ≠ 1) : omega x alpha 1 rho = 0 := by
      have h0 := heq_omega_1 alpha rho hr1
      rw [show ∑ k : Fin 6, H x alpha rho k * f1 x k =
          ((1 / f x) * omega x alpha 1 rho) * ∑ k : Fin 6, (f1 x k) ^ 2 from by
        rw [Finset.mul_sum]; exact sum_univ_congr fun k ↦ by rw [heq_H_other alpha rho k hr1]; ring,
        show ∑ k : Fin 6, (f1 x k) ^ 2 = 1 - (f x) ^ 2 by linarith [hnorm x hx]] at h0
      have hmul : (0 : ℝ) * (2 * f x) = omega x alpha 1 rho := by rw [h0]; field_simp [hfn]; ring
      linarith
    by_cases hm1 : mu = 1
    · subst hm1; by_cases hn1 : nu = 1
      · subst hn1; simp only [Pi.zero_apply]; linarith [homega x alpha 1 1]
      · exact hom1 nu hn1
    · by_cases hn1 : nu = 1
      · subst hn1; rw [homega x alpha mu 1, hom1 mu hm1, neg_zero]; rfl
      · exact heq_omega_other alpha mu nu hm1 hn1
  have hH_eq : H x = type2Extrinsic f f1 x := by
    ext alpha mu k; by_cases hm1 : mu = 1
    · subst hm1; simp only [type2Extrinsic_def, ↓reduceIte,
        ansatzFderivDivSingle alpha (hf1 x hx k) (hf x hx) hfn]
      have hf1_k := heq_f1 alpha k
      rw [show ∑ j : Fin 6, A x alpha k j * f1 x j = (1 / f x) * (H x alpha 1 k *
          (∑ j : Fin 6, (f1 x j) ^ 2) - (∑ j : Fin 6, H x alpha 1 j * f1 x j) * f1 x k) from by
        rw [show ∑ j : Fin 6, A x alpha k j * f1 x j = ∑ j : Fin 6, (1 / f x) *
            (H x alpha 1 k * (f1 x j) ^ 2 - (H x alpha 1 j * f1 x j) * f1 x k) from
          sum_univ_congr fun j ↦ by rw [heq_A alpha k j]; ring,
          ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul],
        show ∑ j : Fin 6, (f1 x j) ^ 2 = 1 - (f x) ^ 2 by linarith [hnorm x hx],
        show ∑ j : Fin 6, H x alpha 1 j * f1 x j =
          -(2 * fderiv ℝ f x (Pi.single alpha 1)) by linarith [heq0 alpha]] at hf1_k
      have hmul : fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1) * (2 * f x) =
          H x alpha 1 k + 2 * f1 x k * fderiv ℝ f x (Pi.single alpha 1) := by
        rw [hf1_k]; field_simp [hfn]; ring
      rw [show H x alpha 1 k = 2 * (f x * fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1) -
        f1 x k * fderiv ℝ f x (Pi.single alpha 1)) by linarith]; field_simp [hfn]
    · simp [type2Extrinsic_def, hm1, heq_H_other alpha mu k hm1, homega_eq]
  refine ⟨homega_eq, hH_eq, ?_⟩
  ext alpha i j; rw [heq_A alpha i j, type2NormalConnection_def, hH_eq]

/-- Unconditional non-degenerate witness for the Type 2 spin field theorems (`IsSpinField`,
`SatisfiesKillingSpinEq`, and `type2SpinField_killing_coefficients`) on an open neighborhood
of `(0, 1/2, 1/2, 0)` where both `type2Extrinsic` and `type2NormalConnection` are nonzero. -/
theorem type2SpinField_nonvacuity :
    ∃ (U : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
      (x₀ : Fin 4 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
        IsSpinField U (fun x ↦ type2SpinField (f x) (f1 x)) ∧
        SatisfiesKillingSpinEq U (fun x ↦ type2SpinField (f x) (f1 x))
          0 (type2Extrinsic f f1) (type2NormalConnection f f1) ∧
        type2Extrinsic f f1 x₀ 1 1 0 ≠ 0 ∧
        type2NormalConnection f f1 x₀ 1 0 1 ≠ 0 := by
  let U : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | |x 1| < 1 / 2 ∧ |x 2| < 1 / 2}
  let f : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.cos (x 1) * Real.cos (x 2)
  let f1 : (Fin 4 → ℝ) → Fin 6 → ℝ := fun x k ↦
    if k = 0 then Real.sin (x 1) else if k = 1 then Real.cos (x 1) * Real.sin (x 2) else 0
  let x₀ : Fin 4 → ℝ := ![0, 1 / 4, 1 / 4, 0]
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const)
  have hx₀ : x₀ ∈ U := by
    change |(1 / 4 : ℝ)| < 1 / 2 ∧ |(1 / 4 : ℝ)| < 1 / 2
    norm_num
  have hcos_pos : ∀ y : ℝ, |y| < 1 / 2 → 0 < Real.cos y := fun y hy ↦ by
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hlt : -(Real.pi / 2) < y ∧ y < Real.pi / 2 := by
      have hab := abs_lt.mp hy; constructor <;> linarith
    exact Real.cos_pos_of_mem_Ioo hlt
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x ↦
    (Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 1 x)).mul
      (Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 2 x))
  have hf1_diff : ∀ x (k : Fin 6), DifferentiableAt ℝ (fun y ↦ f1 y k) x := fun x k ↦ by
    fin_cases k
    · exact Real.differentiable_sin.differentiableAt.comp x (differentiableAt_apply 1 x)
    · exact (Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 1 x)).mul
        (Real.differentiable_sin.differentiableAt.comp x (differentiableAt_apply 2 x))
    all_goals exact differentiableAt_const 0
  have hf_ne : ∀ x ∈ U, f x ≠ 0 := fun x hx ↦
    mul_ne_zero (hcos_pos (x 1) hx.1).ne' (hcos_pos (x 2) hx.2).ne'
  have hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ k : Fin 6, (f1 x k) ^ 2 = 1 := fun x _ ↦ by
    simp only [Fin.sum_univ_six, f, f1, Fin.isValue]
    norm_num
    calc (Real.cos (x 1) * Real.cos (x 2)) ^ 2 +
          (Real.sin (x 1) ^ 2 + (Real.cos (x 1) * Real.sin (x 2)) ^ 2)
        = Real.cos (x 1) ^ 2 * (Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2) +
            Real.sin (x 1) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq (x 2), mul_one, Real.cos_sq_add_sin_sq (x 1)]
  have hsol := type2SpinField_solves_killingSpinEq hU (fun x _ ↦ hf_diff x)
    (fun x _ k ↦ hf1_diff x k) hf_ne hnorm
  have hp1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x₀ :=
    hasFDerivAt_apply (1 : Fin 4) x₀
  have hp2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ :=
    hasFDerivAt_apply (2 : Fin 4) x₀
  have hfd_f : HasFDerivAt f
      ((-(Real.sin (x₀ 1) * Real.cos (x₀ 2))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        (-(Real.cos (x₀ 1) * Real.sin (x₀ 2))) •
          ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ := by
    have hc1 := (Real.hasDerivAt_cos (x₀ 1)).comp_hasFDerivAt x₀ hp1
    have hc2 := (Real.hasDerivAt_cos (x₀ 2)).comp_hasFDerivAt x₀ hp2
    have hfn : f = (Real.cos ∘ fun y : Fin 4 → ℝ ↦ y 1) * (Real.cos ∘ fun y ↦ y 2) :=
      funext fun y ↦ rfl
    rw [hfn]
    refine (hc1.mul hc2).congr_fderiv ?_
    ext v; simp [Function.comp_apply]; ring
  have hfd_f10 : HasFDerivAt (fun y ↦ f1 y 0)
      (Real.cos (x₀ 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x₀ := by
    have hfn : (fun y : Fin 4 → ℝ ↦ f1 y 0) = Real.sin ∘ fun y ↦ y 1 :=
      funext fun y ↦ by simp [f1]
    rw [hfn]
    exact (Real.hasDerivAt_sin (x₀ 1)).comp_hasFDerivAt x₀ hp1
  have hfd_f11 : HasFDerivAt (fun y ↦ f1 y 1)
      ((-(Real.sin (x₀ 1) * Real.sin (x₀ 2))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        (Real.cos (x₀ 1) * Real.cos (x₀ 2)) •
          ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ := by
    have hc1 := (Real.hasDerivAt_cos (x₀ 1)).comp_hasFDerivAt x₀ hp1
    have hs2 := (Real.hasDerivAt_sin (x₀ 2)).comp_hasFDerivAt x₀ hp2
    have hfn : (fun y : Fin 4 → ℝ ↦ f1 y 1) =
        (Real.cos ∘ fun y ↦ y 1) * (Real.sin ∘ fun y ↦ y 2) :=
      funext fun y ↦ by simp [f1]
    rw [hfn]
    refine (hc1.mul hs2).congr_fderiv ?_
    ext v; simp [Function.comp_apply]; ring
  have hf_d1 : fderiv ℝ f x₀ (Pi.single 1 1) = -(Real.sin (1 / 4) * Real.cos (1 / 4)) := by
    rw [hfd_f.fderiv]; simp [x₀]
  have hf10_d1 : fderiv ℝ (fun y ↦ f1 y 0) x₀ (Pi.single 1 1) = Real.cos (1 / 4) := by
    rw [hfd_f10.fderiv]; simp [x₀]
  have hf11_d1 : fderiv ℝ (fun y ↦ f1 y 1) x₀ (Pi.single 1 1) =
      -(Real.sin (1 / 4) * Real.sin (1 / 4)) := by
    rw [hfd_f11.fderiv]; simp [x₀]
  have hf_x0_ne : f x₀ ≠ 0 := hf_ne x₀ hx₀
  have hH0 : type2Extrinsic f f1 x₀ 1 1 0 = 2 * Real.cos (1 / 4) := by
    simp only [type2Extrinsic_def, ↓reduceIte]
    rw [ansatzFderivDivSingle 1 (hf1_diff x₀ 0) (hf_diff x₀) hf_x0_ne, hf_d1, hf10_d1]
    have hf0 : f x₀ = Real.cos (1 / 4) * Real.cos (1 / 4) := by simp [f, x₀]
    have hg0 : f1 x₀ 0 = Real.sin (1 / 4) := by simp [f1, x₀]
    rw [hf0, hg0]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    field_simp [hc_ne]
    nlinarith [Real.cos_sq_add_sin_sq (1 / 4 : ℝ)]
  have hH1 : type2Extrinsic f f1 x₀ 1 1 1 = 0 := by
    simp only [type2Extrinsic_def, ↓reduceIte]
    rw [ansatzFderivDivSingle 1 (hf1_diff x₀ 1) (hf_diff x₀) hf_x0_ne, hf_d1, hf11_d1]
    have hf0 : f x₀ = Real.cos (1 / 4) * Real.cos (1 / 4) := by simp [f, x₀]
    have hg1 : f1 x₀ 1 = Real.cos (1 / 4) * Real.sin (1 / 4) := by simp [f1, x₀]
    rw [hf0, hg1]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    field_simp [hc_ne]; ring
  have hA01 : type2NormalConnection f f1 x₀ 1 0 1 = 2 * Real.sin (1 / 4) := by
    rw [type2NormalConnection_def, hH0, hH1]
    have hf0 : f x₀ = Real.cos (1 / 4) * Real.cos (1 / 4) := by simp [f, x₀]
    have hg1 : f1 x₀ 1 = Real.cos (1 / 4) * Real.sin (1 / 4) := by simp [f1, x₀]
    rw [hf0, hg1]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    field_simp [hc_ne]; ring
  have hsin_pos : 0 < Real.sin (1 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hcos_half_pos : 0 < Real.cos (1 / 4) := hcos_pos (1 / 4) (by norm_num)
  exact ⟨U, f, f1, x₀, hU, hx₀, hsol.1, hsol.2,
    by rw [hH0]; linarith, by rw [hA01]; linarith⟩

end

end Papers.arxiv_2406_12855
