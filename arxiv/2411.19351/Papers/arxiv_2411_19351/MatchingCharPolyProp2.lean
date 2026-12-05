module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19351.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomial of the Matching Arrangement of `K₃` with Tail (Proposition 2)

Formalization of Section 2 Proposition 2 (`bolotnikov_irmatov.tex:389-565`, Figures 2 and 3)
computing the characteristic polynomial of the matching hyperplane arrangement `MA(G)` for the
graph `k3TailGraph t` formed by gluing a triangle `K₃` and a tail path of `t` edges at a single
shared vertex (`n = t + 3` edges total).

## Main declarations

- **Linear operator `W`, basis `d_i`, and coordinate transform**: `k3TailW`, `k3TailD`,
  `k3TailW_k3TailD`, `k3TailCoordEquiv`.
- **Target arrangement `S`**: `sTailArrangement`, `isRationalArrangement_sTailArrangement`,
  `mem_modComplement_sTailArrangement_iff`.
- **Cycle and matching-sequence classification**: `length_eq_three_of_isCycle_k3TailGraph`,
  `not_even_length_of_isCycle_k3TailGraph`, `mapAffine_k3TailCoordEquiv_matchingArrangement`,
  `charPolySet_matchingArrangement_k3Tail_eq_sTail`.
- **Finite-field count and characteristic polynomial**:
  `natCard_modComplement_sTailArrangement`, `charPolySet_matchingArrangement_k3TailGraph`,
  `charPolySet_matchingArrangement_k3TailGraph_of_two_le`,
  `charPolySet_matchingArrangement_k3TailGraph_zero`,
  `charPolySet_matchingArrangement_k3TailGraph_one`.

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§2` Proposition 2,
Figures 2 and 3, lines 389–565).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19351

open scoped Affine Finset
open HyperplaneArrangement SimpleGraph

/-! ### 1. Block-Upper-Bidiagonal Operator `W`, Vectors `d_i`, and Coordinate Equivalence -/

section LinearOperatorW

private lemma fin_cases_head {n : ℕ} (i : Fin (n + 3)) :
    i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ 3 ≤ i.1 := by omega
private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num
private lemma neg_one_pow_add_one_mul_succ (m : ℕ) :
    (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2) = -1 := by
  rw [pow_succ _ (m + 1), ← mul_assoc, neg_one_pow_mul_self (m + 1)]; ring

private def k3TailWFun (t : ℕ) (v : Fin (t + 3) → ℝ) (i : Fin (t + 3)) : ℝ :=
  if i.1 = 0 then v ⟨0, by omega⟩ else if i.1 = 1 then v ⟨1, by omega⟩ + v ⟨2, by omega⟩
  else if i.1 = 2 then -v ⟨2, by omega⟩
  else (-1 : ℝ) ^ (i.1 + 1) * (v i + if h : i.1 + 1 < t + 3 then v ⟨i.1 + 1, h⟩ else 0)

private lemma k3TailWFun_tail {t : ℕ} (v : Fin (t + 3) → ℝ) {i : Fin (t + 3)} (hi : 3 ≤ i.1) :
    k3TailWFun t v i =
      (-1 : ℝ) ^ (i.1 + 1) * (v i + if h : i.1 + 1 < t + 3 then v ⟨i.1 + 1, h⟩ else 0) := by
  simp [k3TailWFun, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]

private def tailSum {t : ℕ} (y : Fin (t + 3) → ℝ) (r : ℕ) : ℝ :=
  ∑ j : Fin (t + 3), if r ≤ j.1 then y j else 0

private lemma tailSum_ge_card {t : ℕ} (y : Fin (t + 3) → ℝ) {r : ℕ} (hr : t + 3 ≤ r) :
    tailSum y r = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; simp [show ¬ r ≤ j.1 by omega]

private lemma tailSum_eq_add_succ {t : ℕ} (y : Fin (t + 3) → ℝ) {r : ℕ} (hr : r < t + 3) :
    tailSum y r = y ⟨r, hr⟩ + tailSum y (r + 1) := by
  have hsplit (j : Fin (t + 3)) : (if r ≤ j.1 then y j else 0) =
      (if j = ⟨r, hr⟩ then y j else 0) + (if r + 1 ≤ j.1 then y j else 0) := by
    by_cases hj : j = ⟨r, hr⟩
    · subst hj; simp
    · have : j.1 ≠ r := fun h ↦ hj (Fin.ext h); simp [hj, show r + 1 ≤ j.1 ↔ r ≤ j.1 by omega]
  simp_rw [tailSum, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

private lemma tailSum_k3TailWFun {t : ℕ} (v : Fin (t + 3) → ℝ) :
    ∀ d r : ℕ, 3 ≤ r → r + d = t + 3 → tailSum (k3TailWFun t v) r =
      if hr : r < t + 3 then (-1 : ℝ) ^ (r + 1) * v ⟨r, hr⟩ else 0
  | 0, r, _, hrd => by rw [tailSum_ge_card _ (by omega)]; simp [show ¬ r < t + 3 by omega]
  | d + 1, r, hr3, hrd => by
    have hr : r < t + 3 := by omega
    rw [tailSum_eq_add_succ _ hr, tailSum_k3TailWFun v d (r + 1) (by omega) (by omega)]
    simp only [hr, ↓reduceDIte, k3TailWFun_tail v (i := ⟨r, hr⟩) hr3]
    by_cases hnext : r + 1 < t + 3 <;> simp only [hnext, ↓reduceDIte] <;>
      [rw [pow_succ (-1 : ℝ) (r + 1)]; skip] <;> ring

private def k3TailWInvFun (t : ℕ) (y : Fin (t + 3) → ℝ) (i : Fin (t + 3)) : ℝ :=
  if i.1 = 0 then y ⟨0, by omega⟩ else if i.1 = 1 then y ⟨1, by omega⟩ + y ⟨2, by omega⟩
  else if i.1 = 2 then -y ⟨2, by omega⟩ else (-1 : ℝ) ^ (i.1 + 1) * tailSum y i.1

private lemma k3TailWInvFun_tail {t : ℕ} (y : Fin (t + 3) → ℝ) {i : Fin (t + 3)} (hi : 3 ≤ i.1) :
    k3TailWInvFun t y i = (-1 : ℝ) ^ (i.1 + 1) * tailSum y i.1 := by
  simp [k3TailWInvFun, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]

private lemma k3TailWFun_leftInv (t : ℕ) (v : Fin (t + 3) → ℝ) :
    k3TailWInvFun t (k3TailWFun t v) = v := by
  funext i; rcases i with ⟨_ | _ | _ | k, hk⟩ <;> try (simp [k3TailWInvFun, k3TailWFun]; done)
  rw [k3TailWInvFun_tail _ (by simp), tailSum_k3TailWFun v (t - k) (k + 3) (by simp) (by omega)]
  simp only [hk, ↓reduceDIte, ← mul_assoc, neg_one_pow_mul_self, one_mul]

private lemma k3TailWFun_rightInv (t : ℕ) (y : Fin (t + 3) → ℝ) :
    k3TailWFun t (k3TailWInvFun t y) = y := by
  funext i; rcases i with ⟨_ | _ | _ | k, hk⟩ <;> try (simp [k3TailWFun, k3TailWInvFun]; done)
  have hi : 3 ≤ (⟨k + 3, hk⟩ : Fin (t + 3)).1 := by simp
  rw [k3TailWFun_tail _ hi, k3TailWInvFun_tail y hi]
  have hsub : tailSum y (k + 3) - tailSum y (k + 4) = y ⟨k + 3, hk⟩ := by
    rw [tailSum_eq_add_succ y hk]; ring
  by_cases hnext : k + 3 + 1 < t + 3 <;> simp only [hnext, ↓reduceDIte]
  · rw [k3TailWInvFun_tail y (by simp), mul_add, ← mul_assoc, neg_one_pow_mul_self (k + 3 + 1),
      one_mul, ← mul_assoc, neg_one_pow_add_one_mul_succ, neg_one_mul, ← sub_eq_add_neg, hsub]
  · rw [add_zero, ← mul_assoc, neg_one_pow_mul_self, one_mul]
    rwa [tailSum_ge_card y (show t + 3 ≤ k + 4 by omega), sub_zero] at hsub

/-- The invertible block-upper-bidiagonal linear operator `W : ℝ^{t+3} ≃ₗ[ℝ] ℝ^{t+3}` from
Figure 3 (`head_matrix.eps.png`, `bolotnikov_irmatov.tex:412-446`). -/
noncomputable def k3TailW (t : ℕ) :
    EuclideanSpace ℝ (Fin (t + 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (t + 3)) where
  toFun v := WithLp.toLp 2 (k3TailWFun t v)
  invFun y := WithLp.toLp 2 (k3TailWInvFun t y)
  left_inv v := PiLp.ext fun i ↦ congrFun (k3TailWFun_leftInv t v) i
  right_inv y := PiLp.ext fun i ↦ congrFun (k3TailWFun_rightInv t y) i
  map_add' u v := PiLp.ext fun i ↦ by
    change k3TailWFun t (⇑(u + v)) i = k3TailWFun t u i + k3TailWFun t v i
    dsimp only [k3TailWFun]; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r v := PiLp.ext fun i ↦ by
    change k3TailWFun t (⇑(r • v)) i = r * k3TailWFun t v i
    dsimp only [k3TailWFun]; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem k3TailW_apply_zero (t : ℕ) (v : EuclideanSpace ℝ (Fin (t + 3))) :
    k3TailW t v 0 = v 0 := by
  change k3TailWFun t v 0 = _; simp [k3TailWFun]
@[simp] theorem k3TailW_apply_one (t : ℕ) (v : EuclideanSpace ℝ (Fin (t + 3))) :
    k3TailW t v 1 = v 1 + v ⟨2, by omega⟩ := by
  change k3TailWFun t v 1 = _; simp [k3TailWFun]
@[simp] theorem k3TailW_apply_two (t : ℕ) (v : EuclideanSpace ℝ (Fin (t + 3))) :
    k3TailW t v ⟨2, by omega⟩ = -v ⟨2, by omega⟩ := by
  change k3TailWFun t v ⟨2, by omega⟩ = _; simp [k3TailWFun]
@[simp] theorem k3TailW_apply_tail (t : ℕ) (v : EuclideanSpace ℝ (Fin (t + 3)))
    {i : Fin (t + 3)} (hi : 3 ≤ i.1) :
    k3TailW t v i = (-1 : ℝ) ^ (i.1 + 1) *
      (v i + if h : i.1 + 1 < t + 3 then v ⟨i.1 + 1, h⟩ else 0) := k3TailWFun_tail v hi

/-- Explicit basis preimages `d_i` (`d_0 = e_0`, `d_1 = e_1`, `d_2 = e_1 - e_2`, and
`d_i = ∑_{3 ≤ r ≤ i} (-1)^{r+1} e_r` for `3 ≤ i < t + 3`) satisfying `W d_i = e_i`. -/
noncomputable def k3TailD (t : ℕ) (i : Fin (t + 3)) : EuclideanSpace ℝ (Fin (t + 3)) :=
  WithLp.toLp 2 fun r : Fin (t + 3) ↦
    if i.1 = 0 then if r.1 = 0 then 1 else 0
    else if i.1 = 1 then if r.1 = 1 then 1 else 0
    else if i.1 = 2 then if r.1 = 1 then 1 else if r.1 = 2 then -1 else 0
    else if 3 ≤ r.1 ∧ r.1 ≤ i.1 then (-1 : ℝ) ^ (r.1 + 1) else 0

private lemma k3TailD_eq_symm (t : ℕ) (i : Fin (t + 3)) :
    k3TailD t i = (k3TailW t).symm (WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  refine PiLp.ext fun r ↦ ?_; change k3TailD t i r = k3TailWInvFun t (Pi.single i (1 : ℝ)) r
  rcases (by omega : r.1 < 3 ∨ 3 ≤ r.1) with hr3 | hr3
  · rcases (by omega : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2) with hr | hr | hr <;>
      (dsimp only [k3TailD, k3TailWInvFun]; simp only [hr, Pi.single_apply, Fin.ext_iff]
       split_ifs <;> first | contradiction | omega | norm_num)
  · rw [k3TailWInvFun_tail _ hr3, tailSum,
      Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)]
    dsimp only [k3TailD]; simp only [Pi.single_eq_same]; split_ifs <;> first | omega | ring

/-- `k3TailW` maps `k3TailD t i` to the `i`-th standard basis vector. -/
theorem k3TailW_k3TailD (t : ℕ) (i : Fin (t + 3)) :
    k3TailW t (k3TailD t i) = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
  rw [k3TailD_eq_symm, (k3TailW t).apply_symm_apply]

private def k3TailWTFun (t : ℕ) (y : Fin (t + 3) → ℝ) (i : Fin (t + 3)) : ℝ :=
  if i.1 = 0 then y ⟨0, by omega⟩ else if i.1 = 1 then y ⟨1, by omega⟩
  else if i.1 = 2 then y ⟨1, by omega⟩ - y ⟨2, by omega⟩ else if i.1 = 3 then y i
  else (-1 : ℝ) ^ (i.1 + 1) * y i + (-1 : ℝ) ^ i.1 * y ⟨i.1 - 1, by omega⟩

private lemma k3TailWTFun_four_le {t : ℕ} (y : Fin (t + 3) → ℝ) {i : Fin (t + 3)} (hi : 4 ≤ i.1) :
    k3TailWTFun t y i = (-1 : ℝ) ^ (i.1 + 1) * y i + (-1 : ℝ) ^ i.1 * y ⟨i.1 - 1, by omega⟩ := by
  simp [k3TailWTFun, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega,
    show i.1 ≠ 3 by omega]

private def prefixSum {t : ℕ} (x : Fin (t + 3) → ℝ) : ℕ → ℝ
  | 0 | 1 | 2 => 0
  | r + 3 =>
    prefixSum x (r + 2) + if hr : r + 3 < t + 3 then (-1 : ℝ) ^ (r + 4) * x ⟨r + 3, hr⟩ else 0

private lemma prefixSum_succ_ge {t : ℕ} (x : Fin (t + 3) → ℝ) {r : ℕ} (hr : 3 ≤ r) :
    prefixSum x r = prefixSum x (r - 1) +
      if h : r < t + 3 then (-1 : ℝ) ^ (r + 1) * x ⟨r, h⟩ else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩; rfl

private lemma prefixSum_add {t : ℕ} (u v : Fin (t + 3) → ℝ) :
    ∀ r : ℕ, prefixSum (u + v) r = prefixSum u r + prefixSum v r
  | 0 | 1 | 2 => by dsimp only [prefixSum]; ring
  | r + 3 => by
    rw [prefixSum_succ_ge (u + v) (by omega), prefixSum_succ_ge u (by omega),
      prefixSum_succ_ge v (by omega), show r + 3 - 1 = r + 2 by omega, prefixSum_add u v (r + 2)]
    by_cases h : r + 3 < t + 3 <;> simp only [h, ↓reduceDIte, Pi.add_apply] <;> ring

private lemma prefixSum_smul {t : ℕ} (c : ℝ) (v : Fin (t + 3) → ℝ) :
    ∀ r : ℕ, prefixSum (c • v) r = c * prefixSum v r
  | 0 | 1 | 2 => by dsimp only [prefixSum]; ring
  | r + 3 => by
    rw [prefixSum_succ_ge (c • v) (by omega), prefixSum_succ_ge v (by omega),
      show r + 3 - 1 = r + 2 by omega, prefixSum_smul c v (r + 2)]
    by_cases h : r + 3 < t + 3 <;> simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] <;> ring

private def k3TailWTInvFun (t : ℕ) (x : Fin (t + 3) → ℝ) (i : Fin (t + 3)) : ℝ :=
  if i.1 = 0 then x ⟨0, by omega⟩ else if i.1 = 1 then x ⟨1, by omega⟩
  else if i.1 = 2 then x ⟨1, by omega⟩ - x ⟨2, by omega⟩ else prefixSum x i.1

private lemma k3TailWTInvFun_tail {t : ℕ} (x : Fin (t + 3) → ℝ) {i : Fin (t + 3)} (hi : 3 ≤ i.1) :
    k3TailWTInvFun t x i = prefixSum x i.1 := by
  simp [k3TailWTInvFun, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega]

private lemma prefixSum_k3TailWTFun {t : ℕ} (y : Fin (t + 3) → ℝ) :
    ∀ r : ℕ, 3 ≤ r → ∀ hr : r < t + 3, prefixSum (k3TailWTFun t y) r = y ⟨r, hr⟩
  | 0, h, _ | 1, h, _ | 2, h, _ => by omega
  | 3, _, hr => by
    simp [prefixSum, k3TailWTFun, show 0 < t by omega, show (-1 : ℝ) ^ 4 = 1 by norm_num]
  | r + 4, _, hr => by
    have hr' : r + 3 < t + 3 := by omega
    rw [prefixSum_succ_ge _ (by omega), show r + 4 - 1 = r + 3 by omega]
    simp only [hr, ↓reduceDIte, prefixSum_k3TailWTFun y (r + 3) (by omega) hr',
      k3TailWTFun_four_le y (i := ⟨r + 4, hr⟩) (by simp), show r + 4 + 1 = r + 5 by ring]
    rw [show (⟨r + 4 - 1, by omega⟩ : Fin (t + 3)) = ⟨r + 3, hr'⟩ from Fin.ext (by simp),
      mul_add, ← mul_assoc, neg_one_pow_mul_self (r + 5), one_mul, ← mul_assoc,
      mul_comm ((-1 : ℝ) ^ (r + 5)), neg_one_pow_add_one_mul_succ (r + 3)]; ring

private lemma k3TailWTFun_leftInv (t : ℕ) (y : Fin (t + 3) → ℝ) :
    k3TailWTInvFun t (k3TailWTFun t y) = y := by
  funext i; rcases i with ⟨_ | _ | _ | k, hk⟩ <;> try (simp [k3TailWTInvFun, k3TailWTFun]; done)
  rw [k3TailWTInvFun_tail _ (by simp), prefixSum_k3TailWTFun y (k + 3) (by simp) hk]

private lemma k3TailWTFun_rightInv (t : ℕ) (x : Fin (t + 3) → ℝ) :
    k3TailWTFun t (k3TailWTInvFun t x) = x := by
  funext i; rcases i with ⟨_ | _ | _ | _ | r, hk⟩ <;>
    try (simp [k3TailWTFun, k3TailWTInvFun]; done)
  · simp [k3TailWTFun, k3TailWTInvFun, prefixSum, show 0 < t by omega,
      show (-1 : ℝ) ^ 4 = 1 by norm_num]
  · rw [k3TailWTFun_four_le _ (by simp), k3TailWTInvFun_tail x (by simp),
      k3TailWTInvFun_tail x (by dsimp only; omega)]; dsimp only
    rw [prefixSum_succ_ge x (by omega), show r + 4 - 1 = r + 3 by omega]
    simp only [show r + 4 < t + 3 from hk, ↓reduceDIte, show r + 4 + 1 = r + 5 by ring]
    rw [mul_add, ← mul_assoc, neg_one_pow_mul_self (r + 5), one_mul, pow_succ (-1 : ℝ) _]; ring

/-- Affine coordinate equivalence `(Wᵀ)⁻¹` on `EuclideanSpace ℝ (Fin (t + 3))` inducing the
normal-vector transformation `v ↦ k3TailW t v` under `AffineHyperplane.map`. -/
noncomputable def k3TailCoordEquiv (t : ℕ) :
    EuclideanSpace ℝ (Fin (t + 3)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (t + 3)) :=
  (show EuclideanSpace ℝ (Fin (t + 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (t + 3)) from
    { toFun := fun x ↦ WithLp.toLp 2 (k3TailWTInvFun t x)
      invFun := fun y ↦ WithLp.toLp 2 (k3TailWTFun t y)
      left_inv := fun x ↦ PiLp.ext fun i ↦ congrFun (k3TailWTFun_rightInv t x) i
      right_inv := fun y ↦ PiLp.ext fun i ↦ congrFun (k3TailWTFun_leftInv t y) i
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by
        change k3TailWTInvFun t (u.ofLp + v.ofLp) i =
          k3TailWTInvFun t u.ofLp i + k3TailWTInvFun t v.ofLp i
        dsimp only [k3TailWTInvFun]; simp only [Pi.add_apply, prefixSum_add]; split_ifs <;> ring
      map_smul' := fun r x ↦ PiLp.ext fun i ↦ by
        change k3TailWTInvFun t (r • x.ofLp) i = r * k3TailWTInvFun t x.ofLp i
        dsimp only [k3TailWTInvFun]
        simp only [Pi.smul_apply, smul_eq_mul, prefixSum_smul]; split_ifs <;> ring }).toAffineEquiv

private lemma k3TailCoordEquiv_symm_apply (t : ℕ) (y : EuclideanSpace ℝ (Fin (t + 3)))
    (i : Fin (t + 3)) : ((k3TailCoordEquiv t).symm y) i = k3TailWTFun t y i := rfl

end LinearOperatorW

/-! ### 2. Target Hyperplane Arrangement `S` and Mod-`F` Reduction -/

section TargetArrangement

private lemma isPrimitiveIntEq_of_apply_eq_one {n : ℕ} {a : Fin n → ℤ} (ha : a ≠ 0)
    {i : Fin n} (hi : a i = 1) : IsPrimitiveIntEq (mkOfIntEq ha 0) a 0 := by
  refine isPrimitiveIntEq_iff.mpr ⟨isIntDefiningEq_mkOfIntEq _ 0, ?_⟩
  rw [intEqGcd_def, Int.natAbs_zero, Nat.gcd_zero_left]
  exact Nat.dvd_one.mp ((by simp [hi] : (a i).natAbs = 1) ▸ Finset.gcd_dvd (Finset.mem_univ i))

private def sTailZeroVec (t : ℕ) (i : Fin (t + 3)) : Fin (t + 3) → ℤ := Pi.single i 1
private def sTailDiffVec (t : ℕ) (i₁ i₂ : Fin (t + 3)) : Fin (t + 3) → ℤ :=
  Pi.single i₂ 1 - Pi.single i₁ 1
private def sTailMixVec (t : ℕ) (i : Fin (t + 3)) : Fin (t + 3) → ℤ :=
  Pi.single i 1 - Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 -
    Pi.single ⟨2, by omega⟩ 1
private def sTailTriVec (t : ℕ) : Fin (t + 3) → ℤ :=
  Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1 + Pi.single ⟨2, by omega⟩ 1

private lemma sTailZeroVec_ne_zero (t : ℕ) (i : Fin (t + 3)) : sTailZeroVec t i ≠ 0 :=
  fun h ↦ by have := congrFun h i; simp [sTailZeroVec] at this
private lemma sTailDiffVec_ne_zero (t : ℕ) {i₁ i₂ : Fin (t + 3)} (h : i₁ < i₂) :
    sTailDiffVec t i₁ i₂ ≠ 0 :=
  fun h0 ↦ by have := congrFun h0 i₂; simp [sTailDiffVec, h.ne'] at this
private lemma sTailMixVec_eval {t : ℕ} {i : Fin (t + 3)} (hi : 3 ≤ i.1) :
    sTailMixVec t i i = 1 := by
  simp [sTailMixVec, Fin.ext_iff, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega,
    show i.1 ≠ 2 by omega]
private lemma sTailMixVec_ne_zero (t : ℕ) {i : Fin (t + 3)} (hi : 3 ≤ i.1) : sTailMixVec t i ≠ 0 :=
  fun h0 ↦ by have := sTailMixVec_eval hi; simp [h0] at this
private lemma sTailTriVec_ne_zero (t : ℕ) : sTailTriVec t ≠ 0 :=
  fun h0 ↦ by have := congrFun h0 ⟨0, by omega⟩; simp [sTailTriVec, Fin.ext_iff] at this

/-- The transformed hyperplane arrangement `S` in `EuclideanSpace ℝ (Fin (t + 3))` from
`bolotnikov_irmatov.tex:469-476`:
1. `x_i = 0` (`i < t + 3`),
2. `x_{i₂} - x_{i₁} = 0` (`i₁ < i₂`, `(i₁, i₂) ≠ (0, 2)`),
3. `x_i - x_0 + x_1 - x_2 = 0` (`3 ≤ i < t + 3`),
4. `x_0 - x_1 + x_2 = 0`. -/
noncomputable def sTailArrangement (t : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (t + 3)))) := by
  classical
  let s1 := Finset.univ.image fun i : Fin (t + 3) ↦ mkOfIntEq (sTailZeroVec_ne_zero t i) 0
  let s2 := (Finset.univ : Finset (Fin (t + 3) × Fin (t + 3))).biUnion fun p ↦
    if h : p.1 < p.2 ∧ ¬ (p.1.1 = 0 ∧ p.2.1 = 2) then
      {mkOfIntEq (sTailDiffVec_ne_zero t h.1) 0} else ∅
  let s3 := (Finset.univ : Finset (Fin (t + 3))).biUnion fun i ↦
    if hi : 3 ≤ i.1 then {mkOfIntEq (sTailMixVec_ne_zero t hi) 0} else ∅
  exact s1 ∪ s2 ∪ s3 ∪ {mkOfIntEq (sTailTriVec_ne_zero t) 0}

private lemma mem_sTailArrangement_iff (t : ℕ)
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (t + 3)))} :
    H ∈ sTailArrangement t ↔
      (∃ i : Fin (t + 3), mkOfIntEq (sTailZeroVec_ne_zero t i) 0 = H) ∨
      (∃ (i₁ i₂ : Fin (t + 3)) (h₁₂ : i₁ < i₂), ¬ (i₁.1 = 0 ∧ i₂.1 = 2) ∧
        mkOfIntEq (sTailDiffVec_ne_zero t h₁₂) 0 = H) ∨
      (∃ (i : Fin (t + 3)) (hi : 3 ≤ i.1), mkOfIntEq (sTailMixVec_ne_zero t hi) 0 = H) ∨
      mkOfIntEq (sTailTriVec_ne_zero t) 0 = H := by
  classical
  simp only [sTailArrangement, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Prod.exists, Finset.mem_singleton, or_assoc]
  constructor
  · rintro (⟨i, h⟩ | ⟨i₁, i₂, h⟩ | ⟨i, h⟩ | h)
    · exact Or.inl ⟨i, h⟩
    · split_ifs at h with hp
      exacts [Or.inr (Or.inl ⟨i₁, i₂, hp.1, hp.2, (Finset.mem_singleton.mp h).symm⟩), by cases h]
    · split_ifs at h with hi
      exacts [Or.inr (Or.inr (Or.inl ⟨i, hi, (Finset.mem_singleton.mp h).symm⟩)), by cases h]
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rintro (⟨i, h⟩ | ⟨i₁, i₂, h₁₂, hne, h⟩ | ⟨i, hi, h⟩ | h)
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr (Or.inl ⟨i₁, i₂, by
        split_ifs with hp; exacts [Finset.mem_singleton.mpr h.symm, (hp ⟨h₁₂, hne⟩).elim]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, by split_ifs; exact Finset.mem_singleton.mpr h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr h.symm))

/-- `sTailArrangement t` is a rational affine hyperplane arrangement. -/
theorem isRationalArrangement_sTailArrangement (t : ℕ) :
    IsRationalArrangement (sTailArrangement t) := by
  rw [isRationalArrangement_iff]; intro H hH
  rcases (mem_sTailArrangement_iff t).mp hH with
    ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;> exact isRationalHyperplane_mkOfIntEq _ 0

private lemma sum_single_intCast_mul {F : Type*} [CommRing F] {n : ℕ} (i : Fin n) (y : Fin n → F) :
    ∑ j : Fin n, (((Pi.single i (1 : ℤ) : Fin n → ℤ) j : ℤ) : F) * y j = y i :=
  (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)).trans (by simp)

private lemma mem_modHyperplane_of_apply_one (F : Type*) [CommRing F] {n : ℕ}
    {a : Fin n → ℤ} (ha : a ≠ 0) (i : Fin n) (hi : a i = 1) {y : Fin n → F} :
    y ∈ modHyperplane F (mkOfIntEq ha 0) ↔ ∑ j : Fin n, (a j : F) * y j = 0 := by
  rw [mem_modHyperplane_of_isPrimitiveIntEq F (isPrimitiveIntEq_of_apply_eq_one ha hi),
    Int.cast_zero]

/-- Mod-`F` complement characterization for `sTailArrangement t` over any commutative ring `F`. -/
theorem mem_modComplement_sTailArrangement_iff (F : Type*) [CommRing F] (t : ℕ)
    {y : Fin (t + 3) → F} :
    y ∈ modComplement F (sTailArrangement t) ↔
      (∀ i : Fin (t + 3), y i ≠ 0) ∧
      (∀ i₁ i₂ : Fin (t + 3), i₁ < i₂ → ¬ (i₁.1 = 0 ∧ i₂.1 = 2) → y i₂ ≠ y i₁) ∧
      (∀ i : Fin (t + 3), 3 ≤ i.1 → y i ≠ y ⟨0, by omega⟩ - y ⟨1, by omega⟩ + y ⟨2, by omega⟩) ∧
      y ⟨0, by omega⟩ - y ⟨1, by omega⟩ + y ⟨2, by omega⟩ ≠ 0 := by
  have h1 (i) : y ∈ modHyperplane F (mkOfIntEq (sTailZeroVec_ne_zero t i) 0) ↔ y i = 0 := by
    rw [mem_modHyperplane_of_apply_one F _ i (by simp [sTailZeroVec])]
    simp [sTailZeroVec, sum_single_intCast_mul]
  have h2 {i₁ i₂ : Fin (t + 3)} (h₁₂ : i₁ < i₂) :
      y ∈ modHyperplane F (mkOfIntEq (sTailDiffVec_ne_zero t h₁₂) 0) ↔ y i₂ = y i₁ := by
    rw [mem_modHyperplane_of_apply_one F _ i₂ (by simp [sTailDiffVec, h₁₂.ne'])]
    simp [sTailDiffVec, sub_mul, Finset.sum_sub_distrib, sum_single_intCast_mul, sub_eq_zero]
  have h3 {i : Fin (t + 3)} (hi : 3 ≤ i.1) :
      y ∈ modHyperplane F (mkOfIntEq (sTailMixVec_ne_zero t hi) 0) ↔
        y i = y ⟨0, by omega⟩ - y ⟨1, by omega⟩ + y ⟨2, by omega⟩ := by
    rw [mem_modHyperplane_of_apply_one F _ i (sTailMixVec_eval hi)]
    simp only [sTailMixVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
      add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_single_intCast_mul]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have h4 : y ∈ modHyperplane F (mkOfIntEq (sTailTriVec_ne_zero t) 0) ↔
      y ⟨0, by omega⟩ - y ⟨1, by omega⟩ + y ⟨2, by omega⟩ = 0 := by
    rw [mem_modHyperplane_of_apply_one F _ ⟨0, by omega⟩ (by simp [sTailTriVec, Fin.ext_iff])]
    simp [sTailTriVec, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_single_intCast_mul]
  rw [mem_modComplement_iff]; have hm (H) := @mem_sTailArrangement_iff t H; constructor
  · exact fun hy ↦ ⟨fun i ↦ (h1 i).not.mp (hy _ ((hm _).mpr (Or.inl ⟨i, rfl⟩))),
      fun i₁ i₂ h₁₂ hne ↦ (h2 h₁₂).not.mp (hy _ ((hm _).mpr
        (Or.inr (Or.inl ⟨i₁, i₂, h₁₂, hne, rfl⟩)))),
      fun i hi ↦ (h3 hi).not.mp (hy _ ((hm _).mpr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))),
      h4.not.mp (hy _ ((hm _).mpr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  · rintro ⟨hy1, hy2, hy3, hy4⟩ H hH
    rcases (hm H).mp hH with ⟨i, rfl⟩ | ⟨i₁, i₂, h₁₂, hne, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    exacts [(h1 i).not.mpr (hy1 i), (h2 h₁₂).not.mpr (hy2 i₁ i₂ h₁₂ hne),
      (h3 hi).not.mpr (hy3 i hi), h4.not.mpr hy4]

end TargetArrangement

/-! ### 3. Cycles and Matching-Sequence Classification for `K₃` with Tail -/

section CyclesAndMatchingSequences

private lemma card_tri_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

private lemma walk_cons_not_nil {V : Type*} {G : SimpleGraph V} {u v w : V}
    {h : G.Adj u v} {p : G.Walk v w} : ¬ (Walk.cons h p).Nil := fun hn ↦ by cases hn

private lemma walk_not_nil_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : ¬ w.Nil := by
  cases w with | nil => exact fun _ ↦ hne rfl | cons _ _ => exact walk_cons_not_nil

private lemma lin_sub_eq_zero_symm {a b : ℝ} : a - b = 0 ↔ b = a := by rw [sub_eq_zero, eq_comm]

private lemma walk_length_le_two_of_lt_three {t : ℕ} {u v : Fin (t + 3)}
    {w : (k3TailGraph t).Walk u v} (hp : w.IsPath) (hlt : ∀ x ∈ w.support, x.1 < 3) :
    w.length ≤ 2 := by
  classical
  have hsub : w.support.toFinset ⊆
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (t + 3))) := fun x hx ↦ by
    have := hlt x (List.mem_toFinset.mp hx)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hcard := (List.toFinset_card_of_nodup hp.support_nodup).symm.trans_le
    ((Finset.card_le_card hsub).trans (card_tri_le_three _ _ _))
  rw [w.length_support] at hcard; omega

private lemma k3TailGraph_cycle_support_lt_three {t : ℕ} {u : Fin (t + 3)}
    {w : (k3TailGraph t).Walk u u} (hw : w.IsCycle) : ∀ x ∈ w.support, x.1 < 3 := by
  intro x hx; by_contra hge; push Not at hge
  let S : Finset ℕ := (w.support.map Fin.val).toFinset
  have hmemS (z) (hz : z ∈ w.support) : z.1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have hS : S.Nonempty := ⟨x.1, hmemS x hx⟩
  have hM3 : 3 ≤ S.max' hS := le_trans hge (S.le_max' x.1 (hmemS x hx))
  obtain ⟨m, hm_supp, _⟩ := List.mem_map.mp (List.mem_toFinset.mp (S.max'_mem hS))
  obtain ⟨k, hk_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hm_supp
  let L := w.length; have hL3 : 3 ≤ L := hw.isCircuit.three_le_length
  have ht {r} (hr : r < L) : w.support.tail[r]'(by simp [Walk.length_support]; omega) =
      w.getVert (r + 1) := by rw [List.getElem_tail, Walk.getVert_eq_support_getElem w (by omega)]
  have htail_ne {r₁ r₂} (hr₁ : r₁ < L) (hr₂ : r₂ < L) (hne : r₁ ≠ r₂) :
      w.getVert (r₁ + 1) ≠ w.getVert (r₂ + 1) := fun hEq ↦
    hne (hw.support_nodup.getElem_inj_iff.mp ((ht hr₁).trans (hEq.trans (ht hr₂).symm)))
  have hpair : ∃ a b : Fin (t + 3), (k3TailGraph t).Adj m a ∧ (k3TailGraph t).Adj m b ∧
      a ∈ w.support ∧ b ∈ w.support ∧ a ≠ b := by
    by_cases hk0 : k = 0 ∨ k = L
    · have hmu : m = u := by
        rcases hk0 with rfl | rfl
        exacts [hk_eq.symm.trans w.getVert_zero, hk_eq.symm.trans w.getVert_length]
      have h1 := w.adj_getVert_succ (i := 0) (by omega); rw [Walk.getVert_zero] at h1
      have h2 := w.adj_getVert_succ (i := L - 1) (by omega)
      rw [show L - 1 + 1 = L by omega, Walk.getVert_length] at h2
      have hne := htail_ne (by omega) (by omega) (show 0 ≠ L - 2 by omega)
      rw [zero_add, show L - 2 + 1 = L - 1 by omega] at hne
      exact ⟨_, _, hmu ▸ h1, hmu ▸ h2.symm, w.getVert_mem_support _, w.getVert_mem_support _, hne⟩
    · have h1 := w.adj_getVert_succ (i := k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at h1
      have hne12 : w.getVert (k - 1) ≠ w.getVert (k + 1) := by
        by_cases hk1 : k = 1
        · subst hk1; have hne := htail_ne (by omega) (by omega) (show L - 1 ≠ 1 by omega)
          rw [show L - 1 + 1 = L by omega, w.getVert_length] at hne
          simpa only [show (1 - 1 : ℕ) = 0 by rfl, Walk.getVert_zero] using hne
        · have hne := htail_ne (by omega) (by omega) (show k - 2 ≠ k by omega)
          rwa [show k - 2 + 1 = k - 1 by omega] at hne
      exact ⟨_, _, hk_eq ▸ h1.symm, hk_eq ▸ w.adj_getVert_succ (i := k) (by omega),
        w.getVert_mem_support _, w.getVert_mem_support _, hne12⟩
  obtain ⟨a, b, hadj_a, hadj_b, has, hbs, hne⟩ := hpair
  have ha_le := S.le_max' a.1 (hmemS a has); have hb_le := S.le_max' b.1 (hmemS b hbs)
  rw [k3TailGraph_adj_iff] at hadj_a hadj_b
  have : a.1 + 1 = m.1 ∧ b.1 + 1 = m.1 := ⟨by rcases hadj_a with ⟨_, _⟩ | ⟨_, _, _ | _⟩ <;> omega,
    by rcases hadj_b with ⟨_, _⟩ | ⟨_, _, _ | _⟩ <;> omega⟩
  exact hne (Fin.ext (by omega))

/-- Every simple cycle in `k3TailGraph t` lies in the triangle `K₃` and has length `3`. -/
theorem length_eq_three_of_isCycle_k3TailGraph {t : ℕ} {u : Fin (t + 3)}
    {w : (k3TailGraph t).Walk u u} (hw : w.IsCycle) : w.length = 3 := by
  classical
  have hsub : w.support.tail.toFinset ⊆
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (t + 3))) := fun x hx ↦ by
    have := k3TailGraph_cycle_support_lt_three hw x (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hcard := (Finset.card_le_card hsub).trans (card_tri_le_three _ _ _)
  have hlen : w.support.tail.length = w.length := by rw [List.length_tail, w.length_support]; omega
  rw [List.toFinset_card_of_nodup hw.support_nodup, hlen] at hcard
  have h3 := hw.isCircuit.three_le_length; omega

/-- `k3TailGraph t` contains no simple cycles of even length. -/
theorem not_even_length_of_isCycle_k3TailGraph {t : ℕ} {u : Fin (t + 3)}
    {w : (k3TailGraph t).Walk u u} (hw : w.IsCycle) : ¬ Even w.length := by
  rw [length_eq_three_of_isCycle_k3TailGraph hw]; decide

private lemma k3TailEdgeIdx_swap {t : ℕ} {u v : Fin (t + 3)}
    (h1 : (k3TailGraph t).Adj u v) (h2 : (k3TailGraph t).Adj v u) :
    k3TailEdgeIdx t ⟨s(u, v), h1⟩ = k3TailEdgeIdx t ⟨s(v, u), h2⟩ :=
  congrArg (k3TailEdgeIdx t) (Subtype.ext Sym2.eq_swap)

private noncomputable def k3AltSum (t : ℕ) (y : EuclideanSpace ℝ (Fin (t + 3)))
    (es : List (k3TailGraph t).edgeSet) : ℝ :=
  altEdgeSum (fun e ↦ ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t e)) es

private lemma k3AltSum_append (t : ℕ) (y : EuclideanSpace ℝ (Fin (t + 3)))
    (es₁ es₂ : List (k3TailGraph t).edgeSet) :
    k3AltSum t y (es₁ ++ es₂) = k3AltSum t y es₁ + (-1 : ℝ) ^ es₁.length * k3AltSum t y es₂ := by
  simp [k3AltSum, altEdgeSum_append, zsmul_eq_mul]

private noncomputable def mappedHyp {t : ℕ} {u v : Fin (t + 3)}
    (w : (k3TailGraph t).Walk u v) (hp : w.IsPath) (hnil : ¬ w.Nil) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (t + 3))) :=
  (matchingHyperplane (k3TailEdgeIdx t) w.edgeSeq (w.edgeSeq_ne_nil_of_not_nil hnil)
    hp.isTrail.edgeSeq_nodup).map (k3TailCoordEquiv t)

private def tailVal (t : ℕ) (y : EuclideanSpace ℝ (Fin (t + 3))) (r : ℕ) : ℝ :=
  if h : 3 ≤ r ∧ r < t + 3 then y ⟨r, h.2⟩ else 0

private lemma symm_k3TailEdgeIdx_tailEdge (t : ℕ) (y : EuclideanSpace ℝ (Fin (t + 3)))
    {a b : Fin (t + 3)} (ha : 2 ≤ a.1) (hb : a.1 + 1 = b.1) (hadj : (k3TailGraph t).Adj a b) :
    ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t ⟨s(a, b), hadj⟩) =
      (-1 : ℝ) ^ (a.1 + 2) * (tailVal t y b.1 - tailVal t y a.1) := by
  have ha1 : a.1 + 1 < t + 3 := by omega
  obtain rfl : b = ⟨a.1 + 1, ha1⟩ := Fin.ext hb.symm
  rw [show (⟨s(a, ⟨a.1 + 1, ha1⟩), hadj⟩ : (k3TailGraph t).edgeSet) =
      ⟨s(⟨a.1, a.isLt⟩, ⟨a.1 + 1, ha1⟩), hadj⟩ from Subtype.ext rfl,
    k3TailEdgeIdx_tail t ha ha1 hadj, k3TailCoordEquiv_symm_apply]
  by_cases ha2 : a.1 = 2
  · simp [k3TailWTFun, tailVal, ha2, show 3 < t + 3 by omega,
      show (-1 : ℝ) ^ (2 + 2) = 1 by norm_num]
  · rw [k3TailWTFun_four_le y (by dsimp only; omega)]
    simp only [tailVal, show 3 ≤ a.1 by omega, a.isLt, ha1, show 3 ≤ a.1 + 1 by omega, and_self,
      ↓reduceDIte, show (⟨a.1 + 1 - 1, by omega⟩ : Fin (t + 3)) = a from Fin.ext (by simp),
      show a.1 + 1 + 1 = a.1 + 2 by omega, show (⟨a.1, a.isLt⟩ : Fin (t + 3)) = a from rfl]
    rw [pow_succ (-1 : ℝ) (a.1 + 1)]; ring

private lemma tail_walk_step_iff {t : ℕ} {a b : Fin (t + 3)}
    (ha : 2 ≤ a.1) (hb : 2 ≤ b.1) (hadj : (k3TailGraph t).Adj a b) :
    a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  rw [k3TailGraph_adj_iff] at hadj
  rcases hadj with ⟨_, _, hne⟩ | ⟨_, _, h⟩ <;> [exact absurd (Fin.ext (by omega)) hne; exact h]

private lemma tail_walk_ivt {t : ℕ} {a b : Fin (t + 3)} (w : (k3TailGraph t).Walk a b)
    (hall : ∀ x ∈ w.support, 2 ≤ x.1) {c : ℕ} (hc_ge : a.1 ≤ c)
    (hz : ∃ z ∈ w.support, c ≤ z.1) : ∃ u ∈ w.support, u.1 = c := by
  induction w with
  | nil =>
    obtain ⟨z, hz, _⟩ := hz; rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons x y z h w' ih =>
    have hall' : ∀ v ∈ w'.support, 2 ≤ v.1 := fun v hv ↦ hall v (List.mem_cons_of_mem x hv)
    obtain ⟨w0, hw0, hcw0⟩ := hz; rw [Walk.support_cons, List.mem_cons] at hw0
    rcases hw0 with rfl | hw0'
    · exact ⟨w0, Walk.start_mem_support _, by omega⟩
    · by_cases hxc : x.1 = c; · exact ⟨x, Walk.start_mem_support _, hxc⟩
      have hy_le : y.1 ≤ c := by
        rcases tail_walk_step_iff (hall x (Walk.start_mem_support _))
          (hall y (List.mem_cons_of_mem x (Walk.start_mem_support _))) h with _ | _ <;> omega
      obtain ⟨u, hu, huc⟩ := ih hall' hy_le ⟨w0, hw0', hcw0⟩
      exact ⟨u, List.mem_cons_of_mem x hu, huc⟩

private lemma tail_path_altEdgeSum_up {t : ℕ} (y : EuclideanSpace ℝ (Fin (t + 3)))
    {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v) (hp : w.IsPath)
    (hall : ∀ x ∈ w.support, 2 ≤ x.1) (hle : u.1 ≤ v.1) :
    k3AltSum t y w.edgeSeq = (-1 : ℝ) ^ (u.1 + 2) * (tailVal t y v.1 - tailVal t y u.1) := by
  induction w with
  | nil => simp [k3AltSum]
  | @cons a b z h w' ih =>
    have ha2 := hall a (Walk.start_mem_support _)
    have hb2 := hall b (List.mem_cons_of_mem a (Walk.start_mem_support _))
    have hall' : ∀ x ∈ w'.support, 2 ≤ x.1 := fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
    have hanot : a ∉ w'.support := (List.nodup_cons.mp hp.support_nodup).1
    have hab : a.1 + 1 = b.1 := by
      rcases tail_walk_step_iff ha2 hb2 h with hinc | hdec; · exact hinc
      · exfalso; obtain ⟨u0, hu0, hua⟩ := tail_walk_ivt w' hall' (by omega)
          ⟨z, Walk.end_mem_support w', hle⟩
        exact hanot (Fin.ext hua ▸ hu0)
    have hbz : b.1 ≤ z.1 := by
      by_contra hlt; exact hanot (Fin.ext (by omega : a.1 = z.1) ▸ Walk.end_mem_support w')
    have ih' := ih hp.of_cons hall' hbz; simp only [k3AltSum] at ih' ⊢
    rw [Walk.edgeSeq_cons, altEdgeSum_cons, ih', symm_k3TailEdgeIdx_tailEdge t y ha2 hab h,
      ← hab, pow_succ (-1 : ℝ) (a.1 + 2)]; ring

private lemma k3TailGraph_crossing_ivt {t : ℕ} {u v : Fin (t + 3)}
    (w : (k3TailGraph t).Walk u v) (hx : ∃ x ∈ w.support, x.1 ≤ 2)
    (hy : ∃ y ∈ w.support, 3 ≤ y.1) : ⟨2, by omega⟩ ∈ w.support := by
  induction w with
  | nil =>
    obtain ⟨x, hx, _⟩ := hx; obtain ⟨y, hy, _⟩ := hy
    simp only [Walk.support_nil, List.mem_singleton] at hx hy; subst hx hy; omega
  | @cons a b z h w' ih =>
    obtain ⟨x, hx, hx2⟩ := hx; obtain ⟨y, hy, hy3⟩ := hy
    by_cases ha2 : a.1 = 2
    · exact (show a = ⟨2, by omega⟩ from Fin.ext ha2) ▸ Walk.start_mem_support _
    · simp only [Walk.support_cons, List.mem_cons] at hx hy
      rcases lt_or_gt_of_ne ha2 with ha_lt | ha_gt
      · have hb2 : b.1 ≤ 2 := by
          rw [k3TailGraph_adj_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact List.mem_cons_of_mem a
          (ih ⟨b, Walk.start_mem_support _, hb2⟩ ⟨y, hy.resolve_left fun hya ↦ by omega, hy3⟩)
      · have hx' := hx.resolve_left fun hxa ↦ by omega
        by_cases hb2 : b.1 = 2
        · exact List.mem_cons_of_mem a
            ((show b = ⟨2, by omega⟩ from Fin.ext hb2) ▸ Walk.start_mem_support _)
        · have hb3 : 3 ≤ b.1 := by
            rw [k3TailGraph_adj_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
          exact List.mem_cons_of_mem a (ih ⟨x, hx', hx2⟩ ⟨b, Walk.start_mem_support _, hb3⟩)

private lemma path_to_v2_dichotomy {t : ℕ} {s e : Fin (t + 3)} (he : e.1 = 2)
    (p : (k3TailGraph t).Walk s e) (hp : p.IsPath) :
    (s.1 ≤ 2 → ∀ x ∈ p.support, x.1 < 3) ∧ (2 ≤ s.1 → ∀ x ∈ p.support, 2 ≤ x.1) := by
  induction p with
  | nil =>
    refine ⟨fun _ x hx ↦ ?_, fun _ x hx ↦ ?_⟩ <;>
    · simp only [Walk.support_nil, List.mem_singleton] at hx; rw [hx]; omega
  | @cons a b z h q ih =>
    have ha_ne : a.1 ≠ z.1 := Fin.val_ne_of_ne fun heq ↦
      (List.nodup_cons.mp hp.support_nodup).1 (heq ▸ Walk.end_mem_support q)
    have ihq := ih he hp.of_cons
    refine ⟨fun ha2 x hx ↦ ?_, fun ha2 x hx ↦ ?_⟩ <;>
      simp only [Walk.support_cons, List.mem_cons] at hx
    · rcases hx with rfl | hx'; · omega
      have hb2 : b.1 ≤ 2 := by
        rw [k3TailGraph_adj_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact ihq.1 hb2 x hx'
    · rcases hx with rfl | hx'; · omega
      have hb2 : 2 ≤ b.1 := by
        rw [k3TailGraph_adj_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact ihq.2 hb2 x hx'

private lemma mappedHyp_eq_mkOfIntEq {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) {a : Fin (t + 3) → ℤ} (ha : a ≠ 0)
    (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔ ∑ i : Fin (t + 3), (a i : ℝ) * y i = 0) :
    mappedHyp w hp hnil = mkOfIntEq ha 0 := by
  ext y; rw [mappedHyp, AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum,
    mem_mkOfIntEq_iff, Int.cast_zero]; exact hiff y

private lemma mappedHyp_sTailZero {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) (i : Fin (t + 3))
    (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔ y i = 0) :
    mappedHyp w hp hnil = mkOfIntEq (sTailZeroVec_ne_zero t i) 0 :=
  mappedHyp_eq_mkOfIntEq w hp hnil _ fun y ↦ by
    rw [sTailZeroVec, sum_single_intCast_mul (F := ℝ) i (fun j ↦ y j)]; exact hiff y

private lemma mappedHyp_sTailDiff {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) {i₁ i₂ : Fin (t + 3)} (h₁₂ : i₁ < i₂)
    (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔ y i₂ = y i₁) :
    mappedHyp w hp hnil = mkOfIntEq (sTailDiffVec_ne_zero t h₁₂) 0 :=
  mappedHyp_eq_mkOfIntEq w hp hnil _ fun y ↦ by
    simp [sTailDiffVec, sub_mul, Finset.sum_sub_distrib, sum_single_intCast_mul (F := ℝ),
      sub_eq_zero, hiff y]

private lemma mappedHyp_sTailMix {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) {i : Fin (t + 3)} (hi : 3 ≤ i.1)
    (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔
      y i = y ⟨0, by omega⟩ - y ⟨1, by omega⟩ + y ⟨2, by omega⟩) :
    mappedHyp w hp hnil = mkOfIntEq (sTailMixVec_ne_zero t hi) 0 :=
  mappedHyp_eq_mkOfIntEq w hp hnil _ fun y ↦ by
    simp only [sTailMixVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
      add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_single_intCast_mul (F := ℝ)]
    exact (hiff y).trans ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma mappedHyp_sTailTri {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔
      y ⟨0, by omega⟩ - y ⟨1, by omega⟩ + y ⟨2, by omega⟩ = 0) :
    mappedHyp w hp hnil = mkOfIntEq (sTailTriVec_ne_zero t) 0 :=
  mappedHyp_eq_mkOfIntEq w hp hnil _ fun y ↦ by
    simp only [sTailTriVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
      add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_single_intCast_mul (F := ℝ)]
    exact hiff y

private lemma sTailZero_mem_sTail {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) (i : Fin (t + 3))
    (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔ y i = 0) :
    mappedHyp w hp hnil ∈ sTailArrangement t :=
  mappedHyp_sTailZero w hp hnil i hiff ▸ (mem_sTailArrangement_iff t).mpr (Or.inl ⟨i, rfl⟩)

private lemma sTailDiff_mem_sTail {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) {i₁ i₂ : Fin (t + 3)} (h₁₂ : i₁ < i₂)
    (hne : ¬ (i₁.1 = 0 ∧ i₂.1 = 2)) (hiff : ∀ y, k3AltSum t y w.edgeSeq = 0 ↔ y i₂ = y i₁) :
    mappedHyp w hp hnil ∈ sTailArrangement t :=
  mappedHyp_sTailDiff w hp hnil h₁₂ hiff ▸
    (mem_sTailArrangement_iff t).mpr (Or.inr (Or.inl ⟨i₁, i₂, h₁₂, hne, rfl⟩))

private lemma mappedHyp_reverse {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) :
    mappedHyp w hp hnil =
      mappedHyp w.reverse hp.reverse (by simpa [Walk.nil_reverse] using hnil) := by
  ext y; simp only [mappedHyp, AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum]
  have hrev : w.reverse.edgeSeq = w.edgeSeq.reverse :=
    List.map_injective_iff.mpr Subtype.val_injective
      (by rw [Walk.map_val_edgeSeq, List.map_reverse, Walk.map_val_edgeSeq, Walk.edges_reverse])
  rw [hrev, altEdgeSum_reverse, zsmul_eq_mul]; simp

private lemma k3Adj02 (t : ℕ) : (k3TailGraph t).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by simp
private lemma k3Adj12 (t : ℕ) : (k3TailGraph t).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by simp
private lemma k3Adj01 (t : ℕ) : (k3TailGraph t).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp

private lemma k3_step_eval (t : ℕ) (y : EuclideanSpace ℝ (Fin (t + 3))) {a b : Fin (t + 3)}
    (ha : a.1 < 3) (hb : b.1 < 3) (hadj : (k3TailGraph t).Adj a b) :
    ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t ⟨s(a, b), hadj⟩) =
      if (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) then y ⟨0, by omega⟩
      else if (a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 1) then y ⟨1, by omega⟩
      else y ⟨1, by omega⟩ - y ⟨2, by omega⟩ := by
  have hne : a.1 ≠ b.1 := fun h ↦ hadj.ne (Fin.ext h)
  have hidx (i₀ i₁ : ℕ) (hi₀ : i₀ < t + 3) (hi₁ : i₁ < t + 3)
      (h' : (k3TailGraph t).Adj ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩) (ha' : a.1 = i₀) (hb' : b.1 = i₁) :
      ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t ⟨s(a, b), hadj⟩) =
        k3TailWTFun t y (k3TailEdgeIdx t ⟨s(⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩), h'⟩) := by
    rw [k3TailCoordEquiv_symm_apply]; congr 2; apply Subtype.ext
    change s(a, b) = s(⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩)
    rw [show a = ⟨i₀, hi₀⟩ from Fin.ext ha', show b = ⟨i₁, hi₁⟩ from Fin.ext hb']
  rcases (by omega : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2) with ha' | ha' | ha' <;>
    rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2) with hb' | hb' | hb' <;> try omega
  · rw [hidx 0 1 _ _ (k3Adj01 t) ha' hb', k3TailEdgeIdx_two]; simp [k3TailWTFun, ha', hb']
  · rw [hidx 0 2 _ _ (k3Adj02 t) ha' hb', k3TailEdgeIdx_zero]; simp [k3TailWTFun, ha', hb']
  · rw [hidx 1 0 _ _ (k3Adj01 t).symm ha' hb', k3TailEdgeIdx_swap _ (k3Adj01 t), k3TailEdgeIdx_two]
    simp [k3TailWTFun, ha', hb']
  · rw [hidx 1 2 _ _ (k3Adj12 t) ha' hb', k3TailEdgeIdx_one]; simp [k3TailWTFun, ha', hb']
  · rw [hidx 2 0 _ _ (k3Adj02 t).symm ha' hb', k3TailEdgeIdx_swap _ (k3Adj02 t),
      k3TailEdgeIdx_zero]; simp [k3TailWTFun, ha', hb']
  · rw [hidx 2 1 _ _ (k3Adj12 t).symm ha' hb', k3TailEdgeIdx_swap _ (k3Adj12 t), k3TailEdgeIdx_one]
    simp [k3TailWTFun, ha', hb']

private lemma k3AltSum_walk1 {t : ℕ} (y : EuclideanSpace ℝ (Fin (t + 3))) {a b : Fin (t + 3)}
    (h : (k3TailGraph t).Adj a b) :
    k3AltSum t y (Walk.cons h Walk.nil).edgeSeq =
      ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t ⟨s(a, b), h⟩) := by simp [k3AltSum]
private lemma k3AltSum_walk2 {t : ℕ} (y : EuclideanSpace ℝ (Fin (t + 3))) {a b c : Fin (t + 3)}
    (h₁ : (k3TailGraph t).Adj a b) (h₂ : (k3TailGraph t).Adj b c) :
    k3AltSum t y (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).edgeSeq =
      ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t ⟨s(a, b), h₁⟩) -
        ((k3TailCoordEquiv t).symm y) (k3TailEdgeIdx t ⟨s(b, c), h₂⟩) := by simp [k3AltSum]

private lemma k3_path_lt_three_up_mem_sTail {t : ℕ} {u v : Fin (t + 3)}
    (w : (k3TailGraph t).Walk u v) (hp : w.IsPath) (hnil : ¬ w.Nil)
    (hlt : ∀ x ∈ w.support, x.1 < 3) (huv : u.1 < v.1) :
    mappedHyp w hp hnil ∈ sTailArrangement t := by
  have hcard := walk_length_le_two_of_lt_three hp hlt
  have hu3 := hlt u (Walk.start_mem_support _); have hv3 := hlt v (Walk.end_mem_support _)
  cases w with
  | nil => simp at huv
  | cons h₁ w₁ =>
    rename_i b; cases w₁ with
    | nil =>
      have he1 (y) := (k3AltSum_walk1 y h₁).trans (k3_step_eval t y hu3 hv3 h₁)
      rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2) with hu' | hu' | hu' <;>
        rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2) with hv' | hv' | hv' <;> try omega
      · exact sTailDiff_mem_sTail _ _ _ (show (⟨1, by omega⟩ : Fin (t + 3)) < ⟨2, by omega⟩ from
          by simp [Fin.lt_def]) (by simp) fun y ↦ by
            rw [he1 y]; simp [hu', hv', lin_sub_eq_zero_symm]
      · exact sTailZero_mem_sTail _ _ _ ⟨0, by omega⟩ fun y ↦ by rw [he1 y]; simp [hu', hv']
      · exact sTailZero_mem_sTail _ _ _ ⟨1, by omega⟩ fun y ↦ by rw [he1 y]; simp [hu', hv']
    | cons h₂ w₂ =>
      cases w₂ with
      | nil =>
        have hb3 := hlt b (List.mem_cons_of_mem u (Walk.start_mem_support _))
        have hub := Fin.val_ne_of_ne h₁.ne; have hbv := Fin.val_ne_of_ne h₂.ne
        have he2 (y) := (k3AltSum_walk2 y h₁ h₂).trans
          (congrArg₂ (· - ·) (k3_step_eval t y hu3 hb3 h₁) (k3_step_eval t y hb3 hv3 h₂))
        rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2) with hu' | hu' | hu' <;>
          rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2) with hb' | hb' | hb' <;>
          rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2) with hv' | hv' | hv' <;> try omega
        · exact sTailZero_mem_sTail _ _ _ ⟨2, by omega⟩ fun y ↦ by rw [he2 y]; simp [hu', hb', hv']
        · exact sTailDiff_mem_sTail _ _ _ (show (⟨0, by omega⟩ : Fin (t + 3)) < ⟨1, by omega⟩ from
            by simp) (by simp) fun y ↦ by rw [he2 y]; simp [hu', hb', hv', lin_sub_eq_zero_symm]
        · rw [mappedHyp_sTailTri _ _ _ fun y ↦ by
            rw [he2 y]; simp only [hu', hb', hv']; norm_num
            exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩]
          exact (mem_sTailArrangement_iff t).mpr (Or.inr (Or.inr (Or.inr rfl)))
      | cons _ _ => simp only [Walk.length_cons] at hcard; omega

private lemma k3_path_lt_three_mem_sTail {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) (hlt : ∀ x ∈ w.support, x.1 < 3) :
    mappedHyp w hp hnil ∈ sTailArrangement t := by
  rcases lt_trichotomy u.1 v.1 with huv | huv | hvu
  · exact k3_path_lt_three_up_mem_sTail w hp hnil hlt huv
  · exfalso; cases w with | nil => exact hnil Walk.Nil.nil | cons _ q =>
      exact (List.nodup_cons.mp hp.support_nodup).1 (Fin.ext huv ▸ Walk.end_mem_support q)
  · rw [mappedHyp_reverse w hp hnil]
    refine k3_path_lt_three_up_mem_sTail w.reverse hp.reverse (by simpa [Walk.nil_reverse]) ?_ hvu
    intro x hx; rw [Walk.support_reverse, List.mem_reverse] at hx; exact hlt x hx

private lemma k3_path_to_v2_altEdgeSum {t : ℕ} {u : Fin (t + 3)}
    (w : (k3TailGraph t).Walk u ⟨2, by omega⟩) (hp : w.IsPath) (hu2 : u.1 < 2)
    (hlt : ∀ x ∈ w.support, x.1 < 3) :
    (w.length = 1 ∧ (∀ y, k3AltSum t y w.edgeSeq = y u)) ∨
    (w.length = 2 ∧ ((∀ y, k3AltSum t y w.edgeSeq = -y ⟨2, by omega⟩) ∨
      (∀ y, k3AltSum t y w.edgeSeq = -y ⟨0, by omega⟩ + y ⟨1, by omega⟩ - y ⟨2, by omega⟩))) := by
  have hcard := walk_length_le_two_of_lt_three hp hlt
  have h2lt : (⟨2, by omega⟩ : Fin (t + 3)).1 < 3 := by simp
  cases w with
  | nil => simp at hu2
  | cons h₁ w₁ =>
    rename_i b; cases w₁ with
    | nil =>
      refine Or.inl ⟨rfl, fun y ↦ ?_⟩; rw [k3AltSum_walk1, k3_step_eval t y (by omega) h2lt h₁]
      rcases (by omega : u.1 = 0 ∨ u.1 = 1) with hu' | hu'
      · exact (by simp [hu'] : _ = y ⟨0, by omega⟩).trans (congrArg y (Fin.ext hu'.symm))
      · exact (by simp [hu'] : _ = y ⟨1, by omega⟩).trans (congrArg y (Fin.ext hu'.symm))
    | cons h₂ w₂ =>
      cases w₂ with
      | nil =>
        refine Or.inr ⟨rfl, ?_⟩
        have hb3 := hlt b (List.mem_cons_of_mem u (Walk.start_mem_support _))
        have hub := Fin.val_ne_of_ne h₁.ne
        have hbc : b.1 ≠ 2 := fun h ↦ h₂.ne (Fin.ext (by simp [h]))
        have he2 (y) := (k3AltSum_walk2 y h₁ h₂).trans
          (congrArg₂ (· - ·) (k3_step_eval t y (by omega) hb3 h₁) (k3_step_eval t y hb3 h2lt h₂))
        rcases (by omega : u.1 = 0 ∨ u.1 = 1) with hu' | hu' <;>
          rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2) with hb' | hb' | hb' <;> try omega
        · exact Or.inl fun y ↦ by rw [he2 y]; simp [hu', hb']
        · exact Or.inr fun y ↦ by rw [he2 y]; simp [hu', hb']; ring
      | cons _ _ => simp only [Walk.length_cons] at hcard; omega

private lemma path_crossing_mem_sTail {t : ℕ} {a b : Fin (t + 3)} (p : (k3TailGraph t).Walk a b)
    (hp : p.IsPath) (h2 : ⟨2, by omega⟩ ∈ p.support) (ha2 : a.1 < 2) (hb3 : 3 ≤ b.1) :
    mappedHyp p hp (fun h ↦ by cases h; omega) ∈ sTailArrangement t := by
  let p₁ := p.takeUntil ⟨2, by omega⟩ h2; let p₂ := p.dropUntil ⟨2, by omega⟩ h2
  have hp₁ := hp.takeUntil h2; have hp₂ := hp.dropUntil h2
  have hlt₁ := (path_to_v2_dichotomy rfl p₁ hp₁).1 ha2.le
  have hge₂ : ∀ x ∈ p₂.support, 2 ≤ x.1 := fun x hx ↦
    (path_to_v2_dichotomy rfl p₂.reverse hp₂.reverse).2 (by omega) x
      (by rw [Walk.support_reverse, List.mem_reverse]; exact hx)
  have halt (y) :
      k3AltSum t y p.edgeSeq = k3AltSum t y p₁.edgeSeq + (-1 : ℝ) ^ p₁.length * y b := by
    rw [show p.edgeSeq = p₁.edgeSeq ++ p₂.edgeSeq by rw [← Walk.edgeSeq_append, p.take_spec h2],
      k3AltSum_append, Walk.length_edgeSeq,
      tail_path_altEdgeSum_up y p₂ hp₂ hge₂ (Nat.le_trans (by simp) hb3)]
    simp [tailVal, hb3, b.isLt, show (-1 : ℝ) ^ (2 + 2) = 1 by norm_num, Fin.eta b b.isLt]
  rcases k3_path_to_v2_altEdgeSum p₁ hp₁ ha2 hlt₁ with ⟨hlen1, hfun⟩ | ⟨hlen2, hfun | hfun⟩
  · exact sTailDiff_mem_sTail p hp _ (show a < b from Fin.lt_def.mpr (by omega)) (by omega)
      fun y ↦ by
        rw [halt y, hfun y, hlen1, pow_one]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact sTailDiff_mem_sTail p hp _ (show (⟨2, by omega⟩ : Fin (t + 3)) < b from
      Fin.lt_def.mpr (by dsimp; omega)) (by simp) fun y ↦ by
      rw [halt y, hfun y, hlen2]; norm_num; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [mappedHyp_sTailMix p hp _ hb3 fun y ↦ by
      rw [halt y, hfun y, hlen2]; norm_num
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩]
    exact (mem_sTailArrangement_iff t).mpr (Or.inr (Or.inr (Or.inl ⟨b, hb3, rfl⟩)))

private lemma path_mem_sTailArrangement {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) : mappedHyp w hp hnil ∈ sTailArrangement t := by
  classical
  by_cases hlt3 : ∀ x ∈ w.support, x.1 < 3
  · exact k3_path_lt_three_mem_sTail w hp hnil hlt3
  · push Not at hlt3
    by_cases hge2 : ∀ x ∈ w.support, 2 ≤ x.1
    · have hup {a b : Fin (t + 3)} (p : (k3TailGraph t).Walk a b) (hp' : p.IsPath)
          (hnil' : ¬ p.Nil) (hall' : ∀ x ∈ p.support, 2 ≤ x.1) (hlt : a.1 < b.1) :
          mappedHyp p hp' hnil' ∈ sTailArrangement t := by
        by_cases ha_eq : a.1 = 2
        · exact sTailZero_mem_sTail p hp' _ b fun y ↦ by
            rw [tail_path_altEdgeSum_up y p hp' hall' hlt.le]
            simp [tailVal, ha_eq, show 3 ≤ b.1 by omega, b.isLt,
              show (-1 : ℝ) ^ (2 + 2) = 1 by norm_num, Fin.eta b b.isLt]
        · have ha2 := hall' a (Walk.start_mem_support _)
          exact sTailDiff_mem_sTail p hp' _ (Fin.lt_def.mpr hlt) (by omega) fun y ↦ by
            rw [tail_path_altEdgeSum_up y p hp' hall' hlt.le]
            simp [tailVal, show 3 ≤ a.1 by omega, a.isLt, show 3 ≤ b.1 by omega, b.isLt,
              Fin.eta a a.isLt, Fin.eta b b.isLt,
              pow_ne_zero (a.1 + 2) (by norm_num : (-1 : ℝ) ≠ 0), sub_eq_zero]
      rcases lt_trichotomy u.1 v.1 with huv | huv | hvu
      · exact hup w hp hnil hge2 huv
      · exfalso; cases w with | nil => exact hnil Walk.Nil.nil | cons _ w' =>
          exact (List.nodup_cons.mp hp.support_nodup).1 (Fin.ext huv ▸ Walk.end_mem_support w')
      · rw [mappedHyp_reverse w hp hnil]
        refine hup w.reverse hp.reverse (by simpa [Walk.nil_reverse]) ?_ hvu
        intro x hx; rw [Walk.support_reverse, List.mem_reverse] at hx; exact hge2 x hx
    · push Not at hge2; obtain ⟨x₀, hx₀, hx₀2⟩ := hge2; obtain ⟨y₀, hy₀, hy₀3⟩ := hlt3
      have h2 := k3TailGraph_crossing_ivt w ⟨x₀, hx₀, by omega⟩ ⟨y₀, hy₀, hy₀3⟩
      let w₁ := w.takeUntil ⟨2, by omega⟩ h2; let w₂ := w.dropUntil ⟨2, by omega⟩ h2
      have hw₁ := hp.takeUntil h2; have hw₂ := hp.dropUntil h2
      have hmem : ∀ z ∈ w.support, z ∈ w₁.support ∨ z ∈ w₂.support := fun z hz ↦ by
        rw [← w.take_spec h2, Walk.mem_support_append_iff] at hz; exact hz
      have hcross : (u.1 < 2 ∧ 3 ≤ v.1) ∨ (v.1 < 2 ∧ 3 ≤ u.1) := by
        by_contra hnot
        by_cases hle2 : u.1 ≤ 2 ∧ v.1 ≤ 2
        · rcases hmem y₀ hy₀ with hy₁ | hy₂
          · exact absurd ((path_to_v2_dichotomy rfl w₁ hw₁).1 hle2.1 y₀ hy₁) (by omega)
          · exact absurd ((path_to_v2_dichotomy rfl w₂.reverse hw₂.reverse).1 hle2.2 y₀
              ((Walk.support_reverse _).symm ▸ List.mem_reverse.mpr hy₂)) (by omega)
        · have hge2_end : 2 ≤ u.1 ∧ 2 ≤ v.1 := by omega
          rcases hmem x₀ hx₀ with hx₁ | hx₂
          · exact absurd ((path_to_v2_dichotomy rfl w₁ hw₁).2 hge2_end.1 x₀ hx₁) (by omega)
          · exact absurd ((path_to_v2_dichotomy rfl w₂.reverse hw₂.reverse).2 hge2_end.2 x₀
              ((Walk.support_reverse _).symm ▸ List.mem_reverse.mpr hx₂)) (by omega)
      rcases hcross with ⟨hu2, hv3⟩ | ⟨hv2, hu3⟩
      · exact path_crossing_mem_sTail w hp h2 hu2 hv3
      · rw [mappedHyp_reverse w hp hnil]
        exact path_crossing_mem_sTail w.reverse hp.reverse (by simpa using h2) hv2 hu3

private def tailWalkUp (t a d : ℕ) (ha : 2 ≤ a) (had : a + d < t + 3) :
    (k3TailGraph t).Walk ⟨a, by omega⟩ ⟨a + d, had⟩ := match d with
  | 0 => Walk.nil
  | d' + 1 => (Walk.cons (v := ⟨a + 1, by omega⟩)
      (by rw [k3TailGraph_adj_iff]; exact Or.inr ⟨ha, Nat.le_succ_of_le ha, Or.inl rfl⟩)
      (tailWalkUp t (a + 1) d' (by omega) (by omega))).copy rfl (Fin.ext (by simp; omega))

private lemma tailWalkUp_support_ge {t a d : ℕ} (ha : 2 ≤ a) (had : a + d < t + 3) :
    ∀ x ∈ (tailWalkUp t a d ha had).support, a ≤ x.1 := by
  induction d generalizing a with
  | zero => intro x hx; rw [tailWalkUp, Walk.support_nil, List.mem_singleton] at hx; rw [hx]
  | succ d ih =>
    intro x hx; dsimp only [tailWalkUp] at hx
    rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ Nat.le_trans (Nat.le_succ a) (ih _ _ x h))

private lemma tailWalkUp_isPath {t a d : ℕ} (ha : 2 ≤ a) (had : a + d < t + 3) :
    (tailWalkUp t a d ha had).IsPath := by
  rw [Walk.isPath_def]; induction d generalizing a with
  | zero => simp [tailWalkUp]
  | succ d ih =>
    dsimp only [tailWalkUp]; rw [Walk.support_copy, Walk.support_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih (by omega) (by omega)⟩
    have hge := tailWalkUp_support_ge (by omega) (by omega) ⟨a, by omega⟩ hmem
    dsimp only at hge; omega

private lemma tailWalkUp_tail_ge {t a : ℕ} :
    ∀ (d : ℕ) (ha : 2 ≤ a) (had : a + d < t + 3) x,
      x ∈ (tailWalkUp t a d ha had).support.tail → a + 1 ≤ x.1
  | 0, _, _, _, hx => by simp [tailWalkUp] at hx
  | _ + 1, ha, had, x, hx => by
    dsimp only [tailWalkUp] at hx; rw [Walk.support_copy, Walk.support_cons, List.tail_cons] at hx
    exact tailWalkUp_support_ge (by omega) (by omega) x hx

private def tailWalkBetween (t : ℕ) {a b : Fin (t + 3)} (ha : 2 ≤ a.1) (hab : a.1 ≤ b.1) :
    (k3TailGraph t).Walk a b :=
  (tailWalkUp t a.1 (b.1 - a.1) ha (by have := b.isLt; omega)).copy (Fin.ext rfl)
    (Fin.ext (by dsimp only; omega))

private lemma tailWalkBetween_isPath {t : ℕ} {a b : Fin (t + 3)} (ha : 2 ≤ a.1) (hab : a.1 ≤ b.1) :
    (tailWalkBetween t ha hab).IsPath := by
  rw [tailWalkBetween, Walk.isPath_copy]; exact tailWalkUp_isPath ha _

private lemma tailWalkBetween_support_ge {t : ℕ} {a b : Fin (t + 3)} (ha : 2 ≤ a.1)
    (hab : a.1 ≤ b.1) : ∀ x ∈ (tailWalkBetween t ha hab).support, 2 ≤ x.1 := fun x hx ↦ by
  rw [tailWalkBetween, Walk.support_copy] at hx
  exact Nat.le_trans ha (tailWalkUp_support_ge ha _ x hx)

private def tailWalkTo (t : ℕ) (b : Fin (t + 3)) (hb : 3 ≤ b.1) :
    (k3TailGraph t).Walk ⟨2, by omega⟩ b := tailWalkBetween t le_rfl (by dsimp only; omega)

private lemma tailWalkTo_altEdgeSum {t : ℕ} (y : EuclideanSpace ℝ (Fin (t + 3)))
    (b : Fin (t + 3)) (hb : 3 ≤ b.1) : k3AltSum t y (tailWalkTo t b hb).edgeSeq = y b := by
  rw [tailWalkTo, tail_path_altEdgeSum_up y _ (tailWalkBetween_isPath _ _)
    (tailWalkBetween_support_ge _ _) (by dsimp only; omega)]
  simp [tailVal, hb, b.isLt, show (-1 : ℝ) ^ (2 + 2) = 1 by norm_num, Fin.eta b b.isLt]

private lemma mem_mapAffine_of_path {t : ℕ} {u v : Fin (t + 3)} (w : (k3TailGraph t).Walk u v)
    (hp : w.IsPath) (hnil : ¬ w.Nil) {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (t + 3)))}
    (hEq : mappedHyp w hp hnil = H) :
    H ∈ mapAffine (k3TailCoordEquiv t) (matchingArrangement (k3TailGraph t) (k3TailEdgeIdx t)) :=
  (mem_mapAffine_iff_exists (k3TailCoordEquiv t)).mpr
    ⟨_, (mem_matchingArrangement_iff _ _).mpr ⟨w.edgeSeq, .of_isPath hp hnil, rfl⟩, hEq⟩

private lemma walk1_isPath {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Walk.cons h Walk.nil).IsPath := by
  rw [Walk.isPath_def, Walk.support_cons, Walk.support_nil]; simp [h.ne]
private lemma walk2_isPath {V : Type*} {G : SimpleGraph V} {u v w : V} (h₁ : G.Adj u v)
    (h₂ : G.Adj v w) (huw : u ≠ w) : (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsPath := by
  rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]
  simp [h₁.ne, h₂.ne, huw]
private lemma walk1_lt3 {t : ℕ} {a b : Fin (t + 3)} (ha : a.1 < 3) (hb : b.1 < 3)
    (h : (k3TailGraph t).Adj a b) : ∀ x ∈ (Walk.cons h Walk.nil).support, x.1 < 3 := by
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false]
  rintro x (rfl | rfl) <;> assumption
private lemma walk2_lt3 {t : ℕ} {a b c : Fin (t + 3)} (ha : a.1 < 3) (hb : b.1 < 3) (hc : c.1 < 3)
    (h₁ : (k3TailGraph t).Adj a b) (h₂ : (k3TailGraph t).Adj b c) :
    ∀ x ∈ (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).support, x.1 < 3 := by
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false]
  rintro x (rfl | rfl | rfl) <;> assumption

private lemma k3_append_tailWalkTo_isPath {t : ℕ} {u : Fin (t + 3)}
    (w₁ : (k3TailGraph t).Walk u ⟨2, by omega⟩) (hp₁ : w₁.IsPath)
    (hlt : ∀ x ∈ w₁.support, x.1 < 3) (b : Fin (t + 3)) (hb : 3 ≤ b.1) :
    (w₁.append (tailWalkTo t b hb)).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, (tailWalkBetween_isPath _ _).support_nodup.tail,
    fun x hx₁ y hy₂ h ↦ ?_⟩
  have := hlt x hx₁; rw [tailWalkTo, tailWalkBetween, Walk.support_copy] at hy₂
  have := tailWalkUp_tail_ge (b.1 - 2) le_rfl (by have := b.isLt; omega) y hy₂
  subst h; omega

private lemma k3Prefix_append_diff_mem_mapAffine {t : ℕ} {u i₁ i₂ : Fin (t + 3)}
    (w₁ : (k3TailGraph t).Walk u ⟨2, by omega⟩) (hp₁ : w₁.IsPath)
    (hlt : ∀ x ∈ w₁.support, x.1 < 3) (h₁₂ : i₁ < i₂) (hi₂3 : 3 ≤ i₂.1) {c : ℝ} (hc : c ≠ 0)
    (hlen : (-1 : ℝ) ^ w₁.length = -c) (heval : ∀ y, k3AltSum t y w₁.edgeSeq = c * y i₁) :
    mkOfIntEq (sTailDiffVec_ne_zero t h₁₂) 0 ∈
      mapAffine (k3TailCoordEquiv t) (matchingArrangement (k3TailGraph t) (k3TailEdgeIdx t)) :=
  mem_mapAffine_of_path (w₁.append (tailWalkTo t i₂ hi₂3))
    (k3_append_tailWalkTo_isPath w₁ hp₁ hlt i₂ hi₂3)
    (walk_not_nil_of_ne _ (Fin.ne_of_val_ne (by
      have := hlt u (Walk.start_mem_support _); omega)))
    (mappedHyp_sTailDiff _ _ _ h₁₂ fun y ↦ by
      simp only [Walk.edgeSeq_append, k3AltSum_append, Walk.length_edgeSeq,
        tailWalkTo_altEdgeSum y i₂ hi₂3, heval y, hlen]
      rw [show c * y i₁ + -c * y i₂ = -c * (y i₂ - y i₁) by ring, mul_eq_zero, neg_eq_zero,
        or_iff_right hc, sub_eq_zero])

/-- Under the coordinate transformation `k3TailCoordEquiv t`, the matching arrangement
`MA(k3TailGraph t)` is literally `sTailArrangement t`. -/
theorem mapAffine_k3TailCoordEquiv_matchingArrangement (t : ℕ) :
    mapAffine (k3TailCoordEquiv t) (matchingArrangement (k3TailGraph t) (k3TailEdgeIdx t)) =
      sTailArrangement t := by
  ext H; constructor
  · intro hH
    obtain ⟨H₀, hH₀, rfl⟩ := (mem_mapAffine_iff_exists (k3TailCoordEquiv t)).mp hH
    obtain ⟨es, hes, rfl⟩ := (mem_matchingArrangement_iff _ _).mp hH₀
    rcases (isMatchingSequence_iff (k3TailGraph t) es).mp hes with
      ⟨u, v, w, hp, hnil, heq⟩ | ⟨u, w, hcyc, heven, _⟩
    · have hes_eq : es = w.edgeSeq :=
        List.map_injective_iff.mpr Subtype.val_injective (heq.trans w.map_val_edgeSeq.symm)
      subst hes_eq; exact path_mem_sTailArrangement w hp hnil
    · exact (not_even_length_of_isCycle_k3TailGraph hcyc heven).elim
  · intro hH
    let w02 := Walk.cons (k3Adj02 t) Walk.nil; let w12 := Walk.cons (k3Adj12 t) Walk.nil
    let w012 := Walk.cons (k3Adj01 t) (Walk.cons (k3Adj12 t) Walk.nil)
    let w102 := Walk.cons (k3Adj01 t).symm (Walk.cons (k3Adj02 t) Walk.nil)
    have hw02 := walk1_isPath (k3Adj02 t); have hw12 := walk1_isPath (k3Adj12 t)
    have hw012 := walk2_isPath (k3Adj01 t) (k3Adj12 t) (Fin.ne_of_val_ne (by simp))
    have hw102 := walk2_isPath (k3Adj01 t).symm (k3Adj02 t) (Fin.ne_of_val_ne (by simp))
    have heval02 (y) : k3AltSum t y w02.edgeSeq = y ⟨0, by omega⟩ := by
      rw [k3AltSum_walk1, k3_step_eval t y (by simp) (by simp) (k3Adj02 t)]; simp
    have heval12 (y) : k3AltSum t y w12.edgeSeq = y ⟨1, by omega⟩ := by
      rw [k3AltSum_walk1, k3_step_eval t y (by simp) (by simp) (k3Adj12 t)]; simp
    have heval012 (y) : k3AltSum t y w012.edgeSeq = -y ⟨2, by omega⟩ := by
      rw [k3AltSum_walk2, k3_step_eval t y (by simp) (by simp) (k3Adj01 t),
        k3_step_eval t y (by simp) (by simp) (k3Adj12 t)]; simp
    have heval102 (y) :
        k3AltSum t y w102.edgeSeq = y ⟨1, by omega⟩ - y ⟨2, by omega⟩ - y ⟨0, by omega⟩ := by
      rw [k3AltSum_walk2, k3_step_eval t y (by simp) (by simp) (k3Adj01 t).symm,
        k3_step_eval t y (by simp) (by simp) (k3Adj02 t)]; simp
    have hy_eq (y : EuclideanSpace ℝ (Fin (t + 3))) {j : Fin (t + 3)} {k : ℕ} (hk : k < t + 3)
        (hjk : j.1 = k) : y j = y ⟨k, hk⟩ := congrArg y (Fin.ext hjk)
    rcases (mem_sTailArrangement_iff t).mp hH with
      ⟨i, rfl⟩ | ⟨i₁, i₂, h₁₂, hne, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    · rcases fin_cases_head i with hi | hi | hi | hi
      · exact mem_mapAffine_of_path w02 hw02 walk_cons_not_nil
          (mappedHyp_sTailZero _ _ _ i fun y ↦ by rw [heval02 y, hy_eq y (by omega) hi])
      · exact mem_mapAffine_of_path w12 hw12 walk_cons_not_nil
          (mappedHyp_sTailZero _ _ _ i fun y ↦ by rw [heval12 y, hy_eq y (by omega) hi])
      · exact mem_mapAffine_of_path w012 hw012 walk_cons_not_nil (mappedHyp_sTailZero _ _ _ i
          fun y ↦ by rw [heval012 y, neg_eq_zero, hy_eq y (by omega) hi])
      · exact mem_mapAffine_of_path (tailWalkTo t i hi) (tailWalkBetween_isPath _ _)
          (walk_not_nil_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega)))
          (mappedHyp_sTailZero _ _ _ i fun y ↦ by rw [tailWalkTo_altEdgeSum y i hi])
    · by_cases hi₂ : i₂.1 < 3
      · have h12v : i₁.1 < i₂.1 := h₁₂
        rcases (by omega : i₁.1 = 0 ∨ i₁.1 = 1 ∨ i₁.1 = 2) with hi₁' | hi₁' | hi₁' <;>
          rcases (by omega : i₂.1 = 0 ∨ i₂.1 = 1 ∨ i₂.1 = 2) with hi₂' | hi₂' | hi₂' <;> try omega
        · refine mem_mapAffine_of_path _ (walk2_isPath (k3Adj02 t) (k3Adj12 t).symm
            (Fin.ne_of_val_ne (by simp))) walk_cons_not_nil
            (mappedHyp_sTailDiff _ _ _ h₁₂ fun y ↦ ?_)
          rw [k3AltSum_walk2, k3_step_eval t y (by simp) (by simp) (k3Adj02 t),
            k3_step_eval t y (by simp) (by simp) (k3Adj12 t).symm,
            hy_eq y (by omega) hi₁', hy_eq y (by omega) hi₂']; norm_num; exact lin_sub_eq_zero_symm
        · refine mem_mapAffine_of_path _ (walk1_isPath (k3Adj01 t)) walk_cons_not_nil
            (mappedHyp_sTailDiff _ _ _ h₁₂ fun y ↦ ?_)
          rw [k3AltSum_walk1, k3_step_eval t y (by simp) (by simp) (k3Adj01 t),
            hy_eq y (by omega) hi₁', hy_eq y (by omega) hi₂']; norm_num; exact lin_sub_eq_zero_symm
      · have hi₂3 : 3 ≤ i₂.1 := by omega
        rcases fin_cases_head i₁ with hi₁' | hi₁' | hi₁' | hi₁'
        · exact k3Prefix_append_diff_mem_mapAffine w02 hw02 (walk1_lt3 (by simp) (by simp) _) h₁₂
            hi₂3 one_ne_zero (by simp only [w02, Walk.length_cons, Walk.length_nil, zero_add,
              pow_one]) fun y ↦ by rw [heval02 y, hy_eq y (by omega) hi₁', one_mul]
        · exact k3Prefix_append_diff_mem_mapAffine w12 hw12 (walk1_lt3 (by simp) (by simp) _) h₁₂
            hi₂3 one_ne_zero (by simp only [w12, Walk.length_cons, Walk.length_nil, zero_add,
              pow_one]) fun y ↦ by rw [heval12 y, hy_eq y (by omega) hi₁', one_mul]
        · exact k3Prefix_append_diff_mem_mapAffine w012 hw012
            (walk2_lt3 (by simp) (by simp) (by simp) _ _) h₁₂ hi₂3 (c := -1) (by norm_num)
            (by simp only [w012, Walk.length_cons, Walk.length_nil, zero_add, Nat.reduceAdd,
              neg_one_sq]; norm_num)
            fun y ↦ by rw [heval012 y, hy_eq y (by omega) hi₁', neg_one_mul]
        · refine mem_mapAffine_of_path (tailWalkBetween t (by omega) h₁₂.le)
            (tailWalkBetween_isPath _ _) (walk_not_nil_of_ne _ h₁₂.ne)
            (mappedHyp_sTailDiff _ _ _ h₁₂ fun y ↦ ?_)
          rw [tail_path_altEdgeSum_up y _ (tailWalkBetween_isPath _ _)
            (tailWalkBetween_support_ge _ _) h₁₂.le]
          simp [tailVal, hi₁', i₁.isLt, hi₂3, i₂.isLt, Fin.eta i₁ i₁.isLt, Fin.eta i₂ i₂.isLt,
            pow_ne_zero (i₁.1 + 2) (by norm_num : (-1 : ℝ) ≠ 0), sub_eq_zero]
    · refine mem_mapAffine_of_path (w102.append (tailWalkTo t i hi)) (k3_append_tailWalkTo_isPath
        w102 hw102 (walk2_lt3 (by simp) (by simp) (by simp) (k3Adj01 t).symm (k3Adj02 t)) i hi)
        walk_cons_not_nil (mappedHyp_sTailMix _ _ _ hi fun y ↦ ?_)
      simp only [Walk.edgeSeq_append, k3AltSum_append, Walk.length_edgeSeq,
        tailWalkTo_altEdgeSum y i hi, heval102 y, w102, Walk.length_cons, Walk.length_nil,
        zero_add, Nat.reduceAdd, neg_one_sq, one_mul]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · refine mem_mapAffine_of_path w102 hw102 walk_cons_not_nil
        (mappedHyp_sTailTri _ _ _ fun y ↦ ?_)
      rw [heval102 y]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- The matching arrangement of `k3TailGraph t` (under `k3TailEdgeIdx t`) has the same
characteristic polynomial as `sTailArrangement t`. -/
theorem charPolySet_matchingArrangement_k3Tail_eq_sTail (t : ℕ) :
    charPolySet (matchingArrangement (k3TailGraph t) (k3TailEdgeIdx t)) =
      charPolySet (sTailArrangement t) := by
  rw [← mapAffine_k3TailCoordEquiv_matchingArrangement t, charPolySet_mapAffine]

end CyclesAndMatchingSequences

/-! ### 4. Finite-Field Counting and Characteristic Polynomial of `K₃` with Tail -/

section FiniteFieldCountingAndProp2

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private lemma card_five_of_ne {α : Type*} [DecidableEq α] {a b c d e : α} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : ({a, b, c, d, e} : Finset α).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    card_four_of_ne hbc hbd hbe hcd hce hde]

private lemma card_univ_sdiff_zmod {p m : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : S.card = m) : (Finset.univ \ S).card = p - m := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hS]

private lemma natCast_ne_zero_zmod {p m : ℕ} [Fact p.Prime] (hm0 : 0 < m) (hmp : m < p) :
    (m : ZMod p) ≠ 0 :=
  Ne.symm fun h ↦ Nat.not_dvd_of_pos_of_lt hm0 hmp ((ZMod.natCast_eq_zero_iff m p).mp h.symm)

private def zmodHalf {p : ℕ} (k : ZMod p) : ZMod p := (2 : ZMod p)⁻¹ * k
private lemma two_mul_zmodHalf {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (k : ZMod p) :
    2 * zmodHalf k = k := by dsimp [zmodHalf]; rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
private lemma zmodHalf_eq_iff {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (a b : ZMod p) :
    a = zmodHalf b ↔ 2 * a = b :=
  ⟨fun h ↦ by rw [h, two_mul_zmodHalf h2],
    fun h ↦ by rw [← h, zmodHalf, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]⟩

private abbrev ValidHead {p : ℕ} (k₀ k₁ k₂ : ZMod p) : Prop :=
  k₀ ≠ 0 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₀ ∧ k₂ ≠ k₁ ∧ k₀ - k₁ + k₂ ≠ 0

private def forbidSet {p : ℕ} (k₀ k₁ k₂ : ZMod p) : Finset (ZMod p) :=
  {0, k₀, k₁, k₂, k₂ + k₀ - k₁}
private lemma forbidSet_eq_four_of_dup3 {p : ℕ} (k₀ a b : ZMod p) (h : b + k₀ - a = a) :
    forbidSet k₀ a b = {0, k₀, a, b} := by
  ext z; simp [forbidSet, h]; tauto
private lemma forbidSet_card_four_k0 {p : ℕ} [Fact p.Prime] {k₀ k₁ : ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (hk₀ : k₀ ≠ 0) (hk₁0 : k₁ ≠ 0) (hk₁k : k₁ ≠ k₀)
    (hk₁2k : k₁ ≠ 2 * k₀) : (forbidSet k₀ k₁ k₀).card = 4 := by
  rw [show forbidSet k₀ k₁ k₀ = {0, k₀, k₁, 2 * k₀ - k₁} by
    ext z; simp [forbidSet, show k₀ + k₀ - k₁ = 2 * k₀ - k₁ by ring]; tauto]
  exact card_four_of_ne hk₀.symm hk₁0.symm (fun h ↦ hk₁2k (by linear_combination h))
    hk₁k.symm (fun h ↦ hk₁k (by linear_combination h))
    (fun h ↦ hk₁k (mul_left_cancel₀ h2 (by linear_combination h)))
private lemma forbidSet_card_five {p : ℕ} {k₀ k₁ k₂ : ZMod p}
    (hk₀ : k₀ ≠ 0) (hk₁0 : k₁ ≠ 0) (hk₁k : k₁ ≠ k₀) (hk₂0 : k₂ ≠ 0) (hk₂1 : k₂ ≠ k₁)
    (hk₂k : k₂ ≠ k₀) (hk₂sub : k₂ ≠ k₁ - k₀) (hk₂lin : k₂ ≠ 2 * k₁ - k₀) :
    (forbidSet k₀ k₁ k₂).card = 5 :=
  card_five_of_ne hk₀.symm hk₁0.symm hk₂0.symm (fun h ↦ hk₂sub (by linear_combination -h))
    hk₁k.symm hk₂k.symm (fun h ↦ hk₂1 (by linear_combination -h)) hk₂1.symm
    (fun h ↦ hk₂lin (by linear_combination -h)) (fun h ↦ hk₁k (by linear_combination h))

private noncomputable def pairSet (p : ℕ) [NeZero p] (k₀ : ZMod p) : Finset (ZMod p × ZMod p) := by
  classical exact Finset.univ.filter fun x ↦ ValidHead k₀ x.1 x.2
private lemma mem_pairSet_iff {p : ℕ} [NeZero p] {k₀ k₁ k₂ : ZMod p} :
    (k₁, k₂) ∈ pairSet p k₀ ↔ ValidHead k₀ k₁ k₂ := by classical simp [pairSet]

private lemma mem_sdiff3 {α : Type*} [DecidableEq α] [Fintype α] {a b c x : α} :
    x ∈ (Finset.univ \ {a, b, c} : Finset α) ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or]

private lemma mem_sdiff_forbidSet {p : ℕ} [NeZero p] {k₀ k₁ k₂ x : ZMod p} :
    x ∈ (Finset.univ \ forbidSet k₀ k₁ k₂) ↔
      x ≠ 0 ∧ x ≠ k₀ ∧ x ≠ k₁ ∧ x ≠ k₂ ∧ x ≠ k₀ - k₁ + k₂ := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, forbidSet, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun he ↦ h.2.2.2.2 (he.trans (by ring))⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun he ↦ h.2.2.2.2 (he.trans (by ring))⟩⟩

private noncomputable def fProd4 (p t : ℕ) : ℤ := ∏ j ∈ Finset.Icc 4 (t + 3), ((p : ℤ) - j)
private noncomputable def fProd5 (p t : ℕ) : ℤ := ∏ j ∈ Finset.Icc 5 (t + 4), ((p : ℤ) - j)

private lemma descFactorial_sub_eq_prod {p t N : ℕ} (hN : 1 ≤ N) (h : t + N ≤ p) :
    (((p - N).descFactorial t : ℕ) : ℤ) = ∏ j ∈ Finset.Icc N (t + N - 1), ((p : ℤ) - j) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_bij (fun i _ ↦ i + N)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ _ ↦ by omega) (fun j hj ↦ ⟨j - N, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
    fun i hi ↦ by have := Finset.mem_range.mp hi; rw [Nat.sub_sub, add_comm N i,
      Nat.cast_sub (by omega : i + N ≤ p), Nat.cast_add]

private lemma mul_fProd5_eq_fProd4_mul (p t : ℕ) :
    ((p : ℤ) - 4) * fProd5 p t = fProd4 p t * ((p : ℤ) - ((t + 4 : ℕ) : ℤ)) := by
  have hs1 : Finset.Icc 4 (t + 4) = insert 4 (Finset.Icc 5 (t + 4)) := by ext j; simp; omega
  have hs2 : Finset.Icc 4 (t + 4) = insert (t + 4) (Finset.Icc 4 (t + 3)) := by ext j; simp; omega
  have hEq := congrArg (fun S : Finset ℕ ↦ ∏ j ∈ S, ((p : ℤ) - j)) (hs1.symm.trans hs2)
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp)] at hEq
  rw [fProd5, fProd4]; norm_num at hEq ⊢; linear_combination hEq

private def k3TailPack {F : Type*} {t : ℕ} (k₀ k₁ k₂ : F) (g : Fin t → F) : Fin (t + 3) → F
  | ⟨0, _⟩ => k₀ | ⟨1, _⟩ => k₁ | ⟨2, _⟩ => k₂ | ⟨k + 3, _⟩ => g ⟨k, by omega⟩
private lemma k3TailPack_zero {F : Type*} {t : ℕ} (k₀ k₁ k₂ : F) (g : Fin t → F)
    {i : Fin (t + 3)} (hi : i.1 = 0) : k3TailPack k₀ k₁ k₂ g i = k₀ := by
  rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; rfl
private lemma k3TailPack_one {F : Type*} {t : ℕ} (k₀ k₁ k₂ : F) (g : Fin t → F)
    {i : Fin (t + 3)} (hi : i.1 = 1) : k3TailPack k₀ k₁ k₂ g i = k₁ := by
  rw [show i = ⟨1, by omega⟩ from Fin.ext hi]; rfl
private lemma k3TailPack_two {F : Type*} {t : ℕ} (k₀ k₁ k₂ : F) (g : Fin t → F)
    {i : Fin (t + 3)} (hi : i.1 = 2) : k3TailPack k₀ k₁ k₂ g i = k₂ := by
  rw [show i = ⟨2, by omega⟩ from Fin.ext hi]; rfl
private lemma k3TailPack_tail {F : Type*} {t : ℕ} (k₀ k₁ k₂ : F) (g : Fin t → F)
    {i : Fin (t + 3)} (hi : 3 ≤ i.1) : k3TailPack k₀ k₁ k₂ g i = g ⟨i.1 - 3, by omega⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, i.1 = k + 3 := ⟨i.1 - 3, by omega⟩
  rcases i with ⟨val, hlt⟩; dsimp at hk hi ⊢; subst hk
  rw [show (⟨(k + 3) - 3, by omega⟩ : Fin t) = ⟨k, by omega⟩ from Fin.ext (by simp)]; rfl

private lemma card_sTail_modComplement_bij (t p : ℕ) [Fact p.Prime] :
    Nat.card ↥(modComplement (ZMod p) (sTailArrangement t)) =
      ∑ k₀ ∈ Finset.univ.erase (0 : ZMod p), ∑ x ∈ pairSet p k₀,
        (p - (forbidSet k₀ x.1 x.2).card).descFactorial t := by
  let T := Σ k₀ : ↥(Finset.univ.erase (0 : ZMod p)), Σ x : ↥(pairSet p k₀.1),
    (Fin t ↪ ↥(Finset.univ \ forbidSet k₀.1 x.1.1 x.1.2))
  let e : ↥(modComplement (ZMod p) (sTailArrangement t)) ≃ T :=
    { toFun := fun y ↦
        have hy := (mem_modComplement_sTailArrangement_iff (ZMod p) t).mp y.2
        ⟨⟨y.1 ⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hy.1 _, Finset.mem_univ _⟩⟩,
          ⟨(y.1 ⟨1, by omega⟩, y.1 ⟨2, by omega⟩), mem_pairSet_iff.mpr ⟨hy.1 _, hy.1 _, hy.1 _,
            hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by simp),
            hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by simp), hy.2.2.2⟩⟩,
          ⟨fun j ↦ ⟨y.1 ⟨j.1 + 3, by omega⟩, mem_sdiff_forbidSet.mpr
            ⟨hy.1 _, hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by simp),
              hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by simp),
              hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by simp),
              hy.2.2.1 ⟨j.1 + 3, by omega⟩ (by simp)⟩⟩,
          fun j₁ j₂ hEq ↦ by_contra fun hne ↦ by
            have hv := congrArg Subtype.val hEq; dsimp only at hv
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            exacts [hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) hv.symm,
              hy.2.1 _ _ (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) hv]⟩⟩
      invFun := fun x ↦ ⟨k3TailPack x.1.1 x.2.1.1.1 x.2.1.1.2 (fun j ↦ (x.2.2 j).1), by
        have hv : ValidHead x.1.1 x.2.1.1.1 x.2.1.1.2 := mem_pairSet_iff.mp x.2.1.2
        have htail (j : Fin t) := mem_sdiff_forbidSet.mp (x.2.2 j).2
        rw [mem_modComplement_sTailArrangement_iff]
        refine ⟨fun i ↦ ?_, fun i₁ i₂ h₁₂ hne ↦ ?_, fun i hi ↦ ?_, hv.2.2.2.2.2⟩
        · rcases fin_cases_head i with h | h | h | h
          exacts [k3TailPack_zero _ _ _ _ h ▸ hv.1, k3TailPack_one _ _ _ _ h ▸ hv.2.1,
            k3TailPack_two _ _ _ _ h ▸ hv.2.2.1, k3TailPack_tail _ _ _ _ h ▸ (htail _).1]
        · have h12v : i₁.1 < i₂.1 := h₁₂
          by_cases hi₂ : i₂.1 < 3
          · rcases (by omega : i₁.1 = 0 ∧ i₂.1 = 1 ∨ i₁.1 = 1 ∧ i₂.1 = 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [k3TailPack_zero _ _ _ _ h1, k3TailPack_one _ _ _ _ h2]; exact hv.2.2.2.1
            · rw [k3TailPack_one _ _ _ _ h1, k3TailPack_two _ _ _ _ h2]; exact hv.2.2.2.2.1
          · rw [k3TailPack_tail _ _ _ _ (by omega : 3 ≤ i₂.1)]
            rcases fin_cases_head i₁ with h1 | h1 | h1 | h1
            exacts [k3TailPack_zero _ _ _ _ h1 ▸ (htail _).2.1,
              k3TailPack_one _ _ _ _ h1 ▸ (htail _).2.2.1,
              k3TailPack_two _ _ _ _ h1 ▸ (htail _).2.2.2.1,
              by rw [k3TailPack_tail _ _ _ _ h1]; exact fun heq ↦
                absurd (x.2.2.injective (Subtype.ext heq)) (Fin.ne_of_val_ne (by dsimp; omega))]
        · rw [k3TailPack_tail _ _ _ _ hi]; exact (htail _).2.2.2.2⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun i ↦ by
        change k3TailPack (y.1 ⟨0, by omega⟩) (y.1 ⟨1, by omega⟩) (y.1 ⟨2, by omega⟩)
          (fun j ↦ y.1 ⟨j.1 + 3, by omega⟩) i = y.1 i
        rcases fin_cases_head i with h | h | h | h
        exacts [(k3TailPack_zero _ _ _ _ h).trans (congrArg y.1 (Fin.ext h.symm)),
          (k3TailPack_one _ _ _ _ h).trans (congrArg y.1 (Fin.ext h.symm)),
          (k3TailPack_two _ _ _ _ h).trans (congrArg y.1 (Fin.ext h.symm)),
          (k3TailPack_tail _ _ _ _ h).trans (congrArg y.1 (Fin.ext (by dsimp; omega)))]
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩, _⟩ ↦
        Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (by ext j; rfl)))) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : ZMod p))]
  exact Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_coe_sort (pairSet p k₀)
    (fun x ↦ (p - (forbidSet k₀ x.1 x.2).card).descFactorial t)

private lemma inner_sum_erase_one {t p : ℕ} (hp : max 5 (t + 5) ≤ p)
    (k₀ k₁ : ZMod p) (A : Finset (ZMod p)) (hA : A.card = p - 3) {s : ZMod p} (hs : s ∈ A)
    (hs4 : (forbidSet k₀ k₁ s).card = 4) (hrest : ∀ k₂ ∈ A.erase s, (forbidSet k₀ k₁ k₂).card = 5) :
    (∑ k₂ ∈ A, (((p - (forbidSet k₀ k₁ k₂).card).descFactorial t : ℕ) : ℤ)) =
      fProd4 p t + ((p : ℤ) - 4) * fProd5 p t := by
  rw [← Finset.add_sum_erase A _ hs, hs4, descFactorial_sub_eq_prod (by omega) (by omega),
    Finset.sum_congr rfl fun k₂ hk₂ ↦ by
      rw [hrest k₂ hk₂, descFactorial_sub_eq_prod (by omega) (by omega)],
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hs, hA,
    show p - 3 - 1 = p - 4 by omega, Nat.cast_sub (by omega), fProd4, fProd5]; norm_num

private lemma inner_sum_erase_two {t p : ℕ} (hp : max 5 (t + 5) ≤ p)
    (k₀ k₁ : ZMod p) (A : Finset (ZMod p)) (hA : A.card = p - 3) {s₁ s₂ : ZMod p} (hs₁ : s₁ ∈ A)
    (hs₂ : s₂ ∈ A) (hne : s₁ ≠ s₂) (hs1 : (forbidSet k₀ k₁ s₁).card = 4)
    (hs2 : (forbidSet k₀ k₁ s₂).card = 4)
    (hrest : ∀ k₂ ∈ (A.erase s₁).erase s₂, (forbidSet k₀ k₁ k₂).card = 5) :
    (∑ k₂ ∈ A, (((p - (forbidSet k₀ k₁ k₂).card).descFactorial t : ℕ) : ℤ)) =
      2 * fProd4 p t + ((p : ℤ) - 5) * fProd5 p t := by
  have hs₂' : s₂ ∈ A.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩
  rw [← Finset.add_sum_erase A _ hs₁, ← Finset.add_sum_erase (A.erase s₁) _ hs₂', hs1, hs2,
    descFactorial_sub_eq_prod (by omega) (by omega), Finset.sum_congr rfl fun k₂ hk₂ ↦ by
      rw [hrest k₂ hk₂, descFactorial_sub_eq_prod (by omega) (by omega)],
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hs₂', Finset.card_erase_of_mem hs₁,
    hA, show p - 3 - 1 - 1 = p - 5 by omega, Nat.cast_sub (by omega), fProd4, fProd5]
  norm_num; ring

private lemma pairSet_sum_for_k0 (t p : ℕ) [Fact p.Prime] (hp : max 5 (t + 5) ≤ p)
    {k₀ : ZMod p} (hk₀ : k₀ ≠ 0) :
    (∑ x ∈ pairSet p k₀, (((p - (forbidSet k₀ x.1 x.2).card).descFactorial t : ℕ) : ℤ)) =
      ((p : ℤ) - 3) * ((p : ℤ) - ((t + 2 : ℕ) : ℤ)) * fProd4 p t := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_zmod (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_zmod (m := 3) (by omega) (by omega)
  have h2k0 := mul_ne_zero h2 hk₀; have h3k0 := mul_ne_zero h3 hk₀
  have hk_2k : k₀ ≠ 2 * k₀ := fun h ↦ hk₀ (by linear_combination -h)
  have hk_3k : k₀ ≠ 3 * k₀ := fun h ↦ h2k0 (by linear_combination -h)
  have h2k_3k : 2 * k₀ ≠ 3 * k₀ := fun h ↦ hk₀ (by linear_combination -h)
  have h2z := two_mul_zmodHalf h2 k₀
  have hhk0 : zmodHalf k₀ ≠ 0 := fun h ↦ hk₀ (by rw [← h2z, h, mul_zero])
  have hhkk : zmodHalf k₀ ≠ k₀ := fun h ↦ hk₀ (by linear_combination h2z - congrArg (2 * ·) h)
  have hhk2k : zmodHalf k₀ ≠ 2 * k₀ := fun h ↦ h3k0 (by linear_combination h2z - congrArg (2 * ·) h)
  have hhsubk : zmodHalf k₀ - k₀ ≠ k₀ := fun h ↦ hhk2k (by linear_combination h)
  let B : Finset (ZMod p) := Finset.univ \ {0, k₀}
  let A : ZMod p → Finset (ZMod p) := fun k₁ ↦ Finset.univ \ {0, k₁, k₁ - k₀}
  have hpart : pairSet p k₀ = B.biUnion fun k₁ ↦ (A k₁).image (fun k₂ ↦ (k₁, k₂)) := by
    ext ⟨k₁, k₂⟩; rw [mem_pairSet_iff]
    simp only [B, A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or, Prod.mk.injEq]
    exact ⟨fun ⟨_, h1, h2, h3, h4, h5⟩ ↦
        ⟨k₁, ⟨h1, h3⟩, k₂, ⟨h2, h4, fun h ↦ h5 (by rw [h]; ring)⟩, rfl, rfl⟩,
      fun ⟨_, ⟨ha0, hak⟩, _, ⟨hb0, hba, hbsub⟩, rfl, rfl⟩ ↦
        ⟨hk₀, ha0, hb0, hak, hba, fun h ↦ hbsub (by linear_combination h)⟩⟩
  have hdisj : (B : Set (ZMod p)).PairwiseDisjoint (fun k₁ ↦ (A k₁).image (fun k₂ ↦ (k₁, k₂))) :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun x ha hb ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hb
      exact hab (Prod.mk.inj heq).1.symm
  rw [hpart, Finset.sum_biUnion hdisj,
    Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_image fun {_} _ {_} _ h ↦ (Prod.mk.inj h).2]
  have hinner : ∀ k₁ ∈ B,
      (∑ k₂ ∈ A k₁, (((p - (forbidSet k₀ k₁ k₂).card).descFactorial t : ℕ) : ℤ)) =
        if k₁ = 2 * k₀ ∨ k₁ = zmodHalf k₀ then fProd4 p t + ((p : ℤ) - 4) * fProd5 p t
        else 2 * fProd4 p t + ((p : ℤ) - 5) * fProd5 p t := by
    intro k₁ hk₁; simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hk₁
    rcases hk₁ with ⟨hk1_0, hk1_k⟩
    have hAcard : (A k₁).card = p - 3 := card_univ_sdiff_zmod <| by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hk1_0, show (0 : ZMod p) ≠ k₁ - k₀ from
        fun h ↦ hk1_k (by linear_combination -h)]),
        Finset.card_pair fun h ↦ hk₀ (by linear_combination h)]
    by_cases hk1_2k : k₁ = 2 * k₀
    · subst hk1_2k; simp only [true_or, ↓reduceIte]
      refine inner_sum_erase_one hp k₀ (2 * k₀) (A (2 * k₀)) hAcard (s := 3 * k₀)
        (mem_sdiff3.mpr ⟨h3k0, h2k_3k.symm, fun h ↦ hk_3k (by linear_combination -h)⟩) ?_ ?_
      · rw [forbidSet_eq_four_of_dup3 k₀ (2 * k₀) (3 * k₀) (by ring)]
        exact card_four_of_ne hk₀.symm h2k0.symm h3k0.symm hk_2k hk_3k h2k_3k
      · rintro k₂ hk₂; simp only [Finset.mem_erase, A, mem_sdiff3] at hk₂
        exact forbidSet_card_five hk₀ h2k0 hk_2k.symm hk₂.2.1 hk₂.2.2.1
          (fun h ↦ hk₂.2.2.2 (by linear_combination h)) hk₂.2.2.2
          (fun h ↦ hk₂.1 (by linear_combination h))
    · by_cases hk1_h : k₁ = zmodHalf k₀
      · subst hk1_h; simp only [or_true, ↓reduceIte]
        refine inner_sum_erase_one hp k₀ (zmodHalf k₀) (A (zmodHalf k₀)) hAcard (s := k₀)
          (mem_sdiff3.mpr ⟨hk₀, hhkk.symm, hhsubk.symm⟩)
          (forbidSet_card_four_k0 h2 hk₀ hhk0 hhkk hhk2k) fun k₂ hk₂ ↦ by
            simp only [Finset.mem_erase, A, mem_sdiff3] at hk₂
            exact forbidSet_card_five hk₀ hhk0 hhkk hk₂.2.1 hk₂.2.2.1 hk₂.1 hk₂.2.2.2
              (fun h ↦ hk₂.2.1 (by linear_combination h + h2z))
      · simp only [hk1_2k, hk1_h, or_self, ↓reduceIte]
        refine inner_sum_erase_two hp k₀ k₁ (A k₁) hAcard (s₁ := k₀) (s₂ := 2 * k₁ - k₀)
          (mem_sdiff3.mpr ⟨hk₀, Ne.symm hk1_k, fun h ↦ hk1_2k (by linear_combination -h)⟩)
          (mem_sdiff3.mpr ⟨fun h ↦ hk1_h ((zmodHalf_eq_iff h2 _ _).mpr (by linear_combination h)),
            fun h ↦ hk1_k (by linear_combination h), fun h ↦ hk1_0 (by linear_combination h)⟩)
          (fun h ↦ hk1_k (mul_left_cancel₀ h2 (by linear_combination -h)))
          (forbidSet_card_four_k0 h2 hk₀ hk1_0 hk1_k hk1_2k) ?_ fun k₂ hk₂ ↦ by
            simp only [Finset.mem_erase, A, mem_sdiff3] at hk₂
            exact forbidSet_card_five hk₀ hk1_0 hk1_k hk₂.2.2.1 hk₂.2.2.2.1 hk₂.2.1
              hk₂.2.2.2.2 hk₂.1
        · rw [forbidSet_eq_four_of_dup3 k₀ k₁ (2 * k₁ - k₀) (by ring)]
          exact card_four_of_ne hk₀.symm (Ne.symm hk1_0)
            (fun h ↦ hk1_h ((zmodHalf_eq_iff h2 _ _).mpr (by linear_combination -h)))
            (Ne.symm hk1_k) (fun h ↦ hk1_k (mul_left_cancel₀ h2 (by linear_combination -h)))
            (fun h ↦ hk1_k (by linear_combination -h))
  rw [Finset.sum_congr rfl hinner]
  have h2k_in : 2 * k₀ ∈ B := by simp [B, h2k0, hk_2k.symm]
  have hh_in : zmodHalf k₀ ∈ B.erase (2 * k₀) := by simp [B, hhk2k, hhk0, hhkk]
  have hBcard : B.card = p - 2 := card_univ_sdiff_zmod (Finset.card_pair hk₀.symm)
  rw [← Finset.add_sum_erase B _ h2k_in, ← Finset.add_sum_erase (B.erase (2 * k₀)) _ hh_in,
    ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl rfl)).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr rfl)).elim),
    Finset.sum_congr rfl (fun k₁ hk₁ ↦ ite_eq_right_iff.mpr fun h ↦ by
      simp only [Finset.mem_erase] at hk₁; rcases h with rfl | rfl <;> tauto),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hh_in,
    Finset.card_erase_of_mem h2k_in, hBcard, show p - 2 - 1 - 1 = p - 4 by omega,
    Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hmul := mul_fProd5_eq_fProd4_mul p t; push_cast at hmul ⊢
  linear_combination ((p : ℤ) - 3) * hmul

/-- Finite-field complement count of `sTailArrangement t` over `ZMod p` for prime
`p ≥ max 5 (t + 5)` (`bolotnikov_irmatov.tex:482-564`). -/
theorem natCard_modComplement_sTailArrangement (t p : ℕ) [Fact p.Prime] (hp : max 5 (t + 5) ≤ p) :
    (Nat.card ↥(modComplement (ZMod p) (sTailArrangement t)) : ℤ) =
      ((p : ℤ) - 1) * ((p : ℤ) - 3) * ((p : ℤ) - ((t + 2 : ℕ) : ℤ)) *
        ∏ j ∈ Finset.Icc 4 (t + 3), ((p : ℤ) - j) := by
  rw [card_sTail_modComplement_bij t p, Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  rw [Finset.sum_congr rfl fun k₀ hk₀ ↦ pairSet_sum_for_k0 t p hp (Finset.mem_erase.mp hk₀).1,
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, Nat.cast_sub (by omega), fProd4]; norm_num; ring

/-- Characteristic polynomial of the matching arrangement of `k3TailGraph t` (`n = t + 3` edges)
for arbitrary tail length `t : ℕ` and arbitrary edge indexing (`bolotnikov_irmatov.tex:389-394`). -/
theorem charPolySet_matchingArrangement_k3TailGraph (t : ℕ)
    (edgeIdx : (k3TailGraph t).edgeSet ≃ Fin (t + 3)) :
    charPolySet (matchingArrangement (k3TailGraph t) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 3) *
        (Polynomial.X - Polynomial.C ((t + 2 : ℕ) : ℤ)) *
        ∏ j ∈ Finset.Icc 4 (t + 3), (Polynomial.X - Polynomial.C (j : ℤ)) := by
  rw [charPolySet_matchingArrangement_congr (k3TailGraph t) edgeIdx (k3TailEdgeIdx t),
    charPolySet_matchingArrangement_k3Tail_eq_sTail]
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_sTailArrangement t)
    (N₀ := max 5 (t + 5)) fun p _ hp ↦ ?_
  rw [natCard_modComplement_sTailArrangement t p hp]; simp [Polynomial.eval_prod]

/-- Exact displayed factorization from Proposition 2 (`bolotnikov_irmatov.tex:392-393`) for
`2 ≤ t` (`n = t + 3 ≥ 5`):
`(x - 1)(x - 3)(x - 4)...(x - (n - 2))(x - (n - 1))^2 (x - n)`. -/
theorem charPolySet_matchingArrangement_k3TailGraph_of_two_le {t : ℕ} (ht : 2 ≤ t)
    (edgeIdx : (k3TailGraph t).edgeSet ≃ Fin (t + 3)) :
    charPolySet (matchingArrangement (k3TailGraph t) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 3) *
        (∏ j ∈ Finset.Icc 4 (t + 1), (Polynomial.X - Polynomial.C (j : ℤ))) *
        (Polynomial.X - Polynomial.C ((t + 2 : ℕ) : ℤ)) ^ 2 *
        (Polynomial.X - Polynomial.C ((t + 3 : ℕ) : ℤ)) := by
  have hs1 : Finset.Icc 4 (t + 3) = insert (t + 3) (Finset.Icc 4 (t + 2)) := by ext j; simp; omega
  have hs2 : Finset.Icc 4 (t + 2) = insert (t + 2) (Finset.Icc 4 (t + 1)) := by ext j; simp; omega
  rw [charPolySet_matchingArrangement_k3TailGraph t edgeIdx, hs1,
    Finset.prod_insert (by simp), hs2, Finset.prod_insert (by simp)]; ring

/-- Specialization of `charPolySet_matchingArrangement_k3TailGraph` at `t = 0` (`K₃` triangle):
`χ_{MA(K₃)}(x) = (x - 1)(x - 2)(x - 3)`. -/
theorem charPolySet_matchingArrangement_k3TailGraph_zero
    (edgeIdx : (k3TailGraph 0).edgeSet ≃ Fin 3) :
    charPolySet (matchingArrangement (k3TailGraph 0) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) := by
  rw [charPolySet_matchingArrangement_k3TailGraph 0 edgeIdx]; simp; ring

/-- Specialization of `charPolySet_matchingArrangement_k3TailGraph` at `t = 1` (`K₃` with 1-edge
tail): `χ_{MA(G)}(x) = (x - 1)(x - 3)^2(x - 4)`. -/
theorem charPolySet_matchingArrangement_k3TailGraph_one
    (edgeIdx : (k3TailGraph 1).edgeSet ≃ Fin 4) :
    charPolySet (matchingArrangement (k3TailGraph 1) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 3) ^ 2 * (Polynomial.X - 4) := by
  rw [charPolySet_matchingArrangement_k3TailGraph 1 edgeIdx]; simp only [Nat.reduceAdd,
    Finset.Icc_self, Finset.prod_singleton, Nat.cast_ofNat, eq_intCast, Int.cast_ofNat]; ring

end FiniteFieldCountingAndProp2

end Papers.arxiv_2411_19351
