module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2405_20159.SlopeCoords

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean Preprocessing Bound and Complexity of Discrepancy Algorithms (Proposition 5.5)

This module formalizes the logarithmic Euclidean $\mathrm{SL}(2, \mathbb{Z})$ preprocessing bound,
slope-grouped execution `slopeFastAlg1Discrepancy` on `SlopeCoords`, explicit operation-count and
space-count models mirroring `slopeAlg2Table`, `slopeAlg3Run`, `slopeFastAlg1Discrepancy`, and
`slopeToMTCoords`, and Proposition 5.5 of Siki Wang and Helen Wong, *Fast Algorithm for
Multiplication on the Skein Algebra of One-hole Torus* (`arXiv:2405.20159v2`).

## Main declarations

* `Papers.arxiv_2405_20159.fastEuclidSL2WithSteps`, `Papers.arxiv_2405_20159.fastEuclidSL2`,
  `Papers.arxiv_2405_20159.fastEuclidSL2Steps`, `Papers.arxiv_2405_20159.fastEuclidSL2_apply`,
  `Papers.arxiv_2405_20159.fastEuclidSL2Steps_le`, `Papers.arxiv_2405_20159.fastPreprocessSL2`,
  `Papers.arxiv_2405_20159.fastPreprocessSL2_spec`,
  `Papers.arxiv_2405_20159.slopeFastAlg1Discrepancy`,
  `Papers.arxiv_2405_20159.evalSlope_slopeFastAlg1Discrepancy`,
  `Papers.arxiv_2405_20159.fastAlg1Discrepancy`,
  `Papers.arxiv_2405_20159.fastAlg1Discrepancy_correct`:
  positive-quadrant Euclidean $\mathrm{SL}(2, \mathbb{Z})$ reduction in
  $\le 2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ steps and slope-grouped Algorithm 1
  execution.
* `Papers.arxiv_2405_20159.alg2StepOps`, `Papers.arxiv_2405_20159.alg2TableOps`,
  `Papers.arxiv_2405_20159.alg2TableSpace`, `Papers.arxiv_2405_20159.alg3LoopOps`,
  `Papers.arxiv_2405_20159.alg3LoopSpace`, `Papers.arxiv_2405_20159.alg1Ops`,
  `Papers.arxiv_2405_20159.alg1Space`:
  exact slope-term operation and space counters for `slopeAlg2Table`, `slopeAlg3Run`, and
  `fastAlg1Discrepancy` (including every lookup, `slopeOpp`, `slopeSL2`, and `slopeToMTCoords`
  pass).
* `Papers.arxiv_2405_20159.alg2StepOps_le`, `Papers.arxiv_2405_20159.alg2TableOps_le`,
  `Papers.arxiv_2405_20159.alg2TableSpace_le`, `Papers.arxiv_2405_20159.alg3LoopOps_le`,
  `Papers.arxiv_2405_20159.alg3LoopSpace_le`,
  `Papers.arxiv_2405_20159.proposition_complexity`,
  `Papers.arxiv_2405_20159.proposition_complexity_pos`:
  explicit polynomial bounds and Proposition 5.5 ($O(|ps - rq|^6)$ time and space).
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-! ### 1. Positive-Quadrant Logarithmic Euclidean $\mathrm{SL}(2, \mathbb{Z})$ Preprocessing -/

/-- Positive-quadrant Euclidean reduction in $\mathrm{SL}(2, \mathbb{Z})$ mapping
$((a : \mathbb{Z}), (b : \mathbb{Z})) \mapsto (0, \gcd(a, b))$ using alternating positive remainder
twists $T'^{-\lfloor b / a \rfloor}$ and $T^{-\lfloor a / b \rfloor}$. -/
def posEuclidSL2WithSteps (a b : ℕ) : SL(2, ℤ) × ℕ :=
  if ha : a = 0 then
    (1, 0)
  else if hb : b = 0 then
    (ModularGroup.S, 1)
  else if a ≤ b then
    let q : ℕ := b / a
    let recRes := posEuclidSL2WithSteps a (b % a)
    (recRes.1 * TauCeti.ModularGroup.tPrime ^ (-(q : ℤ)), recRes.2 + 1)
  else
    let q : ℕ := a / b
    let recRes := posEuclidSL2WithSteps (a % b) b
    (recRes.1 * ModularGroup.T ^ (-(q : ℤ)), recRes.2 + 1)
termination_by a + b
decreasing_by
  · have := Nat.mod_lt b (Nat.pos_of_ne_zero ha); omega
  · have := Nat.mod_lt a (Nat.pos_of_ne_zero hb); omega

/-- Fast constructive Euclidean algorithm in $\mathrm{SL}(2, \mathbb{Z})$ mapping $(r, s)$ to
$(0, \gcd(r, s))$ in $\le 2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ steps. -/
def fastEuclidSL2WithSteps (r s : ℤ) : SL(2, ℤ) × ℕ :=
  if 0 ≤ r ∧ 0 ≤ s then
    posEuclidSL2WithSteps r.natAbs s.natAbs
  else if r ≤ 0 ∧ s ≤ 0 then
    let res := posEuclidSL2WithSteps r.natAbs s.natAbs
    (res.1 * (-1), res.2 + 1)
  else if 0 ≤ r then
    let res := posEuclidSL2WithSteps s.natAbs r.natAbs
    (res.1 * ModularGroup.S, res.2 + 1)
  else
    let res := posEuclidSL2WithSteps s.natAbs r.natAbs
    (res.1 * ModularGroup.S⁻¹, res.2 + 1)

/-- The $\mathrm{SL}(2, \mathbb{Z})$ matrix computed by `fastEuclidSL2WithSteps r s`. -/
def fastEuclidSL2 (r s : ℤ) : SL(2, ℤ) :=
  (fastEuclidSL2WithSteps r s).1

/-- The number of elementary division/sign steps in `fastEuclidSL2WithSteps r s`. -/
def fastEuclidSL2Steps (r s : ℤ) : ℕ :=
  (fastEuclidSL2WithSteps r s).2

private def actVecFast (γ : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v.1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v.2,
   (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v.1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v.2)

private lemma actVecFast_mul (γ₁ γ₂ : SL(2, ℤ)) (v : ℤ × ℤ) :
    actVecFast (γ₁ * γ₂) v = actVecFast γ₁ (actVecFast γ₂ v) := by
  simp only [actVecFast, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> dsimp <;> ring

private lemma actVecFast_one (v : ℤ × ℤ) : actVecFast 1 v = v := by
  simp [actVecFast]

private lemma actVecFast_neg (γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    actVecFast (-γ) v = (-(actVecFast γ v).1, -(actVecFast γ v).2) := by
  simp only [actVecFast, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  ext <;> dsimp <;> ring

private lemma coe_S_inv_fast :
    ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
  have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
    apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hSinv, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_S]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma coe_tPrime_zpow_fast (n : ℤ) :
    ((TauCeti.ModularGroup.tPrime ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; n, 1] := by
  have hconj : (TauCeti.ModularGroup.tPrime : SL(2, ℤ)) =
      MulAut.conj ModularGroup.S ModularGroup.T⁻¹ := by
    apply Subtype.ext
    simp only [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
      ModularGroup.coe_T_inv, coe_S_inv_fast, TauCeti.ModularGroup.coe_tPrime]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hconj, ← map_zpow, MulAut.conj_apply, inv_zpow']
  simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, coe_S_inv_fast,
    ModularGroup.coe_T_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma posEuclidSL2_apply (a b : ℕ) :
    actVecFast (posEuclidSL2WithSteps a b).1 ((a : ℤ), (b : ℤ)) =
      (0, ((Nat.gcd a b : ℕ) : ℤ)) := by
  have hmain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      actVecFast (posEuclidSL2WithSteps a b).1 ((a : ℤ), (b : ℤ)) =
        (0, ((Nat.gcd a b : ℕ) : ℤ)) := by
    intro s; induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b hs; rw [posEuclidSL2WithSteps]
      by_cases ha : a = 0
      · rw [dite_eq_left ha, actVecFast_one]; subst ha; simp
      · rw [dite_eq_right ha]
        by_cases hb : b = 0
        · rw [dite_eq_left hb]; subst hb; simp [actVecFast, ModularGroup.coe_S]
        · rw [dite_eq_right hb]
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab]; dsimp only; rw [actVecFast_mul]
            have ht : actVecFast (TauCeti.ModularGroup.tPrime ^ (-((b / a : ℕ) : ℤ)))
                ((a : ℤ), (b : ℤ)) = ((a : ℤ), ((b % a : ℕ) : ℤ)) := by
              simp only [actVecFast, coe_tPrime_zpow_fast, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
              refine Prod.ext rfl ?_
              have hdivZ : (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) = (b : ℤ) := by
                exact_mod_cast Nat.div_add_mod b a
              linarith
            have hlt : a + b % a < s := by have := Nat.mod_lt b (Nat.pos_of_ne_zero ha); omega
            rw [ht, ih (a + b % a) hlt a (b % a) rfl, Nat.gcd_comm a (b % a), ← Nat.gcd_rec a b]
          · rw [ite_eq_right hab]; dsimp only; rw [actVecFast_mul]
            have ht : actVecFast (ModularGroup.T ^ (-((a / b : ℕ) : ℤ)))
                ((a : ℤ), (b : ℤ)) = (((a % b : ℕ) : ℤ), (b : ℤ)) := by
              simp only [actVecFast, ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add]
              refine Prod.ext ?_ rfl
              have hdivZ : (b : ℤ) * ((a / b : ℕ) : ℤ) + ((a % b : ℕ) : ℤ) = (a : ℤ) := by
                exact_mod_cast Nat.div_add_mod a b
              linarith
            have hlt : a % b + b < s := by have := Nat.mod_lt a (Nat.pos_of_ne_zero hb); omega
            rw [ht, ih (a % b + b) hlt (a % b) b rfl, ← Nat.gcd_rec b a, Nat.gcd_comm b a]
  exact hmain (a + b) a b rfl

/-- Correctness of `fastEuclidSL2`: maps `(r, s)` to `(0, Int.gcd r s)`. -/
theorem fastEuclidSL2_apply (r s : ℤ) :
    ((fastEuclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r +
      ((fastEuclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s = 0 ∧
    ((fastEuclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      ((fastEuclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s = (Int.gcd r s : ℤ) := by
  suffices h : actVecFast (fastEuclidSL2 r s) (r, s) = (0, (Int.gcd r s : ℤ)) by
    exact ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
  rw [fastEuclidSL2, fastEuclidSL2WithSteps, Int.gcd]
  by_cases h1 : 0 ≤ r ∧ 0 ≤ s
  · rw [ite_eq_left h1]
    simpa [Int.natAbs_of_nonneg h1.1, Int.natAbs_of_nonneg h1.2] using
      posEuclidSL2_apply r.natAbs s.natAbs
  · rw [ite_eq_right h1]
    by_cases h2 : r ≤ 0 ∧ s ≤ 0
    · rw [ite_eq_left h2]; dsimp only; rw [actVecFast_mul, actVecFast_neg, actVecFast_one]
      have hr : ((r.natAbs : ℕ) : ℤ) = -r := by omega
      have hs : ((s.natAbs : ℕ) : ℤ) = -s := by omega
      simpa [hr, hs] using posEuclidSL2_apply r.natAbs s.natAbs
    · rw [ite_eq_right h2]
      by_cases h3 : 0 ≤ r
      · rw [ite_eq_left h3]; dsimp only; rw [actVecFast_mul]
        have hS : actVecFast ModularGroup.S (r, s) = ((s.natAbs : ℤ), (r.natAbs : ℤ)) := by
          simp only [actVecFast, ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, neg_one_mul, zero_add,
            one_mul, add_zero]
          exact Prod.ext (by omega) (by omega)
        rw [hS, posEuclidSL2_apply, Nat.gcd_comm]
      · rw [ite_eq_right h3]; dsimp only; rw [actVecFast_mul]
        have hSinv : actVecFast ModularGroup.S⁻¹ (r, s) = ((s.natAbs : ℤ), (r.natAbs : ℤ)) := by
          simp only [actVecFast, coe_S_inv_fast, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add,
            neg_one_mul, add_zero]
          exact Prod.ext (by omega) (by omega)
        rw [hSinv, posEuclidSL2_apply, Nat.gcd_comm]

private lemma nat_mod_two_mul_lt {m r₁ : ℕ} (hr₀ : 0 < r₁) (hr₁ : r₁ < m) :
    2 * (m % r₁) < m := by
  by_cases h2 : 2 * r₁ ≤ m
  · have := Nat.mod_lt m hr₀; omega
  · have hdiv : m / r₁ = 1 := le_antisymm
      (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))) (Nat.div_pos (by omega) hr₀)
    have hmod := Nat.div_add_mod m r₁; rw [hdiv, mul_one] at hmod; omega

private lemma posEuclidSL2Steps_le (a b : ℕ) :
    (posEuclidSL2WithSteps a b).2 ≤ 2 * Nat.log 2 (min a b + 1) + 2 := by
  have hmain : ∀ m : ℕ, ∀ a b : ℕ, min a b = m →
      (posEuclidSL2WithSteps a b).2 ≤ 2 * Nat.log 2 (m + 1) + 2 := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b hm
      by_cases hm0 : m = 0
      · subst hm0; rw [posEuclidSL2WithSteps]
        by_cases ha : a = 0
        · rw [dite_eq_left ha]; simp
        · rw [dite_eq_right ha, dite_eq_left (by omega : b = 0)]; simp
      · have ha : a ≠ 0 := by omega
        have hb : b ≠ 0 := by omega
        rw [posEuclidSL2WithSteps, dite_eq_right ha, dite_eq_right hb]
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; dsimp only
          have hm_eq : a = m := by omega
          set r₁ : ℕ := b % a
          have hr₁_lt : r₁ < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
          by_cases hr₁0 : r₁ = 0
          · have h0 : (posEuclidSL2WithSteps a r₁).2 = 1 := by
              rw [hr₁0, posEuclidSL2WithSteps, dite_eq_right ha, dite_eq_left rfl]
            rw [h0]; omega
          · have h1 : (posEuclidSL2WithSteps a r₁).2 =
                (posEuclidSL2WithSteps (a % r₁) r₁).2 + 1 := by
              rw [posEuclidSL2WithSteps, dite_eq_right ha, dite_eq_right hr₁0,
                ite_eq_right (by omega)]
            set r₂ : ℕ := a % r₁
            have hr₂_lt : r₂ < r₁ := Nat.mod_lt a (Nat.pos_of_ne_zero hr₁0)
            have h2r₂ : 2 * r₂ < m := hm_eq ▸ nat_mod_two_mul_lt (Nat.pos_of_ne_zero hr₁0) hr₁_lt
            have ih₂ := ih r₂ (by omega) r₂ r₁ (Nat.min_eq_left (le_of_lt hr₂_lt))
            have hlog : Nat.log 2 (r₂ + 1) + 1 ≤ Nat.log 2 (m + 1) := by
              rw [← Nat.log_mul_base (by omega : 1 < 2) (by omega : r₂ + 1 ≠ 0)]
              exact Nat.log_mono_right (by omega)
            rw [h1]; omega
        · rw [ite_eq_right hab]; dsimp only
          have hm_eq : b = m := by omega
          set r₁ : ℕ := a % b
          have hr₁_lt : r₁ < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
          by_cases hr₁0 : r₁ = 0
          · have h0 : (posEuclidSL2WithSteps r₁ b).2 = 0 := by
              rw [hr₁0, posEuclidSL2WithSteps, dite_eq_left rfl]
            rw [h0]; omega
          · have h1 : (posEuclidSL2WithSteps r₁ b).2 =
                (posEuclidSL2WithSteps r₁ (b % r₁)).2 + 1 := by
              rw [posEuclidSL2WithSteps, dite_eq_right hr₁0, dite_eq_right hb,
                ite_eq_left (le_of_lt hr₁_lt)]
            set r₂ : ℕ := b % r₁
            have hr₂_lt : r₂ < r₁ := Nat.mod_lt b (Nat.pos_of_ne_zero hr₁0)
            have h2r₂ : 2 * r₂ < m := hm_eq ▸ nat_mod_two_mul_lt (Nat.pos_of_ne_zero hr₁0) hr₁_lt
            have ih₂ := ih r₂ (by omega) r₁ r₂ (Nat.min_eq_right (le_of_lt hr₂_lt))
            have hlog : Nat.log 2 (r₂ + 1) + 1 ≤ Nat.log 2 (m + 1) := by
              rw [← Nat.log_mul_base (by omega : 1 < 2) (by omega : r₂ + 1 ≠ 0)]
              exact Nat.log_mono_right (by omega)
            rw [h1]; omega
  exact hmain (min a b) a b rfl

/-- Positive-quadrant Euclidean GCD returning `(Nat.gcd a b, steps)` computed via
`posEuclidSL2WithSteps a b`. -/
def posEuclidGCDWithSteps (a b : ℕ) : ℕ × ℕ :=
  let res := posEuclidSL2WithSteps a b
  (((res.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (a : ℤ) +
    (res.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (b : ℤ)).natAbs, res.2)

/-- Correctness of `posEuclidGCDWithSteps`: first component equals `Nat.gcd a b`. -/
theorem posEuclidGCDWithSteps_fst (a b : ℕ) :
    (posEuclidGCDWithSteps a b).1 = Nat.gcd a b := by
  have h := congr_arg Prod.snd (posEuclidSL2_apply a b)
  change ((posEuclidSL2WithSteps a b).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (a : ℤ) +
    ((posEuclidSL2WithSteps a b).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (b : ℤ) =
    (Nat.gcd a b : ℤ) at h
  rw [posEuclidGCDWithSteps]; dsimp only; rw [h, Int.natAbs_natCast]

/-- Logarithmic step bound for `posEuclidGCDWithSteps`:
`(posEuclidGCDWithSteps a b).2 ≤ 2 * Nat.log 2 (min a b + 1) + 2`. -/
theorem posEuclidGCDWithSteps_snd_le (a b : ℕ) :
    (posEuclidGCDWithSteps a b).2 ≤ 2 * Nat.log 2 (min a b + 1) + 2 :=
  posEuclidSL2Steps_le a b

/-- Logarithmic step bound for Euclidean $\mathrm{SL}(2, \mathbb{Z})$ reduction:
`fastEuclidSL2Steps r s ≤ 2 * Nat.log 2 (min r.natAbs s.natAbs + 1) + 4` for all `r s : ℤ`. -/
theorem fastEuclidSL2Steps_le (r s : ℤ) :
    fastEuclidSL2Steps r s ≤ 2 * Nat.log 2 (min r.natAbs s.natAbs + 1) + 4 := by
  rw [fastEuclidSL2Steps, fastEuclidSL2WithSteps]
  have h1 := posEuclidSL2Steps_le r.natAbs s.natAbs
  have h2 := posEuclidSL2Steps_le s.natAbs r.natAbs
  rw [Nat.min_comm s.natAbs r.natAbs] at h2
  split_ifs
  · omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

/-- Fast $\mathrm{SL}(2, \mathbb{Z})$ preprocessing matrix sending `(r, s)` to `(0, ±s₁)` and
`(p, q)` to `(p₁, q₁)` with `0 ≤ p₁` and `0 ≤ q₁ < p₁` whenever `0 < p₁`, using `fastEuclidSL2`. -/
def fastPreprocessSL2 (p q r s : ℤ) : SL(2, ℤ) :=
  let γ₀ := fastEuclidSL2 r s
  let p₀ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  let γ₁ := if p₀ < 0 then -γ₀ else γ₀
  let p₁ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  let q₁ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
  if 0 < p₁ then TauCeti.ModularGroup.tPrime ^ (-(q₁ / p₁)) * γ₁ else γ₁

/-- Full invariant specification of `fastPreprocessSL2`, matching `preprocessSL2_spec` with
additionally `s₁.natAbs = Int.gcd r s`. -/
theorem fastPreprocessSL2_spec (A : Rˣ) (p q r s : ℤ) :
    let γ := fastPreprocessSL2 p q r s
    let p₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    let q₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    let r₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s
    let s₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    r₁ = 0 ∧ 0 ≤ p₁ ∧ (0 < p₁ → 0 ≤ q₁ ∧ q₁ < p₁) ∧
      s₁.natAbs = Int.gcd r s ∧
      p₁.natAbs * s₁.natAbs = (p * s - r * q).natAbs ∧
      sl2Act (R := R) A γ (discrepancy A p q r s) = discrepancy A p₁ q₁ 0 (s₁.natAbs : ℤ) := by
  dsimp only
  set γ₀ := fastEuclidSL2 r s
  set p₀ := (actVecFast γ₀ (p, q)).1
  set γ₁ : SL(2, ℤ) := if p₀ < 0 then -γ₀ else γ₀
  have hγ₀ : actVecFast γ₀ (r, s) = (0, (Int.gcd r s : ℤ)) :=
    Prod.ext (fastEuclidSL2_apply r s).1 (fastEuclidSL2_apply r s).2
  have hγ₁_p : 0 ≤ (actVecFast γ₁ (p, q)).1 := by
    dsimp only [γ₁]; split_ifs with hp0
    · rw [actVecFast_neg]; omega
    · omega
  have hγ₁_rs : (actVecFast γ₁ (r, s)).1 = 0 ∧ (actVecFast γ₁ (r, s)).2.natAbs = Int.gcd r s := by
    dsimp only [γ₁]; split_ifs
    · rw [actVecFast_neg, hγ₀]; simp
    · rw [hγ₀]; simp
  set p₁' := (actVecFast γ₁ (p, q)).1
  set q₁' := (actVecFast γ₁ (p, q)).2
  set γ : SL(2, ℤ) :=
    if 0 < p₁' then TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁')) * γ₁ else γ₁
  have hγ_def : fastPreprocessSL2 p q r s = γ := rfl
  rw [hγ_def]
  have hact_tPrime : ∀ n : ℤ, ∀ v : ℤ × ℤ,
      actVecFast (TauCeti.ModularGroup.tPrime ^ n) v = (v.1, n * v.1 + v.2) := fun n v ↦ by
    simp [actVecFast, coe_tPrime_zpow_fast]
  have hrs : (actVecFast γ (r, s)).1 = 0 ∧ (actVecFast γ (r, s)).2.natAbs = Int.gcd r s := by
    dsimp only [γ]; split_ifs
    · rw [actVecFast_mul, hact_tPrime, hγ₁_rs.1, mul_zero, zero_add]; exact ⟨rfl, hγ₁_rs.2⟩
    · exact hγ₁_rs
  have hpq : 0 ≤ (actVecFast γ (p, q)).1 ∧
      (0 < (actVecFast γ (p, q)).1 →
        0 ≤ (actVecFast γ (p, q)).2 ∧ (actVecFast γ (p, q)).2 < (actVecFast γ (p, q)).1) := by
    dsimp only [γ]; split_ifs with hp1
    · rw [actVecFast_mul, hact_tPrime]
      have hrem : -(q₁' / p₁') * p₁' + q₁' = q₁' % p₁' := by
        have := Int.mul_ediv_add_emod q₁' p₁'; linarith
      dsimp only; rw [hrem]
      exact ⟨hγ₁_p, fun _ ↦ ⟨Int.emod_nonneg q₁' (ne_of_gt hp1), Int.emod_lt_of_pos q₁' hp1⟩⟩
    · exact ⟨hγ₁_p, fun hpos ↦ absurd hpos hp1⟩
  have hr₁ : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s = 0 := hrs.1
  have hdet_eq : (actVecFast γ (p, q)).1 * (actVecFast γ (r, s)).2 = p * s - r * q := by
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
    dsimp only [actVecFast]
    linear_combination (p * s - r * q) * hdet +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) * hr₁
  have hdet_abs : (actVecFast γ (p, q)).1.natAbs * (actVecFast γ (r, s)).2.natAbs =
      (p * s - r * q).natAbs := by rw [← Int.natAbs_mul, hdet_eq]
  have hsl2 : sl2Act (R := R) A γ (discrepancy A p q r s) =
      discrepancy A (actVecFast γ (p, q)).1 (actVecFast γ (p, q)).2 0
        (((actVecFast γ (r, s)).2.natAbs : ℕ) : ℤ) := by
    dsimp only [actVecFast]; rw [sl2Act_discrepancy, hr₁]
    set s₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    set k : ℕ := s₁.natAbs
    rcases Int.natAbs_eq s₁ with hs_pos | hs_neg
    · rw [hs_pos]
    · have hs_k : s₁ = -(k : ℤ) := hs_neg
      rw [hs_k]; simpa using discrepancy_neg_right (R := R) A _ _ 0 (k : ℤ)
  exact ⟨hr₁, hpq.1, hpq.2, hrs.2, hdet_abs, hsl2⟩

/-- Slope-grouped Algorithm 1 computing $D\binom{p\ r}{q\ s}$ in `SlopeCoords R` using
logarithmic `fastPreprocessSL2` reduction. -/
noncomputable def slopeFastAlg1Discrepancy (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) :
    SlopeCoords R :=
  if (p * s - r * q).natAbs ≤ 1 then 0
  else
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let s₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    if q₁ = 0 ∧ s₁ ≤ 1 then 0
    else
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ : SlopeCoords R :=
        if s₁ = 1 then slopeAlg2Discrepancy A σ p₁ q₂ else slopeAlg3Discrepancy A σ p₁ q₂ s₁
      slopeSL2 γ⁻¹ (if q₂ = q₁ then c₂ else slopeOpp σ c₂)

/-- Discrepancy computation in `MTCoords R` executed via slope-grouped `slopeFastAlg1Discrepancy`
followed by `slopeToMTCoords`. -/
noncomputable def fastAlg1Discrepancy (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) : MTCoords R :=
  slopeToMTCoords (slopeFastAlg1Discrepancy A σ p q r s)

/-- Exact correctness of `slopeFastAlg1Discrepancy`: evaluates to `discrepancy A p q r s` for all
integers `p, q, r, s`. -/
theorem evalSlope_slopeFastAlg1Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q r s : ℤ) :
    evalSlope A (slopeFastAlg1Discrepancy A σ p q r s) = discrepancy A p q r s := by
  rw [slopeFastAlg1Discrepancy]
  by_cases hdet : (p * s - r * q).natAbs ≤ 1
  · rw [ite_eq_left hdet, evalSlope_zero]; exact (discrepancy_eq_zero_of_det_le_one A hdet).symm
  · rw [ite_eq_right hdet]
    have hspec := fastPreprocessSL2_spec (R := R) A p q r s
    dsimp only at hspec ⊢
    rcases hspec with ⟨_, hp₁_nn, hq₁_range, _, hdet_prod, hsl2⟩
    set γ := fastPreprocessSL2 p q r s
    set p₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    set q₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    set s₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    set p₁ : ℕ := p₁Z.natAbs; set q₁ : ℕ := q₁Z.natAbs; set s₁ : ℕ := s₁Z.natAbs
    have hp₁_pos : 0 < p₁ := by
      by_contra h0; rw [show p₁ = 0 by omega, zero_mul] at hdet_prod; omega
    have hs₁_pos : 0 < s₁ := by
      by_contra h0; rw [show s₁ = 0 by omega, mul_zero] at hdet_prod; omega
    obtain ⟨hq₁Z_nn, _⟩ := hq₁_range (by omega : 0 < p₁Z)
    have hp₁_cast : (p₁ : ℤ) = p₁Z := Int.natAbs_of_nonneg hp₁_nn
    have hq₁_cast : (q₁ : ℤ) = q₁Z := Int.natAbs_of_nonneg hq₁Z_nn
    have hpull : ∀ u, sl2Act A γ (discrepancy A p q r s) = u →
        sl2Act A γ⁻¹ u = discrepancy A p q r s := fun u hu ↦ by
      rw [← hu, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
    by_cases hq0s1 : q₁ = 0 ∧ s₁ ≤ 1
    · rw [ite_eq_left hq0s1, evalSlope_zero]
      have hzero : discrepancy (R := R) A p₁Z q₁Z 0 (s₁ : ℤ) = 0 := by
        rw [← hq₁_cast, hq0s1.1, Nat.cast_zero, show s₁ = 1 by omega, Nat.cast_one,
          discrepancy_p_0_0_1]
      simpa using hpull 0 (hsl2.trans hzero)
    · rw [ite_eq_right hq0s1, evalSlope_slopeSL2]
      set q₂ : ℕ := min q₁ (p₁ - q₁)
      set c₂ :=
        if s₁ = 1 then slopeAlg2Discrepancy A σ p₁ q₂ else slopeAlg3Discrepancy A σ p₁ q₂ s₁
      have hc₂ : evalSlope A c₂ = discrepancy A p₁ q₂ 0 s₁ := by
        dsimp only [c₂]; split_ifs with hs1
        · rw [hs1, Nat.cast_one]; exact evalSlope_slopeAlg2Discrepancy hσA p₁ q₂
        · exact evalSlope_slopeAlg3Discrepancy hσA p₁ q₂ s₁
      have hc₁ : evalSlope A (if q₂ = q₁ then c₂ else slopeOpp σ c₂) =
          discrepancy A p₁Z q₁Z 0 (s₁ : ℤ) := by
        split_ifs with hqq
        · rw [hc₂, hqq, hp₁_cast, hq₁_cast]
        · rw [evalSlope_slopeOpp σ hσA, hc₂, opp_discrepancy_s σ hσA,
            show q₂ = p₁ - q₁ by dsimp [q₂]; omega, hp₁_cast,
            show p₁Z - ((p₁ - q₁ : ℕ) : ℤ) = q₁Z by omega]
      rw [hc₁]; exact hpull _ hsl2

/-- Correctness of `fastAlg1Discrepancy`: evaluates to `discrepancy A p q r s` for all integers
`p, q, r, s`, and coincides identically in `MTCoords R` with `alg1Discrepancy`. -/
theorem fastAlg1Discrepancy_correct {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q r s : ℤ) :
    evalMT A (fastAlg1Discrepancy A σ p q r s) = discrepancy A p q r s ∧
    fastAlg1Discrepancy A σ p q r s = alg1Discrepancy A σ p q r s := by
  have heval : evalMT A (fastAlg1Discrepancy A σ p q r s) = discrepancy A p q r s := by
    rw [fastAlg1Discrepancy, evalMT_slopeToMTCoords]
    exact evalSlope_slopeFastAlg1Discrepancy hσA p q r s
  exact ⟨heval, evalMT_injective A (heval.trans (alg1Discrepancy_correct hσA p q r s).symm)⟩

/-! ### 2. Slope-Grouped Operation and Space Complexity Models (`SlopeCoords R`) -/

/-- Slope-term operations performed by `slopeMulLeft10` on `c : SlopeCoords R`. -/
noncomputable def mulLeft10Ops (rows : ℕ → ℕ → SlopeCoords R) (c : SlopeCoords R) : ℕ :=
  ∑ hp ∈ c.support, (2 + (slopeLookupD10FromRows rows hp.p hp.q).support.card)

/-- Slope-term operations performed by `slopeMulRight01Row` on `c : SlopeCoords R`. -/
noncomputable def mulRight01RowOps (σ : R →+* R) (rows : ℕ → ℕ → SlopeCoords R)
    (c : SlopeCoords R) : ℕ :=
  ∑ hp ∈ c.support,
    (2 + (if 0 ≤ hp.q then slopeLookupD01FromRows rows hp.p.natAbs hp.q
       else slopeRefl σ (slopeLookupD01FromRows rows hp.p.natAbs (-hp.q))).support.card)

/-- Slope-term operations performed by `slopeMulRight01Half` on `c : SlopeCoords R`. -/
noncomputable def mulRight01HalfOps (σ : R →+* R) (row : ℕ → ℕ → SlopeCoords R)
    (c : SlopeCoords R) : ℕ :=
  ∑ hp ∈ c.support, (2 + (slopeLookupD01Half σ row hp.p.natAbs hp.q).support.card)

/-- Slope-term operations of a single inner step `(m, n)` (`n ≥ 1`, `m ≥ n + 2`) of
`slopeAlg2Table`, summing the five recursive terms of the $s = 1$ discrepancy recursion. -/
noncomputable def alg2StepOps (σ : R →+* R) (rows : ℕ → ℕ → SlopeCoords R)
    (curRow : ℕ → SlopeCoords R) (m n : ℕ) : ℕ :=
  let p : ℕ := m - 1
  mulLeft10Ops rows (curRow p) +
    (curRow (m - 2)).support.card +
    (slopeLookupD10FromRows rows (p : ℤ) ((n : ℤ) - 1)).support.card +
    mulRight01RowOps σ rows (slopeLookupD10FromRows rows (p : ℤ) (n : ℤ)) +
    (slopeLookupExtraPlus1 σ rows p n).support.card + 1

/-- Total slope-term operation count of building `slopeAlg2Table A σ` over `0 ≤ n ≤ Q`,
`0 ≤ m ≤ P`, charging the `3 ≤ m < n` `slopeLookupD01FromRows` calls, the `m = n + 1`
`slopeOpp` calls, the `m ≥ n + 2` five-term steps, and initialization. -/
noncomputable def alg2TableOps (A : Rˣ) (σ : R →+* R) (P Q : ℕ) : ℕ :=
  (∑ n ∈ Finset.Icc 1 Q,
    ((∑ m ∈ Finset.Icc 3 (min P (n - 1)),
        ((slopeLookupD01FromRows
          (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) m n).support.card + 1)) +
      (if 2 ≤ n ∧ n + 1 ≤ P then
        (slopeOpp σ (slopeAlg2Table A σ 1 (n + 1))).support.card + 1 else 0) +
      ∑ m ∈ Finset.Icc (n + 2) P,
        alg2StepOps σ (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0)
          (slopeAlg2Table A σ n) m n)) +
    (Q + 1) * (P + 1)

/-- Total stored slope-term space of `slopeAlg2Table A σ` over `0 ≤ n ≤ Q`, `0 ≤ m ≤ P`. -/
noncomputable def alg2TableSpace (A : Rˣ) (σ : R →+* R) (P Q : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (Q + 1), ∑ m ∈ Finset.range (P + 1),
    ((slopeAlg2Table A σ n m).support.card + 1)

/-- Total slope-term operation count of Algorithm 3 (`slopeAlg3Run`) for $D(p, q; 0, s)$ across
$k = 1, \ldots, s$. -/
noncomputable def alg3LoopOps (A : Rˣ) (σ : R →+* R) (p q s : ℕ) : ℕ :=
  let row (c m : ℕ) : SlopeCoords R := if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
  (slopeLookupD01Half σ row p (q : ℤ)).support.card + 1 +
    ∑ k ∈ Finset.Icc 2 s,
      (let st := slopeAlg3Run A σ row p q (k - 1)
       let k1 : ℤ := ((k - 1 : ℕ) : ℤ)
       mulRight01HalfOps σ row st.1 +
         st.2.support.card +
         (slopeLookupD01Half σ row p ((q : ℤ) + k1)).support.card +
         (slopeLookupD01Half σ row p ((q : ℤ) - k1)).support.card + 1)

/-- Total slope-term space across all states `k = 0, ..., s` of Algorithm 3 (`slopeAlg3Run`). -/
noncomputable def alg3LoopSpace (A : Rˣ) (σ : R →+* R) (p q s : ℕ) : ℕ :=
  let row (c m : ℕ) : SlopeCoords R := if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
  ∑ k ∈ Finset.range (s + 1), ((slopeAlg3Run A σ row p q k).1.support.card + 1)

/-- Total operation count of Algorithm 1 (`fastAlg1Discrepancy`) for arbitrary `p, q, r, s : ℤ`,
accounting for `slopeAlg2Table`, `slopeAlg3Run`, `slopeOpp` when `q₂ ≠ q₁`, `slopeSL2 γ⁻¹`, and
the final `slopeToMTCoords` expansion. -/
noncomputable def alg1Ops (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) : ℕ :=
  if (p * s - r * q).natAbs ≤ 1 then 1
  else
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let s₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    if q₁ = 0 ∧ s₁ ≤ 1 then 1
    else
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ : SlopeCoords R :=
        if s₁ = 1 then slopeAlg2Discrepancy A σ p₁ q₂ else slopeAlg3Discrepancy A σ p₁ q₂ s₁
      let c₁ : SlopeCoords R := if q₂ = q₁ then c₂ else slopeOpp σ c₂
      let cOut : SlopeCoords R := slopeSL2 γ⁻¹ c₁
      let baseOps : ℕ :=
        if s₁ = 1 then alg2TableOps A σ (max p₁ (q₂ + 2)) q₂
        else alg2TableOps A σ (max p₁ (p₁ / 2 + 2)) (p₁ / 2) + alg3LoopOps A σ p₁ q₂ s₁
      let oppOps : ℕ := if q₂ = q₁ then 0 else c₂.support.card + 1
      let sl2Ops : ℕ := c₁.support.card + 1
      let expandOps : ℕ := cOut.support.card * (min p₁ (q₁ + s₁) + 1) + 1
      baseOps + oppOps + sl2Ops + expandOps

/-- Total space usage of Algorithm 1 (`fastAlg1Discrepancy`) for arbitrary `p, q, r, s : ℤ`,
covering the DP table, Algorithm 3 runner, intermediate `SlopeCoords` states, and flat `MTCoords`
output. -/
noncomputable def alg1Space (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) : ℕ :=
  if (p * s - r * q).natAbs ≤ 1 then 1
  else
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let s₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    if q₁ = 0 ∧ s₁ ≤ 1 then 1
    else
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ : SlopeCoords R :=
        if s₁ = 1 then slopeAlg2Discrepancy A σ p₁ q₂ else slopeAlg3Discrepancy A σ p₁ q₂ s₁
      let cOut : SlopeCoords R := slopeSL2 γ⁻¹ (if q₂ = q₁ then c₂ else slopeOpp σ c₂)
      let baseSpace : ℕ :=
        if s₁ = 1 then alg2TableSpace A σ (max p₁ (q₂ + 2)) q₂
        else alg2TableSpace A σ (max p₁ (p₁ / 2 + 2)) (p₁ / 2) + alg3LoopSpace A σ p₁ q₂ s₁
      baseSpace + cOut.support.card + (slopeToMTCoords cOut).support.card + 1

private lemma boundedSlopeCoords_slopeAlg2Table {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (n m : ℕ) : BoundedSlopeCoords (m - 2) (n - 1) (slopeAlg2Table A σ n m) := by
  rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg2Table hσA]
  exact discrepancy_mem_coordSpan_0_1 A m n

private lemma card_support_slopeAlg2Table_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {n m P Q : ℕ} (hm : m ≤ P) (hn : n ≤ Q) :
    (slopeAlg2Table A σ n m).support.card ≤ (P + 1) * (2 * Q + 1) :=
  card_support_boundedSlopeCoords_le
    (boundedSlopeCoords_mono (by omega) (by omega) (boundedSlopeCoords_slopeAlg2Table hσA n m))

private lemma card_slopeLookupD10FromRows_lt_le {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {n P Q : ℕ} (hnP : n ≤ P) (hnQ : n ≤ Q) (a b : ℤ)
    (hb : b.natAbs < n) :
    (slopeLookupD10FromRows (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) a
      b).support.card ≤ (P + 1) * (2 * Q + 1) := by
  set prev : ℕ → ℕ → SlopeCoords R := fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0
  have heval : evalSlope A (slopeLookupD10FromRows prev a b) = discrepancy A 1 0 a b := by
    apply evalSlope_slopeLookupD10FromRows
    intro c _ hclt
    have hcn : c < n := lt_trans hclt hb
    dsimp only [prev]; rw [ite_eq_left hcn]; exact evalSlope_slopeAlg2Table hσA c b.natAbs
  by_cases hb0 : b = 0
  · have hz : slopeLookupD10FromRows prev a b = 0 := by
      apply evalSlope_injective A
      rw [heval, hb0, discrepancy_1_0_p_q_eq_rev, discrepancy_zero_left, map_zero, evalSlope_zero]
    rw [hz, Finsupp.support_zero]; simp
  · set qb : ℕ := b.natAbs
    have hqb_pos : 0 < (qb : ℤ) := by omega
    set a' : ℤ := if 0 ≤ b then a else -a
    set c : ℕ := (a' % (qb : ℤ)).toNat
    set t : ℤ := a' / (qb : ℤ)
    have hnn : 0 ≤ a' % (qb : ℤ) := Int.emod_nonneg a' (by omega)
    have hlt : a' % (qb : ℤ) < (qb : ℤ) := Int.emod_lt_of_pos a' hqb_pos
    have hc_eq : (c : ℤ) = a' % (qb : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv : t * (qb : ℤ) + (c : ℤ) = a' := by
      rw [hc_eq]; have := Int.mul_ediv_add_emod a' (qb : ℤ); linarith
    have heq_coords : slopeLookupD10FromRows prev a b =
        slopeRev (slopeTwPow t (slopeAlg2Table A σ c qb)) := by
      apply evalSlope_injective A
      rw [heval, evalSlope_slopeRev, evalSlope_slopeTwPow, evalSlope_slopeAlg2Table hσA,
        tw_zpow_discrepancy_s, hdiv, discrepancy_1_0_p_q_eq_rev]
      congr 1
      by_cases hbn : 0 ≤ b
      · have hqb_eq : (qb : ℤ) = b := Int.natAbs_of_nonneg hbn
        have ha'_eq : a' = a := ite_eq_left hbn
        rw [hqb_eq, ha'_eq]
      · have hqb_eq : (qb : ℤ) = -b := by omega
        have ha'_eq : a' = -a := ite_eq_right hbn
        rw [hqb_eq, ha'_eq, discrepancy_neg_left]
    rw [heq_coords]
    exact (card_support_slopeRev_le _).trans
      ((card_support_slopeTwPow_le _ _).trans
        (card_support_slopeAlg2Table_le hσA (by omega) (by omega)))

private lemma card_slopeLookupD01FromRows_lt_le {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {n P Q : ℕ}
    (hnQ : n ≤ Q) {a : ℕ} (haP : a ≤ P) {x : ℤ} (hx0 : 0 ≤ x) (hxn : x.natAbs < n) :
    (slopeLookupD01FromRows (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) a
      x).support.card ≤ (P + 1) * (2 * Q + 1) := by
  set prev : ℕ → ℕ → SlopeCoords R := fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0
  by_cases ha0 : a = 0
  · have hz : slopeLookupD01FromRows prev a x = 0 := by
      apply evalSlope_injective A
      rw [evalSlope_slopeLookupD01FromRows (fun h3 _ ↦ by omega), ha0, Nat.cast_zero,
        discrepancy_zero_left, evalSlope_zero]
    rw [hz, Finsupp.support_zero]; simp
  · set c : ℕ := (x % (a : ℤ)).toNat
    set t : ℤ := x / (a : ℤ)
    have hrem_nn : 0 ≤ x % (a : ℤ) := Int.emod_nonneg x (by omega)
    have hrem_le : x % (a : ℤ) ≤ x := by
      have hdiv0 := Int.mul_ediv_add_emod x (a : ℤ)
      have hq_nn : 0 ≤ (a : ℤ) * (x / (a : ℤ)) :=
        mul_nonneg (by omega) (Int.ediv_nonneg hx0 (by omega))
      linarith
    have hc_lt_n : c < n := by omega
    have heval01 : evalSlope A (slopeLookupD01FromRows prev a x) = discrepancy A a x 0 1 := by
      apply evalSlope_slopeLookupD01FromRows
      intro _ _
      dsimp only [prev]; rw [ite_eq_left hc_lt_n]
      rw [evalSlope_slopeAlg2Table hσA, Int.toNat_of_nonneg hrem_nn]
    have heq01 : slopeLookupD01FromRows prev a x = slopeTwPow t (slopeAlg2Table A σ c a) := by
      apply evalSlope_injective A
      rw [heval01, evalSlope_slopeTwPow, evalSlope_slopeAlg2Table hσA, tw_zpow_discrepancy_s]
      congr 1
      have hdiv := Int.mul_ediv_add_emod x (a : ℤ)
      have hc_cast : (c : ℤ) = x % (a : ℤ) := Int.toNat_of_nonneg hrem_nn
      linarith
    rw [heq01]
    exact (card_support_slopeTwPow_le _ _).trans
      (card_support_slopeAlg2Table_le hσA haP (by omega))

/-- Step complexity bound for `slopeAlg2Table`: each inner iteration `(m, n)` (`1 ≤ n ≤ Q`,
`n + 2 ≤ m ≤ P`) performs at most `40 * (P + 1) ^ 2 * (Q + 1) ^ 2` slope-term operations. -/
theorem alg2StepOps_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {P Q m n : ℕ} (hn1 : 1 ≤ n) (hnQ : n ≤ Q) (hmn : n + 2 ≤ m) (hmP : m ≤ P) :
    alg2StepOps σ (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0)
      (slopeAlg2Table A σ n) m n ≤ 40 * (P + 1) ^ 2 * (Q + 1) ^ 2 := by
  set prev : ℕ → ℕ → SlopeCoords R := fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0
  set B : ℕ := (P + 1) * (2 * Q + 1)
  have hB_pos : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hp_bd : BoundedSlopeCoords (m - 3) (n - 1) (slopeAlg2Table A σ n (m - 1)) := by
    simpa [show m - 1 - 2 = m - 3 by omega] using boundedSlopeCoords_slopeAlg2Table hσA n (m - 1)
  have hcur1_card : (slopeAlg2Table A σ n (m - 1)).support.card ≤ B :=
    card_support_boundedSlopeCoords_le (boundedSlopeCoords_mono (by omega) (by omega) hp_bd)
  have hmul10 : mulLeft10Ops prev (slopeAlg2Table A σ n (m - 1)) ≤ B * (2 + B) := by
    rw [mulLeft10Ops]
    calc ∑ hp ∈ (slopeAlg2Table A σ n (m - 1)).support,
          (2 + (slopeLookupD10FromRows prev hp.p hp.q).support.card)
        ≤ ∑ _hp ∈ (slopeAlg2Table A σ n (m - 1)).support, (2 + B) := by
          refine Finset.sum_le_sum fun hp hhp ↦ Nat.add_le_add_left ?_ 2
          obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hhp)
          have hbd_hp := (boundedSlopeCoords_def _ _ _).mp hp_bd
          have hq := (hbd_hp hp hhp k hk).2
          exact card_slopeLookupD10FromRows_lt_le hσA (by omega) hnQ hp.p hp.q (by omega)
      _ = (slopeAlg2Table A σ n (m - 1)).support.card * (2 + B) := by simp
      _ ≤ B * (2 + B) := Nat.mul_le_mul_right _ hcur1_card
  have hterm2 : (slopeAlg2Table A σ n (m - 2)).support.card ≤ B :=
    card_support_slopeAlg2Table_le hσA (by omega) hnQ
  have hterm3 : (slopeLookupD10FromRows prev ((m - 1 : ℕ) : ℤ) ((n : ℤ) - 1)).support.card ≤ B :=
    card_slopeLookupD10FromRows_lt_le hσA (by omega) hnQ _ _ (by omega)
  set d10pn : SlopeCoords R := slopeLookupD10FromRows prev ((m - 1 : ℕ) : ℤ) (n : ℤ)
  have hd10_eval : evalSlope A d10pn = discrepancy A 1 0 ((m - 1 : ℕ) : ℤ) (n : ℤ) := by
    apply evalSlope_slopeLookupD10FromRows
    intro c _ hclt
    rw [Int.natAbs_natCast] at hclt ⊢
    dsimp only [prev]; rw [ite_eq_left hclt]; exact evalSlope_slopeAlg2Table hσA c n
  have hd10_bd : BoundedSlopeCoords (m - 2) (n - 2) d10pn := by
    rw [boundedSlopeCoords_iff_mem_coordSpan A, hd10_eval, discrepancy_1_0_p_q_eq_rev, rev_def]
    have hcs := discrepancy_mem_coordSpan_int (R := R) A (n : ℤ) ((m - 1 : ℕ) : ℤ) 1
    have hrev := revEquiv_mem_coordSpan A hcs
    exact coordSpan_mono A (by simp; omega) (by simp) hrev
  have hd10_card : d10pn.support.card ≤ B :=
    card_support_boundedSlopeCoords_le (boundedSlopeCoords_mono (by omega) (by omega) hd10_bd)
  have hmul01 : mulRight01RowOps σ prev d10pn ≤ B * (2 + B) := by
    rw [mulRight01RowOps]
    calc ∑ hp ∈ d10pn.support,
          (2 + (if 0 ≤ hp.q then slopeLookupD01FromRows prev hp.p.natAbs hp.q
             else slopeRefl σ (slopeLookupD01FromRows prev hp.p.natAbs (-hp.q))).support.card)
        ≤ ∑ _hp ∈ d10pn.support, (2 + B) := by
          refine Finset.sum_le_sum fun hp hhp ↦ Nat.add_le_add_left ?_ 2
          obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hhp)
          have hd10_bd' := (boundedSlopeCoords_def _ _ _).mp hd10_bd
          obtain ⟨hp_le, hq_le⟩ := hd10_bd' hp hhp k hk
          by_cases hq0 : 0 ≤ hp.q
          · rw [ite_eq_left hq0]
            exact card_slopeLookupD01FromRows_lt_le hσA hnQ (by omega) hq0
              (by omega)
          · rw [ite_eq_right hq0]
            exact (card_support_slopeRefl_le σ _).trans
              (card_slopeLookupD01FromRows_lt_le hσA hnQ (by omega)
                (by omega) (by rw [Int.natAbs_neg]; omega))
      _ = d10pn.support.card * (2 + B) := by simp
      _ ≤ B * (2 + B) := Nat.mul_le_mul_right _ hd10_card
  have hterm5 : (slopeLookupExtraPlus1 σ prev (m - 1) n).support.card ≤ B := by
    have heval5 : evalSlope A (slopeLookupExtraPlus1 σ prev (m - 1) n) =
        discrepancy A 1 0 ((m - 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) := by
      apply evalSlope_slopeLookupExtraPlus1 hσA hn1
      intro c _ hclt; dsimp only [prev]; rw [ite_eq_left hclt]
      exact evalSlope_slopeAlg2Table hσA c (n + 1)
    set k : ℕ := n + 1; set c : ℕ := (m - 1) % k; set t : ℤ := (((m - 1) / k : ℕ) : ℤ)
    have hc_lt : c < k := Nat.mod_lt _ (by omega)
    have hdivZ : t * (k : ℤ) + (c : ℤ) = ((m - 1 : ℕ) : ℤ) := by
      have hdiv : ((m - 1) / k) * k + c = m - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (m - 1) k
      dsimp only [t, c]; exact_mod_cast hdiv
    by_cases hcn : c < n
    · have heq5 : slopeLookupExtraPlus1 σ prev (m - 1) n =
          slopeRev (slopeTwPow t (slopeAlg2Table A σ c k)) := by
        apply evalSlope_injective A
        rw [heval5, evalSlope_slopeRev, evalSlope_slopeTwPow, evalSlope_slopeAlg2Table hσA,
          tw_zpow_discrepancy_s, hdivZ, discrepancy_1_0_p_q_eq_rev]
      rw [heq5]
      exact (card_support_slopeRev_le _).trans
        ((card_support_slopeTwPow_le _ _).trans
          (card_support_slopeAlg2Table_le hσA (by omega) (by omega)))
    · have hcn_eq : c = n := by omega
      have heq5 : slopeLookupExtraPlus1 σ prev (m - 1) n =
          slopeRev (slopeTwPow t (slopeOpp σ (slopeAlg2Table A σ 1 k))) := by
        apply evalSlope_injective A
        rw [heval5, evalSlope_slopeRev, evalSlope_slopeTwPow, evalSlope_slopeOpp σ hσA,
          evalSlope_slopeAlg2Table hσA, opp_discrepancy σ hσA,
          show (k : ℤ) - ((1 : ℕ) : ℤ) = (c : ℤ) by omega,
          tw_zpow_discrepancy_s, hdivZ, discrepancy_1_0_p_q_eq_rev]
      rw [heq5]
      exact (card_support_slopeRev_le _).trans
        ((card_support_slopeTwPow_le _ _).trans
          ((card_support_slopeOpp_le σ _).trans
            (card_support_slopeAlg2Table_le hσA (by omega) (hn1.trans hnQ))))
  have hsum : alg2StepOps σ prev (slopeAlg2Table A σ n) m n ≤ 10 * B ^ 2 := by
    rw [alg2StepOps]
    have hB2 : B ≤ B ^ 2 := by nlinarith
    have hBB : B * (2 + B) ≤ 3 * B ^ 2 := by nlinarith
    have h1B : 1 ≤ B ^ 2 := by nlinarith
    linarith
  have hB_le : B ≤ 2 * (P + 1) * (Q + 1) := by dsimp [B]; nlinarith
  have hB_sq : 10 * B ^ 2 ≤ 40 * (P + 1) ^ 2 * (Q + 1) ^ 2 := by nlinarith
  exact hsum.trans hB_sq

/-- Total operation bound for `slopeAlg2Table`:
`alg2TableOps A σ P Q ≤ 44 * (P + 1) ^ 3 * (Q + 1) ^ 3`. -/
theorem alg2TableOps_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (P Q : ℕ) :
    alg2TableOps A σ P Q ≤ 44 * (P + 1) ^ 3 * (Q + 1) ^ 3 := by
  rw [alg2TableOps]
  let S : ℕ := 40 * (P + 1) ^ 2 * (Q + 1) ^ 2
  have hinner : ∀ n ∈ Finset.Icc 1 Q,
      ((∑ m ∈ Finset.Icc 3 (min P (n - 1)),
          ((slopeLookupD01FromRows
            (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) m n).support.card + 1)) +
        (if 2 ≤ n ∧ n + 1 ≤ P then
          (slopeOpp σ (slopeAlg2Table A σ 1 (n + 1))).support.card + 1 else 0) +
        ∑ m ∈ Finset.Icc (n + 2) P,
          alg2StepOps σ (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0)
            (slopeAlg2Table A σ n) m n) ≤
      (P + 1) * (43 * (P + 1) ^ 2 * (Q + 1) ^ 2) := by
    intro n hn
    obtain ⟨hn1, hnQ⟩ := Finset.mem_Icc.mp hn
    have hPQ_pos : 1 ≤ (P + 1) * (Q + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hlt_m : ∀ m ∈ Finset.Icc 3 (min P (n - 1)),
        (slopeLookupD01FromRows
          (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) m n).support.card + 1 ≤
          2 * (P + 1) ^ 2 * (Q + 1) ^ 2 := by
      intro m hm
      obtain ⟨hm3, hmpn⟩ := Finset.mem_Icc.mp hm
      have hmP : m ≤ P := le_trans hmpn (min_le_left _ _)
      have hmn : m < n := by omega
      have hcard : (slopeLookupD01FromRows
          (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) m n).support.card ≤
          (P + 1) * (2 * Q + 1) := by
        set prev' : ℕ → ℕ → SlopeCoords R :=
          fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0
        have heval : evalSlope A (slopeLookupD01FromRows prev' m n) = discrepancy A m n 0 1 := by
          apply evalSlope_slopeLookupD01FromRows
          intro _ _
          have hnn := Int.emod_nonneg (n : ℤ) (by omega : (m : ℤ) ≠ 0)
          have hlt := Int.emod_lt_of_pos (n : ℤ) (by omega : (0 : ℤ) < (m : ℤ))
          have hcn : ((n : ℤ) % (m : ℤ)).toNat < n := by omega
          dsimp only [prev']; rw [ite_eq_left hcn]
          rw [evalSlope_slopeAlg2Table hσA, Int.toNat_of_nonneg hnn]
        set c : ℕ := ((n : ℤ) % (m : ℤ)).toNat
        set t : ℤ := (n : ℤ) / (m : ℤ)
        have hnn : 0 ≤ (n : ℤ) % (m : ℤ) := Int.emod_nonneg (n : ℤ) (by omega)
        have hlt : (n : ℤ) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos (n : ℤ) (by omega)
        have heq : slopeLookupD01FromRows prev' m n = slopeTwPow t (slopeAlg2Table A σ c m) := by
          apply evalSlope_injective A
          rw [heval, evalSlope_slopeTwPow, evalSlope_slopeAlg2Table hσA, tw_zpow_discrepancy_s]
          congr 1
          have hdiv := Int.mul_ediv_add_emod (n : ℤ) (m : ℤ)
          have hc_cast : (c : ℤ) = (n : ℤ) % (m : ℤ) := Int.toNat_of_nonneg hnn
          linarith
        rw [heq]
        exact (card_support_slopeTwPow_le _ _).trans
          (card_support_slopeAlg2Table_le hσA hmP (by omega))
      have hB : (P + 1) * (2 * Q + 1) ≤ 2 * (P + 1) * (Q + 1) := by nlinarith
      nlinarith
    have hlt_sum : (∑ m ∈ Finset.Icc 3 (min P (n - 1)),
        ((slopeLookupD01FromRows
          (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) m n).support.card + 1)) ≤
        (P + 1) * (2 * (P + 1) ^ 2 * (Q + 1) ^ 2) := by
      have hcm : (Finset.Icc 3 (min P (n - 1))).card ≤ P + 1 := by simp; omega
      calc ∑ m ∈ Finset.Icc 3 (min P (n - 1)), _
          ≤ ∑ _m ∈ Finset.Icc 3 (min P (n - 1)), (2 * (P + 1) ^ 2 * (Q + 1) ^ 2) :=
            Finset.sum_le_sum hlt_m
        _ = (Finset.Icc 3 (min P (n - 1))).card * (2 * (P + 1) ^ 2 * (Q + 1) ^ 2) := by simp
        _ ≤ (P + 1) * (2 * (P + 1) ^ 2 * (Q + 1) ^ 2) := Nat.mul_le_mul_right _ hcm
    have hopp : (if 2 ≤ n ∧ n + 1 ≤ P then
        (slopeOpp σ (slopeAlg2Table A σ 1 (n + 1))).support.card + 1 else 0) ≤
        (P + 1) * ((P + 1) ^ 2 * (Q + 1) ^ 2) := by
      split_ifs with hcond
      · have hc := (card_support_slopeOpp_le σ _).trans
          (card_support_slopeAlg2Table_le hσA hcond.2 (by omega : 1 ≤ Q))
        have hB : (P + 1) * (2 * Q + 1) ≤ 2 * (P + 1) * (Q + 1) := by nlinarith
        have hPQ2 : 2 * (P + 1) * (Q + 1) + 1 ≤ 3 * (P + 1) * (Q + 1) := by nlinarith
        have h3 : 3 * (P + 1) * (Q + 1) ≤ (P + 1) * ((P + 1) ^ 2 * (Q + 1) ^ 2) := by
          have hP3 : 3 ≤ P + 1 := by omega
          have hQ2 : 2 ≤ Q + 1 := by omega
          have h6 : 6 ≤ (P + 1) * (Q + 1) := by nlinarith
          have hsq : 1 ≤ (P + 1) * (Q + 1) := by nlinarith
          calc 3 * (P + 1) * (Q + 1)
              ≤ ((P + 1) * (Q + 1)) * ((P + 1) * (Q + 1)) := by nlinarith
            _ ≤ (P + 1) * ((P + 1) ^ 2 * (Q + 1) ^ 2) := by nlinarith
        omega
      · exact Nat.zero_le _
    have hrec_sum : (∑ m ∈ Finset.Icc (n + 2) P,
        alg2StepOps σ (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0)
          (slopeAlg2Table A σ n) m n) ≤ (P + 1) * S := by
      have hcard_m : (Finset.Icc (n + 2) P).card ≤ P + 1 := by simp; omega
      calc ∑ m ∈ Finset.Icc (n + 2) P, _
          ≤ ∑ _m ∈ Finset.Icc (n + 2) P, S := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            obtain ⟨hmn, hmP⟩ := Finset.mem_Icc.mp hm
            exact alg2StepOps_le hσA hn1 hnQ hmn hmP
        _ = (Finset.Icc (n + 2) P).card * S := by simp
        _ ≤ (P + 1) * S := Nat.mul_le_mul_right S hcard_m
    have htot : (P + 1) * (2 * (P + 1) ^ 2 * (Q + 1) ^ 2) +
        (P + 1) * ((P + 1) ^ 2 * (Q + 1) ^ 2) + (P + 1) * S =
        (P + 1) * (43 * (P + 1) ^ 2 * (Q + 1) ^ 2) := by
      dsimp [S]; ring
    linarith
  have hcard_n : (Finset.Icc 1 Q).card ≤ Q + 1 := by simp
  have houter : (∑ n ∈ Finset.Icc 1 Q,
      ((∑ m ∈ Finset.Icc 3 (min P (n - 1)),
          ((slopeLookupD01FromRows
            (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0) m n).support.card + 1)) +
        (if 2 ≤ n ∧ n + 1 ≤ P then
          (slopeOpp σ (slopeAlg2Table A σ 1 (n + 1))).support.card + 1 else 0) +
        ∑ m ∈ Finset.Icc (n + 2) P,
          alg2StepOps σ (fun k ↦ if k < n then slopeAlg2Table A σ k else fun _ ↦ 0)
            (slopeAlg2Table A σ n) m n)) ≤ 43 * ((P + 1) ^ 3 * (Q + 1) ^ 3) := by
    calc ∑ n ∈ Finset.Icc 1 Q, _
        ≤ ∑ _n ∈ Finset.Icc 1 Q, ((P + 1) * (43 * (P + 1) ^ 2 * (Q + 1) ^ 2)) :=
          Finset.sum_le_sum hinner
      _ = (Finset.Icc 1 Q).card * ((P + 1) * (43 * (P + 1) ^ 2 * (Q + 1) ^ 2)) := by simp
      _ ≤ (Q + 1) * ((P + 1) * (43 * (P + 1) ^ 2 * (Q + 1) ^ 2)) :=
          Nat.mul_le_mul_right _ hcard_n
      _ = 43 * ((P + 1) ^ 3 * (Q + 1) ^ 3) := by ring
  have hinit : (Q + 1) * (P + 1) ≤ (P + 1) ^ 3 * (Q + 1) ^ 3 := by
    calc (Q + 1) * (P + 1)
        = (P + 1) * (Q + 1) * 1 := by ring
      _ ≤ (P + 1) * (Q + 1) * ((P + 1) ^ 2 * (Q + 1) ^ 2) :=
          Nat.mul_le_mul_left _
            (Nat.mul_pos (pow_pos (Nat.succ_pos P) 2) (pow_pos (Nat.succ_pos Q) 2))
      _ = (P + 1) ^ 3 * (Q + 1) ^ 3 := by ring
  linarith

/-- Total space bound for `slopeAlg2Table`:
`alg2TableSpace A σ P Q ≤ 3 * (P + 1) ^ 2 * (Q + 1) ^ 2`. -/
theorem alg2TableSpace_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (P Q : ℕ) :
    alg2TableSpace A σ P Q ≤ 3 * (P + 1) ^ 2 * (Q + 1) ^ 2 := by
  rw [alg2TableSpace]
  have hcell : ∀ n ∈ Finset.range (Q + 1), ∀ m ∈ Finset.range (P + 1),
      (slopeAlg2Table A σ n m).support.card + 1 ≤ 3 * (P + 1) * (Q + 1) := by
    intro n hn m hm
    have hnQ : n ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hmP : m ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hc := card_support_slopeAlg2Table_le hσA hmP hnQ
    nlinarith
  calc ∑ n ∈ Finset.range (Q + 1), ∑ m ∈ Finset.range (P + 1),
        ((slopeAlg2Table A σ n m).support.card + 1)
      ≤ ∑ _n ∈ Finset.range (Q + 1), ∑ _m ∈ Finset.range (P + 1), (3 * (P + 1) * (Q + 1)) :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum (hcell n hn)
    _ = (Q + 1) * ((P + 1) * (3 * (P + 1) * (Q + 1))) := by simp
    _ = 3 * (P + 1) ^ 2 * (Q + 1) ^ 2 := by ring

private lemma card_slopeLookupD01Half_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p a : ℕ) (ha : a ≤ p) (b : ℤ) :
    (slopeLookupD01Half σ (fun c m ↦ if c ≤ p / 2 then slopeAlg2Table A σ c m else 0) a
      b).support.card ≤ 2 * (p + 1) ^ 2 := by
  set row : ℕ → ℕ → SlopeCoords R := fun c m ↦ if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
  have heval : evalSlope A (slopeLookupD01Half σ row a b) = discrepancy A a b 0 1 := by
    apply evalSlope_slopeLookupD01Half hσA
    intro c _ hca
    have hcp : c ≤ p / 2 := by omega
    dsimp only [row]; rw [ite_eq_left hcp]; exact evalSlope_slopeAlg2Table hσA c a
  by_cases ha0 : a = 0
  · have hz : slopeLookupD01Half σ row a b = 0 := by
      apply evalSlope_injective A
      rw [heval, ha0, Nat.cast_zero, discrepancy_zero_left, evalSlope_zero]
    rw [hz, Finsupp.support_zero]; simp
  · set c : ℕ := (b % (a : ℤ)).toNat; set t : ℤ := b / (a : ℤ)
    have hnn : 0 ≤ b % (a : ℤ) := Int.emod_nonneg b (by omega)
    have hlt : b % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos b (by omega)
    have hc_eq : (c : ℤ) = b % (a : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv : t * (a : ℤ) + (c : ℤ) = b := by
      rw [hc_eq]; have := Int.mul_ediv_add_emod b (a : ℤ); linarith
    by_cases hchalf : c ≤ a / 2
    · have heq : slopeLookupD01Half σ row a b = slopeTwPow t (slopeAlg2Table A σ c a) := by
        apply evalSlope_injective A
        rw [heval, evalSlope_slopeTwPow, evalSlope_slopeAlg2Table hσA, tw_zpow_discrepancy_s, hdiv]
      rw [heq]
      have hcard := card_support_slopeAlg2Table_le hσA (n := c) (m := a) (P := p) (Q := p)
        ha (by omega)
      exact (card_support_slopeTwPow_le _ _).trans (by nlinarith)
    · have hac_le : a - c ≤ p := by omega
      have heq : slopeLookupD01Half σ row a b =
          slopeTwPow t (slopeOpp σ (slopeAlg2Table A σ (a - c) a)) := by
        apply evalSlope_injective A
        rw [heval, evalSlope_slopeTwPow, evalSlope_slopeOpp σ hσA, evalSlope_slopeAlg2Table hσA,
          opp_discrepancy σ hσA, show (a : ℤ) - ((a - c : ℕ) : ℤ) = (c : ℤ) by omega,
          tw_zpow_discrepancy_s, hdiv]
      rw [heq]
      have hcard := card_support_slopeAlg2Table_le hσA (n := a - c) (m := a) (P := p) (Q := p)
        ha hac_le
      exact (card_support_slopeTwPow_le _ _).trans
        ((card_support_slopeOpp_le σ _).trans (by nlinarith))

/-- Operation bound for `slopeAlg3Run`: for `q ≤ p`,
`alg3LoopOps A σ p q s ≤ 16 * (p + 1) ^ 3 * (s + 1) * (p + s + 1)`. -/
theorem alg3LoopOps_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {p q : ℕ} (hqp : q ≤ p) (s : ℕ) :
    alg3LoopOps A σ p q s ≤ 16 * (p + 1) ^ 3 * (s + 1) * (p + s + 1) := by
  rw [alg3LoopOps]; dsimp only
  set row : ℕ → ℕ → SlopeCoords R := fun c m ↦ if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
  have hrow : ∀ m ≤ p, ∀ c : ℕ, 1 ≤ c → c ≤ m / 2 →
      evalSlope A (row c m) = discrepancy A m c 0 1 := by
    intro m hm c _ hcm
    have hcp : c ≤ p / 2 := by omega
    dsimp only [row]; rw [ite_eq_left hcp]; exact evalSlope_slopeAlg2Table hσA c m
  have hbase : (slopeLookupD01Half σ row p (q : ℤ)).support.card + 1 ≤
      3 * (p + 1) ^ 3 * (p + s + 1) := by
    have h0 := card_slopeLookupD01Half_le hσA p p le_rfl (q : ℤ)
    have hps : 1 ≤ (p + 1) * (p + s + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [row]; nlinarith
  have hstep : ∀ k ∈ Finset.Icc 2 s,
      (let st := slopeAlg3Run A σ row p q (k - 1)
       let k1 : ℤ := ((k - 1 : ℕ) : ℤ)
       mulRight01HalfOps σ row st.1 + st.2.support.card +
         (slopeLookupD01Half σ row p ((q : ℤ) + k1)).support.card +
         (slopeLookupD01Half σ row p ((q : ℤ) - k1)).support.card + 1) ≤
      13 * (p + 1) ^ 3 * (p + s + 1) := by
    intro k hk
    obtain ⟨hk2, hks⟩ := Finset.mem_Icc.mp hk
    dsimp only
    have hbd1 : BoundedSlopeCoords p (p + s) (slopeAlg3Run A σ row p q (k - 1)).1 := by
      have h0 : BoundedSlopeCoords (p - 2) (q + (k - 1) - 1)
          (slopeAlg3Run A σ row p q (k - 1)).1 := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg3Run_fst hσA hrow]
        exact discrepancy_mem_coordSpan_0_s A p q (k - 1)
      exact boundedSlopeCoords_mono (by omega) (by omega) h0
    have hcard1 : (slopeAlg3Run A σ row p q (k - 1)).1.support.card ≤
        2 * (p + 1) * (p + s + 1) := by
      have h := card_support_boundedSlopeCoords_le hbd1; nlinarith
    have hmul : mulRight01HalfOps σ row (slopeAlg3Run A σ row p q (k - 1)).1 ≤
        8 * (p + 1) ^ 3 * (p + s + 1) := by
      rw [mulRight01HalfOps]
      calc ∑ hp ∈ (slopeAlg3Run A σ row p q (k - 1)).1.support,
            (2 + (slopeLookupD01Half σ row hp.p.natAbs hp.q).support.card)
          ≤ ∑ _hp ∈ (slopeAlg3Run A σ row p q (k - 1)).1.support, (4 * (p + 1) ^ 2) := by
            refine Finset.sum_le_sum fun hp hhp ↦ ?_
            obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hhp)
            have hbd1' := (boundedSlopeCoords_def _ _ _).mp hbd1
            have ha_le : hp.p.natAbs ≤ p := by have := (hbd1' hp hhp m hm).1; omega
            have hl := card_slopeLookupD01Half_le hσA p hp.p.natAbs ha_le hp.q
            have hp1 : 1 ≤ (p + 1) ^ 2 := pow_pos (Nat.succ_pos p) 2
            dsimp only [row] at hl ⊢; omega
        _ = (slopeAlg3Run A σ row p q (k - 1)).1.support.card * (4 * (p + 1) ^ 2) := by simp
        _ ≤ 2 * (p + 1) * (p + s + 1) * (4 * (p + 1) ^ 2) := Nat.mul_le_mul_right _ hcard1
        _ = 8 * (p + 1) ^ 3 * (p + s + 1) := by ring
    have hsnd_eq : (slopeAlg3Run A σ row p q (k - 1)).2 =
        (slopeAlg3Run A σ row p q (k - 2)).1 := by
      rw [show k - 1 = (k - 2) + 1 by omega]
      exact slopeAlg3Run_snd A σ row p q (k - 2)
    have hcard2 : (slopeAlg3Run A σ row p q (k - 1)).2.support.card ≤
        2 * (p + 1) * (p + s + 1) := by
      rw [hsnd_eq]
      have h0 : BoundedSlopeCoords (p - 2) (q + (k - 2) - 1)
          (slopeAlg3Run A σ row p q (k - 2)).1 := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg3Run_fst hσA hrow]
        exact discrepancy_mem_coordSpan_0_s A p q (k - 2)
      have h := card_support_boundedSlopeCoords_le
        (boundedSlopeCoords_mono (P₂ := p) (Q₂ := p + s) (by omega) (by omega) h0)
      nlinarith
    have hl3 : (slopeLookupD01Half σ row p ((q : ℤ) + ((k - 1 : ℕ) : ℤ))).support.card ≤
        2 * (p + 1) ^ 2 :=
      card_slopeLookupD01Half_le hσA p p le_rfl ((q : ℤ) + ((k - 1 : ℕ) : ℤ))
    have hl4 : (slopeLookupD01Half σ row p ((q : ℤ) - ((k - 1 : ℕ) : ℤ))).support.card ≤
        2 * (p + 1) ^ 2 :=
      card_slopeLookupD01Half_le hσA p p le_rfl ((q : ℤ) - ((k - 1 : ℕ) : ℤ))
    have hdom1 : 2 * (p + 1) * (p + s + 1) ≤ 2 * (p + 1) ^ 3 * (p + s + 1) := by
      have : 1 ≤ (p + 1) ^ 2 := pow_pos (Nat.succ_pos p) 2; nlinarith
    have hdom2 : 2 * (p + 1) ^ 2 ≤ (p + 1) ^ 3 * (p + s + 1) := by
      have h1 : 1 ≤ p + 1 := Nat.succ_pos _
      have h2 : 3 ≤ p + s + 1 := by omega
      have : 2 ≤ (p + 1) * (p + s + 1) := by nlinarith
      nlinarith
    have hdom3 : 1 ≤ (p + 1) ^ 3 * (p + s + 1) :=
      Nat.mul_pos (pow_pos (Nat.succ_pos p) 3) (Nat.succ_pos _)
    have hsum_terms :
        mulRight01HalfOps σ row (slopeAlg3Run A σ row p q (k - 1)).1 +
          (slopeAlg3Run A σ row p q (k - 1)).2.support.card +
          (slopeLookupD01Half σ row p ((q : ℤ) + ((k - 1 : ℕ) : ℤ))).support.card +
          (slopeLookupD01Half σ row p ((q : ℤ) - ((k - 1 : ℕ) : ℤ))).support.card + 1 ≤
        8 * (p + 1) ^ 3 * (p + s + 1) + 2 * (p + 1) ^ 3 * (p + s + 1) +
          (p + 1) ^ 3 * (p + s + 1) + (p + 1) ^ 3 * (p + s + 1) +
          (p + 1) ^ 3 * (p + s + 1) := by
      linarith
    have hcoeff :
        8 * (p + 1) ^ 3 * (p + s + 1) + 2 * (p + 1) ^ 3 * (p + s + 1) +
          (p + 1) ^ 3 * (p + s + 1) + (p + 1) ^ 3 * (p + s + 1) +
          (p + 1) ^ 3 * (p + s + 1) = 13 * (p + 1) ^ 3 * (p + s + 1) := by
      ring
    exact hsum_terms.trans_eq hcoeff
  have hcard_s : (Finset.Icc 2 s).card ≤ s + 1 := by simp; omega
  have hsum : (∑ k ∈ Finset.Icc 2 s,
      (let st := slopeAlg3Run A σ row p q (k - 1)
       let k1 : ℤ := ((k - 1 : ℕ) : ℤ)
       mulRight01HalfOps σ row st.1 + st.2.support.card +
         (slopeLookupD01Half σ row p ((q : ℤ) + k1)).support.card +
         (slopeLookupD01Half σ row p ((q : ℤ) - k1)).support.card + 1)) ≤
      (s + 1) * (13 * (p + 1) ^ 3 * (p + s + 1)) := by
    calc ∑ k ∈ Finset.Icc 2 s, _
        ≤ ∑ _k ∈ Finset.Icc 2 s, (13 * (p + 1) ^ 3 * (p + s + 1)) := Finset.sum_le_sum hstep
      _ = (Finset.Icc 2 s).card * (13 * (p + 1) ^ 3 * (p + s + 1)) := by simp
      _ ≤ (s + 1) * (13 * (p + 1) ^ 3 * (p + s + 1)) := Nat.mul_le_mul_right _ hcard_s
  have hcomb : 3 * (p + 1) ^ 3 * (p + s + 1) ≤ 3 * (p + 1) ^ 3 * (s + 1) * (p + s + 1) := by
    have : 1 ≤ s + 1 := Nat.succ_pos _; nlinarith
  have hcomb2 : (s + 1) * (13 * (p + 1) ^ 3 * (p + s + 1)) =
      13 * (p + 1) ^ 3 * (s + 1) * (p + s + 1) := by ring
  change (slopeLookupD01Half σ row p (q : ℤ)).support.card + 1 +
      ∑ k ∈ Finset.Icc 2 s,
        (mulRight01HalfOps σ row (slopeAlg3Run A σ row p q (k - 1)).1 +
          (slopeAlg3Run A σ row p q (k - 1)).2.support.card +
          (slopeLookupD01Half σ row p ((q : ℤ) + ((k - 1 : ℕ) : ℤ))).support.card +
          (slopeLookupD01Half σ row p ((q : ℤ) - ((k - 1 : ℕ) : ℤ))).support.card + 1) ≤
      16 * (p + 1) ^ 3 * (s + 1) * (p + s + 1)
  have htot :
      3 * (p + 1) ^ 3 * (s + 1) * (p + s + 1) +
        13 * (p + 1) ^ 3 * (s + 1) * (p + s + 1) =
      16 * (p + 1) ^ 3 * (s + 1) * (p + s + 1) := by
    ring
  dsimp only [row] at hbase hsum ⊢
  omega

/-- Space bound for `slopeAlg3Run`: for `q ≤ p`,
`alg3LoopSpace A σ p q s ≤ 3 * (p + 1) * (s + 1) * (p + s + 1)`. -/
theorem alg3LoopSpace_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {p q : ℕ} (hqp : q ≤ p) (s : ℕ) :
    alg3LoopSpace A σ p q s ≤ 3 * (p + 1) * (s + 1) * (p + s + 1) := by
  rw [alg3LoopSpace]
  set row : ℕ → ℕ → SlopeCoords R := fun c m ↦ if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
  have hrow : ∀ m ≤ p, ∀ c : ℕ, 1 ≤ c → c ≤ m / 2 →
      evalSlope A (row c m) = discrepancy A m c 0 1 := by
    intro m hm c _ hcm
    have hcp : c ≤ p / 2 := by omega
    dsimp only [row]; rw [ite_eq_left hcp]; exact evalSlope_slopeAlg2Table hσA c m
  have hterm : ∀ k ∈ Finset.range (s + 1),
      (slopeAlg3Run A σ row p q k).1.support.card + 1 ≤ 3 * (p + 1) * (p + s + 1) := by
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h0 : BoundedSlopeCoords (p - 2) (q + k - 1) (slopeAlg3Run A σ row p q k).1 := by
      rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg3Run_fst hσA hrow]
      exact discrepancy_mem_coordSpan_0_s A p q k
    have hc := card_support_boundedSlopeCoords_le
      (boundedSlopeCoords_mono (P₂ := p) (Q₂ := p + s) (by omega) (by omega) h0)
    nlinarith
  calc ∑ k ∈ Finset.range (s + 1), ((slopeAlg3Run A σ row p q k).1.support.card + 1)
      ≤ ∑ _k ∈ Finset.range (s + 1), (3 * (p + 1) * (p + s + 1)) := Finset.sum_le_sum hterm
    _ = (s + 1) * (3 * (p + 1) * (p + s + 1)) := by simp
    _ = 3 * (p + 1) * (s + 1) * (p + s + 1) := by ring

private lemma alg1Ops_of_le_one (A : Rˣ) (σ : R →+* R) {p q r s : ℤ}
    (h : (p * s - r * q).natAbs ≤ 1) : alg1Ops A σ p q r s = 1 := by
  unfold alg1Ops; split_ifs; rfl

private lemma alg1Space_of_le_one (A : Rˣ) (σ : R →+* R) {p q r s : ℤ}
    (h : (p * s - r * q).natAbs ≤ 1) : alg1Space A σ p q r s = 1 := by
  unfold alg1Space; split_ifs; rfl

private lemma alg1Ops_and_Space_le_of_pos {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q r s : ℤ) (hD : 1 ≤ (p * s - r * q).natAbs) :
    alg1Ops A σ p q r s ≤ 1300 * (p * s - r * q).natAbs ^ 6 ∧
    alg1Space A σ p q r s ≤ 1300 * (p * s - r * q).natAbs ^ 6 := by
  set D : ℕ := (p * s - r * q).natAbs
  have hD6_pos : 1 ≤ D ^ 6 := Nat.succ_le_of_lt (pow_pos hD 6)
  by_cases hle1 : D ≤ 1
  · rw [alg1Ops_of_le_one A σ hle1, alg1Space_of_le_one A σ hle1]
    exact ⟨by omega, by omega⟩
  · unfold alg1Ops alg1Space
    rw [ite_eq_right hle1, ite_eq_right hle1]
    have hD2 : 2 ≤ D := by omega
    have hspec := fastPreprocessSL2_spec (R := R) A p q r s
    dsimp only at hspec ⊢
    rcases hspec with ⟨_, hp₁_nn, hq₁_range, _, hdet_prod, _⟩
    set γ := fastPreprocessSL2 p q r s
    set p₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    set q₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    set s₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    set p₁ : ℕ := p₁Z.natAbs; set q₁ : ℕ := q₁Z.natAbs; set s₁ : ℕ := s₁Z.natAbs
    have hp₁_pos : 0 < p₁ := by
      by_contra h0; have hp0 : p₁ = 0 := by omega
      rw [hp0, zero_mul] at hdet_prod; omega
    have hs₁_pos : 0 < s₁ := by
      by_contra h0; have hs0 : s₁ = 0 := by omega
      rw [hs0, mul_zero] at hdet_prod; omega
    obtain ⟨hq₁Z_nn, hq₁Z_lt⟩ := hq₁_range (by omega : 0 < p₁Z)
    have hp₁_le : p₁ ≤ D := by
      change p₁ ≤ (p * s - r * q).natAbs; rw [← hdet_prod]
      exact Nat.le_mul_of_pos_right p₁ hs₁_pos
    have hs₁_le : s₁ ≤ D := by
      change s₁ ≤ (p * s - r * q).natAbs; rw [← hdet_prod]
      exact Nat.le_mul_of_pos_left s₁ hp₁_pos
    have hq₁_lt : q₁ < p₁ := by omega
    have hPQ_bounds : ∀ P Q : ℕ, P + 1 ≤ 2 * D → Q + 1 ≤ D →
        alg2TableOps A σ P Q ≤ 352 * D ^ 6 ∧ alg2TableSpace A σ P Q ≤ 12 * D ^ 6 := by
      intro P Q hP hQ
      have hPQ3 : (P + 1) ^ 3 * (Q + 1) ^ 3 ≤ 8 * D ^ 6 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left hP 3) (Nat.pow_le_pow_left hQ 3)).trans
          (by ring_nf; rfl)
      have hPQ2 : (P + 1) ^ 2 * (Q + 1) ^ 2 ≤ 4 * D ^ 6 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left hP 2) (Nat.pow_le_pow_left hQ 2)).trans
          (by calc (2 * D) ^ 2 * D ^ 2 = 4 * D ^ 4 := by ring
                _ ≤ 4 * D ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hD (by omega)))
      have ho := alg2TableOps_le hσA P Q
      have hs := alg2TableSpace_le hσA P Q
      exact ⟨by nlinarith, by nlinarith⟩
    by_cases hq0s1 : q₁ = 0 ∧ s₁ ≤ 1
    · rw [ite_eq_left hq0s1, ite_eq_left hq0s1]
      exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hq0s1, ite_eq_right hq0s1]
      set q₂ : ℕ := min q₁ (p₁ - q₁)
      have hq₂_half : q₂ ≤ p₁ / 2 := by dsimp [q₂]; omega
      have hq₂_le_p₁ : q₂ ≤ p₁ := hq₂_half.trans (Nat.div_le_self p₁ 2)
      have hD_sq_le_D6 : D ^ 2 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
      have hD_cu_le_D6 : D ^ 3 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
      by_cases hs1 : s₁ = 1
      · rw [ite_eq_left hs1, ite_eq_left hs1]
        obtain ⟨ho2, hs2⟩ := hPQ_bounds (max p₁ (q₂ + 2)) q₂ (by omega) (by omega)
        set c₂ := slopeAlg2Discrepancy A σ p₁ q₂
        set c₁ := if q₂ = q₁ then c₂ else slopeOpp σ c₂
        set cOut := slopeSL2 γ⁻¹ c₁
        have hc₂_bd : BoundedSlopeCoords D D c₂ := by
          have hc₂_0 : BoundedSlopeCoords (p₁ - 2) (q₂ - 1) c₂ := by
            rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg2Discrepancy hσA]
            exact discrepancy_mem_coordSpan_0_1 A p₁ q₂
          exact boundedSlopeCoords_mono (by omega) (by omega) hc₂_0
        have hc₂_card : c₂.support.card ≤ (D + 1) * (2 * D + 1) :=
          card_support_boundedSlopeCoords_le hc₂_bd
        have hc₁_card : c₁.support.card ≤ (D + 1) * (2 * D + 1) := by
          dsimp only [c₁]; split_ifs
          · exact hc₂_card
          · exact (card_support_slopeOpp_le σ c₂).trans hc₂_card
        have hcOut_card : cOut.support.card ≤ (D + 1) * (2 * D + 1) :=
          (card_support_slopeSL2_le γ⁻¹ c₁).trans hc₁_card
        have hc_poly_D2 : (D + 1) * (2 * D + 1) ≤ 6 * D ^ 2 := by
          calc (D + 1) * (2 * D + 1)
              ≤ (2 * D) * (3 * D) := Nat.mul_le_mul (by omega) (by omega)
            _ = 6 * D ^ 2 := by ring
        have hc₂_le_D2 : c₂.support.card ≤ 6 * D ^ 2 := hc₂_card.trans hc_poly_D2
        have hc₁_le_D2 : c₁.support.card ≤ 6 * D ^ 2 := hc₁_card.trans hc_poly_D2
        have hcOut_le_D2 : cOut.support.card ≤ 6 * D ^ 2 := hcOut_card.trans hc_poly_D2
        have hmt_bound : (slopeToMTCoords cOut).support.card ≤ 20 * D ^ 3 := by
          have hmt1 : (slopeToMTCoords cOut).support.card =
              (coordSL2 γ⁻¹ (slopeToMTCoords c₁)).support.card := by
            dsimp only [cOut]; rw [slopeToMTCoords_slopeSL2]
          have hcard_mt : (coordSL2 γ⁻¹ (slopeToMTCoords c₁)).support.card ≤
              (slopeToMTCoords c₁).support.card := by
            classical
            rw [coordSL2_def]
            exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le
          have hc₁_sp : evalSlope A c₁ = discrepancy A p₁ q₁ 0 1 := by
            dsimp only [c₁]; split_ifs with hqq
            · rw [evalSlope_slopeAlg2Discrepancy hσA, hqq]
            · rw [evalSlope_slopeOpp σ hσA, evalSlope_slopeAlg2Discrepancy hσA,
                opp_discrepancy σ hσA]
              have hqq2 : q₂ = p₁ - q₁ := by dsimp [q₂]; omega
              rw [hqq2, show (p₁ : ℤ) - ((p₁ - q₁ : ℕ) : ℤ) = (q₁ : ℤ) by omega]
          have hbd1 : BoundedSlopeCoords p₁ (q₁ + 1) c₁ := by
            have hc₁_0 : BoundedSlopeCoords (p₁ - 2) (q₁ - 1) c₁ := by
              rw [boundedSlopeCoords_iff_mem_coordSpan A, hc₁_sp]
              exact discrepancy_mem_coordSpan_0_1 A p₁ q₁
            exact boundedSlopeCoords_mono (by omega) (by omega) hc₁_0
          have h2 : min p₁ (q₁ + 1) / 2 + 1 ≤ 2 * D := by omega
          have h5 := (card_slopeToMTCoords_boundedSlopeCoords_le hbd1).trans
            (Nat.mul_le_mul hc₁_le_D2 h2)
          have h6 : 6 * D ^ 2 * (2 * D) = 12 * D ^ 3 := by ring
          rw [hmt1]
          exact hcard_mt.trans (h5.trans (by omega))
        have hcOut_d : cOut.support.card * (min p₁ (q₁ + s₁) + 1) + 1 ≤ 25 * D ^ 6 := by
          have h3 : min p₁ (q₁ + s₁) + 1 ≤ 3 * D := by omega
          have h4 : cOut.support.card * (min p₁ (q₁ + s₁) + 1) ≤ 18 * D ^ 3 :=
            (Nat.mul_le_mul hcOut_le_D2 h3).trans (by ring_nf; rfl)
          have h4' : 18 * D ^ 3 ≤ 18 * D ^ 6 := Nat.mul_le_mul_left 18 hD_cu_le_D6
          omega
        have hD2_pos : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD
        have hopp : (if q₂ = q₁ then 0 else c₂.support.card + 1) ≤ 7 * D ^ 2 := by
          split_ifs <;> omega
        have h1 : c₁.support.card + 1 ≤ 7 * D ^ 2 := by omega
        have h2 : cOut.support.card ≤ 6 * D ^ 6 :=
          hcOut_le_D2.trans (Nat.mul_le_mul_left 6 hD_sq_le_D6)
        have hmt6 : (slopeToMTCoords cOut).support.card ≤ 20 * D ^ 6 :=
          hmt_bound.trans (Nat.mul_le_mul_left 20 hD_cu_le_D6)
        have hopp6 : (if q₂ = q₁ then 0 else c₂.support.card + 1) ≤ 7 * D ^ 6 :=
          hopp.trans (Nat.mul_le_mul_left 7 hD_sq_le_D6)
        have hc16 : c₁.support.card + 1 ≤ 7 * D ^ 6 := h1.trans (Nat.mul_le_mul_left 7 hD_sq_le_D6)
        rw [ite_eq_left hs1]
        exact ⟨by linarith only [ho2, hopp6, hc16, hcOut_d],
          by linarith only [hs2, h2, hmt6, hD6_pos]⟩
      · rw [ite_eq_right hs1, ite_eq_right hs1]
        obtain ⟨ho2, hs2⟩ := hPQ_bounds (max p₁ (p₁ / 2 + 2)) (p₁ / 2) (by omega) (by omega)
        have hp1_le : p₁ + 1 ≤ 2 * D := by omega
        have hs1_le : s₁ + 1 ≤ 2 * D := by omega
        have hps1_le : p₁ + s₁ + 1 ≤ 3 * D := by omega
        have hloop_prod : (p₁ + 1) ^ 3 * (s₁ + 1) * (p₁ + s₁ + 1) ≤ 48 * D ^ 6 :=
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp1_le 3) hs1_le) hps1_le).trans
            (by calc (2 * D) ^ 3 * (2 * D) * (3 * D) = 48 * D ^ 5 := by ring
                  _ ≤ 48 * D ^ 6 := Nat.mul_le_mul_left 48 (Nat.pow_le_pow_right hD (by omega)))
        have hsp_prod : (p₁ + 1) * (s₁ + 1) * (p₁ + s₁ + 1) ≤ 12 * D ^ 6 :=
          (Nat.mul_le_mul (Nat.mul_le_mul hp1_le hs1_le) hps1_le).trans
            (by calc (2 * D) * (2 * D) * (3 * D) = 12 * D ^ 3 := by ring
                  _ ≤ 12 * D ^ 6 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_right hD (by omega)))
        have hops3 : alg3LoopOps A σ p₁ q₂ s₁ ≤ 768 * D ^ 6 := by
          calc alg3LoopOps A σ p₁ q₂ s₁
              ≤ 16 * ((p₁ + 1) ^ 3 * (s₁ + 1) * (p₁ + s₁ + 1)) := by
                simpa [mul_assoc] using alg3LoopOps_le hσA hq₂_le_p₁ s₁
            _ ≤ 16 * (48 * D ^ 6) := Nat.mul_le_mul_left 16 hloop_prod
            _ = 768 * D ^ 6 := by ring
        have hsp3 : alg3LoopSpace A σ p₁ q₂ s₁ ≤ 36 * D ^ 6 := by
          calc alg3LoopSpace A σ p₁ q₂ s₁
              ≤ 3 * ((p₁ + 1) * (s₁ + 1) * (p₁ + s₁ + 1)) := by
                simpa [mul_assoc] using alg3LoopSpace_le hσA hq₂_le_p₁ s₁
            _ ≤ 3 * (12 * D ^ 6) := Nat.mul_le_mul_left 3 hsp_prod
            _ = 36 * D ^ 6 := by ring
        set c₂ := slopeAlg3Discrepancy A σ p₁ q₂ s₁
        set c₁ := if q₂ = q₁ then c₂ else slopeOpp σ c₂
        set cOut := slopeSL2 γ⁻¹ c₁
        have hc₂_bd : BoundedSlopeCoords D (2 * D) c₂ := by
          have hc₂_0 : BoundedSlopeCoords (p₁ - 2) (q₂ + s₁ - 1) c₂ := by
            rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg3Discrepancy hσA]
            exact discrepancy_mem_coordSpan_0_s A p₁ q₂ s₁
          exact boundedSlopeCoords_mono (by omega) (by omega) hc₂_0
        have hc₂_card : c₂.support.card ≤ (D + 1) * (2 * (2 * D) + 1) :=
          card_support_boundedSlopeCoords_le hc₂_bd
        have hc₁_card : c₁.support.card ≤ (D + 1) * (2 * (2 * D) + 1) := by
          dsimp only [c₁]; split_ifs
          · exact hc₂_card
          · exact (card_support_slopeOpp_le σ c₂).trans hc₂_card
        have hcOut_card : cOut.support.card ≤ (D + 1) * (2 * (2 * D) + 1) :=
          (card_support_slopeSL2_le γ⁻¹ c₁).trans hc₁_card
        have hc_poly_D2 : (D + 1) * (2 * (2 * D) + 1) ≤ 10 * D ^ 2 := by
          calc (D + 1) * (2 * (2 * D) + 1)
              ≤ (2 * D) * (5 * D) := Nat.mul_le_mul (by omega) (by omega)
            _ = 10 * D ^ 2 := by ring
        have hc₂_le_D2 : c₂.support.card ≤ 10 * D ^ 2 := hc₂_card.trans hc_poly_D2
        have hc₁_le_D2 : c₁.support.card ≤ 10 * D ^ 2 := hc₁_card.trans hc_poly_D2
        have hcOut_le_D2 : cOut.support.card ≤ 10 * D ^ 2 := hcOut_card.trans hc_poly_D2
        have hmt_bound : (slopeToMTCoords cOut).support.card ≤ 30 * D ^ 3 := by
          have hmt1 : (slopeToMTCoords cOut).support.card =
              (coordSL2 γ⁻¹ (slopeToMTCoords c₁)).support.card := by
            dsimp only [cOut]; rw [slopeToMTCoords_slopeSL2]
          have hcard_mt : (coordSL2 γ⁻¹ (slopeToMTCoords c₁)).support.card ≤
              (slopeToMTCoords c₁).support.card := by
            classical
            rw [coordSL2_def]
            exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le
          have hc₁_sp : evalSlope A c₁ = discrepancy A p₁ q₁ 0 s₁ := by
            dsimp only [c₁]; split_ifs with hqq
            · rw [evalSlope_slopeAlg3Discrepancy hσA, hqq]
            · rw [evalSlope_slopeOpp σ hσA, evalSlope_slopeAlg3Discrepancy hσA,
                opp_discrepancy_s σ hσA]
              have hqq2 : q₂ = p₁ - q₁ := by dsimp [q₂]; omega
              rw [hqq2, show (p₁ : ℤ) - ((p₁ - q₁ : ℕ) : ℤ) = (q₁ : ℤ) by omega]
          have hbd1 : BoundedSlopeCoords D (2 * D) c₁ := by
            have hc₁_0 : BoundedSlopeCoords (p₁ - 2) (q₁ + s₁ - 1) c₁ := by
              rw [boundedSlopeCoords_iff_mem_coordSpan A, hc₁_sp]
              exact discrepancy_mem_coordSpan_0_s A p₁ q₁ s₁
            exact boundedSlopeCoords_mono (by omega) (by omega) hc₁_0
          have h2 : min D (2 * D) / 2 + 1 ≤ 2 * D := by omega
          have h5 := (card_slopeToMTCoords_boundedSlopeCoords_le hbd1).trans
            (Nat.mul_le_mul hc₁_le_D2 h2)
          have h6 : 10 * D ^ 2 * (2 * D) = 20 * D ^ 3 := by ring
          rw [hmt1]
          exact hcard_mt.trans (h5.trans (by omega))
        have hcOut_d : cOut.support.card * (min p₁ (q₁ + s₁) + 1) + 1 ≤ 35 * D ^ 6 := by
          have h3 : min p₁ (q₁ + s₁) + 1 ≤ 3 * D := by omega
          have h4 : cOut.support.card * (min p₁ (q₁ + s₁) + 1) ≤ 30 * D ^ 3 :=
            (Nat.mul_le_mul hcOut_le_D2 h3).trans (by ring_nf; rfl)
          have h4' : 30 * D ^ 3 ≤ 30 * D ^ 6 := Nat.mul_le_mul_left 30 hD_cu_le_D6
          linarith only [h4, h4', hD6_pos]
        have hD2_pos : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD
        have hopp : (if q₂ = q₁ then 0 else c₂.support.card + 1) ≤ 11 * D ^ 2 := by
          split_ifs <;> linarith only [hc₂_le_D2, hD2_pos]
        have h1 : c₁.support.card + 1 ≤ 11 * D ^ 2 := by linarith only [hc₁_le_D2, hD2_pos]
        have h2 : cOut.support.card ≤ 10 * D ^ 6 :=
          hcOut_le_D2.trans (Nat.mul_le_mul_left 10 hD_sq_le_D6)
        have hmt6 : (slopeToMTCoords cOut).support.card ≤ 30 * D ^ 6 :=
          hmt_bound.trans (Nat.mul_le_mul_left 30 hD_cu_le_D6)
        have hopp6 : (if q₂ = q₁ then 0 else c₂.support.card + 1) ≤ 11 * D ^ 6 :=
          hopp.trans (Nat.mul_le_mul_left 11 hD_sq_le_D6)
        have hc16 : c₁.support.card + 1 ≤ 11 * D ^ 6 :=
          h1.trans (Nat.mul_le_mul_left 11 hD_sq_le_D6)
        rw [ite_eq_right hs1]
        exact ⟨by linarith only [ho2, hops3, hopp6, hc16, hcOut_d],
          by linarith only [hs2, hsp3, h2, hmt6, hD6_pos]⟩

/-- There exists an explicit universal constant $C > 0$ (independent of $R$, $A$, $\sigma$, and
$(p, q, r, s)$) such that `fastAlg1Discrepancy` computes $D\binom{p\ r}{q\ s}$ in at most
$C (|ps - rq|^6 + 1)$ slope-term operations and space, after at most
$2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ Euclidean preprocessing steps. -/
theorem proposition_complexity :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] (A : Rˣ) (σ : R →+* R), σ A.val = (↑A⁻¹ : R) →
        ∀ p q r s : ℤ,
          let D : ℕ := (p * s - r * q).natAbs
          evalMT A (fastAlg1Discrepancy A σ p q r s) = discrepancy A p q r s ∧
          alg1Ops A σ p q r s ≤ C * (D ^ 6 + 1) ∧
          alg1Space A σ p q r s ≤ C * (D ^ 6 + 1) ∧
          fastEuclidSL2Steps r s ≤ 2 * Nat.log 2 (min r.natAbs s.natAbs + 1) + 4 := by
  refine ⟨1300, by omega, ?_⟩
  intro R _ A σ hσA p q r s
  dsimp only
  refine ⟨(fastAlg1Discrepancy_correct hσA p q r s).1, ?_, ?_, fastEuclidSL2Steps_le r s⟩
  · by_cases hD : 1 ≤ (p * s - r * q).natAbs
    · have h := (alg1Ops_and_Space_le_of_pos hσA p q r s hD).1
      omega
    · have h0 : (p * s - r * q).natAbs ≤ 1 := by omega
      unfold alg1Ops; rw [ite_eq_left h0]; omega
  · by_cases hD : 1 ≤ (p * s - r * q).natAbs
    · have h := (alg1Ops_and_Space_le_of_pos hσA p q r s hD).2
      omega
    · have h0 : (p * s - r * q).natAbs ≤ 1 := by omega
      unfold alg1Space; rw [ite_eq_left h0]; omega

/-- Homogeneous $O(|ps - rq|^6)$ time and space bound for `fastAlg1Discrepancy` when
$1 \le |ps - rq|$. -/
theorem proposition_complexity_pos :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] (A : Rˣ) (σ : R →+* R), σ A.val = (↑A⁻¹ : R) →
        ∀ p q r s : ℤ, 1 ≤ (p * s - r * q).natAbs →
          alg1Ops A σ p q r s ≤ C * (p * s - r * q).natAbs ^ 6 ∧
          alg1Space A σ p q r s ≤ C * (p * s - r * q).natAbs ^ 6 :=
  ⟨1300, by omega, fun A σ hσA p q r s hD ↦ alg1Ops_and_Space_le_of_pos hσA p q r s hD⟩

end Papers.arxiv_2405_20159
