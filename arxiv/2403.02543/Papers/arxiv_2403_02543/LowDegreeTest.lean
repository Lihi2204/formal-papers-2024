module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2403_02543.LineError
public import Papers.arxiv_2403_02543.LowDegreeBivariate
public import Papers.arxiv_2403_02543.PlaneGeometry
public import Papers.arxiv_2403_02543.PlaneSelfCorrect
public import Papers.arxiv_2403_02543.SliceAgreement

import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Friedl–Sudan Multivariate Lines-Point Low-Degree Test (Lemma `lemma:ldt`)

This module completes the proof of the Friedl–Sudan multivariate total-degree low-degree test for
all dimensions `n`, all degrees `d`, and all finite fields `F` satisfying `30000 * d < |F|` and
`linePointError f G ≤ 1 / 100`, using the 3-space slice extraction lemmas from
`SliceAgreement.lean`:

- `selfCorrect_line_deg_le`: two-step probabilistic selection showing `selfCorrect f d` agrees with
  a degree-`≤ d` polynomial on every affine line.
- `multivariate_ldt`: parameterized Friedl–Sudan LDT (`pointError ≤ (21 / 20) * linePointError`)
  for all `n, d : ℕ`.
- `affineLines`, `IsPolyOnLine`, `lemma_ldt`: exact geometric affine-line statement matching
  Lemma `lemma:ldt` (`pointError ≤ 4 * δ` for `0 < δ < 1 / 100`).

## Main results

* `Papers.arxiv_2403_02543.multivariate_ldt`: parameterized Friedl–Sudan LDT for all `n, d`.
* `Papers.arxiv_2403_02543.lemma_ldt`: Lemma `lemma:ldt` over geometric affine lines.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Polynomial
open scoped Polynomial.Bivariate BigOperators

/-! ### Linewise Degree `≤ d` of `selfCorrect` via Two-Step Slice Selection -/

private lemma eval_coeff_zero_eq_evalEval_zero {F : Type*} [Field F] (U : F[X][Y]) (a : F) :
    (U.coeff 0).eval a = U.evalEval a 0 := by
  rw [← eval_map_evalRingHom_slice U a 0, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map, Polynomial.coe_evalRingHom]

/-- Single-column disagreement average over `indepCompletions n F w₀` is at most `(22 / 1000) * q`.
-/
private theorem sliceBcol_avg_le {n d : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F)
    (x₀ : Fin n → F) {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) (a₀ : F) :
    (∑ vw ∈ indepCompletions n F w₀,
      (((sliceSY f G x₀ w₀ vw).filter fun c => (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw).card : ℝ)) ≤
    (22 / 1000 : ℝ) * (Fintype.card F : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hd_r : 30000 * (d : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) - (d : ℝ) := by linarith
  let Fstar : Finset F := Finset.univ.erase 0
  have hFstar_r : (Fstar.card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  let Bcol (vw : (Fin n → F) × (Fin n → F)) : ℕ :=
    ((sliceSY f G x₀ w₀ vw).filter fun c => (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw).card
  have hpt (vw : (Fin n → F) × (Fin n → F)) :
      ((q : ℝ) - (d : ℝ)) * (Bcol vw : ℝ) ≤
      (if GoodPlane f G (x₀ + a₀ • w₀) vw.1 vw.2 then
        (q : ℝ) ^ 2 * (21 / 20 : ℝ) *
          linePointError (planeF f (x₀ + a₀ • w₀) vw.1 vw.2)
            (planeG G (x₀ + a₀ • w₀) vw.1 vw.2)
      else 0) +
      ∑ c ∈ Fstar, if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
        ((Finset.univ.filter fun b : F =>
          f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
            MvPolynomial.eval (Fin.cases a₀ fun _ => b)
              (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
      else 0 := by
    by_cases hg0 : GoodPlane f G (x₀ + a₀ • w₀) vw.1 vw.2
    · simp only [hg0, ↓reduceIte]
      have hnat : (q - d) * Bcol vw ≤
          (Finset.univ.filter fun z : Fin 2 → F =>
            planeF f (x₀ + a₀ • w₀) vw.1 vw.2 z ≠
              MvPolynomial.eval z (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)).card +
          ∑ c ∈ sliceSY f G x₀ w₀ vw, (Finset.univ.filter fun b : F =>
            f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
              MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card := by
        calc (q - d) * Bcol vw
            = ∑ _c ∈ (sliceSY f G x₀ w₀ vw).filter (fun c =>
                (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw), (q - d) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ c ∈ (sliceSY f G x₀ w₀ vw).filter (fun c => (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw),
                ((Finset.univ.filter fun b : F =>
                  f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases b fun _ => c)
                      (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)).card +
                (Finset.univ.filter fun b : F =>
                  f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card) :=
              Finset.sum_le_sum fun c hc =>
                line_disagreement_le hd hG hq x₀ w₀ vw a₀ c (Finset.mem_filter.mp hc).2
          _ ≤ ∑ c ∈ sliceSY f G x₀ w₀ vw,
                ((Finset.univ.filter fun b : F =>
                  f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases b fun _ => c)
                      (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)).card +
                (Finset.univ.filter fun b : F =>
                  f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (∑ c ∈ sliceSY f G x₀ w₀ vw, (Finset.univ.filter fun b : F =>
                f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                  MvPolynomial.eval (Fin.cases b fun _ => c)
                    (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)).card) +
              (∑ c ∈ sliceSY f G x₀ w₀ vw, (Finset.univ.filter fun b : F =>
                f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                  MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                    (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card) :=
              Finset.sum_add_distrib
          _ ≤ _ := Nat.add_le_add_right (by
              calc _ ≤ ∑ c : F, (Finset.univ.filter fun b : F =>
                        f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                          MvPolynomial.eval (Fin.cases b fun _ => c)
                            (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)).card :=
                      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                _ = _ := by
                    simp only [Finset.card_filter]
                    rw [← Fintype.sum_prod_type (fun p : F × F =>
                      if f (x₀ + a₀ • w₀ + p.2 • vw.1 + p.1 • vw.2) ≠
                        MvPolynomial.eval (Fin.cases p.2 fun _ => p.1)
                          (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2) then 1 else 0)]
                    let e2 : F × F ≃ (Fin 2 → F) :=
                      { toFun := fun p => Fin.cases p.2 fun _ => p.1
                        invFun := fun z => (z 1, z 0)
                        left_inv := fun ⟨_, _⟩ => rfl
                        right_inv := fun z => by ext i; fin_cases i <;> rfl }
                    refine Fintype.sum_equiv e2 _ _ fun ⟨c, b⟩ => ?_
                    have hpt' : x₀ + a₀ • w₀ + b • vw.1 + c • vw.2 =
                        planeMap (x₀ + a₀ • w₀) vw.1 vw.2 (Fin.cases b fun _ => c) := by
                      ext i
                      have h0 : (Fin.cases b (fun _ => c) : Fin 2 → F) 0 = b := rfl
                      have h1 : (Fin.cases b (fun _ => c) : Fin 2 → F) 1 = c := rfl
                      simp only [planeMap_apply, h0, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    dsimp only [e2, Equiv.coe_fn_mk, planeF_apply]; rw [hpt']
                    exact if_congr Iff.rfl rfl rfl) _
      have hcast : ((q : ℝ) - (d : ℝ)) * (Bcol vw : ℝ) ≤
          (q : ℝ) ^ 2 * pointError (planeF f (x₀ + a₀ • w₀) vw.1 vw.2)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)) +
          ∑ c ∈ Fstar, if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
            ((Finset.univ.filter fun b : F =>
              f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                  (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
          else 0 := by
        have h1 : (((q - d) * Bcol vw : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : d ≤ q)] at h1; push_cast at h1
        have hpe : ((Finset.univ.filter fun z : Fin 2 → F =>
            planeF f (x₀ + a₀ • w₀) vw.1 vw.2 z ≠
              MvPolynomial.eval z (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)).card : ℝ) =
            (q : ℝ) ^ 2 * pointError (planeF f (x₀ + a₀ • w₀) vw.1 vw.2)
              (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2)) := by
          rw [pointError_eq_card_div]; dsimp only [q]; rw [mul_div_cancel₀ _ (by positivity)]
        have hs : (∑ c ∈ sliceSY f G x₀ w₀ vw, ((Finset.univ.filter fun b : F =>
            f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
              MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)) =
            ∑ c ∈ Fstar, if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
              ((Finset.univ.filter fun b : F =>
                f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                  MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                    (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ) else 0 := by
          rw [sliceSY_eq, Finset.sum_filter]
        linarith
      have hspec := (planePoly_spec hd hG hq hg0).2
      nlinarith [pow_pos hq_pos 2]
    · simp only [hg0, ↓reduceIte, zero_add]
      have hzero : Bcol vw = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ hac
        have haS : a₀ ∈ sliceSX f G x₀ w₀ vw :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hac).1).1
        exact hg0 (Finset.mem_filter.mp haS).2
      rw [hzero, Nat.cast_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exacts [Nat.cast_nonneg _, le_rfl]
  have hsum_all :
      ((q : ℝ) - (d : ℝ)) * (∑ vw ∈ indepCompletions n F w₀, (Bcol vw : ℝ)) ≤
      (q : ℝ) ^ 2 * (21 / 20 : ℝ) * (2022 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ vw ∈ indepCompletions n F w₀, ((q : ℝ) - (d : ℝ)) * (Bcol vw : ℝ)
        ≤ (∑ vw ∈ indepCompletions n F w₀, if GoodPlane f G (x₀ + a₀ • w₀) vw.1 vw.2 then
            (q : ℝ) ^ 2 * (21 / 20 : ℝ) *
              linePointError (planeF f (x₀ + a₀ • w₀) vw.1 vw.2)
                (planeG G (x₀ + a₀ • w₀) vw.1 vw.2)
          else 0) +
          (∑ vw ∈ indepCompletions n F w₀, ∑ c ∈ Fstar, if GoodPlane f G (x₀ +
            c • vw.2) w₀ vw.1 then
            ((Finset.univ.filter fun b : F =>
              f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                  (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
          else 0) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun vw _ => hpt vw
      _ ≤ (q : ℝ) ^ 2 * (21 / 20 : ℝ) *
            ((1012 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ)) +
          ((q : ℝ) - 1) * ((q : ℝ) * (21 / 20 : ℝ) * (101 / 10000 : ℝ) *
            ((indepCompletions n F w₀).card : ℝ)) := by
          refine add_le_add ?_ ?_
          · calc _ ≤ ∑ vw ∈ indepCompletions n F w₀, (q : ℝ) ^ 2 * (21 / 20 : ℝ) *
                    linePointError (planeF f (x₀ + a₀ • w₀) vw.1 vw.2)
                      (planeG G (x₀ + a₀ • w₀) vw.1 vw.2) :=
                  Finset.sum_le_sum fun vw _ => by
                    split_ifs
                    · exact le_rfl
                    · exact mul_nonneg (by positivity) (linePointError_nonneg _ _)
              _ = (q : ℝ) ^ 2 * (21 / 20 : ℝ) * ∑ vw ∈ indepCompletions n F w₀,
                    linePointError (planeF f (x₀ + a₀ • w₀) vw.1 vw.2)
                      (planeG G (x₀ + a₀ • w₀) vw.1 vw.2) := (Finset.mul_sum _ _ _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left (slice_vert_lpe_le hn hδ hq_big x₀ hw₀ a₀)
                  (by positivity)
          · rw [Finset.sum_comm]
            calc _ ≤ ∑ _c ∈ Fstar, (q : ℝ) * (21 / 20 : ℝ) * (101 / 10000 : ℝ) *
                    ((indepCompletions n F w₀).card : ℝ) :=
                  Finset.sum_le_sum fun c hc =>
                    sum_indepCompletions_horiz_slice_err_le hn hd hG hδ hq x₀ hw₀ a₀
                      (Finset.mem_erase.mp hc).1
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hFstar_r]
      _ ≤ _ := by nlinarith [pow_pos hq_pos 2]
  have hcomp : ((q : ℝ) - (d : ℝ)) * (∑ vw ∈ indepCompletions n F w₀, (Bcol vw : ℝ)) ≤
      ((q : ℝ) - (d : ℝ)) * ((22 / 1000 : ℝ) * (q : ℝ) * ((indepCompletions n F w₀).card : ℝ)) := by
    have : (q : ℝ) ^ 2 * (21 / 20 : ℝ) * (2022 / 100000 : ℝ) ≤
        ((q : ℝ) - (d : ℝ)) * ((22 / 1000 : ℝ) * (q : ℝ)) := by nlinarith
    nlinarith
  exact le_of_mul_le_mul_left hcomp hqd_pos

private theorem selfCorrect_line_deg_le {n d : ℕ} (hn : 3 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F)
    (x₀ w₀ : Fin n → F) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ a : F, selfCorrect f d (x₀ + a • w₀) = p.eval a := by
  classical
  by_cases hw₀ : w₀ = 0
  · subst hw₀
    exact ⟨Polynomial.C (selfCorrect f d x₀), by simp, fun _ => by simp⟩
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hd_r : 30000 * (d : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set T := indepCompletions n F w₀
  have hqn_ge_q3 : q ^ 3 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hqn_gtq2 : q ^ 2 < q ^ n :=
    (Nat.pow_lt_pow_right (by omega) (by norm_num : 2 < 3)).trans_le hqn_ge_q3
  have hqn_gtq : q < q ^ n := by
    calc q = q ^ 1 := (pow_one _).symm
      _ < q ^ 2 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      _ < q ^ n := hqn_gtq2
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    rw [card_indepCompletions hn hw₀]
    exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hqn_gtq) (Nat.sub_pos_of_lt hqn_gtq2)
  have hW_avg := sliceW_avg_le hn hd hG hδ hq x₀ hw₀
  -- Step 1: pick ONE `(v₁*, v₂*) ∈ T` with `sliceW ≤ 46 / 100` and `< 0.32 q` bad matching planes.
  have hstep1_ex : ∃ vw ∈ T, sliceW f G d x₀ w₀ vw ≤ 46 / 100 ∧
      (((Finset.univ.filter fun a : F =>
        ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) < (32 / 100 : ℝ) * (q : ℝ)) := by
    let E1 := T.filter fun vw => 46 / 100 < sliceW f G d x₀ w₀ vw
    let E2 := T.filter fun vw =>
      (32 / 100 : ℝ) * (q : ℝ) ≤
        ((Finset.univ.filter fun a : F =>
          ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ)
    have hE1 : (46 / 100 : ℝ) * (E1.card : ℝ) ≤ (215 / 1000 : ℝ) * (T.card : ℝ) := by
      calc (46 / 100 : ℝ) * (E1.card : ℝ)
          = ∑ _vw ∈ E1, (46 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ vw ∈ E1, sliceW f G d x₀ w₀ vw :=
            Finset.sum_le_sum fun vw hvw => (Finset.mem_filter.mp hvw).2.le
        _ ≤ ∑ vw ∈ T, sliceW f G d x₀ w₀ vw :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun vw _ _ => sliceW_nonneg f G d x₀ w₀ vw
        _ ≤ _ := hW_avg
    have hE2 : (32 / 100 : ℝ) * (q : ℝ) * (E2.card : ℝ) ≤
        (1642 / 10000 : ℝ) * (q : ℝ) * (T.card : ℝ) := by
      calc (32 / 100 : ℝ) * (q : ℝ) * (E2.card : ℝ)
          = ∑ _vw ∈ E2, (32 / 100 : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ vw ∈ E2, ((Finset.univ.filter fun a : F =>
              ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) :=
            Finset.sum_le_sum fun vw hvw => (Finset.mem_filter.mp hvw).2
        _ ≤ ∑ vw ∈ T, ((Finset.univ.filter fun a : F =>
              ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _
        _ = ∑ a : F, ((T.filter fun vw =>
              ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) := by
            simp_rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_comm
        _ ≤ ∑ _a : F, (1642 / 10000 : ℝ) * (T.card : ℝ) :=
            Finset.sum_le_sum fun a _ => slice_vert_match_le hn hd hG hδ hq x₀ hw₀ a
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hE2' : (32 / 100 : ℝ) * (E2.card : ℝ) ≤ (1642 / 10000 : ℝ) * (T.card : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hq_pos
    have hlt : ((E1 ∪ E2).card : ℝ) < (T.card : ℝ) := by
      have hu : ((E1 ∪ E2).card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by
        exact_mod_cast Finset.card_union_le E1 E2
      linarith
    have hne : (T \ (E1 ∪ E2)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsub : E1 ∪ E2 ⊆ T :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hlt_nat : (E1 ∪ E2).card < T.card := by exact_mod_cast hlt
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨vw, hvw⟩ := hne
    have hvwT := (Finset.mem_sdiff.mp hvw).1
    have hnot := (Finset.mem_sdiff.mp hvw).2
    refine ⟨vw, hvwT, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvwT, hgt⟩))
    · by_contra hge; push Not at hge
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvwT, hge⟩))
  obtain ⟨vwstar, _, hWstar, hbadMatch_star⟩ := hstep1_ex
  obtain ⟨Ustar, _, _, hUstarX, _, _, _, hbadA_star, _⟩ :=
    slicePS_extract hd hG hq x₀ w₀ vwstar (hWstar.trans (by norm_num))
  let pstar : Polynomial F := Ustar.coeff 0
  let M : Finset F := Finset.univ.filter fun a : F => selfCorrect f d (x₀ + a • w₀) = pstar.eval a
  have hM_card : (525 / 1000 : ℝ) * (q : ℝ) ≤ (M.card : ℝ) := by
    let Amatch := Finset.univ.filter fun a : F => GoodPlaneMatch f G d (x₀ +
      a • w₀) vwstar.1 vwstar.2
    have hAmatch_r : (68 / 100 : ℝ) * (q : ℝ) ≤ (Amatch.card : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vwstar.1 vwstar.2)
      rw [Finset.card_univ] at htot
      have hc : (Amatch.card : ℝ) + ((Finset.univ.filter fun a : F =>
          ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vwstar.1 vwstar.2).card : ℝ) = (q : ℝ) := by
        exact_mod_cast htot
      linarith only [hc, hbadMatch_star]
    have hsub : Amatch ⊆ M ∪ ((sliceSX f G x₀ w₀ vwstar).filter fun a =>
        Ustar.evalEval a 0 ≠
          MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vwstar.1 vwstar.2)) := by
      intro a ha
      have hm := (Finset.mem_filter.mp ha).2
      by_cases heq : Ustar.evalEval a 0 =
          MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vwstar.1 vwstar.2)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [show pstar.eval a =
              Ustar.evalEval a 0 from eval_coeff_zero_eq_evalEval_zero Ustar a,
              heq, hm.2]⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, heq⟩)
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal : (Amatch.card : ℝ) ≤ (M.card : ℝ) +
        (((sliceSX f G x₀ w₀ vwstar).filter fun a =>
          Ustar.evalEval a 0 ≠
            MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vwstar.1 vwstar.2)).card : ℝ) := by
      exact_mod_cast hnat
    have hbadA_star' :
        (((sliceSX f G x₀ w₀ vwstar).filter fun a =>
          Ustar.evalEval a 0 ≠
            MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vwstar.1 vwstar.2)).card : ℝ) ≤
        (155 / 1000 : ℝ) * (q : ℝ) := hbadA_star
    linarith only [hAmatch_r, hreal, hbadA_star']
  -- Step 2: prove `selfCorrect f d (x₀ + a₀ • w₀) = pstar.eval a₀` for every `a₀ ∈ F`.
  refine ⟨pstar, hUstarX 0, fun a₀ => ?_⟩
  let Bcol (vw : (Fin n → F) × (Fin n → F)) : ℕ :=
    ((sliceSY f G x₀ w₀ vw).filter fun c => (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw).card
  have hBcol_avg := sliceBcol_avg_le hn hd hG hδ hq x₀ hw₀ a₀
  have hstep2_ex : ∃ vw ∈ T,
      sliceW f G d x₀ w₀ vw ≤ 47 / 100 ∧
      GoodPlaneMatch f G d (x₀ + a₀ • w₀) vw.1 vw.2 ∧
      (Bcol vw : ℝ) < (29 / 100 : ℝ) * (q : ℝ) ∧
      ((M.filter fun a => ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) <
        (679 / 1000 : ℝ) * (M.card : ℝ) := by
    let F1 := T.filter fun vw => 47 / 100 < sliceW f G d x₀ w₀ vw
    let F2 := T.filter fun vw => ¬ GoodPlaneMatch f G d (x₀ + a₀ • w₀) vw.1 vw.2
    let F3 := T.filter fun vw => (29 / 100 : ℝ) * (q : ℝ) ≤ (Bcol vw : ℝ)
    let F4 := T.filter fun vw =>
      (679 / 1000 : ℝ) * (M.card : ℝ) ≤
        ((M.filter fun a => ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ)
    have hF1 : (47 / 100 : ℝ) * (F1.card : ℝ) ≤ (215 / 1000 : ℝ) * (T.card : ℝ) := by
      calc (47 / 100 : ℝ) * (F1.card : ℝ)
          = ∑ _vw ∈ F1, (47 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ vw ∈ F1, sliceW f G d x₀ w₀ vw :=
            Finset.sum_le_sum fun vw hvw => (Finset.mem_filter.mp hvw).2.le
        _ ≤ ∑ vw ∈ T, sliceW f G d x₀ w₀ vw :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun vw _ _ => sliceW_nonneg f G d x₀ w₀ vw
        _ ≤ _ := hW_avg
    have hF2 : (F2.card : ℝ) ≤ (1642 / 10000 : ℝ) * (T.card : ℝ) :=
      slice_vert_match_le hn hd hG hδ hq x₀ hw₀ a₀
    have hF3 : (29 / 100 : ℝ) * (F3.card : ℝ) ≤ (22 / 1000 : ℝ) * (T.card : ℝ) := by
      have h1 : (29 / 100 : ℝ) * (q : ℝ) * (F3.card : ℝ) ≤
          (22 / 1000 : ℝ) * (q : ℝ) * (T.card : ℝ) := by
        calc (29 / 100 : ℝ) * (q : ℝ) * (F3.card : ℝ)
            = ∑ _vw ∈ F3, (29 / 100 : ℝ) * (q : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ vw ∈ F3, (Bcol vw : ℝ) :=
            Finset.sum_le_sum fun vw hvw => (Finset.mem_filter.mp hvw).2
          _ ≤ ∑ vw ∈ T, (Bcol vw : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
          _ ≤ _ := hBcol_avg
      exact le_of_mul_le_mul_right (by linarith) hq_pos
    have hM_pos : (0 : ℝ) < (M.card : ℝ) := by linarith
    have hF4 : (679 / 1000 : ℝ) * (F4.card : ℝ) ≤ (1642 / 10000 : ℝ) * (T.card : ℝ) := by
      have h1 : (679 / 1000 : ℝ) * (M.card : ℝ) * (F4.card : ℝ) ≤
          (1642 / 10000 : ℝ) * (M.card : ℝ) * (T.card : ℝ) := by
        calc (679 / 1000 : ℝ) * (M.card : ℝ) * (F4.card : ℝ)
            = ∑ _vw ∈ F4, (679 / 1000 : ℝ) * (M.card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ vw ∈ F4, ((M.filter fun a =>
                ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) :=
              Finset.sum_le_sum fun vw hvw => (Finset.mem_filter.mp hvw).2
          _ ≤ ∑ vw ∈ T, ((M.filter fun a =>
                ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Nat.cast_nonneg _
          _ = ∑ a ∈ M, ((T.filter fun vw =>
                ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) := by
              simp_rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_comm
          _ ≤ ∑ _a ∈ M, (1642 / 10000 : ℝ) * (T.card : ℝ) :=
              Finset.sum_le_sum fun a _ => slice_vert_match_le hn hd hG hδ hq x₀ hw₀ a
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      exact le_of_mul_le_mul_right (by linarith) hM_pos
    have hlt : ((F1 ∪ F2 ∪ F3 ∪ F4).card : ℝ) < (T.card : ℝ) := by
      have hu : ((F1 ∪ F2 ∪ F3 ∪ F4).card : ℝ) ≤
          (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) + (F4.card : ℝ) := by
        have hnat : (F1 ∪ F2 ∪ F3 ∪ F4).card ≤ F1.card + F2.card + F3.card + F4.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
        exact_mod_cast hnat
      linarith only [hu, hF1, hF2, hF3, hF4, hT_pos]
    have hsubT : F1 ∪ F2 ∪ F3 ∪ F4 ⊆ T :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hne : (T \ (F1 ∪ F2 ∪ F3 ∪ F4)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hlt_nat : (F1 ∪ F2 ∪ F3 ∪ F4).card < T.card := by exact_mod_cast hlt
      rw [Finset.card_sdiff_of_subset hsubT]; omega
    obtain ⟨vw, hvw⟩ := hne
    have hvwT := (Finset.mem_sdiff.mp hvw).1
    have hnot := (Finset.mem_sdiff.mp hvw).2
    refine ⟨vw, hvwT, ?_, ?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hvwT, hgt⟩))))
    · by_contra hng
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hvwT, hng⟩))))
    · by_contra hge; push Not at hge
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hvwT, hge⟩)))
    · by_contra hge; push Not at hge
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvwT, hge⟩))
  obtain ⟨vw, _, hWvw, hmatch0, hBcol_lt, hMbad_lt⟩ := hstep2_ex
  obtain ⟨U, badRows, hUY, hUX, hbr_sub, hbr_card, hagreeR, hbadA_vw, hSY_vw⟩ :=
    slicePS_extract hd hG hq x₀ w₀ vw hWvw
  have hU0_eq_pstar : U.coeff 0 = pstar := by
    let goodM : Finset F :=
      (M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).filter fun a =>
        U.evalEval a 0 = MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)
    have hgoodM_gt_d : d < goodM.card := by
      have htotM := Finset.card_filter_add_card_filter_not (s := M)
        (fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2)
      have hMgood_r : (321 / 1000 : ℝ) * (M.card : ℝ) <
          ((M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) := by
        have hc : ((M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) +
            ((M.filter fun a => ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) =
            (M.card : ℝ) := by exact_mod_cast htotM
        linarith only [hc, hMbad_lt]
      have hsub_bad :
          ((M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).filter fun a =>
            U.evalEval a 0 ≠ MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)) ⊆
          (sliceSX f G x₀ w₀ vw).filter fun a =>
            U.evalEval a 0 ≠ MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2) := by
        intro a ha
        have hm := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm.1).2.1⟩, hm.2⟩
      have htot2 := Finset.card_filter_add_card_filter_not
        (s := M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2)
        (fun a => U.evalEval a 0 = MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))
      have hbad2_r :
          (((M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).filter fun a =>
            ¬ U.evalEval a 0 =
              MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card : ℝ) ≤
          (155 / 1000 : ℝ) * (q : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_bad)).trans hbadA_vw
      have htot2_r : (goodM.card : ℝ) +
          (((M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).filter fun a =>
            ¬ U.evalEval a 0 =
              MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card : ℝ) =
          ((M.filter fun a => GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) := by
        exact_mod_cast htot2
      have hlt_r : (d : ℝ) < (goodM.card : ℝ) := by nlinarith
      exact_mod_cast hlt_r
    by_contra hne
    have hsub_ne : U.coeff 0 - pstar ≠ 0 := sub_ne_zero.mpr hne
    have hroots : goodM.card ≤ (U.coeff 0 - pstar).natDegree := by
      refine Polynomial.card_le_degree_of_subset_roots fun a ha => ?_
      have hm := Finset.mem_filter.mp ha
      have hm1 := Finset.mem_filter.mp hm.1
      have haM := (Finset.mem_filter.mp hm1.1).2
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
        eval_coeff_zero_eq_evalEval_zero, hm.2, hm1.2.2, haM]
    have hdeg : (U.coeff 0 - pstar).natDegree ≤ d :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hUX 0) (hUstarX 0))
    omega
  have hUa0_eq :
      U.evalEval a₀ 0 = MvPolynomial.eval 0 (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2) := by
    let pU : Polynomial F := U.map (Polynomial.evalRingHom a₀)
    let pQ : Polynomial F :=
      (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2).restrictAffineLine 0 (Fin.cases 0 fun _ => 1)
    have hpQ_ev (c : F) : pQ.eval c =
        MvPolynomial.eval (Fin.cases 0 fun _ => c) (planePoly f G d (x₀ + a₀ • w₀) vw.1 vw.2) := by
      dsimp only [pQ]; rw [MvPolynomial.eval_restrictAffineLine]
      refine congrArg (fun z => MvPolynomial.eval z _) ?_
      ext i; fin_cases i
      · change (0 : F) + c * 0 = 0; ring
      · change (0 : F) + c * 1 = c; ring
    have hpU_eq_pQ : pU = pQ := by
      by_contra hne
      have hsub_ne : pU - pQ ≠ 0 := sub_ne_zero.mpr hne
      let goodC : Finset F :=
        (sliceSY f G x₀ w₀ vw \ badRows).filter fun c => (a₀, c) ∉ sliceB3D f G d x₀ w₀ vw
      have hgoodC_gt_d : d < goodC.card := by
        have htot := Finset.card_filter_add_card_filter_not (s := sliceSY f G x₀ w₀ vw \ badRows)
          (fun c => (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw)
        have hsub : ((sliceSY f G x₀ w₀ vw \ badRows).filter fun c =>
              (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw) ⊆
            (sliceSY f G x₀ w₀ vw).filter fun c => (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        have hle_bcol : (((sliceSY f G x₀ w₀ vw \ badRows).filter fun c =>
              (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw).card : ℝ) ≤ (Bcol vw : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hsdiff : (sliceSY f G x₀ w₀ vw \ badRows).card =
            (sliceSY f G x₀ w₀ vw).card - badRows.card := Finset.card_sdiff_of_subset hbr_sub
        have hbr_le_r : (badRows.card : ℝ) ≤ (22 / 100 : ℝ) * (q : ℝ) := by
          have : 100 * (22 * q / 100) ≤ 22 * q := by omega
          have hc : ((100 * (22 * q / 100) : ℕ) : ℝ) ≤ ((22 * q : ℕ) : ℝ) := Nat.cast_le.mpr this
          have h1 : (badRows.card : ℝ) ≤ ((22 * q / 100 : ℕ) : ℝ) := Nat.cast_le.mpr hbr_card
          push_cast at hc; linarith
        have hsdiff_r : ((sliceSY f G x₀ w₀ vw \ badRows).card : ℝ) =
            ((sliceSY f G x₀ w₀ vw).card : ℝ) - (badRows.card : ℝ) := by
          rw [hsdiff, Nat.cast_sub (Finset.card_le_card hbr_sub)]
        have htot_r : (((sliceSY f G x₀ w₀ vw \ badRows).filter fun c =>
              (a₀, c) ∈ sliceB3D f G d x₀ w₀ vw).card : ℝ) +
            (goodC.card : ℝ) = ((sliceSY f G x₀ w₀ vw \ badRows).card : ℝ) := by
          exact_mod_cast htot
        have hlt_r : (d : ℝ) < (goodC.card : ℝ) := by linarith
        exact_mod_cast hlt_r
      have hroots : goodC.card ≤ (pU - pQ).natDegree := by
        refine Polynomial.card_le_degree_of_subset_roots fun c hc => ?_
        have hcm := Finset.mem_filter.mp hc
        have hcS : c ∈ sliceSY f G x₀ w₀ vw := (Finset.mem_sdiff.mp hcm.1).1
        have hcNotBr : c ∉ badRows := (Finset.mem_sdiff.mp hcm.1).2
        rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
          eval_map_evalRingHom_slice, hagreeR c hcS hcNotBr a₀, hpQ_ev]
        by_contra hne_v
        exact hcm.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch0.1⟩, hcS⟩, ⟨0, fun h => hne_v h.symm⟩⟩)
      have hdeg : (pU - pQ).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_map_le.trans hUY)
          ((MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
            (planePoly_spec hd hG hq hmatch0.1).1))
      omega
    have := congrArg (Polynomial.eval 0) hpU_eq_pQ
    rw [eval_map_evalRingHom_slice, hpQ_ev] at this
    have hz : (Fin.cases (0 : F) fun _ => (0 : F)) = (0 : Fin 2 → F) := by
      ext i; fin_cases i <;> rfl
    rwa [hz] at this
  rw [← hU0_eq_pstar, eval_coeff_zero_eq_evalEval_zero, hUa0_eq, hmatch0.2]

/-! ### Main Friedl–Sudan Low-Degree Test (All `n`, All `d`) -/

/-- **Parameterized Friedl–Sudan Multivariate Low-Degree Test**: for any dimension `n`, degree `d`,
finite field `F` with `30000 * d < |F|`, function `f : F^n → F`, and degree-`≤ d` line table `G`
with `linePointError f G ≤ 1 / 100`, there exists an `n`-variate polynomial `h` of total degree
`≤ d` with `pointError f h ≤ 4 * linePointError f G`. -/
theorem multivariate_ldt {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F) :
    ∃ h : MvPolynomial (Fin n) F,
      h.totalDegree ≤ d ∧
      pointError f (fun z => MvPolynomial.eval z h) ≤ 4 * linePointError f G := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases n with _ | m
    · refine ⟨MvPolynomial.C (f Fin.elim0), by simp, ?_⟩
      have h0 : pointError f (fun z => MvPolynomial.eval z (MvPolynomial.C (f Fin.elim0))) = 0 := by
        rw [pointError_eq_card_div]
        have he : (Finset.univ.filter fun z : Fin 0 → F =>
            f z ≠ MvPolynomial.eval z (MvPolynomial.C (f Fin.elim0))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z _; simp only [MvPolynomial.eval_C, not_not]
          congr 1; ext i; exact Fin.elim0 i
        rw [he, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [h0]; exact mul_nonneg (by norm_num) (linePointError_nonneg f G)
    · exact ldt_zero_degree (Nat.succ_pos m) f G hG le_rfl
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  match n with
  | 0 =>
    refine ⟨MvPolynomial.C (f Fin.elim0), by simp, ?_⟩
    have h0 : pointError f (fun z => MvPolynomial.eval z (MvPolynomial.C (f Fin.elim0))) = 0 := by
      rw [pointError_eq_card_div]
      have he : (Finset.univ.filter fun z : Fin 0 → F =>
          f z ≠ MvPolynomial.eval z (MvPolynomial.C (f Fin.elim0))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _; simp only [MvPolynomial.eval_C, not_not]
        congr 1; ext i; exact Fin.elim0 i
      rw [he, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [h0]; exact mul_nonneg (by norm_num) (linePointError_nonneg f G)
  | 1 =>
    have hnd_ne : (nonzeroDirs 1 F).Nonempty :=
      ⟨fun _ => 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => one_ne_zero (congrFun h 0)⟩⟩
    have hprod_ne : ((Finset.univ : Finset (Fin 1 → F)) ×ˢ nonzeroDirs 1 F).Nonempty :=
      Finset.univ_nonempty.product hnd_ne
    obtain ⟨uv, huv_mem, huv_min⟩ := Finset.exists_min_image
      ((Finset.univ : Finset (Fin 1 → F)) ×ˢ nonzeroDirs 1 F)
      (fun p => (Finset.univ.filter fun t : F => f (p.1 + t • p.2) ≠ (G p.1 p.2).eval t).card)
      hprod_ne
    have hv0 : uv.2 0 ≠ 0 := fun h0 =>
      (Finset.mem_filter.mp (Finset.mem_product.mp huv_mem).2).2
        (by ext i; rw [Fin.eq_zero i]; exact h0)
    let p : Polynomial F :=
      (G uv.1 uv.2).comp (Polynomial.C (uv.2 0)⁻¹ * (Polynomial.X - Polynomial.C (uv.1 0)))
    have hp_deg : p.natDegree ≤ d := by
      calc p.natDegree
          ≤ (G uv.1 uv.2).natDegree *
              (Polynomial.C (uv.2 0)⁻¹ * (Polynomial.X - Polynomial.C (uv.1 0))).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul (hG _ _) (Polynomial.natDegree_mul_le.trans (by simp))
        _ = d := mul_one d
    let h : MvPolynomial (Fin 1) F := Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p
    have hh_deg : h.totalDegree ≤ d := by
      dsimp only [h]
      rw [Polynomial.aeval_eq_sum_range]
      refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
      have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
    have hh_ev (z : Fin 1 → F) : MvPolynomial.eval z h = p.eval (z 0) := by
      dsimp only [h]
      rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine ⟨h, hh_deg, ?_⟩
    have hcard_eq :
        (Finset.univ.filter fun z : Fin 1 → F => f z ≠ MvPolynomial.eval z h).card =
        (Finset.univ.filter fun t : F => f (uv.1 + t • uv.2) ≠ (G uv.1 uv.2).eval t).card := by
      refine Finset.card_bij (fun z _ => (uv.2 0)⁻¹ * (z 0 - uv.1 0)) (fun z hz => ?_)
        (fun z₁ _ z₂ _ heq => by
          ext i; rw [Fin.eq_zero i]
          exact sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero hv0) heq))
        (fun t ht => ⟨uv.1 + t • uv.2, ?_, by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
          rw [mul_comm t (uv.2 0), ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]⟩)
      · rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hz_eq : uv.1 + ((uv.2 0)⁻¹ * (z 0 - uv.1 0)) • uv.2 = z := by
          ext i; rw [Fin.eq_zero i]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc uv.1 0 + (uv.2 0)⁻¹ * (z 0 - uv.1 0) * uv.2 0
              = uv.1 0 + ((uv.2 0)⁻¹ * uv.2 0) * (z 0 - uv.1 0) := by ring
            _ = z 0 := by rw [inv_mul_cancel₀ hv0, one_mul, add_sub_cancel]
        rw [hz_eq]; simpa [hh_ev, p, Polynomial.eval_comp] using hz.2
      · rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have heval : p.eval ((uv.1 + t • uv.2) 0) = (G uv.1 uv.2).eval t := by
          simp only [p, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            add_sub_cancel_left]
          congr 1
          rw [mul_comm t (uv.2 0), ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
        rw [hh_ev, heval]; exact ht.2
    have hpe_le : pointError f (fun z => MvPolynomial.eval z h) ≤ linePointError f G := by
      rw [pointError_eq_card_div, linePointError_eq_sum_div]
      rw [hcard_eq]
      have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card F)
      have hnd_pos : (0 : ℝ) < ((nonzeroDirs 1 F).card : ℝ) := by
        have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
        rw [card_nonzeroDirs, pow_one]; exact_mod_cast (by omega : 0 < Fintype.card F - 1)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsum_lb :
          ((Fintype.card F ^ 1 : ℝ) * ((nonzeroDirs 1 F).card : ℝ)) *
            ((Finset.univ.filter fun t : F => f (uv.1 + t • uv.2) ≠
              (G uv.1 uv.2).eval t).card : ℝ) ≤
          ∑ u : Fin 1 → F, ∑ v ∈ nonzeroDirs 1 F,
            ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ) := by
        rw [← Finset.sum_product']
        have hc : (((Finset.univ : Finset (Fin 1 → F)) ×ˢ nonzeroDirs 1 F).card : ℝ) =
            (Fintype.card F ^ 1 : ℝ) * ((nonzeroDirs 1 F).card : ℝ) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast; rfl
        rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun p hp => by exact_mod_cast huv_min p hp
      nlinarith
    linarith [hpe_le, linePointError_nonneg f G]
  | 2 =>
    obtain ⟨h, hdeg, herr⟩ := bivariate_ldt hd1 f G hG (by linarith) hq
    exact ⟨h, hdeg, herr.trans (by linarith [linePointError_nonneg f G])⟩
  | m + 3 =>
    obtain ⟨H, hH_deg, hH_eval⟩ := mvPoly_of_forall_line_deg_le (selfCorrect f d) (by omega)
      (fun u v => selfCorrect_line_deg_le (by omega) hd1 hG hδ hq u v)
    have hcoarse : pointError f (fun z => MvPolynomial.eval z H) ≤ 1 / 10 := by
      have heq : (fun z => MvPolynomial.eval z H) = selfCorrect f d := funext hH_eval
      rw [heq]
      exact pointError_selfCorrect_le (by omega) hd1 hG hδ hq
    have hboot := chebyshev_bootstrap_error (by omega) f G hG H hH_deg
      (by linarith) (by linarith) (by omega)
    exact ⟨H, hH_deg, hboot.trans (by linarith [linePointError_nonneg f G])⟩

/-! ### Geometric Affine-Line Formulation (Lemma `lemma:ldt`) -/

/-- The finite set of all `1`-dimensional affine lines `ℓ ⊆ F^n`. -/
@[expose] def affineLines (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset (Finset (Fin n → F)) :=
  ((Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F).image
    fun uv => Finset.univ.image fun t : F => uv.1 + t • uv.2

/-- A function `g : F^n → F` has degree `≤ d` on a line `ℓ` if it agrees with some univariate
polynomial of degree `≤ d` under every affine parameterization of `ℓ`. -/
@[expose] def IsPolyOnLine {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (ℓ : Finset (Fin n → F)) (g : (Fin n → F) → F) : Prop :=
  ∀ u v : Fin n → F, v ≠ 0 → (Finset.univ.image fun t : F => u + t • v) = ℓ →
    ∃ p : Polynomial F, p.natDegree ≤ d ∧ ∀ t : F, g (u + t • v) = p.eval t

/-- **Lemma `lemma:ldt` (Friedl–Sudan Multivariate Low-Degree Test)**:
there exists a universal constant `C` (`C = 30000`) such that for any dimension `n ≥ 1`,
degree `d`, finite field `F` with `C * d < |F|`, function `f : F^n → F`, and collection
`g = {g_ℓ}_{ℓ ∈ ℒ}` of degree-`≤ d` polynomials on affine lines with average line-point
disagreement at most `δ` (`0 < δ < 1 / 100`), there exists an `n`-variate polynomial `h` of
total degree `≤ d` with `pointError f h ≤ 4 * δ`. -/
theorem lemma_ldt :
    ∃ C : ℕ, ∀ {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      1 ≤ n → C * d < Fintype.card F →
      ∀ (f : (Fin n → F) → F) (g : Finset (Fin n → F) → (Fin n → F) → F),
        (∀ ℓ ∈ affineLines n F, IsPolyOnLine d ℓ (g ℓ)) →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 / 100 →
        (∑ ℓ ∈ affineLines n F,
          ((ℓ.filter fun z => f z ≠ g ℓ z).card : ℝ) / (Fintype.card F : ℝ)) /
          ((affineLines n F).card : ℝ) ≤ δ →
        ∃ h : MvPolynomial (Fin n) F,
          h.totalDegree ≤ d ∧
          pointError f (fun z => MvPolynomial.eval z h) ≤ 4 * δ := by
  classical
  refine ⟨30000, fun {n d F} _ _ _ hn hq f g hg {δ} hδ0 hδ1 hline => ?_⟩
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let lineOf (uv : (Fin n → F) × (Fin n → F)) : Finset (Fin n → F) :=
    Finset.univ.image fun t : F => uv.1 + t • uv.2
  let P := (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F
  have hfiber_card (ℓ : Finset (Fin n → F)) (hℓ : ℓ ∈ affineLines n F) :
      (P.filter fun uv => lineOf uv = ℓ).card = q * (q - 1) := by
    obtain ⟨uv₀, huv₀, rfl⟩ := Finset.mem_image.mp hℓ
    have hv₀ : uv₀.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp huv₀).2).2
    have hbij : (P.filter fun uv => lineOf uv = lineOf uv₀) =
        ((Finset.univ : Finset F) ×ˢ (Finset.univ.erase (0 : F))).image
          fun ab => (uv₀.1 + ab.1 • uv₀.2, ab.2 • uv₀.2) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_univ, true_and,
        mem_nonzeroDirs, Finset.mem_image, Finset.mem_erase, Prod.exists, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨hv, hEq⟩
        have hu_mem : u ∈ lineOf uv₀ := by
          rw [← hEq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
        have huv_mem : u + v ∈ lineOf uv₀ := by
          rw [← hEq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hu_mem
        obtain ⟨b, -, hb⟩ := Finset.mem_image.mp huv_mem
        refine ⟨a, b - a, ?_, ?_, ?_⟩
        · intro hba
          have hab : b = a := sub_eq_zero.mp hba
          rw [hab, ha] at hb
          exact hv (add_left_cancel ((add_zero u).trans hb)).symm
        · exact ha
        · rw [sub_smul]
          ext i
          have hi := congrFun hb i
          have hai := congrFun ha i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hai ⊢
          linear_combination hi - hai
      · rintro ⟨a, b, hb0, rfl, rfl⟩
        refine ⟨smul_ne_zero hb0 hv₀, ?_⟩
        ext z
        simp only [lineOf, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨a + t * b, ?_⟩
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · rintro ⟨s, rfl⟩
          refine ⟨(s - a) * b⁻¹, ?_⟩
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : (s - a) * b⁻¹ * (b * uv₀.2 i) = (s - a) * uv₀.2 i := by
            calc (s - a) * b⁻¹ * (b * uv₀.2 i) = (s - a) * (b⁻¹ * b) * uv₀.2 i := by ring
              _ = (s - a) * uv₀.2 i := by rw [inv_mul_cancel₀ hb0, mul_one]
          linear_combination h1
    have hinj : Set.InjOn (fun ab : F × F => (uv₀.1 + ab.1 • uv₀.2, ab.2 • uv₀.2))
        ↑((Finset.univ : Finset F) ×ˢ (Finset.univ.erase (0 : F))) := by
      intro x _ y _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hx1 : x.1 = y.1 := by
        have hsub : (x.1 - y.1) • uv₀.2 = 0 := by
          rw [sub_smul, sub_eq_zero]; exact add_left_cancel h1
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
      have hx2 : x.2 = y.2 := by
        have hsub : (x.2 - y.2) • uv₀.2 = 0 := by rw [sub_smul, sub_eq_zero]; exact h2
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
      exact Prod.ext hx1 hx2
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hGex : ∀ u v : Fin n → F, ∃ p : Polynomial F, p.natDegree ≤ d ∧
      (v ≠ 0 → ∀ t : F, g (lineOf (u, v)) (u + t • v) = p.eval t) := by
    intro u v
    by_cases hv : v = 0
    · exact ⟨0, by simp, fun h => absurd hv h⟩
    · have hmem : lineOf (u, v) ∈ affineLines n F :=
        Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩,
          rfl⟩
      obtain ⟨p, hpd, hpe⟩ := hg (lineOf (u, v)) hmem u v hv rfl
      exact ⟨p, hpd, fun _ => hpe⟩
  choose G hG_deg hG_ev using hGex
  have hlpe_eq :
      linePointError f G =
      (∑ ℓ ∈ affineLines n F,
        ((ℓ.filter fun z => f z ≠ g ℓ z).card : ℝ) / (q : ℝ)) /
        ((affineLines n F).card : ℝ) := by
    have hP_card : P.card = (affineLines n F).card * (q * (q - 1)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := lineOf) (t := affineLines n F)
        (fun uv huv => Finset.mem_image.mpr ⟨uv, huv, rfl⟩),
        Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
    have hsum_eq :
        (∑ uv ∈ P, ((Finset.univ.filter fun t : F =>
          f (uv.1 + t • uv.2) ≠ (G uv.1 uv.2).eval t).card : ℝ)) =
        ((q * (q - 1) : ℕ) : ℝ) * ∑ ℓ ∈ affineLines n F,
          ((ℓ.filter fun z => f z ≠ g ℓ z).card : ℝ) := by
      have hterm (uv : (Fin n → F) × (Fin n → F)) (huv : uv ∈ P) :
          (Finset.univ.filter fun t : F => f (uv.1 + t • uv.2) ≠ (G uv.1 uv.2).eval t).card =
          ((lineOf uv).filter fun z => f z ≠ g (lineOf uv) z).card := by
        have hv : uv.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).2
        refine Finset.card_bij (fun t _ => uv.1 + t • uv.2) (fun t ht => ?_)
          (fun t₁ _ t₂ _ heq => by
            have hsub : (t₁ - t₂) • uv.2 = 0 := by
              rw [sub_smul, sub_eq_zero]; exact add_left_cancel heq
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv))
          (fun z hz => by
            obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rw [← hG_ev uv.1 uv.2 hv t]; exact (Finset.mem_filter.mp hz).2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [hG_ev uv.1 uv.2 hv t]; exact (Finset.mem_filter.mp ht).2
      have hcast_term : ∀ uv ∈ P,
          ((Finset.univ.filter fun t : F => f (uv.1 + t • uv.2) ≠ (G uv.1 uv.2).eval t).card : ℝ) =
          (((lineOf uv).filter fun z => f z ≠ g (lineOf uv) z).card : ℝ) :=
        fun uv huv => by exact_mod_cast hterm uv huv
      rw [Finset.sum_congr rfl hcast_term]
      rw [← Finset.sum_fiberwise_of_maps_to (g := lineOf)
        (f := fun uv => (((lineOf uv).filter fun z => f z ≠ g (lineOf uv) z).card : ℝ))
        (fun uv huv => Finset.mem_image.mpr ⟨uv, huv, rfl⟩)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hconst : ∀ uv ∈ P.filter (fun uv => lineOf uv = ℓ),
          (((lineOf uv).filter fun z => f z ≠ g (lineOf uv) z).card : ℝ) =
          ((ℓ.filter fun z => f z ≠ g ℓ z).card : ℝ) :=
        fun uv huv => by rw [(Finset.mem_filter.mp huv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card ℓ hℓ]
    have hP_card_eq : (P.card : ℝ) = (q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) := by
      dsimp only [P]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast; rfl
    have hqq1_pos : (0 : ℝ) < ((q * (q - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hL_pos : (0 : ℝ) < ((affineLines n F).card : ℝ) := by
      have hnd_pos : 0 < (nonzeroDirs n F).card := by
        rw [card_nonzeroDirs]
        have hlt1 : 1 < q ^ n := calc 1 < q := by omega
          _ = q ^ 1 := (pow_one _).symm
          _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
        exact Nat.sub_pos_of_lt hlt1
      have hP_pos : 0 < P.card := by
        dsimp only [P]; rw [Finset.card_product, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
        exact Nat.mul_pos (pow_pos (by omega) n) hnd_pos
      have : 0 < (affineLines n F).card * (q * (q - 1)) := hP_card ▸ hP_pos
      exact_mod_cast Nat.pos_of_mul_pos_right this
    rw [linePointError_eq_sum_div]
    rw [← Finset.sum_product',
      show (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F = P from rfl,
      hsum_eq, ← hP_card_eq, hP_card, ← Finset.sum_div]
    dsimp only [q]
    set S : ℝ := ∑ ℓ ∈ affineLines n F, ((ℓ.filter fun z => f z ≠ g ℓ z).card : ℝ)
    set L : ℝ := ((affineLines n F).card : ℝ)
    set K : ℝ := ((Fintype.card F * (Fintype.card F - 1) : ℕ) : ℝ)
    have hK_ne : K ≠ 0 := hqq1_pos.ne'
    have hden : (((affineLines n F).card * (Fintype.card F * (Fintype.card F - 1)) : ℕ) : ℝ) =
        L * K := by
      rw [Nat.cast_mul]
    rw [hden]
    calc K * S / (L * K * (Fintype.card F : ℝ))
        = (K * S) / (K * (L * (Fintype.card F : ℝ))) := by ring_nf
      _ = S / (L * (Fintype.card F : ℝ)) := mul_div_mul_left S _ hK_ne
      _ = S / (Fintype.card F : ℝ) / L := by rw [div_div, mul_comm]
  obtain ⟨h, hdeg, herr⟩ := multivariate_ldt f G hG_deg (by linarith) hq
  exact ⟨h, hdeg, herr.trans (by linarith)⟩

end Papers.arxiv_2403_02543
