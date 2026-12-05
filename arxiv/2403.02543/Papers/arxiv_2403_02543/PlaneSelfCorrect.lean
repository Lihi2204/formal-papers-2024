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
public import Papers.arxiv_2403_02543.PlaneGeometry

import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Plane Self-Correction and Density Bounds for Friedl–Sudan LDT

Using the `GL₂`-covariant 2-plane polynomial `planePoly` from `PlaneGeometry.lean`, this module
defines the canonical plurality self-correction `selfCorrect f d : F^n → F` and proves its two
key quantitative properties for `n ≥ 3`, `1 ≤ d`, `30000 * d < |F|`, and
`linePointError f G ≤ 1 / 100`:

1. `selfCorrect_densities`: at every point `x ∈ F^n`, at least `83.6%` of linearly independent
   2-planes `(v, w)` through `x` are good and satisfy `planePoly(0, 0) = selfCorrect x`, and at
   least `90%` of nonzero directions `v` fit `selfCorrect x`.
2. `pointError_selfCorrect_le`: `pointError f (selfCorrect f d) ≤ 1 / 10`.

## Main results

* `Papers.arxiv_2403_02543.sum_goodPlane_axisError1_le`: axis-1 error average over good 2-planes.
* `Papers.arxiv_2403_02543.sum_goodPlane_axisError2_le`: axis-2 error average over good 2-planes.
* `Papers.arxiv_2403_02543.selfCorrect_densities`: `≥ 83.6%` matching 2-planes and `≥ 90%`
  fitting directions at every point `x`.
* `Papers.arxiv_2403_02543.pointError_selfCorrect_le`: `pointError f (selfCorrect f d) ≤ 1 / 10`.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Polynomial
open scoped BigOperators

/-! ### Axis Errors on Good 2-Planes -/

/-- Relative error of `planePoly` along the first axis `s ↦ (s, 0)` for `s ∈ F*`. -/
@[expose] noncomputable def axisError1 {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x v w : Fin n → F) : ℝ :=
  ((Finset.univ.filter fun s : F =>
    s ≠ 0 ∧ f (x + s • v) ≠
      MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x v w)).card : ℝ) /
    ((Fintype.card F : ℝ) - 1)

/-- Relative error of `planePoly` along the second axis `s ↦ (0, s)` for `s ∈ F*`. -/
@[expose] noncomputable def axisError2 {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x v w : Fin n → F) : ℝ :=
  ((Finset.univ.filter fun s : F =>
    s ≠ 0 ∧ f (x + s • w) ≠
      MvPolynomial.eval (Fin.cases 0 fun _ => s) (planePoly f G d x v w)).card : ℝ) /
    ((Fintype.card F : ℝ) - 1)

/-- Averaging `axisError1` over good 2-planes through `x` equals the average off-origin
`pointError` of `planePoly`. -/
theorem sum_goodPlane_axisError1_le {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x : Fin n → F) :
    (∑ vw ∈ indepPairs n F,
      @ite _ (GoodPlane f G x vw.1 vw.2) (Classical.propDecidable _)
        (axisError1 f G d x vw.1 vw.2) 0) ≤
    ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) * (21 / 20 : ℝ) *
      ∑ vw ∈ indepPairs n F,
        @ite _ (GoodPlane f G x vw.1 vw.2) (Classical.propDecidable _)
          (linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)) 0 := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
    linarith
  have hq21_pos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
  have hshift (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
      (∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 ∧
            f (x + vw.1) ≠ MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
        then (1 : ℝ) else 0) =
      ∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 ∧
            f (x + a • vw.1 + b • vw.2) ≠
              MvPolynomial.eval (Fin.cases a fun _ => b) (planePoly f G d x vw.1 vw.2)
        then (1 : ℝ) else 0 := by
    let c : F := if a = 0 then 1 else 0
    let d₀ : F := if a = 0 then 0 else 1
    have hdet : a * d₀ - b * c ≠ 0 := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
        simp [c, d₀, ha, hb]
      · simp [c, d₀, ha]
    rw [← Finset.sum_coe_sort (indepPairs n F)
          (fun vw => if GoodPlane f G x vw.1 vw.2 ∧
              f (x + vw.1) ≠
                MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
            then (1 : ℝ) else 0),
      ← Fintype.sum_equiv (gl2Equiv hdet)
        (fun vw => if GoodPlane f G x vw.1.1 vw.1.2 ∧
            f (x + a • vw.1.1 + b • vw.1.2) ≠
              MvPolynomial.eval (Fin.cases a fun _ => b) (planePoly f G d x vw.1.1 vw.1.2)
          then (1 : ℝ) else 0)
        (fun vw => if GoodPlane f G x vw.1.1 vw.1.2 ∧
            f (x + vw.1.1) ≠
              MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1.1 vw.1.2)
          then (1 : ℝ) else 0)
        (fun vw => ?_),
      Finset.sum_coe_sort (indepPairs n F)
        (fun vw => if GoodPlane f G x vw.1 vw.2 ∧
            f (x + a • vw.1 + b • vw.2) ≠
              MvPolynomial.eval (Fin.cases a fun _ => b) (planePoly f G d x vw.1 vw.2)
          then (1 : ℝ) else 0)]
    have hgood_iff :
        GoodPlane f G x (gl2Act a b c d₀ vw.1).1 (gl2Act a b c d₀ vw.1).2 ↔
        GoodPlane f G x vw.1.1 vw.1.2 := by
      rw [goodPlane_iff, goodPlane_iff, linePointError_plane_gl2 f G x hdet vw.1]
    by_cases hg : GoodPlane f G x vw.1.1 vw.1.2
    · have hg' : GoodPlane f G x (gl2Act a b c d₀ vw.1).1 (gl2Act a b c d₀ vw.1).2 :=
        hgood_iff.mpr hg
      have hev := eval_planePoly_gl2 hd hG hq x hdet hg (Fin.cases 1 fun _ => 0)
      have hvec : gl2Vec a b c d₀ (Fin.cases 1 fun _ => 0) = Fin.cases a fun _ => b := by
        ext i; fin_cases i
        · change a * 1 + c * 0 = a; ring
        · change b * 1 + d₀ * 0 = b; ring
      have hpt : x + (gl2Act a b c d₀ vw.1).1 = x + a • vw.1.1 + b • vw.1.2 := by
        ext i; simp only [gl2Act_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec] at hev
      simp [gl2Equiv_coe_apply, hg, hg', hev, hpt]
    · have hg' : ¬ GoodPlane f G x (gl2Act a b c d₀ vw.1).1 (gl2Act a b c d₀ vw.1).2 :=
        fun h => hg (hgood_iff.mp h)
      simp [gl2Equiv_coe_apply, hg, hg']
  have hsame_s (s : F) (hs : s ≠ 0) :
      (∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 ∧
            f (x + s • vw.1) ≠
              MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2)
        then (1 : ℝ) else 0) =
      ∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 ∧
            f (x + vw.1) ≠ MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
        then (1 : ℝ) else 0 := by
    rw [hshift s 0 (Or.inl hs)]
    refine Finset.sum_congr rfl fun vw _ => by simp
  have hlhs :
      (∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 then axisError1 f G d x vw.1 vw.2 else 0) =
      ∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 ∧
            f (x + vw.1) ≠ MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
        then (1 : ℝ) else 0 := by
    have h1 :
        (∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 then axisError1 f G d x vw.1 vw.2 else 0) =
        (∑ s : F, if s ≠ 0 then
          ∑ vw ∈ indepPairs n F,
            if GoodPlane f G x vw.1 vw.2 ∧
                f (x + s • vw.1) ≠
                  MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2)
            then (1 : ℝ) else 0
          else 0) / ((q : ℝ) - 1) := by
      calc _ = ∑ vw ∈ indepPairs n F,
                (∑ s : F,
                  if s ≠ 0 then
                    if GoodPlane f G x vw.1 vw.2 ∧
                        f (x + s • vw.1) ≠
                          MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2)
                    then (1 : ℝ) else 0
                  else 0) / ((q : ℝ) - 1) := by
              refine Finset.sum_congr rfl fun vw _ => ?_
              by_cases hg : GoodPlane f G x vw.1 vw.2
              · simp only [hg, ↓reduceIte, axisError1, true_and]
                congr 1
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun s _ => by
                  by_cases hs : s ≠ 0 <;>
                    by_cases hf : f (x + s • vw.1) ≠
                      MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2) <;>
                    simp [hs, hf]
              · simp [hg]
        _ = (∑ vw ∈ indepPairs n F, ∑ s : F,
              if s ≠ 0 then
                if GoodPlane f G x vw.1 vw.2 ∧
                    f (x + s • vw.1) ≠
                      MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2)
                then (1 : ℝ) else 0
              else 0) / ((q : ℝ) - 1) := by rw [← Finset.sum_div]
        _ = _ := by
              rw [Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : s ≠ 0 <;> simp [hs]
    rw [h1]
    have hconst :
        (∑ s : F, if s ≠ 0 then
          ∑ vw ∈ indepPairs n F,
            if GoodPlane f G x vw.1 vw.2 ∧
                f (x + s • vw.1) ≠
                  MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2)
            then (1 : ℝ) else 0
          else 0) =
        ((q : ℝ) - 1) * ∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 ∧
              f (x + vw.1) ≠
                MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
          then (1 : ℝ) else 0 := by
      have hterm (s : F) :
          (if s ≠ 0 then
            ∑ vw ∈ indepPairs n F,
              if GoodPlane f G x vw.1 vw.2 ∧
                  f (x + s • vw.1) ≠
                    MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2)
              then (1 : ℝ) else 0
          else 0) =
          (if s ≠ 0 then (1 : ℝ) else 0) *
            ∑ vw ∈ indepPairs n F,
              if GoodPlane f G x vw.1 vw.2 ∧
                  f (x + vw.1) ≠
                    MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
              then (1 : ℝ) else 0 := by
        split_ifs with hs
        · rw [one_mul, hsame_s s hs]
        · simp
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.univ.filter fun s : F => s ≠ 0) = Finset.univ.erase 0 := by
        ext s; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hconst, mul_div_cancel_left₀ _ hq1_pos.ne']
  rw [hlhs]
  have hmul_q2 :
      ((q : ℝ) ^ 2 - 1) *
        (∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 ∧
              f (x + vw.1) ≠
                MvPolynomial.eval (Fin.cases 1 fun _ => 0) (planePoly f G d x vw.1 vw.2)
          then (1 : ℝ) else 0) ≤
      (q : ℝ) ^ 2 * (21 / 20 : ℝ) *
        ∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 then
            linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)
          else 0 := by
    have hnd2_eq : ((nonzeroDirs 2 F).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
      rw [card_nonzeroDirs, Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2), Nat.cast_pow, Nat.cast_one]
    calc _ = ∑ z ∈ nonzeroDirs 2 F,
              ∑ vw ∈ indepPairs n F,
                if GoodPlane f G x vw.1 vw.2 ∧
                    f (x + z 0 • vw.1 + z 1 • vw.2) ≠
                      MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)
                then (1 : ℝ) else 0 := by
            rw [← hnd2_eq, ← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz0 : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
              by_contra h
              push Not at h
              exact (Finset.mem_filter.mp hz).2 (by ext i; fin_cases i <;> simp [h.1, h.2])
            rw [hshift (z 0) (z 1) hz0]
            have hz_eq : Fin.cases (z 0) (fun _ => z 1) = z := by
              ext i; fin_cases i <;> rfl
            rw [hz_eq]
      _ = ∑ vw ∈ indepPairs n F, ∑ z ∈ nonzeroDirs 2 F,
            if GoodPlane f G x vw.1 vw.2 ∧
                f (x + z 0 • vw.1 + z 1 • vw.2) ≠
                  MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)
            then (1 : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ vw ∈ indepPairs n F,
            if GoodPlane f G x vw.1 vw.2 then
              (q : ℝ) ^ 2 * ((21 / 20 : ℝ) *
                linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2))
            else 0 := by
            refine Finset.sum_le_sum fun vw _ => ?_
            by_cases hg : GoodPlane f G x vw.1 vw.2
            · simp only [hg, ↓reduceIte, true_and]
              have hle_all :
                  (∑ z ∈ nonzeroDirs 2 F,
                    if f (x + z 0 • vw.1 + z 1 • vw.2) ≠
                        MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)
                    then (1 : ℝ) else 0) ≤
                  ((Finset.univ.filter fun z : Fin 2 → F =>
                    planeF f x vw.1 vw.2 z ≠
                      MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)).card : ℝ) := by
                calc (∑ z ∈ nonzeroDirs 2 F,
                      if f (x + z 0 • vw.1 + z 1 • vw.2) ≠
                          MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)
                      then (1 : ℝ) else 0)
                    ≤ ∑ z : Fin 2 → F,
                      if f (x + z 0 • vw.1 + z 1 • vw.2) ≠
                          MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)
                      then (1 : ℝ) else 0 :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
                        split_ifs <;> norm_num
                  _ = _ := by
                      rw [Finset.card_filter, Nat.cast_sum]
                      refine Finset.sum_congr rfl fun z _ => by
                        dsimp only [planeF_apply, planeMap_apply]
                        by_cases h : f (x + z 0 • vw.1 + z 1 • vw.2) =
                            MvPolynomial.eval z (planePoly f G d x vw.1 vw.2) <;> simp [h]
              have hpe :
                  ((Finset.univ.filter fun z : Fin 2 → F =>
                    planeF f x vw.1 vw.2 z ≠
                      MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)).card : ℝ) =
                  (q : ℝ) ^ 2 *
                    pointError (planeF f x vw.1 vw.2)
                      (fun z => MvPolynomial.eval z (planePoly f G d x vw.1 vw.2)) := by
                rw [pointError_eq_card_div]; dsimp only [q]; rw [mul_div_cancel₀ _ (by positivity)]
              rw [hpe] at hle_all
              exact hle_all.trans (mul_le_mul_of_nonneg_left (planePoly_spec hd hG hq hg).2
                (by positivity))
            · simp [hg]
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun vw _ => by split_ifs <;> ring
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀' hq21_pos]
  linarith

/-- Symmetric bound for `axisError2` obtained by swapping `(v, w) ↦ (w, v)`. -/
theorem sum_goodPlane_axisError2_le {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x : Fin n → F) :
    (∑ vw ∈ indepPairs n F,
      @ite _ (GoodPlane f G x vw.1 vw.2) (Classical.propDecidable _)
        (axisError2 f G d x vw.1 vw.2) 0) ≤
    ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) * (21 / 20 : ℝ) *
      ∑ vw ∈ indepPairs n F,
        @ite _ (GoodPlane f G x vw.1 vw.2) (Classical.propDecidable _)
          (linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)) 0 := by
  classical
  have hdet : (0 : F) * 0 - 1 * 1 ≠ 0 := by simp
  have hswap_eq :
      (∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 then axisError2 f G d x vw.1 vw.2 else 0) =
      ∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 then axisError1 f G d x vw.1 vw.2 else 0 := by
    rw [← Finset.sum_coe_sort (indepPairs n F)
          (fun vw => if GoodPlane f G x vw.1 vw.2 then axisError2 f G d x vw.1 vw.2 else 0),
      Fintype.sum_equiv (gl2Equiv hdet)
        (fun vw =>
          if GoodPlane f G x vw.1.1 vw.1.2 then axisError2 f G d x vw.1.1 vw.1.2 else 0)
        (fun vw =>
          if GoodPlane f G x vw.1.1 vw.1.2 then axisError1 f G d x vw.1.1 vw.1.2 else 0)
        (fun vw => ?_),
      Finset.sum_coe_sort (indepPairs n F)
        (fun vw => if GoodPlane f G x vw.1 vw.2 then axisError1 f G d x vw.1 vw.2 else 0)]
    have hgood_iff :
        GoodPlane f G x (gl2Act 0 1 1 0 vw.1).1 (gl2Act 0 1 1 0 vw.1).2 ↔
        GoodPlane f G x vw.1.1 vw.1.2 := by
      rw [goodPlane_iff, goodPlane_iff, linePointError_plane_gl2 f G x hdet vw.1]
    by_cases hg : GoodPlane f G x vw.1.1 vw.1.2
    · have hg' : GoodPlane f G x (gl2Act 0 1 1 0 vw.1).1 (gl2Act 0 1 1 0 vw.1).2 :=
        hgood_iff.mpr hg
      simp only [gl2Equiv_coe_apply, hg, hg', ↓reduceIte, axisError1, axisError2]
      congr 3; ext s
      have hev := eval_planePoly_gl2 hd hG hq x hdet hg (Fin.cases s fun _ => 0)
      have hvec : gl2Vec 0 1 1 0 (Fin.cases s fun _ => 0) = Fin.cases 0 fun _ => s := by
        ext i; fin_cases i
        · change 0 * s + 1 * 0 = 0; ring
        · change 1 * s + 0 * 0 = s; ring
      rw [hvec] at hev
      simp only [gl2Act_apply, zero_smul, one_smul, zero_add, add_zero] at hev
      simp [gl2Act_apply, hev]
    · have hg' : ¬ GoodPlane f G x (gl2Act 0 1 1 0 vw.1).1 (gl2Act 0 1 1 0 vw.1).2 :=
        fun h => hg (hgood_iff.mp h)
      simp [gl2Equiv_coe_apply, hg, hg']
  rw [hswap_eq]
  exact sum_goodPlane_axisError1_le hd hG hq x

/-! ### Self-Correction `selfCorrect` and Density Bounds -/

/-- A direction `v` at `x` fits value `a` if some degree-`≤ d` polynomial `p` with `p.eval 0 = a`
disagrees with `s ↦ f (x + s • v)` on at most `45%` of `s ∈ F*`. -/
@[expose] def FitsVal {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (d : ℕ) (x v : Fin n → F) (a : F) : Prop :=
  ∃ p : Polynomial F, p.natDegree ≤ d ∧ p.eval 0 = a ∧
    ((Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p.eval s).card : ℝ) /
      ((Fintype.card F : ℝ) - 1) ≤ 9 / 20

theorem fitsVal_unique {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} (hq : 30000 * d < Fintype.card F) (hd : 1 ≤ d)
    {x v : Fin n → F} {a₁ a₂ : F}
    (h1 : FitsVal f d x v a₁) (h2 : FitsVal f d x v a₂) : a₁ = a₂ := by
  obtain ⟨p₁, hd1, he1, herr1⟩ := h1
  obtain ⟨p₂, hd2, he2, herr2⟩ := h2
  have hp : p₁ = p₂ := by
    by_contra hne
    have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (p₁ - p₂).natDegree ≤ d :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hd1 hd2)
    have hroots : (Finset.univ.filter fun s : F => s ≠ 0 ∧ p₁.eval s = p₂.eval s).card ≤ d := by
      refine (Polynomial.card_le_degree_of_subset_roots (p := p₁ - p₂) ?_).trans hsub_deg
      intro s hs
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      exact (Finset.mem_filter.mp hs).2.2
    have hcov : Fintype.card F - 1 ≤
        (Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p₁.eval s).card +
        (Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p₂.eval s).card + d := by
      have hsub : (Finset.univ.erase (0 : F)) ⊆
          (Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p₁.eval s) ∪
          (Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p₂.eval s) ∪
          (Finset.univ.filter fun s : F => s ≠ 0 ∧ p₁.eval s = p₂.eval s) := by
        intro s hs
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        by_cases ha : f (x + s • v) = p₁.eval s
        · by_cases hb : f (x + s • v) = p₂.eval s
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0, ha.symm.trans hb⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0, hb⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0, ha⟩))
      calc Fintype.card F - 1 = (Finset.univ.erase (0 : F)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
            (Nat.add_le_add_left hroots _)
    have hq_big : 30000 < Fintype.card F := by omega
    have hq_r : (30000 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq_big
    have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hq1_pos] at herr1 herr2
    have hcov_r : (Fintype.card F : ℝ) - 1 ≤
        ((Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p₁.eval s).card : ℝ) +
        ((Finset.univ.filter fun s : F => s ≠ 0 ∧ f (x + s • v) ≠ p₂.eval s).card : ℝ) +
        (d : ℝ) := by
      have hc : ((Fintype.card F - 1 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hcov
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one] at hc
      push_cast at hc; exact hc
    have hd_r : 30000 * (d : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
    linarith
  rw [← he1, ← he2, hp]

/-- Self-corrected value `selfCorrect f d x`: the plurality of `FitsVal f d x v a` over all
nonzero directions `v ∈ nonzeroDirs n F`. -/
noncomputable def selfCorrect {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (d : ℕ) (x : Fin n → F) : F :=
  (Finset.exists_max_image (Finset.univ : Finset F)
    (fun a => (@Finset.filter _ (fun v => FitsVal f d x v a) (Classical.decPred _)
      (nonzeroDirs n F)).card)
    Finset.univ_nonempty).choose

theorem card_fitsVal_le_selfCorrect {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (d : ℕ) (x : Fin n → F) (a : F) :
    (@Finset.filter _ (fun v => FitsVal f d x v a) (Classical.decPred _) (nonzeroDirs n F)).card ≤
      (@Finset.filter _ (fun v => FitsVal f d x v (selfCorrect f d x)) (Classical.decPred _)
        (nonzeroDirs n F)).card := by
  classical
  have hspec := (Finset.exists_max_image (Finset.univ : Finset F)
    (fun b => ((nonzeroDirs n F).filter fun v => FitsVal f d x v b).card)
    Finset.univ_nonempty).choose_spec
  exact hspec.2 a (Finset.mem_univ a)

/-- Predicate asserting that `(v, w)` is a good 2-plane at `x` whose `planePoly` recovers
`selfCorrect f d x` at the origin `(0, 0)`. -/
@[expose] def GoodPlaneMatch {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x v w : Fin n → F) : Prop :=
  GoodPlane f G x v w ∧
    MvPolynomial.eval 0 (planePoly f G d x v w) = selfCorrect f d x

/-- **Main self-correction density lemma**: for `n ≥ 3`, `1 ≤ d`, `30000 * d < |F|`, and
`linePointError f G ≤ 1 / 100`, at every point `x ∈ F^n`:
1. At most `164 / 1000` of linearly independent pairs `(v, w)` fail `GoodPlaneMatch f G d x v w`.
2. At least `90 / 100` of nonzero directions `v` satisfy `FitsVal f d x v (selfCorrect f d x)`. -/
theorem selfCorrect_densities {n d : ℕ} (hn : 3 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F) (x : Fin n → F) :
    ((@Finset.filter _ (fun vw : (Fin n → F) × (Fin n → F) => ¬ GoodPlaneMatch f G d x vw.1 vw.2)
      (fun _ => @instDecidableNot _ (Classical.propDecidable _))
      (indepPairs n F)).card : ℝ) ≤
      (164 / 1000 : ℝ) * ((indepPairs n F).card : ℝ) ∧
    (90 / 100 : ℝ) * ((nonzeroDirs n F).card : ℝ) ≤
      ((@Finset.filter _ (fun v => FitsVal f d x v (selfCorrect f d x)) (Classical.decPred _)
        (nonzeroDirs n F)).card : ℝ) := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqn_ge_q3 : q ^ 3 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hqn_r : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ n := by exact_mod_cast hqn_ge_q3
  have hq3_gt : (q : ℝ) * 1001 ≤ (q : ℝ) ^ 3 := by
    have hq3_eq : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    rw [hq3_eq]
    nlinarith only [hq_r]
  have hqn_gtq : q < q ^ n := by
    calc q = q ^ 1 := (pow_one _).symm
      _ < q ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      _ ≤ q ^ n := hqn_ge_q3
  have hqn_gt1 : 1 < q ^ n := by omega
  have hip_pos : (0 : ℝ) < ((indepPairs n F).card : ℝ) := by
    rw [card_indepPairs (by omega)]
    exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hqn_gt1) (Nat.sub_pos_of_lt hqn_gtq)
  have hnd_pos : (0 : ℝ) < ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs]
    exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have havg :
      (∑ vw ∈ indepPairs n F,
        linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)) ≤
      (101 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have h1 := sum_indepPairs_linePointError_le (by omega) f G x
    have hratio : (q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ)) ≤ 1001 / 1000 := by
      have hsub : (0 : ℝ) < (q ^ n : ℝ) - (q : ℝ) := by linarith only [hq3_gt, hqn_r, hq_pos]
      rw [div_le_iff₀ hsub]
      linarith only [hq3_gt, hqn_r, hq_pos]
    have hinvq : 1 / (q : ℝ) ≤ 1 / 30000 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    have hnn := linePointError_nonneg f G
    have hcoeff : ((q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ))) * linePointError f G + 1 / (q : ℝ) ≤
        101 / 10000 := by
      have : ((q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ))) * linePointError f G ≤
          (1001 / 1000) * (1 / 100) := mul_le_mul hratio hδ hnn (by norm_num)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hip_pos.le)
  let badP : Finset ((Fin n → F) × (Fin n → F)) :=
    (indepPairs n F).filter fun vw => ¬ GoodPlane f G x vw.1 vw.2
  have hbadP_card : (badP.card : ℝ) ≤ (1061 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have hmarkov : (2 / 21 : ℝ) * (badP.card : ℝ) ≤
        ∑ vw ∈ indepPairs n F,
          linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2) := by
      calc (2 / 21 : ℝ) * (badP.card : ℝ)
          = ∑ _vw ∈ badP, (2 / 21 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ vw ∈ badP, linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2) := by
            refine Finset.sum_le_sum fun vw hvw => ?_
            have hnot :
                ¬ linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2) ≤ 2 / 21 :=
              (Finset.mem_filter.mp hvw).2
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => linePointError_nonneg _ _
    linarith
  have hax_avg_ub :
      ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) * (21 / 20 : ℝ) *
        (∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 then
            linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)
          else 0) ≤
      (107 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have hq2r : (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) ≤ 1001 / 1000 := by
      have hpos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
      rw [div_le_iff₀ hpos]; nlinarith
    have hsum_le :
        (∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 then
            linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)
          else 0) ≤
        (101 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) :=
      (Finset.sum_le_sum fun vw _ => by
        split_ifs
        · exact le_rfl
        · exact linePointError_nonneg _ _).trans havg
    have hsum_nn : 0 ≤ ∑ vw ∈ indepPairs n F,
        if GoodPlane f G x vw.1 vw.2 then
          linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)
        else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs; exacts [linePointError_nonneg _ _, le_rfl]
    have h1 : ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) * (21 / 20 : ℝ) ≤ (1001 / 1000) * (21 / 20) :=
      mul_le_mul_of_nonneg_right hq2r (by norm_num)
    have h2 := mul_le_mul h1 hsum_le hsum_nn (by norm_num)
    nlinarith
  let badA1 : Finset ((Fin n → F) × (Fin n → F)) :=
    (indepPairs n F).filter fun vw =>
      GoodPlane f G x vw.1 vw.2 ∧ 9 / 20 < axisError1 f G d x vw.1 vw.2
  let badA2 : Finset ((Fin n → F) × (Fin n → F)) :=
    (indepPairs n F).filter fun vw =>
      GoodPlane f G x vw.1 vw.2 ∧ 9 / 20 < axisError2 f G d x vw.1 vw.2
  have hbadA1 : (badA1.card : ℝ) ≤ (238 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have h1 : (9 / 20 : ℝ) * (badA1.card : ℝ) ≤
        ∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 then axisError1 f G d x vw.1 vw.2 else 0 := by
      calc (9 / 20 : ℝ) * (badA1.card : ℝ)
          = ∑ _vw ∈ badA1, (9 / 20 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ vw ∈ badA1,
              if GoodPlane f G x vw.1 vw.2 then axisError1 f G d x vw.1 vw.2 else 0 := by
            refine Finset.sum_le_sum fun vw hvw => ?_
            have h := (Finset.mem_filter.mp hvw).2
            rw [ite_eq_left h.1]; exact h.2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun vw _ _ => by
            split_ifs
            · unfold axisError1; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
            · exact le_rfl
    have h2 := (h1.trans (sum_goodPlane_axisError1_le hd hG hq x)).trans hax_avg_ub
    linarith
  have hbadA2 : (badA2.card : ℝ) ≤ (238 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have h1 : (9 / 20 : ℝ) * (badA2.card : ℝ) ≤
        ∑ vw ∈ indepPairs n F,
          if GoodPlane f G x vw.1 vw.2 then axisError2 f G d x vw.1 vw.2 else 0 := by
      calc (9 / 20 : ℝ) * (badA2.card : ℝ)
          = ∑ _vw ∈ badA2, (9 / 20 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ vw ∈ badA2,
              if GoodPlane f G x vw.1 vw.2 then axisError2 f G d x vw.1 vw.2 else 0 := by
            refine Finset.sum_le_sum fun vw hvw => ?_
            have h := (Finset.mem_filter.mp hvw).2
            rw [ite_eq_left h.1]; exact h.2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun vw _ _ => by
            split_ifs
            · unfold axisError2; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
            · exact le_rfl
    have h2 := (h1.trans (sum_goodPlane_axisError2_le hd hG hq x)).trans hax_avg_ub
    linarith
  let Ax : Finset ((Fin n → F) × (Fin n → F)) :=
    (indepPairs n F).filter fun vw =>
      GoodPlane f G x vw.1 vw.2 ∧
      axisError1 f G d x vw.1 vw.2 ≤ 9 / 20 ∧
      axisError2 f G d x vw.1 vw.2 ≤ 9 / 20
  have hAx_card : (845 / 1000 : ℝ) * ((indepPairs n F).card : ℝ) ≤ (Ax.card : ℝ) := by
    have hcov : indepPairs n F ⊆ Ax ∪ badP ∪ badA1 ∪ badA2 := by
      intro vw hvw
      by_cases hg : GoodPlane f G x vw.1 vw.2
      · by_cases h1 : axisError1 f G d x vw.1 vw.2 ≤ 9 / 20
        · by_cases h2 : axisError2 f G d x vw.1 vw.2 ≤ 9 / 20
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hvw, hg, h1, h2⟩)))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hvw, hg, lt_of_not_ge h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hvw, hg, lt_of_not_ge h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hvw, hg⟩)))
    have hnat : (indepPairs n F).card ≤ Ax.card + badP.card + badA1.card + badA2.card := by
      calc (indepPairs n F).card ≤ (Ax ∪ badP ∪ badA1 ∪ badA2).card := Finset.card_le_card hcov
        _ ≤ _ := (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have hreal : ((indepPairs n F).card : ℝ) ≤
        (Ax.card : ℝ) + (badP.card : ℝ) + (badA1.card : ℝ) + (badA2.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  let Va (a : F) : Finset (Fin n → F) := (nonzeroDirs n F).filter fun v => FitsVal f d x v a
  have hAx_fits (vw : (Fin n → F) × (Fin n → F)) (hvw : vw ∈ Ax) :
      let a := MvPolynomial.eval 0 (planePoly f G d x vw.1 vw.2)
      vw.1 ∈ Va a ∧ vw.2 ∈ Va a := by
    have hmem := Finset.mem_filter.mp hvw
    have hv0 : vw.1 ≠ 0 := (Finset.mem_filter.mp hmem.1).2.1
    have hw0 : vw.2 ≠ 0 := fun h0 => (Finset.mem_filter.mp hmem.1).2.2 0 (by simp [h0])
    have hdegP : (planePoly f G d x vw.1 vw.2).totalDegree ≤ d :=
      (planePoly_spec hd hG hq hmem.2.1).1
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, ?_⟩⟩
    · refine ⟨(planePoly f G d x vw.1 vw.2).restrictAffineLine 0 (Fin.cases 1 fun _ => 0),
        (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans hdegP, ?_, ?_⟩
      · rw [MvPolynomial.eval_restrictAffineLine]; simp
      · have hev : ∀ s : F,
            ((planePoly f G d x vw.1 vw.2).restrictAffineLine 0 (Fin.cases 1 fun _ => 0)).eval s =
            MvPolynomial.eval (Fin.cases s fun _ => 0) (planePoly f G d x vw.1 vw.2) := by
          intro s
          rw [MvPolynomial.eval_restrictAffineLine]
          refine congrArg (fun z => MvPolynomial.eval z _) ?_
          ext i; fin_cases i
          · change (0 : F) + s * 1 = s; ring
          · change (0 : F) + s * 0 = 0; ring
        simpa only [axisError1, hev] using hmem.2.2.1
    · refine ⟨(planePoly f G d x vw.1 vw.2).restrictAffineLine 0 (Fin.cases 0 fun _ => 1),
        (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans hdegP, ?_, ?_⟩
      · rw [MvPolynomial.eval_restrictAffineLine]; simp
      · have hev : ∀ s : F,
            ((planePoly f G d x vw.1 vw.2).restrictAffineLine 0 (Fin.cases 0 fun _ => 1)).eval s =
            MvPolynomial.eval (Fin.cases 0 fun _ => s) (planePoly f G d x vw.1 vw.2) := by
          intro s
          rw [MvPolynomial.eval_restrictAffineLine]
          refine congrArg (fun z => MvPolynomial.eval z _) ?_
          ext i; fin_cases i
          · change (0 : F) + s * 0 = 0; ring
          · change (0 : F) + s * 1 = s; ring
        simpa only [axisError2, hev] using hmem.2.2.2
  have hVa_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F)) Va := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hab (fitsVal_unique hq hd (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2)
  have hsum_Va_le : ∑ a : F, (Va a).card ≤ (nonzeroDirs n F).card := by
    rw [← Finset.card_biUnion hVa_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  let astar : F := selfCorrect f d x
  let p1 : ℝ := ((Va astar).card : ℝ) / ((nonzeroDirs n F).card : ℝ)
  have hp1_le : p1 ≤ 1 := by
    dsimp only [p1]
    rw [div_le_one hnd_pos]
    exact_mod_cast Finset.card_filter_le _ _
  have hp1_nn : 0 ≤ p1 := by dsimp only [p1]; positivity
  have hAx_le_sumSq : (Ax.card : ℝ) ≤ ∑ a : F, ((Va a).card : ℝ) ^ 2 := by
    have hsub : Ax ⊆ Finset.univ.biUnion fun a : F => Va a ×ˢ Va a := by
      intro vw hvw
      obtain ⟨h1, h2⟩ := hAx_fits vw hvw
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_product.mpr ⟨h1, h2⟩⟩
    have hnat : Ax.card ≤ ∑ a : F, (Va a).card ^ 2 := by
      calc Ax.card ≤ (Finset.univ.biUnion fun a : F => Va a ×ˢ Va a).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ a : F, (Va a ×ˢ Va a).card := Finset.card_biUnion_le
        _ = ∑ a : F, (Va a).card ^ 2 := by simp [Finset.card_product, sq]
    exact_mod_cast hnat
  have hrest_sq :
      (∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ) ^ 2) ≤
      (((nonzeroDirs n F).card : ℝ) - ((Va astar).card : ℝ)) ^ 2 := by
    have hsum_rest :
        (∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ)) ≤
        ((nonzeroDirs n F).card : ℝ) - ((Va astar).card : ℝ) := by
      have htot : ((Va astar).card : ℝ) + ∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ) ≤
          ((nonzeroDirs n F).card : ℝ) := by
        rw [Finset.add_sum_erase Finset.univ (fun a => ((Va a).card : ℝ)) (Finset.mem_univ astar)]
        exact_mod_cast hsum_Va_le
      linarith
    have hle_sum :
        (∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ) ^ 2) ≤
        (∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun b => ((Va b).card : ℝ))
          (fun _ _ => Nat.cast_nonneg _) ha) (Nat.cast_nonneg _)
    have hnn : 0 ≤ ∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact hle_sum.trans (pow_le_pow_left₀ hnn hsum_rest 2)
  have hratio_ip : (999 / 1000 : ℝ) * ((nonzeroDirs n F).card : ℝ) ^ 2 ≤
      ((indepPairs n F).card : ℝ) := by
    rw [card_indepPairs (by omega), card_nonzeroDirs]
    have hc1 : (((q ^ n - 1) * (q ^ n - q) : ℕ) : ℝ) =
        ((q : ℝ) ^ n - 1) * ((q : ℝ) ^ n - (q : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_sub (le_of_lt hqn_gtq),
        Nat.cast_pow, Nat.cast_one]
    have hc2 : (((q ^ n - 1 : ℕ) : ℝ)) = (q : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_pow, Nat.cast_one]
    rw [hc1, hc2]
    have hqn_ge : 1000 * (q : ℝ) ≤ (q : ℝ) ^ n := by linarith only [hq3_gt, hqn_r, hq_pos]
    have hqn1_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by linarith only [hqn_ge, hq_r]
    nlinarith only [hqn_ge, hqn1_pos, hq_r]
  have hp1_coarse : 84 / 100 ≤ p1 := by
    have h1 : (Ax.card : ℝ) ≤ ((Va astar).card : ℝ) * ((nonzeroDirs n F).card : ℝ) := by
      calc (Ax.card : ℝ) ≤ ∑ a : F, ((Va a).card : ℝ) ^ 2 := hAx_le_sumSq
        _ ≤ ∑ a : F, ((Va astar).card : ℝ) * ((Va a).card : ℝ) :=
            Finset.sum_le_sum fun a _ => by
              rw [sq]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (card_fitsVal_le_selfCorrect f d x a)) (Nat.cast_nonneg _)
        _ = ((Va astar).card : ℝ) * ∑ a : F, ((Va a).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((Va astar).card : ℝ) * ((nonzeroDirs n F).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_Va_le) (Nat.cast_nonneg _)
    have h2 : (84 / 100 : ℝ) * ((nonzeroDirs n F).card : ℝ) ^ 2 ≤
        ((Va astar).card : ℝ) * ((nonzeroDirs n F).card : ℝ) := by
      linarith only [hAx_card, hratio_ip, h1]
    dsimp only [p1]
    rw [le_div_iff₀ hnd_pos]
    have h3 : (84 / 100 : ℝ) * ((nonzeroDirs n F).card : ℝ) * ((nonzeroDirs n F).card : ℝ) ≤
        ((Va astar).card : ℝ) * ((nonzeroDirs n F).card : ℝ) := by linarith only [h2]
    exact le_of_mul_le_mul_right h3 hnd_pos
  have hp1_sharp : 90 / 100 ≤ p1 := by
    have hsplit : ∑ a : F, ((Va a).card : ℝ) ^ 2 =
        ((Va astar).card : ℝ) ^ 2 + ∑ a ∈ Finset.univ.erase astar, ((Va a).card : ℝ) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun a => ((Va a).card : ℝ) ^ 2)
        (Finset.mem_univ astar)).symm
    have hquad : (844 / 1000 : ℝ) * ((nonzeroDirs n F).card : ℝ) ^ 2 ≤
        ((Va astar).card : ℝ) ^ 2 +
          (((nonzeroDirs n F).card : ℝ) - ((Va astar).card : ℝ)) ^ 2 := by
      have hsq_nn : (0 : ℝ) ≤ ((nonzeroDirs n F).card : ℝ) ^ 2 := sq_nonneg _
      linarith only [hAx_card, hratio_ip, hAx_le_sumSq, hsplit, hrest_sq, hsq_nn]
    have hVa_eq : ((Va astar).card : ℝ) = p1 * ((nonzeroDirs n F).card : ℝ) := by
      dsimp only [p1]; rw [div_mul_cancel₀ _ hnd_pos.ne']
    rw [hVa_eq] at hquad
    have hquad_p1 : 844 / 1000 ≤ p1 ^ 2 + (1 - p1) ^ 2 := by
      have : (844 / 1000 : ℝ) * ((nonzeroDirs n F).card : ℝ) ^ 2 ≤
          (p1 ^ 2 + (1 - p1) ^ 2) * ((nonzeroDirs n F).card : ℝ) ^ 2 := by
        have halg : (p1 * ((nonzeroDirs n F).card : ℝ)) ^ 2 +
            (((nonzeroDirs n F).card : ℝ) - p1 * ((nonzeroDirs n F).card : ℝ)) ^ 2 =
            (p1 ^ 2 + (1 - p1) ^ 2) * ((nonzeroDirs n F).card : ℝ) ^ 2 := by ring
        linarith only [hquad, halg]
      exact le_of_mul_le_mul_right this (pow_pos hnd_pos 2)
    nlinarith only [hp1_coarse, hp1_le, hquad_p1]
  let wrongAx : Finset ((Fin n → F) × (Fin n → F)) :=
    Ax.filter fun vw => MvPolynomial.eval 0 (planePoly f G d x vw.1 vw.2) ≠ astar
  have hwrongAx : (wrongAx.card : ℝ) ≤ (101 / 10000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have hsub : wrongAx ⊆ (Finset.univ.erase astar).biUnion fun a : F => Va a ×ˢ Va a := by
      intro vw hvw
      have hm := Finset.mem_filter.mp hvw
      obtain ⟨h1, h2⟩ := hAx_fits vw hm.1
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_erase.mpr ⟨hm.2, Finset.mem_univ _⟩,
        Finset.mem_product.mpr ⟨h1, h2⟩⟩
    have hnat : wrongAx.card ≤ ∑ a ∈ Finset.univ.erase astar, (Va a).card ^ 2 := by
      calc wrongAx.card ≤ ((Finset.univ.erase astar).biUnion fun a => Va a ×ˢ Va a).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ a ∈ Finset.univ.erase astar, (Va a ×ˢ Va a).card := Finset.card_biUnion_le
        _ = _ := by simp [Finset.card_product, sq]
    have hreal : (wrongAx.card : ℝ) ≤
        (((nonzeroDirs n F).card : ℝ) - ((Va astar).card : ℝ)) ^ 2 :=
      (Nat.cast_le.mpr hnat).trans (by simpa using hrest_sq)
    have hVa_eq : ((Va astar).card : ℝ) = p1 * ((nonzeroDirs n F).card : ℝ) := by
      dsimp only [p1]; rw [div_mul_cancel₀ _ hnd_pos.ne']
    rw [hVa_eq] at hreal
    have hsq_le : (1 - p1) ^ 2 ≤ 1 / 100 := by nlinarith only [hp1_sharp, hp1_le]
    have hnd_sq : (((nonzeroDirs n F).card : ℝ) - p1 * ((nonzeroDirs n F).card : ℝ)) ^ 2 =
        (1 - p1) ^ 2 * ((nonzeroDirs n F).card : ℝ) ^ 2 := by ring
    rw [hnd_sq] at hreal
    have hsq_nn : (0 : ℝ) ≤ ((nonzeroDirs n F).card : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hreal, hsq_le, hratio_ip, hsq_nn]
  have hfail :
      (((indepPairs n F).filter fun vw => ¬ GoodPlaneMatch f G d x vw.1 vw.2).card : ℝ) ≤
      (164 / 1000 : ℝ) * ((indepPairs n F).card : ℝ) := by
    have hsub : ((indepPairs n F).filter fun vw => ¬ GoodPlaneMatch f G d x vw.1 vw.2) ⊆
        badP ∪ badA1 ∪ badA2 ∪ wrongAx := by
      intro vw hvw
      have hm := Finset.mem_filter.mp hvw
      by_cases hg : GoodPlane f G x vw.1 vw.2
      · by_cases h1 : axisError1 f G d x vw.1 vw.2 ≤ 9 / 20
        · by_cases h2 : axisError2 f G d x vw.1 vw.2 ≤ 9 / 20
          · refine Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, hg, h1, h2⟩, ?_⟩)
            intro heq; exact hm.2 ⟨hg, heq⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hm.1, hg, lt_of_not_ge h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hm.1, hg, lt_of_not_ge h1⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hm.1, hg⟩)))
    have hnat : ((indepPairs n F).filter fun vw => ¬ GoodPlaneMatch f G d x vw.1 vw.2).card ≤
        badP.card + badA1.card + badA2.card + wrongAx.card := by
      calc _ ≤ (badP ∪ badA1 ∪ badA2 ∪ wrongAx).card := Finset.card_le_card hsub
        _ ≤ _ := (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have hreal :
        (((indepPairs n F).filter fun vw => ¬ GoodPlaneMatch f G d x vw.1 vw.2).card : ℝ) ≤
        (badP.card : ℝ) + (badA1.card : ℝ) + (badA2.card : ℝ) + (wrongAx.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨hfail, ?_⟩
  dsimp only [p1, Va, astar] at hp1_sharp
  rwa [le_div_iff₀ hnd_pos] at hp1_sharp

/-- Coarse proximity of `selfCorrect f d` to `f`: `pointError f (selfCorrect f d) ≤ 1 / 10`. -/
theorem pointError_selfCorrect_le {n d : ℕ} (hn : 3 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F) :
    pointError f (selfCorrect f d) ≤ 1 / 10 := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqn_gt1 : 1 < q ^ n := by
    calc 1 < q := by omega
      _ = q ^ 1 := (pow_one _).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hnd_pos : (0 : ℝ) < ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hqn_pos : (0 : ℝ) < (q ^ n : ℝ) := by positivity
  have hbad_triple (x : Fin n → F) (hx : f x ≠ selfCorrect f d x)
      (v : Fin n → F) (hv : FitsVal f d x v (selfCorrect f d x)) (t : F) :
      f x ≠ (G (x - t • v) v).eval t ∨
      (9 / 20 : ℝ) <
        ((Finset.univ.filter fun s : F =>
          s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ) / ((q : ℝ) - 1) := by
    by_contra h
    push Not at h
    have hr_fits : FitsVal f d x v (f x) := by
      refine ⟨(G (x - t • v) v).comp (Polynomial.X + Polynomial.C t), ?_, ?_, ?_⟩
      · calc ((G (x - t • v) v).comp (Polynomial.X + Polynomial.C t)).natDegree
            ≤ (G (x - t • v) v).natDegree * (Polynomial.X + Polynomial.C t).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul (hG _ _) (by simp)
          _ = d := mul_one d
      · simp [Polynomial.eval_comp, h.1]
      · simpa [Polynomial.eval_comp] using h.2
    exact hx (fitsVal_unique hq hd hr_fits hv)
  let err1 : ℝ := ∑ x : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t : F,
    if f x ≠ (G (x - t • v) v).eval t then (1 : ℝ) else 0
  let err2 : ℝ := ∑ x : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t : F,
    ((Finset.univ.filter fun s : F =>
      s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ) / ((q : ℝ) - 1)
  have herr1_eq :
      err1 = linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) := by
    dsimp only [err1]
    have hreidx (v : Fin n → F) (t : F) :
        (∑ x : Fin n → F, if f x ≠ (G (x - t • v) v).eval t then (1 : ℝ) else 0) =
        ∑ u : Fin n → F, if f (u + t • v) ≠ (G u v).eval t then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.subRight (t • v))
        (fun x => if f x ≠ (G (x - t • v) v).eval t then (1 : ℝ) else 0)
        (fun u => if f (u + t • v) ≠ (G u v).eval t then (1 : ℝ) else 0)
        fun x => by simp only [Equiv.subRight_apply, sub_add_cancel]
    calc _ = ∑ v ∈ nonzeroDirs n F, ∑ t : F, ∑ x : Fin n → F,
              if f x ≠ (G (x - t • v) v).eval t then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v ∈ nonzeroDirs n F, ∑ t : F, ∑ u : Fin n → F,
              if f (u + t • v) ≠ (G u v).eval t then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => hreidx v t
      _ = ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
              ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ) := by
            rw [Finset.sum_comm]
            calc _ = ∑ t : F, ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
                      if f (u + t • v) ≠ (G u v).eval t then (1 : ℝ) else 0 :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : Fin n → F, ∑ t : F, ∑ v ∈ nonzeroDirs n F,
                      if f (u + t • v) ≠ (G u v).eval t then (1 : ℝ) else 0 := Finset.sum_comm
              _ = ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t : F,
                      if f (u + t • v) ≠ (G u v).eval t then (1 : ℝ) else 0 :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                    rw [Finset.card_filter, Nat.cast_sum]
                    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ = _ := by
        rw [linePointError_eq_sum_div]; dsimp only [q]; rw [div_mul_cancel₀ _ (by positivity)]
  have herr2_le : err2 ≤
      ((q : ℝ) / ((q : ℝ) - 1)) * linePointError f G *
        ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) := by
    dsimp only [err2]
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hinner (x v : Fin n → F) (t : F) :
        ((Finset.univ.filter fun s : F =>
          s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ) ≤
        ((Finset.univ.filter fun r : F =>
          f ((x - t • v) + r • v) ≠ (G (x - t • v) v).eval r).card : ℝ) := by
      have hnat :
          (Finset.univ.filter fun s : F =>
            s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card ≤
          (Finset.univ.filter fun r : F =>
            f ((x - t • v) + r • v) ≠ (G (x - t • v) v).eval r).card := by
        refine Finset.card_le_card_of_injOn (fun s => s + t) (fun s hs => ?_)
          (fun _ _ _ _ heq => add_right_cancel heq)
        have hne := (Finset.mem_filter.mp hs).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hvec : (x - t • v) + (s + t) • v = x + s • v := by
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rwa [hvec]
      exact_mod_cast hnat
    have hsum_ub :
        (∑ x : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t : F,
          ((Finset.univ.filter fun s : F =>
            s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ)) ≤
        (q : ℝ) * (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)))
          := by
      calc _ ≤ ∑ x : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t : F,
                ((Finset.univ.filter fun r : F =>
                  f ((x - t • v) + r • v) ≠ (G (x - t • v) v).eval r).card : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun t _ => hinner x v t
        _ = ∑ v ∈ nonzeroDirs n F, ∑ t : F, ∑ x : Fin n → F,
                ((Finset.univ.filter fun r : F =>
                  f ((x - t • v) + r • v) ≠ (G (x - t • v) v).eval r).card : ℝ) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v ∈ nonzeroDirs n F, ∑ _t : F, ∑ u : Fin n → F,
                ((Finset.univ.filter fun r : F =>
                  f (u + r • v) ≠ (G u v).eval r).card : ℝ) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ =>
                Fintype.sum_equiv (Equiv.subRight (t • v))
                  (fun x => ((Finset.univ.filter fun r : F =>
                    f ((x - t • v) + r • v) ≠ (G (x - t • v) v).eval r).card : ℝ))
                  (fun u => ((Finset.univ.filter fun r : F =>
                    f (u + r • v) ≠ (G u v).eval r).card : ℝ))
                  (fun _ => rfl)
        _ = (q : ℝ) * ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
                ((Finset.univ.filter fun r : F =>
                  f (u + r • v) ≠ (G u v).eval r).card : ℝ) := by
              simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
              rw [Finset.sum_comm]
        _ = _ := by
          rw [linePointError_eq_sum_div]; dsimp only [q]; rw [div_mul_cancel₀ _ (by positivity)]
    simp_rw [← Finset.sum_div]
    rw [div_le_iff₀ hq1_pos]
    calc _ ≤ (q : ℝ) * (linePointError f G *
              ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) := hsum_ub
      _ = _ := by field_simp [hq1_pos.ne']
  have hlb :
      (90 / 100 : ℝ) * pointError f (selfCorrect f d) *
        ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) ≤
      err1 + (20 / 9 : ℝ) * err2 := by
    have hpt (x : Fin n → F) (v : Fin n → F) (t : F) :
        (if f x ≠ selfCorrect f d x ∧ FitsVal f d x v (selfCorrect f d x) then (1 : ℝ) else 0) ≤
        (if f x ≠ (G (x - t • v) v).eval t then (1 : ℝ) else 0) +
        (20 / 9 : ℝ) *
          (((Finset.univ.filter fun s : F =>
            s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ) / ((q : ℝ) - 1)) := by
      have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hnn : 0 ≤ ((Finset.univ.filter fun s : F =>
          s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ) / ((q : ℝ) - 1) :=
        div_nonneg (Nat.cast_nonneg _) hq1_pos.le
      by_cases hcond : f x ≠ selfCorrect f d x ∧ FitsVal f d x v (selfCorrect f d x)
      · rw [ite_eq_left hcond]
        rcases hbad_triple x hcond.1 v hcond.2 t with h1 | h2
        · rw [ite_eq_left h1]; linarith
        · have h0 : (0 : ℝ) ≤ if f x ≠ (G (x - t • v) v).eval t then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
      · rw [ite_eq_right hcond]
        have h0 : (0 : ℝ) ≤ if f x ≠ (G (x - t • v) v).eval t then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    have hsum_pt :
        (∑ x : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ _t : F,
          if f x ≠ selfCorrect f d x ∧ FitsVal f d x v (selfCorrect f d x) then (1 : ℝ) else 0) ≤
        err1 + (20 / 9 : ℝ) * err2 := by
      calc _ ≤ ∑ x : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t : F,
                ((if f x ≠ (G (x - t • v) v).eval t then (1 : ℝ) else 0) +
                  (20 / 9 : ℝ) *
                    (((Finset.univ.filter fun s : F =>
                      s ≠ 0 ∧ f (x + s • v) ≠ (G (x - t • v) v).eval (s + t)).card : ℝ) /
                      ((q : ℝ) - 1))) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun t _ => hpt x v t
        _ = err1 + (20 / 9 : ℝ) * err2 := by
            dsimp only [err1, err2]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine le_trans ?_ hsum_pt
    have hx_lb (x : Fin n → F) :
        (if f x ≠ selfCorrect f d x then
          (90 / 100 : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)
        else 0) ≤
        ∑ v ∈ nonzeroDirs n F, ∑ _t : F,
          if f x ≠ selfCorrect f d x ∧ FitsVal f d x v (selfCorrect f d x) then (1 : ℝ) else 0 := by
      by_cases hx : f x ≠ selfCorrect f d x
      · rw [ite_eq_left hx]
        have h1 : (∑ v ∈ nonzeroDirs n F, ∑ _t : F,
            if f x ≠ selfCorrect f d x ∧ FitsVal f d x v (selfCorrect f d x) then (1 : ℝ) else 0) =
            (q : ℝ) * (((nonzeroDirs n F).filter fun v =>
              FitsVal f d x v (selfCorrect f d x)).card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => by
            by_cases h : FitsVal f d x v (selfCorrect f d x) <;> simp [hx, h]
        rw [h1]
        have hd90 := (selfCorrect_densities hn hd hG hδ hq x).2
        nlinarith only [hd90, hq_pos]
      · simp [hx]
    calc (90 / 100 : ℝ) * pointError f (selfCorrect f d) *
          ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))
        = ∑ x : Fin n → F,
            if f x ≠ selfCorrect f d x then
              (90 / 100 : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)
            else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [pointError_eq_card_div]; dsimp only [q]; field_simp [hqn_pos.ne']
      _ ≤ _ := Finset.sum_le_sum fun x _ => hx_lb x
  have htot_pos : (0 : ℝ) < (q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ) := by positivity
  have hqrat : (q : ℝ) / ((q : ℝ) - 1) ≤ 1001 / 1000 := by
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hq1_pos]; linarith
  have hcomb :
      (90 / 100 : ℝ) * pointError f (selfCorrect f d) *
        ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) ≤
      (1 + (20 / 9 : ℝ) * (1001 / 1000 : ℝ)) * (1 / 100 : ℝ) *
        ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) := by
    have hnn := linePointError_nonneg f G
    have h1 : (q : ℝ) / ((q : ℝ) - 1) * linePointError f G ≤ (1001 / 1000) * (1 / 100) :=
      mul_le_mul hqrat hδ hnn (by norm_num)
    nlinarith
  have hdiv := le_of_mul_le_mul_right hcomb htot_pos
  linarith

end Papers.arxiv_2403_02543
