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

public import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_02543.LowDegreeTest

import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic and Statistical Building Blocks for the Outer PCP of `NEXP`

This module proves the algebraic and probabilistic lemmas supporting the outer low-degree PCP for
`NEXP` in `arXiv:2403.02543`:

- **Boolean-cube Combinatorial Nullstellensatz** (`boolean_cube_nullstellensatz`):
  any polynomial vanishing on `{0, 1}^N` lies in `⟨X_i^2 - X_i⟩` with degree-bounded quotients.
- **Unrestricted Boolean soundness** (`satisfiable_toCNF_of_forall_eval_base_eq_zero'`) and
  total-degree bound (`clauseUnsatPoly_totalDegree_le_of_totalDegree`) for `clauseUnsatPoly`.
- **Factor-of-`N`-free vector low-degree test** (`vector_ldt_of_ldt`) via univariate packing
  `f_Q(z, t) = ∑_{i < N} B(z)_i t^i`.
- **Quantitative uniformity of modular bit-chunk sampling** (`mod_uniform_ge`, `mod_uniform_le`).
- **Line-based point self-correction** (`selfCorrect_point_error`).

## Main results

* `Papers.arxiv_2403_02543.boolean_cube_nullstellensatz`
* `Papers.arxiv_2403_02543.satisfiable_toCNF_of_forall_eval_base_eq_zero'`
* `Papers.arxiv_2403_02543.clauseUnsatPoly_totalDegree_le_of_totalDegree`
* `Papers.arxiv_2403_02543.vector_ldt_of_ldt`
* `Papers.arxiv_2403_02543.mod_uniform_ge`, `Papers.arxiv_2403_02543.mod_uniform_le`
* `Papers.arxiv_2403_02543.selfCorrect_point_error`
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.MIP MvPolynomial
open scoped BigOperators

/-! ### Part 1: Boolean-Cube Combinatorial Nullstellensatz -/

/-- Extract the coefficient of `X (Fin.last N) ^ j` from an `(N + 1)`-variate polynomial `H`. -/
noncomputable def extractLastCoeff {N : ℕ} {F : Type*} [CommSemiring F]
    (H : MvPolynomial (Fin (N + 1)) F) (j : ℕ) : MvPolynomial (Fin N) F :=
  ∑ m ∈ H.support.filter (fun m => m (Fin.last N) = j),
    monomial (Finsupp.equivFunOnFinite.symm fun i : Fin N => m i.castSucc) (H.coeff m)

theorem totalDegree_extractLastCoeff_le {N : ℕ} {F : Type*} [CommSemiring F]
    (H : MvPolynomial (Fin (N + 1)) F) (j : ℕ) :
    (extractLastCoeff H j).totalDegree ≤ H.totalDegree := by
  unfold extractLastCoeff
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm_supp : m ∈ H.support := (Finset.mem_filter.mp hm).1
  refine (totalDegree_monomial_le _ _).trans ?_
  have hle : (Finsupp.equivFunOnFinite.symm fun i : Fin N => m i.castSucc).sum (fun _ e => e) ≤
      m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_castSucc]
    have hfun : ∀ i : Fin N,
        (Finsupp.equivFunOnFinite.symm fun k : Fin N => m k.castSucc) i = m i.castSucc :=
      fun _ => rfl
    simp only [hfun]
    exact Nat.le_add_right _ _
  exact hle.trans (Finset.le_sup (f := fun s : Fin (N + 1) →₀ ℕ => s.sum fun _ e => e) hm_supp)

theorem degreeOf_extractLastCoeff_le {N : ℕ} {F : Type*} [CommSemiring F]
    (H : MvPolynomial (Fin (N + 1)) F) (j : ℕ) (i : Fin N) :
    (extractLastCoeff H j).degreeOf i ≤ H.degreeOf i.castSucc := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun s hs => ?_
  have hs' := mem_support_iff.mp hs
  rw [extractLastCoeff, coeff_sum] at hs'
  obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
  have hm_supp : m ∈ H.support := (Finset.mem_filter.mp hm).1
  rw [coeff_monomial] at hmne
  have hms : (Finsupp.equivFunOnFinite.symm fun k : Fin N => m k.castSucc) = s := by
    by_contra hne
    simp [hne] at hmne
  have hsi : s i = m i.castSucc := by
    rw [← hms]
    rfl
  rw [hsi]
  exact Finset.le_sup (f := fun m : Fin (N + 1) →₀ ℕ => m i.castSucc) hm_supp

theorem eval_eq_sum_extractLastCoeff {N : ℕ} {F : Type*} [CommSemiring F]
    (H : MvPolynomial (Fin (N + 1)) F) (z : Fin N → F) (t : F) :
    MvPolynomial.eval (Fin.snoc z t) H =
      ∑ j ∈ Finset.range (H.totalDegree + 1),
        MvPolynomial.eval z (extractLastCoeff H j) * t ^ j := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  have hmaps : ∀ m ∈ H.support, m (Fin.last N) ∈ Finset.range (H.totalDegree + 1) := by
    intro m hm
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : m (Fin.last N) ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last N))
    exact hle.trans (Finset.le_sup (f := fun s : Fin (N + 1) →₀ ℕ => s.sum fun _ e => e) hm)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extractLastCoeff, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmj : m (Fin.last N) = j := (Finset.mem_filter.mp hm).2
  rw [eval_monomial, eval_monomial, mul_assoc]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hmj]
  rfl

private theorem multilinear_eq_zero_of_eval_bitPoint {N : ℕ} {F : Type*} [Field F] :
    ∀ (R : MvPolynomial (Fin N) F),
      (∀ i : Fin N, R.degreeOf i ≤ 1) →
      (∀ y : Fin N → Bool, MvPolynomial.eval (bitPoint y) R = 0) →
      R = 0 := by
  induction N with
  | zero =>
    intro R _ hR
    have h0 := hR Fin.elim0
    ext m
    have hm0 : m = 0 := Finsupp.ext fun i => Fin.elim0 i
    subst hm0
    have hev : MvPolynomial.eval (bitPoint Fin.elim0) R = R.coeff 0 := by
      conv_lhs => rw [R.as_sum]
      rw [map_sum]
      by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ R.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm; exact absurd (Finsupp.ext fun i => Fin.elim0 i) hm
        · intro h; exact absurd h0s h
      · have hc0 : R.coeff 0 = 0 := by simpa [mem_support_iff] using h0s
        rw [hc0]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmz : m = 0 := Finsupp.ext fun i => Fin.elim0 i
        rw [hmz] at hm
        exact absurd hm h0s
    rw [← hev, h0]
    simp
  | succ N ih =>
    intro R hdeg hR
    have hR0 : extractLastCoeff R 0 = 0 := by
      refine ih _ (fun i =>
        (degreeOf_extractLastCoeff_le R 0 i).trans (hdeg i.castSucc)) fun y => ?_
      have h0 := hR (Fin.snoc y false)
      have hbp : bitPoint (R := F) (Fin.snoc y false) = Fin.snoc (bitPoint y) 0 := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [bitPoint, bitVal]
        · simp [bitPoint]
      rw [hbp, eval_eq_sum_extractLastCoeff] at h0
      have hterm0 : (∑ j ∈ Finset.range (R.totalDegree + 1),
          MvPolynomial.eval (bitPoint y) (extractLastCoeff R j) * (0 : F) ^ j) =
          MvPolynomial.eval (bitPoint y) (extractLastCoeff R 0) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [zero_pow hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
      exact hterm0.symm.trans h0
    have hR1 : extractLastCoeff R 1 = 0 := by
      refine ih _ (fun i =>
        (degreeOf_extractLastCoeff_le R 1 i).trans (hdeg i.castSucc)) fun y => ?_
      have h1 := hR (Fin.snoc y true)
      have hbp : bitPoint (R := F) (Fin.snoc y true) = Fin.snoc (bitPoint y) 1 := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [bitPoint, bitVal]
        · simp [bitPoint]
      rw [hbp, eval_eq_sum_extractLastCoeff] at h1
      have hhigh : ∀ j, 2 ≤ j → extractLastCoeff R j = 0 := by
        intro j hj
        unfold extractLastCoeff
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmj := (Finset.mem_filter.mp hm).2
        have hle : m (Fin.last N) ≤ R.degreeOf (Fin.last N) := by
          rw [degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin (N + 1) →₀ ℕ => s (Fin.last N))
            (Finset.mem_filter.mp hm).1
        have := hdeg (Fin.last N)
        omega
      have hsum_eq : (∑ j ∈ Finset.range (R.totalDegree + 1),
          MvPolynomial.eval (bitPoint y) (extractLastCoeff R j) * (1 : F) ^ j) =
          MvPolynomial.eval (bitPoint y) (extractLastCoeff R 1) := by
        by_cases h1in : 1 ∈ Finset.range (R.totalDegree + 1)
        · rw [Finset.sum_eq_single 1]
          · simp
          · intro j _ hj
            rcases eq_or_ne j 0 with rfl | hj0
            · simp [hR0]
            · simp [hhigh j (by omega)]
          · intro h; exact absurd h1in h
        · have htd0 : R.totalDegree = 0 := by
            rw [Finset.mem_range] at h1in; omega
          have h1z : extractLastCoeff R 1 = 0 := by
            unfold extractLastCoeff
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmj := (Finset.mem_filter.mp hm).2
            have hmle : m (Fin.last N) ≤ R.totalDegree := by
              have hle1 : m (Fin.last N) ≤ m.sum (fun _ e => e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
              exact hle1.trans (Finset.le_sup
                (f := fun s : Fin (N + 1) →₀ ℕ => s.sum fun _ e => e)
                (Finset.mem_filter.mp hm).1)
            omega
          simp only [h1z, map_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have : j = 0 := by rw [Finset.mem_range] at hj; omega
          subst this; simp [hR0]
      exact hsum_eq.symm.trans h1
    ext m
    simp only [AddMonoidAlgebra.coeff_zero]
    by_contra hmne
    have hms : m ∈ R.support := mem_support_iff.mpr hmne
    have hmle : m (Fin.last N) ≤ 1 := by
      have h1 : m (Fin.last N) ≤ R.degreeOf (Fin.last N) := by
        rw [degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin (N + 1) →₀ ℕ => s (Fin.last N)) hms
      exact h1.trans (hdeg (Fin.last N))
    let s : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin N => m i.castSucc
    have hcoeff_ext (j : ℕ) (hmj : m (Fin.last N) = j) :
        (extractLastCoeff R j).coeff s = R.coeff m := by
      rw [extractLastCoeff, coeff_sum, Finset.sum_eq_single m]
      · simp [coeff_monomial, s]
      · intro m' hm' hne
        rw [coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          refine Finsupp.ext fun i => Fin.lastCases ?_ (fun k => ?_) i
          · exact (Finset.mem_filter.mp hm').2.trans hmj.symm
          · exact congrFun (congrArg DFunLike.coe heq) k
        · rfl
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hms, hmj⟩) hnot
    have hcases : m (Fin.last N) = 0 ∨ m (Fin.last N) = 1 := by omega
    rcases hcases with h0 | h1
    · have := hcoeff_ext 0 h0; rw [hR0] at this; simp at this; exact hmne this.symm
    · have := hcoeff_ext 1 h1; rw [hR1] at this; simp at this; exact hmne this.symm

private theorem reduce_one_var {N : ℕ} {F : Type*} [Field F] (i : Fin N)
    (P : MvPolynomial (Fin N) F) :
    ∃ Q R : MvPolynomial (Fin N) F,
      Q.totalDegree ≤ P.totalDegree ∧
      R.totalDegree ≤ P.totalDegree ∧
      R.degreeOf i ≤ 1 ∧
      (∀ j : Fin N, j ≠ i → R.degreeOf j ≤ P.degreeOf j) ∧
      P = (X i ^ 2 - X i) * Q + R := by
  classical
  have hpow (k : ℕ) : ∃ q : MvPolynomial (Fin N) F,
      q.totalDegree ≤ k ∧
      (X i : MvPolynomial (Fin N) F) ^ k =
        (X i ^ 2 - X i) * q + if k = 0 then 1 else X i := by
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      rcases k with _ | k
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨q, hqdeg, hqeq⟩ := ih
        refine ⟨X i ^ k + q, ?_, ?_⟩
        · refine (totalDegree_add _ _).trans (max_le ?_ (hqdeg.trans (by omega)))
          exact (totalDegree_pow _ _).trans (by
            have : (X i : MvPolynomial (Fin N) F).totalDegree ≤ 1 := totalDegree_X_le _
            nlinarith)
        · simp only [Nat.succ_ne_zero, ↓reduceIte] at hqeq ⊢
          calc (X i : MvPolynomial (Fin N) F) ^ (k + 2)
              = (X i ^ 2 - X i) * X i ^ k + X i ^ (k + 1) := by ring
            _ = (X i ^ 2 - X i) * X i ^ k + ((X i ^ 2 - X i) * q + X i) := by rw [hqeq]
            _ = (X i ^ 2 - X i) * (X i ^ k + q) + X i := by ring
  let splitMon (m : Fin N →₀ ℕ) : MvPolynomial (Fin N) F :=
    monomial (m.erase i) (1 : F)
  have hmon_eq (m : Fin N →₀ ℕ) :
      (monomial m (1 : F) : MvPolynomial (Fin N) F) = splitMon m * X i ^ (m i) := by
    simp only [splitMon, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine congrArg (fun s => monomial s (1 : F)) (Finsupp.ext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp [Finsupp.erase_ne hj, Ne.symm hj]
  have hmon_step (m : Fin N →₀ ℕ) :
      ∃ q r : MvPolynomial (Fin N) F,
        q.totalDegree ≤ m.sum (fun _ e => e) ∧
        r.totalDegree ≤ m.sum (fun _ e => e) ∧
        r.degreeOf i ≤ 1 ∧
        (∀ j, j ≠ i → r.degreeOf j ≤ m j) ∧
        monomial m (1 : F) = (X i ^ 2 - X i) * q + r := by
    obtain ⟨q₀, hq₀deg, hq₀eq⟩ := hpow (m i)
    let q := splitMon m * q₀
    let r := splitMon m * (if m i = 0 then 1 else X i)
    have hmsum : (m.erase i).sum (fun _ e => e) + m i = m.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [← Finset.add_sum_erase _ (fun j => m j) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => m.erase i j) (Finset.mem_univ i)]
      simp only [Finsupp.erase_same, zero_add]
      have herase : ∑ j ∈ Finset.univ.erase i, m.erase i j =
          ∑ j ∈ Finset.univ.erase i, m j :=
        Finset.sum_congr rfl fun j hj => Finsupp.erase_ne (Finset.mem_erase.mp hj).1
      rw [herase, add_comm]
    have hsplit_deg : (splitMon m).totalDegree ≤ (m.erase i).sum (fun _ e => e) :=
      totalDegree_monomial_le _ _
    refine ⟨q, r, ?_, ?_, ?_, ?_, ?_⟩
    · exact (totalDegree_mul _ _).trans (by omega)
    · refine (totalDegree_mul _ _).trans ?_
      by_cases hm0 : m i = 0
      · simp only [hm0, ↓reduceIte, totalDegree_one, add_zero]
        omega
      · have hX1 : (X i : MvPolynomial (Fin N) F).totalDegree ≤ 1 := totalDegree_X_le _
        simp only [hm0, ↓reduceIte]
        omega
    · refine (degreeOf_mul_le i _ _).trans ?_
      have hsp0 : (splitMon m).degreeOf i = 0 := by
        unfold splitMon
        rw [degreeOf_monomial_eq _ _ one_ne_zero]
        simp
      rw [hsp0, zero_add]
      split_ifs
      · simp [degreeOf_one]
      · rw [degreeOf_X_self]
    · intro j hj
      refine (degreeOf_mul_le j _ _).trans ?_
      have hspj : (splitMon m).degreeOf j = m j := by
        unfold splitMon
        rw [degreeOf_monomial_eq _ _ one_ne_zero, Finsupp.erase_ne hj]
      rw [hspj]
      split_ifs
      · simp [degreeOf_one]
      · rw [degreeOf_X_of_ne hj, add_zero]
    · rw [hmon_eq m, hq₀eq, mul_add]
      ring
  choose qm rm hqm_deg hrm_deg hrm_i hrm_j hmon_decomp using hmon_step
  refine ⟨∑ m ∈ P.support, C (P.coeff m) * qm m, ∑ m ∈ P.support, C (P.coeff m) * rm m,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine ((totalDegree_mul _ _).trans ?_).trans ((hqm_deg m).trans ?_)
    · simp
    · exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hm
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine ((totalDegree_mul _ _).trans ?_).trans ((hrm_deg m).trans ?_)
    · simp
    · exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hm
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs => ?_
    have hs' := mem_support_iff.mp hs
    rw [coeff_sum] at hs'
    obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
    have hsm : s ∈ (C (P.coeff m) * rm m).support := mem_support_iff.mpr hmne
    have hle : s i ≤ (C (P.coeff m) * rm m).degreeOf i := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin N →₀ ℕ => t i) hsm
    exact hle.trans ((degreeOf_C_mul_le _ _ _).trans (hrm_i m))
  · intro j hj
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs => ?_
    have hs' := mem_support_iff.mp hs
    rw [coeff_sum] at hs'
    obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
    have hsm : s ∈ (C (P.coeff m) * rm m).support := mem_support_iff.mpr hmne
    have hle : s j ≤ (C (P.coeff m) * rm m).degreeOf j := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin N →₀ ℕ => t j) hsm
    have hmj : m j ≤ P.degreeOf j := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin N →₀ ℕ => t j) hm
    exact hle.trans ((degreeOf_C_mul_le _ _ _).trans ((hrm_j m j hj).trans hmj))
  · conv_lhs => rw [P.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmc : monomial m (P.coeff m) = C (P.coeff m) * monomial m (1 : F) := by
      rw [C_mul_monomial, mul_one]
    rw [hmc, hmon_decomp m]
    ring

/-- **Boolean-cube Combinatorial Nullstellensatz**: every polynomial `P` vanishing on `{0, 1}^N`
belongs to the ideal `⟨X_i ^ 2 - X_i⟩` with quotients of total degree at most `P.totalDegree`. -/
theorem boolean_cube_nullstellensatz {N : ℕ} {F : Type*} [Field F] (P : MvPolynomial (Fin N) F)
    (hP : ∀ y : Fin N → Bool, MvPolynomial.eval (bitPoint y) P = 0) :
    ∃ B : Fin N → MvPolynomial (Fin N) F,
      (∀ i, (B i).totalDegree ≤ P.totalDegree) ∧
      P = ∑ i : Fin N, (X i ^ 2 - X i) * B i := by
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ (B : Fin N → MvPolynomial (Fin N) F) (R : MvPolynomial (Fin N) F),
        (∀ i, (B i).totalDegree ≤ P.totalDegree) ∧
        (∀ i : Fin N, k ≤ i.val → B i = 0) ∧
        R.totalDegree ≤ P.totalDegree ∧
        (∀ i : Fin N, i.val < k → R.degreeOf i ≤ 1) ∧
        P = (∑ i : Fin N, (X i ^ 2 - X i) * B i) + R := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => 0, P, fun _ => by simp, fun _ _ => rfl, le_rfl, fun i hi => by omega,
        by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, R, hBdeg, hB0, hRdeg, hRle, hPeq⟩ := ih (by omega)
      let idx : Fin N := ⟨k, hk⟩
      obtain ⟨Q, R', hQdeg, hR'deg, hR'i, hR'j, hReq⟩ := reduce_one_var idx R
      let B' : Fin N → MvPolynomial (Fin N) F := fun i => if i = idx then Q else B i
      refine ⟨B', R', ?_, ?_, hR'deg.trans hRdeg, ?_, ?_⟩
      · intro i
        by_cases hi : i = idx
        · simp [B', hi, hQdeg.trans hRdeg]
        · simp [B', hi, hBdeg i]
      · intro i hi
        have hne : i ≠ idx := fun h => by
          have : i.val = k := congrArg Fin.val h
          omega
        simp [B', hne, hB0 i (by omega)]
      · intro i hi
        by_cases hix : i = idx
        · subst hix; exact hR'i
        · exact (hR'j i hix).trans (hRle i (by
            have : i.val ≠ k := fun h => hix (Fin.ext h)
            omega))
      · have hsum_eq : ∑ i : Fin N, (X i ^ 2 - X i) * B' i =
            (∑ i : Fin N, (X i ^ 2 - X i) * B i) + (X idx ^ 2 - X idx) * Q := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
            ← Finset.add_sum_erase _ (fun i => (X i ^ 2 - X i) * B i) (Finset.mem_univ idx)]
          have hBidx : B idx = 0 := hB0 idx le_rfl
          have herase : ∑ i ∈ Finset.univ.erase idx, (X i ^ 2 - X i) * B' i =
              ∑ i ∈ Finset.univ.erase idx, (X i ^ 2 - X i) * B i :=
            Finset.sum_congr rfl fun i hi => by
              have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
              simp [B', hne]
          rw [herase, hBidx, mul_zero, zero_add]
          simp [B', add_comm]
        rw [hPeq, hReq, hsum_eq]
        ring
  obtain ⟨B, R, hBdeg, -, -, hRle, hPeq⟩ := hstep N le_rfl
  have hRzero : ∀ y : Fin N → Bool, MvPolynomial.eval (bitPoint y) R = 0 := by
    intro y
    have h0 := hP y
    rw [hPeq, map_add, map_sum] at h0
    have hsum0 : ∑ i : Fin N, MvPolynomial.eval (bitPoint y) ((X i ^ 2 - X i) * B i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [map_mul, map_sub, map_pow, eval_X, bitPoint]
      cases y i <;> simp [bitVal]
    rw [hsum0, zero_add] at h0
    exact h0
  have hR_eq : R = 0 := multilinear_eq_zero_of_eval_bitPoint R (fun i => hRle i i.isLt) hRzero
  rw [hR_eq, add_zero] at hPeq
  exact ⟨B, hBdeg, hPeq⟩

/-- Unconditional Boolean soundness of `gateTracePoly * clauseUnsatPoly` for any assignment
polynomial `A` (without requiring `A ∈ restrictDegree (Fin L) F 1`). -/
theorem satisfiable_toCNF_of_forall_eval_base_eq_zero' {Q L : ℕ} {F : Type*} [Field F]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) F)
    (hA : ∀ y : Fin (Q + c.size) → Bool,
      MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0) :
    (SuccinctVerifier.toCNF c).Satisfiable := by
  classical
  refine ⟨fun b => decide (MvPolynomial.eval (bitPoint b) A = 1), ?_⟩
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
  intro idx
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  let trace := evalCode interpretation false (List.ofFn idx) c.code.1
  let w : Fin c.size → Bool := fun j => trace.getD (Q + j.val) false
  have hw : ∀ j : Fin c.size, w j = trace.getD (Q + j.val) false := fun _ => rfl
  have h0 := hA (Fin.append idx w)
  rw [map_mul, eval_gateTracePoly_bitPoint] at h0
  split_ifs at h0 with hok
  · rw [one_mul, eval_clauseUnsatPoly_trace c A idx hw] at h0
    obtain ⟨r, -, hr0⟩ := Finset.prod_eq_zero_iff.mp h0
    refine ⟨r, ?_⟩
    dsimp only at hr0
    cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r)
    · rw [hs] at hr0
      simp only [Bool.false_eq_true, ↓reduceIte] at hr0
      simp [hr0]
    · rw [hs] at hr0
      simp only [↓reduceIte, sub_eq_zero] at hr0
      simp [hr0.symm]
  · exact absurd hw hok

/-- Total-degree bound for `clauseUnsatPoly c A` from a total-degree bound on `A`. -/
theorem clauseUnsatPoly_totalDegree_le_of_totalDegree {Q L d : ℕ} {R : Type*} [CommRing R]
    (c : Circuit signature Q (3 * (L + 1))) {A : MvPolynomial (Fin L) R}
    (hA : A.totalDegree ≤ d) :
    (clauseUnsatPoly c A).totalDegree ≤ 3 * (d + 1) := by
  unfold clauseUnsatPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ r : Fin 3, _ ≤ ∑ _r : Fin 3, (d + 1) := Finset.sum_le_sum fun r _ => by
        dsimp only
        have hval : (rename (fun i : Fin L =>
            (⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩ :
              Fin (Q + c.size))) A).totalDegree ≤ d :=
          (totalDegree_rename_le _ A).trans hA
        have hsign : (X ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat, Wire.toNat_lt _⟩ :
            MvPolynomial (Fin (Q + c.size)) R).totalDegree ≤ 1 := totalDegree_X_le _
        have h1v : (1 - rename (fun i : Fin L =>
            (⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat, Wire.toNat_lt _⟩ :
              Fin (Q + c.size))) A).totalDegree ≤ d :=
          (totalDegree_sub _ _).trans (max_le (by simp) hval)
        have h1s : (1 - (X ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat, Wire.toNat_lt _⟩ :
            MvPolynomial (Fin (Q + c.size)) R)).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp) hsign)
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_mul _ _).trans (Nat.add_le_add hsign h1v |>.trans (by omega))
        · exact (totalDegree_mul _ _).trans (Nat.add_le_add h1s hval |>.trans (by omega))
    _ = 3 * (d + 1) := by simp

/-! ### Part 2: Vector Low-Degree Test via Univariate Packing -/

/-- Pack a vector function `B : (Fin N → F) → (Fin N → F)` into a single `(N + 1)`-variate
function `f_Q(z, t) = ∑_{i < N} B(z)_i · t^i`. -/
@[expose] def packVector {N : ℕ} {F : Type*} [CommSemiring F] (B : (Fin N → F) → (Fin N → F))
    (zt : Fin (N + 1) → F) : F :=
  ∑ i : Fin N, B (fun j => zt j.castSucc) i * (zt (Fin.last N)) ^ i.val

theorem packVector_apply {N : ℕ} {F : Type*} [CommSemiring F] (B : (Fin N → F) → (Fin N → F))
    (zt : Fin (N + 1) → F) :
    packVector B zt =
      ∑ i : Fin N, B (fun j => zt j.castSucc) i * (zt (Fin.last N)) ^ i.val := rfl

/-- **Vector low-degree test without factor-of-`N` loss**: if `packVector B` passes the
multivariate low-degree test against a line table `G_Q` of degree `≤ D_Q` with error `< 1 / 100`,
then `B` agrees with a tuple of `N` polynomials of total degree `≤ D_Q` on all but at most
`8 * linePointError (packVector B) G_Q` of `F^N`. -/
theorem vector_ldt_of_ldt {N D_Q : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : (Fin N → F) → (Fin N → F))
    (G_Q : (Fin (N + 1) → F) → (Fin (N + 1) → F) → Polynomial F)
    (hG_Q : ∀ u v, (G_Q u v).natDegree ≤ D_Q)
    (hN : N ≤ D_Q)
    (hε : linePointError (packVector B) G_Q < 1 / 100)
    (hq : 30000 * D_Q < Fintype.card F) :
    ∃ H : Fin N → MvPolynomial (Fin N) F,
      (∀ i, (H i).totalDegree ≤ D_Q) ∧
      ((Finset.univ.filter fun z : Fin N → F =>
          B z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) /
        ((Fintype.card F : ℝ) ^ N) ≤ 8 * linePointError (packVector B) G_Q := by
  obtain ⟨H_tot, hHdeg, hHerr⟩ := multivariate_ldt (packVector B) G_Q hG_Q hε.le hq
  let H : Fin N → MvPolynomial (Fin N) F := fun i => extractLastCoeff H_tot i.val
  refine ⟨H, fun i => (totalDegree_extractLastCoeff_le H_tot i.val).trans hHdeg, ?_⟩
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hbad_row : ∀ z : Fin N → F, B z ≠ (fun i => MvPolynomial.eval z (H i)) →
      (q : ℝ) / 2 ≤ ((Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card : ℝ) := by
    intro z hzne
    let p₁ : Polynomial F := ∑ i : Fin N, Polynomial.C (B z i) * Polynomial.X ^ i.val
    let p₂ : Polynomial F := ∑ j ∈ Finset.range (H_tot.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval z (extractLastCoeff H_tot j)) * Polynomial.X ^ j
    have hp₁_eval (t : F) : p₁.eval t = packVector B (Fin.snoc z t) := by
      simp only [p₁, packVector, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Fin.snoc_castSucc, Fin.snoc_last]
    have hp₂_eval (t : F) : p₂.eval t = MvPolynomial.eval (Fin.snoc z t) H_tot := by
      rw [eval_eq_sum_extractLastCoeff]
      simp only [p₂, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hpne : p₁ - p₂ ≠ 0 := by
      intro h0
      have heq : p₁ = p₂ := sub_eq_zero.mp h0
      apply hzne
      funext i
      have hci := congrArg (fun p : Polynomial F => p.coeff i.val) heq
      simp only [p₁, p₂, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow] at hci
      have h1 : (∑ i' : Fin N, B z i' * if i.val = i'.val then (1 : F) else 0) = B z i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Fin.val_ne_of_ne hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : (∑ j ∈ Finset.range (H_tot.totalDegree + 1),
          MvPolynomial.eval z (extractLastCoeff H_tot j) * if i.val = j then (1 : F) else 0) =
          MvPolynomial.eval z (H i) := by
        by_cases hilt : i.val < H_tot.totalDegree + 1
        · rw [Finset.sum_eq_single i.val]
          · simp [H]
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_range.mpr hilt) hi
        · have hzero : extractLastCoeff H_tot i.val = 0 := by
            unfold extractLastCoeff
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmj := (Finset.mem_filter.mp hm).2
            have hmle : m (Fin.last N) ≤ H_tot.totalDegree := by
              have hle1 : m (Fin.last N) ≤ m.sum (fun _ e => e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
              exact hle1.trans (Finset.le_sup
                (f := fun s : Fin (N + 1) →₀ ℕ => s.sum fun _ e => e)
                (Finset.mem_filter.mp hm).1)
            omega
          simp only [H, hzero, map_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          simp [show i.val ≠ j by omega]
      rw [h1, h2] at hci
      exact hci
    have hdeg_le : (p₁ - p₂).natDegree ≤ D_Q := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        have := Finset.mem_range.mp hj; omega
    have hroots_le : (Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) = MvPolynomial.eval (Fin.snoc z t) H_tot).card ≤ D_Q := by
      calc (Finset.univ.filter fun t : F =>
            packVector B (Fin.snoc z t) = MvPolynomial.eval (Fin.snoc z t) H_tot).card
          ≤ (p₁ - p₂).roots.toFinset.card := by
            refine Finset.card_le_card fun t ht => ?_
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot.def,
              Polynomial.eval_sub, hp₁_eval, hp₂_eval, sub_eq_zero]
            exact (Finset.mem_filter.mp ht).2
        _ ≤ (p₁ - p₂).roots.card := Multiset.toFinset_card_le _
        _ ≤ (p₁ - p₂).natDegree := Polynomial.card_roots' _
        _ ≤ D_Q := hdeg_le
    have hsplit : (Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card +
        (Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) = MvPolynomial.eval (Fin.snoc z t) H_tot).card = q := by
      simpa only [Finset.card_univ, not_ne_iff] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
          (fun t : F => packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot)
    have hD_le : 2 * D_Q ≤ q := by omega
    have hcard_ge : q - D_Q ≤ (Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card := by omega
    have hcast : (q : ℝ) / 2 ≤ ((q - D_Q : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : D_Q ≤ q)]
      have hDr : (2 : ℝ) * (D_Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hD_le
      linarith
    exact hcast.trans (by exact_mod_cast hcard_ge)
  have hpe_eq : pointError (packVector B) (fun zt => MvPolynomial.eval zt H_tot) =
      (∑ z : Fin N → F, ((Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card : ℝ)) /
        ((q : ℝ) ^ N * (q : ℝ)) := by
    rw [pointError_eq_card_div]
    rw [pow_succ]
    congr 1
    let e : (Fin (N + 1) → F) ≃ (Fin N → F) × F :=
      { toFun := fun zt => (fun i => zt i.castSucc, zt (Fin.last N))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun zt => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by
          refine Prod.ext ?_ (by simp)
          funext j; simp }
    have hcard : (Finset.univ.filter fun zt : Fin (N + 1) → F =>
        packVector B zt ≠ MvPolynomial.eval zt H_tot).card =
        ∑ z : Fin N → F, (Finset.univ.filter fun t : F =>
          packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card := by
      simp_rw [Finset.card_filter]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun zt => ?_
      have hsn : Fin.snoc (fun i : Fin N => zt i.castSucc) (zt (Fin.last N)) = zt := e.left_inv zt
      simp [e, hsn]
    rw [hcard, Nat.cast_sum]
  have hsum_ge :
      ((Finset.univ.filter fun z : Fin N → F =>
        B z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) * ((q : ℝ) / 2) ≤
      ∑ z : Fin N → F, ((Finset.univ.filter fun t : F =>
        packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card : ℝ) := by
    calc ((Finset.univ.filter fun z : Fin N → F =>
            B z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) * ((q : ℝ) / 2)
        = ∑ _z ∈ Finset.univ.filter (fun z : Fin N → F =>
            B z ≠ fun i => MvPolynomial.eval z (H i)), ((q : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin N → F =>
            B z ≠ fun i => MvPolynomial.eval z (H i)),
            ((Finset.univ.filter fun t : F =>
              packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card : ℝ) :=
          Finset.sum_le_sum fun z hz => hbad_row z (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z : Fin N → F, ((Finset.univ.filter fun t : F =>
            packVector B (Fin.snoc z t) ≠ MvPolynomial.eval (Fin.snoc z t) H_tot).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hqN_pos : (0 : ℝ) < (q : ℝ) ^ N := by positivity
  have hhalf :
      ((Finset.univ.filter fun z : Fin N → F =>
        B z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) / ((q : ℝ) ^ N) ≤
      2 * pointError (packVector B) (fun zt => MvPolynomial.eval zt H_tot) := by
    rw [hpe_eq]
    have hdiv : ((Finset.univ.filter fun z : Fin N → F =>
        B z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) * ((q : ℝ) / 2) /
        ((q : ℝ) ^ N * (q : ℝ)) =
        ((Finset.univ.filter fun z : Fin N → F =>
          B z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) / ((q : ℝ) ^ N) / 2 := by
      field_simp [hq_pos.ne', hqN_pos.ne']
    have hle := div_le_div_of_nonneg_right hsum_ge (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ N * (q : ℝ))
    rw [hdiv] at hle
    linarith
  linarith

/-! ### Part 3: Quantitative Uniformity of Modular Bit-Chunk Sampling -/

private theorem card_mod_fiber_ge {p k : ℕ} (hp : 0 < p) (r : ZMod p) :
    2 ^ k / p ≤ ((Finset.univ : Finset (Fin (2 ^ k))).filter
      fun x => ((x.val : ℕ) : ZMod p) = r).card := by
  have : NeZero p := ⟨hp.ne'⟩
  let q := 2 ^ k / p
  let f : Fin q → Fin (2 ^ k) := fun j =>
    ⟨j.val * p + r.val, by
      have hr : r.val < p := ZMod.val_lt r
      have hj : j.val + 1 ≤ q := j.isLt
      have hqp : q * p ≤ 2 ^ k := Nat.div_mul_le_self (2 ^ k) p
      nlinarith⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    have hv := congrArg Fin.val heq
    simp only [f] at hv
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hv)
  have hsub : Finset.univ.image f ⊆
      (Finset.univ : Finset (Fin (2 ^ k))).filter fun x => ((x.val : ℕ) : ZMod p) = r := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [f]
  calc q = (Finset.univ : Finset (Fin q)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Lower bound on the probability that `M` independent `k`-bit integers reduced modulo `p` hit an
event `E ⊆ (ZMod p)^M`. -/
theorem mod_uniform_ge {p k M : ℕ} (hp : 0 < p) (E : Finset (Fin M → ZMod p)) :
    (E.card : ℝ) / ((p : ℝ) ^ M) - (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ) ≤
      ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ E).card : ℝ) / ((2 ^ k : ℝ) ^ M) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  rcases eq_or_ne M 0 with rfl | hMne
  · simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    have hcard_eq : (Finset.univ.filter fun x : Fin 0 → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ E).card = E.card := by
      refine Finset.card_bij (fun x _ => fun i : Fin 0 => ((x i).val : ZMod p))
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ _ => funext fun i => Fin.elim0 i)
        (fun y hy => ⟨fun i => Fin.elim0 i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hy using 1⟩,
          funext fun i => Fin.elim0 i⟩)
    rw [hcard_eq]
  · by_cases hMp : (2 ^ k : ℝ) ≤ (M : ℝ) * (p : ℝ)
    · have hE_le : (E.card : ℝ) / ((p : ℝ) ^ M) ≤ 1 := by
        have hcard : E.card ≤ p ^ M := (Finset.card_le_univ E).trans (by simp [ZMod.card])
        rw [div_le_one (by positivity)]
        exact_mod_cast hcard
      have h1 : 1 ≤ (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ) := (one_le_div h2k_pos).mpr hMp
      have hnonneg : 0 ≤ ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
          (fun i => ((x i).val : ZMod p)) ∈ E).card : ℝ) / ((2 ^ k : ℝ) ^ M) := by positivity
      linarith
    · push Not at hMp
      have hfib (y : Fin M → ZMod p) :
          ((2 ^ k / p : ℕ) : ℝ) ^ M ≤
            ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
              (fun i => ((x i).val : ZMod p)) = y).card : ℝ) := by
        have hnat : (2 ^ k / p) ^ M ≤
            (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
              (fun i => ((x i).val : ZMod p)) = y).card := by
          let S : ∀ i : Fin M, Finset (Fin (2 ^ k)) := fun i =>
            Finset.univ.filter fun v : Fin (2 ^ k) => ((v.val : ℕ) : ZMod p) = y i
          have hpi : (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
              (fun i => ((x i).val : ZMod p)) = y) = Fintype.piFinset S := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S,
              funext_iff]
          rw [hpi, Fintype.card_piFinset]
          calc (2 ^ k / p) ^ M = ∏ _i : Fin M, (2 ^ k / p) := by simp
            _ ≤ ∏ i : Fin M, (S i).card :=
                Finset.prod_le_prod fun i _ => card_mod_fiber_ge hp (y i)
        exact_mod_cast hnat
      have hsum : (E.card : ℝ) * ((2 ^ k / p : ℕ) : ℝ) ^ M ≤
          ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
            (fun i => ((x i).val : ZMod p)) ∈ E).card : ℝ) := by
        have hcard_eq : (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
            (fun i => ((x i).val : ZMod p)) ∈ E).card =
            ∑ y ∈ E, (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
              (fun i => ((x i).val : ZMod p)) = y).card := by
          let s := Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
            (fun i => ((x i).val : ZMod p)) ∈ E
          have hmaps : ∀ x ∈ s, (fun i => ((x i).val : ZMod p)) ∈ E :=
            fun x hx => (Finset.mem_filter.mp hx).2
          change s.card = _
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
          refine Finset.sum_congr rfl fun y hy => ?_
          congr 1
          ext x
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
        rw [hcard_eq, Nat.cast_sum]
        calc (E.card : ℝ) * ((2 ^ k / p : ℕ) : ℝ) ^ M
            = ∑ _y ∈ E, ((2 ^ k / p : ℕ) : ℝ) ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ E, ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
                (fun i => ((x i).val : ZMod p)) = y).card : ℝ) :=
              Finset.sum_le_sum fun y _ => hfib y
      have hdiv_ge : (1 - (p : ℝ) / (2 ^ k : ℝ)) / (p : ℝ) ≤
          ((2 ^ k / p : ℕ) : ℝ) / (2 ^ k : ℝ) := by
        have hrem : 2 ^ k < (2 ^ k / p + 1) * p := by
          have := Nat.div_add_mod (2 ^ k) p
          have hlt := Nat.mod_lt (2 ^ k) hp
          nlinarith
        have hrem_r : (2 ^ k : ℝ) < (((2 ^ k / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
          exact_mod_cast hrem
        rw [div_le_div_iff₀ hp_pos h2k_pos]
        have h1 : (1 - (p : ℝ) / (2 ^ k : ℝ)) * (2 ^ k : ℝ) = (2 ^ k : ℝ) - (p : ℝ) := by
          field_simp [h2k_pos.ne']
        linarith
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hMne
      have hp_le : (p : ℝ) ≤ (2 ^ k : ℝ) := by nlinarith
      have h1sub_nonneg : 0 ≤ 1 - (p : ℝ) / (2 ^ k : ℝ) := by
        rw [sub_nonneg, div_le_one h2k_pos]; exact hp_le
      have hbern : 1 - (M : ℝ) * ((p : ℝ) / (2 ^ k : ℝ)) ≤ (1 - (p : ℝ) / (2 ^ k : ℝ)) ^ M := by
        simpa [sub_eq_add_neg, mul_neg] using
          one_add_mul_le_pow (a := -((p : ℝ) / (2 ^ k : ℝ))) (by linarith) M
      have hpow_ge : (1 - (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ)) / ((p : ℝ) ^ M) ≤
          (((2 ^ k / p : ℕ) : ℝ) / (2 ^ k : ℝ)) ^ M := by
        calc (1 - (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ)) / ((p : ℝ) ^ M)
            = (1 - (M : ℝ) * ((p : ℝ) / (2 ^ k : ℝ))) / ((p : ℝ) ^ M) := by ring
          _ ≤ (1 - (p : ℝ) / (2 ^ k : ℝ)) ^ M / ((p : ℝ) ^ M) :=
              div_le_div_of_nonneg_right hbern (by positivity)
          _ = ((1 - (p : ℝ) / (2 ^ k : ℝ)) / (p : ℝ)) ^ M := (div_pow _ _ _).symm
          _ ≤ (((2 ^ k / p : ℕ) : ℝ) / (2 ^ k : ℝ)) ^ M :=
              pow_le_pow_left₀ (div_nonneg h1sub_nonneg hp_pos.le) hdiv_ge M
      have hE_le : (E.card : ℝ) / ((p : ℝ) ^ M) ≤ 1 := by
        have hcard : E.card ≤ p ^ M := (Finset.card_le_univ E).trans (by simp [ZMod.card])
        rw [div_le_one (by positivity)]
        exact_mod_cast hcard
      have hdiv_sum := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ) ^ M)
      rw [mul_div_assoc, ← div_pow] at hdiv_sum
      have hmul : (E.card : ℝ) * ((1 - (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ)) / ((p : ℝ) ^ M)) ≤
          (E.card : ℝ) * (((2 ^ k / p : ℕ) : ℝ) / (2 ^ k : ℝ)) ^ M :=
        mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
      have hsimp : (E.card : ℝ) * ((1 - (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ)) / ((p : ℝ) ^ M)) =
          (E.card : ℝ) / ((p : ℝ) ^ M) -
            ((E.card : ℝ) / ((p : ℝ) ^ M)) * ((M : ℝ) * (p : ℝ) / (2 ^ k : ℝ)) := by ring
      have htail : ((E.card : ℝ) / ((p : ℝ) ^ M)) * ((M : ℝ) * (p : ℝ) / (2 ^ k : ℝ)) ≤
          (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ) :=
        mul_le_of_le_one_left (by positivity) hE_le
      linarith

/-- Upper bound on the probability that `M` independent `k`-bit integers reduced modulo `p` hit an
event `E ⊆ (ZMod p)^M`. -/
theorem mod_uniform_le {p k M : ℕ} (hp : 0 < p) (E : Finset (Fin M → ZMod p)) :
    ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ E).card : ℝ) / ((2 ^ k : ℝ) ^ M) ≤
      (E.card : ℝ) / ((p : ℝ) ^ M) + (M : ℝ) * (p : ℝ) / (2 ^ k : ℝ) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hcompl := mod_uniform_ge (p := p) (k := k) (M := M) hp Eᶜ
  have hE_add : (E.card : ℝ) + (Eᶜ.card : ℝ) = (p : ℝ) ^ M := by
    have : E.card + Eᶜ.card = p ^ M := by
      rw [Finset.card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast this
  have hX_add : ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ E).card : ℝ) +
      ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ Eᶜ).card : ℝ) = (2 ^ k : ℝ) ^ M := by
    have : (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ E).card +
      (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ Eᶜ).card = (2 ^ k) ^ M := by
      have hcomp_eq : (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
          (fun i => ((x i).val : ZMod p)) ∈ Eᶜ) =
          (Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
            ¬ ((fun i => ((x i).val : ZMod p)) ∈ E)) := by
        ext x; simp
      rw [hcomp_eq, Finset.card_filter_add_card_filter_not]
      simp
    exact_mod_cast this
  have hpM : (0 : ℝ) < (p : ℝ) ^ M := by positivity
  have h2M : (0 : ℝ) < (2 ^ k : ℝ) ^ M := by positivity
  have h1 : (Eᶜ.card : ℝ) / ((p : ℝ) ^ M) = 1 - (E.card : ℝ) / ((p : ℝ) ^ M) := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, hE_add, div_self hpM.ne']
  have h2 : ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ Eᶜ).card : ℝ) / ((2 ^ k : ℝ) ^ M) =
      1 - ((Finset.univ.filter fun x : Fin M → Fin (2 ^ k) =>
        (fun i => ((x i).val : ZMod p)) ∈ E).card : ℝ) / ((2 ^ k : ℝ) ^ M) := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, hX_add, div_self h2M.ne']
  linarith

/-! ### Part 4: Line Self-Correction at a Fixed Point -/

/-- **Point self-correction bound**: for any fixed point `u ∈ F^L`, table `A : F^L → F`,
degree-`≤ d` polynomial `Ap`, and degree-`≤ d` line table `G`, if a random nonzero direction `v`
and nonzero scalar `t` are chosen uniformly, the probability that `G(u, v)(0) ≠ Ap(u)` while
`G(u, v)(t) = A(u + t • v)` is at most
`pointError A (eval · Ap) * q ^ L / (q ^ L - 1) + d / (q - 1)`. -/
theorem selfCorrect_point_error {L d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hL : 1 ≤ L) (u : Fin L → F) (A : (Fin L → F) → F) (Ap : MvPolynomial (Fin L) F)
    (hAp : Ap.totalDegree ≤ d)
    (G : (Fin L → F) → (Fin L → F) → Polynomial F)
    (hG : ∀ v, (G u v).natDegree ≤ d) :
    (((nonzeroDirs L F ×ˢ (Finset.univ.erase (0 : F))).filter fun vt =>
        (G u vt.1).eval 0 ≠ MvPolynomial.eval u Ap ∧
        (G u vt.1).eval vt.2 = A (u + vt.2 • vt.1)).card : ℝ) /
      (((nonzeroDirs L F).card : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) ≤
    pointError A (fun z => MvPolynomial.eval z Ap) *
      ((Fintype.card F : ℝ) ^ L / ((Fintype.card F : ℝ) ^ L - 1)) +
      (d : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hqL_gt1 : 1 < q ^ L := calc 1 < q := hq2
    _ = q ^ 1 := (pow_one _).symm
    _ ≤ q ^ L := Nat.pow_le_pow_right (by omega) hL
  have hnd_card : (nonzeroDirs L F).card = q ^ L - 1 := card_nonzeroDirs L F
  have hnd_pos : (0 : ℝ) < ((nonzeroDirs L F).card : ℝ) := by
    rw [hnd_card]; exact_mod_cast Nat.sub_pos_of_lt hqL_gt1
  set P := nonzeroDirs L F ×ˢ (Finset.univ.erase (0 : F))
  let E1 := P.filter fun vt => A (u + vt.2 • vt.1) ≠ MvPolynomial.eval (u + vt.2 • vt.1) Ap
  let E2 := P.filter fun vt =>
    (G u vt.1).eval 0 ≠ MvPolynomial.eval u Ap ∧
    (G u vt.1).eval vt.2 = MvPolynomial.eval (u + vt.2 • vt.1) Ap
  have hsub : (P.filter fun vt =>
      (G u vt.1).eval 0 ≠ MvPolynomial.eval u Ap ∧
      (G u vt.1).eval vt.2 = A (u + vt.2 • vt.1)) ⊆ E1 ∪ E2 := by
    intro vt hvt
    rw [Finset.mem_filter] at hvt
    rw [Finset.mem_union]
    by_cases hAeq : A (u + vt.2 • vt.1) = MvPolynomial.eval (u + vt.2 • vt.1) Ap
    · exact Or.inr (Finset.mem_filter.mpr ⟨hvt.1, hvt.2.1, hvt.2.2.trans hAeq⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hvt.1, hAeq⟩)
  have hE1_card : E1.card ≤
      (Finset.univ.filter fun z : Fin L → F => A z ≠ MvPolynomial.eval z Ap).card * (q - 1) := by
    have hsum : E1.card = ∑ t ∈ Finset.univ.erase (0 : F),
        ((nonzeroDirs L F).filter fun v =>
          A (u + t • v) ≠ MvPolynomial.eval (u + t • v) Ap).card := by
      simp_rw [E1, P, Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    calc ∑ t ∈ Finset.univ.erase (0 : F),
          ((nonzeroDirs L F).filter fun v =>
            A (u + t • v) ≠ MvPolynomial.eval (u + t • v) Ap).card
        ≤ ∑ _t ∈ Finset.univ.erase (0 : F),
            (Finset.univ.filter fun z : Fin L → F => A z ≠ MvPolynomial.eval z Ap).card := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
          refine Finset.card_le_card_of_injOn (fun v => u + t • v)
            (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
            (fun v₁ _ v₂ _ heq => ?_)
          have hsmul : t • v₁ = t • v₂ := add_left_cancel heq
          have hsub0 : t • (v₁ - v₂) = 0 := by rw [smul_sub, hsmul, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left ht0)
      _ = (Finset.univ.filter fun z : Fin L → F => A z ≠ MvPolynomial.eval z Ap).card *
            (q - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            smul_eq_mul, mul_comm]
  have hE2_card : E2.card ≤ (nonzeroDirs L F).card * d := by
    have hsum : E2.card = ∑ v ∈ nonzeroDirs L F,
        ((Finset.univ.erase (0 : F)).filter fun t =>
          (G u v).eval 0 ≠ MvPolynomial.eval u Ap ∧
          (G u v).eval t = MvPolynomial.eval (u + t • v) Ap).card := by
      simp_rw [E2, P, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc ∑ v ∈ nonzeroDirs L F,
          ((Finset.univ.erase (0 : F)).filter fun t =>
            (G u v).eval 0 ≠ MvPolynomial.eval u Ap ∧
            (G u v).eval t = MvPolynomial.eval (u + t • v) Ap).card
        ≤ ∑ _v ∈ nonzeroDirs L F, d := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h0 : (G u v).eval 0 = MvPolynomial.eval u Ap
          · simp [h0]
          · let qPoly : Polynomial F := restrictAffineLine Ap u v
            have hq_eval (t : F) : qPoly.eval t = MvPolynomial.eval (u + t • v) Ap :=
              eval_restrictAffineLine Ap u v t
            have hq_deg : qPoly.natDegree ≤ d :=
              (natDegree_restrictAffineLine_le Ap u v).trans hAp
            have hne : G u v - qPoly ≠ 0 := by
              intro hzero
              have hev0 := congrArg (fun p : Polynomial F => p.eval 0) hzero
              simp only [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero, hq_eval,
                zero_smul, add_zero] at hev0
              exact h0 hev0
            calc ((Finset.univ.erase (0 : F)).filter fun t =>
                  (G u v).eval 0 ≠ MvPolynomial.eval u Ap ∧
                  (G u v).eval t = MvPolynomial.eval (u + t • v) Ap).card
                ≤ (G u v - qPoly).roots.toFinset.card := by
                  refine Finset.card_le_card fun t ht => ?_
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
                    Polynomial.eval_sub, hq_eval, sub_eq_zero]
                  exact (Finset.mem_filter.mp ht).2.2
              _ ≤ (G u v - qPoly).roots.card := Multiset.toFinset_card_le _
              _ ≤ (G u v - qPoly).natDegree := Polynomial.card_roots' _
              _ ≤ max (G u v).natDegree qPoly.natDegree := Polynomial.natDegree_sub_le _ _
              _ ≤ d := max_le (hG v) hq_deg
      _ = (nonzeroDirs L F).card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_le : (P.filter fun vt =>
      (G u vt.1).eval 0 ≠ MvPolynomial.eval u Ap ∧
      (G u vt.1).eval vt.2 = A (u + vt.2 • vt.1)).card ≤ E1.card + E2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le E1 E2)
  have hcast_le : ((P.filter fun vt =>
      (G u vt.1).eval 0 ≠ MvPolynomial.eval u Ap ∧
      (G u vt.1).eval vt.2 = A (u + vt.2 • vt.1)).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast hcard_le
  have hE1_r : (E1.card : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤
      pointError A (fun z => MvPolynomial.eval z Ap) *
        ((q : ℝ) ^ L / ((q : ℝ) ^ L - 1)) := by
    have hE1_cast : (E1.card : ℝ) ≤
        ((Finset.univ.filter fun z : Fin L → F => A z ≠ MvPolynomial.eval z Ap).card : ℝ) *
          ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hE1_card
    have hnd_cast : ((nonzeroDirs L F).card : ℝ) = (q : ℝ) ^ L - 1 := by
      rw [hnd_card, Nat.cast_sub hqL_gt1.le]; simp
    calc (E1.card : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ))
        ≤ ((Finset.univ.filter fun z : Fin L → F => A z ≠ MvPolynomial.eval z Ap).card : ℝ) *
            ((q - 1 : ℕ) : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hE1_cast (by positivity)
      _ = ((Finset.univ.filter fun z : Fin L → F => A z ≠ MvPolynomial.eval z Ap).card : ℝ) /
            ((nonzeroDirs L F).card : ℝ) := mul_div_mul_right _ _ hq1_pos.ne'
      _ = pointError A (fun z => MvPolynomial.eval z Ap) *
            ((q : ℝ) ^ L / ((q : ℝ) ^ L - 1)) := by
          rw [pointError_eq_card_div]
          rw [hnd_cast]
          have hqL_ne : (q : ℝ) ^ L ≠ 0 := by positivity
          dsimp only [q] at hqL_ne ⊢
          field_simp [hqL_ne]
  have hE2_r : (E2.card : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤
      (d : ℝ) / ((q : ℝ) - 1) := by
    have hE2_cast : (E2.card : ℝ) ≤ ((nonzeroDirs L F).card : ℝ) * (d : ℝ) := by
      exact_mod_cast hE2_card
    have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
    calc (E2.card : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ))
        ≤ ((nonzeroDirs L F).card : ℝ) * (d : ℝ) /
            (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hE2_cast (by positivity)
      _ = (d : ℝ) / ((q - 1 : ℕ) : ℝ) := mul_div_mul_left _ _ hnd_pos.ne'
      _ = (d : ℝ) / ((q : ℝ) - 1) := by rw [hq1_cast]
  calc ((P.filter fun vt =>
        (G u vt.1).eval 0 ≠ MvPolynomial.eval u Ap ∧
        (G u vt.1).eval vt.2 = A (u + vt.2 • vt.1)).card : ℝ) /
        (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ))
      ≤ ((E1.card : ℝ) + (E2.card : ℝ)) /
          (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hcast_le (by positivity)
    _ = (E1.card : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) +
        (E2.card : ℝ) / (((nonzeroDirs L F).card : ℝ) * ((q - 1 : ℕ) : ℝ)) := add_div _ _ _
    _ ≤ _ := add_le_add hE1_r hE2_r

end Papers.arxiv_2403_02543
