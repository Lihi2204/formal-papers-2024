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

public import Papers.arxiv_2405_20159.ComputableAlg2DP

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Algorithm 3, Algorithm 1, and Intrinsic $O(D^6)$ Complexity (`ExecM`)

This module defines the `ExecM`-instrumented computable Algorithm 3 runner (`execAlg3Run`,
`execAlg3Discrepancy`) and computable Algorithm 1 (`execFastAlg1Slope`, `execFastAlg1Discrepancy`)
in `CompSlope R` / `CompMT R`, proving exact equivalence to `discrepancy` and `fastAlg1Discrepancy`
alongside intrinsic $O(|ps - rq|^6 + 1)$ operation and space bounds
(`execProposition_complexity`, `execProposition_complexity_pos`) for Proposition 5.5 of Siki Wang
and Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus*
(`arXiv:2405.20159v2`).
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

section ExecAlg3

variable {R : Type*} [CommRing R]

private lemma discrepancy_zero_right (A : Rˣ) (p q : ℤ) :
    discrepancy (R := R) A p q 0 0 = 0 :=
  discrepancy_eq_zero_of_det_le_one A (by simp)

private lemma evalSlope_X_smul' (A : Rˣ) (u : SlopeCoords R) :
    evalSlope (R := R) A ((Polynomial.X : R[X]) • u) =
      PuncturedTorusSkein.eta A * evalSlope A u := by
  rw [← evalMT_slopeToMTCoords, ← evalMT_slopeToMTCoords, ← evalMT_coordMulEta]
  congr 1
  ext ⟨k, s⟩
  rw [slopeToMTCoords_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, coordMulEta_def]
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero]
    have hnot : (0, s) ∉ Set.range (fun idx : ℕ × HalfPlane ↦ (idx.1 + 1, idx.2)) := by
      rintro ⟨idx, h⟩; exact Nat.succ_ne_zero idx.1 (congr_arg Prod.fst h)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
  · have hinj : Function.Injective (fun idx : ℕ × HalfPlane ↦ (idx.1 + 1, idx.2)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.succ_inj.mp h.1) h.2
    rw [Polynomial.coeff_X_mul,
      Finsupp.mapDomain_apply_of_injective hinj (slopeToMTCoords u) (k, s),
      slopeToMTCoords_apply]

private lemma evalSlope_compPolySmulSlope' [DecidableEq R] (A : Rˣ) (p : List R)
    (d : CompSlope R) :
    evalSlope (R := R) A (compSlopeToCoords (compPolySmulSlope p d).1) =
      Polynomial.aeval (PuncturedTorusSkein.eta A) (compPolyToPoly p) *
        evalSlope A (compSlopeToCoords d) := by
  rw [compSlopeToCoords_polySmulSlope]
  induction p generalizing d with
  | nil => simp
  | cons a as ih =>
    rw [compPolyToPoly_cons, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      add_smul, evalSlope_add, evalSlope_C_smul, mul_smul,
      evalSlope_X_smul', ih]
    simp only [Algebra.smul_def, add_mul, mul_assoc]

private lemma evalSlope_single_C_one' (A : Rˣ) (s : HalfPlane) :
    evalSlope (R := R) A (compSlopeToCoords [(s, [(1 : R)])]) =
      torusCurvePrime A s.p s.q := by
  classical
  have h1 : compSlopeToCoords [(s, [(1 : R)])] = Finsupp.single s (Polynomial.C 1) := by
    simp [compSlopeToCoords_cons, compPolyToPoly_cons]
  rw [h1, evalSlope_single_C, one_smul]
  by_cases h0 : s = HalfPlane.zero
  · subst h0
    rw [mtBasisElem_zero_slope, pow_zero, HalfPlane.zero_p, HalfPlane.zero_q,
      torusCurvePrime_zero_zero]
  · have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; exact h0 (HalfPlane.ext (by simp [h.1]) (by simp [h.2]))
    rw [mtBasisElem_of_ne_zero A 0 h0, pow_zero, one_mul, torusCurvePrime_of_ne hne]

private def compMulRight01HalfTerm [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (s : HalfPlane) : ExecM (CompSlope R) :=
  if s = HalfPlane.zero then
    pure (compSlopeOfCurve 0 1)
  else do
    let a := s.p; let b := s.q
    let dCoords ← compLookupD01Half σ rows a.natAbs b
    let t1 ← compSlopeCSmul (A ^ a : Rˣ).val (compSlopeOfCurve a (b + 1))
    let t2 ← compSlopeCSmul (A ^ (-a) : Rˣ).val (compSlopeOfCurve a (b - 1))
    let t3 ← compSlopeMulEta dCoords
    pure (t1 ++ t2 ++ t3)

/-- Computable slope-grouped right multiplication `u * (0, 1)_T` using a half-range DP table. -/
def compMulRight01Half [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (u : CompSlope R) : ExecM (CompSlope R) :=
  compSlopeSumScaled u (compMulRight01HalfTerm A σ rows)

private lemma evalSlope_compMulRight01HalfTerm [DecidableEq R] (A : Rˣ) {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) (rows : Array (Array (CompSlope R))) (s : HalfPlane)
    (hrow : s ≠ HalfPlane.zero → ∀ c : ℕ, 1 ≤ c → c ≤ s.p.natAbs / 2 →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c s.p.natAbs)) =
        discrepancy A s.p.natAbs c 0 1) :
    evalSlope A (compSlopeToCoords (compMulRight01HalfTerm A σ rows s).1) =
      torusCurvePrime A s.p s.q * torusCurve A 0 1 := by
  rw [compMulRight01HalfTerm]
  split_ifs with hs
  · rw [hs, execPure_fst, compSlopeToCoords_ofCurve, evalSlope_slopeOfCurve,
      HalfPlane.zero_p, HalfPlane.zero_q, torusCurvePrime_zero_zero, one_mul]
  · simp only [execBind_fst, execPure_fst, compSlopeToCoords_append,
      compSlopeToCoords_CSmul, compSlopeToCoords_ofCurve, compSlopeToCoords_mulEta,
      evalSlope_add, evalSlope_C_smul, evalSlope_slopeOfCurve, evalSlope_slopeMulEta]
    have hd : evalSlope A (compSlopeToCoords (compLookupD01Half σ rows s.p.natAbs s.q).1) =
        discrepancy A s.p s.q 0 1 := by
      have hp0 : 0 ≤ s.p := halfPlane_p_nonneg s
      rw [show s.p = (s.p.natAbs : ℤ) from (Int.natAbs_of_nonneg hp0).symm]
      exact evalSlope_compLookupD01Half hσA (hrow hs)
    have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; exact hs (HalfPlane.ext (by simp [h.1]) (by simp [h.2]))
    rw [hd, torusCurvePrime_of_ne hne]
    rw [torusCurve_mul_eq_add_eta_mul_discrepancy A s.p s.q 0 1]
    simp [Units.smul_def]

private lemma evalSlope_X_pow_smul (A : Rˣ) (n : ℕ) (u : SlopeCoords R) :
    evalSlope (R := R) A ((Polynomial.X : R[X]) ^ n • u) = eta A ^ n * evalSlope A u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, evalSlope_X_smul', ih, pow_succ', mul_assoc]

private lemma evalSlope_poly_smul (A : Rˣ) (p : R[X]) (u : SlopeCoords R) :
    evalSlope (R := R) A (p • u) = Polynomial.aeval (eta A) p * evalSlope A u := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_smul, evalSlope_add, map_add, add_mul, ih₁, ih₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, evalSlope_C_smul, evalSlope_X_pow_smul,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def, mul_assoc]

/-- Exact evaluation of `compMulRight01Half`: evaluates to
`evalSlope A (compSlopeToCoords u) * torusCurve A 0 1`. -/
theorem evalSlope_compMulRight01Half [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {rows : Array (Array (CompSlope R))} {u : CompSlope R}
    (hrow : ∀ x ∈ u, x.1 ≠ HalfPlane.zero → ∀ c : ℕ, 1 ≤ c → c ≤ x.1.p.natAbs / 2 →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c x.1.p.natAbs)) =
        discrepancy A x.1.p.natAbs c 0 1) :
    evalSlope A (compSlopeToCoords (compMulRight01Half A σ rows u).1) =
      evalSlope A (compSlopeToCoords u) * torusCurve A 0 1 := by
  rw [compMulRight01Half, compSlopeToCoords_sumScaled, Finsupp.sum, evalSlope_finset_sum,
    evalSlope_def, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_mem : ∃ x ∈ u, x.1 = s := by
    by_contra hnone
    have hz : compSlopeToCoords u s = 0 := by
      clear hrow hs
      induction u with
      | nil => simp
      | cons y ys ih =>
        have hy : y.1 ≠ s := fun heq ↦ hnone ⟨y, by simp, heq⟩
        rw [compSlopeToCoords_cons, Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right hy, zero_add]
        exact ih fun ⟨z, hz, hzs⟩ ↦ hnone ⟨z, by simp [hz], hzs⟩
    rw [Finsupp.mem_support_iff] at hs
    exact hs hz
  obtain ⟨x, hx, rfl⟩ := hs_mem
  rw [evalSlope_poly_smul, evalSlope_compMulRight01HalfTerm A hσA rows x.1 (hrow x hx)]
  have hsingle : evalPolySlope (R := R) A x.1 (compSlopeToCoords u x.1) =
      Polynomial.aeval (eta A) (compSlopeToCoords u x.1) * torusCurvePrime A x.1.p x.1.q := by
    rw [← evalSlope_single]
    clear hrow hs hx
    induction (compSlopeToCoords u x.1) using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Finsupp.single_add, evalSlope_add, ih₁, ih₂, map_add, add_mul]
    | monomial n a =>
      have hsm : Finsupp.single x.1 (Polynomial.monomial n a) =
          Polynomial.monomial n a • Finsupp.single x.1 (1 : R[X]) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsm, evalSlope_poly_smul]
      congr 1
      have hC1 : compSlopeToCoords [(x.1, [(1 : R)])] = Finsupp.single x.1 (1 : R[X]) := by
        simp [compSlopeToCoords_cons, compPolyToPoly_cons]
      rw [← hC1, evalSlope_single_C_one']
  rw [hsingle, mul_assoc]

private lemma compMulRight01HalfTerm_props [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q k p Q' B : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q k rows) (hpP : p ≤ P) (hpQ : p / 2 < k) (hB : 1 ≤ B)
    (hcell : ∀ m ≤ p, ∀ c, 1 ≤ c → c ≤ m / 2 → (getAlg2Cell rows c m).length ≤ B)
    {s : HalfPlane} (hs_box : inSlopeBox p Q' s = true) :
    (compMulRight01HalfTerm A σ rows s).1.length ≤ B + 2 ∧
      (compMulRight01HalfTerm A σ rows s).2.ops ≤ 3 * B + 7 ∧
      (compMulRight01HalfTerm A σ rows s).2.space = 0 ∧
      ∀ y ∈ (compMulRight01HalfTerm A σ rows s).1, inSlopeBox p (p + Q' + 1) y.1 = true := by
  rw [inSlopeBox_iff] at hs_box
  have hsp_le : s.p.natAbs ≤ p := by omega
  have hsq_le : s.q.natAbs ≤ Q' := by omega
  rw [compMulRight01HalfTerm]
  split_ifs with hs0
  · simp only [execPure_fst, execPure_ops, execPure_space, compSlopeOfCurve_length]
    refine ⟨by omega, by omega, trivial, fun y hy ↦ ?_⟩
    rw [compSlopeOfCurve_mem 0 1 hy, inSlopeBox_iff]
    obtain ⟨h1, h2⟩ := natAbs_toHalfPlane 0 1
    have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane 0 1)
    omega
  · have hd := compLookupD01Half_props σ rows s.p.natAbs s.q B hB (hcell s.p.natAbs hsp_le)
    have hd_in := compLookupD01Half_inBox_wide hσA hinv (hsp_le.trans hpP)
      (lt_of_le_of_lt (Nat.div_le_div_right hsp_le) hpQ) s.q
    have ht1_len := (compSlopeCSmul_length_le (A ^ s.p : Rˣ).val
      (compSlopeOfCurve (R := R) s.p (s.q + 1))).trans (by rw [compSlopeOfCurve_length])
    have ht2_len := (compSlopeCSmul_length_le (A ^ (-s.p) : Rˣ).val
      (compSlopeOfCurve (R := R) s.p (s.q - 1))).trans (by rw [compSlopeOfCurve_length])
    have ht1_ops : (compSlopeCSmul (A ^ s.p : Rˣ).val
        (compSlopeOfCurve (R := R) s.p (s.q + 1))).2.ops = 2 := by
      rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
    have ht2_ops : (compSlopeCSmul (A ^ (-s.p) : Rˣ).val
        (compSlopeOfCurve (R := R) s.p (s.q - 1))).2.ops = 2 := by
      rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
    simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
      execPure_space, compSlopeCSmul_space, compSlopeMulEta_space, compSlopeMulEta_length,
      compSlopeMulEta_ops, List.length_append, add_zero]
    refine ⟨by omega, by omega, hd.2.2, fun y hy ↦ ?_⟩
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
      rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
      obtain ⟨h1, h2⟩ := natAbs_toHalfPlane s.p (s.q + 1)
      have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane s.p (s.q + 1))
      omega
    · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
      rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
      obtain ⟨h1, h2⟩ := natAbs_toHalfPlane s.p (s.q - 1)
      have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane s.p (s.q - 1))
      omega
    · obtain ⟨z, hz, hyz⟩ := compSlopeMulEta_mem_fst hy
      have hin := hd_in z hz
      rw [inSlopeBox_iff] at hin ⊢
      rw [hyz]; omega

/-- Cost, length, and box-containment specification for `compMulRight01Half`. -/
theorem compMulRight01Half_props [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q k p Q' B : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q k rows) (hpP : p ≤ P) (hpQ : p / 2 < k) (hB : 1 ≤ B)
    (hcell : ∀ m ≤ p, ∀ c, 1 ≤ c → c ≤ m / 2 → (getAlg2Cell rows c m).length ≤ B)
    {u : CompSlope R} (hu : ∀ x ∈ u, inSlopeBox p Q' x.1 = true) :
    (compMulRight01Half A σ rows u).1.length ≤ u.length * (B + 2) ∧
      (compMulRight01Half A σ rows u).2.ops ≤ u.length * (4 * B + 10) ∧
      (compMulRight01Half A σ rows u).2.space = 0 ∧
      ∀ y ∈ (compMulRight01Half A σ rows u).1, inSlopeBox p (p + Q' + 1) y.1 = true := by
  have hf : ∀ x ∈ u,
      (compMulRight01HalfTerm A σ rows x.1).1.length ≤ B + 2 ∧
        (compMulRight01HalfTerm A σ rows x.1).2.ops ≤ 3 * B + 7 ∧
        (compMulRight01HalfTerm A σ rows x.1).2.space = 0 := by
    intro x hx
    have hp := compMulRight01HalfTerm_props hσA hinv hpP hpQ hB hcell (hu x hx)
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hsum := compSlopeSumScaled_props u (compMulRight01HalfTerm A σ rows) (B + 2) (3 * B + 7) hf
  refine ⟨hsum.1, ?_, hsum.2.2.1, ?_⟩
  · calc (compMulRight01Half A σ rows u).2.ops
        ≤ u.length * (3 * B + 7 + (B + 2) + 1) := hsum.2.1
      _ = u.length * (4 * B + 10) := by ring
  · intro y hy
    obtain ⟨x, hx, z, hz, hyz⟩ := hsum.2.2.2 y hy
    have hz_in := (compMulRight01HalfTerm_props hσA hinv hpP hpQ hB hcell (hu x hx)).2.2.2 z hz
    rw [inSlopeBox_iff] at hz_in ⊢
    rw [hyz]; exact hz_in

/-- Single iteration step `k` of computable Algorithm 3. -/
def execAlg3RunStep [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (p q s k : ℕ)
    (st : CompSlope R × CompSlope R) : ExecM (CompSlope R × CompSlope R) := do
  let prev1 := st.1
  let prev2 := st.2
  let kZ : ℤ := (k : ℤ)
  let pZ : ℤ := (p : ℤ)
  let qZ : ℤ := (q : ℤ)
  let term1 ← compMulRight01Half A σ rows prev1
  let term2 ← compSlopeCSmul (-1 : R) prev2
  let l3 ← compLookupD01Half σ rows p (qZ + kZ)
  let term3 ← compSlopeCSmul (A ^ (pZ * kZ) : Rˣ).val l3
  let l4 ← compLookupD01Half σ rows p (qZ - kZ)
  let term4 ← compSlopeCSmul (A ^ (-(pZ * kZ)) : Rˣ).val l4
  let next ← dedupSlopeBox p (p + q + s) (term1 ++ term2 ++ term3 ++ term4)
  pure (next, prev1)

/-- Computable iterative runner for Algorithm 3 computing $(D(p, q; 0, k), D(p, q; 0, k - 1))$
in `CompSlope R` with box deduplication `[0, p] × [-(p + q + s), p + q + s]`. -/
def execAlg3Run [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (p q s : ℕ) :
    ℕ → ExecM (CompSlope R × CompSlope R)
  | 0 => pure ([], [])
  | 1 => do
    let raw ← compLookupD01Half σ rows p (q : ℤ)
    let c ← dedupSlopeBox p (p + q + s) raw
    pure (c, [])
  | k + 2 => do
    let st ← execAlg3Run A σ rows p q s (k + 1)
    execAlg3RunStep A σ rows p q s (k + 1) st

/-- Computable Algorithm 3 computing $D\binom{p\ 0}{q\ s}$ in `CompSlope R` (cleaned in
`[0, p] × [-(q + s), q + s]`). -/
def execAlg3Discrepancy [DecidableEq R] (A : Rˣ) (σ : R →+* R) (p q s : ℕ) :
    ExecM (CompSlope R) :=
  if s = 0 ∨ p ≤ 1 then do
    tickCost 1 1
    pure []
  else if s = 1 then
    execAlg2Discrepancy A σ p q
  else do
    let tab ← execAlg2Table A σ (max p (p / 2 + 2)) (p / 2)
    let res ← execAlg3Run A σ tab p q s s
    pure res.1

/-- Exact correctness, box-cleanliness, and step cost bounds for `execAlg3RunStep`. -/
theorem execAlg3RunStep_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n p q s k : ℕ}
    {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n rows) (hpP : p ≤ P) (hpQ : p / 2 < n)
    (hks : k ≤ s) (hs1 : 1 ≤ s) (hB : 1 ≤ (P + 1) * (2 * Q + 1))
    {st : CompSlope R × CompSlope R}
    (hst1_ev : evalSlope A (compSlopeToCoords st.1) = discrepancy A p q 0 k)
    (hst2_ev : evalSlope A (compSlopeToCoords st.2) = discrepancy A p q 0 (k - 1))
    (hst1_clean : CompSlopeClean p (q + k - 1) st.1)
    (hst2_clean : CompSlopeClean p (q + (k - 1) - 1) st.2)
    (hk1 : 1 ≤ k) :
    let B := (P + 1) * (2 * Q + 1)
    let SBox := (p + 1) * (2 * (p + q + s) + 1)
    let res := execAlg3RunStep A σ rows p q s k st
    evalSlope A (compSlopeToCoords res.1.1) = discrepancy A p q 0 (k + 1) ∧
      evalSlope A (compSlopeToCoords res.1.2) = discrepancy A p q 0 k ∧
      CompSlopeClean p (q + (k + 1) - 1) res.1.1 ∧
      CompSlopeClean p (q + k - 1) res.1.2 ∧
      res.2.ops ≤ 38 * SBox * B ∧
      res.2.space ≤ 2 * SBox := by
  intro B SBox res
  have hSBox : 1 ≤ SBox := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcell : ∀ m ≤ p, ∀ c, 1 ≤ c → c ≤ m / 2 → (getAlg2Cell rows c m).length ≤ B := by
    intro m hm c _ hc
    exact compSlopeClean_length_le
      ((alg2TableInv_cell hinv (by omega) (hm.trans hpP)).2)
  have hrow_ev : ∀ m ≤ p, ∀ c, 1 ≤ c → c ≤ m / 2 →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c m)) = discrepancy A m c 0 1 := by
    intro m hm c _ _
    rw [(alg2TableInv_cell hinv (by omega) (hm.trans hpP)).1, evalSlope_slopeAlg2Table hσA]
  have hu1 : ∀ x ∈ st.1, inSlopeBox p (q + k - 1) x.1 = true :=
    compSlopeClean_inBox hst1_clean
  have hu2 : ∀ x ∈ st.2, inSlopeBox p (p + q + s) x.1 = true := by
    intro x hx
    have h := compSlopeClean_inBox hst2_clean x hx
    rw [inSlopeBox_iff] at h ⊢; omega
  have hm1 := compMulRight01Half_props hσA hinv hpP hpQ hB hcell hu1
  have hm1_ev : evalSlope A (compSlopeToCoords
      (compMulRight01Half A σ rows st.1).1) = discrepancy A p q 0 k * torusCurve A 0 1 := by
    rw [evalSlope_compMulRight01Half hσA, hst1_ev]
    intro x hx _ c hc1 hcp
    have hx_box := hu1 x hx; rw [inSlopeBox_iff] at hx_box
    exact hrow_ev x.1.p.natAbs (by omega) c hc1 hcp
  have hl3 := compLookupD01Half_props σ rows p ((q : ℤ) + (k : ℤ)) B hB (hcell p le_rfl)
  have hl3_in := compLookupD01Half_inBox_wide hσA hinv hpP hpQ ((q : ℤ) + (k : ℤ))
  have hl3_ev : evalSlope A (compSlopeToCoords
      (compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).1) =
      discrepancy A p ((q : ℤ) + (k : ℤ)) 0 1 :=
    evalSlope_compLookupD01Half hσA (hrow_ev p le_rfl)
  have hl4 := compLookupD01Half_props σ rows p ((q : ℤ) - (k : ℤ)) B hB (hcell p le_rfl)
  have hl4_in := compLookupD01Half_inBox_wide hσA hinv hpP hpQ ((q : ℤ) - (k : ℤ))
  have hl4_ev : evalSlope A (compSlopeToCoords
      (compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).1) =
      discrepancy A p ((q : ℤ) - (k : ℤ)) 0 1 :=
    evalSlope_compLookupD01Half hσA (hrow_ev p le_rfl)
  set raw := (compMulRight01Half A σ rows st.1).1 ++
    (compSlopeCSmul (-1 : R) st.2).1 ++
    (compSlopeCSmul (A ^ ((p : ℤ) * (k : ℤ)) : Rˣ).val
      (compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).1).1 ++
    (compSlopeCSmul (A ^ (-((p : ℤ) * (k : ℤ))) : Rˣ).val
      (compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).1).1
  have hraw_box : ∀ x ∈ raw, inSlopeBox p (p + q + s) x.1 = true := by
    intro x hx
    simp only [raw, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · have h := hm1.2.2.2 x hx
      rw [inSlopeBox_iff] at h ⊢; omega
    · obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst _ hx
      have h := hu2 y hy
      rw [inSlopeBox_iff] at h ⊢; rw [hyx]; exact h
    · obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst _ hx
      have h := hl3_in y hy
      rw [inSlopeBox_iff] at h ⊢; rw [hyx]; omega
    · obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst _ hx
      have h := hl4_in y hy
      rw [inSlopeBox_iff] at h ⊢; rw [hyx]; omega
  have hclean_wide := compSlopeClean_dedup hraw_box
  have hev_next : evalSlope A (compSlopeToCoords (dedupSlopeBox p (p + q + s) raw).1) =
      discrepancy A p q 0 (k + 1) := by
    rw [compSlopeToCoords_dedupSlopeBox]
    simp only [raw, compSlopeToCoords_append, compSlopeToCoords_CSmul,
      evalSlope_add, evalSlope_C_smul, hm1_ev, hst2_ev, hl3_ev, hl4_ev]
    have hrec := discrepancy_s_recursion (R := R) A p q (k : ℤ)
    rw [hrec]
    simp [Units.smul_def, sub_eq_add_neg, add_assoc]
  have hbd_next : BoundedSlopeCoords p (q + (k + 1) - 1)
      (compSlopeToCoords (dedupSlopeBox p (p + q + s) raw).1) := by
    rw [boundedSlopeCoords_iff_mem_coordSpan A, hev_next]
    exact coordSpan_mono A (by omega) (by omega) (discrepancy_mem_coordSpan_0_s A p q (k + 1))
  have hclean_next := compSlopeClean_of_bounded hclean_wide hbd_next
  have hst1_len : st.1.length ≤ SBox := by
    have h := compSlopeClean_length_le hst1_clean
    have hq_le : 2 * (q + k - 1) + 1 ≤ 2 * (p + q + s) + 1 := by omega
    exact h.trans (Nat.mul_le_mul_left (p + 1) hq_le)
  have hst2_len : st.2.length ≤ SBox := by
    have h := compSlopeClean_length_le hst2_clean
    have hq_le : 2 * (q + (k - 1) - 1) + 1 ≤ 2 * (p + q + s) + 1 := by omega
    exact h.trans (Nat.mul_le_mul_left (p + 1) hq_le)
  have ht2_len := (compSlopeCSmul_length_le (-1 : R) st.2).trans hst2_len
  have ht3_len := (compSlopeCSmul_length_le (A ^ ((p : ℤ) * (k : ℤ)) : Rˣ).val
    (compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).1).trans hl3.1
  have ht4_len := (compSlopeCSmul_length_le (A ^ (-((p : ℤ) * (k : ℤ))) : Rˣ).val
    (compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).1).trans hl4.1
  have hraw_len : raw.length ≤ SBox * (B + 3) + 2 * B := by
    simp only [raw, List.length_append]
    have hm1_l := hm1.1.trans (Nat.mul_le_mul_right (B + 2) hst1_len)
    have hmul : SBox * (B + 2) + SBox = SBox * (B + 3) := by ring
    omega
  have hm1_ops : (compMulRight01Half A σ rows st.1).2.ops ≤ SBox * (4 * B + 10) :=
    hm1.2.1.trans (Nat.mul_le_mul_right (4 * B + 10) hst1_len)
  dsimp only [res]
  rw [execAlg3RunStep]
  simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
    execPure_space, compSlopeCSmul_ops, compSlopeCSmul_space, dedupSlopeBox_ops,
    dedupSlopeBox_space, add_zero]
  refine ⟨hev_next, hst1_ev, hclean_next, hst1_clean, ?_, ?_⟩
  · have hm1_sp := hm1.2.2.1
    have ht2_o := compSlopeCSmul_ops (-1 : R) st.2
    have hl3_o := hl3.2.1
    have hl4_o := hl4.2.1
    have hdom1 : SBox ≤ SBox * B := Nat.le_mul_of_pos_right SBox hB
    have hdom2 : B ≤ SBox * B := Nat.le_mul_of_pos_left B hSBox
    have hdom3 : 1 ≤ SBox * B := Nat.mul_pos hSBox hB
    have hl3_len := hl3.1
    have hl4_len := hl4.1
    have hraw_len' :
        ((compMulRight01Half A σ rows st.1).1 ++ (compSlopeCSmul (-1 : R) st.2).1 ++
          (compSlopeCSmul (A ^ ((p : ℤ) * (k : ℤ)) : Rˣ).val
            (compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).1).1 ++
          (compSlopeCSmul (A ^ (-((p : ℤ) * (k : ℤ))) : Rˣ).val
            (compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).1).1).length ≤
          SBox * (B + 3) + 2 * B := hraw_len
    change (compMulRight01Half A σ rows st.1).2.ops +
        (st.2.length + 1 +
          ((compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).2.ops +
            ((compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).1.length + 1 +
              ((compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).2.ops +
                ((compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).1.length + 1 +
                  (((compMulRight01Half A σ rows st.1).1 ++
                    (compSlopeCSmul (-1 : R) st.2).1 ++
                    (compSlopeCSmul (A ^ ((p : ℤ) * (k : ℤ)) : Rˣ).val
                      (compLookupD01Half σ rows p ((q : ℤ) + (k : ℤ))).1).1 ++
                    (compSlopeCSmul (A ^ (-((p : ℤ) * (k : ℤ))) : Rˣ).val
                      (compLookupD01Half σ rows p ((q : ℤ) - (k : ℤ))).1).1).length +
                    SBox + 1)))))) ≤ 38 * SBox * B
    linarith
  · rw [hm1.2.2.1]; omega

/-- Exact correctness and intrinsic cost bounds for `execAlg3Run`. -/
theorem execAlg3Run_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n p q s : ℕ}
    {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n rows) (hpP : p ≤ P) (hpQ : p / 2 < n)
    (hs1 : 1 ≤ s) (hB : 1 ≤ (P + 1) * (2 * Q + 1)) :
    ∀ k, 1 ≤ k → k ≤ s →
      let B := (P + 1) * (2 * Q + 1)
      let SBox := (p + 1) * (2 * (p + q + s) + 1)
      let res := execAlg3Run A σ rows p q s k
      evalSlope A (compSlopeToCoords res.1.1) = discrepancy A p q 0 k ∧
        evalSlope A (compSlopeToCoords res.1.2) = discrepancy A p q 0 (k - 1) ∧
        CompSlopeClean p (q + k - 1) res.1.1 ∧
        CompSlopeClean p (q + (k - 1) - 1) res.1.2 ∧
        res.2.ops ≤ 3 * B + SBox + 3 + (k - 1) * (38 * SBox * B) ∧
        res.2.space ≤ SBox + 1 + (k - 1) * (2 * SBox) := by
  intro k
  induction k with
  | zero =>
    intro hk1 _; omega
  | succ k ih =>
    intro _ hk
    rcases k with _ | k'
    · have hcell : ∀ m ≤ p, ∀ c, 1 ≤ c → c ≤ m / 2 → (getAlg2Cell rows c m).length ≤
          (P + 1) * (2 * Q + 1) := fun m hm c _ hc ↦
        compSlopeClean_length_le ((alg2TableInv_cell hinv (by omega) (hm.trans hpP)).2)
      have hrow_ev : ∀ m ≤ p, ∀ c, 1 ≤ c → c ≤ m / 2 →
          evalSlope A (compSlopeToCoords (getAlg2Cell rows c m)) = discrepancy A m c 0 1 :=
        fun m hm c _ _ ↦ by
          rw [(alg2TableInv_cell hinv (by omega) (hm.trans hpP)).1,
            evalSlope_slopeAlg2Table hσA]
      have hl := compLookupD01Half_props σ rows p (q : ℤ) ((P + 1) * (2 * Q + 1)) hB
        (hcell p le_rfl)
      have hl_in := compLookupD01Half_inBox_wide hσA hinv hpP hpQ (q : ℤ)
      have hbox : ∀ x ∈ (compLookupD01Half σ rows p (q : ℤ)).1,
          inSlopeBox p (p + q + s) x.1 = true := by
        intro x hx; have h := hl_in x hx; rw [inSlopeBox_iff] at h ⊢; simp at h; omega
      have hclean_wide := compSlopeClean_dedup hbox
      have hev : evalSlope A (compSlopeToCoords (dedupSlopeBox p (p + q + s)
          (compLookupD01Half σ rows p (q : ℤ)).1).1) = discrepancy A p q 0 1 := by
        rw [compSlopeToCoords_dedupSlopeBox]
        exact evalSlope_compLookupD01Half hσA (hrow_ev p le_rfl)
      have hbd : BoundedSlopeCoords p (q + 1 - 1) (compSlopeToCoords
          (dedupSlopeBox p (p + q + s) (compLookupD01Half σ rows p (q : ℤ)).1).1) := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, hev]
        exact coordSpan_mono A (by omega) (by omega) (discrepancy_mem_coordSpan_0_1 A p q)
      have hclean := compSlopeClean_of_bounded hclean_wide hbd
      rw [execAlg3Run]
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
        execPure_space, compSlopeToCoords_nil, evalSlope_zero, dedupSlopeBox_ops,
        dedupSlopeBox_space, Nat.sub_self, zero_mul, add_zero, compSlopeClean_nil,
        Nat.zero_add]
      refine ⟨by simpa using hev, ?_, hclean, trivial, ?_, ?_⟩
      · simp [discrepancy_zero_right]
      · have := hl.2.1; have := hl.1; omega
      · rw [hl.2.2]; omega
    · obtain ⟨ih_ev1, ih_ev2, ih_cl1, ih_cl2, ih_ops, ih_sp⟩ := ih (by omega) (by omega)
      have hstep := execAlg3RunStep_spec hσA hinv hpP hpQ (by omega : k' + 1 ≤ s) hs1 hB
        ih_ev1 ih_ev2 ih_cl1 ih_cl2 (by omega)
      rw [execAlg3Run]
      simp only [execBind_fst, execBind_ops, execBind_space]
      refine ⟨by simpa [Nat.cast_add] using hstep.1, ?_, hstep.2.2.1, hstep.2.2.2.1, ?_, ?_⟩
      · simpa [show ((k' + 1 + 1 : ℕ) : ℤ) - 1 = ((k' + 1 : ℕ) : ℤ) by omega] using hstep.2.1
      · have ho1 := ih_ops
        have ho2 := hstep.2.2.2.2.1
        have hmul : (k' + 1 + 1 - 1) * (38 * ((p + 1) * (2 * (p + q + s) + 1)) *
              ((P + 1) * (2 * Q + 1))) =
            (k' + 1 - 1) * (38 * ((p + 1) * (2 * (p + q + s) + 1)) *
              ((P + 1) * (2 * Q + 1))) +
              38 * ((p + 1) * (2 * (p + q + s) + 1)) * ((P + 1) * (2 * Q + 1)) := by
          rw [show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, add_mul, one_mul]
        omega
      · have hs1' := ih_sp
        have hs2' := hstep.2.2.2.2.2
        have hmul : (k' + 1 + 1 - 1) * (2 * ((p + 1) * (2 * (p + q + s) + 1))) =
            (k' + 1 - 1) * (2 * ((p + 1) * (2 * (p + q + s) + 1))) +
              2 * ((p + 1) * (2 * (p + q + s) + 1)) := by
          rw [show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, add_mul, one_mul]
        omega

/-- Exact correctness and intrinsic polynomial cost bounds for `execAlg3Discrepancy`. -/
theorem execAlg3Discrepancy_spec [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (hσA : σ A.val = (↑A⁻¹ : R)) (p q s : ℕ) :
    let P := max p (p / 2 + 2)
    let Q := p / 2
    let B := (P + 1) * (2 * Q + 1)
    let SBox := (p + 1) * (2 * (p + q + s) + 1)
    let res := execAlg3Discrepancy A σ p q s
    evalSlope A (compSlopeToCoords res.1) = discrepancy A p q 0 s ∧
      compSlopeToCoords res.1 = slopeAlg3Discrepancy A σ p q s ∧
      CompSlopeClean p (q + s) res.1 ∧
      res.2.ops ≤ 71 * (P + 1) * (Q + 1) * B ^ 2 + 71 * (p + 3) ^ 3 * (q + 1) * (2 * q + 3) ^ 2 +
        3 * B + SBox + s * (38 * SBox * B) + 12 ∧
      res.2.space ≤ 2 * (P + 1) * (Q + 1) * B + 2 * (p + 3) ^ 2 * (q + 1) * (2 * q + 3) +
        (p + 1) * (2 * q + 1) + 2 * s * SBox + 2 := by
  intro P Q B SBox res
  dsimp only [res]
  rw [execAlg3Discrepancy]
  split_ifs with h0 hs1
  · have hev : evalSlope A (compSlopeToCoords ([] : CompSlope R)) = discrepancy A p q 0 s := by
      rw [compSlopeToCoords_nil, evalSlope_zero]
      rcases h0 with rfl | hp1
      · simp [discrepancy_zero_right]
      · exact (discrepancy_eq_zero_of_le_one_left hp1).symm
    have heq : compSlopeToCoords ([] : CompSlope R) = slopeAlg3Discrepancy A σ p q s := by
      apply evalSlope_injective A
      rw [hev, evalSlope_slopeAlg3Discrepancy hσA]
    simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
      execPure_space, tickCost_ops, tickCost_space, add_zero]
    refine ⟨hev, heq, compSlopeClean_nil p (q + s), by omega, by omega⟩
  · subst hs1
    have h2 := execAlg2Discrepancy_spec A σ hσA p q
    refine ⟨by simpa [Nat.cast_one] using h2.1, ?_,
      compSlopeClean_mono le_rfl (by omega) h2.2.2.1, by omega, by omega⟩
    apply evalSlope_injective A
    rw [h2.1, evalSlope_slopeAlg3Discrepancy hσA, Nat.cast_one]
  · have hp2 : 2 ≤ p := by omega
    have hs2 : 2 ≤ s := by omega
    have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have htab := execAlg2Table_spec A σ hσA P Q (by dsimp [P, Q]; omega)
    have hpP : p ≤ P := by dsimp [P]; omega
    have hpQ : p / 2 < Q + 1 := by dsimp [Q]; omega
    have hrun := execAlg3Run_spec (q := q) hσA htab.1 hpP hpQ (by omega : 1 ≤ s) hB s
      (by omega) le_rfl
    have hev : evalSlope A (compSlopeToCoords
        (execAlg3Run A σ (execAlg2Table A σ P Q).1 p q s s).1.1) = discrepancy A p q 0 s :=
      hrun.1
    have heq : compSlopeToCoords
        (execAlg3Run A σ (execAlg2Table A σ P Q).1 p q s s).1.1 =
        slopeAlg3Discrepancy A σ p q s := by
      apply evalSlope_injective A
      rw [hev, evalSlope_slopeAlg3Discrepancy hσA]
    have hclean := compSlopeClean_mono le_rfl (by omega : q + s - 1 ≤ q + s) hrun.2.2.1
    simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
      execPure_space, add_zero]
    refine ⟨hev, heq, hclean, ?_, ?_⟩
    · have ho1 := htab.2.1
      have ho2 := hrun.2.2.2.2.1
      have hm : (s - 1) * (38 * SBox * B) ≤ s * (38 * SBox * B) :=
        Nat.mul_le_mul_right _ (Nat.sub_le s 1)
      dsimp only [P, Q, B, SBox] at *
      omega
    · have hs1' := htab.2.2
      have hs2' := hrun.2.2.2.2.2
      have hm : SBox + (s - 1) * (2 * SBox) + 1 ≤ 2 * s * SBox := by
        have hSBox : 1 ≤ SBox := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        calc SBox + (s - 1) * (2 * SBox) + 1
            ≤ 2 * SBox + (s - 1) * (2 * SBox) := by omega
          _ = (1 + (s - 1)) * (2 * SBox) := by ring
          _ = 2 * s * SBox := by
              rw [show 1 + (s - 1) = s by omega]; ring
      dsimp only [P, Q, B, SBox] at *
      omega

end ExecAlg3

/-! ### 2. Computable Algorithm 1 and Intrinsic Proposition 5.5 -/

section ExecAlg1

variable {R : Type*} [CommRing R]

/-- Computable $\mathrm{SL}(2, \mathbb{Z})$ action on `CompMT R`. -/
def compSL2MT (γ : SL(2, ℤ)) (c : CompMT R) : ExecM (CompMT R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ ((x.1.1, actHalfPlane γ x.1.2), x.2))

theorem compMTToCoords_compSL2MT (γ : SL(2, ℤ)) (c : CompMT R) :
    compMTToCoords (compSL2MT γ c).1 = coordSL2 γ (compMTToCoords c) := by
  rw [compSL2MT, execBind_fst, execPure_fst, coordSL2_def]
  induction c with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, compMTToCoords_cons, ih, compMTToCoords_cons, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]

omit [CommRing R] in
theorem compSL2MT_ops (γ : SL(2, ℤ)) (c : CompMT R) :
    (compSL2MT γ c).2.ops = c.length + 1 := by
  rw [compSL2MT, execBind_ops, tickOps_ops, execPure_ops, add_zero]

omit [CommRing R] in
theorem compSL2MT_space (γ : SL(2, ℤ)) (c : CompMT R) :
    (compSL2MT γ c).2.space = 0 := by
  rw [compSL2MT, execBind_space, tickOps_space, execPure_space, add_zero]

/-- Computable `CompSlope R` execution of Algorithm 1 (`fastAlg1Discrepancy`), using logarithmic
`fastPreprocessSL2` reduction followed by `execAlg2Discrepancy` or `execAlg3Discrepancy`,
`compSlopeOpp`, and `compSlopeSL2`. -/
def execFastAlg1Slope [DecidableEq R] (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) :
    ExecM (CompSlope R) :=
  if (p * s - r * q).natAbs ≤ 1 then do
    tickCost 1 1
    pure []
  else
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let s₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    if q₁ = 0 ∧ s₁ ≤ 1 then do
      tickCost 1 1
      pure []
    else do
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ ←
        if s₁ = 1 then execAlg2Discrepancy A σ p₁ q₂
        else execAlg3Discrepancy A σ p₁ q₂ s₁
      let c₁ ← if q₂ = q₁ then pure c₂ else compSlopeOpp σ c₂
      compSlopeSL2 γ⁻¹ c₁

/-- Computable `CompMT R` execution of Algorithm 1 (`fastAlg1Discrepancy`), returning the flat
$\mathcal{M}_T$-coordinate list paired with its intrinsic `ExecCost`. -/
def execFastAlg1Discrepancy [DecidableEq R] (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) :
    ExecM (CompMT R) :=
  if (p * s - r * q).natAbs ≤ 1 then do
    tickCost 1 1
    pure []
  else
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let s₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    if q₁ = 0 ∧ s₁ ≤ 1 then do
      tickCost 1 1
      pure []
    else do
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ ←
        if s₁ = 1 then execAlg2Discrepancy A σ p₁ q₂
        else execAlg3Discrepancy A σ p₁ q₂ s₁
      let c₁ ← if q₂ = q₁ then pure c₂ else compSlopeOpp σ c₂
      let mt₁ ← compSlopeToMT c₁
      compSL2MT γ⁻¹ mt₁

omit [CommRing R] in
private lemma list_map_length_sum_le {α : Type*} (l : List (α × List R)) (K : ℕ)
    (hl : ∀ x ∈ l, x.2.length ≤ K) :
    (l.map fun x ↦ x.2.length).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hl x (by simp)
    have ih' := ih (fun y hy ↦ hl y (by simp [hy]))
    omega

private lemma execFastAlg1Discrepancy_of_le_one [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    {p q r s : ℤ} (h : (p * s - r * q).natAbs ≤ 1) :
    (execFastAlg1Discrepancy A σ p q r s).1 = [] ∧
      (execFastAlg1Discrepancy A σ p q r s).2.ops = 1 ∧
      (execFastAlg1Discrepancy A σ p q r s).2.space = 1 := by
  rw [execFastAlg1Discrepancy, ite_eq_left h]
  simp [execBind_fst, execPure_fst, execBind_ops, execPure_ops, tickCost_ops,
    execBind_space, execPure_space, tickCost_space]

private lemma execFastAlg1_branch_eq [DecidableEq R] (A : Rˣ) (σ : R →+* R) (γ : SL(2, ℤ))
    (p₁ q₁ s₁ : ℕ) :
    (do
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ ←
        if s₁ = 1 then execAlg2Discrepancy A σ p₁ q₂
        else execAlg3Discrepancy A σ p₁ q₂ s₁
      let c₁ ← if q₂ = q₁ then pure c₂ else compSlopeOpp σ c₂
      let mt₁ ← compSlopeToMT c₁
      compSL2MT γ⁻¹ mt₁ : ExecM (CompMT R)) =
    ((let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ :=
        if s₁ = 1 then execAlg2Discrepancy A σ p₁ q₂
        else execAlg3Discrepancy A σ p₁ q₂ s₁
      let c₁ := if q₂ = q₁ then pure c₂.1 else compSlopeOpp σ c₂.1
      let mt₁ := compSlopeToMT c₁.1
      let fin := compSL2MT γ⁻¹ mt₁.1
      (fin.1, { ops := c₂.2.ops + (c₁.2.ops + (mt₁.2.ops + fin.2.ops)),
                space := c₂.2.space + (c₁.2.space + (mt₁.2.space + fin.2.space)) })) :
      ExecM (CompMT R)) := by
  by_cases hs1 : s₁ = 1 <;> by_cases hqq : min q₁ (p₁ - q₁) = q₁ <;>
    simp only [hs1, hqq, ↓reduceIte] <;> rfl

/-- Exact correctness and intrinsic `ExecM` complexity bounds for `execFastAlg1Discrepancy`. -/
theorem execFastAlg1Discrepancy_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) (p q r s : ℤ) :
    let D : ℕ := (p * s - r * q).natAbs
    let res := execFastAlg1Discrepancy A σ p q r s
    evalMT A (compMTToCoords res.1) = discrepancy A p q r s ∧
      compMTToCoords res.1 = fastAlg1Discrepancy A σ p q r s ∧
      res.2.ops ≤ 25000 * (D ^ 6 + 1) ∧
      res.2.space ≤ 25000 * (D ^ 6 + 1) := by
  intro D res
  have heq_iff : evalMT A (compMTToCoords res.1) = discrepancy A p q r s ↔
      compMTToCoords res.1 = fastAlg1Discrepancy A σ p q r s := by
    constructor
    · intro h; apply evalMT_injective A
      rw [h, (fastAlg1Discrepancy_correct hσA p q r s).1]
    · intro h; rw [h, (fastAlg1Discrepancy_correct hσA p q r s).1]
  by_cases hD1 : D ≤ 1
  · obtain ⟨h1, ho, hs⟩ := execFastAlg1Discrepancy_of_le_one A σ hD1
    have hev : evalMT A (compMTToCoords res.1) = discrepancy A p q r s := by
      change evalMT A (compMTToCoords (execFastAlg1Discrepancy A σ p q r s).1) = _
      rw [h1, compMTToCoords_nil, evalMT_zero]
      exact (discrepancy_eq_zero_of_det_le_one A hD1).symm
    exact ⟨hev, heq_iff.mp hev, by dsimp [res]; rw [ho]; omega, by dsimp [res]; rw [hs]; omega⟩
  · have hD : 1 ≤ D := by omega
    have hD2 : 2 ≤ D := by omega
    have hD6 : 1 ≤ D ^ 6 := Nat.one_le_pow 6 D hD
    have hspec := fastPreprocessSL2_spec (R := R) A p q r s
    dsimp only at hspec
    rcases hspec with ⟨hr₁, hp₁_nn, hq₁_range, hs₁_gcd, hdet_prod, hsl2_disc⟩
    set γ := fastPreprocessSL2 p q r s
    set p₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    set q₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    set s₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    set p₁ : ℕ := p₁Z.natAbs
    set q₁ : ℕ := q₁Z.natAbs
    set s₁ : ℕ := s₁Z.natAbs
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
    by_cases hq0s1 : q₁ = 0 ∧ s₁ ≤ 1
    · dsimp only [res]
      rw [execFastAlg1Discrepancy, ite_eq_right hD1]
      dsimp only
      rw [ite_eq_left hq0s1]
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, tickCost_ops,
        execBind_space, execPure_space, tickCost_space, add_zero]
      have hdisc_zero : discrepancy (R := R) A p q r s = 0 := by
        have hq0 : q₁ = 0 := hq0s1.1
        have hp₁_cast : (p₁ : ℤ) = p₁Z := Int.natAbs_of_nonneg hp₁_nn
        have hq₁_cast : (q₁ : ℤ) = q₁Z := Int.natAbs_of_nonneg hq₁Z_nn
        have hsl2 : sl2Act (R := R) A γ (discrepancy A p q r s) =
            discrepancy A (p₁ : ℤ) 0 0 (s₁ : ℤ) := by
          rw [hsl2_disc, ← hp₁_cast, ← hq₁_cast, hq0, Nat.cast_zero]
        have hs1_eq : s₁ = 1 := by omega
        rw [hs1_eq, Nat.cast_one, discrepancy_p_0_0_1] at hsl2
        have h0 : sl2Act (R := R) A γ⁻¹ (sl2Act A γ (discrepancy A p q r s)) =
            sl2Act A γ⁻¹ 0 := congr_arg (sl2Act A γ⁻¹) hsl2
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply,
          map_zero] at h0
        exact h0
      have hev : evalMT (R := R) A (compMTToCoords ([] : CompMT R)) = discrepancy A p q r s := by
        rw [compMTToCoords_nil, evalMT_zero, hdisc_zero]
      refine ⟨hev, ?_, by omega, by omega⟩
      apply evalMT_injective A
      rw [hev, (fastAlg1Discrepancy_correct hσA p q r s).1]
    · set q₂ : ℕ := min q₁ (p₁ - q₁)
      have hq₂_half : q₂ ≤ p₁ / 2 := by dsimp [q₂]; omega
      have hq₂_le_p₁ : q₂ ≤ p₁ := hq₂_half.trans (Nat.div_le_self p₁ 2)
      set c₂Exec :=
        if s₁ = 1 then execAlg2Discrepancy A σ p₁ q₂
        else execAlg3Discrepancy A σ p₁ q₂ s₁
      set c₁Exec := if q₂ = q₁ then pure c₂Exec.1 else compSlopeOpp σ c₂Exec.1
      set mt₁Exec := compSlopeToMT c₁Exec.1
      have hc₂_props : evalSlope A (compSlopeToCoords c₂Exec.1) = discrepancy A p₁ q₂ 0 s₁ ∧
          CompSlopeClean p₁ (q₂ + s₁) c₂Exec.1 ∧
          c₂Exec.2.ops ≤ 24000 * D ^ 6 ∧
          c₂Exec.2.space ≤ 200 * D ^ 6 := by
        by_cases hs1 : s₁ = 1
        · have h2 := execAlg2Discrepancy_spec A σ hσA p₁ q₂
          dsimp only [c₂Exec]; rw [ite_eq_left hs1]
          have hp3 : p₁ + 3 ≤ 3 * D := by omega
          have hq1_le : q₂ + 1 ≤ D := by omega
          have h2q3 : 2 * q₂ + 3 ≤ 3 * D := by omega
          have ho_poly : (p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2 ≤ 243 * D ^ 6 := by
            calc (p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2
                ≤ (3 * D) ^ 3 * D * (3 * D) ^ 2 := by gcongr
              _ = 243 * D ^ 6 := by ring
          have hs_poly : (p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3) ≤ 27 * D ^ 4 := by
            calc (p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3)
                ≤ (3 * D) ^ 2 * D * (3 * D) := by gcongr
              _ = 27 * D ^ 4 := by ring
          have hbox_le : (p₁ + 1) * (2 * q₂ + 1) ≤ 6 * D ^ 2 := by
            calc (p₁ + 1) * (2 * q₂ + 1) ≤ (2 * D) * (3 * D) := by gcongr <;> omega
              _ = 6 * D ^ 2 := by ring
          have hD4_le : D ^ 4 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
          have hD2_le : D ^ 2 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
          refine ⟨by rw [hs1]; exact h2.1,
            hs1 ▸ compSlopeClean_mono le_rfl (by omega) h2.2.2.1, ?_, ?_⟩
          · have ho := h2.2.2.2.2.1; nlinarith
          · have hs := h2.2.2.2.2.2; nlinarith
        · have h3 := execAlg3Discrepancy_spec A σ hσA p₁ q₂ s₁
          dsimp only at h3
          dsimp only [c₂Exec]; rw [ite_eq_right hs1]
          set P := max p₁ (p₁ / 2 + 2)
          set Q := p₁ / 2
          set B := (P + 1) * (2 * Q + 1)
          set SBox := (p₁ + 1) * (2 * (p₁ + q₂ + s₁) + 1)
          have hP1 : P + 1 ≤ 2 * D := by dsimp [P]; omega
          have hQ1 : Q + 1 ≤ D := by dsimp [Q]; omega
          have h2Q1 : 2 * Q + 1 ≤ 2 * D := by dsimp [Q]; omega
          have hB_le : B ≤ 4 * D ^ 2 := by
            calc B = (P + 1) * (2 * Q + 1) := rfl
              _ ≤ (2 * D) * (2 * D) := Nat.mul_le_mul hP1 h2Q1
              _ = 4 * D ^ 2 := by ring
          have hSBox_le : SBox ≤ 14 * D ^ 2 := by
            calc SBox = (p₁ + 1) * (2 * (p₁ + q₂ + s₁) + 1) := rfl
              _ ≤ (2 * D) * (7 * D) := by gcongr <;> omega
              _ = 14 * D ^ 2 := by ring
          have hp3 : p₁ + 3 ≤ 3 * D := by omega
          have hq1_le : q₂ + 1 ≤ D := by omega
          have h2q3 : 2 * q₂ + 3 ≤ 3 * D := by omega
          have hPQ3 : (P + 1) * (Q + 1) * B ^ 2 ≤ 32 * D ^ 6 := by
            calc (P + 1) * (Q + 1) * B ^ 2
                ≤ (2 * D) * D * (4 * D ^ 2) ^ 2 := by gcongr
              _ = 32 * D ^ 6 := by ring
          have ho_poly : (p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2 ≤ 243 * D ^ 6 := by
            calc (p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2
                ≤ (3 * D) ^ 3 * D * (3 * D) ^ 2 := by gcongr
              _ = 243 * D ^ 6 := by ring
          have hs_step : s₁ * (38 * SBox * B) ≤ 2128 * D ^ 5 := by
            calc s₁ * (38 * SBox * B)
                ≤ D * (38 * (14 * D ^ 2) * (4 * D ^ 2)) := by gcongr
              _ = 2128 * D ^ 5 := by ring
          have hD5_le : D ^ 5 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
          have hD4_le : D ^ 4 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
          have hD3_le : D ^ 3 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
          have hD2_le : D ^ 2 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
          refine ⟨h3.1, h3.2.2.1, ?_, ?_⟩
          · have ho := h3.2.2.2.1
            have h1 : 71 * (P + 1) * (Q + 1) * B ^ 2 ≤ 71 * (32 * D ^ 6) := by
              rw [show 71 * (P + 1) * (Q + 1) * B ^ 2 =
                71 * ((P + 1) * (Q + 1) * B ^ 2) by ring]
              exact Nat.mul_le_mul_left 71 hPQ3
            have h2 : 71 * (p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2 ≤ 71 * (243 * D ^ 6) := by
              rw [show 71 * (p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2 =
                71 * ((p₁ + 3) ^ 3 * (q₂ + 1) * (2 * q₂ + 3) ^ 2) by ring]
              exact Nat.mul_le_mul_left 71 ho_poly
            omega
          · have hs := h3.2.2.2.2
            have hsp1 : (P + 1) * (Q + 1) * B ≤ 8 * D ^ 4 := by
              calc (P + 1) * (Q + 1) * B ≤ (2 * D) * D * (4 * D ^ 2) := by gcongr
                _ = 8 * D ^ 4 := by ring
            have hsp2 : (p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3) ≤ 27 * D ^ 4 := by
              calc (p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3) ≤ (3 * D) ^ 2 * D * (3 * D) := by gcongr
                _ = 27 * D ^ 4 := by ring
            have hbox_le : (p₁ + 1) * (2 * q₂ + 1) ≤ 6 * D ^ 2 := by
              calc (p₁ + 1) * (2 * q₂ + 1) ≤ (2 * D) * (3 * D) := by gcongr <;> omega
                _ = 6 * D ^ 2 := by ring
            have hs3 : s₁ * SBox ≤ 14 * D ^ 3 := by
              calc s₁ * SBox ≤ D * (14 * D ^ 2) := by gcongr
                _ = 14 * D ^ 3 := by ring
            have h2sp1 : 2 * (P + 1) * (Q + 1) * B ≤ 16 * D ^ 4 := by
              rw [show 2 * (P + 1) * (Q + 1) * B = 2 * ((P + 1) * (Q + 1) * B) by ring]
              omega
            have h2sp2 : 2 * (p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3) ≤ 54 * D ^ 4 := by
              rw [show 2 * (p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3) =
                2 * ((p₁ + 3) ^ 2 * (q₂ + 1) * (2 * q₂ + 3)) by ring]
              omega
            have h2s3 : 2 * s₁ * SBox ≤ 28 * D ^ 3 := by
              rw [show 2 * s₁ * SBox = 2 * (s₁ * SBox) by ring]
              omega
            omega
      have hc₂_len : c₂Exec.1.length ≤ 10 * D ^ 2 := by
        have hc := compSlopeClean_length_le hc₂_props.2.1
        have hbox : (p₁ + 1) * (2 * (q₂ + s₁) + 1) ≤ 10 * D ^ 2 := by
          calc (p₁ + 1) * (2 * (q₂ + s₁) + 1) ≤ (2 * D) * (5 * D) := by gcongr <;> omega
            _ = 10 * D ^ 2 := by ring
        exact hc.trans hbox
      have hc₂_bd : BoundedSlopeCoords D (2 * D) (compSlopeToCoords c₂Exec.1) := by
        have hb0 : BoundedSlopeCoords (p₁ - 2) (q₂ + s₁ - 1) (compSlopeToCoords c₂Exec.1) := by
          rw [boundedSlopeCoords_iff_mem_coordSpan A, hc₂_props.1]
          exact discrepancy_mem_coordSpan_0_s A p₁ q₂ s₁
        exact boundedSlopeCoords_mono (by omega) (by omega) hb0
      have hc₂_poly_len : ∀ x ∈ c₂Exec.1, x.2.length ≤ D := by
        intro x hx
        have h := (compSlopeClean_boundedSlopeCoords hc₂_props.2.1 hc₂_bd x hx).2
        have hm : min D (2 * D) / 2 + 1 ≤ D := by omega
        exact h.trans hm
      have hc₁_ev : evalSlope A (compSlopeToCoords c₁Exec.1) = discrepancy A p₁ q₁ 0 s₁ := by
        dsimp only [c₁Exec]
        split_ifs with hqq
        · rw [execPure_fst, hc₂_props.1, hqq]
        · rw [compSlopeToCoords_opp_uncond, evalSlope_slopeOpp σ hσA, hc₂_props.1,
            opp_discrepancy_s σ hσA]
          have hqq2 : q₂ = p₁ - q₁ := by dsimp [q₂]; omega
          rw [hqq2, show (p₁ : ℤ) - ((p₁ - q₁ : ℕ) : ℤ) = (q₁ : ℤ) by omega]
      have hc₁_nodup : (c₁Exec.1.map Prod.fst).Nodup := by
        dsimp only [c₁Exec]
        split_ifs
        · rw [execPure_fst]; exact compSlopeClean_nodup hc₂_props.2.1
        · rw [compSlopeOpp_fst]
          exact (compSlopeClean_nodup hc₂_props.2.1).map halfPlane_opp_inj
      have hc₁_bd : BoundedSlopeCoords D (2 * D) (compSlopeToCoords c₁Exec.1) := by
        have hb0 : BoundedSlopeCoords (p₁ - 2) (q₁ + s₁ - 1) (compSlopeToCoords c₁Exec.1) := by
          rw [boundedSlopeCoords_iff_mem_coordSpan A, hc₁_ev]
          exact discrepancy_mem_coordSpan_0_s A p₁ q₁ s₁
        exact boundedSlopeCoords_mono (by omega) (by omega) hb0
      have hc₁_len : c₁Exec.1.length ≤ 10 * D ^ 2 := by
        dsimp only [c₁Exec]; split_ifs
        · rw [execPure_fst]; exact hc₂_len
        · rw [compSlopeOpp_length]; exact hc₂_len
      have hc₁_poly_len : ∀ x ∈ c₁Exec.1, x.2.length ≤ D := by
        dsimp only [c₁Exec]; split_ifs
        · rw [execPure_fst]; exact hc₂_poly_len
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := compSlopeOpp_mem σ hx
          exact (compPolyMap_length_le σ y.2).trans (hc₂_poly_len y hy)
      have hc₁_ops : c₁Exec.2.ops ≤ 10 * D ^ 2 + 1 := by
        dsimp only [c₁Exec]; split_ifs
        · rw [execPure_ops]; exact Nat.zero_le _
        · rw [compSlopeOpp_ops]; omega
      have hc₁_sp : c₁Exec.2.space = 0 := by
        dsimp only [c₁Exec]; split_ifs
        · rw [execPure_space]
        · rw [compSlopeOpp_space]
      have hmt := compSlopeToMT_bounded_props hc₁_nodup hc₁_bd
      have hmt_len : mt₁Exec.1.length ≤ 10 * D ^ 3 := by
        calc mt₁Exec.1.length
            ≤ c₁Exec.1.length * (min D (2 * D) / 2 + 1) := hmt.1
          _ ≤ (10 * D ^ 2) * D := Nat.mul_le_mul hc₁_len (by omega)
          _ = 10 * D ^ 3 := by ring
      have hmt_ops : mt₁Exec.2.ops ≤ 20 * D ^ 3 + 10 * D ^ 2 + 1 := by
        have hsum : (c₁Exec.1.map fun x ↦ x.2.length).sum ≤ 10 * D ^ 3 :=
          (list_map_length_sum_le c₁Exec.1 D hc₁_poly_len).trans
            (by calc c₁Exec.1.length * D ≤ (10 * D ^ 2) * D := Nat.mul_le_mul_right D hc₁_len
                  _ = 10 * D ^ 3 := by ring)
        have h1 : c₁Exec.1.length * (min D (2 * D) / 2 + 1) ≤ 10 * D ^ 3 := by
          calc c₁Exec.1.length * (min D (2 * D) / 2 + 1)
              ≤ (10 * D ^ 2) * D := Nat.mul_le_mul hc₁_len (by omega)
            _ = 10 * D ^ 3 := by ring
        have h2 := hmt.2.1
        dsimp only [mt₁Exec]
        omega
      have hmt_sp : mt₁Exec.2.space ≤ 10 * D ^ 3 + 1 := by
        have h1 : c₁Exec.1.length * (min D (2 * D) / 2 + 1) ≤ 10 * D ^ 3 := by
          calc c₁Exec.1.length * (min D (2 * D) / 2 + 1)
              ≤ (10 * D ^ 2) * D := Nat.mul_le_mul hc₁_len (by omega)
            _ = 10 * D ^ 3 := by ring
        have h2 := hmt.2.2.1
        dsimp only [mt₁Exec]
        omega
      have hres_eq : res =
          ((compSL2MT γ⁻¹ mt₁Exec.1).1,
            { ops := c₂Exec.2.ops + (c₁Exec.2.ops + (mt₁Exec.2.ops +
                (compSL2MT γ⁻¹ mt₁Exec.1).2.ops)),
              space := c₂Exec.2.space + (c₁Exec.2.space + (mt₁Exec.2.space +
                (compSL2MT γ⁻¹ mt₁Exec.1).2.space)) }) := by
        dsimp only [res]
        rw [execFastAlg1Discrepancy, ite_eq_right hD1]
        dsimp only
        rw [ite_eq_right hq0s1]
        exact execFastAlg1_branch_eq A σ γ p₁ q₁ s₁
      have hev : evalMT A (compMTToCoords res.1) = discrepancy A p q r s := by
        rw [congrArg Prod.fst hres_eq, compMTToCoords_compSL2MT, evalMT_coordSL2,
          compMTToCoords_compSlopeToMT, evalMT_slopeToMTCoords, hc₁_ev]
        have hp₁_cast : (p₁ : ℤ) = p₁Z := Int.natAbs_of_nonneg hp₁_nn
        have hq₁_cast : (q₁ : ℤ) = q₁Z := Int.natAbs_of_nonneg hq₁Z_nn
        rw [hp₁_cast, hq₁_cast, ← hsl2_disc, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, AlgEquiv.one_apply]
      refine ⟨hev, heq_iff.mp hev, ?_, ?_⟩
      · rw [congrArg (fun x ↦ x.2.ops) hres_eq]
        dsimp only
        rw [compSL2MT_ops]
        have hD3_le : D ^ 3 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
        have hD2_le : D ^ 2 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
        have hc2_ops := hc₂_props.2.2.1
        omega
      · rw [congrArg (fun x ↦ x.2.space) hres_eq]
        dsimp only
        rw [compSL2MT_space, hc₁_sp]
        have hD3_le : D ^ 3 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by omega)
        have hc2_sp := hc₂_props.2.2.2
        omega

/-- Computable `ExecM`-instrumented Proposition 5.5: there exists an
explicit universal constant $C > 0$ such that the computable algorithm `execFastAlg1Discrepancy`
computes $D\binom{p\ r}{q\ s}$ in `CompMT R` using at most $C (|ps - rq|^6 + 1)$ intrinsic
operations and space units inside `ExecM`, after at most
$2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ Euclidean preprocessing steps. -/
theorem execProposition_complexity :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] [DecidableEq R] (A : Rˣ) (σ : R →+* R),
        σ A.val = (↑A⁻¹ : R) →
          ∀ p q r s : ℤ,
            let D : ℕ := (p * s - r * q).natAbs
            let res := execFastAlg1Discrepancy A σ p q r s
            evalMT A (compMTToCoords res.1) = discrepancy A p q r s ∧
            compMTToCoords res.1 = fastAlg1Discrepancy A σ p q r s ∧
            res.2.ops ≤ C * (D ^ 6 + 1) ∧
            res.2.space ≤ C * (D ^ 6 + 1) ∧
            fastEuclidSL2Steps r s ≤ 2 * Nat.log 2 (min r.natAbs s.natAbs + 1) + 4 := by
  refine ⟨25000, by omega, fun A σ hσA p q r s ↦ ?_⟩
  have h := execFastAlg1Discrepancy_spec hσA p q r s
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fastEuclidSL2Steps_le r s⟩

/-- Homogeneous $O(|ps - rq|^6)$ intrinsic `ExecM` time and space bound for
`execFastAlg1Discrepancy` when $1 \le |ps - rq|$. -/
theorem execProposition_complexity_pos :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] [DecidableEq R] (A : Rˣ) (σ : R →+* R),
        σ A.val = (↑A⁻¹ : R) →
          ∀ p q r s : ℤ, 1 ≤ (p * s - r * q).natAbs →
            let res := execFastAlg1Discrepancy A σ p q r s
            evalMT A (compMTToCoords res.1) = discrepancy A p q r s ∧
            res.2.ops ≤ C * (p * s - r * q).natAbs ^ 6 ∧
            res.2.space ≤ C * (p * s - r * q).natAbs ^ 6 := by
  refine ⟨50000, by omega, fun A σ hσA p q r s hD ↦ ?_⟩
  have h := execFastAlg1Discrepancy_spec hσA p q r s
  have hD6 : 1 ≤ (p * s - r * q).natAbs ^ 6 := Nat.one_le_pow 6 _ hD
  refine ⟨h.1, ?_, ?_⟩
  · have := h.2.2.1; nlinarith
  · have := h.2.2.2; nlinarith

end ExecAlg1

end Papers.arxiv_2405_20159

