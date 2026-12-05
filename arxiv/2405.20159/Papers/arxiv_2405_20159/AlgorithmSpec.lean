module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v1,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.CoordOps

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Recursive Algorithms for the Frohman--Gelca Discrepancy (Section 5)

This module formalizes Algorithms 1--3, Propositions 5.1 and 5.4, coordinate support bounds on
the algorithm outputs, and formal counterexamples for the boundary-condition and support-bound
notes in Section 5 of Siki Wang and Helen Wong, *Fast Algorithm for Multiplication on the Skein
Algebra of One-hole Torus* (`arXiv:2405.20159v1`). See `README.md` (`## Formalization Notes`)
for full details on the repaired edge cases and index shifts.

## Main declarations

* `Papers.arxiv_2405_20159.alg2Table`, `Papers.arxiv_2405_20159.alg2Discrepancy`,
  `Papers.arxiv_2405_20159.alg2Discrepancy_correct`,
  `Papers.arxiv_2405_20159.boundedMTCoords_alg2Discrepancy`:
  Algorithm 2 via bottom-up row-by-row dynamic programming, its exact correctness
  (Proposition 5.1), and tight coordinate support bound.
* `Papers.arxiv_2405_20159.alg3Discrepancy`,
  `Papers.arxiv_2405_20159.alg3Discrepancy_correct`,
  `Papers.arxiv_2405_20159.boundedMTCoords_alg3Discrepancy`:
  Algorithm 3, its exact correctness, and tight coordinate support bound.
* `Papers.arxiv_2405_20159.alg1Discrepancy`,
  `Papers.arxiv_2405_20159.alg1Discrepancy_correct`:
  Algorithm 1 computing $D\binom{p\ r}{q\ s}$ in $\mathcal{M}_T$-basis coordinates for all
  $p, q, r, s \in \mathbb{Z}$, and Proposition 5.4.
* `Papers.arxiv_2405_20159.alg1_q1_zero_s1_ge_two_erratum`,
  `Papers.arxiv_2405_20159.remark_L1025_bound_counterexample`,
  `Papers.arxiv_2405_20159.proof_L1066_negative_slope_counterexample`:
  formal counterexamples witnessing the Section 5 boundary-condition and support-bound notes
  documented in `README.md`.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-! ### 1. Lookup and Curve-Multiplication Subroutines on `MTCoords` -/

/-- Coordinate-level computation of $D\binom{1\ p}{0\ q}$ ($p, q \in \mathbb{Z}$) via Corollary
`\label{extraterms}` (`rev ∘ tw^a` combined with sign symmetry when $q < 0$). -/
noncomputable def lookupD10FromRows (row : ℕ → ℕ → MTCoords R) (p q : ℤ) : MTCoords R :=
  if 0 ≤ q then
    coordRev (lookupD01FromRows row q.natAbs p)
  else
    coordRev (lookupD01FromRows row q.natAbs (-p))

/-- Correctness of `lookupD10FromRows`. -/
theorem evalMT_lookupD10FromRows {A : Rˣ} {row : ℕ → ℕ → MTCoords R} {p q : ℤ}
    (hrow : ∀ c : ℕ, 1 ≤ c → c < q.natAbs →
      evalMT A (row c q.natAbs) = discrepancy A q.natAbs c 0 1) :
    evalMT A (lookupD10FromRows row p q) = discrepancy A 1 0 p q := by
  rw [lookupD10FromRows, discrepancy_1_0_p_q_eq_rev]
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq, evalMT_coordRev]
    have hq_eq : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq
    rw [evalMT_lookupD01FromRows]
    · rw [hq_eq]
    · intro hp3 hc0
      have hnn := Int.emod_nonneg p (by omega : (q.natAbs : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      have heq : (((p % (q.natAbs : ℤ)).toNat : ℕ) : ℤ) = p % (q.natAbs : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← heq]
      exact hrow _ (by omega) (by omega)
  · rw [ite_eq_right hq, evalMT_coordRev]
    have hq_eq : (q.natAbs : ℤ) = -q := by omega
    rw [evalMT_lookupD01FromRows]
    · rw [hq_eq, discrepancy_neg_left]
    · intro hp3 hc0
      have hnn := Int.emod_nonneg (-p) (by omega : (q.natAbs : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (-p) (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      have heq : (((-p % (q.natAbs : ℤ)).toNat : ℕ) : ℤ) = -p % (q.natAbs : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← heq]
      exact hrow _ (by omega) (by omega)

private lemma evalMT_coordMulEta_iterate (A : Rˣ) (k : ℕ) (c : MTCoords R) :
    evalMT (R := R) A (coordMulEta^[k] c) = eta A ^ k * evalMT A c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', evalMT_coordMulEta, ih, pow_succ', mul_assoc]

private lemma evalMT_finsuppSum (A : Rˣ) (u : MTCoords R)
    (g : ℕ × HalfPlane → R → MTCoords R) :
    evalMT (R := R) A (u.sum g) = u.support.sum fun idx ↦ evalMT A (g idx (u idx)) := by
  rw [Finsupp.sum, evalMT_eq_repr_symm, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← evalMT_eq_repr_symm]

/-- Coordinate-level left multiplication `(1, 0)_T * u` expanding Equation `(1)` (`\label{def:D}`)
term-by-term using `lookupD10FromRows`. -/
noncomputable def coordMulLeft10 (A : Rˣ) (row : ℕ → ℕ → MTCoords R) (u : MTCoords R) :
    MTCoords R :=
  u.sum fun idx r ↦
    r • (if idx.2 = HalfPlane.zero then
      Finsupp.single (idx.1, HalfPlane.toHalfPlane 1 0) 1
    else
      let a := idx.2.p
      let b := idx.2.q
      coordMulEta^[idx.1]
        ((A ^ b : Rˣ).val • coordOfCurve (1 + a) b +
         (A ^ (-b) : Rˣ).val • coordOfCurve (1 - a) (-b) +
         coordMulEta (lookupD10FromRows row a b)))

/-- Correctness of `coordMulLeft10`: evaluates to `torusCurve A 1 0 * evalMT A u`. -/
theorem evalMT_coordMulLeft10 {A : Rˣ} {row : ℕ → ℕ → MTCoords R} {u : MTCoords R}
    (hrow : ∀ idx ∈ u.support, ∀ c : ℕ, 1 ≤ c → c < idx.2.q.natAbs →
      evalMT A (row c idx.2.q.natAbs) = discrepancy A idx.2.q.natAbs c 0 1) :
    evalMT A (coordMulLeft10 A row u) = torusCurve A 1 0 * evalMT A u := by
  rw [coordMulLeft10, evalMT_finsuppSum, evalMT_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [evalMT_smul, mul_smul_comm]
  congr 1
  rcases idx with ⟨k, s⟩
  dsimp only
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [ite_eq_left rfl, evalMT_single, one_smul, mtBasisElem_zero_slope]
    let s10 : HalfPlane := ⟨1, 0, (isHalfPlane_iff 1 0).mpr (Or.inl (by omega))⟩
    have h10 : HalfPlane.toHalfPlane 1 0 = s10 := HalfPlane.toHalfPlane_self s10
    have hne : HalfPlane.toHalfPlane 1 0 ≠ HalfPlane.zero := by
      rw [h10]; intro h; have := congr_arg HalfPlane.p h; simp [s10] at this
    rw [mtBasisElem_of_ne_zero A k hne, h10,
      ← ((commute_eta A (torusCurve A 1 0)).pow_left k).eq]
  · rw [ite_eq_right hs, evalMT_coordMulEta_iterate, evalMT_add, evalMT_add, evalMT_smul,
      evalMT_smul, evalMT_coordOfCurve, evalMT_coordOfCurve, evalMT_coordMulEta,
      evalMT_lookupD10FromRows (fun c hc1 hclt ↦ hrow (k, s) hidx c hc1 hclt),
      mtBasisElem_of_ne_zero A k hs,
      ← mul_assoc (torusCurve A 1 0), ← ((commute_eta A (torusCurve A 1 0)).pow_left k).eq,
      mul_assoc (eta A ^ k), torusCurve_mul_eq_add_eta_mul_discrepancy A 1 0 s.p s.q]
    simp [Units.smul_def]

/-- Coordinate-level right multiplication `u * (0, 1)_T` using a row table `row`
(`lookupD01FromRows` with `coordRefl σ` for negative second slope coordinates). -/
noncomputable def coordMulRight01Row (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → MTCoords R)
    (u : MTCoords R) : MTCoords R :=
  u.sum fun idx r ↦
    r • (if idx.2 = HalfPlane.zero then
      Finsupp.single (idx.1, HalfPlane.toHalfPlane 0 1) 1
    else
      let a := idx.2.p
      let b := idx.2.q
      let dCoords :=
        if 0 ≤ b then lookupD01FromRows row a.natAbs b
        else coordRefl σ (lookupD01FromRows row a.natAbs (-b))
      coordMulEta^[idx.1]
        ((A ^ a : Rˣ).val • coordOfCurve a (b + 1) +
         (A ^ (-a) : Rˣ).val • coordOfCurve a (b - 1) +
         coordMulEta dCoords))

/-- Correctness of `coordMulRight01Row`: evaluates to `evalMT A u * torusCurve A 0 1` whenever
`row c a.natAbs` is valid for all `1 ≤ c ≤ |b|` (since `(|b| % a) ≤ |b|`). -/
theorem evalMT_coordMulRight01Row {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → MTCoords R} {u : MTCoords R}
    (hrow : ∀ idx ∈ u.support, ∀ c : ℕ, 1 ≤ c → c ≤ idx.2.q.natAbs →
      evalMT A (row c idx.2.p.natAbs) = discrepancy A idx.2.p.natAbs c 0 1) :
    evalMT A (coordMulRight01Row A σ row u) = evalMT A u * torusCurve A 0 1 := by
  rw [coordMulRight01Row, evalMT_finsuppSum, evalMT_def, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [evalMT_smul, smul_mul_assoc]
  congr 1
  rcases idx with ⟨k, s⟩
  dsimp only
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [ite_eq_left rfl, evalMT_single, one_smul, mtBasisElem_zero_slope]
    let s01 : HalfPlane := ⟨0, 1, (isHalfPlane_iff 0 1).mpr (Or.inr ⟨rfl, by omega⟩)⟩
    have h01 : HalfPlane.toHalfPlane 0 1 = s01 := HalfPlane.toHalfPlane_self s01
    have hne : HalfPlane.toHalfPlane 0 1 ≠ HalfPlane.zero := by
      rw [h01]; intro h; have := congr_arg HalfPlane.q h; simp [s01] at this
    rw [mtBasisElem_of_ne_zero A k hne, h01]
  · have hp_nn : 0 ≤ s.p := by
      rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp | ⟨hp, _⟩ <;> omega
    have hp_eq : (s.p.natAbs : ℤ) = s.p := Int.natAbs_of_nonneg hp_nn
    rw [ite_eq_right hs]
    have hd : evalMT A
        (if 0 ≤ s.q then lookupD01FromRows row s.p.natAbs s.q
         else coordRefl σ (lookupD01FromRows row s.p.natAbs (-s.q))) =
        discrepancy A s.p s.q 0 1 := by
      by_cases hq_nn : 0 ≤ s.q
      · rw [ite_eq_left hq_nn, evalMT_lookupD01FromRows]
        · rw [hp_eq]
        · intro hp3 hc0
          have hq_eq : (s.q.natAbs : ℤ) = s.q := Int.natAbs_of_nonneg hq_nn
          rw [← hq_eq, ← Int.natCast_mod, Int.toNat_natCast] at hc0 ⊢
          exact hrow (k, s) hidx _ (by omega) (Nat.mod_le _ _)
      · rw [ite_eq_right hq_nn, evalMT_coordRefl σ hσA, evalMT_lookupD01FromRows]
        · rw [hp_eq, reflHom_discrepancy_s σ hσA, neg_neg]
        · intro hp3 hc0
          have hq_eq : (s.q.natAbs : ℤ) = -s.q := Int.ofNat_natAbs_of_nonpos (by omega)
          rw [← hq_eq, ← Int.natCast_mod, Int.toNat_natCast] at hc0 ⊢
          exact hrow (k, s) hidx _ (by omega) (Nat.mod_le _ _)
    rw [evalMT_coordMulEta_iterate, evalMT_add, evalMT_add, evalMT_smul, evalMT_smul,
      evalMT_coordOfCurve, evalMT_coordOfCurve, evalMT_coordMulEta, hd,
      mtBasisElem_of_ne_zero A k hs, mul_assoc (eta A ^ k),
      torusCurve_mul_eq_add_eta_mul_discrepancy A s.p s.q 0 1]
    simp [Units.smul_def]

/-- Coordinate-level right multiplication `u * (0, 1)_T` using a half-range table `row`
(`lookupD01Half`), used in Algorithm 3 (`\label{subroutine:bigs}`). -/
noncomputable def coordMulRight01Half (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → MTCoords R)
    (u : MTCoords R) : MTCoords R :=
  u.sum fun idx r ↦
    r • (if idx.2 = HalfPlane.zero then
      Finsupp.single (idx.1, HalfPlane.toHalfPlane 0 1) 1
    else
      let a := idx.2.p
      let b := idx.2.q
      coordMulEta^[idx.1]
        ((A ^ a : Rˣ).val • coordOfCurve a (b + 1) +
         (A ^ (-a) : Rˣ).val • coordOfCurve a (b - 1) +
         coordMulEta (lookupD01Half σ row a.natAbs b)))

/-- Correctness of `coordMulRight01Half`. -/
theorem evalMT_coordMulRight01Half {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → MTCoords R} {u : MTCoords R}
    (hrow : ∀ idx ∈ u.support, ∀ c : ℕ, 1 ≤ c → c ≤ idx.2.p.natAbs / 2 →
      evalMT A (row c idx.2.p.natAbs) = discrepancy A idx.2.p.natAbs c 0 1) :
    evalMT A (coordMulRight01Half A σ row u) = evalMT A u * torusCurve A 0 1 := by
  rw [coordMulRight01Half, evalMT_finsuppSum, evalMT_def, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [evalMT_smul, smul_mul_assoc]
  congr 1
  rcases idx with ⟨k, s⟩
  dsimp only
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [ite_eq_left rfl, evalMT_single, one_smul, mtBasisElem_zero_slope]
    let s01 : HalfPlane := ⟨0, 1, (isHalfPlane_iff 0 1).mpr (Or.inr ⟨rfl, by omega⟩)⟩
    have h01 : HalfPlane.toHalfPlane 0 1 = s01 := HalfPlane.toHalfPlane_self s01
    have hne : HalfPlane.toHalfPlane 0 1 ≠ HalfPlane.zero := by
      rw [h01]; intro h; have := congr_arg HalfPlane.q h; simp [s01] at this
    rw [mtBasisElem_of_ne_zero A k hne, h01]
  · have hp_nn : 0 ≤ s.p := by
      rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp | ⟨hp, _⟩ <;> omega
    have hp_eq : (s.p.natAbs : ℤ) = s.p := Int.natAbs_of_nonneg hp_nn
    rw [ite_eq_right hs, evalMT_coordMulEta_iterate, evalMT_add, evalMT_add, evalMT_smul,
      evalMT_smul, evalMT_coordOfCurve, evalMT_coordOfCurve, evalMT_coordMulEta,
      evalMT_lookupD01Half hσA (fun c hc1 hcle ↦ hrow (k, s) hidx c hc1 hcle),
      hp_eq, mtBasisElem_of_ne_zero A k hs, mul_assoc (eta A ^ k),
      torusCurve_mul_eq_add_eta_mul_discrepancy A s.p s.q 0 1]
    simp [Units.smul_def]

/-! ### 2. Algorithm 2 (`\label{subroutine:s=1}`): Bottom-Up Row Table and Correctness -/

/-- Compute $D(1, 0; m, n + 1)$ in Algorithm 2 row `n ≥ 1` from previous rows `< n`, using
`coordOpp σ` when `m % (n + 1) = n` (the `n = 1` case `D(2, 1; 0, 1) = 1` is a base case). -/
noncomputable def lookupExtraPlus1 (σ : R →+* R) (prevRows : ℕ → ℕ → MTCoords R)
    (m n : ℕ) : MTCoords R :=
  if n = 1 then
    coordRev (lookupD01FromRows prevRows 2 m)
  else
    let k : ℕ := n + 1
    let c : ℕ := m % k
    let base : MTCoords R :=
      if c = 0 then 0
      else if c = n then coordOpp σ (prevRows 1 k)
      else prevRows c k
    coordRev (coordTwPow ((m / k : ℕ) : ℤ) base)

/-- Correctness of `lookupExtraPlus1`. -/
theorem evalMT_lookupExtraPlus1 {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {prevRows : ℕ → ℕ → MTCoords R} {m n : ℕ} (hn : 1 ≤ n)
    (hprev : ∀ c : ℕ, 1 ≤ c → c < n → evalMT A (prevRows c (n + 1)) =
      discrepancy A ((n + 1 : ℕ) : ℤ) c 0 1) :
    evalMT A (lookupExtraPlus1 σ prevRows m n) = discrepancy A 1 0 m ((n + 1 : ℕ) : ℤ) := by
  rw [lookupExtraPlus1]
  by_cases hn1 : n = 1
  · rw [ite_eq_left hn1, evalMT_coordRev, evalMT_lookupD01FromRows (fun h3 _ ↦ by omega), hn1]
    simpa using (discrepancy_1_0_p_q_eq_rev (R := R) A m 2).symm
  · rw [ite_eq_right hn1]
    have hn2 : 2 ≤ n := by omega
    dsimp only
    set k : ℕ := n + 1
    set c : ℕ := m % k
    have hc_lt : c < k := Nat.mod_lt m (by omega)
    have hbase : evalMT A
        (if c = 0 then 0 else if c = n then coordOpp σ (prevRows 1 k) else prevRows c k) =
        discrepancy A k c 0 1 := by
      by_cases hc0 : c = 0
      · rw [ite_eq_left hc0, evalMT_zero, hc0, Nat.cast_zero, discrepancy_p_0_0_1]
      · rw [ite_eq_right hc0]
        by_cases hcn : c = n
        · rw [ite_eq_left hcn, evalMT_coordOpp σ hσA, hprev 1 (by omega) (by omega),
            opp_discrepancy σ hσA, hcn]
          congr 1; omega
        · rw [ite_eq_right hcn, hprev c (by omega) (by omega)]
    rw [evalMT_coordRev, evalMT_coordTwPow, hbase, tw_zpow_discrepancy_s,
      ← discrepancy_1_0_p_q_eq_rev]
    congr 1
    have hdiv : k * (m / k) + c = m := Nat.div_add_mod m k
    have hdivZ : ((m / k : ℕ) : ℤ) * (k : ℤ) + (c : ℤ) = (m : ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact hdiv)
    exact hdivZ

/-- Inner loop of Algorithm 2 (`\label{subroutine:s=1}`) computing row `n` (`m ↦ D(m, n; 0, 1)`)
for `n ≥ 1` from `prevRows` (`c < n`).
* For `m ≤ 1`, returns `0`; for `m = 2`, returns `0` (even `n`) or `1` (odd `n`).
* For `3 ≤ m < n`, reduces `n` mod `m` into `prevRows` via `lookupD01FromRows`.
* For `m = n`, returns `0` ($D(n, n; 0, 1) = 0$).
* For `m = n + 1`, returns $\mathrm{opp}(D(n + 1, 1; 0, 1))$.
* For `m = p + 1 ≥ n + 2`, computes the three extra terms $D(1, 0; p, n - 1)$, $D(1, 0; p, n)$,
  $D(1, 0; p, n + 1)$ (correcting the L909 index-shift typo `m` → `m - 1 = p`) and applies
  Corollary `\label{1-recursion}`. -/
noncomputable def buildAlg2Row (A : Rˣ) (σ : R →+* R) (prevRows : ℕ → ℕ → MTCoords R)
    (n : ℕ) : ℕ → MTCoords R :=
  let rec go : ℕ → MTCoords R × MTCoords R
    | 0 => (0, 0)
    | 1 => (0, 0)
    | 2 =>
      let v2 : MTCoords R := if n % 2 = 0 then 0 else Finsupp.single (0, HalfPlane.zero) 1
      (v2, 0)
    | p + 1 =>
      let (prev1, prev2) := go p
      if p + 1 < n then
        (lookupD01FromRows prevRows (p + 1) n, prev1)
      else if p + 1 = n then
        (0, prev1)
      else if p + 1 = n + 1 then
        let val : MTCoords R :=
          if n = 1 then Finsupp.single (0, HalfPlane.zero) 1
          else coordOpp σ (prevRows 1 (n + 1))
        (val, prev1)
      else
        let pZ : ℤ := (p : ℤ)
        let nZ : ℤ := (n : ℤ)
        let term1 := (A ^ (-nZ) : Rˣ).val • coordMulLeft10 A prevRows prev1
        let term2 := (A ^ (-2 * nZ) : Rˣ).val • prev2
        let term3 := (A ^ (-pZ - nZ) : Rˣ).val • lookupD10FromRows prevRows pZ (nZ - 1)
        let d10pn := lookupD10FromRows prevRows pZ nZ
        let term4 := (A ^ (-nZ) : Rˣ).val • coordMulRight01Row A σ prevRows d10pn
        let term5 := (A ^ (pZ - nZ) : Rˣ).val • lookupExtraPlus1 σ prevRows p n
        (term1 - term2 + term3 - term4 + term5, prev1)
  fun m ↦ (go m).1

/-- Outer loop of Algorithm 2 building the DP rows `alg2Table A σ n m = D(m, n; 0, 1)` by
structural recursion on `n : ℕ`. -/
noncomputable def alg2Table (A : Rˣ) (σ : R →+* R) : ℕ → ℕ → MTCoords R
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev (k : ℕ) : ℕ → MTCoords R :=
      if k ≤ n then alg2Table A σ k else fun _ ↦ 0
    buildAlg2Row A σ prev (n + 1)

/-- Algorithm 2 (`\label{subroutine:s=1}`): computes the $\mathcal{M}_T$-coordinates of
$D\binom{p\ 0}{q\ 1}$ for all $p, q \in \mathbb{N}$ (matching Algorithm 2 verbatim when
$1 \le q \le p$ and reducing via twist/opposition when $q > p / 2$). -/
noncomputable def alg2Discrepancy (A : Rˣ) (σ : R →+* R) (p q : ℕ) : MTCoords R :=
  if q = 0 ∨ p ≤ 1 then 0
  else if q ≤ p / 2 then alg2Table A σ q p
  else lookupD01Half σ (fun c m ↦ alg2Table A σ c m) p q

private lemma buildAlg2Row_go_snd (A : Rˣ) (σ : R →+* R) (prevRows : ℕ → ℕ → MTCoords R)
    (n m : ℕ) (hm : 2 ≤ m) :
    (buildAlg2Row.go A σ prevRows n (m + 1)).2 = (buildAlg2Row.go A σ prevRows n m).1 := by
  rcases m with _ | _ | k
  · omega
  · omega
  · simp only [buildAlg2Row.go]
    split_ifs <;> rfl

/-- Correctness of every row of `alg2Table`: `evalMT A (alg2Table A σ n m) = discrepancy A m n 0 1`
for all `n m : ℕ`. -/
theorem evalMT_alg2Table {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (n m : ℕ) :
    evalMT A (alg2Table A σ n m) = discrepancy A m n 0 1 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih_n =>
    rcases n with _ | n'
    · rw [alg2Table, evalMT_zero, Nat.cast_zero, discrepancy_p_0_0_1]
    · rw [alg2Table]
      set n := n' + 1
      have hn_pos : 1 ≤ n := by omega
      set prev : ℕ → ℕ → MTCoords R := fun k ↦ if k ≤ n' then alg2Table A σ k else fun _ ↦ 0
      have hprev : ∀ k < n, ∀ p', evalMT A (prev k p') = discrepancy A p' k 0 1 := by
        intro k hk p'
        have hle : k ≤ n' := by omega
        dsimp only [prev]
        rw [ite_eq_left hle]
        exact ih_n k hk p'
      change evalMT A (buildAlg2Row A σ prev n m) = discrepancy A m n 0 1
      rw [buildAlg2Row]
      induction m using Nat.strong_induction_on with
      | _ m ih_m =>
        rcases m with _ | _ | _ | p'
        · rw [buildAlg2Row.go, evalMT_zero, Nat.cast_zero, discrepancy_zero_left]
        · rw [buildAlg2Row.go, evalMT_zero, Nat.cast_one, discrepancy_one_left]
        · rw [buildAlg2Row.go, show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by rfl, discrepancy_2_q_0_1]
          dsimp only
          by_cases hn2 : n % 2 = 0
          · have hev : Even (n : ℤ) := by rw [Int.even_iff]; omega
            rw [ite_eq_left hn2, ite_eq_left hev, evalMT_zero]
          · have hodd : ¬Even (n : ℤ) := by rw [Int.even_iff]; omega
            rw [ite_eq_right hn2, ite_eq_right hodd, evalMT_single, mtBasisElem_zero_slope,
              pow_zero, one_smul]
        · let p := p' + 2
          have hp2 : 2 ≤ p := by omega
          have ih_p : evalMT A (buildAlg2Row.go A σ prev n p).1 = discrepancy A p n 0 1 :=
            ih_m p (by omega)
          have ih_pm1 : evalMT A (buildAlg2Row.go A σ prev n (p - 1)).1 =
              discrepancy A ((p - 1 : ℕ) : ℤ) n 0 1 :=
            ih_m (p - 1) (by omega)
          have hsnd : (buildAlg2Row.go A σ prev n p).2 =
              (buildAlg2Row.go A σ prev n (p - 1)).1 := by
            rcases p' with _ | p''
            · rfl
            · exact buildAlg2Row_go_snd A σ prev n (p'' + 2) (by omega)
          have hgo : buildAlg2Row.go A σ prev n (p' + 3) =
              let (prev1, prev2) := buildAlg2Row.go A σ prev n p
              if p + 1 < n then (lookupD01FromRows prev (p + 1) n, prev1)
              else if p + 1 = n then (0, prev1)
              else if p + 1 = n + 1 then
                (if n = 1 then Finsupp.single (0, HalfPlane.zero) 1
                 else coordOpp σ (prev 1 (n + 1)), prev1)
              else
                let pZ : ℤ := (p : ℤ)
                let nZ : ℤ := (n : ℤ)
                let term1 := (A ^ (-nZ) : Rˣ).val • coordMulLeft10 A prev prev1
                let term2 := (A ^ (-2 * nZ) : Rˣ).val • prev2
                let term3 := (A ^ (-pZ - nZ) : Rˣ).val • lookupD10FromRows prev pZ (nZ - 1)
                let d10pn := lookupD10FromRows prev pZ nZ
                let term4 := (A ^ (-nZ) : Rˣ).val • coordMulRight01Row A σ prev d10pn
                let term5 := (A ^ (pZ - nZ) : Rˣ).val • lookupExtraPlus1 σ prev p n
                (term1 - term2 + term3 - term4 + term5, prev1) := rfl
          change evalMT A (buildAlg2Row.go A σ prev n (p' + 3)).1 =
            discrepancy A ((p + 1 : ℕ) : ℤ) n 0 1
          rw [hgo]
          dsimp only
          by_cases hlt_n : p + 1 < n
          · rw [ite_eq_left hlt_n]
            dsimp only
            apply evalMT_lookupD01FromRows
            intro _ hc0
            have hnn := Int.emod_nonneg (n : ℤ) (by omega : ((p + 1 : ℕ) : ℤ) ≠ 0)
            have hlt := Int.emod_lt_of_pos (n : ℤ) (by omega : (0 : ℤ) < ((p + 1 : ℕ) : ℤ))
            have heq : ((((n : ℤ) % ((p + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
                (n : ℤ) % ((p + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
            rw [← heq]
            exact hprev _ (by omega) (p + 1)
          · rw [ite_eq_right hlt_n]
            by_cases heq_n : p + 1 = n
            · rw [ite_eq_left heq_n, evalMT_zero, heq_n]
              have htw := tw_discrepancy (R := R) A n 0
              rw [add_zero, discrepancy_p_0_0_1, map_zero] at htw
              exact htw
            · rw [ite_eq_right heq_n]
              by_cases heq_np1 : p + 1 = n + 1
              · rw [ite_eq_left heq_np1]
                by_cases hn1 : n = 1
                · omega
                · dsimp only
                  rw [ite_eq_right hn1, evalMT_coordOpp σ hσA, hprev 1 (by omega) (n + 1),
                    opp_discrepancy σ hσA, heq_np1]
                  congr 1; push_cast; ring
              · rw [ite_eq_right heq_np1]
                dsimp only
                have hp_ge_np1 : n + 1 ≤ p := by omega
                have ht1 : evalMT A (coordMulLeft10 A prev (buildAlg2Row.go A σ prev n p).1) =
                    torusCurve A 1 0 * discrepancy A p n 0 1 := by
                  rw [evalMT_coordMulLeft10, ih_p]
                  intro idx hidx c hc1 hclt
                  have hbd : BoundedMTCoords (p - 2) (n - 1) (buildAlg2Row.go A σ prev n p).1 := by
                    rw [boundedMTCoords_iff_mem_coordSpan A, ih_p]
                    exact discrepancy_mem_coordSpan_0_1 A p n
                  have hq_le : idx.2.q.natAbs ≤ n - 1 := by
                    have := ((boundedMTCoords_def _ _ _).mp hbd idx hidx).2; omega
                  exact hprev c (by omega) idx.2.q.natAbs
                have ht2 : evalMT A (buildAlg2Row.go A σ prev n p).2 =
                    discrepancy A ((p : ℤ) - 1) n 0 1 := by
                  rw [hsnd, ih_pm1]
                  congr 1; omega
                have ht3 : evalMT A (lookupD10FromRows prev (p : ℤ) ((n : ℤ) - 1)) =
                    discrepancy A 1 0 p ((n : ℤ) - 1) := by
                  apply evalMT_lookupD10FromRows
                  intro c _ hclt
                  exact hprev c (by omega) ((n : ℤ) - 1).natAbs
                have hd10pn : evalMT A (lookupD10FromRows prev (p : ℤ) (n : ℤ)) =
                    discrepancy A 1 0 p n := by
                  apply evalMT_lookupD10FromRows
                  intro c _ hclt
                  rw [Int.natAbs_natCast] at hclt ⊢
                  exact hprev c hclt n
                have ht4 : evalMT A
                    (coordMulRight01Row A σ prev (lookupD10FromRows prev (p : ℤ) (n : ℤ))) =
                    discrepancy A 1 0 p n * torusCurve A 0 1 := by
                  rw [evalMT_coordMulRight01Row hσA, hd10pn]
                  intro idx hidx c _ hcle
                  have hbd : BoundedMTCoords (p - 1) (n - 2)
                      (lookupD10FromRows prev (p : ℤ) (n : ℤ)) := by
                    rw [boundedMTCoords_iff_mem_coordSpan A, hd10pn, discrepancy_1_0_p_q_eq_rev,
                      rev_def]
                    have hcs := discrepancy_mem_coordSpan_int (R := R) A n p 1
                    have hrev := revEquiv_mem_coordSpan A hcs
                    exact coordSpan_mono A (by simp) (by simp) hrev
                  have hq_le : idx.2.q.natAbs ≤ n - 2 := by
                    have := ((boundedMTCoords_def _ _ _).mp hbd idx hidx).2; omega
                  exact hprev c (by omega) idx.2.p.natAbs
                have ht5 : evalMT A (lookupExtraPlus1 σ prev p n) =
                    discrepancy A 1 0 p ((n : ℤ) + 1) := by
                  simpa [Nat.cast_add, Nat.cast_one] using
                    evalMT_lookupExtraPlus1 hσA hn_pos (fun c _ hclt ↦ hprev c hclt (n + 1))
                simp only [evalMT_add, evalMT_sub, evalMT_smul, ht1, ht2, ht3, ht4, ht5]
                have hrec := discrepancy_one_recursion (R := R) A p n
                rw [show ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 by push_cast; ring, hrec]
                simp [Units.smul_def]

/-- Proposition `\label{Dpq01}` (L962): Algorithm 2 computes $D\binom{p\ 0}{q\ 1}$ in
$\mathcal{M}_T$-basis coordinates for all $p, q \in \mathbb{N}$. -/
theorem alg2Discrepancy_correct {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q : ℕ) :
    evalMT A (alg2Discrepancy A σ p q) = discrepancy A p q 0 1 := by
  rw [alg2Discrepancy]
  by_cases h0 : q = 0 ∨ p ≤ 1
  · rw [ite_eq_left h0, evalMT_zero]
    rcases h0 with rfl | hp1
    · rw [Nat.cast_zero, discrepancy_p_0_0_1]
    · rcases p with _ | _ | p
      · exact (discrepancy_zero_left A q 1).symm
      · exact (discrepancy_one_left A q 1).symm
      · omega
  · rw [ite_eq_right h0]
    by_cases hhalf : q ≤ p / 2
    · rw [ite_eq_left hhalf]
      exact evalMT_alg2Table hσA q p
    · rw [ite_eq_right hhalf]
      exact evalMT_lookupD01Half hσA (fun c _ _ ↦ evalMT_alg2Table hσA c p)

/-- Tight coordinate support bound for Algorithm 2: for all $p, q \in \mathbb{N}$,
`BoundedMTCoords (p - 2) (q - 1) (alg2Discrepancy A σ p q)` holds. -/
theorem boundedMTCoords_alg2Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q : ℕ) :
    BoundedMTCoords (p - 2) (q - 1) (alg2Discrepancy A σ p q) := by
  rw [boundedMTCoords_iff_mem_coordSpan A, alg2Discrepancy_correct hσA]
  exact discrepancy_mem_coordSpan_0_1 A p q

/-! ### 3. Algorithm 3 (`\label{subroutine:bigs}`) and Algorithm 1 (`\label{mainalgorithm}`) -/

/-- Iterative loop for Algorithm 3 (`\label{subroutine:bigs}`) computing
$(D(p, q; 0, s), D(p, q; 0, s - 1))$ from the half-range Algorithm 2 table `row`. -/
noncomputable def alg3Loop (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → MTCoords R)
    (p q : ℕ) : ℕ → MTCoords R × MTCoords R
  | 0 => (0, 0)
  | 1 => (lookupD01Half σ row p q, 0)
  | k + 2 =>
    let (prev1, prev2) := alg3Loop A σ row p q (k + 1)
    let k1 : ℤ := ((k + 1 : ℕ) : ℤ)
    let pZ : ℤ := (p : ℤ)
    let qZ : ℤ := (q : ℤ)
    let term1 := coordMulRight01Half A σ row prev1
    let term3 := (A ^ (pZ * k1) : Rˣ).val • lookupD01Half σ row p (qZ + k1)
    let term4 := (A ^ (-(pZ * k1)) : Rˣ).val • lookupD01Half σ row p (qZ - k1)
    (term1 - prev2 + term3 + term4, prev1)

/-- Algorithm 3 (`\label{subroutine:bigs}`): computes the $\mathcal{M}_T$-coordinates of
$D\binom{p\ 0}{q\ s}$ for all $p, q, s \in \mathbb{N}$. -/
noncomputable def alg3Discrepancy (A : Rˣ) (σ : R →+* R) (p q s : ℕ) : MTCoords R :=
  if s = 0 ∨ p ≤ 1 then 0
  else if s = 1 then alg2Discrepancy A σ p q
  else
    let row (c m : ℕ) : MTCoords R := if c ≤ p / 2 then alg2Table A σ c m else 0
    (alg3Loop A σ row p q s).1

private lemma alg3Loop_snd (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → MTCoords R)
    (p q s : ℕ) :
    (alg3Loop A σ row p q (s + 1)).2 = (alg3Loop A σ row p q s).1 := by
  rcases s with _ | k <;> rfl

/-- Correctness of Algorithm 3 (`\label{subroutine:bigs}`): computes $D\binom{p\ 0}{q\ s}$ in
$\mathcal{M}_T$-basis coordinates for all $p, q, s \in \mathbb{N}$. -/
theorem alg3Discrepancy_correct {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q s : ℕ) :
    evalMT A (alg3Discrepancy A σ p q s) = discrepancy A p q 0 s := by
  rw [alg3Discrepancy]
  by_cases h0 : s = 0 ∨ p ≤ 1
  · rw [ite_eq_left h0, evalMT_zero]
    rcases h0 with rfl | hp1
    · exact (discrepancy_eq_zero_of_det_le_one A (by simp)).symm
    · rcases p with _ | _ | p
      · exact (discrepancy_zero_left A q s).symm
      · exact (discrepancy_one_left A q s).symm
      · omega
  · rw [ite_eq_right h0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1, hs1, Nat.cast_one]
      exact alg2Discrepancy_correct hσA p q
    · rw [ite_eq_right hs1]
      dsimp only
      set row : ℕ → ℕ → MTCoords R := fun c m ↦ if c ≤ p / 2 then alg2Table A σ c m else 0
      have hrow : ∀ m ≤ p, ∀ c : ℕ, 1 ≤ c → c ≤ m / 2 →
          evalMT A (row c m) = discrepancy A m c 0 1 := by
        intro m hm c _ hcm
        have hcp : c ≤ p / 2 := by omega
        dsimp only [row]
        rw [ite_eq_left hcp]
        exact evalMT_alg2Table hσA c m
      have hloop : ∀ k : ℕ,
          evalMT A (alg3Loop A σ row p q k).1 = discrepancy A p q 0 k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          rcases k with _ | _ | k'
          · rw [alg3Loop, evalMT_zero, Nat.cast_zero]
            exact (discrepancy_eq_zero_of_det_le_one A (by simp)).symm
          · rw [alg3Loop, Nat.cast_one]
            exact evalMT_lookupD01Half hσA (hrow p le_rfl)
          · have ih1 := ih (k' + 1) (by omega)
            have ih0 := ih k' (by omega)
            have hsnd : (alg3Loop A σ row p q (k' + 1)).2 = (alg3Loop A σ row p q k').1 :=
              alg3Loop_snd A σ row p q k'
            change evalMT A (alg3Loop A σ row p q (k' + 2)).1 = discrepancy A p q 0 (k' + 2 : ℕ)
            simp only [alg3Loop]
            have ht1 : evalMT A (coordMulRight01Half A σ row (alg3Loop A σ row p q (k' + 1)).1) =
                discrepancy A p q 0 (k' + 1 : ℕ) * torusCurve A 0 1 := by
              rw [evalMT_coordMulRight01Half hσA, ih1]
              intro idx hidx c hc1 hcle
              have hbd : BoundedMTCoords (p - 2) (q + (k' + 1) - 1)
                  (alg3Loop A σ row p q (k' + 1)).1 := by
                rw [boundedMTCoords_iff_mem_coordSpan A, ih1]
                exact discrepancy_mem_coordSpan_0_s A p q (k' + 1)
              have ha_le : idx.2.p.natAbs ≤ p := by
                have := ((boundedMTCoords_def _ _ _).mp hbd idx hidx).1; omega
              exact hrow idx.2.p.natAbs ha_le c hc1 hcle
            have ht2 : evalMT A (alg3Loop A σ row p q (k' + 1)).2 =
                discrepancy A p q 0 (((k' + 1 : ℕ) : ℤ) - 1) := by
              rw [hsnd, ih0]
              congr 1; omega
            have ht3 : evalMT A (lookupD01Half σ row p ((q : ℤ) + ((k' + 1 : ℕ) : ℤ))) =
                discrepancy A p ((q : ℤ) + ((k' + 1 : ℕ) : ℤ)) 0 1 :=
              evalMT_lookupD01Half hσA (hrow p le_rfl)
            have ht4 : evalMT A (lookupD01Half σ row p ((q : ℤ) - ((k' + 1 : ℕ) : ℤ))) =
                discrepancy A p ((q : ℤ) - ((k' + 1 : ℕ) : ℤ)) 0 1 :=
              evalMT_lookupD01Half hσA (hrow p le_rfl)
            simp only [evalMT_add, evalMT_sub, evalMT_smul, ht1, ht2, ht3, ht4]
            have hrec := discrepancy_s_recursion (R := R) A p q ((k' + 1 : ℕ) : ℤ)
            rw [show ((k' + 2 : ℕ) : ℤ) = ((k' + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hrec]
            simp [Units.smul_def]
      exact hloop s

/-- Tight coordinate support bound for Algorithm 3: for all $p, q, s \in \mathbb{N}$,
`BoundedMTCoords (p - 2) (q + s - 1) (alg3Discrepancy A σ p q s)` holds. -/
theorem boundedMTCoords_alg3Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q s : ℕ) :
    BoundedMTCoords (p - 2) (q + s - 1) (alg3Discrepancy A σ p q s) := by
  rw [boundedMTCoords_iff_mem_coordSpan A, alg3Discrepancy_correct hσA]
  exact discrepancy_mem_coordSpan_0_s A p q s

/-- Algorithm 1 (`\label{mainalgorithm}`): computes the $\mathcal{M}_T$-coordinates of
$D\binom{p\ r}{q\ s}$ for arbitrary $p, q, r, s \in \mathbb{Z}$, repairing the `q₁ = 0` branch so
it returns `0` only when `s₁ ≤ 1` and applying `coordSL2 γ⁻¹` at the end. -/
noncomputable def alg1Discrepancy (A : Rˣ) (σ : R →+* R) (p q r s : ℤ) : MTCoords R :=
  if (p * s - r * q).natAbs ≤ 1 then 0
  else
    let γ := preprocessSL2 p q r s
    let p₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let s₁ : ℕ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    if q₁ = 0 ∧ s₁ ≤ 1 then 0
    else
      let q₂ : ℕ := min q₁ (p₁ - q₁)
      let c₂ : MTCoords R :=
        if s₁ = 1 then alg2Discrepancy A σ p₁ q₂
        else alg3Discrepancy A σ p₁ q₂ s₁
      let c₁ : MTCoords R := if q₂ = q₁ then c₂ else coordOpp σ c₂
      coordSL2 γ⁻¹ c₁

/-- Proposition L1046: Algorithm 1 computes $D\binom{p\ r}{q\ s}$ in $\mathcal{M}_T$-basis
coordinates for all $p, q, r, s \in \mathbb{Z}$. -/
theorem alg1Discrepancy_correct {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q r s : ℤ) :
    evalMT A (alg1Discrepancy A σ p q r s) = discrepancy A p q r s := by
  rw [alg1Discrepancy]
  by_cases hdet : (p * s - r * q).natAbs ≤ 1
  · rw [ite_eq_left hdet, evalMT_zero]
    exact (discrepancy_eq_zero_of_det_le_one A hdet).symm
  · rw [ite_eq_right hdet]
    have hspec := preprocessSL2_spec (R := R) A p q r s
    dsimp only at hspec ⊢
    rcases hspec with ⟨hr₁, hp₁_nn, hq₁_range, hdet_prod, hsl2⟩
    set γ := preprocessSL2 p q r s
    set p₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    set q₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    set s₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    set p₁ : ℕ := p₁Z.natAbs
    set q₁ : ℕ := q₁Z.natAbs
    set s₁ : ℕ := s₁Z.natAbs
    have hp₁_pos : 0 < p₁ := by
      by_contra h0
      have hp0 : p₁ = 0 := by omega
      rw [hp0, zero_mul] at hdet_prod
      omega
    have hs₁_pos : 0 < s₁ := by
      by_contra h0
      have hs0 : s₁ = 0 := by omega
      rw [hs0, mul_zero] at hdet_prod
      omega
    have hp₁Z_pos : 0 < p₁Z := by omega
    obtain ⟨hq₁Z_nn, hq₁Z_lt⟩ := hq₁_range hp₁Z_pos
    have hp₁_cast : (p₁ : ℤ) = p₁Z := Int.natAbs_of_nonneg hp₁_nn
    have hq₁_cast : (q₁ : ℤ) = q₁Z := Int.natAbs_of_nonneg hq₁Z_nn
    have hq₁_lt : q₁ < p₁ := by omega
    have hpull : ∀ u : PuncturedTorusSkein R A,
        sl2Act A γ (discrepancy A p q r s) = u → sl2Act A γ⁻¹ u = discrepancy A p q r s := by
      intro u hu
      rw [← hu, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
    by_cases hq0s1 : q₁ = 0 ∧ s₁ ≤ 1
    · rw [ite_eq_left hq0s1, evalMT_zero]
      have hs1_eq : s₁ = 1 := by omega
      have hzero : discrepancy (R := R) A p₁Z q₁Z 0 (s₁ : ℤ) = 0 := by
        rw [← hq₁_cast, hq0s1.1, Nat.cast_zero, hs1_eq, Nat.cast_one, discrepancy_p_0_0_1]
      have h0 := hpull 0 (hsl2.trans hzero)
      rw [map_zero] at h0
      exact h0
    · rw [ite_eq_right hq0s1, evalMT_coordSL2]
      set q₂ : ℕ := min q₁ (p₁ - q₁)
      set c₂ : MTCoords R :=
        if s₁ = 1 then alg2Discrepancy A σ p₁ q₂ else alg3Discrepancy A σ p₁ q₂ s₁
      have hc₂ : evalMT A c₂ = discrepancy A p₁ q₂ 0 s₁ := by
        dsimp only [c₂]
        by_cases hs1 : s₁ = 1
        · rw [ite_eq_left hs1, hs1, Nat.cast_one]
          exact alg2Discrepancy_correct hσA p₁ q₂
        · rw [ite_eq_right hs1]
          exact alg3Discrepancy_correct hσA p₁ q₂ s₁
      have hc₁ : evalMT A (if q₂ = q₁ then c₂ else coordOpp σ c₂) =
          discrepancy A p₁Z q₁Z 0 (s₁ : ℤ) := by
        by_cases hqq : q₂ = q₁
        · rw [ite_eq_left hqq, hc₂, hqq, hp₁_cast, hq₁_cast]
        · rw [ite_eq_right hqq, evalMT_coordOpp σ hσA, hc₂, opp_discrepancy_s σ hσA]
          have hq₂_eq : q₂ = p₁ - q₁ := by
            dsimp only [q₂]
            omega
          rw [hq₂_eq, hp₁_cast]
          have hsub : p₁Z - ((p₁ - q₁ : ℕ) : ℤ) = q₁Z := by omega
          rw [hsub]
      rw [hc₁]
      exact hpull _ hsl2

/-! ### 4. Formal Counterexamples for Section 5 Source Discrepancies -/

/-- Helper computing $D\binom{2\ 0}{0\ 2} = (A^2 + A^{-2}) \cdot 1$ over any commutative ring. -/
theorem discrepancy_2_0_0_2 (A : Rˣ) :
    discrepancy (R := R) A 2 0 0 2 =
      ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 := by
  have hrec := discrepancy_s_recursion (R := R) A 2 0 1
  have h2001 : discrepancy (R := R) A 2 0 0 1 = 0 := discrepancy_2_0_0_1 A
  have h2000 : discrepancy (R := R) A 2 0 0 ((1 : ℤ) - 1) = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by simp)
  have h2101 : discrepancy (R := R) A 2 (0 + 1) 0 1 = 1 := by
    simpa using discrepancy_2_1_0_1 A
  have h2m101 : discrepancy (R := R) A 2 (0 - 1) 0 1 = 1 := by
    have h := discrepancy_2_q_0_1 A (-1)
    have hodd : ¬Even (-1 : ℤ) := by rw [Int.even_iff]; omega
    rw [ite_eq_right hodd] at h
    simpa using h
  rw [show (1 : ℤ) + 1 = 2 by ring, h2001, zero_mul, h2000, sub_zero, zero_add, h2101, h2m101,
    show (2 : ℤ) * 1 = 2 by ring, Units.smul_def, Units.smul_def, ← add_smul] at hrec
  exact hrec

/-- **Erratum counterexample (Algorithm 1 Step 2 bullet 1, L857)**:
Algorithm 1 line 857 states "If $q_1 = 0$, Return $0$" without restricting to $s_1 = 1$.
For $(p, q, r, s) = (2, 0, 0, 2)$, we have $|p s - r q| = 4 \ge 2$, $p_1 = 2$, $q_1 = 0$,
$s_1 = 2$, yet $D(2, 0; 0, 2) = (A^2 + A^{-2}) \cdot 1 \neq 0$ over `LaurentPolynomial ℤ`. -/
theorem alg1_q1_zero_s1_ge_two_erratum :
    let A := LaurentPolynomial.genericUnit ℤ
    discrepancy A 2 0 0 2 =
      ((A ^ (2 : ℤ) : (LaurentPolynomial ℤ)ˣ).val +
       (A ^ (-2 : ℤ) : (LaurentPolynomial ℤ)ˣ).val) • 1 ∧
    discrepancy A 2 0 0 2 ≠ 0 := by
  intro A
  refine ⟨discrepancy_2_0_0_2 A, ?_⟩
  rw [discrepancy_2_0_0_2 A]
  intro hzero
  have h1 : (1 : PuncturedTorusSkein (LaurentPolynomial ℤ) A) =
      mtBasis A (0, HalfPlane.zero) := by
    rw [mtBasis_apply, mtBasisElem_zero_slope, pow_zero]
  rw [h1] at hzero
  have hrepr := congr_arg (fun u ↦ (mtBasis A).repr u (0, HalfPlane.zero)) hzero
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, map_zero, Finsupp.zero_apply] at hrepr
  rw [LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.genericUnit_zpow_val] at hrepr
  have hc := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff 2) hrepr
  simp [AddMonoidAlgebra.coeff_add] at hc

/-- Helper computing $D\binom{3\ 0}{1\ 1} = A^{-1} \binom{1}{0}_T$ over any commutative ring. -/
theorem discrepancy_3_1_0_1 (A : Rˣ) :
    discrepancy (R := R) A 3 1 0 1 = (↑A⁻¹ : R) • torusCurve A 1 0 := by
  have hrec := discrepancy_one_recursion (R := R) A 2 1
  have h2101 : discrepancy (R := R) A 2 1 0 1 = 1 := discrepancy_2_1_0_1 A
  have h1101 : discrepancy (R := R) A ((2 : ℤ) - 1) 1 0 1 = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by omega)
  have h1020 : discrepancy (R := R) A 1 0 2 ((1 : ℤ) - 1) = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by omega)
  have h1021 : discrepancy (R := R) A 1 0 2 1 = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by omega)
  have h1022 : discrepancy (R := R) A 1 0 2 ((1 : ℤ) + 1) = 0 := by
    rw [show (1 : ℤ) + 1 = 2 by ring, discrepancy_1_0_p_q_eq_rev, discrepancy_2_q_0_1]
    have hev : Even (2 : ℤ) := ⟨1, rfl⟩
    rw [ite_eq_left hev, map_zero]
  rw [show (2 : ℤ) + 1 = 3 by ring, h2101, mul_one, h1101, smul_zero, sub_zero,
    h1020, smul_zero, add_zero, h1021, zero_mul, smul_zero, sub_zero,
    h1022, smul_zero, add_zero, zpow_neg_one, Units.smul_def] at hrec
  exact hrec

/-- Helper computing $D\binom{3\ 0}{2\ 1} = A \binom{1}{1}_T$ over any commutative ring equipped
with a conjugation $\sigma(A) = A^{-1}$. -/
theorem discrepancy_3_2_0_1_of_involution {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R)) :
    discrepancy (R := R) A 3 2 0 1 = A.val • torusCurve A 1 1 := by
  have hopp := opp_discrepancy σ hσA 3 1
  rw [show (3 : ℤ) - 1 = 2 by ring, discrepancy_3_1_0_1, opp_def, oppHom_smul,
    oppHom_torusCurve, show (1 : ℤ) - 0 = 1 by ring] at hopp
  have hσ_inv : σ (↑A⁻¹ : R) = A.val := by
    have h := map_zpow_of_map_unit hσA (-1)
    simpa using h
  rw [hσ_inv] at hopp
  exact hopp.symm

/-- **Erratum counterexample (Remark L1025)**:
Remark L1025 writes $0 \le b \le q - 2$ instead of $|b| \le q - 1$ for the $\mathcal{M}_T$-support
of $D\binom{p\ 0}{q\ 1}$ ($p \ge 2, q \ge 1$). For $(p, q) = (3, 2)$, $D\binom{3\ 0}{2\ 1} =
A \binom{1}{1}_T$ has nonzero coordinate at $(0, (1, 1))$ with $b = 1 > 2 - 2 = 0$. -/
theorem remark_L1025_bound_counterexample :
    let A := LaurentPolynomial.genericUnit ℤ
    let s11 : HalfPlane := ⟨1, 1, (isHalfPlane_iff 1 1).mpr (Or.inl (by omega))⟩
    (mtBasis A).repr (discrepancy A 3 2 0 1) (0, s11) ≠ 0 ∧ ¬(s11.q ≤ (2 : ℤ) - 2) := by
  intro A s11
  refine ⟨?_, by change ¬((1 : ℤ) ≤ 2 - 2); omega⟩
  have hs_ne : s11 ≠ HalfPlane.zero := by
    intro h; have := congr_arg HalfPlane.p h; simp [s11] at this
  have h11 : torusCurve A 1 1 = mtBasis A (0, s11) := by
    rw [mtBasis_apply, mtBasisElem_of_ne_zero A 0 hs_ne, pow_zero, one_mul]
  rw [discrepancy_3_2_0_1_of_involution laurentConj_genericUnit, h11, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    LaurentPolynomial.genericUnit_val]
  intro hzero
  have hc := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff 1) hzero
  simp at hc

/-- **Erratum counterexample (Proof of Proposition L1046, L1066)**:
Line 1066 writes the $\mathcal{M}_T$-expansion of $D\binom{p\ 0}{q\ s}$ over
$0 \le n \le q + s - 1$, omitting negative second slope coordinates ($|n| \le q + s - 1$).
For $(p, q, s) = (3, 1, 2)$, $D\binom{3\ 0}{1\ 2}$ has nonzero coordinate at $(0, (1, -1))$
(coefficient $A^{-2}$) with $n = -1 < 0$. -/
theorem proof_L1066_negative_slope_counterexample :
    let A := LaurentPolynomial.genericUnit ℤ
    let s1m1 : HalfPlane := ⟨1, -1, (isHalfPlane_iff 1 (-1)).mpr (Or.inl (by omega))⟩
    (mtBasis A).repr (discrepancy A 3 1 0 2) (0, s1m1) ≠ 0 ∧ ¬(0 ≤ s1m1.q) := by
  intro A s1m1
  refine ⟨?_, by change ¬(0 ≤ (-1 : ℤ)); omega⟩
  have hrec := discrepancy_s_recursion A 3 1 1
  have h3100 : discrepancy A 3 1 0 ((1 : ℤ) - 1) = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by simp)
  have h3001 : discrepancy A 3 (1 - 1) 0 1 = 0 := by
    simpa using discrepancy_p_0_0_1 A 3
  have hmul10 : torusCurve A 1 0 * torusCurve A 0 1 =
      A.val • torusCurve A 1 1 + (↑A⁻¹ : LaurentPolynomial ℤ) • torusCurve A 1 (-1) := by
    have h := torusCurve_mul_det_one A (p := 1) (q := 0) (r := 0) (s := 1) (by decide)
    norm_num at h
    simpa [Units.smul_def] using h
  rw [show (1 : ℤ) + 1 = 2 by ring, h3100, sub_zero, h3001, smul_zero, add_zero,
    discrepancy_3_2_0_1_of_involution laurentConj_genericUnit, discrepancy_3_1_0_1, smul_mul_assoc,
    hmul10, smul_add, smul_smul, Units.inv_mul, one_smul, smul_smul, Units.smul_def,
    smul_smul] at hrec
  let s11 : HalfPlane := ⟨1, 1, (isHalfPlane_iff 1 1).mpr (Or.inl (by omega))⟩
  have hs11_ne : s11 ≠ HalfPlane.zero := by
    intro h; have := congr_arg HalfPlane.p h; simp [s11] at this
  have hs1m1_ne : s1m1 ≠ HalfPlane.zero := by
    intro h; have := congr_arg HalfPlane.p h; simp [s1m1] at this
  have hne_pair : (0, s11) ≠ (0, s1m1) := by
    intro h
    have hq := congr_arg (fun t : ℕ × HalfPlane ↦ t.2.q) h
    dsimp [s11, s1m1] at hq
    omega
  have hc11 : torusCurve A 1 1 = mtBasis A (0, s11) := by
    rw [mtBasis_apply, mtBasisElem_of_ne_zero A 0 hs11_ne, pow_zero, one_mul]
  have hc1m1 : torusCurve A 1 (-1) = mtBasis A (0, s1m1) := by
    rw [mtBasis_apply, mtBasisElem_of_ne_zero A 0 hs1m1_ne, pow_zero, one_mul]
  rw [hrec, hc11, hc1m1, map_add, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.single_eq_of_ne hne_pair.symm, Finsupp.single_eq_same,
    smul_zero, zero_add, add_zero, smul_eq_mul, mul_one, LaurentPolynomial.genericUnit_inv,
    ← LaurentPolynomial.T_add]
  intro hzero
  have hc := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff (-2)) hzero
  simp at hc

end Papers.arxiv_2405_20159
