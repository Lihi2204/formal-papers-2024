module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_13053.ScalingParamMat

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Forward-Invariant Semialgebraic Power-Law Cones

This module proves the core geometric power-law cone theorem
`exists_forward_invariant_cone_avoiding` used in the unconditional separating-invariant
construction for **Proposition 14(3)** (`thm:last-sec-invariants`) and **Proposition 15**
(`thm:rsp-inv`) of Karimov (`arXiv:2410.13053`).

Given any positive vector `ρ : Fin m → ℝ` and any quantifier-free `langOR` formula `ψ` on
`Fin (m + 1)` such that `ψ(ρ^n, n)` is eventually false, we construct a parameter-free `langOR`
formula `φW` defining a forward-invariant set `W` under `(y, s) ↦ (ρ * y, s + 1)` that contains
`(ρ^n, n)` for all sufficiently large `n` and is completely disjoint from `{ (y, s) | ψ(y, s) }`.

## Main results

* `Papers.arxiv_2410_13053.exists_forward_invariant_cone_avoiding`: forward-invariant power-law
  cone on the multiplicative-relation variety of `ρ` avoiding an eventually-false QF formula.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial

public section

/-! ### Power-law cone constant-sign theorem for quantifier-free `langOR` formulas -/

/-- Integer-coefficient monomial list representing a polynomial in `(y_0, …, y_{m-1}, s)`. -/
private abbrev ConePoly (m : ℕ) := List (ℤ × ℕ × (Fin m → ℕ))

/-- Evaluation of a `ConePoly` at `(y, s)`. -/
private def evalConePoly {m : ℕ} (L : ConePoly m) (y : Fin m → ℝ) (s : ℝ) : ℝ :=
  (L.map fun t ↦ (t.1 : ℝ) * s ^ t.2.1 * ∏ j : Fin m, y j ^ t.2.2 j).sum

private theorem evalConePoly_append {m : ℕ} (L₁ L₂ : ConePoly m) (y : Fin m → ℝ) (s : ℝ) :
    evalConePoly (L₁ ++ L₂) y s = evalConePoly L₁ y s + evalConePoly L₂ y s := by
  simp [evalConePoly]

private def negConePoly {m : ℕ} (L : ConePoly m) : ConePoly m :=
  L.map fun t ↦ (-t.1, t.2.1, t.2.2)

private theorem evalConePoly_neg {m : ℕ} (L : ConePoly m) (y : Fin m → ℝ) (s : ℝ) :
    evalConePoly (negConePoly L) y s = -evalConePoly L y s := by
  induction L with
  | nil => simp [evalConePoly, negConePoly]
  | cons t rest ih =>
    simp only [evalConePoly, negConePoly, List.map_cons, List.sum_cons, Int.cast_neg] at ih ⊢
    linarith

private def mulConePoly {m : ℕ} (L₁ L₂ : ConePoly m) : ConePoly m :=
  L₁.flatMap fun t₁ ↦ L₂.map fun t₂ ↦
    (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, fun j ↦ t₁.2.2 j + t₂.2.2 j)

private theorem evalConePoly_mul {m : ℕ} (L₁ L₂ : ConePoly m) (y : Fin m → ℝ) (s : ℝ) :
    evalConePoly (mulConePoly L₁ L₂) y s = evalConePoly L₁ y s * evalConePoly L₂ y s := by
  induction L₁ with
  | nil => simp [evalConePoly, mulConePoly]
  | cons t₁ rest ih =>
    have hmap : ∀ L : ConePoly m,
        evalConePoly (L.map fun t₂ ↦ (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, fun j ↦ t₁.2.2 j + t₂.2.2 j))
          y s =
        ((t₁.1 : ℝ) * s ^ t₁.2.1 * ∏ j : Fin m, y j ^ t₁.2.2 j) * evalConePoly L y s := by
      intro L
      induction L with
      | nil => simp [evalConePoly]
      | cons t₂ r₂ ih₂ =>
        simp only [evalConePoly, List.map_cons, List.sum_cons, Int.cast_mul, pow_add,
          Finset.prod_mul_distrib] at ih₂ ⊢
        linarith
    simp only [mulConePoly, List.flatMap_cons, evalConePoly_append, hmap]
    simp only [evalConePoly, List.map_cons, List.sum_cons, mulConePoly] at ih ⊢
    rw [ih]
    ring

/-- Structural expansion of any `langOR.Term (Fin (m + 1) ⊕ Fin 0)` into a `ConePoly m` where
variables `0..m-1` are `y` and variable `m` is `s`. -/
private def termToConePoly {m : ℕ} : langOR.Term (Fin (m + 1) ⊕ Fin 0) → ConePoly m
  | Term.var (Sum.inl i) =>
    if i.val < m then [(1, 0, fun j ↦ if j.val = i.val then 1 else 0)]
    else [(1, 1, fun _ ↦ 0)]
  | Term.var (Sum.inr j) => Fin.elim0 j
  | Term.func f ts =>
    match f with
    | Sum.inl rf =>
      match rf with
      | FirstOrder.ringFunc.zero => []
      | FirstOrder.ringFunc.one => [(1, 0, fun _ ↦ 0)]
      | FirstOrder.ringFunc.neg => negConePoly (termToConePoly (ts 0))
      | FirstOrder.ringFunc.add => termToConePoly (ts 0) ++ termToConePoly (ts 1)
      | FirstOrder.ringFunc.mul => mulConePoly (termToConePoly (ts 0)) (termToConePoly (ts 1))
    | Sum.inr f1 => Empty.elim f1

private theorem evalConePoly_termToConePoly {m : ℕ} (t : langOR.Term (Fin (m + 1) ⊕ Fin 0))
    (y : Fin m → ℝ) (s : ℝ) :
    evalConePoly (termToConePoly t) y s = RealizeTermOR t (Sum.elim (Fin.snoc y s) default) := by
  induction t with
  | var v =>
    rcases v with i | j
    · simp only [termToConePoly, realizeTermOR_var, Sum.elim_inl]
      split_ifs with h
      · simp only [evalConePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Int.cast_one, pow_zero, mul_one, add_zero]
        have hprod : (∏ j : Fin m, y j ^ (if j.val = i.val then 1 else 0)) = y ⟨i.val, h⟩ := by
          rw [Finset.prod_eq_single ⟨i.val, h⟩]
          · simp
          · intro b _ hb
            have : b.val ≠ i.val := fun h' ↦ hb (Fin.ext h')
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hprod, one_mul]
        have hi : i = Fin.castSucc ⟨i.val, h⟩ := rfl
        conv_rhs => rw [hi]
        exact (Fin.snoc_castSucc (α := fun _ ↦ ℝ) s y ⟨i.val, h⟩).symm
      · simp only [evalConePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Int.cast_one, pow_one, one_mul, pow_zero, Finset.prod_const_one, mul_one, add_zero]
        have hi : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [hi, Fin.snoc_last]
    · exact Fin.elim0 j
  | func f ts ih =>
    rcases f with rf | f1
    · cases rf with
      | zero =>
        simp only [termToConePoly, evalConePoly, List.map_nil, List.sum_nil]
        exact (realizeTermOR_zero _ ts).symm
      | one =>
        simp only [termToConePoly, evalConePoly, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Int.cast_one, pow_zero, mul_one, Finset.prod_const_one, add_zero]
        exact (realizeTermOR_one _ ts).symm
      | neg =>
        simp only [termToConePoly, evalConePoly_neg, ih 0]
        exact (realizeTermOR_neg _ ts).symm
      | add =>
        simp only [termToConePoly, evalConePoly_append, ih 0, ih 1]
        exact (realizeTermOR_add _ ts).symm
      | mul =>
        simp only [termToConePoly, evalConePoly_mul, ih 0, ih 1]
        exact (realizeTermOR_mul _ ts).symm
    · exact Empty.elim f1

/-- Collect all atomic difference polynomials occurring in a quantifier-free `langOR` formula. -/
private def formulaAtoms {m : ℕ} : langOR.Formula (Fin (m + 1)) → List (ConePoly m)
  | BoundedFormula.falsum => []
  | BoundedFormula.equal t₁ t₂ => [termToConePoly (orSub t₁ t₂)]
  | BoundedFormula.rel r ts =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le => [termToConePoly (orSub (ts 1) (ts 0))]
  | BoundedFormula.imp φ ψ => formulaAtoms φ ++ formulaAtoms ψ
  | BoundedFormula.all _ => []

/-- If every atomic polynomial of a QF formula `ψ` has the same sign (`= 0`, `> 0`, `< 0`) at
`(y₁, s₁)` and `(y₂, s₂)`, then `RealizeOR ψ (Fin.snoc y₁ s₁) ↔ RealizeOR ψ (Fin.snoc y₂ s₂)`. -/
private theorem realizeOR_iff_of_same_atom_signs {m : ℕ} :
    ∀ {ψ : langOR.Formula (Fin (m + 1))}, ψ.IsQF →
    ∀ {y₁ y₂ : Fin m → ℝ} {s₁ s₂ : ℝ},
    (∀ P ∈ formulaAtoms ψ,
      (evalConePoly P y₁ s₁ = 0 ↔ evalConePoly P y₂ s₂ = 0) ∧
      (0 ≤ evalConePoly P y₁ s₁ ↔ 0 ≤ evalConePoly P y₂ s₂)) →
    (RealizeOR ψ (Fin.snoc y₁ s₁) ↔ RealizeOR ψ (Fin.snoc y₂ s₂))
  | BoundedFormula.falsum, _, _, _, _, _, _ => by
    simp [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_falsum]
  | BoundedFormula.equal t₁ t₂, _, _, _, _, _, hsgn => by
    have h := (hsgn (termToConePoly (orSub t₁ t₂)) (by simp [formulaAtoms])).1
    rw [evalConePoly_termToConePoly, evalConePoly_termToConePoly, realizeTermOR_orSub,
      realizeTermOR_orSub, sub_eq_zero, sub_eq_zero] at h
    simpa [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_equal] using h
  | BoundedFormula.rel r ts, _, _, _, _, _, hsgn => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le =>
        have h := (hsgn (termToConePoly (orSub (ts 1) (ts 0))) (by simp [formulaAtoms])).2
        rw [evalConePoly_termToConePoly, evalConePoly_termToConePoly, realizeTermOR_orSub,
          realizeTermOR_orSub, sub_nonneg, sub_nonneg] at h
        simpa [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_rel_le] using h
  | BoundedFormula.imp φ₁ φ₂, hψ, _, _, _, _, hsgn => by
    cases hψ with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ =>
      have hiff₁ := realizeOR_iff_of_same_atom_signs h₁ fun P hP ↦
        hsgn P (by simp [formulaAtoms, hP])
      have hiff₂ := realizeOR_iff_of_same_atom_signs h₂ fun P hP ↦
        hsgn P (by simp [formulaAtoms, hP])
      simp only [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp] at hiff₁ hiff₂ ⊢
      exact imp_congr hiff₁ hiff₂
  | BoundedFormula.all _, hψ, _, _, _, _, _ => by
    cases hψ with
    | of_isAtomic ha => cases ha

/-- Elementary binomial dominance: for `λ > 1` and any `K : ℕ`, `∃ N, ∀ n ≥ N, (n : ℝ) ^ K ≤ λ ^ n`.
-/
private theorem exists_pow_le_exp_of_one_lt {lam : ℝ} (hlam : 1 < lam) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ K ≤ lam ^ n := by
  let δ : ℝ := lam - 1
  have hδ : 0 < δ := sub_pos.mpr hlam
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 ^ (K + 1) * Nat.factorial (K + 1) : ℝ) / δ ^ (K + 1))
  refine ⟨max (2 * (K + 1)) M, fun n hn ↦ ?_⟩
  have hn1 : 2 * (K + 1) ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hchoose_le : (n : ℝ) ^ (K + 1) ≤
      (2 ^ (K + 1) * Nat.factorial (K + 1) : ℝ) * (Nat.choose n (K + 1) : ℝ) := by
    have hdesc : ∀ r : ℕ, r ≤ K + 1 → n ^ r ≤ 2 ^ r * Nat.descFactorial n r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_succ, Nat.descFactorial_succ]
        have hnr : n ≤ 2 * (n - r) := by omega
        calc n ^ r * n ≤ (2 ^ r * Nat.descFactorial n r) * (2 * (n - r)) :=
              Nat.mul_le_mul (ih (by omega)) hnr
          _ = 2 ^ r * 2 * ((n - r) * Nat.descFactorial n r) := by ring
    have h1 := hdesc (K + 1) le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    have h1R : (n : ℝ) ^ (K + 1) ≤
        ((2 ^ (K + 1) * (Nat.factorial (K + 1) * Nat.choose n (K + 1)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1R
    linarith
  have hbin : (Nat.choose n (K + 1) : ℝ) * δ ^ (K + 1) ≤ lam ^ n := by
    have hlam_eq : lam = δ + 1 := by ring
    rw [hlam_eq, add_pow]
    have hmem : K + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum
      (f := fun i ↦ δ ^ i * (1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ))
      (fun i _ ↦ by positivity) hmem
    simpa [mul_comm] using hterm
  have hδpow_pos : 0 < δ ^ (K + 1) := pow_pos hδ _
  have hC_lt : (2 ^ (K + 1) * Nat.factorial (K + 1) : ℝ) < (n : ℝ) * δ ^ (K + 1) := by
    have h1 : (2 ^ (K + 1) * Nat.factorial (K + 1) : ℝ) / δ ^ (K + 1) < (n : ℝ) :=
      lt_of_lt_of_le hM hn2
    rwa [div_lt_iff₀ hδpow_pos] at h1
  have hchoose_nn : (0 : ℝ) ≤ (Nat.choose n (K + 1) : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hmul : (n : ℝ) * (n : ℝ) ^ K ≤ (n : ℝ) * lam ^ n := by
    calc (n : ℝ) * (n : ℝ) ^ K = (n : ℝ) ^ (K + 1) := by rw [pow_succ']
      _ ≤ (2 ^ (K + 1) * Nat.factorial (K + 1) : ℝ) * (Nat.choose n (K + 1) : ℝ) := hchoose_le
      _ ≤ ((n : ℝ) * δ ^ (K + 1)) * (Nat.choose n (K + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_lt.le hchoose_nn
      _ = (n : ℝ) * ((Nat.choose n (K + 1) : ℝ) * δ ^ (K + 1)) := by ring
      _ ≤ (n : ℝ) * lam ^ n := mul_le_mul_of_nonneg_left hbin hn_pos.le
  exact le_of_mul_le_mul_left hmul hn_pos

/-- Elementary polynomial dominance on `[s₀, ∞)`: for nonzero `p : Polynomial ℤ`, there exists
`s₀ ≥ 1` such that for all `s ≥ s₀`, `p(s)` has the same strict sign as `p.leadingCoeff` and
`|p(s)| ≥ 1 / 2`. -/
private theorem exists_int_poly_dominant {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℝ, (s₀ : ℝ) ≤ s →
      (1 / 2 : ℝ) ≤ |Polynomial.aeval s p| ∧
      (0 < p.leadingCoeff → 0 < Polynomial.aeval s p) ∧
      (p.leadingCoeff < 0 → Polynomial.aeval s p < 0) := by
  let D := p.natDegree
  let Ctail : ℝ := ∑ k ∈ Finset.range D, |(p.coeff k : ℝ)|
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (max 1 (2 * Ctail + 1))
  refine ⟨s₀, ?_, fun s hs ↦ ?_⟩
  · have h1 : (1 : ℝ) < (s₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs₀
    have : 1 < s₀ := by exact_mod_cast h1
    omega
  · have hs1 : 1 ≤ s := le_trans (le_trans (le_max_left _ _) hs₀.le) hs
    have hsC : 2 * Ctail + 1 < s := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hs₀) hs
    have heval : Polynomial.aeval s p =
        (p.leadingCoeff : ℝ) * s ^ D + ∑ k ∈ Finset.range D, (p.coeff k : ℝ) * s ^ k := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp only [D, Polynomial.leadingCoeff, zsmul_eq_mul]
    have htail_le : |∑ k ∈ Finset.range D, (p.coeff k : ℝ) * s ^ k| ≤
        (1 / 2 : ℝ) * s ^ D := by
      rcases hD : D with _ | D'
      · simp
      · have hCtail : Ctail = ∑ k ∈ Finset.range (D' + 1), |(p.coeff k : ℝ)| := by
          simp only [Ctail, hD]
        have hs0_nn : (0 : ℝ) ≤ s := by linarith
        have hsum_le : |∑ k ∈ Finset.range (D' + 1), (p.coeff k : ℝ) * s ^ k| ≤
            Ctail * s ^ D' := by
          calc |∑ k ∈ Finset.range (D' + 1), (p.coeff k : ℝ) * s ^ k|
              ≤ ∑ k ∈ Finset.range (D' + 1), |(p.coeff k : ℝ) * s ^ k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (D' + 1), |(p.coeff k : ℝ)| * s ^ D' := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [abs_mul, abs_of_nonneg (pow_nonneg hs0_nn k)]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hs1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
                  (abs_nonneg _)
            _ = Ctail * s ^ D' := by rw [← Finset.sum_mul, hCtail]
        have hsD'_pos : 0 < s ^ D' := pow_pos (by linarith) D'
        have hC_lt : Ctail ≤ (1 / 2 : ℝ) * s := by linarith
        calc |∑ k ∈ Finset.range (D' + 1), (p.coeff k : ℝ) * s ^ k|
            ≤ Ctail * s ^ D' := hsum_le
          _ ≤ ((1 / 2 : ℝ) * s) * s ^ D' := mul_le_mul_of_nonneg_right hC_lt hsD'_pos.le
          _ = (1 / 2 : ℝ) * s ^ (D' + 1) := by rw [pow_succ']; ring
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hlc_abs : (1 : ℝ) ≤ |(p.leadingCoeff : ℝ)| := by
      have : (1 : ℤ) ≤ |p.leadingCoeff| := Int.one_le_abs hlc_ne
      exact_mod_cast this
    have hsD_ge : (1 : ℝ) ≤ s ^ D := one_le_pow₀ hs1
    have htail_bounds := abs_le.mp htail_le
    rw [heval]
    refine ⟨?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
      · have hlc_le : (p.leadingCoeff : ℝ) ≤ -1 := by
          have : p.leadingCoeff ≤ -1 := by omega
          exact_mod_cast this
        have hval_le : (p.leadingCoeff : ℝ) * s ^ D +
            ∑ k ∈ Finset.range D, (p.coeff k : ℝ) * s ^ k ≤ -(1 / 2 : ℝ) * s ^ D := by
          nlinarith
        rw [abs_of_neg (by nlinarith)]; linarith
      · have hlc_ge : (1 : ℝ) ≤ (p.leadingCoeff : ℝ) := by
          have : (1 : ℤ) ≤ p.leadingCoeff := by omega
          exact_mod_cast this
        have hval_ge : (1 / 2 : ℝ) * s ^ D ≤ (p.leadingCoeff : ℝ) * s ^ D +
            ∑ k ∈ Finset.range D, (p.coeff k : ℝ) * s ^ k := by
          nlinarith
        rw [abs_of_pos (by nlinarith)]; linarith
    · have hlc_ge : (1 : ℝ) ≤ (p.leadingCoeff : ℝ) := by
        have : (1 : ℤ) ≤ p.leadingCoeff := by omega
        exact_mod_cast this
      nlinarith
    · have hlc_le : (p.leadingCoeff : ℝ) ≤ -1 := by
        have : p.leadingCoeff ≤ -1 := by omega
        exact_mod_cast this
      nlinarith

/-- Upper bound `|p(s)| ≤ C * s^D` for `s ≥ 1`. -/
private theorem abs_aeval_int_poly_le (p : Polynomial ℤ) {s : ℝ} (hs : 1 ≤ s) :
    |Polynomial.aeval s p| ≤ (∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|) *
      s ^ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul]
  have hs0 : (0 : ℝ) ≤ s := by linarith
  calc |∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * s ^ k|
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ) * s ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * s ^ p.natDegree := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 k)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
    _ = (∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|) * s ^ p.natDegree := by
        rw [← Finset.sum_mul]

/-- Encode a multiplicative relation `∏_j y_j^{k_j} = 1` as a `langOR` equality
`∏_{k_j ≥ 0} y_j^{k_j} = ∏_{k_j < 0} y_j^{-k_j}` on `Fin (m + 1)`. -/
private def multRelFormula {m : ℕ} (k : Fin m → ℤ) : langOR.Formula (Fin (m + 1)) :=
  let lhs := orFinProdTerm m fun j ↦
    if 0 ≤ k j then orPow (orFreeVar ⟨j.val, by omega⟩) (k j).toNat else orOne
  let rhs := orFinProdTerm m fun j ↦
    if 0 ≤ k j then orOne else orPow (orFreeVar ⟨j.val, by omega⟩) (-k j).toNat
  orEq lhs rhs

private theorem realizeOR_multRelFormula {m : ℕ} (k : Fin m → ℤ) {y : Fin m → ℝ}
    (hy : ∀ j, 0 < y j) (s : ℝ) :
    RealizeOR (multRelFormula k) (Fin.snoc y s) ↔ ∏ j : Fin m, y j ^ k j = 1 := by
  simp only [multRelFormula, realizeOR_orEq, realizeTermOR_orFinProdTerm]
  have hval : ∀ j : Fin m,
      RealizeTermOR (orFreeVar (n := m + 1) ⟨j.val, by omega⟩)
        (Sum.elim (Fin.snoc y s) default) = y j := fun j ↦ by
    rw [realizeTermOR_orFreeVar]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) s y j
  have hpos_prod : ∀ j : Fin m,
      (if 0 ≤ k j then y j ^ (k j).toNat else 1) / (if 0 ≤ k j then 1 else y j ^ (-k j).toNat) =
      y j ^ k j := fun j ↦ by
    split_ifs with h
    · rw [div_one, ← zpow_natCast, Int.toNat_of_nonneg h]
    · rw [one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  have hrhs_pos : 0 < ∏ j : Fin m,
      RealizeTermOR (if 0 ≤ k j then orOne else orPow (orFreeVar ⟨j.val, by omega⟩) (-k j).toNat)
        (Sum.elim (Fin.snoc y s) default) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    split_ifs
    · simp only [realizeTermOR_orOne, zero_lt_one]
    · simp only [realizeTermOR_orPow, hval j]; exact pow_pos (hy j) _
  have hdiv : (∏ j : Fin m, y j ^ k j) =
      (∏ j : Fin m, RealizeTermOR
        (if 0 ≤ k j then orPow (orFreeVar ⟨j.val, by omega⟩) (k j).toNat else orOne)
        (Sum.elim (Fin.snoc y s) default)) /
      (∏ j : Fin m, RealizeTermOR
        (if 0 ≤ k j then orOne else orPow (orFreeVar ⟨j.val, by omega⟩) (-k j).toNat)
        (Sum.elim (Fin.snoc y s) default)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← hpos_prod j]
    split_ifs <;> simp only [realizeTermOR_orOne, realizeTermOR_orPow, hval j]
  rw [hdiv, div_eq_one_iff_eq hrhs_pos.ne']

/-- Encode `z(y) ^ a ≤ y_j ^ q` (for `z(y) = y_{j₀}` if `inc = true`, else `y_{j₀}⁻¹`) in `langOR`
assuming `∀ j, 0 < y j`. -/
private def coneLowerFormula {m : ℕ} (j₀ j : Fin m) (inc : Bool) (a : ℤ) (q : ℕ) :
    langOR.Formula (Fin (m + 1)) :=
  let yj0 : langOR.Term (Fin (m + 1) ⊕ Fin 0) := orFreeVar ⟨j₀.val, by omega⟩
  let yj : langOR.Term (Fin (m + 1) ⊕ Fin 0) := orFreeVar ⟨j.val, by omega⟩
  -- `z^a ≤ y_j^q` is equivalent to `y_{j₀}^e ≤ y_j^q` where `e = if inc then a else -a`.
  let e : ℤ := if inc then a else -a
  if 0 ≤ e then orLe (orPow yj0 e.toNat) (orPow yj q)
  else orLe orOne (orMul (orPow yj q) (orPow yj0 (-e).toNat))

private theorem realizeOR_coneLowerFormula {m : ℕ} (j₀ j : Fin m) (inc : Bool) (a : ℤ) (q : ℕ)
    {y : Fin m → ℝ} (hy : ∀ k, 0 < y k) (s : ℝ) :
    RealizeOR (coneLowerFormula j₀ j inc a q) (Fin.snoc y s) ↔
      (if inc then y j₀ else (y j₀)⁻¹) ^ a ≤ y j ^ q := by
  have hval : ∀ k : Fin m,
      RealizeTermOR (orFreeVar (n := m + 1) ⟨k.val, by omega⟩)
        (Sum.elim (Fin.snoc y s) default) = y k := fun k ↦ by
    rw [realizeTermOR_orFreeVar]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) s y k
  set e : ℤ := if inc then a else -a
  have hzpow : (if inc then y j₀ else (y j₀)⁻¹) ^ a = y j₀ ^ e := by
    dsimp only [e]; cases inc <;> simp
  rw [hzpow]
  unfold coneLowerFormula
  change RealizeOR (if 0 ≤ e then orLe (orPow (orFreeVar ⟨j₀.val, by omega⟩) e.toNat)
      (orPow (orFreeVar ⟨j.val, by omega⟩) q)
    else orLe orOne (orMul (orPow (orFreeVar ⟨j.val, by omega⟩) q)
      (orPow (orFreeVar ⟨j₀.val, by omega⟩) (-e).toNat))) (Fin.snoc y s) ↔ _
  split_ifs with he
  · simp only [realizeOR_orLe, realizeTermOR_orPow, hval]
    have heq : y j₀ ^ e.toNat = y j₀ ^ e := by rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [heq]
  · simp only [realizeOR_orLe, realizeTermOR_orOne, realizeTermOR_orMul, realizeTermOR_orPow, hval]
    have hp : 0 < y j₀ ^ e := zpow_pos (hy j₀) _
    have heq : y j₀ ^ (-e).toNat = (y j₀ ^ e)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
    rw [heq, ← div_eq_mul_inv, one_le_div hp]

/-- Encode `y_j ^ q ≤ z(y) ^ b` in `langOR` assuming `∀ j, 0 < y j`. -/
private def coneUpperFormula {m : ℕ} (j₀ j : Fin m) (inc : Bool) (b : ℤ) (q : ℕ) :
    langOR.Formula (Fin (m + 1)) :=
  let yj0 : langOR.Term (Fin (m + 1) ⊕ Fin 0) := orFreeVar ⟨j₀.val, by omega⟩
  let yj : langOR.Term (Fin (m + 1) ⊕ Fin 0) := orFreeVar ⟨j.val, by omega⟩
  let e : ℤ := if inc then b else -b
  if 0 ≤ e then orLe (orPow yj q) (orPow yj0 e.toNat)
  else orLe (orMul (orPow yj q) (orPow yj0 (-e).toNat)) orOne

private theorem realizeOR_coneUpperFormula {m : ℕ} (j₀ j : Fin m) (inc : Bool) (b : ℤ) (q : ℕ)
    {y : Fin m → ℝ} (hy : ∀ k, 0 < y k) (s : ℝ) :
    RealizeOR (coneUpperFormula j₀ j inc b q) (Fin.snoc y s) ↔
      y j ^ q ≤ (if inc then y j₀ else (y j₀)⁻¹) ^ b := by
  have hval : ∀ k : Fin m,
      RealizeTermOR (orFreeVar (n := m + 1) ⟨k.val, by omega⟩)
        (Sum.elim (Fin.snoc y s) default) = y k := fun k ↦ by
    rw [realizeTermOR_orFreeVar]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) s y k
  set e : ℤ := if inc then b else -b
  have hzpow : (if inc then y j₀ else (y j₀)⁻¹) ^ b = y j₀ ^ e := by
    dsimp only [e]; cases inc <;> simp
  rw [hzpow]
  unfold coneUpperFormula
  change RealizeOR (if 0 ≤ e then orLe (orPow (orFreeVar ⟨j.val, by omega⟩) q)
      (orPow (orFreeVar ⟨j₀.val, by omega⟩) e.toNat)
    else orLe (orMul (orPow (orFreeVar ⟨j.val, by omega⟩) q)
      (orPow (orFreeVar ⟨j₀.val, by omega⟩) (-e).toNat)) orOne) (Fin.snoc y s) ↔ _
  split_ifs with he
  · simp only [realizeOR_orLe, realizeTermOR_orPow, hval]
    have heq : y j₀ ^ e.toNat = y j₀ ^ e := by rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [heq]
  · simp only [realizeOR_orLe, realizeTermOR_orOne, realizeTermOR_orMul, realizeTermOR_orPow, hval]
    have hp : 0 < y j₀ ^ e := zpow_pos (hy j₀) _
    have heq : y j₀ ^ (-e).toNat = (y j₀ ^ e)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
    rw [heq, ← div_eq_mul_inv, div_le_one hp]

/-- **Core Power-Law Cone Theorem**: For any positive vector `ρ : Fin m → ℝ` and any
quantifier-free `langOR` formula `ψ` on `Fin (m + 1)` such that `ψ(ρ^n, n)` is eventually false,
there exists a parameter-free `langOR` formula `φW` defining a forward-invariant set `W` under
`(y, s) ↦ (ρ * y, s + 1)` that contains `(ρ^n, n)` for all sufficiently large `n` and is
completely disjoint from `{ (y, s) | RealizeOR ψ (Fin.snoc y s) }`. -/
theorem exists_forward_invariant_cone_avoiding {m : ℕ} {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 < ρ j) {ψ : langOR.Formula (Fin (m + 1))} (hψ : ψ.IsQF)
    (hev : ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ RealizeOR ψ (Fin.snoc (fun j ↦ ρ j ^ n) (n : ℝ))) :
    ∃ φW : langOR.Formula (Fin (m + 1)),
      (∃ N₁ : ℕ, ∀ n ≥ N₁, RealizeOR φW (Fin.snoc (fun j ↦ ρ j ^ n) (n : ℝ))) ∧
      (∀ (y : Fin m → ℝ) (s : ℝ),
        RealizeOR φW (Fin.snoc y s) → RealizeOR φW (Fin.snoc (fun j ↦ ρ j * y j) (s + 1))) ∧
      (∀ (y : Fin m → ℝ) (s : ℝ),
        RealizeOR φW (Fin.snoc y s) → ¬ RealizeOR ψ (Fin.snoc y s)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := hev
  by_cases hall1 : ∀ j : Fin m, ρ j = 1
  · -- Case A: all `ρ j = 1`, so `y = 1` is constant and `ψ(1, s)` is a 1D QF formula in `s`.
    let polyOf : ConePoly m → Polynomial ℤ := fun L ↦
      (L.map fun t ↦ Polynomial.C t.1 * Polynomial.X ^ t.2.1).sum
    have hpoly_eval : ∀ (L : ConePoly m) (s : ℝ),
        evalConePoly L (fun _ ↦ 1) s = Polynomial.aeval s (polyOf L) := by
      intro L s
      induction L with
      | nil => simp [evalConePoly, polyOf]
      | cons t rest ih =>
        simp only [evalConePoly, polyOf, List.map_cons, List.sum_cons, one_pow,
          Finset.prod_const_one, mul_one, map_add, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X] at ih ⊢
        rw [ih]
        simp only [eq_intCast]
    have hdom_all : ∀ Ls : List (ConePoly m), ∃ s₀ : ℕ, 1 ≤ s₀ ∧
        ∀ P ∈ Ls, ∀ s₁ s₂ : ℝ, (s₀ : ℝ) ≤ s₁ → (s₀ : ℝ) ≤ s₂ →
          (evalConePoly P (fun _ ↦ 1) s₁ = 0 ↔ evalConePoly P (fun _ ↦ 1) s₂ = 0) ∧
          (0 ≤ evalConePoly P (fun _ ↦ 1) s₁ ↔ 0 ≤ evalConePoly P (fun _ ↦ 1) s₂) := by
      intro Ls
      induction Ls with
      | nil => exact ⟨1, le_rfl, by simp⟩
      | cons P rest ih =>
        obtain ⟨s₁, hs₁, hrest⟩ := ih
        by_cases hp0 : polyOf P = 0
        · refine ⟨s₁, hs₁, fun Q hQ a b ha hb ↦ ?_⟩
          rcases List.mem_cons.mp hQ with rfl | hQr
          · simp [hpoly_eval Q, hp0]
          · exact hrest Q hQr a b ha hb
        · obtain ⟨s₂, hs₂, hP⟩ := exists_int_poly_dominant hp0
          refine ⟨max s₁ s₂, le_trans hs₁ (le_max_left _ _), fun Q hQ a b ha hb ↦ ?_⟩
          rcases List.mem_cons.mp hQ with rfl | hQr
          · have ha' : (s₂ : ℝ) ≤ a := le_trans (by exact_mod_cast le_max_right s₁ s₂) ha
            have hb' : (s₂ : ℝ) ≤ b := le_trans (by exact_mod_cast le_max_right s₁ s₂) hb
            obtain ⟨_, haP, haN⟩ := hP a ha'
            obtain ⟨_, hbP, hbN⟩ := hP b hb'
            rw [hpoly_eval Q a, hpoly_eval Q b]
            rcases lt_or_gt_of_ne (Polynomial.leadingCoeff_ne_zero.mpr hp0) with hneg | hpos
            · have ha0 := haN hneg; have hb0 := hbN hneg
              exact ⟨by simp [ha0.ne, hb0.ne], by simp [not_le.mpr ha0, not_le.mpr hb0]⟩
            · have ha0 := haP hpos; have hb0 := hbP hpos
              exact ⟨by simp [ha0.ne', hb0.ne'], by simp [ha0.le, hb0.le]⟩
          · exact hrest Q hQr a b
              (le_trans (by exact_mod_cast le_max_left s₁ s₂) ha)
              (le_trans (by exact_mod_cast le_max_left s₁ s₂) hb)
    obtain ⟨s₀, _, hs₀⟩ := hdom_all (formulaAtoms ψ)
    let N₁ : ℕ := max N₀ s₀
    let φW : langOR.Formula (Fin (m + 1)) :=
      orAnd (orAndList ((List.finRange m).map fun j ↦ orEq (orFreeVar ⟨j.val, by omega⟩) orOne))
        (orLe (orNatCast N₁) (orFreeVar (Fin.last m)))
    have hφW : ∀ (y : Fin m → ℝ) (s : ℝ),
        RealizeOR φW (Fin.snoc y s) ↔ (∀ j, y j = 1) ∧ (N₁ : ℝ) ≤ s := fun y s ↦ by
      simp only [φW, realizeOR_orAnd, realizeOR_orAndList, List.mem_map, List.mem_finRange,
        true_and,
        forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orEq, realizeOR_orLe,
        realizeTermOR_orFreeVar, realizeTermOR_orOne, realizeTermOR_orNatCast, Fin.snoc_last]
      refine and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
      have : Fin.snoc (α := fun _ ↦ ℝ) y s (Fin.castSucc j) = y j :=
        Fin.snoc_castSucc (α := fun _ ↦ ℝ) s y j
      exact Iff.of_eq (congrArg (· = 1) this)
    refine ⟨φW, ⟨N₁, fun n hn ↦ (hφW _ _).mpr ⟨fun j ↦ by simp [hall1 j], by exact_mod_cast hn⟩⟩,
      fun y s hys ↦ ?_, fun y s hys ↦ ?_⟩
    · obtain ⟨hy1, hsN⟩ := (hφW y s).mp hys
      exact (hφW _ _).mpr ⟨fun j ↦ by simp [hall1 j, hy1 j], by linarith⟩
    · obtain ⟨hy1, hsN⟩ := (hφW y s).mp hys
      have hy_eq : y = fun _ ↦ 1 := funext hy1
      have hρ_eq : (fun j ↦ ρ j ^ N₁) = fun _ ↦ 1 := funext fun j ↦ by simp [hall1 j]
      rw [hy_eq]
      have hiff := realizeOR_iff_of_same_atom_signs hψ (y₁ := fun _ ↦ 1) (y₂ := fun _ ↦ 1)
        (s₁ := s) (s₂ := (N₁ : ℝ)) fun P hP ↦
          hs₀ P hP s (N₁ : ℝ) (le_trans (by exact_mod_cast le_max_right N₀ s₀) hsN)
            (by exact_mod_cast le_max_right N₀ s₀)
      rw [hiff, ← hρ_eq]
      exact hN₀ N₁ (le_max_left _ _)
  · -- Case B: some `ρ j₀ ≠ 1`. Pick `inc` so `lam := if inc then ρ j₀ else (ρ j₀)⁻¹ > 1`.
    push Not at hall1
    obtain ⟨j₀, hj₀⟩ := hall1
    let inc : Bool := decide (1 < ρ j₀)
    let lam : ℝ := if inc then ρ j₀ else (ρ j₀)⁻¹
    have hlam_gt : 1 < lam := by
      dsimp only [lam, inc]
      by_cases h : 1 < ρ j₀
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt : ρ j₀ < 1 := lt_of_le_of_ne (not_lt.mp h) hj₀
        exact one_lt_inv_iff₀.mpr ⟨hρ j₀, hlt⟩
    have hlog_lam : 0 < Real.log lam := Real.log_pos hlam_gt
    -- Exact multiplicative-relation subgroup `G_ρ ≤ ℤ^m` and finite generating list `B`.
    let Gρ : AddSubgroup (Fin m → ℤ) :=
      { carrier := { k | ∏ j : Fin m, ρ j ^ k j = 1 }
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change ∏ j : Fin m, ρ j ^ (a j + b j) = 1
          simp_rw [zpow_add₀ (hρ _).ne', Finset.prod_mul_distrib]
          rw [ha, hb, mul_one]
        neg_mem' := fun {a} ha ↦ by
          change ∏ j : Fin m, ρ j ^ (-a j) = 1
          simp only [zpow_neg, Finset.prod_inv_distrib]
          rw [ha, inv_one] }
    obtain ⟨B, hB_mem, hB_gen⟩ := addSubgroup_fin_int_fg m Gρ
    have hH_rel : ∀ {y : Fin m → ℝ}, (∀ j, 0 < y j) → (∀ k ∈ B, ∏ j, y j ^ k j = 1) →
        ∀ k : Fin m → ℤ, ∏ j, ρ j ^ k j = 1 → ∏ j, y j ^ k j = 1 := by
      intro y hy hBy k hk
      let Gy : AddSubgroup (Fin m → ℤ) :=
        { carrier := { r | ∏ j : Fin m, y j ^ r j = 1 }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            change ∏ j : Fin m, y j ^ (a j + b j) = 1
            simp_rw [zpow_add₀ (hy _).ne', Finset.prod_mul_distrib]
            rw [ha, hb, mul_one]
          neg_mem' := fun {a} ha ↦ by
            change ∏ j : Fin m, y j ^ (-a j) = 1
            simp only [zpow_neg, Finset.prod_inv_distrib]
            rw [ha, inv_one] }
      have hsub : AddSubgroup.closure ({g | g ∈ B} : Set (Fin m → ℤ)) ≤ Gy :=
        (AddSubgroup.closure_le Gy).mpr fun g hg ↦ hBy g hg
      exact hsub (hB_gen k hk)
    -- On `H`, equal `ρ`-base monomials have identical `y`-monomial values!
    have hH_mon_eq : ∀ {y : Fin m → ℝ}, (∀ j, 0 < y j) → (∀ k ∈ B, ∏ j, y j ^ k j = 1) →
        ∀ e₁ e₂ : Fin m → ℕ, (∏ j, ρ j ^ e₁ j) = (∏ j, ρ j ^ e₂ j) →
          (∏ j, y j ^ e₁ j) = (∏ j, y j ^ e₂ j) := by
      intro y hy hBy e₁ e₂ heq
      have hk : ∏ j : Fin m, ρ j ^ ((e₁ j : ℤ) - (e₂ j : ℤ)) = 1 := by
        simp_rw [zpow_sub₀ (hρ _).ne', zpow_natCast, Finset.prod_div_distrib]
        exact div_eq_one_iff_eq (Finset.prod_pos fun j _ ↦ pow_pos (hρ j) _).ne' |>.mpr heq
      have hyk := hH_rel hy hBy _ hk
      simp_rw [zpow_sub₀ (hy _).ne', zpow_natCast, Finset.prod_div_distrib] at hyk
      exact (div_eq_one_iff_eq (Finset.prod_pos fun j _ ↦ pow_pos (hy j) _).ne').mp hyk
    -- Collapse a `ConePoly m` by distinct `ρ`-base value `b = ∏ j, ρ j ^ e j`.
    let baseVal : (Fin m → ℕ) → ℝ := fun e ↦ ∏ j : Fin m, ρ j ^ e j
    let polyForBase : ConePoly m → ℝ → Polynomial ℤ := fun L b ↦
      ((L.filter fun t ↦ decide (baseVal t.2.2 = b)).map
        fun t ↦ Polynomial.C t.1 * Polynomial.X ^ t.2.1).sum
    let baseSet : ConePoly m → Finset ℝ := fun L ↦ (L.map fun t ↦ baseVal t.2.2).toFinset
    let nzBaseSet : ConePoly m → Finset ℝ := fun L ↦ (baseSet L).filter fun b ↦ polyForBase L b ≠ 0
    -- For each `b ∈ baseSet L`, pick a representative exponent `repExp L b` with `baseVal = b`.
    have hrep_ex : ∀ (L : ConePoly m) (b : ℝ), b ∈ baseSet L →
        ∃ t ∈ L, baseVal t.2.2 = b := fun L b hb ↦ by
      have := List.mem_toFinset.mp hb
      exact List.mem_map.mp this
    let repExp : ConePoly m → ℝ → (Fin m → ℕ) := fun L b ↦
      if h : b ∈ baseSet L then (Classical.choose (hrep_ex L b h)).2.2 else fun _ ↦ 0
    have hrep_spec : ∀ (L : ConePoly m) (b : ℝ), b ∈ baseSet L →
        baseVal (repExp L b) = b ∧ ∃ t ∈ L, t.2.2 = repExp L b := fun L b hb ↦ by
      simp only [repExp, hb, ↓reduceDIte]
      have hc := Classical.choose_spec (hrep_ex L b hb)
      exact ⟨hc.2, Classical.choose (hrep_ex L b hb), hc.1, rfl⟩
    have hcollapse : ∀ (L : ConePoly m) {y : Fin m → ℝ},
        (∀ j, 0 < y j) → (∀ k ∈ B, ∏ j, y j ^ k j = 1) → ∀ s : ℝ,
        evalConePoly L y s = ∑ b ∈ nzBaseSet L,
          Polynomial.aeval s (polyForBase L b) * ∏ j : Fin m, y j ^ repExp L b j := by
      intro L y hy hBy s
      have hpart : ∀ (S : Finset ℝ), baseSet L ⊆ S →
          evalConePoly L y s = ∑ b ∈ S,
            Polynomial.aeval s (polyForBase L b) * ∏ j : Fin m, y j ^ repExp L b j := by
        intro S hsub
        have hstep : ∀ M : ConePoly m, (∀ t ∈ M, baseVal t.2.2 ∈ S) →
            (∀ t ∈ M, baseVal t.2.2 ∈ baseSet L) →
            evalConePoly M y s = ∑ b ∈ S,
              Polynomial.aeval s (((M.filter fun t ↦ decide (baseVal t.2.2 = b)).map
                fun t ↦ Polynomial.C t.1 * Polynomial.X ^ t.2.1).sum) *
              ∏ j : Fin m, y j ^ repExp L b j := by
          intro M hMS hML
          induction M with
          | nil => simp [evalConePoly]
          | cons t rest ih =>
            have htS := hMS t (List.mem_cons_self ..)
            have htL := hML t (List.mem_cons_self ..)
            simp only [evalConePoly, List.map_cons, List.sum_cons]
            change _ + evalConePoly rest y s = _
            rw [ih (fun u hu ↦ hMS u (List.mem_cons_of_mem t hu))
                   (fun u hu ↦ hML u (List.mem_cons_of_mem t hu))]
            have hmon : (∏ j : Fin m, y j ^ t.2.2 j) =
                ∏ j : Fin m, y j ^ repExp L (baseVal t.2.2) j :=
              hH_mon_eq hy hBy t.2.2 (repExp L (baseVal t.2.2)) (hrep_spec L _ htL).1.symm
            rw [← Finset.add_sum_erase _ _ htS, ← Finset.add_sum_erase _ _ htS]
            have hsame : ∀ b ∈ S.erase (baseVal t.2.2),
                Polynomial.aeval s ((((t :: rest).filter fun u ↦ decide (baseVal u.2.2 = b)).map
                  fun u ↦ Polynomial.C u.1 * Polynomial.X ^ u.2.1).sum) *
                  ∏ j, y j ^ repExp L b j =
                Polynomial.aeval s (((rest.filter fun u ↦ decide (baseVal u.2.2 = b)).map
                  fun u ↦ Polynomial.C u.1 * Polynomial.X ^ u.2.1).sum) *
                  ∏ j, y j ^ repExp L b j := by
              intro b hb
              have hne : baseVal t.2.2 ≠ b := (Finset.ne_of_mem_erase hb).symm
              simp [hne]
            rw [Finset.sum_congr rfl hsame, ← add_assoc]
            congr 1
            simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
              map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hmon]
            simp only [eq_intCast]
            ring
        rw [hstep L (fun t ht ↦ hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)))
          (fun t ht ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))]
      rw [hpart (baseSet L) Finset.Subset.rfl]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot ↦ ?_
      have hp0 : polyForBase L b = 0 := by
        simp only [nzBaseSet, Finset.mem_filter, not_and, not_not] at hnot
        exact hnot (by assumption)
      simp [hp0]
    -- Compute uniform gap `γ > 0`, max `y`-degree `Emax`, and max `s`-degree `Dmax` across all
    -- atomic polynomials of `ψ`.
    let atoms := formulaAtoms ψ
    let allMonExps : List (Fin m → ℕ) := atoms.flatMap fun L ↦ L.map fun t ↦ t.2.2
    let Emax : ℕ := max 1 ((allMonExps.map fun e ↦ ∑ j : Fin m, e j).foldr max 0)
    have hEmax_pos : 0 < Emax := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hEmax_ge : ∀ L ∈ atoms, ∀ t ∈ L, (∑ j : Fin m, t.2.2 j) ≤ Emax := by
      intro L hL t ht
      have hmem : (∑ j : Fin m, t.2.2 j) ∈ (allMonExps.map fun e ↦ ∑ j : Fin m, e j) :=
        List.mem_map.mpr ⟨t.2.2, List.mem_flatMap.mpr ⟨L, hL, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, rfl⟩
      have hfold : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs → a ≤ xs.foldr max 0 := fun xs ↦ by
        induction xs with
        | nil => intro _ h; cases h
        | cons x rest ih =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hr
          · exact le_max_left _ _
          · exact le_trans (ih a hr) (le_max_right _ _)
      exact le_trans (hfold _ _ hmem) (le_max_right _ _)
    let allDegs : List ℕ := atoms.flatMap fun L ↦ L.map fun t ↦ t.2.1
    let Dmax : ℕ := max 1 (allDegs.foldr max 0)
    have hDmax_ge : ∀ L ∈ atoms, ∀ b : ℝ, (polyForBase L b).natDegree ≤ Dmax := by
      intro L hL b
      have hlist : ∀ M : ConePoly m, (∀ t ∈ M, t.2.1 ≤ Dmax) →
          ((M.map fun (t : ℤ × ℕ × (Fin m → ℕ)) ↦
            Polynomial.C t.1 * Polynomial.X ^ t.2.1).sum).natDegree ≤ Dmax := by
        intro M hM
        induction M with
        | nil => simp
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (ih fun u hu ↦
            hM u (List.mem_cons_of_mem t hu)))
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le t.1 t.2.1)
            (hM t (List.mem_cons_self ..))
      refine hlist _ fun t ht ↦ ?_
      have htL : t ∈ L := (List.mem_filter.mp ht).1
      have hmem : t.2.1 ∈ allDegs :=
        List.mem_flatMap.mpr ⟨L, hL, List.mem_map.mpr ⟨t, htL, rfl⟩⟩
      have hfold : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs → a ≤ xs.foldr max 0 := fun xs ↦ by
        induction xs with
        | nil => intro _ h; cases h
        | cons x rest ih =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hr
          · exact le_max_left _ _
          · exact le_trans (ih a hr) (le_max_right _ _)
      exact le_trans (hfold _ _ hmem) (le_max_right _ _)
    -- Positive minimum logarithmic gap `γ > 0` across all `L ∈ atoms` with `nzBaseSet L` nonempty.
    have hγ_ex : ∃ γ : ℝ, 0 < γ ∧ ∀ L ∈ atoms, ∀ hne : (nzBaseSet L).Nonempty,
        let bmax := (nzBaseSet L).max' hne
        ∀ b ∈ (nzBaseSet L).erase bmax,
          γ ≤ (Real.log bmax - Real.log b) / Real.log lam := by
      have haux : ∀ Ls : List (ConePoly m), ∃ γ : ℝ, 0 < γ ∧ ∀ L ∈ Ls,
          ∀ hne : (nzBaseSet L).Nonempty,
          let bmax := (nzBaseSet L).max' hne
          ∀ b ∈ (nzBaseSet L).erase bmax,
            γ ≤ (Real.log bmax - Real.log b) / Real.log lam := by
        intro Ls
        induction Ls with
        | nil => exact ⟨1, zero_lt_one, by simp⟩
        | cons L rest ih =>
          obtain ⟨γ₁, hγ₁, hrest⟩ := ih
          by_cases hne : (nzBaseSet L).Nonempty
          · let bmax := (nzBaseSet L).max' hne
            let tail := (nzBaseSet L).erase bmax
            by_cases htail : tail.Nonempty
            · let γ₂ := tail.inf' htail fun b ↦ (Real.log bmax - Real.log b) / Real.log lam
              have hγ₂ : 0 < γ₂ := by
                rw [Finset.lt_inf'_iff]
                intro b hb
                have hb_mem : b ∈ nzBaseSet L := Finset.mem_of_mem_erase hb
                have hb_lt : b < bmax :=
                  lt_of_le_of_ne (Finset.le_max' _ b hb_mem) (Finset.ne_of_mem_erase hb)
                have hb_pos : 0 < b := by
                  have hbm : b ∈ baseSet L := (Finset.mem_filter.mp hb_mem).1
                  obtain ⟨t, _, rfl⟩ := hrep_ex L b hbm
                  exact Finset.prod_pos fun j _ ↦ pow_pos (hρ j) _
                exact div_pos (sub_pos.mpr (Real.log_lt_log hb_pos hb_lt)) hlog_lam
              refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun Q hQ hQne b hb ↦ ?_⟩
              rcases List.mem_cons.mp hQ with rfl | hQr
              · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hb)
              · exact le_trans (min_le_left _ _) (hrest Q hQr hQne b hb)
            · rw [Finset.not_nonempty_iff_eq_empty] at htail
              refine ⟨γ₁, hγ₁, fun Q hQ hQne b hb ↦ ?_⟩
              rcases List.mem_cons.mp hQ with rfl | hQr
              · exact absurd hb (by change b ∉ tail; rw [htail]; simp)
              · exact hrest Q hQr hQne b hb
          · refine ⟨γ₁, hγ₁, fun Q hQ hQne b hb ↦ ?_⟩
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact absurd hQne hne
            · exact hrest Q hQr hQne b hb
      exact haux atoms
    obtain ⟨γ, hγ_pos, hγ_le⟩ := hγ_ex
    -- Choose `q : ℕ` (`8 * Emax ≤ γ * q`) and `K : ℕ` (`4 * Dmax ≤ γ * K`).
    obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((8 * (Emax : ℝ)) / γ)
    let q : ℕ := max 1 q₀
    have hq_pos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hq_bound : (4 * (Emax : ℝ)) / (q : ℝ) ≤ γ / 2 := by
      have hqR : (8 * (Emax : ℝ)) / γ < (q : ℝ) :=
        lt_of_lt_of_le hq₀ (by exact_mod_cast le_max_right 1 q₀)
      have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      rw [div_lt_iff₀ hγ_pos] at hqR
      rw [div_le_div_iff₀ hqR_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((4 * (Dmax : ℝ)) / γ)
    let K : ℕ := max 1 K₀
    have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hK_bound : (Dmax : ℝ) / (K : ℝ) ≤ γ / 4 := by
      have hKR : (4 * (Dmax : ℝ)) / γ < (K : ℝ) :=
        lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right 1 K₀)
      have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      rw [div_lt_iff₀ hγ_pos] at hKR
      rw [div_le_div_iff₀ hKR_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    -- Rational brackets `a j / q < α j < b j / q` where `α j = log (ρ j) / log lam`.
    let α : Fin m → ℝ := fun j ↦ Real.log (ρ j) / Real.log lam
    let aBr : Fin m → ℤ := fun j ↦ ⌊(q : ℝ) * α j⌋ - 1
    let bBr : Fin m → ℤ := fun j ↦ ⌊(q : ℝ) * α j⌋ + 1
    have hbr_strict : ∀ j : Fin m,
        ((aBr j : ℝ) / (q : ℝ) < α j ∧ α j < (bBr j : ℝ) / (q : ℝ)) ∧
        α j - 2 / (q : ℝ) ≤ (aBr j : ℝ) / (q : ℝ) ∧
        (bBr j : ℝ) / (q : ℝ) ≤ α j + 2 / (q : ℝ) := by
      intro j
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hfl1 : (⌊(q : ℝ) * α j⌋ : ℝ) ≤ (q : ℝ) * α j := Int.floor_le _
      have hfl2 : (q : ℝ) * α j < (⌊(q : ℝ) * α j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have ha_cast : (aBr j : ℝ) = (⌊(q : ℝ) * α j⌋ : ℝ) - 1 := by simp [aBr]
      have hb_cast : (bBr j : ℝ) = (⌊(q : ℝ) * α j⌋ : ℝ) + 1 := by simp [bBr]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ hqR, ha_cast]; linarith
      · rw [lt_div_iff₀ hqR, hb_cast]; linarith
      · rw [ha_cast, sub_div, le_sub_iff_add_le]
        have h : α j - 1 / (q : ℝ) ≤ (⌊(q : ℝ) * α j⌋ : ℝ) / (q : ℝ) := by
          have h1 : ((q : ℝ) * α j - 1) / (q : ℝ) ≤ (⌊(q : ℝ) * α j⌋ : ℝ) / (q : ℝ) :=
            (div_le_div_iff_of_pos_right hqR).mpr (by linarith)
          rw [sub_div, mul_div_cancel_left₀ _ hqR.ne'] at h1
          exact h1
        have h2 : (2 : ℝ) / (q : ℝ) = 1 / (q : ℝ) + 1 / (q : ℝ) := by ring
        linarith
      · rw [hb_cast, div_le_iff₀ hqR]
        have h1 : (α j + 2 / (q : ℝ)) * (q : ℝ) = (q : ℝ) * α j + 2 := by
          field_simp [hqR.ne']
        linarith
    have hlam_br : ∀ j : Fin m, lam ^ aBr j < ρ j ^ q ∧ ρ j ^ q < lam ^ bBr j := by
      intro j
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h1 := (hbr_strict j).1.1
      have h2 := (hbr_strict j).1.2
      rw [div_lt_iff₀ hqR] at h1
      rw [lt_div_iff₀ hqR] at h2
      have hcancel : (q : ℝ) * α j * Real.log lam = (q : ℝ) * Real.log (ρ j) := by
        dsimp only [α]; field_simp [hlog_lam.ne']
      have hlog1 : Real.log (lam ^ aBr j) < Real.log (ρ j ^ q) := by
        rw [Real.log_zpow, Real.log_pow]
        have hmul := mul_lt_mul_of_pos_right h1 hlog_lam
        have : α j * (q : ℝ) * Real.log lam = (q : ℝ) * Real.log (ρ j) := by linarith
        linarith
      have hlog2 : Real.log (ρ j ^ q) < Real.log (lam ^ bBr j) := by
        rw [Real.log_zpow, Real.log_pow]
        have hmul := mul_lt_mul_of_pos_right h2 hlog_lam
        have : α j * (q : ℝ) * Real.log lam = (q : ℝ) * Real.log (ρ j) := by linarith
        linarith
      exact ⟨(Real.log_lt_log_iff (zpow_pos (by linarith) _) (pow_pos (hρ j) _)).mp hlog1,
             (Real.log_lt_log_iff (pow_pos (hρ j) _) (zpow_pos (by linarith) _)).mp hlog2⟩
    -- Choose `s₀ : ℕ` (`s₀ ≥ 1`) large enough for:
    -- (1) `(1 + 1 / s₀) ^ K ≤ lam` (forward invariance of `s^K ≤ z`), and
    -- (2) every leading polynomial `polyForBase L bmax` is dominant on `[s₀, ∞)`.
    have hs_inv_ex : ∃ s_inv : ℕ, 1 ≤ s_inv ∧ (1 + 1 / (s_inv : ℝ)) ^ K ≤ lam := by
      -- Since `lam > 1`, pick `ε = min 1 ((lam - 1) / 2^K)` so `(1 + ε)^K ≤ 1 + 2^K * ε ≤ lam`.
      let ε : ℝ := min 1 ((lam - 1) / (2 : ℝ) ^ K)
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hlam_gt) (by positivity))
      obtain ⟨s_inv, hs_inv⟩ := exists_nat_gt (1 / ε)
      refine ⟨max 1 s_inv, le_max_left _ _, ?_⟩
      have hs_pos : (0 : ℝ) < ((max 1 s_inv : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s_inv)
      have hinv_le : 1 / ((max 1 s_inv : ℕ) : ℝ) ≤ ε := by
        rw [div_le_iff₀ hs_pos]
        have h1 : 1 / ε < ((max 1 s_inv : ℕ) : ℝ) :=
          lt_of_lt_of_le hs_inv (by exact_mod_cast le_max_right 1 s_inv)
        rw [div_lt_iff₀ hε_pos] at h1
        linarith
      have hstep : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → (1 + x) ^ K ≤ 1 + (2 : ℝ) ^ K * x := by
        intro x hx0 hx1
        rw [add_comm (1 : ℝ) x, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          add_comm _ (1 : ℝ)]
        gcongr
        calc ∑ k ∈ Finset.range K, x ^ (k + 1) * (Nat.choose K (k + 1) : ℝ)
            ≤ ∑ k ∈ Finset.range K, x * (Nat.choose K (k + 1) : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              calc x ^ (k + 1) = x * x ^ k := by rw [pow_succ']
                _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) hx0
                _ = x := mul_one x
          _ = x * ∑ k ∈ Finset.range K, (Nat.choose K (k + 1) : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ x * (2 : ℝ) ^ K := by
              refine mul_le_mul_of_nonneg_left ?_ hx0
              have hsum_all : ∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) = (2 : ℝ) ^ K := by
                exact_mod_cast Nat.sum_range_choose K
              rw [← hsum_all, Finset.sum_range_succ']
              linarith
          _ = (2 : ℝ) ^ K * x := mul_comm _ _
      calc (1 + 1 / ((max 1 s_inv : ℕ) : ℝ)) ^ K
          ≤ 1 + (2 : ℝ) ^ K * (1 / ((max 1 s_inv : ℕ) : ℝ)) :=
            hstep _ (by positivity) (le_trans hinv_le (min_le_left _ _))
        _ ≤ 1 + (2 : ℝ) ^ K * ε := by gcongr
        _ ≤ 1 + (2 : ℝ) ^ K * ((lam - 1) / (2 : ℝ) ^ K) := by
            gcongr; exact min_le_right _ _
        _ = lam := by field_simp; ring
    obtain ⟨s_inv, hs_inv1, hs_inv_le⟩ := hs_inv_ex
    -- Uniform `s_dom` so every leading polynomial `polyForBase L bmax` is dominant on `[s_dom, ∞)`.
    have hs_dom_ex : ∃ s_dom : ℕ, 1 ≤ s_dom ∧ ∀ L ∈ atoms, ∀ hne : (nzBaseSet L).Nonempty,
        let p := polyForBase L ((nzBaseSet L).max' hne)
        ∀ s : ℝ, (s_dom : ℝ) ≤ s →
          (1 / 2 : ℝ) ≤ |Polynomial.aeval s p| ∧
          (0 < p.leadingCoeff → 0 < Polynomial.aeval s p) ∧
          (p.leadingCoeff < 0 → Polynomial.aeval s p < 0) := by
      have haux : ∀ Ls : List (ConePoly m), ∃ s_dom : ℕ, 1 ≤ s_dom ∧ ∀ L ∈ Ls,
          ∀ hne : (nzBaseSet L).Nonempty,
          let p := polyForBase L ((nzBaseSet L).max' hne)
          ∀ s : ℝ, (s_dom : ℝ) ≤ s →
            (1 / 2 : ℝ) ≤ |Polynomial.aeval s p| ∧
            (0 < p.leadingCoeff → 0 < Polynomial.aeval s p) ∧
            (p.leadingCoeff < 0 → Polynomial.aeval s p < 0) := by
        intro Ls
        induction Ls with
        | nil => exact ⟨1, le_rfl, by simp⟩
        | cons L rest ih =>
          obtain ⟨s₁, hs₁, hrest⟩ := ih
          by_cases hne : (nzBaseSet L).Nonempty
          · have hp_ne : polyForBase L ((nzBaseSet L).max' hne) ≠ 0 :=
              (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
            obtain ⟨s₂, hs₂, hL⟩ := exists_int_poly_dominant hp_ne
            refine ⟨max s₁ s₂, le_trans hs₁ (le_max_left _ _), fun Q hQ hQne s hs ↦ ?_⟩
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact hL s (le_trans (by exact_mod_cast le_max_right s₁ s₂) hs)
            · exact hrest Q hQr hQne s (le_trans (by exact_mod_cast le_max_left s₁ s₂) hs)
          · refine ⟨s₁, hs₁, fun Q hQ hQne s hs ↦ ?_⟩
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact absurd hQne hne
            · exact hrest Q hQr hQne s hs
      exact haux atoms
    obtain ⟨s_dom, hs_dom1, hs_dom_spec⟩ := hs_dom_ex
    let s₀ : ℕ := max s_inv s_dom
    have hs₀_ge1 : 1 ≤ s₀ := le_trans hs_inv1 (le_max_left _ _)
    -- Uniform `C_tail_sum` over all `L ∈ atoms`, then pick `z₀` with `z₀^(γ/4) > 2 * C_tail_sum`.
    let coeffSum : Polynomial ℤ → ℝ := fun p ↦
      ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)|
    let Cmax : ℝ := 1 + (atoms.map fun L ↦ ∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b)).sum
    have hCmax_pos : 0 < Cmax := by
      have hnn : 0 ≤ (atoms.map fun L ↦ ∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b)).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨L, _, rfl⟩ := List.mem_map.mp hx
          exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      linarith
    have hCmax_ge : ∀ L ∈ atoms, (∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b)) ≤ Cmax := by
      intro L hL
      have hmem : (∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b)) ∈
          atoms.map fun L ↦ ∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b) :=
        List.mem_map.mpr ⟨L, hL, rfl⟩
      have hle : ∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b) ≤
          (atoms.map fun L ↦ ∑ b ∈ nzBaseSet L, coeffSum (polyForBase L b)).sum := by
        refine List.single_le_sum (fun x hx ↦ ?_) _ hmem
        obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hx
        exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      linarith
    obtain ⟨z₀_raw, hz₀_raw⟩ := exists_nat_gt (Real.exp ((4 / γ) * Real.log (4 * Cmax)))
    let z₀ : ℕ := max 2 z₀_raw
    have hz₀_ge2 : (2 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast le_max_left 2 z₀_raw
    have hz₀_dom : 4 * Cmax < (z₀ : ℝ) ^ (γ / 4) := by
      have hlt : Real.exp ((4 / γ) * Real.log (4 * Cmax)) < (z₀ : ℝ) :=
        lt_of_lt_of_le hz₀_raw (by exact_mod_cast le_max_right 2 z₀_raw)
      have hz0_pos : 0 < (z₀ : ℝ) := by linarith
      rw [Real.rpow_def_of_pos hz0_pos]
      have hlog : (4 / γ) * Real.log (4 * Cmax) < Real.log (z₀ : ℝ) := by
        rw [← Real.log_exp ((4 / γ) * Real.log (4 * Cmax))]
        exact Real.log_lt_log (Real.exp_pos _) hlt
      have hmul : Real.log (4 * Cmax) < Real.log (z₀ : ℝ) * (γ / 4) := by
        have h1 := mul_lt_mul_of_pos_right hlog (show 0 < γ / 4 by linarith)
        have hcancel : (4 / γ) * Real.log (4 * Cmax) * (γ / 4) = Real.log (4 * Cmax) := by
          field_simp [hγ_pos.ne']
        linarith
      calc 4 * Cmax = Real.exp (Real.log (4 * Cmax)) := (Real.exp_log (by linarith)).symm
        _ < Real.exp (Real.log (z₀ : ℝ) * (γ / 4)) := Real.exp_lt_exp.mpr hmul
    -- Build the parameter-free `langOR` formula `φW` for the power-law cone `W`.
    let yVar : Fin m → langOR.Term (Fin (m + 1) ⊕ Fin 0) := fun j ↦ orFreeVar ⟨j.val, by omega⟩
    let sVar : langOR.Term (Fin (m + 1) ⊕ Fin 0) := orFreeVar (Fin.last m)
    let hPos := orAndList ((List.finRange m).map fun j ↦ orLt orZero (yVar j))
    let hRel := orAndList (B.map multRelFormula)
    let hZ0 : langOR.Formula (Fin (m + 1)) :=
      if inc then orLe (orNatCast z₀) (yVar j₀)
      else orLe (orMul (orNatCast z₀) (yVar j₀)) orOne
    let hSK : langOR.Formula (Fin (m + 1)) :=
      if inc then orLe (orPow sVar K) (yVar j₀)
      else orLe (orMul (orPow sVar K) (yVar j₀)) orOne
    let hBr := orAndList ((List.finRange m).map fun j ↦
      orAnd (coneLowerFormula j₀ j inc (aBr j) q) (coneUpperFormula j₀ j inc (bBr j) q))
    let φW : langOR.Formula (Fin (m + 1)) :=
      orAnd (orAnd hPos hRel)
        (orAnd (orAnd hZ0 (orAnd (orLe (orNatCast s₀) sVar) hSK)) hBr)
    -- Realization characterization of `φW`.
    have hφW_iff : ∀ (y : Fin m → ℝ) (s : ℝ),
        RealizeOR φW (Fin.snoc y s) ↔
          (∀ j, 0 < y j) ∧ (∀ k ∈ B, ∏ j, y j ^ k j = 1) ∧
          (z₀ : ℝ) ≤ (if inc then y j₀ else (y j₀)⁻¹) ∧
          (s₀ : ℝ) ≤ s ∧ s ^ K ≤ (if inc then y j₀ else (y j₀)⁻¹) ∧
          (∀ j : Fin m, (if inc then y j₀ else (y j₀)⁻¹) ^ aBr j ≤ y j ^ q ∧
            y j ^ q ≤ (if inc then y j₀ else (y j₀)⁻¹) ^ bBr j) := by
      intro y s
      have hval : ∀ j : Fin m,
          RealizeTermOR (yVar j) (Sum.elim (Fin.snoc y s) default) = y j := fun j ↦ by
        simp only [yVar, realizeTermOR_orFreeVar]
        exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) s y j
      have hsval : RealizeTermOR sVar (Sum.elim (Fin.snoc y s) default) = s := by
        simp [sVar]
      simp only [φW, hPos, hRel, hBr, realizeOR_orAnd, realizeOR_orAndList, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        realizeOR_orLt, realizeOR_orLe, realizeTermOR_orZero, realizeTermOR_orNatCast,
        hval, hsval]
      refine ⟨fun ⟨⟨hy, hB⟩, ⟨hz, hs0, hsk⟩, hbr⟩ ↦ ?_,
              fun ⟨hy, hB, hz, hs0, hsk, hbr⟩ ↦ ?_⟩
      · have hB' : ∀ k ∈ B, ∏ j, y j ^ k j = 1 := fun k hk ↦
          (realizeOR_multRelFormula k hy s).mp (hB (multRelFormula k) k ⟨hk, rfl⟩)
        have hz' : (z₀ : ℝ) ≤ (if inc then y j₀ else (y j₀)⁻¹) := by
          dsimp only [hZ0] at hz
          by_cases hinc : inc = true
          · simp only [hinc, ↓reduceIte, realizeOR_orLe, realizeTermOR_orNatCast, hval] at hz ⊢
            exact hz
          · have hincF : inc = false := Bool.eq_false_iff.mpr hinc
            simp only [hincF, Bool.false_eq_true, ↓reduceIte, realizeOR_orLe, realizeTermOR_orMul,
              realizeTermOR_orNatCast, realizeTermOR_orOne, hval] at hz ⊢
            rw [← one_div, le_div_iff₀ (hy j₀)]
            exact hz
        have hsk' : s ^ K ≤ (if inc then y j₀ else (y j₀)⁻¹) := by
          dsimp only [hSK] at hsk
          by_cases hinc : inc = true
          · simp only [hinc, ↓reduceIte, realizeOR_orLe, realizeTermOR_orPow, hval, hsval] at hsk ⊢
            exact hsk
          · have hincF : inc = false := Bool.eq_false_iff.mpr hinc
            simp only [hincF, Bool.false_eq_true, ↓reduceIte, realizeOR_orLe, realizeTermOR_orMul,
              realizeTermOR_orPow, realizeTermOR_orOne, hval, hsval] at hsk ⊢
            rw [← one_div, le_div_iff₀ (hy j₀)]
            exact hsk
        have hbr' : ∀ j : Fin m, (if inc then y j₀ else (y j₀)⁻¹) ^ aBr j ≤ y j ^ q ∧
            y j ^ q ≤ (if inc then y j₀ else (y j₀)⁻¹) ^ bBr j := fun j ↦
          ⟨(realizeOR_coneLowerFormula j₀ j inc (aBr j) q hy s).mp (hbr j).1,
           (realizeOR_coneUpperFormula j₀ j inc (bBr j) q hy s).mp (hbr j).2⟩
        exact ⟨hy, hB', hz', hs0, hsk', hbr'⟩
      · refine ⟨⟨hy, fun _ k ⟨hk, hkeq⟩ ↦
            hkeq ▸ (realizeOR_multRelFormula k hy s).mpr (hB k hk)⟩,
          ⟨?_, hs0, ?_⟩, fun j ↦
            ⟨(realizeOR_coneLowerFormula j₀ j inc (aBr j) q hy s).mpr (hbr j).1,
            (realizeOR_coneUpperFormula j₀ j inc (bBr j) q hy s).mpr (hbr j).2⟩⟩
        · dsimp only [hZ0]
          by_cases hinc : inc = true
          · simp only [hinc, ↓reduceIte, realizeOR_orLe, realizeTermOR_orNatCast, hval] at hz ⊢
            exact hz
          · have hincF : inc = false := Bool.eq_false_iff.mpr hinc
            simp only [hincF, Bool.false_eq_true, ↓reduceIte] at hz
            simp only [hincF, Bool.false_eq_true, ↓reduceIte, realizeOR_orLe, realizeTermOR_orMul,
              realizeTermOR_orNatCast, realizeTermOR_orOne, hval]
            rw [← one_div, le_div_iff₀ (hy j₀)] at hz
            exact hz
        · dsimp only [hSK]
          by_cases hinc : inc = true
          · simp only [hinc, ↓reduceIte, realizeOR_orLe, realizeTermOR_orPow, hval, hsval] at hsk ⊢
            exact hsk
          · have hincF : inc = false := Bool.eq_false_iff.mpr hinc
            simp only [hincF, Bool.false_eq_true, ↓reduceIte] at hsk
            simp only [hincF, Bool.false_eq_true, ↓reduceIte, realizeOR_orLe, realizeTermOR_orMul,
              realizeTermOR_orPow, realizeTermOR_orOne, hval, hsval]
            rw [← one_div, le_div_iff₀ (hy j₀)] at hsk
            exact hsk
    -- Property 1: `(ρ^n, n) ∈ W` for all sufficiently large `n`.
    have henter : ∃ N₁ : ℕ, ∀ n ≥ N₁, RealizeOR φW (Fin.snoc (fun j ↦ ρ j ^ n) (n : ℝ)) := by
      obtain ⟨N_pow, hN_pow⟩ := exists_pow_le_exp_of_one_lt hlam_gt K
      obtain ⟨N_z0, hN_z0⟩ := exists_pow_le_exp_of_one_lt hlam_gt 1
      let N₁ : ℕ := max (max 1 s₀) (max N_pow (max N_z0 z₀))
      refine ⟨N₁, fun n hn ↦ (hφW_iff _ _).mpr ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left 1 s₀) (le_max_left _ _)) hn
      have hns0 : s₀ ≤ n := le_trans (le_trans (le_max_right 1 s₀) (le_max_left _ _)) hn
      have hn_pow : N_pow ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn_z0 : N_z0 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      have hnz0 : z₀ ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      have hz_eq : (if inc then ρ j₀ ^ n else (ρ j₀ ^ n)⁻¹) = lam ^ n := by
        dsimp only [lam]
        cases inc <;> simp [inv_pow]
      refine ⟨fun j ↦ pow_pos (hρ j) n, fun k hk ↦ ?_, ?_, by exact_mod_cast hns0, ?_, fun j ↦ ?_⟩
      · have hG : ∏ j : Fin m, ρ j ^ k j = 1 := hB_mem k hk
        calc ∏ j : Fin m, (ρ j ^ n) ^ k j
            = ∏ j : Fin m, (ρ j ^ k j) ^ n := by
              refine Finset.prod_congr rfl fun j _ ↦ by
                rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          _ = (∏ j : Fin m, ρ j ^ k j) ^ n := by rw [Finset.prod_pow]
          _ = 1 := by rw [hG, one_pow]
      · rw [hz_eq]
        have h1 := hN_z0 n hn_z0
        simp only [pow_one] at h1
        exact le_trans (by exact_mod_cast hnz0) h1
      · rw [hz_eq]
        exact hN_pow n hn_pow
      · rw [hz_eq]
        have hbr := hlam_br j
        have hpow_l : (lam ^ aBr j) ^ n ≤ (ρ j ^ q) ^ n :=
          pow_le_pow_left₀ (zpow_pos (by linarith) _).le hbr.1.le n
        have hpow_u : (ρ j ^ q) ^ n ≤ (lam ^ bBr j) ^ n :=
          pow_le_pow_left₀ (pow_pos (hρ j) _).le hbr.2.le n
        have hl_eq : (lam ^ n) ^ aBr j = (lam ^ aBr j) ^ n := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        have hu_eq : (lam ^ n) ^ bBr j = (lam ^ bBr j) ^ n := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        have hy_eq : (ρ j ^ n) ^ q = (ρ j ^ q) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
        rw [hl_eq, hu_eq, hy_eq]
        exact ⟨hpow_l, hpow_u⟩
    -- Property 2: forward invariance `(y, s) ∈ W → (ρ * y, s + 1) ∈ W`.
    have hstep : ∀ (y : Fin m → ℝ) (s : ℝ),
        RealizeOR φW (Fin.snoc y s) → RealizeOR φW (Fin.snoc (fun j ↦ ρ j * y j) (s + 1)) := by
      intro y s hW
      obtain ⟨hy, hBy, hz0, hs0, hsk, hbr⟩ := (hφW_iff y s).mp hW
      have hz_step : (if inc then ρ j₀ * y j₀ else (ρ j₀ * y j₀)⁻¹) =
          lam * (if inc then y j₀ else (y j₀)⁻¹) := by
        dsimp only [lam]
        cases inc <;> simp [mul_inv_rev, mul_comm]
      refine (hφW_iff _ _).mpr ⟨fun j ↦ mul_pos (hρ j) (hy j), fun k hk ↦ ?_, ?_, by linarith,
        ?_, fun j ↦ ?_⟩
      · simp_rw [mul_zpow, Finset.prod_mul_distrib]
        rw [hB_mem k hk, hBy k hk, mul_one]
      · rw [hz_step]
        have hz_pos : 0 < (if inc then y j₀ else (y j₀)⁻¹) := by
          cases inc <;> simp [hy j₀]
        calc (z₀ : ℝ) ≤ (if inc then y j₀ else (y j₀)⁻¹) := hz0
          _ ≤ lam * (if inc then y j₀ else (y j₀)⁻¹) :=
            le_mul_of_one_le_left hz_pos.le hlam_gt.le
      · rw [hz_step]
        have hs_pos : 0 < s := lt_of_lt_of_le (by exact_mod_cast hs₀_ge1) hs0
        have hs_inv_le_s : (s_inv : ℝ) ≤ s :=
          le_trans (by exact_mod_cast le_max_left s_inv s_dom) hs0
        have h1_le : (1 + 1 / s) ^ K ≤ lam := by
          refine le_trans ?_ hs_inv_le
          gcongr
        have hs1_eq : (s + 1) ^ K = (1 + 1 / s) ^ K * s ^ K := by
          rw [← mul_pow]; congr 1; field_simp [hs_pos.ne']
        rw [hs1_eq]
        calc (1 + 1 / s) ^ K * s ^ K ≤ lam * s ^ K :=
              mul_le_mul_of_nonneg_right h1_le (pow_nonneg hs_pos.le K)
          _ ≤ lam * (if inc then y j₀ else (y j₀)⁻¹) :=
              mul_le_mul_of_nonneg_left hsk (by linarith)
      · rw [hz_step, mul_zpow, mul_zpow, mul_pow]
        have hlb := hlam_br j
        exact ⟨mul_le_mul hlb.1.le (hbr j).1 (zpow_pos (by cases inc <;> simp [hy j₀]) _).le
                 (pow_pos (hρ j) q).le,
               mul_le_mul hlb.2.le (hbr j).2 (pow_pos (hy j) q).le
                 (zpow_pos (by linarith) _).le⟩
    -- Property 3: constant sign of every `L ∈ atoms` on `W`, hence `W ∩ Bad = ∅`.
    have hconst_sign : ∀ L ∈ atoms, ∀ (y : Fin m → ℝ) (s : ℝ),
        RealizeOR φW (Fin.snoc y s) →
        (∀ hne : (nzBaseSet L).Nonempty,
          let bmax := (nzBaseSet L).max' hne
          let lc := (polyForBase L bmax).leadingCoeff
          (0 < lc → 0 < evalConePoly L y s) ∧ (lc < 0 → evalConePoly L y s < 0)) ∧
        (nzBaseSet L = ∅ → evalConePoly L y s = 0) := by
      intro L hL y s hW
      obtain ⟨hy, hBy, hz0, hs0, hsk, hbr⟩ := (hφW_iff y s).mp hW
      set z : ℝ := if inc then y j₀ else (y j₀)⁻¹
      have hz_ge2 : (2 : ℝ) ≤ z := le_trans hz₀_ge2 hz0
      have hz_pos : 0 < z := by linarith
      have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
      have hs_ge1 : 1 ≤ s := le_trans (by exact_mod_cast hs₀_ge1) hs0
      -- Log-bounds on every `y j`: `(α j - 2 / q) * log z ≤ log (y j) ≤ (α j + 2 / q) * log z`.
      have hlog_y : ∀ j : Fin m,
          (α j - 2 / (q : ℝ)) * Real.log z ≤ Real.log (y j) ∧
          Real.log (y j) ≤ (α j + 2 / (q : ℝ)) * Real.log z := by
        intro j
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
        have h1 : Real.log (z ^ aBr j) ≤ Real.log (y j ^ q) :=
          Real.log_le_log (zpow_pos hz_pos _) (hbr j).1
        have h2 : Real.log (y j ^ q) ≤ Real.log (z ^ bBr j) :=
          Real.log_le_log (pow_pos (hy j) _) (hbr j).2
        rw [Real.log_zpow, Real.log_pow] at h1 h2
        have h1' : ((aBr j : ℝ) / (q : ℝ)) * Real.log z ≤ Real.log (y j) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hqR]; linarith
        have h2' : Real.log (y j) ≤ ((bBr j : ℝ) / (q : ℝ)) * Real.log z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hqR]; linarith
        exact ⟨le_trans (mul_le_mul_of_nonneg_right (hbr_strict j).2.1 hlogz_nn) h1',
               le_trans h2' (mul_le_mul_of_nonneg_right (hbr_strict j).2.2 hlogz_nn)⟩
      -- Log-bounds on any monomial `∏ j, y j ^ e j` with `∑ j, e j ≤ Emax`.
      have hlog_mon : ∀ e : Fin m → ℕ, (∑ j : Fin m, e j) ≤ Emax →
          (Real.log (baseVal e) / Real.log lam - 2 * (Emax : ℝ) / (q : ℝ)) * Real.log z ≤
            Real.log (∏ j : Fin m, y j ^ e j) ∧
          Real.log (∏ j : Fin m, y j ^ e j) ≤
            (Real.log (baseVal e) / Real.log lam + 2 * (Emax : ℝ) / (q : ℝ)) * Real.log z := by
        intro e he
        have hlog_prod_y : Real.log (∏ j : Fin m, y j ^ e j) =
            ∑ j : Fin m, (e j : ℝ) * Real.log (y j) := by
          rw [Real.log_prod fun j _ ↦ (pow_pos (hy j) _).ne']
          refine Finset.sum_congr rfl fun j _ ↦ Real.log_pow _ _
        have hlog_base : Real.log (baseVal e) / Real.log lam = ∑ j : Fin m, (e j : ℝ) * α j := by
          simp only [baseVal, α]
          rw [Real.log_prod fun j _ ↦ (pow_pos (hρ j) _).ne', Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_pow, mul_div_assoc]
        have hsum_e : (∑ j : Fin m, (e j : ℝ)) ≤ (Emax : ℝ) := by exact_mod_cast he
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
        rw [hlog_prod_y, hlog_base]
        constructor
        · calc (∑ j, (e j : ℝ) * α j - 2 * (Emax : ℝ) / (q : ℝ)) * Real.log z
              ≤ (∑ j, (e j : ℝ) * α j - 2 * (∑ j, (e j : ℝ)) / (q : ℝ)) * Real.log z := by
                refine mul_le_mul_of_nonneg_right ?_ hlogz_nn
                have : 2 * (∑ j, (e j : ℝ)) / (q : ℝ) ≤ 2 * (Emax : ℝ) / (q : ℝ) := by gcongr
                linarith
            _ = ∑ j, (e j : ℝ) * ((α j - 2 / (q : ℝ)) * Real.log z) := by
                rw [sub_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_mul,
                  ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ ≤ ∑ j, (e j : ℝ) * Real.log (y j) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hlog_y j).1 (Nat.cast_nonneg _)
        · calc ∑ j, (e j : ℝ) * Real.log (y j)
              ≤ ∑ j, (e j : ℝ) * ((α j + 2 / (q : ℝ)) * Real.log z) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hlog_y j).2 (Nat.cast_nonneg _)
            _ = (∑ j, (e j : ℝ) * α j + 2 * (∑ j, (e j : ℝ)) / (q : ℝ)) * Real.log z := by
                rw [add_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_mul,
                  ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ ≤ (∑ j, (e j : ℝ) * α j + 2 * (Emax : ℝ) / (q : ℝ)) * Real.log z := by
                refine mul_le_mul_of_nonneg_right ?_ hlogz_nn
                have : 2 * (∑ j, (e j : ℝ)) / (q : ℝ) ≤ 2 * (Emax : ℝ) / (q : ℝ) := by gcongr
                linarith
      rw [hcollapse L hy hBy s]
      constructor
      · intro hne
        let bmax := (nzBaseSet L).max' hne
        have hbmax_mem : bmax ∈ nzBaseSet L := Finset.max'_mem _ hne
        have hbmax_base : bmax ∈ baseSet L := (Finset.mem_filter.mp hbmax_mem).1
        have hMmax_pos : 0 < ∏ j : Fin m, y j ^ repExp L bmax j :=
          Finset.prod_pos fun j _ ↦ pow_pos (hy j) _
        have hMmax_deg : (∑ j : Fin m, repExp L bmax j) ≤ Emax := by
          obtain ⟨_, t, htL, ht_eq⟩ := hrep_spec L bmax hbmax_base
          rw [← ht_eq]; exact hEmax_ge L hL t htL
        -- Ratio bound `M_b(y) / M_{bmax}(y) ≤ z ^ (-(γ / 2))` for every `b ∈ erase bmax`.
        have hratio : ∀ b ∈ (nzBaseSet L).erase bmax,
            (∏ j : Fin m, y j ^ repExp L b j) / (∏ j : Fin m, y j ^ repExp L bmax j) ≤
              z ^ (-(γ / 2)) := by
          intro b hb
          have hb_base : b ∈ baseSet L := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1
          have hb_deg : (∑ j : Fin m, repExp L b j) ≤ Emax := by
            obtain ⟨_, t, htL, ht_eq⟩ := hrep_spec L b hb_base
            rw [← ht_eq]; exact hEmax_ge L hL t htL
          have hb_mon_pos : 0 < ∏ j : Fin m, y j ^ repExp L b j :=
            Finset.prod_pos fun j _ ↦ pow_pos (hy j) _
          have hlog_b := (hlog_mon (repExp L b) hb_deg).2
          have hlog_m := (hlog_mon (repExp L bmax) hMmax_deg).1
          rw [(hrep_spec L b hb_base).1] at hlog_b
          rw [(hrep_spec L bmax hbmax_base).1] at hlog_m
          have hgap := hγ_le L hL hne b hb
          have hdiff : Real.log ((∏ j : Fin m, y j ^ repExp L b j) /
              (∏ j : Fin m, y j ^ repExp L bmax j)) ≤ Real.log z * (-(γ / 2)) := by
            rw [Real.log_div hb_mon_pos.ne' hMmax_pos.ne']
            have h1 : Real.log b / Real.log lam - Real.log bmax / Real.log lam ≤ -γ := by
              change γ ≤ (Real.log bmax - Real.log b) / Real.log lam at hgap
              have hneg : Real.log b / Real.log lam - Real.log bmax / Real.log lam =
                  -((Real.log bmax - Real.log b) / Real.log lam) := by ring
              linarith
            have h2 : (Real.log b / Real.log lam + 2 * (Emax : ℝ) / (q : ℝ)) -
                (Real.log bmax / Real.log lam - 2 * (Emax : ℝ) / (q : ℝ)) ≤ -(γ / 2) := by
              have : 2 * (Emax : ℝ) / (q : ℝ) + 2 * (Emax : ℝ) / (q : ℝ) =
                  (4 * (Emax : ℝ)) / (q : ℝ) := by ring
              linarith
            calc Real.log (∏ j, y j ^ repExp L b j) - Real.log (∏ j, y j ^ repExp L bmax j)
                ≤ ((Real.log b / Real.log lam + 2 * (Emax : ℝ) / (q : ℝ)) -
                    (Real.log bmax / Real.log lam - 2 * (Emax : ℝ) / (q : ℝ))) * Real.log z := by
                  linarith
              _ ≤ (-(γ / 2)) * Real.log z := mul_le_mul_of_nonneg_right h2 hlogz_nn
              _ = Real.log z * (-(γ / 2)) := mul_comm _ _
          rw [Real.rpow_def_of_pos hz_pos]
          calc (∏ j, y j ^ repExp L b j) / (∏ j, y j ^ repExp L bmax j)
              = Real.exp (Real.log ((∏ j, y j ^ repExp L b j) /
                  (∏ j, y j ^ repExp L bmax j))) :=
                (Real.exp_log (div_pos hb_mon_pos hMmax_pos)).symm
            _ ≤ Real.exp (Real.log z * (-(γ / 2))) := Real.exp_le_exp.mpr hdiff
        -- Bound `s ^ Dmax ≤ z ^ (γ / 4)`.
        have hsDmax : s ^ Dmax ≤ z ^ (γ / 4) := by
          have hlog_sK : (K : ℝ) * Real.log s ≤ Real.log z := by
            have := Real.log_le_log (pow_pos (by linarith) K) hsk
            rwa [Real.log_pow] at this
          have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
          have hlog_s : Real.log s ≤ Real.log z / (K : ℝ) :=
            (le_div_iff₀ hK_R).mpr (by linarith)
          have hlog_sD : Real.log (s ^ Dmax) ≤ Real.log z * (γ / 4) := by
            rw [Real.log_pow]
            calc (Dmax : ℝ) * Real.log s ≤ (Dmax : ℝ) * (Real.log z / (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_s (Nat.cast_nonneg _)
              _ = ((Dmax : ℝ) / (K : ℝ)) * Real.log z := by ring
              _ ≤ (γ / 4) * Real.log z := mul_le_mul_of_nonneg_right hK_bound hlogz_nn
              _ = Real.log z * (γ / 4) := mul_comm _ _
          rw [Real.rpow_def_of_pos hz_pos]
          calc s ^ Dmax = Real.exp (Real.log (s ^ Dmax)) :=
                (Real.exp_log (pow_pos (by linarith) _)).symm
            _ ≤ Real.exp (Real.log z * (γ / 4)) := Real.exp_le_exp.mpr hlog_sD
        -- Total tail divided by `M_{bmax}` is `< 1 / 4`.
        have htail_small : |∑ b ∈ (nzBaseSet L).erase bmax,
            Polynomial.aeval s (polyForBase L b) *
              ((∏ j : Fin m, y j ^ repExp L b j) / (∏ j : Fin m, y j ^ repExp L bmax j))| <
            (1 / 4 : ℝ) := by
          have hterm : ∀ b ∈ (nzBaseSet L).erase bmax,
              |Polynomial.aeval s (polyForBase L b) *
                ((∏ j, y j ^ repExp L b j) / (∏ j, y j ^ repExp L bmax j))| ≤
              coeffSum (polyForBase L b) * z ^ (-(γ / 4)) := by
            intro b hb
            have hdeg := hDmax_ge L hL b
            have hpb : |Polynomial.aeval s (polyForBase L b)| ≤
                coeffSum (polyForBase L b) * z ^ (γ / 4) :=
              le_trans (abs_aeval_int_poly_le _ hs_ge1) (mul_le_mul_of_nonneg_left
                (le_trans (pow_le_pow_right₀ hs_ge1 hdeg) hsDmax)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            have hrat := hratio b hb
            have hrat_nn : 0 ≤ (∏ j, y j ^ repExp L b j) / (∏ j, y j ^ repExp L bmax j) :=
              div_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hy j).le _) hMmax_pos.le
            rw [abs_mul, abs_of_nonneg hrat_nn]
            calc |Polynomial.aeval s (polyForBase L b)| *
                  ((∏ j, y j ^ repExp L b j) / (∏ j, y j ^ repExp L bmax j))
                ≤ (coeffSum (polyForBase L b) * z ^ (γ / 4)) * z ^ (-(γ / 2)) :=
                  mul_le_mul hpb hrat hrat_nn (by
                    have : 0 ≤ coeffSum (polyForBase L b) :=
                      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                    have : 0 ≤ z ^ (γ / 4) := (Real.rpow_pos_of_pos hz_pos _).le
                    positivity)
              _ = coeffSum (polyForBase L b) * (z ^ (γ / 4) * z ^ (-(γ / 2))) := by ring
              _ = coeffSum (polyForBase L b) * z ^ (-(γ / 4)) := by
                  rw [← Real.rpow_add hz_pos]
                  congr 2; ring
          have hz_rpow_gt : 4 * Cmax < z ^ (γ / 4) :=
            lt_of_lt_of_le hz₀_dom (Real.rpow_le_rpow (by linarith) hz0 (by linarith))
          have hC_tail_le : ∑ b ∈ (nzBaseSet L).erase bmax, coeffSum (polyForBase L b) ≤ Cmax :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun b _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hCmax_ge L hL)
          have hpos_rpow : 0 < z ^ (γ / 4) := Real.rpow_pos_of_pos hz_pos _
          calc |∑ b ∈ (nzBaseSet L).erase bmax, Polynomial.aeval s (polyForBase L b) *
                ((∏ j, y j ^ repExp L b j) / (∏ j, y j ^ repExp L bmax j))|
              ≤ ∑ b ∈ (nzBaseSet L).erase bmax, |Polynomial.aeval s (polyForBase L b) *
                ((∏ j, y j ^ repExp L b j) / (∏ j, y j ^ repExp L bmax j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ (nzBaseSet L).erase bmax, coeffSum (polyForBase L b) * z ^ (-(γ / 4)) :=
                Finset.sum_le_sum hterm
            _ = (∑ b ∈ (nzBaseSet L).erase bmax, coeffSum (polyForBase L b)) * z ^ (-(γ / 4)) := by
                rw [← Finset.sum_mul]
            _ ≤ Cmax * z ^ (-(γ / 4)) :=
                mul_le_mul_of_nonneg_right hC_tail_le (Real.rpow_pos_of_pos hz_pos _).le
            _ = Cmax / z ^ (γ / 4) := by rw [Real.rpow_neg hz_pos.le, ← div_eq_mul_inv]
            _ < 1 / 4 := by
                rw [div_lt_div_iff₀ hpos_rpow (by norm_num : (0 : ℝ) < 4)]
                linarith
        -- Factor out `M_{bmax}(y) > 0` and apply dominance of `polyForBase L bmax` at `s ≥ s_dom`.
        have hfactor : (∑ b ∈ nzBaseSet L,
            Polynomial.aeval s (polyForBase L b) * ∏ j : Fin m, y j ^ repExp L b j) =
            (∏ j : Fin m, y j ^ repExp L bmax j) *
              (Polynomial.aeval s (polyForBase L bmax) +
                ∑ b ∈ (nzBaseSet L).erase bmax, Polynomial.aeval s (polyForBase L b) *
                  ((∏ j : Fin m, y j ^ repExp L b j) / (∏ j : Fin m, y j ^ repExp L bmax j))) := by
          rw [← Finset.add_sum_erase _ _ hbmax_mem, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            field_simp [hMmax_pos.ne']
        rw [hfactor]
        obtain ⟨hlead_abs, hlead_pos, hlead_neg⟩ :=
          hs_dom_spec L hL hne s (le_trans (by exact_mod_cast le_max_right s_inv s_dom) hs0)
        have htail_ab := abs_lt.mp htail_small
        refine ⟨fun hlc ↦ ?_, fun hlc ↦ ?_⟩
        · have hp := hlead_pos hlc
          rw [abs_of_pos hp] at hlead_abs
          exact mul_pos hMmax_pos (by linarith)
        · have hn := hlead_neg hlc
          rw [abs_of_neg hn] at hlead_abs
          exact mul_neg_of_pos_of_neg hMmax_pos (by linarith)
      · intro hempty
        rw [hempty, Finset.sum_empty]
    obtain ⟨N₁, hN₁⟩ := henter
    refine ⟨φW, ⟨N₁, hN₁⟩, hstep, fun y s hW ↦ ?_⟩
    let nStar : ℕ := max N₀ N₁
    have hnStar_W : RealizeOR φW (Fin.snoc (fun j ↦ ρ j ^ nStar) (nStar : ℝ)) :=
      hN₁ nStar (le_max_right _ _)
    have hiff := realizeOR_iff_of_same_atom_signs hψ
      (y₁ := y) (y₂ := fun j ↦ ρ j ^ nStar) (s₁ := s) (s₂ := (nStar : ℝ)) fun L hL ↦ by
        obtain ⟨h1, h1z⟩ := hconst_sign L hL y s hW
        obtain ⟨h2, h2z⟩ := hconst_sign L hL (fun j ↦ ρ j ^ nStar) (nStar : ℝ) hnStar_W
        by_cases hne : (nzBaseSet L).Nonempty
        · have hp_ne : polyForBase L ((nzBaseSet L).max' hne) ≠ 0 :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          rcases lt_or_gt_of_ne (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) with hneg | hpos
          · have ha := (h1 hne).2 hneg; have hb := (h2 hne).2 hneg
            exact ⟨by simp [ha.ne, hb.ne], by simp [not_le.mpr ha, not_le.mpr hb]⟩
          · have ha := (h1 hne).1 hpos; have hb := (h2 hne).1 hpos
            exact ⟨by simp [ha.ne', hb.ne'], by simp [ha.le, hb.le]⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [h1z hne, h2z hne]
          simp
    rw [hiff]
    exact hN₀ nStar (le_max_left _ _)


end

end Papers.arxiv_2410_13053
