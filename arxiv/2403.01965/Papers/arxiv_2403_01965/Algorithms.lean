module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Algorithm1
public import Papers.arxiv_2403_01965.BitComplexityBounds
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.HittingSetAndLLL
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 and Main Theorems (`arXiv:2403.01965`, §5.2 & §1.1)

This module completes the formalization of `arXiv:2403.01965`:

- **Formula operations and bit-complexity bounds**: `shiftLastVarFormula` (`x ↦ x + α · y`),
  `scaleFormula` (`c · F`), and `spFormulaBitComplexity_derivLastFormula_le`.
- **Monicization under linear shifts**: `coeff_lastVariableEquiv_shiftLastVar_top`,
  `eval_hom_top_eq_coeff_evalPrefixPoly_zero`, `monic_rescale_iteratedLastVarDeriv_shiftLastVar`,
  and `specializeLast_zero_shiftLastVar`.
- **Algorithm 2 (`candidateListAll`, `algo:all-irreducible-factors`, L488–524)**: outer hitting set
  for `Hom_D(f)`, linear shift `x ↦ x + α · y`, `y`-derivative loop reducing multiplicity to 1,
  invocations of Algorithm 1 (`candidateListMultOnePairs`), and final substitution `y = 0`.
- **Theorem 3.3 (`analysis_algorithm_all_factors`, `thm:analysis-of-algorithm-for-all-factors`,
  L528–543)** and **Theorem 1.1 (`main_theorem` for `SPFormula`, `main_theorem_circuit` for
  `SPCircuit.IsSimple`, `thm:intro:main`, L137–146)**.
- **Unconditional non-degenerate non-vacuity witnesses** (`nonvacuity_algorithm1`,
  `nonvacuity_main_theorem`) instantiated on `f(x, y) = (y ^ 2 + x + 1) * (y + x + 2) ^ 2`.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Formula substitution, scaling, and bit-complexity helpers -/

private theorem spFormulaConstBit_substFormula_le {n m B_G : ℕ} {G : Fin n → SPFormula ℚ m}
    (hG : ∀ i, spFormulaConstBit (G i) ≤ B_G) (F : SPFormula ℚ n) :
    spFormulaConstBit (SPFormula.substFormula G F) ≤ spFormulaConstBit F + F.nodeCount * B_G := by
  induction F with
  | input i =>
    simpa [SPFormula.substFormula, spFormulaConstBit_input] using hG i
  | gate op args ih =>
    simp only [SPFormula.substFormula, Formula.gate_bind, Formula.nodeCount_gate] at ih ⊢
    cases op with
    | add k c =>
      simp only [spFormulaConstBit_add]
      calc (∑ j, ratBitComplexity (c j)) + ∑ j, spFormulaConstBit ((args j).bind G)
          ≤ (∑ j, ratBitComplexity (c j)) +
              ∑ j, (spFormulaConstBit (args j) + (args j).nodeCount * B_G) :=
            Nat.add_le_add_left (sum_le_sum fun j _ => ih j) _
        _ = (∑ j, ratBitComplexity (c j)) + (∑ j, spFormulaConstBit (args j)) +
              (∑ j, (args j).nodeCount) * B_G := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Nat.add_assoc]
        _ ≤ (∑ j, ratBitComplexity (c j)) + (∑ j, spFormulaConstBit (args j)) +
              ((∑ j, (args j).nodeCount) + 1) * B_G := by
            rw [add_mul, one_mul]; omega
    | mul k =>
      simp only [spFormulaConstBit_mul]
      calc ∑ j, spFormulaConstBit ((args j).bind G)
          ≤ ∑ j, (spFormulaConstBit (args j) + (args j).nodeCount * B_G) :=
            sum_le_sum fun j _ => ih j
        _ = (∑ j, spFormulaConstBit (args j)) + (∑ j, (args j).nodeCount) * B_G := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ j, spFormulaConstBit (args j)) + ((∑ j, (args j).nodeCount) + 1) * B_G := by
            rw [add_mul, one_mul]; omega
    | const a =>
      simp only [spFormulaConstBit_gate_const]
      omega

/-- Substitute `x_i ↦ x_i + α_i · y` inside an `SPFormula ℚ n`, producing an `SPFormula ℚ (n + 1)`
of the same product-depth and at most `3 * F.nodeCount` nodes. -/
def shiftLastVarFormula {n : ℕ} (α : Fin n → ℚ) (F : SPFormula ℚ n) : SPFormula ℚ (n + 1) :=
  SPFormula.substFormula
    (fun i => SPFormula.add ![1, α i] ![.input i.castSucc, .input (Fin.last n)]) F

theorem polynomial_shiftLastVarFormula {n : ℕ} (α : Fin n → ℚ) (F : SPFormula ℚ n) :
    (shiftLastVarFormula α F).polynomial = shiftLastVar α F.polynomial := by
  have h : aeval (fun i : Fin n =>
      (SPFormula.add ![1, α i] ![.input i.castSucc, .input (Fin.last n)]).polynomial) =
      shiftLastVar α := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Fin.sum_univ_two, shiftLastVar_X]
  rw [shiftLastVarFormula, SPFormula.polynomial_substFormula, h]

theorem productDepth_shiftLastVarFormula_le {n : ℕ} (α : Fin n → ℚ) (F : SPFormula ℚ n) :
    (shiftLastVarFormula α F).productDepth ≤ F.productDepth := by
  refine (SPFormula.productDepth_substFormula_le (B := 0) (fun i => ?_) F).trans_eq (add_zero _)
  rw [SPFormula.productDepth_add]
  exact Finset.sup_le fun j _ => by fin_cases j <;> simp

theorem nodeCount_shiftLastVarFormula_le {n : ℕ} (α : Fin n → ℚ) (F : SPFormula ℚ n) :
    (shiftLastVarFormula α F).nodeCount ≤ 3 * F.nodeCount := by
  have h1 := SPFormula.nodeCount_substFormula_le (S := 3) (G := fun i : Fin n =>
    SPFormula.add ![1, α i] ![.input i.castSucc, .input (Fin.last n)])
    (fun i => by simp [Fin.sum_univ_two]) (by norm_num) F
  rw [mul_comm] at h1
  exact h1

theorem spFormulaBitComplexity_shiftLastVarFormula_le {n B_α : ℕ} {α : Fin n → ℚ}
    (hα : ∀ i, ratBitComplexity (α i) ≤ B_α) (F : SPFormula ℚ n) :
    spFormulaBitComplexity (shiftLastVarFormula α F) ≤
      spFormulaBitComplexity F + F.nodeCount * (B_α + 5) := by
  have hcb : ∀ i : Fin n,
      spFormulaConstBit (SPFormula.add ![1, α i] ![.input i.castSucc, .input (Fin.last n)]) ≤
        B_α + 3 := by
    intro i
    simp only [spFormulaConstBit_add, spFormulaConstBit_input, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    have h1 : ratBitComplexity (1 : ℚ) = 3 := ratBitComplexity_one
    have hi := hα i
    omega
  have hc : spFormulaConstBit (shiftLastVarFormula α F) ≤
      spFormulaConstBit F + F.nodeCount * (B_α + 3) :=
    spFormulaConstBit_substFormula_le hcb F
  have hn := nodeCount_shiftLastVarFormula_le α F
  simp only [spFormulaBitComplexity_eq_add] at *
  have hmul : F.nodeCount * (B_α + 5) = 2 * F.nodeCount + F.nodeCount * (B_α + 3) := by ring
  omega

/-- Scale an `SPFormula` by a rational scalar `c` with one top sum gate. -/
def scaleFormula {n : ℕ} (c : ℚ) (F : SPFormula ℚ n) : SPFormula ℚ n :=
  SPFormula.add ![c] ![F]

theorem polynomial_scaleFormula {n : ℕ} (c : ℚ) (F : SPFormula ℚ n) :
    (scaleFormula c F).polynomial = C c * F.polynomial := by
  simp [scaleFormula]

theorem productDepth_scaleFormula {n : ℕ} (c : ℚ) (F : SPFormula ℚ n) :
    (scaleFormula c F).productDepth = F.productDepth := by
  rw [scaleFormula, SPFormula.productDepth_add]
  apply le_antisymm
  · exact Finset.sup_le fun j _ => by fin_cases j; exact le_rfl
  · exact Finset.le_sup (f := fun j : Fin 1 => (![F] j).productDepth) (mem_univ (0 : Fin 1))

theorem nodeCount_scaleFormula {n : ℕ} (c : ℚ) (F : SPFormula ℚ n) :
    (scaleFormula c F).nodeCount = F.nodeCount + 1 := by
  simp [scaleFormula]

theorem spFormulaBitComplexity_scaleFormula {n : ℕ} (c : ℚ) (F : SPFormula ℚ n) :
    spFormulaBitComplexity (scaleFormula c F) =
      spFormulaBitComplexity F + ratBitComplexity c + 1 := by
  simp only [spFormulaBitComplexity_eq_add]
  rw [nodeCount_scaleFormula, scaleFormula, spFormulaConstBit_add]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
  omega

private theorem factorial_le_two_pow_mul_succ (r : ℕ) : r.factorial ≤ 2 ^ (r * (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ]
    have h1 : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
    calc (r + 1) * r.factorial
        ≤ 2 ^ (r + 1) * 2 ^ (r * (r + 1)) := Nat.mul_le_mul h1 ih
      _ = 2 ^ ((r + 1) + r * (r + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((r + 1) * (r + 1 + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)

theorem spFormulaBitComplexity_derivLastFormula_le {n r d : ℕ} (hrd : r ≤ d)
    (F : SPFormula ℚ (n + 1)) :
    spFormulaBitComplexity (derivLastFormula r d F) ≤
      (d + 1) * (spFormulaBitComplexity F + F.nodeCount * (d + 11) +
        (6 * d ^ 2 + 14 * d + 25)) + 1 := by
  have hcoeff : ∀ j ∈ range (d + 1),
      ratBitComplexity ((r.factorial : ℚ) * lagrangeCoeff ℚ d r j) ≤
        6 * d ^ 2 + 14 * d + 25 := by
    intro j hj
    have hfac_log : Nat.log 2 r.factorial ≤ r * (r + 1) :=
      (Nat.log_mono_right (factorial_le_two_pow_mul_succ r)).trans_eq (Nat.log_pow one_lt_two _)
    have hfac_bit : ratBitComplexity (r.factorial : ℚ) ≤ d * (d + 1) + 3 := by
      rw [ratBitComplexity_natCast]
      have : r * (r + 1) ≤ d * (d + 1) := Nat.mul_le_mul hrd (Nat.succ_le_succ hrd)
      omega
    have hlag := ratBitComplexity_lagrangeCoeff_le d r j hj
    have hmul := ratBitComplexity_mul_le (r.factorial : ℚ) (lagrangeCoeff ℚ d r j)
    nlinarith
  have hshift_cb : ∀ j ∈ range (d + 1), ∀ i : Fin (n + 1),
      spFormulaConstBit (shiftLastInput (j : ℚ) i) ≤ d + 9 := by
    intro j hj i
    have hj_le : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [shiftLastInput_last]
      simp only [spFormulaConstBit_add, spFormulaConstBit_input, spFormulaConstBit_const,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
      have h1 : ratBitComplexity (1 : ℚ) = 3 := ratBitComplexity_one
      rw [ratBitComplexity_natCast, h1]
      have hlog : Nat.log 2 j ≤ d := (Nat.log_le_self 2 j).trans hj_le
      omega
    · rw [shiftLastInput_castSucc]
      simp [spFormulaConstBit_input]
  have hnc := nodeCount_derivLastFormula_le r d F
  have hcb : spFormulaConstBit (derivLastFormula r d F) ≤
      (d + 1) * (6 * d ^ 2 + 14 * d + 25 + spFormulaConstBit F + F.nodeCount * (d + 9)) := by
    rw [spFormulaConstBit_derivLastFormula]
    have h1 : ∑ j ∈ range (d + 1),
        ratBitComplexity ((r.factorial : ℚ) * lagrangeCoeff ℚ d r j) ≤
        (d + 1) * (6 * d ^ 2 + 14 * d + 25) :=
      (sum_le_sum hcoeff).trans (by simp [sum_const, smul_eq_mul])
    have h2 : ∑ j ∈ range (d + 1),
        spFormulaConstBit (SPFormula.substFormula (shiftLastInput (j : ℚ)) F) ≤
        (d + 1) * (spFormulaConstBit F + F.nodeCount * (d + 9)) := by
      refine (sum_le_sum fun j hj =>
        spFormulaConstBit_substFormula_le (hshift_cb j hj) F).trans ?_
      simp [sum_const, smul_eq_mul]
    nlinarith
  simp only [spFormulaBitComplexity_eq_add] at *
  nlinarith

/-! ### Algebraic properties of `shiftLastVar α f` -/

theorem specializeLast_zero_shiftLastVar {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F)
    (g : MvPolynomial (Fin n) F) :
    specializeLast 0 (shiftLastVar α g) = g := by
  have h : (specializeLast (0 : F)).comp (shiftLastVar α).toRingHom = RingHom.id _ := by
    refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · change specializeLast (0 : F) (shiftLastVar α (C c)) = C c
      rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, specializeLast_apply,
        lastVariableEquiv_C, Polynomial.eval_C]
      rfl
    · simp [shiftLastVar_X]
  exact RingHom.congr_fun h g

private theorem totalDegree_sum_le' {K : Type*} [CommSemiring K] {ι σ : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ K) (D : ℕ) (hg : ∀ i ∈ t, (g i).totalDegree ≤ D) :
    (∑ i ∈ t, g i).totalDegree ≤ D := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (hg a (mem_insert_self a t)) (ih fun i hi => hg i (mem_insert_of_mem hi)))

private theorem totalDegree_prod_le' {K : Type*} [CommSemiring K] {ι σ : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ K) :
    (∏ i ∈ t, g i).totalDegree ≤ ∑ i ∈ t, (g i).totalDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_pow_le' {K : Type*} [CommSemiring K] {σ : Type*}
    (q : MvPolynomial σ K) (e : ℕ) : (q ^ e).totalDegree ≤ e * q.totalDegree := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private theorem shiftLastVar_eq_aeval {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) :
    shiftLastVar α = aeval fun i : Fin n => X i.castSucc + C (α i) * X (Fin.last n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [shiftLastVar_X]

theorem totalDegree_shiftLastVar_le {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F)
    (f : MvPolynomial (Fin n) F) :
    (shiftLastVar α f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [shiftLastVar_eq_aeval, ← f.support_sum_monomial_coeff, map_sum]
  refine totalDegree_sum_le' _ _ _ fun s hs => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have h1 : (s.prod fun i e =>
      (X i.castSucc + C (α i) * X (Fin.last n) : MvPolynomial (Fin (n + 1)) F) ^ e).totalDegree ≤
      s.sum fun _ e => e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (totalDegree_prod_le' _ _).trans (sum_le_sum fun i _ => ?_)
    have hlin : (X i.castSucc + C (α i) * X (Fin.last n) :
        MvPolynomial (Fin (n + 1)) F).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact totalDegree_X_le _
    exact (totalDegree_pow_le' _ _).trans (by nlinarith)
  exact h1.trans (le_totalDegree hs)

private theorem poly_coeff_mul_top {R : Type*} [CommSemiring R] {p q : Polynomial R} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    have hadd : x.1 + x.2 = a + b := mem_antidiagonal.1 hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : b < x.2 := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro hnot; simp at hnot

private theorem poly_pow_deg_and_top {R : Type*} [CommSemiring R] {p : Polynomial R}
    (hp : p.natDegree ≤ 1) (k : ℕ) :
    (p ^ k).natDegree ≤ k ∧ (p ^ k).coeff k = (p.coeff 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
    rw [poly_coeff_mul_top ih.1 hp, ih.2]

private theorem poly_prod_deg_and_top {R ι : Type*} [CommSemiring R] (t : Finset ι)
    (p : ι → Polynomial R) (e : ι → ℕ) (hp : ∀ i ∈ t, (p i).natDegree ≤ e i) :
    (∏ i ∈ t, p i).natDegree ≤ ∑ i ∈ t, e i ∧
      (∏ i ∈ t, p i).coeff (∑ i ∈ t, e i) = ∏ i ∈ t, (p i).coeff (e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_le : (p a).natDegree ≤ e a := hp a (mem_insert_self a t)
    obtain ⟨ht_deg, ht_top⟩ := ih fun i hi => hp i (mem_insert_of_mem hi)
    refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha_le ht_deg), ?_⟩
    rw [poly_coeff_mul_top ha_le ht_deg, ht_top]

/-- The top `y^D` coefficient of `f(x + α · y)` equals the scalar `Hom_D(f)(α)` (§5.2 L536). -/
theorem coeff_lastVariableEquiv_shiftLastVar_top {F : Type*} [Field F] {n D : ℕ}
    (α : Fin n → F) {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ D) :
    (lastVariableEquiv F n (shiftLastVar α f)).coeff D =
      C (eval α (homogeneousComponent D f)) := by
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have hs_le : s.degree ≤ D := (le_totalDegree hs).trans hf
  have hmon : lastVariableEquiv F n (shiftLastVar α (monomial s (f.coeff s))) =
      Polynomial.C (C (f.coeff s)) *
        ∏ i : Fin n, (Polynomial.C (X i) + Polynomial.C (C (α i)) * Polynomial.X) ^ s i := by
    rw [shiftLastVar_eq_aeval, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, lastVariableEquiv_C, map_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, map_add, map_mul, lastVariableEquiv_X_castSucc, lastVariableEquiv_C,
      lastVariableEquiv_X_last]
  have hlin : ∀ i : Fin n,
      (Polynomial.C (X i) + Polynomial.C (C (α i)) * Polynomial.X :
        Polynomial (MvPolynomial (Fin n) F)).natDegree ≤ 1 ∧
      (Polynomial.C (X i) + Polynomial.C (C (α i)) * Polynomial.X :
        Polynomial (MvPolynomial (Fin n) F)).coeff 1 = C (α i) := by
    intro i
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))), ?_⟩
    simp
  obtain ⟨hprod_deg, hprod_top⟩ := poly_prod_deg_and_top univ
    (fun i : Fin n => (Polynomial.C (X i) + Polynomial.C (C (α i)) * Polynomial.X) ^ s i)
    (fun i : Fin n => s i)
    (fun i _ => (poly_pow_deg_and_top (hlin i).1 (s i)).1)
  have hsum_deg : ∑ i : Fin n, s i = s.degree := by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.1 hi)).symm
  rw [hmon, Polynomial.coeff_C_mul]
  split_ifs with hdeg
  · rw [← hdeg, ← hsum_deg, hprod_top]
    have hpow_c : ∏ i : Fin n,
        ((Polynomial.C (X i) + Polynomial.C (C (α i)) * Polynomial.X) ^ s i).coeff (s i) =
        C (∏ i : Fin n, α i ^ s i) := by
      rw [map_prod]
      refine prod_congr rfl fun i _ => ?_
      rw [(poly_pow_deg_and_top (hlin i).1 (s i)).2, (hlin i).2, map_pow]
    rw [hpow_c, ← map_mul, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  · have hlt : s.degree < D := lt_of_le_of_ne hs_le hdeg
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hprod_deg.trans_lt (hsum_deg.symm ▸ hlt)),
      mul_zero]

/-- The top `y^D` coefficient `Hom_D(f)(α)` equals the `D`-th coefficient of the univariate
specialization `f(α · y) = evalPrefixPoly 0 (shiftLastVar α f)`. -/
theorem eval_hom_top_eq_coeff_evalPrefixPoly_zero {F : Type*} [Field F] {n D : ℕ}
    (α : Fin n → F) {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ D) :
    eval α (homogeneousComponent D f) = (evalPrefixPoly 0 (shiftLastVar α f)).coeff D := by
  rw [evalPrefixPoly_eq_map, Polynomial.coeff_map, coeff_lastVariableEquiv_shiftLastVar_top α hf,
    eval_C]

private theorem descFactorial_pos_of_le {D i : ℕ} (hi : i ≤ D) : 0 < Nat.descFactorial D i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ]
    exact Nat.mul_pos (by omega) (ih (by omega))

/-- Rescaling the `i`-th `y`-derivative of `f(x + α · y)` by `(Hom_D(f)(α) · D^{\underline{i}})⁻¹`
yields a polynomial monic in `y` of total degree at most `D`. -/
theorem monic_rescale_iteratedLastVarDeriv_shiftLastVar {F : Type*} [Field F] [CharZero F]
    {n D i : ℕ} (α : Fin n → F) {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ D)
    (hi : i < D) (htop : eval α (homogeneousComponent D f) ≠ 0) :
    let c := (eval α (homogeneousComponent D f) * (Nat.descFactorial D i : F))⁻¹
    (lastVariableEquiv F n (C c * iteratedLastVarDeriv i (shiftLastVar α f))).Monic ∧
      (C c * iteratedLastVarDeriv i (shiftLastVar α f)).totalDegree ≤ D := by
  intro c
  set P := lastVariableEquiv F n (shiftLastVar α f)
  have hPdeg_le : P.natDegree ≤ D := by
    rw [natDegree_lastVariableEquiv]
    exact (degreeOf_le_totalDegree _ _).trans ((totalDegree_shiftLastVar_le α f).trans hf)
  have hPtop : P.coeff D = C (eval α (homogeneousComponent D f)) :=
    coeff_lastVariableEquiv_shiftLastVar_top α hf
  set Q := Polynomial.derivative^[i] P
  have hQdeg_le : Q.natDegree ≤ D - i :=
    (Polynomial.natDegree_iterate_derivative P i).trans (Nat.sub_le_sub_right hPdeg_le i)
  have hQtop : Q.coeff (D - i) = C (eval α (homogeneousComponent D f) *
      (Nat.descFactorial D i : F)) := by
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (by omega), hPtop, nsmul_eq_mul,
      ← C_eq_natCast, map_mul, mul_comm]
  have hdenom_ne : eval α (homogeneousComponent D f) * (Nat.descFactorial D i : F) ≠ 0 :=
    mul_ne_zero htop (Nat.cast_ne_zero.2 (descFactorial_pos_of_le (by omega)).ne')
  have hQtop_ne : Q.coeff (D - i) ≠ 0 := by
    rw [hQtop]; exact C_ne_zero.2 hdenom_ne
  have hQdeg : Q.natDegree = D - i :=
    le_antisymm hQdeg_le (Polynomial.le_natDegree_of_ne_zero hQtop_ne)
  have hscale_eq : lastVariableEquiv F n (C c * iteratedLastVarDeriv i (shiftLastVar α f)) =
      Polynomial.C (C c) * Q := by
    rw [map_mul, lastVariableEquiv_C, lastVariableEquiv_iteratedLastVarDeriv]
  refine ⟨?_, ?_⟩
  · rw [hscale_eq]
    have hdeg_sc : (Polynomial.C (C c) * Q).natDegree = D - i := by
      apply le_antisymm
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hQdeg.le
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_C_mul, hQtop, ← map_mul, inv_mul_cancel₀ hdenom_ne, map_one]
        exact one_ne_zero
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_sc, Polynomial.coeff_C_mul, hQtop,
      ← map_mul, inv_mul_cancel₀ hdenom_ne, map_one]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have hderiv_deg : ∀ p : MvPolynomial (Fin (n + 1)) F,
        (lastVarDeriv p).totalDegree ≤ p.totalDegree := by
      intro p
      conv_lhs => rw [← p.support_sum_monomial_coeff]
      have hmap_sum : lastVarDeriv (∑ s ∈ p.support, monomial s (p.coeff s)) =
          ∑ s ∈ p.support, lastVarDeriv (monomial s (p.coeff s)) :=
        (lastVariableEquiv F n).injective (by
          simp only [lastVariableEquiv_lastVarDeriv, map_sum])
      rw [hmap_sum]
      refine totalDegree_sum_le' _ _ _ fun s hs => ?_
      have hmon : monomial s (p.coeff s) =
          C (p.coeff s) * (∏ j : Fin n, X j.castSucc ^ s j.castSucc) *
            X (Fin.last n) ^ s (Fin.last n) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc,
          mul_assoc]
      have hprod : (∏ j : Fin n, lastVariableEquiv F n (X j.castSucc ^ s j.castSucc)) =
          Polynomial.C (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ s j.castSucc) := by
        rw [map_prod]
        refine prod_congr rfl fun j _ => ?_
        rw [map_pow, lastVariableEquiv_X_castSucc, map_pow]
      have hder_mon : lastVarDeriv (monomial s (p.coeff s)) =
          C (p.coeff s * (s (Fin.last n) : F)) *
            (∏ j : Fin n, X j.castSucc ^ s j.castSucc) *
            X (Fin.last n) ^ (s (Fin.last n) - 1) := by
        apply (lastVariableEquiv F n).injective
        rw [lastVariableEquiv_lastVarDeriv, hmon]
        have hLHS : lastVariableEquiv F n ((C (p.coeff s) *
            ∏ j : Fin n, X j.castSucc ^ s j.castSucc) *
            X (Fin.last n) ^ s (Fin.last n)) =
            Polynomial.C (C (p.coeff s) * ∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^
              s j.castSucc) * Polynomial.X ^ s (Fin.last n) := by
          rw [map_mul, map_mul, map_prod, map_pow, lastVariableEquiv_C, lastVariableEquiv_X_last,
            hprod, ← Polynomial.C_mul]
        have hRHS : lastVariableEquiv F n ((C (p.coeff s * (s (Fin.last n) : F)) *
            ∏ j : Fin n, X j.castSucc ^ s j.castSucc) *
            X (Fin.last n) ^ (s (Fin.last n) - 1)) =
            Polynomial.C (C (p.coeff s * (s (Fin.last n) : F)) *
              ∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ s j.castSucc) *
              Polynomial.X ^ (s (Fin.last n) - 1) := by
          rw [map_mul, map_mul, map_prod, map_pow, lastVariableEquiv_C, lastVariableEquiv_X_last,
            hprod, ← Polynomial.C_mul]
        rw [hLHS, hRHS, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        simp only [map_mul, ← C_eq_natCast]
        ring
      rw [hder_mon]
      have hleft : (C (p.coeff s * (s (Fin.last n) : F)) *
          ∏ j : Fin n, (X j.castSucc : MvPolynomial (Fin (n + 1)) F) ^ s j.castSucc).totalDegree ≤
          ∑ j : Fin n, s j.castSucc := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_prod_le' _ _).trans (sum_le_sum fun j _ => ?_)
        exact (totalDegree_pow_le' _ _).trans
          (by have := totalDegree_X_le (R := F) j.castSucc; nlinarith)
      have hright : ((X (Fin.last n) : MvPolynomial (Fin (n + 1)) F) ^
          (s (Fin.last n) - 1)).totalDegree ≤ s (Fin.last n) - 1 :=
        (totalDegree_pow_le' _ _).trans
          (by have := totalDegree_X_le (R := F) (Fin.last n); nlinarith)
      have hsum_le : (∑ j : Fin n, s j.castSucc) + (s (Fin.last n) - 1) ≤
          s.sum fun _ e => e := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
        omega
      exact ((totalDegree_mul _ _).trans (Nat.add_le_add hleft hright)).trans
        (hsum_le.trans (le_totalDegree hs))
    have hiter_deg : ∀ k (p : MvPolynomial (Fin (n + 1)) F),
        (iteratedLastVarDeriv k p).totalDegree ≤ p.totalDegree := by
      intro k
      induction k with
      | zero =>
        intro p
        have h0 : iteratedLastVarDeriv 0 p = p :=
          (lastVariableEquiv F n).injective (by rw [lastVariableEquiv_iteratedLastVarDeriv]; rfl)
        rw [h0]
      | succ k ih =>
        intro p
        have hsucc : iteratedLastVarDeriv (k + 1) p = lastVarDeriv (iteratedLastVarDeriv k p) :=
          (lastVariableEquiv F n).injective (by
            rw [lastVariableEquiv_iteratedLastVarDeriv, lastVariableEquiv_lastVarDeriv,
              lastVariableEquiv_iteratedLastVarDeriv, Function.iterate_succ_apply'])
        rw [hsucc]
        exact (hderiv_deg _).trans (ih p)
    exact (hiter_deg i _).trans ((totalDegree_shiftLastVar_le α f).trans hf)

private theorem homogeneousComponent_mul_top {F : Type*} [Field F] {n d e : ℕ}
    {g q : MvPolynomial (Fin n) F} (hg : g.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    homogeneousComponent (d + e) (g * q) =
      homogeneousComponent d g * homogeneousComponent e q := by
  ext s
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hs : s.degree = d + e
  · rw [ite_eq_left hs]
    refine sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = s := mem_antidiagonal.1 hx
    have hdeg_add : x.1.degree + x.2.degree = d + e := by rw [← map_add, hadd, hs]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = d
    · have h2 : x.2.degree = e := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases hgt1 : d < x.1.degree
      · have hg0 : g.coeff x.1 = 0 := by
          by_contra hne
          have hle := (le_totalDegree (mem_support_iff.2 hne)).trans hg
          have : x.1.degree = x.1.sum fun _ m => m := rfl
          omega
        rw [hg0, zero_mul, ite_eq_right h1, zero_mul]
      · have hgt2 : e < x.2.degree := by omega
        have hq0 : q.coeff x.2 = 0 := by
          by_contra hne
          have hle := (le_totalDegree (mem_support_iff.2 hne)).trans hq
          have : x.2.degree = x.2.sum fun _ m => m := rfl
          omega
        rw [hq0, mul_zero, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right hs]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hadd : x.1 + x.2 = s := mem_antidiagonal.1 hx
    have hdeg_ne : x.1.degree ≠ d ∨ x.2.degree ≠ e := by
      by_contra hboth
      push Not at hboth
      apply hs
      rw [← hadd, map_add, hboth.1, hboth.2]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    rcases hdeg_ne with h1 | h2
    · rw [ite_eq_right h1, zero_mul]
    · rw [ite_eq_right h2, mul_zero]

private theorem totalDegree_pos_of_irreducible {F : Type*} [Field F] {n : ℕ}
    {g : MvPolynomial (Fin n) F} (hg : Irreducible g) : 1 ≤ g.totalDegree := by
  by_contra hlt
  have h0 : g.totalDegree = 0 := by omega
  have hgC : g = C (constantCoeff g) := totalDegree_eq_zero_iff_eq_C.1 h0
  have hc_ne : constantCoeff g ≠ 0 := fun hz => hg.ne_zero (by rw [hgC, hz, map_zero])
  exact hg.not_isUnit (hgC ▸ (isUnit_iff_ne_zero.2 hc_ne).map C)

private theorem exists_max_pow_dvd {F : Type*} [Field F] {n : ℕ}
    {g : MvPolynomial (Fin n) F} (hg_pos : 1 ≤ g.totalDegree) :
    ∀ D : ℕ, ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ D → f ≠ 0 → g ∣ f →
      ∃ k h, 1 ≤ k ∧ k ≤ f.totalDegree ∧ f = g ^ k * h ∧ ¬ g ∣ h := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro f hfD hf0 hdvd
    obtain ⟨q, rfl⟩ := hdvd
    have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [h0, mul_zero])
    have htot := totalDegree_mul_eq_of_isDomain hg0 hq0
    by_cases hq_dvd : g ∣ q
    · have hq_lt : q.totalDegree < D := by omega
      obtain ⟨k, h, hk1, hk_le, hq_eq, hndvd⟩ := ih q.totalDegree hq_lt q le_rfl hq0 hq_dvd
      refine ⟨k + 1, h, by omega, by omega, ?_, hndvd⟩
      rw [hq_eq, pow_succ', mul_assoc]
    · exact ⟨1, q, le_rfl, by omega, by rw [pow_one], hq_dvd⟩

/-! ### Explicit polynomial size and bit-complexity bounds for Algorithm 2 -/

/-- Explicit polynomial upper bound on the circuit size of every candidate output by Algorithm 2. -/
def allFactorsSizeBound (n s D : ℕ) : ℕ :=
  multOneSizeBound n (24 * s * D ^ 3 + 1) D + 1

/-- Explicit polynomial upper bound on the bit-complexity of every candidate output by Algorithm 2.
-/
noncomputable def allFactorsBitBound (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε) (n s D B m : ℕ) : ℕ :=
  let M0 := paddedHittingSetDim Δ hε n ((D + 1) * (2 * s) + 1)
  let B_α := 3 * (M0 + 1) ^ 2 + 3
  let B_sh := B + s * (B_α + 5)
  let B_ctop := (D + 1) * (4 * B_sh + 2 * (3 + 1 + Δ) * (3 * s) + 3)
  let B_c := 2 * B_ctop + 2 * (D * (D + 1) + 3) + 5
  let B_deriv := (D + 1) * (B_sh + 3 * s * (D + 11) + (6 * D ^ 2 + 14 * D + 25)) + 1
  let B_Fi := B_deriv + B_c + 1
  multOneBitBound Δ Δ' hε n (24 * s * D ^ 3 + 1) D B_Fi (3 * m + 1) + 4

/-! ### Algorithm 2 (`algo:all-irreducible-factors`, L488–524) -/

/-- Substitute `0` for the last variable `y` in a rational `(n + 1)`-variable division-free
circuit using `mkConstCircuit n 0`. -/
def substLastZeroRat {n : ℕ} (c : Circuit (arithSignature ℚ) (n + 1) 1) :
    Circuit (arithSignature ℚ) n 1 :=
  c.comp ((Circuit.id (arithSignature ℚ) n).append (mkConstCircuit n (0 : ℚ)))

theorem size_substLastZeroRat {n : ℕ} (c : Circuit (arithSignature ℚ) (n + 1) 1) :
    (substLastZeroRat c).size = c.size + 1 := by
  simp [substLastZeroRat, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    size_mkConstCircuit, Nat.add_comm]

theorem polynomial_substLastZeroRat {n : ℕ} (c : Circuit (arithSignature ℚ) (n + 1) 1) :
    (substLastZeroRat c).polynomial 0 = specializeLast 0 (c.polynomial 0) := by
  rw [specializeLast_apply, eval_lastVariableEquiv, Circuit.aeval_polynomial_mvPolynomial]
  simp only [substLastZeroRat, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.lastCases_last]
    change (Fin.append ((Circuit.id (arithSignature ℚ) n).eval _ _)
      ((mkConstCircuit n (0 : ℚ)).eval _ _)) (Fin.natAdd n (0 : Fin 1)) = C 0
    rw [Fin.append_right]
    exact polynomial_mkConstCircuit n (0 : ℚ)
  · rw [Fin.lastCases_castSucc]
    change (Fin.append ((Circuit.id (arithSignature ℚ) n).eval _ _)
      ((mkConstCircuit n (0 : ℚ)).eval _ _)) (Fin.castAdd 1 k) = X k
    rw [Fin.append_left]
    simp [Circuit.eval_wiring]

theorem computesPoly_substLastZeroRat_ofDivPair {n : ℕ}
    (num : Circuit (arithSignature ℚ) (n + 1) 1) (den : Circuit (arithSignature ℚ) n 1)
    {p : MvPolynomial (Fin (n + 1)) ℚ}
    (h : ComputesPoly (ofDivPair num (den.mapInputs Fin.castSucc)) p) :
    ComputesPoly (ofDivPair (substLastZeroRat num) den) (specializeLast 0 p) := by
  rw [computesPoly_ofDivPair_iff] at h ⊢
  have hdenMap : (den.mapInputs Fin.castSucc).polynomial 0 =
      rename Fin.castSucc (den.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_mapInputs]
    have h1 := Circuit.aeval_polynomial_mvPolynomial den (X ∘ Fin.castSucc) 0
    rw [← rename_eq_aeval] at h1
    exact h1.symm
  have hspecDen : specializeLast 0 ((den.mapInputs Fin.castSucc).polynomial 0) =
      den.polynomial 0 := by
    rw [hdenMap, specializeLast_apply, eval_lastVariableEquiv, aeval_rename]
    have h2 : (Fin.lastCases (C (0 : ℚ)) X ∘ Fin.castSucc : Fin n → MvPolynomial (Fin n) ℚ) = X :=
      funext fun k => by simp
    rw [h2, aeval_X_left_apply]
  refine ⟨?_, ?_⟩
  · intro hd0; exact h.1 (by rw [hdenMap, hd0, map_zero])
  · rw [polynomial_substLastZeroRat, h.2, map_mul, hspecDen]

/-- **Algorithm 2 (`algo:all-irreducible-factors`, L488–524)**: deterministic finite list of
rational division circuits containing (up to nonzero rational scalar multiple) every irreducible
factor of `F_form` computable in product-depth `≤ Δ'` and node count `≤ m`. -/
noncomputable def candidateListAll (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (m D : ℕ) (F_form : SPFormula ℚ n) : Finset (ArithDivCircuit ℚ n) := by
  classical
  let H1 := paddedConstantDepthHittingSet Δ hε n ((D + 1) * (2 * F_form.nodeCount) + 1)
  exact H1.biUnion fun α =>
    let F_sh := shiftLastVarFormula α F_form
    let c_top := (evalPrefixPoly 0 F_sh.polynomial).coeff D
    if c_top ≠ 0 then
      (range D).biUnion fun i =>
        let c := (c_top * (Nat.descFactorial D i : ℚ))⁻¹
        let F_i := scaleFormula c (derivLastFormula i D F_sh)
        (Icc 1 D).biUnion fun d =>
          (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
            ofDivPair (substLastZeroRat p.1) p.2
    else ∅

private theorem bit_substLastZeroRat {n : ℕ} (c : Circuit (arithSignature ℚ) (n + 1) 1) :
    arithCircuitBitComplexity ratBitComplexity (substLastZeroRat c) =
      arithCircuitBitComplexity ratBitComplexity c + 4 := by
  rw [substLastZeroRat, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append,
    bit_mkConstCircuit]
  have hid : arithCircuitBitComplexity ratBitComplexity (Circuit.id (arithSignature ℚ) n) = 0 := rfl
  have h0 : ratBitComplexity (0 : ℚ) = 3 := ratBitComplexity_zero
  omega

private theorem bit_mapInputs_castSucc {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) :
    arithCircuitBitComplexity ratBitComplexity (c.mapInputs Fin.castSucc) =
      arithCircuitBitComplexity ratBitComplexity c := by
  have hprog : ∀ {n₁ n₂ g : ℕ} (f : Fin n₁ → Fin n₂) (pr : Program (arithSignature ℚ) n₁ g),
      (pr.mapInputs f).foldl (fun acc l => acc + arithOpBit ratBitComplexity l.op) 0 =
        pr.foldl (fun acc l => acc + arithOpBit ratBitComplexity l.op) 0 := by
    intro n₁ n₂ g f pr
    induction pr with
    | empty => rfl
    | gate pr l ih => simp [Program.mapInputs, Program.foldl_gate, ih]
  exact hprog Fin.castSucc c.program

/-! ### Theorem 3.3 (`thm:analysis-of-algorithm-for-all-factors`, L528–543) -/

/-- **Theorem 3.3 (`thm:analysis-of-algorithm-for-all-factors`, L528–543)**:
for any nonzero `n`-variate polynomial `f ∈ ℚ[x]` of total degree `D` computed by an `SPFormula`
of product-depth `≤ Δ`, node count `≤ s`, and bit-complexity `≤ B`, Algorithm 2
(`candidateListAll`) outputs a subexponential list `L` of rational division circuits of explicit
polynomial size (`allFactorsSizeBound`) and bit-complexity (`allFactorsBitBound`) such that for
every irreducible factor `g ∣ f` computable in product-depth `≤ Δ'` and node count `≤ m`, `L`
contains a circuit computing `g` (up to nonzero rational scalar multiple). -/
theorem analysis_algorithm_all_factors (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε)
    {n m D s B : ℕ} {F_form : SPFormula ℚ n}
    (hfne : F_form.polynomial ≠ 0) (hfdeg : F_form.polynomial.totalDegree = D)
    (hFΔ : F_form.productDepth ≤ Δ) (hFs : F_form.nodeCount ≤ s)
    (hFB : spFormulaBitComplexity F_form ≤ B) :
    let L := candidateListAll Δ Δ' hε m D F_form
    (∀ C ∈ L, C.size ≤ allFactorsSizeBound n s D ∧
        arithDivCircuitBitComplexity ratBitComplexity C ≤
          allFactorsBitBound Δ Δ' hε n s D B m) ∧
      (L.card : ℝ) ≤ (D : ℝ) ^ 3 *
        2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + ((D + 1) * (2 * s) + 1) : ℕ) : ℝ) ^ ε) *
        2 ^ (((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) +
          11 * (24 * s * D ^ 3 + 1) * (3 * m + 1) * D ^ 5 : ℕ) : ℝ) ^ ε) ∧
      (∀ {g : MvPolynomial (Fin n) ℚ} {G_form : SPFormula ℚ n},
        g ∣ F_form.polynomial →
        Irreducible g →
        G_form.polynomial = g →
        G_form.productDepth ≤ Δ' →
        G_form.nodeCount ≤ m →
        ∃ C ∈ L, ∃ c : ℚ, c ≠ 0 ∧ ComputesPoly C (MvPolynomial.C c * g)) := by
  classical
  intro L
  let S0 := (D + 1) * (2 * F_form.nodeCount) + 1
  let S0_bound := (D + 1) * (2 * s) + 1
  let H1 := paddedConstantDepthHittingSet Δ hε n S0
  obtain ⟨hHit0, hCard0, hBit0⟩ := pit_constant_depth_hitting_set Δ hε n S0
  have hS0_le : S0 ≤ S0_bound := by
    dsimp only [S0, S0_bound]
    have := Nat.mul_le_mul_left (D + 1) (Nat.mul_le_mul_left 2 hFs)
    omega
  have hM0_le : paddedHittingSetDim Δ hε n S0 ≤ paddedHittingSetDim Δ hε n S0_bound :=
    paddedHittingSetDim_mono Δ hε le_rfl hS0_le
  let M0 := paddedHittingSetDim Δ hε n S0_bound
  let B_α := 3 * (M0 + 1) ^ 2 + 3
  have hα_bit : ∀ α ∈ H1, ∀ j : Fin n, ratBitComplexity (α j) ≤ B_α := by
    intro α hα j
    have hb := hBit0 α hα j
    have hsq : (paddedHittingSetDim Δ hε n S0 + 1) ^ 2 ≤ (M0 + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hM0_le) 2
    dsimp only [B_α]; nlinarith
  let B_sh := B + s * (B_α + 5)
  let B_ctop := (D + 1) * (4 * B_sh + 2 * (3 + 1 + Δ) * (3 * s) + 3)
  let B_c := 2 * B_ctop + 2 * (D * (D + 1) + 3) + 5
  let B_deriv := (D + 1) * (B_sh + 3 * s * (D + 11) + (6 * D ^ 2 + 14 * D + 25)) + 1
  let B_Fi := B_deriv + B_c + 1
  -- Reusable bounds for each `(α, i)` branch with `c_top ≠ 0` and `i < D`.
  have hbranch : ∀ α ∈ H1,
      let F_sh := shiftLastVarFormula α F_form
      let c_top := (evalPrefixPoly 0 F_sh.polynomial).coeff D
      c_top ≠ 0 → ∀ i < D,
        let c := (c_top * (Nat.descFactorial D i : ℚ))⁻¹
        let F_i := scaleFormula c (derivLastFormula i D F_sh)
        (lastVariableEquiv ℚ n F_i.polynomial).Monic ∧
        F_i.polynomial.totalDegree ≤ D ∧
        F_i.productDepth ≤ Δ ∧
        F_i.nodeCount ≤ 24 * s * D ^ 3 + 1 ∧
        spFormulaBitComplexity F_i ≤ B_Fi ∧
        F_i.polynomial = C c * iteratedLastVarDeriv i (shiftLastVar α F_form.polynomial) := by
    intro α hα F_sh c_top hctop i hi c F_i
    have hD_pos : 1 ≤ D := by omega
    have hFsh_poly : F_sh.polynomial = shiftLastVar α F_form.polynomial :=
      polynomial_shiftLastVarFormula α F_form
    have hFsh_deg : F_sh.polynomial.totalDegree ≤ D := by
      rw [hFsh_poly]; exact (totalDegree_shiftLastVar_le α _).trans hfdeg.le
    have hFsh_dy : F_sh.polynomial.degreeOf (Fin.last n) ≤ D :=
      (degreeOf_le_totalDegree _ _).trans hFsh_deg
    have hFsh_Δ : F_sh.productDepth ≤ Δ := (productDepth_shiftLastVarFormula_le α F_form).trans hFΔ
    have hFsh_nc : F_sh.nodeCount ≤ 3 * s :=
      (nodeCount_shiftLastVarFormula_le α F_form).trans (Nat.mul_le_mul_left 3 hFs)
    have hFsh_B : spFormulaBitComplexity F_sh ≤ B_sh := by
      have h1 := spFormulaBitComplexity_shiftLastVarFormula_le (hα_bit α hα) F_form
      have h2 : F_form.nodeCount * (B_α + 5) ≤ s * (B_α + 5) := Nat.mul_le_mul_right _ hFs
      dsimp only [F_sh, B_sh]; omega
    have hctop_eq : c_top = eval α (homogeneousComponent D F_form.polynomial) := by
      dsimp only [c_top]
      rw [hFsh_poly, eval_hom_top_eq_coeff_evalPrefixPoly_zero α hfdeg.le]
    have htop_ne : eval α (homogeneousComponent D F_form.polynomial) ≠ 0 := hctop_eq ▸ hctop
    have hFi_poly : F_i.polynomial =
        C c * iteratedLastVarDeriv i (shiftLastVar α F_form.polynomial) := by
      dsimp only [F_i]
      rw [polynomial_scaleFormula, polynomial_derivLastFormula hFsh_dy i, hFsh_poly]
    obtain ⟨hmon, htot⟩ :=
      monic_rescale_iteratedLastVarDeriv_shiftLastVar α hfdeg.le hi htop_ne
    have hFi_mon : (lastVariableEquiv ℚ n F_i.polynomial).Monic := by
      rw [hFi_poly]; simpa only [c, hctop_eq] using hmon
    have hFi_tot : F_i.polynomial.totalDegree ≤ D := by
      rw [hFi_poly]; simpa only [c, hctop_eq] using htot
    have hFi_Δ : F_i.productDepth ≤ Δ := by
      dsimp only [F_i]
      rw [productDepth_scaleFormula]
      exact (productDepth_derivLastFormula_le i D F_sh).trans hFsh_Δ
    have hFi_nc : F_i.nodeCount ≤ 24 * s * D ^ 3 + 1 := by
      dsimp only [F_i]
      rw [nodeCount_scaleFormula]
      have h1 := nodeCount_derivLastFormula_le_eight (r := i) hD_pos hFsh_nc
      have h2 : 8 * (3 * s) * D ^ 3 = 24 * s * D ^ 3 := by ring
      omega
    have hctop_bit : ratBitComplexity c_top ≤ B_ctop := by
      have hzero_bit : ∀ j : Fin n, ratBitComplexity ((0 : Fin n → ℚ) j) ≤ 3 := fun _ =>
        ratBitComplexity_zero.le
      have hp_bit := polyBitComplexity_evalPrefixPoly_spFormula_le hFsh_deg hFsh_nc hFsh_Δ hFsh_B
        hzero_bit
      have hD_le_deg : D ≤ (evalPrefixPoly 0 F_sh.polynomial).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hctop
      have hmem : D ∈ range ((evalPrefixPoly 0 F_sh.polynomial).natDegree + 1) :=
        mem_range.2 (by omega)
      have hsingle : ratBitComplexity c_top ≤
          polyBitComplexity (evalPrefixPoly 0 F_sh.polynomial) :=
        Finset.single_le_sum
          (f := fun k => ratBitComplexity ((evalPrefixPoly 0 F_sh.polynomial).coeff k))
          (fun _ _ => Nat.zero_le _) hmem
      exact hsingle.trans hp_bit
    have hc_bit : ratBitComplexity c ≤ B_c := by
      dsimp only [c]
      have hinv := ratBitComplexity_inv_le (c_top * (Nat.descFactorial D i : ℚ))
      have hmul := ratBitComplexity_mul_le c_top (Nat.descFactorial D i : ℚ)
      have hdesc_bit : ratBitComplexity (Nat.descFactorial D i : ℚ) ≤ D * (D + 1) + 3 := by
        rw [ratBitComplexity_natCast]
        have h2 : Nat.descFactorial D i ≤ 2 ^ (D * (D + 1)) := by
          calc Nat.descFactorial D i ≤ D ^ i := Nat.descFactorial_le_pow D i
            _ ≤ (2 ^ D) ^ i := Nat.pow_le_pow_left Nat.lt_two_pow_self.le i
            _ = 2 ^ (D * i) := (pow_mul 2 D i).symm
            _ ≤ 2 ^ (D * (D + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)
        have hlog : Nat.log 2 (Nat.descFactorial D i) ≤ D * (D + 1) :=
          (Nat.log_mono_right h2).trans_eq (Nat.log_pow one_lt_two _)
        omega
      dsimp only [B_c]
      omega
    have hFi_B : spFormulaBitComplexity F_i ≤ B_Fi := by
      dsimp only [F_i]
      rw [spFormulaBitComplexity_scaleFormula]
      have hd := spFormulaBitComplexity_derivLastFormula_le (hrd := hi.le) F_sh
      have hle : spFormulaBitComplexity (derivLastFormula i D F_sh) ≤ B_deriv := by
        dsimp only [B_deriv]
        have : spFormulaBitComplexity F_sh + F_sh.nodeCount * (D + 11) +
            (6 * D ^ 2 + 14 * D + 25) ≤
            B_sh + 3 * s * (D + 11) + (6 * D ^ 2 + 14 * D + 25) := by
          have := Nat.mul_le_mul_right (D + 11) hFsh_nc
          omega
        nlinarith
      dsimp only [B_Fi]
      omega
    exact ⟨hFi_mon, hFi_tot, hFi_Δ, hFi_nc, hFi_B, hFi_poly⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Size and bit-complexity bounds for every circuit `C ∈ L`.
    intro C hC
    dsimp only [L, candidateListAll] at hC
    simp only [Finset.mem_biUnion] at hC
    obtain ⟨α, hα_mem, hC1⟩ := hC
    split_ifs at hC1 with hctop
    · simp only [Finset.mem_biUnion, Finset.mem_image] at hC1
      obtain ⟨i, hi_mem, d, hd_mem, p, hp_mem, rfl⟩ := hC1
      have hi : i < D := mem_range.1 hi_mem
      have hdD : d ≤ D := (mem_Icc.1 hd_mem).2
      obtain ⟨hmon, htot, hΔ, hnc, hB, _⟩ := hbranch α hα_mem hctop i hi
      obtain ⟨hBounds, _, _⟩ := analysis_algorithm_multiplicity_one_pairs Δ Δ' hε hmon htot hΔ hnc
        hB hdD
      obtain ⟨hsz, hbit⟩ := hBounds p hp_mem
      constructor
      · have hmap_sz : (p.2.mapInputs Fin.castSucc).size = p.2.size := rfl
        rw [size_ofDivPair, size_substLastZeroRat]
        rw [size_ofDivPair, hmap_sz] at hsz
        unfold allFactorsSizeBound
        omega
      · rw [arithDivCircuitBitComplexity_ofDivPair, bit_substLastZeroRat]
        rw [arithDivCircuitBitComplexity_ofDivPair, bit_mapInputs_castSucc] at hbit
        have hbit_eq : multOneBitBound Δ Δ' hε n (24 * s * D ^ 3 + 1) D B_Fi (3 * m + 1) + 4 =
            allFactorsBitBound Δ Δ' hε n s D B m := rfl
        omega
    · simp at hC1
  · -- Part 2: Subexponential cardinality bound on `L`.
    let E2 : ℝ := 2 ^ (((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) +
      11 * (24 * s * D ^ 3 + 1) * (3 * m + 1) * D ^ 5 : ℕ) : ℝ) ^ ε)
    have hE2_nonneg : 0 ≤ E2 := by positivity
    have hα_card : ∀ α ∈ H1,
        ((if (evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D ≠ 0 then
            (range D).biUnion fun i =>
              let c := ((evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D *
                (Nat.descFactorial D i : ℚ))⁻¹
              let F_i := scaleFormula c (derivLastFormula i D (shiftLastVarFormula α F_form))
              (Icc 1 D).biUnion fun d =>
                (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
                  ofDivPair (substLastZeroRat p.1) p.2
          else ∅).card : ℝ) ≤ (D : ℝ) ^ 3 * E2 := by
      intro α hα_mem
      split_ifs with hctop
      · have h1 : (((range D).biUnion fun i =>
            let c := ((evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D *
              (Nat.descFactorial D i : ℚ))⁻¹
            let F_i := scaleFormula c (derivLastFormula i D (shiftLastVarFormula α F_form))
            (Icc 1 D).biUnion fun d =>
              (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
                ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) ≤
            ∑ i ∈ range D,
              (((Icc 1 D).biUnion fun d =>
                (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D
                  (scaleFormula
                    (((evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D *
                      (Nat.descFactorial D i : ℚ))⁻¹)
                    (derivLastFormula i D (shiftLastVarFormula α F_form)))).image fun p =>
                  ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine h1.trans ?_
        have hterm : ∀ i ∈ range D,
            (((Icc 1 D).biUnion fun d =>
              (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D
                (scaleFormula
                  (((evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D *
                    (Nat.descFactorial D i : ℚ))⁻¹)
                  (derivLastFormula i D (shiftLastVarFormula α F_form)))).image fun p =>
                ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) ≤
              (D : ℝ) * ((D : ℝ) * E2) := by
          intro i hi_mem
          have hi : i < D := mem_range.1 hi_mem
          let F_i := scaleFormula
            (((evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D *
              (Nat.descFactorial D i : ℚ))⁻¹)
            (derivLastFormula i D (shiftLastVarFormula α F_form))
          obtain ⟨hmon, htot, hΔ, hnc, hB, _⟩ := hbranch α hα_mem hctop i hi
          have h2 : (((Icc 1 D).biUnion fun d =>
              (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
                ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) ≤
              ∑ d ∈ Icc 1 D,
                (((candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
                  ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          refine h2.trans ?_
          have hd_bound : ∀ d ∈ Icc 1 D,
              (((candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
                ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) ≤ (D : ℝ) * E2 := by
            intro d hd_mem
            have hcard_img : (((candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image
                fun p => ofDivPair (substLastZeroRat p.1) p.2).card : ℝ) ≤
                ((candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).card : ℝ) := by
              exact_mod_cast Finset.card_image_le
            exact hcard_img.trans
              (analysis_algorithm_multiplicity_one_pairs Δ Δ' hε hmon htot hΔ hnc hB
                (mem_Icc.1 hd_mem).2).2.1
          calc _ ≤ ∑ _d ∈ Icc 1 D, ((D : ℝ) * E2) := sum_le_sum hd_bound
            _ = ((Icc 1 D).card : ℝ) * ((D : ℝ) * E2) := by
                rw [sum_const, nsmul_eq_mul]
            _ = (D : ℝ) * ((D : ℝ) * E2) := by
                rw [Nat.card_Icc]; simp
        calc _ ≤ ∑ _i ∈ range D, ((D : ℝ) * ((D : ℝ) * E2)) := sum_le_sum hterm
          _ = (D : ℝ) ^ 3 * E2 := by
              rw [sum_const, card_range, nsmul_eq_mul]; ring
      · simp only [card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (Nat.cast_nonneg D) 3) hE2_nonneg
    have hL_sum : (L.card : ℝ) ≤ (H1.card : ℝ) * ((D : ℝ) ^ 3 * E2) := by
      have h1 : (L.card : ℝ) ≤ ∑ α ∈ H1,
          ((if (evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D ≠ 0 then
              (range D).biUnion fun i =>
                let c := ((evalPrefixPoly 0 (shiftLastVarFormula α F_form).polynomial).coeff D *
                  (Nat.descFactorial D i : ℚ))⁻¹
                let F_i := scaleFormula c (derivLastFormula i D (shiftLastVarFormula α F_form))
                (Icc 1 D).biUnion fun d =>
                  (candidateListMultOnePairs Δ Δ' hε (3 * m + 1) d D F_i).image fun p =>
                    ofDivPair (substLastZeroRat p.1) p.2
            else ∅).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (L.card : ℝ) ≤ ∑ _α ∈ H1, ((D : ℝ) ^ 3 * E2) := h1.trans (sum_le_sum hα_card)
        _ = (H1.card : ℝ) * ((D : ℝ) ^ 3 * E2) := by rw [sum_const, nsmul_eq_mul]
    have hH1_le : (H1.card : ℝ) ≤
        2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + S0_bound : ℕ) : ℝ) ^ ε) := by
      have hexp : ((paddedHittingSetThreshold Δ hε + 1 + n + S0 : ℕ) : ℝ) ≤
          ((paddedHittingSetThreshold Δ hε + 1 + n + S0_bound : ℕ) : ℝ) := by
        exact_mod_cast (by omega : _ ≤ _)
      exact hCard0.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hexp hε.le))
    calc (L.card : ℝ) ≤ (H1.card : ℝ) * ((D : ℝ) ^ 3 * E2) := hL_sum
      _ ≤ 2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + S0_bound : ℕ) : ℝ) ^ ε) *
            ((D : ℝ) ^ 3 * E2) :=
          mul_le_mul_of_nonneg_right hH1_le (by positivity)
      _ = (D : ℝ) ^ 3 *
            2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + S0_bound : ℕ) : ℝ) ^ ε) * E2 := by
          ring
  · -- Part 3: Completeness for every irreducible factor `g ∣ f`.
    intro g G_form hg_dvd hgirr hG_poly hGΔ hGm
    obtain ⟨q, hfq⟩ := hg_dvd
    have hg0 : g ≠ 0 := hgirr.ne_zero
    have hq0 : q ≠ 0 := fun h0 => hfne (by rw [hfq, h0, mul_zero])
    have htot_eq : D = g.totalDegree + q.totalDegree := by
      rw [← hfdeg, hfq, totalDegree_mul_eq_of_isDomain hg0 hq0]
    set d := g.totalDegree
    have hd_pos : 1 ≤ d := totalDegree_pos_of_irreducible hgirr
    have hdD : d ≤ D := by omega
    -- Step 1: Hit `Hom_D(f)` using `H1`.
    have hHom_ne : homogeneousComponent D F_form.polynomial ≠ 0 := by
      intro h0
      have hsupp : F_form.polynomial.support.Nonempty :=
        MvPolynomial.support_nonempty.2 hfne
      obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image F_form.polynomial.support
        (fun s => s.sum fun _ e => e) hsupp
      have hs_deg : s.degree = D := by
        rw [← hfdeg, totalDegree]
        exact le_antisymm (Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hs_mem)
          (Finset.sup_le fun m hm => hs_max m hm)
      have hcoeff : (homogeneousComponent D F_form.polynomial).coeff s =
          F_form.polynomial.coeff s := by
        rw [coeff_homogeneousComponent, ite_eq_left hs_deg]
      rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact (mem_support_iff.1 hs_mem) hcoeff.symm
    have hHom_mem : homogeneousComponent D F_form.polynomial ∈
        {p : MvPolynomial (Fin n) ℚ |
          ∃ C : SPFormula ℚ n, C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.nodeCount ≤ S0} :=
      ⟨homComponentFormula D D F_form, polynomial_homComponentFormula hfdeg.le D,
        (productDepth_homComponentFormula_le D D F_form).trans hFΔ,
        nodeCount_homComponentFormula_le D D F_form⟩
    obtain ⟨α, hα_mem, htop_ne⟩ := hHit0 _ hHom_mem hHom_ne
    let F_sh := shiftLastVarFormula α F_form
    have hFsh_poly : F_sh.polynomial = shiftLastVar α F_form.polynomial :=
      polynomial_shiftLastVarFormula α F_form
    let c_top := (evalPrefixPoly 0 F_sh.polynomial).coeff D
    have hctop_eq : c_top = eval α (homogeneousComponent D F_form.polynomial) := by
      dsimp only [c_top]
      rw [hFsh_poly, eval_hom_top_eq_coeff_evalPrefixPoly_zero α hfdeg.le]
    have hctop_ne : c_top ≠ 0 := hctop_eq.symm ▸ htop_ne
    -- Step 2: `c_g = Hom_d(g)(α) ≠ 0`, so `g_mon = c_g⁻¹ * shiftLastVar α g` is monic in `y`.
    have hHom_mul : homogeneousComponent D F_form.polynomial =
        homogeneousComponent d g * homogeneousComponent q.totalDegree q := by
      rw [hfq, htot_eq]
      exact homogeneousComponent_mul_top le_rfl le_rfl
    have hcg_ne : eval α (homogeneousComponent d g) ≠ 0 := by
      intro h0
      apply htop_ne
      rw [hHom_mul, map_mul, h0, zero_mul]
    let c_g := eval α (homogeneousComponent d g)
    let g_mon : MvPolynomial (Fin (n + 1)) ℚ := C c_g⁻¹ * shiftLastVar α g
    have hg_mon_deg_le : (lastVariableEquiv ℚ n g_mon).natDegree ≤ d := by
      rw [natDegree_lastVariableEquiv]
      refine (degreeOf_le_totalDegree _ _).trans ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact totalDegree_shiftLastVar_le α g
    have hg_mon_top : (lastVariableEquiv ℚ n g_mon).coeff d = 1 := by
      dsimp only [g_mon]
      rw [map_mul, lastVariableEquiv_C, Polynomial.coeff_C_mul,
        coeff_lastVariableEquiv_shiftLastVar_top α (le_refl d), ← map_mul, inv_mul_cancel₀ hcg_ne,
        map_one]
    have hg_mon_natdeg : (lastVariableEquiv ℚ n g_mon).natDegree = d :=
      le_antisymm hg_mon_deg_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [hg_mon_top]; exact one_ne_zero))
    have hg_mon_monic : (lastVariableEquiv ℚ n g_mon).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_mon_natdeg, hg_mon_top]
    have hg_mon_dy : g_mon.degreeOf (Fin.last n) = d := by
      rwa [← natDegree_lastVariableEquiv]
    have hg_mon_irr : Irreducible g_mon := by
      have hu : IsUnit (C c_g⁻¹ : MvPolynomial (Fin (n + 1)) ℚ) :=
        (isUnit_iff_ne_zero.2 (inv_ne_zero hcg_ne)).map C
      exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).1
        (irreducible_shiftLastVar α hgirr)
    have hg_mon_tot : 1 ≤ g_mon.totalDegree := totalDegree_pos_of_irreducible hg_mon_irr
    -- Step 3: Extract maximal multiplicity `k` of `g_mon` in `shiftLastVar α f`.
    have hshift_f_ne : shiftLastVar α F_form.polynomial ≠ 0 := by
      intro h0
      apply hfne
      rw [← specializeLast_zero_shiftLastVar α F_form.polynomial, h0, map_zero]
    have hg_mon_dvd_f : g_mon ∣ shiftLastVar α F_form.polynomial := by
      refine ⟨C c_g * shiftLastVar α q, ?_⟩
      dsimp only [g_mon]
      rw [hfq, map_mul]
      calc shiftLastVar α g * shiftLastVar α q
          = (C (c_g⁻¹ * c_g)) * (shiftLastVar α g * shiftLastVar α q) := by
              rw [inv_mul_cancel₀ hcg_ne, map_one, one_mul]
        _ = C c_g⁻¹ * shiftLastVar α g * (C c_g * shiftLastVar α q) := by
              rw [map_mul]; ring
    obtain ⟨k, h_rem, hk1, hk_le, hfac_sh, hndvd_sh⟩ :=
      exists_max_pow_dvd hg_mon_tot D (shiftLastVar α F_form.polynomial)
        ((totalDegree_shiftLastVar_le α _).trans hfdeg.le) hshift_f_ne hg_mon_dvd_f
    have hsh_tot_le : (shiftLastVar α F_form.polynomial).totalDegree ≤ D :=
      (totalDegree_shiftLastVar_le α _).trans hfdeg.le
    let i := k - 1
    have hi : i < D := by omega
    -- Step 4: `g_mon` divides `F_i` with multiplicity 1 (`multiplicity_one_iteratedLastVarDeriv`).
    obtain ⟨hdvd_der, hndvd2_der⟩ := multiplicity_one_iteratedLastVarDeriv hk1 hfac_sh hg_mon_irr
      hndvd_sh (hg_mon_dy.symm ▸ hd_pos)
    let c := (c_top * (Nat.descFactorial D i : ℚ))⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero hctop_ne
      (Nat.cast_ne_zero.2 (descFactorial_pos_of_le (by omega)).ne'))
    let F_i := scaleFormula c (derivLastFormula i D F_sh)
    obtain ⟨hmon_i, htot_i, hΔ_i, hnc_i, hB_i, hFi_poly⟩ := hbranch α hα_mem hctop_ne i hi
    obtain ⟨h_der, hder_eq⟩ := hdvd_der
    have hFi_fac : F_i.polynomial = g_mon * (C c * h_der) := by
      dsimp only [F_i, F_sh, c]
      rw [hFi_poly, hder_eq]
      ring
    have hndvd_i : ¬ g_mon ∣ (C c * h_der) := by
      intro ⟨w, hw⟩
      apply hndvd2_der
      refine ⟨C c⁻¹ * w, ?_⟩
      have h1 : h_der = g_mon * (C c⁻¹ * w) := by
        calc h_der = C c⁻¹ * (C c * h_der) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
          _ = C c⁻¹ * (g_mon * w) := by rw [hw]
          _ = g_mon * (C c⁻¹ * w) := by ring
      rw [hder_eq, h1, sq]
      ring
    -- Step 5: Invoke Algorithm 1 (`analysis_algorithm_multiplicity_one_pairs`) on `(F_i, g_mon)`.
    let G_mon_form : SPFormula ℚ (n + 1) := scaleFormula c_g⁻¹ (shiftLastVarFormula α G_form)
    have hGm_poly : G_mon_form.polynomial = g_mon := by
      dsimp only [G_mon_form, g_mon]
      rw [polynomial_scaleFormula, polynomial_shiftLastVarFormula, hG_poly]
    have hGm_Δ : G_mon_form.productDepth ≤ Δ' := by
      dsimp only [G_mon_form]
      rw [productDepth_scaleFormula]
      exact (productDepth_shiftLastVarFormula_le α G_form).trans hGΔ
    have hGm_nc : G_mon_form.nodeCount ≤ 3 * m + 1 := by
      dsimp only [G_mon_form]
      rw [nodeCount_scaleFormula]
      have := (nodeCount_shiftLastVarFormula_le α G_form).trans (Nat.mul_le_mul_left 3 hGm)
      omega
    obtain ⟨_, _, hComplete1⟩ := analysis_algorithm_multiplicity_one_pairs Δ Δ' hε hmon_i htot_i
      hΔ_i hnc_i hB_i hdD
    obtain ⟨p, hp_mem, hp_comp⟩ := hComplete1 hFi_fac hg_mon_monic hg_mon_irr hndvd_i hg_mon_dy
      hd_pos hGm_poly hGm_Δ hGm_nc
    -- Step 6: Substitute `y = 0` to recover `c_g⁻¹ * g`.
    refine ⟨ofDivPair (substLastZeroRat p.1) p.2, ?_, c_g⁻¹, inv_ne_zero hcg_ne, ?_⟩
    · dsimp only [L, candidateListAll]
      rw [Finset.mem_biUnion]
      refine ⟨α, hα_mem, ?_⟩
      rw [ite_eq_left hctop_ne, Finset.mem_biUnion]
      refine ⟨i, mem_range.2 hi, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨d, mem_Icc.2 ⟨hd_pos, hdD⟩, ?_⟩
      exact Finset.mem_image_of_mem _ hp_mem
    · have hspec := computesPoly_substLastZeroRat_ofDivPair p.1 p.2 hp_comp
      have hC0 : specializeLast (0 : ℚ) (C c_g⁻¹ : MvPolynomial (Fin (n + 1)) ℚ) = C c_g⁻¹ := by
        rw [specializeLast_apply, lastVariableEquiv_C, Polynomial.eval_C]
      have hspec_g : specializeLast 0 g_mon = C c_g⁻¹ * g := by
        dsimp only [g_mon]
        rw [map_mul, hC0, specializeLast_zero_shiftLastVar]
      rwa [hspec_g] at hspec

/-! ### Theorem 1.1 (`thm:intro:main`, L137–146) for `SPFormula` and simple `SPCircuit` -/

/-- **Main Theorem (`thm:intro:main`, L137–146) — `SPFormula` form**:
deterministic subexponential algorithm producing a list `L` of rational division circuits of
polynomial size and bit-complexity containing every constant-depth irreducible factor `g ∣ f`
(up to nonzero rational scalar multiple). -/
theorem main_theorem (Δ₁ Δ₂ : ℕ) {ε : ℝ} (hε : 0 < ε)
    {n m D s B : ℕ} {F_form : SPFormula ℚ n}
    (hfne : F_form.polynomial ≠ 0) (hfdeg : F_form.polynomial.totalDegree = D)
    (hFΔ : F_form.productDepth ≤ Δ₁) (hFs : F_form.nodeCount ≤ s)
    (hFB : spFormulaBitComplexity F_form ≤ B) :
    ∃ L : Finset (ArithDivCircuit ℚ n),
      (∀ C ∈ L, C.size ≤ allFactorsSizeBound n s D ∧
          arithDivCircuitBitComplexity ratBitComplexity C ≤
            allFactorsBitBound Δ₁ Δ₂ hε n s D B m) ∧
      (L.card : ℝ) ≤ (D : ℝ) ^ 3 *
        2 ^ (((paddedHittingSetThreshold Δ₁ hε + 1 + n + ((D + 1) * (2 * s) + 1) : ℕ) : ℝ) ^ ε) *
        2 ^ (((paddedHittingSetThreshold (max Δ₁ Δ₂ + 2) hε + 1 + (n + 1) +
          11 * (24 * s * D ^ 3 + 1) * (3 * m + 1) * D ^ 5 : ℕ) : ℝ) ^ ε) ∧
      (∀ {g : MvPolynomial (Fin n) ℚ} {G_form : SPFormula ℚ n},
        g ∣ F_form.polynomial →
        Irreducible g →
        G_form.polynomial = g →
        G_form.productDepth ≤ Δ₂ →
        G_form.nodeCount ≤ m →
        ∃ C ∈ L, ∃ c : ℚ, c ≠ 0 ∧ ComputesPoly C (MvPolynomial.C c * g)) :=
  ⟨candidateListAll Δ₁ Δ₂ hε m D F_form,
    analysis_algorithm_all_factors Δ₁ Δ₂ hε hfne hfdeg hFΔ hFs hFB⟩

/-- **Main Theorem (`thm:intro:main`, L137–146) — simple `SPCircuit` form**:
unfolds simple constant-depth circuits `C : SPCircuit ℚ n` (`C.IsSimple`) to `SPFormula` via
`SPCircuit.toSPFormula` (with formula size at most `(s + n + 1) ^ (2 * Δ₁ + 1)`) and applies
Algorithm 2 (`candidateListAll`). -/
theorem main_theorem_circuit (Δ₁ Δ₂ : ℕ) {ε : ℝ} (hε : 0 < ε)
    {n m D s B : ℕ} {C_circ : SPCircuit ℚ n}
    (hSimple : C_circ.IsSimple)
    (hfne : C_circ.polynomial ≠ 0) (hfdeg : C_circ.polynomial.totalDegree = D)
    (hCΔ : C_circ.productDepth ≤ Δ₁) (hCs : C_circ.size ≤ s)
    (hCB : spFormulaBitComplexity C_circ.toSPFormula ≤ B) :
    let s' := (s + n + 1) ^ (2 * Δ₁ + 1)
    let m' := (m + n + 1) ^ (2 * Δ₂ + 1)
    ∃ L : Finset (ArithDivCircuit ℚ n),
      (∀ C ∈ L, C.size ≤ allFactorsSizeBound n s' D ∧
          arithDivCircuitBitComplexity ratBitComplexity C ≤
            allFactorsBitBound Δ₁ Δ₂ hε n s' D B m') ∧
      (L.card : ℝ) ≤ (D : ℝ) ^ 3 *
        2 ^ (((paddedHittingSetThreshold Δ₁ hε + 1 + n + ((D + 1) * (2 * s') + 1) : ℕ) : ℝ) ^ ε) *
        2 ^ (((paddedHittingSetThreshold (max Δ₁ Δ₂ + 2) hε + 1 + (n + 1) +
          11 * (24 * s' * D ^ 3 + 1) * (3 * m' + 1) * D ^ 5 : ℕ) : ℝ) ^ ε) ∧
      (∀ {g : MvPolynomial (Fin n) ℚ} {G_circ : SPCircuit ℚ n},
        G_circ.IsSimple →
        g ∣ C_circ.polynomial →
        Irreducible g →
        G_circ.polynomial = g →
        G_circ.productDepth ≤ Δ₂ →
        G_circ.size ≤ m →
        ∃ C ∈ L, ∃ c : ℚ, c ≠ 0 ∧ ComputesPoly C (MvPolynomial.C c * g)) := by
  intro s' m'
  have hF_sz : C_circ.toSPFormula.nodeCount ≤ s' := by
    calc C_circ.toSPFormula.nodeCount
        ≤ (C_circ.size + n + 1) ^ (2 * C_circ.productDepth + 1) :=
          SPCircuit.nodeCount_toSPFormula_le hSimple
      _ ≤ (s + n + 1) ^ (2 * C_circ.productDepth + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (s + n + 1) ^ (2 * Δ₁ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨L, hBounds, hCard, hComplete⟩ := main_theorem Δ₁ Δ₂ hε (m := m') (D := D) (s := s')
    (F_form := C_circ.toSPFormula)
    (by rw [SPCircuit.polynomial_toSPFormula]; exact hfne)
    (by rw [SPCircuit.polynomial_toSPFormula]; exact hfdeg)
    ((SPCircuit.productDepth_toSPFormula_le C_circ).trans hCΔ)
    hF_sz hCB
  refine ⟨L, hBounds, hCard, ?_⟩
  intro g G_circ hGSimple hg_dvd hgirr hG_poly hGΔ hGm
  have hG_sz : G_circ.toSPFormula.nodeCount ≤ m' := by
    calc G_circ.toSPFormula.nodeCount
        ≤ (G_circ.size + n + 1) ^ (2 * G_circ.productDepth + 1) :=
          SPCircuit.nodeCount_toSPFormula_le hGSimple
      _ ≤ (m + n + 1) ^ (2 * G_circ.productDepth + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + n + 1) ^ (2 * Δ₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hComplete
    (by rwa [SPCircuit.polynomial_toSPFormula])
    hgirr
    (by rw [SPCircuit.polynomial_toSPFormula, hG_poly])
    ((SPCircuit.productDepth_toSPFormula_le G_circ).trans hGΔ)
    hG_sz

/-! ### Unconditional non-degenerate non-vacuity witnesses -/

/-- Explicit `SPFormula ℚ 2` computing the nonlinear irreducible polynomial `y ^ 2 + x + 1`. -/
def witnessFactorFormula : SPFormula ℚ 2 :=
  SPFormula.add ![1, 1, 1] ![SPFormula.mul ![.input 1, .input 1], .input 0, SPFormula.const 1]

/-- Explicit `SPFormula ℚ 2` computing the non-squarefree degree-4 polynomial
`f(x, y) = (y ^ 2 + x + 1) * (y + x + 2) ^ 2`. -/
def witnessInputFormula : SPFormula ℚ 2 :=
  let lin : SPFormula ℚ 2 := SPFormula.add ![1, 1, 2] ![.input 1, .input 0, SPFormula.const 1]
  SPFormula.mul ![witnessFactorFormula, lin, lin]

private theorem polynomial_witnessFactorFormula :
    witnessFactorFormula.polynomial = X 1 ^ 2 + X 0 + 1 := by
  simp [witnessFactorFormula, Fin.sum_univ_three, Fin.prod_univ_two, sq]

private theorem polynomial_witnessInputFormula :
    witnessInputFormula.polynomial = (X 1 ^ 2 + X 0 + 1) * (X 1 + X 0 + 2) ^ 2 := by
  simp [witnessInputFormula, polynomial_witnessFactorFormula, Fin.prod_univ_three,
    Fin.sum_univ_three, sq, map_ofNat]
  ring

private theorem irreducible_witnessFactor :
    Irreducible (X 1 ^ 2 + X 0 + 1 : MvPolynomial (Fin 2) ℚ) := by
  -- Swap `x` (`0`) and `y` (`1`): the polynomial becomes monic of degree 1 in the last variable!
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    (renameEquiv ℚ sw).trans (lastVariableEquiv ℚ 1)
  rw [← MulEquiv.irreducible_iff (f := e.toMulEquiv)]
  have he : e (X 1 ^ 2 + X 0 + 1) = Polynomial.X + Polynomial.C (X 0 ^ 2 + 1) := by
    change lastVariableEquiv ℚ 1 (rename sw (X 1 ^ 2 + X 0 + 1)) = _
    have h0 : sw 0 = (Fin.last 1 : Fin 2) := by decide
    have h1 : sw 1 = (0 : Fin 1).castSucc := by decide
    simp only [map_add, map_pow, map_one, rename_X, h0, h1, lastVariableEquiv_X_last,
      lastVariableEquiv_X_castSucc]
    ring
  change Irreducible (e (X 1 ^ 2 + X 0 + 1))
  rw [he]
  have hmon : (Polynomial.X + Polynomial.C (X 0 ^ 2 + 1) :
      Polynomial (MvPolynomial (Fin 1) ℚ)).Monic :=
    Polynomial.monic_X_add_C _
  have hdeg : (Polynomial.X + Polynomial.C (X 0 ^ 2 + 1) :
      Polynomial (MvPolynomial (Fin 1) ℚ)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C _
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := fun h0 => hmon.ne_zero (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hmon.ne_zero (by rw [hpq, h0, mul_zero])
    have hsum : p.natDegree + q.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
    rcases (by omega : p.natDegree = 0 ∨ q.natDegree = 0) with hpz | hqz
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hpz]
      have hu : IsUnit (p.coeff 0) :=
        isUnit_iff_exists_inv.2 ⟨q.leadingCoeff, by rwa [Polynomial.leadingCoeff, hpz] at hlc⟩
      exact Polynomial.isUnit_C.2 hu
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqz]
      have hq_lc : q.leadingCoeff = q.coeff 0 := by rw [Polynomial.leadingCoeff, hqz]
      have hu : IsUnit (q.coeff 0) :=
        isUnit_iff_exists_inv.2 ⟨p.leadingCoeff, by rw [mul_comm, ← hq_lc]; exact hlc⟩
      exact Polynomial.isUnit_C.2 hu

private theorem witnessFactor_lv :
    lastVariableEquiv ℚ 1 (X 1 ^ 2 + X 0 + 1 : MvPolynomial (Fin 2) ℚ) =
      Polynomial.X ^ 2 + Polynomial.C (X 0 + 1) := by
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h0, h1]
  simp only [map_add, map_pow, map_one, lastVariableEquiv_X_last, lastVariableEquiv_X_castSucc]
  ring

private theorem witnessCofactor_lv :
    lastVariableEquiv ℚ 1 ((X 1 + X 0 + 2 : MvPolynomial (Fin 2) ℚ) ^ 2) =
      (Polynomial.X + Polynomial.C (X 0 + 2)) ^ 2 := by
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h0, h1]
  simp only [map_pow, map_add, map_ofNat, lastVariableEquiv_X_last, lastVariableEquiv_X_castSucc]
  ring

private theorem witnessFactor_monic :
    (lastVariableEquiv ℚ 1 (X 1 ^ 2 + X 0 + 1 : MvPolynomial (Fin 2) ℚ)).Monic := by
  rw [witnessFactor_lv]
  exact (Polynomial.monic_X_pow 2).add_of_left
    ((Polynomial.degree_C_le).trans_lt (by rw [Polynomial.degree_X_pow]; decide))

private theorem witnessCofactor_monic :
    (lastVariableEquiv ℚ 1 ((X 1 + X 0 + 2 : MvPolynomial (Fin 2) ℚ) ^ 2)).Monic := by
  rw [witnessCofactor_lv]; exact (Polynomial.monic_X_add_C _).pow 2

private theorem witnessFactor_productDepth_le : witnessFactorFormula.productDepth ≤ 1 := by
  dsimp only [witnessFactorFormula]
  rw [SPFormula.productDepth_add]
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · change (SPFormula.mul ![.input 1, .input 1] : SPFormula ℚ 2).productDepth ≤ 1
    rw [SPFormula.productDepth_mul]
    exact Nat.add_le_add_right (Finset.sup_le fun l _ => by fin_cases l <;> simp) 1
  · simp
  · simp

private theorem witnessInput_productDepth_le : witnessInputFormula.productDepth ≤ 2 := by
  dsimp only [witnessInputFormula]
  rw [SPFormula.productDepth_mul]
  have hsup : Finset.univ.sup (fun j : Fin 3 =>
      (![witnessFactorFormula,
        SPFormula.add ![1, 1, 2] ![.input 1, .input 0, SPFormula.const 1],
        SPFormula.add ![1, 1, 2] ![.input 1, .input 0,
          SPFormula.const 1]] j).productDepth) ≤ 1 := by
    refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact witnessFactor_productDepth_le
    · change (SPFormula.add ![1, 1, 2]
        ![.input 1, .input 0, SPFormula.const 1]).productDepth ≤ 1
      rw [SPFormula.productDepth_add]
      exact Finset.sup_le fun k _ => by fin_cases k <;> simp
    · change (SPFormula.add ![1, 1, 2]
        ![.input 1, .input 0, SPFormula.const 1]).productDepth ≤ 1
      rw [SPFormula.productDepth_add]
      exact Finset.sup_le fun k _ => by fin_cases k <;> simp
  exact Nat.add_le_add_right hsup 1

private theorem witnessFactor_nodeCount_le : witnessFactorFormula.nodeCount ≤ 6 := by
  simp [witnessFactorFormula, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem witnessInput_totalDegree_eq : witnessInputFormula.polynomial.totalDegree = 4 := by
  apply le_antisymm
  · rw [polynomial_witnessInputFormula]
    have h1_deg : (1 : MvPolynomial (Fin 2) ℚ).totalDegree = 0 := by
      rw [← map_one (C : ℚ →+* MvPolynomial (Fin 2) ℚ), totalDegree_C]
    have h2_deg : (2 : MvPolynomial (Fin 2) ℚ).totalDegree = 0 := by
      rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, totalDegree_C]
    have hg_deg : (X 1 ^ 2 + X 0 + 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_pow_le' _ 2).trans
          (by have := totalDegree_X_le (R := ℚ) (1 : Fin 2); nlinarith))
          ((totalDegree_X_le _).trans (by norm_num))))
        (by omega))
    have hh_deg : ((X 1 + X 0 + 2 : MvPolynomial (Fin 2) ℚ) ^ 2).totalDegree ≤ 2 := by
      have hl : (X 1 + X 0 + 2 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
          (max_le (totalDegree_X_le _) (totalDegree_X_le _)))
          (by omega))
      exact (totalDegree_pow_le' _ 2).trans (by nlinarith)
    exact (totalDegree_mul _ _).trans (by omega)
  · have h4 : (4 : ℕ) ≤ witnessInputFormula.polynomial.degreeOf (Fin.last 1) := by
      rw [← natDegree_lastVariableEquiv, polynomial_witnessInputFormula, map_mul,
        Polynomial.natDegree_mul witnessFactor_monic.ne_zero witnessCofactor_monic.ne_zero,
        witnessFactor_lv, witnessCofactor_lv]
      have hd1 : (Polynomial.X ^ 2 + Polynomial.C (X 0 + 1 : MvPolynomial (Fin 1) ℚ)).natDegree =
          2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
      have hd2 : ((Polynomial.X +
          Polynomial.C (X 0 + 2 : MvPolynomial (Fin 1) ℚ)) ^ 2).natDegree = 2 := by
        rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C]
      omega
    exact h4.trans (degreeOf_le_totalDegree _ _)

/-- **Unconditional non-degenerate non-vacuity witness for Algorithm 1 and Theorem 3.2**:
instantiates `analysis_algorithm_multiplicity_one_factors` on the concrete non-squarefree degree-4
polynomial `f(x, y) = (y ^ 2 + x + 1) * (y + x + 2) ^ 2` and its nonlinear monic irreducible
multiplicity-1 factor `g(x, y) = y ^ 2 + x + 1` of `y`-degree `2`. -/
theorem nonvacuity_algorithm1 :
    ∃ C ∈ candidateListMultOne 2 1 (show (0 : ℝ) < 1 / 2 by norm_num) 6 2 4 witnessInputFormula,
      ComputesPoly C (X 1 ^ 2 + X 0 + 1) := by
  have hfmon : (lastVariableEquiv ℚ 1 witnessInputFormula.polynomial).Monic := by
    rw [polynomial_witnessInputFormula, map_mul]
    exact witnessFactor_monic.mul witnessCofactor_monic
  have hndvd : ¬ (X 1 ^ 2 + X 0 + 1 : MvPolynomial (Fin 2) ℚ) ∣ (X 1 + X 0 + 2) ^ 2 := by
    intro ⟨q, hq⟩
    have hev := congrArg (eval ![-1, 0]) hq
    simp at hev
    norm_num at hev
  have hgdeg : (X 1 ^ 2 + X 0 + 1 : MvPolynomial (Fin 2) ℚ).degreeOf (Fin.last 1) = 2 := by
    rw [← natDegree_lastVariableEquiv, witnessFactor_lv,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  obtain ⟨_, _, hComplete⟩ := analysis_algorithm_multiplicity_one_factors 2 1
    (show (0 : ℝ) < 1 / 2 by norm_num) (m := 6) (d := 2) (D := 4)
    (s := witnessInputFormula.nodeCount) (B := spFormulaBitComplexity witnessInputFormula)
    hfmon witnessInput_totalDegree_eq.le witnessInput_productDepth_le le_rfl le_rfl (by norm_num)
  exact hComplete polynomial_witnessInputFormula witnessFactor_monic irreducible_witnessFactor
    hndvd hgdeg (by norm_num) polynomial_witnessFactorFormula witnessFactor_productDepth_le
    witnessFactor_nodeCount_le

/-- **Unconditional non-degenerate non-vacuity witness for Algorithm 2 and Theorem 1.1**:
instantiates `main_theorem` on `f(x, y) = (y ^ 2 + x + 1) * (y + x + 2) ^ 2` (total degree 4,
non-squarefree) and recovers its nonlinear irreducible factor `y ^ 2 + x + 1` up to nonzero
rational scalar multiple. -/
theorem nonvacuity_main_theorem :
    ∃ C ∈ candidateListAll 2 1 (show (0 : ℝ) < 1 / 2 by norm_num) 6 4 witnessInputFormula,
      ∃ c : ℚ, c ≠ 0 ∧ ComputesPoly C (MvPolynomial.C c * (X 1 ^ 2 + X 0 + 1)) := by
  have hfne : witnessInputFormula.polynomial ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![0, 0]) h0
    rw [polynomial_witnessInputFormula] at hev
    simp at hev
  obtain ⟨_, _, hComplete⟩ := analysis_algorithm_all_factors 2 1
    (show (0 : ℝ) < 1 / 2 by norm_num) (m := 6) (D := 4)
    (s := witnessInputFormula.nodeCount) (B := spFormulaBitComplexity witnessInputFormula)
    hfne witnessInput_totalDegree_eq witnessInput_productDepth_le le_rfl le_rfl
  exact hComplete ⟨(X 1 + X 0 + 2) ^ 2, polynomial_witnessInputFormula⟩
    irreducible_witnessFactor polynomial_witnessFactorFormula witnessFactor_productDepth_le
    witnessFactor_nodeCount_le

end Papers.arxiv_2403_01965

end
