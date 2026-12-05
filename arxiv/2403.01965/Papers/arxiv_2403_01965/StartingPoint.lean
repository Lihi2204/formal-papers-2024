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

public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearGadget
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.PseudoResultant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Starting Points for Newton Iteration (`arXiv:2403.01965`, Section 4.1)

This module constructs the constant-depth `SPFormula` for the cleared pseudo-resultant product
`P_num(x, y) · P_den(x)` (`pseudoResultantProdFormula`) and proves Lemma
`lem:starting-point-for-newton-iteration` (`starting_point_for_newton_iteration`, L374–401) with
the exact paper bounds (`productDepth ≤ max Δ₁ Δ₂ + 2`, `nodeCount ≤ 11 * s₁ * s₂ * D ^ 5`,
`totalDegree ≤ 5 * D ^ 2`), together with the companion lemma `starting_point_of_zero_const_factor`
covering the `g(x, 0) = 0` (`g = y`) case for Algorithm 1.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Constant-depth complexity of the pseudo-resultant and starting points
(`lem:starting-point-for-newton-iteration`, L374–401) -/

/-- Substitute `y ↦ c * y + b` while leaving the prefix inputs `x_1, …, x_n` untouched. -/
private def affineLastInput {K : Type*} [One K] {n : ℕ} (c b : K) :
    Fin (n + 1) → SPFormula K (n + 1) :=
  Fin.lastCases (SPFormula.add ![c, b] ![.input (Fin.last n), SPFormula.const 1])
    (fun k => .input k.castSucc)

private theorem polynomial_affineLastInput {K : Type*} [CommSemiring K] {n : ℕ} (c b : K)
    (i : Fin (n + 1)) :
    (affineLastInput c b i).polynomial =
      Fin.lastCases (C c * X (Fin.last n) + C b) (fun k => X k.castSucc) i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [affineLastInput, Fin.sum_univ_two]
  · simp [affineLastInput]

private theorem productDepth_affineLastInput {K : Type*} [One K] {n : ℕ} (c b : K)
    (i : Fin (n + 1)) : (affineLastInput c b i).productDepth = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [affineLastInput, Fin.lastCases_last, SPFormula.productDepth_add]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ => by fin_cases j <;> simp)
  · simp [affineLastInput]

private theorem nodeCount_affineLastInput_le {K : Type*} [One K] {n : ℕ} (c b : K)
    (i : Fin (n + 1)) : (affineLastInput c b i).nodeCount ≤ 3 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [affineLastInput, Fin.sum_univ_two]
  · simp [affineLastInput]

/-- Scale ONLY the last variable `y ↦ c * y`, leaving `x_1, …, x_n` untouched. -/
private def scaleLastInput {K : Type*} {n : ℕ} (c : K) :
    Fin (n + 1) → SPFormula K (n + 1) :=
  Fin.lastCases (SPFormula.add ![c] ![.input (Fin.last n)]) (fun k => .input k.castSucc)

private theorem polynomial_scaleLastInput {K : Type*} [CommSemiring K] {n : ℕ} (c : K)
    (i : Fin (n + 1)) :
    (scaleLastInput c i).polynomial =
      Fin.lastCases (C c * X (Fin.last n)) (fun k => X k.castSucc) i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [scaleLastInput]
  · simp [scaleLastInput]

private theorem productDepth_scaleLastInput {K : Type*} {n : ℕ} (c : K) (i : Fin (n + 1)) :
    (scaleLastInput c i).productDepth = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [scaleLastInput, Fin.lastCases_last, SPFormula.productDepth_add]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ => by fin_cases j; simp)
  · simp [scaleLastInput]

private theorem nodeCount_scaleLastInput_le {K : Type*} {n : ℕ} (c : K) (i : Fin (n + 1)) :
    (scaleLastInput c i).nodeCount ≤ 2 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [scaleLastInput]
  · simp [scaleLastInput]

/-- Formula for `(∂_y F)(x, c * y)` directly via substituting `y ↦ c * y + k` into `F`. -/
private noncomputable def scaledDerivLastFormula {K : Type*} [Field K] {n : ℕ} (d : ℕ) (c : K)
    (F : SPFormula K (n + 1)) : SPFormula K (n + 1) :=
  SPFormula.sumOn (range (d + 1)) (fun k => lagrangeCoeff K d 1 k) fun k =>
    SPFormula.substFormula (affineLastInput c (k : K)) F

private theorem iteratedLastVarDeriv_one {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) : iteratedLastVarDeriv 1 p = lastVarDeriv p := by
  apply (lastVariableEquiv R n).injective
  rw [lastVariableEquiv_iteratedLastVarDeriv, Function.iterate_one, lastVariableEquiv_lastVarDeriv]

private theorem lagrangeCoeff_eq_basis_coeff {K : Type*} [Field K] [CharZero K] (R r j : ℕ)
    (hj : j ∈ range (R + 1)) :
    lagrangeCoeff K R r j =
      (Lagrange.basis (range (R + 1)) (fun k : ℕ => (k : K)) j).coeff r := by
  have hdeg : (Lagrange.basis (range (R + 1)) (fun k : ℕ => (k : K)) j).natDegree ≤ R := by
    have h1 := Lagrange.degree_basis (s := range (R + 1)) (v := fun k : ℕ => (k : K))
      Nat.cast_injective.injOn hj
    rw [card_range] at h1
    exact Polynomial.natDegree_le_of_degree_le (by rw [h1]; exact le_rfl)
  have hu := univariate_interpolation hdeg r
  rw [hu, Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self Nat.cast_injective.injOn hj, mul_one]
  · intro k hk hne
    rw [Lagrange.eval_basis_of_ne hne.symm hk, mul_zero]
  · intro hnot; exact absurd hj hnot

private theorem polynomial_scaledDerivLastFormula {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    {F : SPFormula K (n + 1)} (hd : F.polynomial.degreeOf (Fin.last n) ≤ d) (c : K) :
    (scaledDerivLastFormula d c F).polynomial =
      aeval (Fin.lastCases (C c * X (Fin.last n)) (fun k => X k.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (lastVarDeriv F.polynomial) := by
  have h1 := iteratedLastVarDeriv_eq_sum_shift hd 1
  rw [iteratedLastVarDeriv_one] at h1
  simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h1
  rw [h1, map_sum, scaledDerivLastFormula, SPFormula.polynomial_sumOn]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_C, algebraMap_eq, SPFormula.polynomial_substFormula, ← AlgHom.comp_apply,
    comp_aeval]
  congr 1
  have hfun : (fun i => (affineLastInput c (k : K) i).polynomial) =
      (fun i => (aeval (Fin.lastCases (C c * X (Fin.last n)) (fun m => X m.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) K))
        (Fin.lastCases (X (Fin.last n) + C (k : K)) (fun m => X m.castSucc) i)) := by
    funext i
    refine Fin.lastCases ?_ (fun m => ?_) i
    · simp [polynomial_affineLastInput]
    · simp [polynomial_affineLastInput]
  rw [hfun]

private theorem productDepth_scaledDerivLastFormula_le {K : Type*} [Field K] {n : ℕ}
    (d : ℕ) (c : K) (F : SPFormula K (n + 1)) :
    (scaledDerivLastFormula d c F).productDepth ≤ F.productDepth :=
  SPFormula.productDepth_sumOn_le _ fun _ _ =>
    (SPFormula.productDepth_substFormula_le (B := 0)
      (fun i => (productDepth_affineLastInput c _ i).le) F).trans_eq (add_zero _)

private theorem nodeCount_scaledDerivLastFormula_le {K : Type*} [Field K] {n : ℕ}
    (d : ℕ) (c : K) (F : SPFormula K (n + 1)) :
    (scaledDerivLastFormula d c F).nodeCount ≤ (d + 1) * (3 * F.nodeCount) + 1 := by
  rw [scaledDerivLastFormula, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun k _ => SPFormula.nodeCount_substFormula_le (S := 3)
    (fun i => nodeCount_affineLastInput_le c _ i) (by norm_num) F).trans_eq ?_) 1
  rw [sum_const, card_range, smul_eq_mul, mul_comm 3]

private theorem truncLastVar_eq_sum_scale {K : Type*} [Field K] [CharZero K] {n Kcut R : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p.degreeOf (Fin.last n) ≤ R) :
    truncLastVar Kcut p =
      ∑ j ∈ range (R + 1),
        C (∑ r ∈ range (Kcut + 1), lagrangeCoeff K R r j) *
          aeval (Fin.lastCases (C (j : K) * X (Fin.last n)) (fun m => X m.castSucc) :
            Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) p := by
  apply (lastVariableEquiv K n).injective
  rw [lastVariableEquiv_truncLastVar, map_sum]
  set P := lastVariableEquiv K n p
  have hPdeg : P.natDegree ≤ R := by rwa [natDegree_lastVariableEquiv]
  -- View `P(t · y)` as a polynomial `Q(t) ∈ (K[x][y])[t]` of degree at most `R`.
  let Q : Polynomial (Polynomial (MvPolynomial (Fin n) K)) :=
    ∑ r ∈ range (R + 1), Polynomial.C (Polynomial.C (P.coeff r) * Polynomial.X ^ r) *
      Polynomial.X ^ r
  have hQdeg : Q.natDegree ≤ R :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hr))
  have hQcoeff : ∀ r : ℕ, Q.coeff r = Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
    intro r
    dsimp only [Q]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with hr
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  have hQeval (c : K) : Q.eval (Polynomial.C (C c)) =
      lastVariableEquiv K n (aeval (Fin.lastCases (C c * X (Fin.last n)) (fun m => X m.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) p) := by
    have hmap : lastVariableEquiv K n
        (aeval (Fin.lastCases (C c * X (Fin.last n)) (fun m => X m.castSucc) :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) p) =
        P.comp (Polynomial.C (C c) * Polynomial.X) := by
      have heq : (lastVariableEquiv K n).toRingHom.comp
          (aeval (Fin.lastCases (C c * X (Fin.last n)) (fun m => X m.castSucc) :
            Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)).toRingHom =
          (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (C c) * Polynomial.X)).comp
            (lastVariableEquiv K n).toRingHom := by
        refine ringHom_ext (fun a => by simp) (fun i => ?_)
        refine Fin.lastCases ?_ (fun m => ?_) i
        · simp [lastVariableEquiv_X_last]
        · simp [lastVariableEquiv_X_castSucc]
      have := RingHom.congr_fun heq p
      simpa [Polynomial.comp, P] using this
    rw [hmap]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    have hsub : range (P.natDegree + 1) ⊆ range (R + 1) := range_mono (Nat.succ_le_succ hPdeg)
    rw [sum_subset hsub (fun r _ hr => by
      have hgt : P.natDegree < r := by simp only [mem_range] at hr; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt])]
    rw [Polynomial.sum_comp]
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow]
    ring
  have htrunc : polyTrunc Kcut P = ∑ r ∈ range (Kcut + 1), Q.coeff r := by
    rw [polyTrunc_eq_sum]
    refine sum_congr rfl fun r _ => by rw [hQcoeff r, Polynomial.C_mul_X_pow_eq_monomial]
  rw [htrunc]
  have hinterp : ∀ r, Q.coeff r = ∑ j ∈ range (R + 1),
      Polynomial.C (C (lagrangeCoeff K R r j)) * Q.eval (Polynomial.C (C (j : K))) := by
    intro r
    have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
      (K := K) (R := Polynomial (MvPolynomial (Fin n) K))
      (v := fun j : ℕ => (j : K)) (s := range (R + 1)) Nat.cast_injective.injOn
      (by rw [card_range]; omega) r (q := Q)
    rw [h]
    refine sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, algebraMap_eq,
      lagrangeCoeff_eq_basis_coeff R r j hj]
  simp_rw [hinterp, hQeval]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, lastVariableEquiv_C, map_sum, map_sum, Finset.sum_mul]

private theorem three_le_nodeCount_of_monic_and_const_ne_zero {K : Type*} [CommRing K]
    {n : ℕ} {F : SPFormula K (n + 1)}
    (hmon : (lastVariableEquiv K n F.polynomial).Monic)
    (hdeg : 1 ≤ F.polynomial.degreeOf (Fin.last n))
    (hg0 : specializeLast 0 F.polynomial ≠ 0) :
    3 ≤ F.nodeCount := by
  by_contra hlt
  have hle : F.nodeCount ≤ 2 := by omega
  have hmono_or_const :
      ∃ c : K, F.polynomial = C c ∨ ∃ k : Fin (n + 1), F.polynomial = C c * X k := by
    cases F with
    | input k => exact ⟨1, Or.inr ⟨k, by simp⟩⟩
    | gate op args =>
      rw [Formula.nodeCount_gate] at hle
      cases op with
      | const a =>
        have hargs : args = Fin.elim0 := Subsingleton.elim _ _
        subst hargs
        exact ⟨a, Or.inl (SPFormula.polynomial_const a)⟩
      | add m c =>
        change ∑ j : Fin m, (args j).nodeCount + 1 ≤ 2 at hle
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact ⟨0, Or.inl (by simp)⟩
        · have hm1 : m = 1 := by
            have hge : m ≤ ∑ j : Fin m, (args j).nodeCount := by
              calc m = ∑ _j : Fin m, 1 := by simp
                _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                  sum_le_sum fun j _ => Formula.nodeCount_pos (args j)
            omega
          subst hm1
          have harg1 : (args 0).nodeCount = 1 := by
            have hpos := Formula.nodeCount_pos (args 0)
            simp only [Fin.sum_univ_one] at hle
            omega
          cases harg : args 0 with
          | input k =>
            exact ⟨c 0, Or.inr ⟨k, by simp [harg]⟩⟩
          | gate op' args' =>
            rw [harg, Formula.nodeCount_gate] at harg1
            cases op' with
            | const a =>
              have hargs' : args' = Fin.elim0 := Subsingleton.elim _ _
              subst hargs'
              exact ⟨c 0 * a, Or.inl (by simp [harg, map_mul, SPFormula.polynomial_const])⟩
            | add m' c' =>
              change ∑ j : Fin m', (args' j).nodeCount + 1 = 1 at harg1
              have hm'0 : m' = 0 := by
                have hge : m' ≤ ∑ j : Fin m', (args' j).nodeCount := by
                  calc m' = ∑ _j : Fin m', 1 := by simp
                    _ ≤ ∑ j : Fin m', (args' j).nodeCount :=
                      sum_le_sum fun j _ => Formula.nodeCount_pos (args' j)
                omega
              subst hm'0
              exact ⟨0, Or.inl (by simp [harg])⟩
            | mul m' =>
              change ∑ j : Fin m', (args' j).nodeCount + 1 = 1 at harg1
              have hm'0 : m' = 0 := by
                have hge : m' ≤ ∑ j : Fin m', (args' j).nodeCount := by
                  calc m' = ∑ _j : Fin m', 1 := by simp
                    _ ≤ ∑ j : Fin m', (args' j).nodeCount :=
                      sum_le_sum fun j _ => Formula.nodeCount_pos (args' j)
                omega
              subst hm'0
              exact ⟨c 0, Or.inl (by simp [harg])⟩
      | mul m =>
        change ∑ j : Fin m, (args j).nodeCount + 1 ≤ 2 at hle
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact ⟨1, Or.inl (by simp)⟩
        · have hm1 : m = 1 := by
            have hge : m ≤ ∑ j : Fin m, (args j).nodeCount := by
              calc m = ∑ _j : Fin m, 1 := by simp
                _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                  sum_le_sum fun j _ => Formula.nodeCount_pos (args j)
            omega
          subst hm1
          have harg1 : (args 0).nodeCount = 1 := by
            have hpos := Formula.nodeCount_pos (args 0)
            simp only [Fin.sum_univ_one] at hle
            omega
          cases harg : args 0 with
          | input k =>
            exact ⟨1, Or.inr ⟨k, by simp [harg]⟩⟩
          | gate op' args' =>
            rw [harg, Formula.nodeCount_gate] at harg1
            cases op' with
            | const a =>
              have hargs' : args' = Fin.elim0 := Subsingleton.elim _ _
              subst hargs'
              exact ⟨a, Or.inl (by simp [harg, SPFormula.polynomial_const])⟩
            | add m' c' =>
              change ∑ j : Fin m', (args' j).nodeCount + 1 = 1 at harg1
              have hm'0 : m' = 0 := by
                have hge : m' ≤ ∑ j : Fin m', (args' j).nodeCount := by
                  calc m' = ∑ _j : Fin m', 1 := by simp
                    _ ≤ ∑ j : Fin m', (args' j).nodeCount :=
                      sum_le_sum fun j _ => Formula.nodeCount_pos (args' j)
                omega
              subst hm'0
              exact ⟨0, Or.inl (by simp [harg])⟩
            | mul m' =>
              change ∑ j : Fin m', (args' j).nodeCount + 1 = 1 at harg1
              have hm'0 : m' = 0 := by
                have hge : m' ≤ ∑ j : Fin m', (args' j).nodeCount := by
                  calc m' = ∑ _j : Fin m', 1 := by simp
                    _ ≤ ∑ j : Fin m', (args' j).nodeCount :=
                      sum_le_sum fun j _ => Formula.nodeCount_pos (args' j)
                omega
              subst hm'0
              exact ⟨1, Or.inl (by simp [harg])⟩
  rcases hmono_or_const with ⟨c, hc | ⟨k, hk⟩⟩
  · rw [hc, degreeOf_C] at hdeg; omega
  · revert hk
    refine Fin.lastCases ?_ (fun m => ?_) k
    · intro hk
      rw [hk, ← coeff_zero_lastVariableEquiv] at hg0
      simp [lastVariableEquiv_C, lastVariableEquiv_X_last] at hg0
    · intro hk
      rw [hk] at hdeg
      have h0 : (C c * X m.castSucc : MvPolynomial (Fin (n + 1)) K).degreeOf (Fin.last n) = 0 := by
        rw [← natDegree_lastVariableEquiv, map_mul, lastVariableEquiv_C,
          lastVariableEquiv_X_castSucc, ← map_mul, Polynomial.natDegree_C]
      omega

private theorem three_le_nodeCount_of_dvd_and_const {F : Type*} [Field F] {n : ℕ}
    {F_form : SPFormula F (n + 1)} {g : MvPolynomial (Fin (n + 1)) F}
    (hfmon : (lastVariableEquiv F n F_form.polynomial).Monic)
    (hgmon : (lastVariableEquiv F n g).Monic) (hdvd : g ∣ F_form.polynomial)
    (hgdeg : 1 ≤ g.degreeOf (Fin.last n)) (hg0 : specializeLast 0 g ≠ 0) :
    3 ≤ F_form.nodeCount := by
  by_cases hf0 : specializeLast 0 F_form.polynomial ≠ 0
  · have hfd : 1 ≤ F_form.polynomial.degreeOf (Fin.last n) := by
      obtain ⟨h, hfh⟩ := hdvd
      have hne : lastVariableEquiv F n F_form.polynomial ≠ 0 := hfmon.ne_zero
      have h1 := Polynomial.natDegree_le_of_dvd (show lastVariableEquiv F n g ∣
        lastVariableEquiv F n F_form.polynomial from ⟨lastVariableEquiv F n h, by
          rw [← map_mul, ← hfh]⟩) hne
      rw [natDegree_lastVariableEquiv, natDegree_lastVariableEquiv] at h1
      omega
    exact three_le_nodeCount_of_monic_and_const_ne_zero hfmon hfd hf0
  · push Not at hf0
    have hdeg_f : 2 ≤ F_form.polynomial.totalDegree := by
      obtain ⟨h, hfh⟩ := hdvd
      have hh0 : specializeLast 0 h = 0 := by
        have hm := congrArg (specializeLast 0) hfh
        rw [map_mul, hf0] at hm
        exact (mul_eq_zero.1 hm.symm).resolve_left hg0
      have hh_ne : h ≠ 0 := fun h0 => hfmon.ne_zero (by rw [hfh, h0, mul_zero, map_zero])
      have hh_deg : 1 ≤ h.degreeOf (Fin.last n) := by
        by_contra hlt
        have h0 : h.degreeOf (Fin.last n) = 0 := by omega
        have hC : lastVariableEquiv F n h = Polynomial.C ((lastVariableEquiv F n h).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (by rwa [natDegree_lastVariableEquiv])
        rw [coeff_zero_lastVariableEquiv, hh0, map_zero] at hC
        exact hh_ne ((lastVariableEquiv F n).injective (hC.trans (map_zero _).symm))
      have hfd : 2 ≤ F_form.polynomial.degreeOf (Fin.last n) := by
        have hmul := congrArg (lastVariableEquiv F n) hfh
        rw [map_mul] at hmul
        have hne1 : lastVariableEquiv F n g ≠ 0 := hgmon.ne_zero
        have hne2 : lastVariableEquiv F n h ≠ 0 := fun h0 =>
          hh_ne ((lastVariableEquiv F n).injective (h0.trans (map_zero _).symm))
        have hd := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul hne1 hne2, natDegree_lastVariableEquiv,
          natDegree_lastVariableEquiv, natDegree_lastVariableEquiv] at hd
        omega
      exact hfd.trans (degreeOf_le_totalDegree F_form.polynomial (Fin.last n))
    by_contra hlt
    have hle : F_form.nodeCount ≤ 2 := by omega
    have htd := SPFormula.totalDegree_polynomial_le_nodeCount F_form
    -- Only need to rule out `nodeCount = 2` (which computes `C c` or `C c * X k`).
    have htd1 : F_form.polynomial.totalDegree ≤ 1 := by
      cases F_form with
      | input k => exact totalDegree_X_le k
      | gate op args =>
        rw [Formula.nodeCount_gate] at hle
        cases op with
        | const a =>
          have hargs : args = Fin.elim0 := Subsingleton.elim _ _
          subst hargs
          rw [SPFormula.polynomial_const]
          simp
        | add m c =>
          change ∑ j : Fin m, (args j).nodeCount + 1 ≤ 2 at hle
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · have hm1 : m = 1 := by
              have hge : m ≤ ∑ j : Fin m, (args j).nodeCount := by
                calc m = ∑ _j : Fin m, 1 := by simp
                  _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                    sum_le_sum fun j _ => Formula.nodeCount_pos (args j)
              omega
            subst hm1
            have harg1 : (args 0).nodeCount = 1 := by
              have := Formula.nodeCount_pos (args 0); simp only [Fin.sum_univ_one] at hle; omega
            rw [SPFormula.polynomial_add, Fin.sum_univ_one]
            exact (totalDegree_mul _ _).trans (by
              rw [totalDegree_C, zero_add]
              exact (SPFormula.totalDegree_polynomial_le_nodeCount (args 0)).trans_eq harg1)
        | mul m =>
          change ∑ j : Fin m, (args j).nodeCount + 1 ≤ 2 at hle
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · have hm1 : m = 1 := by
              have hge : m ≤ ∑ j : Fin m, (args j).nodeCount := by
                calc m = ∑ _j : Fin m, 1 := by simp
                  _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                    sum_le_sum fun j _ => Formula.nodeCount_pos (args j)
              omega
            subst hm1
            have harg1 : (args 0).nodeCount = 1 := by
              have := Formula.nodeCount_pos (args 0); simp only [Fin.sum_univ_one] at hle; omega
            rw [SPFormula.polynomial_mul, Fin.prod_univ_one]
            exact (SPFormula.totalDegree_polynomial_le_nodeCount (args 0)).trans_eq harg1
    omega

/-- Explicit `SPFormula` computing `P_num(x, y) · P_den(x)` for `f, g` given by formulas
`F_form, G_form` (`lem:starting-point-for-newton-iteration`, L385–401). -/
noncomputable def pseudoResultantProdFormula {K : Type*} [Field K] {n : ℕ}
    (F_form G_form : SPFormula K (n + 1)) (D : ℕ) : SPFormula K (n + 1) :=
  let ds := (derivSq F_form.polynomial).degreeOf (Fin.last n)
  let dg := G_form.polynomial.degreeOf (Fin.last n)
  let Dy := F_form.polynomial.degreeOf (Fin.last n)
  let Df0 := scaledDerivLastFormula Dy 1 F_form
  let G0 := SPFormula.substFormula
    (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form
  if dg ≤ ds then
    let Kcut := ds - dg
    let R := D ^ 2 - 1
    let term1 := SPFormula.mul (Fin.append (fun _ : Fin 2 => Df0)
      (fun _ : Fin (2 * Kcut + 2) => G0))
    let qnumTerm : ℕ × ℕ → SPFormula K (n + 1) := fun ji =>
      let Df_j := scaledDerivLastFormula Dy (ji.1 : K) F_form
      let G_j := SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form
      let Gdiff_j := SPFormula.add ![1, -1] ![G0, G_j]
      SPFormula.mul (Fin.append (fun _ : Fin 2 => Df_j)
        (Fin.append (fun _ : Fin (Kcut - ji.2) => G0) (fun _ : Fin ji.2 => Gdiff_j)))
    let Qnum := SPFormula.sumOn ((range (R + 1)) ×ˢ (range (Kcut + 1)))
      (fun ji => ∑ r ∈ range (Kcut + 1), lagrangeCoeff K R r ji.1) qnumTerm
    let term2 := SPFormula.mul (Fin.append ![Qnum, G_form] (fun _ : Fin (Kcut + 1) => G0))
    SPFormula.add ![1, -1] ![term1, term2]
  else
    SPFormula.mul ![Df0, Df0, G0, G0]

theorem polynomial_pseudoResultantProdFormula {K : Type*} [Field K] [CharZero K] {n D : ℕ}
    {F_form G_form : SPFormula K (n + 1)}
    (hfmon : (lastVariableEquiv K n F_form.polynomial).Monic)
    (hgdeg : 1 ≤ G_form.polynomial.degreeOf (Fin.last n))
    (hD : F_form.polynomial.totalDegree ≤ D) :
    (pseudoResultantProdFormula F_form G_form D).polynomial =
      pseudoResultantNum F_form.polynomial G_form.polynomial *
        rename Fin.castSucc (pseudoResultantDen F_form.polynomial G_form.polynomial) := by
  set f := F_form.polynomial
  set g := G_form.polynomial
  set ds := (derivSq f).degreeOf (Fin.last n)
  set dg := g.degreeOf (Fin.last n)
  set Dy := f.degreeOf (Fin.last n)
  have hDy_le_D : Dy ≤ D := (degreeOf_le_totalDegree f (Fin.last n)).trans hD
  have hds_eq : ds = 2 * (Dy - 1) := natDegree_derivSq_of_monic hfmon
  have hDf_poly : ∀ c : K, (scaledDerivLastFormula Dy c F_form).polynomial =
      aeval (Fin.lastCases (C c * X (Fin.last n)) (fun k => X k.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (lastVarDeriv f) :=
    fun c => polynomial_scaledDerivLastFormula le_rfl c
  have hDf0_poly : (scaledDerivLastFormula Dy 1 F_form).polynomial = lastVarDeriv f := by
    rw [hDf_poly 1]
    have h1 : (Fin.lastCases (C (1 : K) * X (Fin.last n)) (fun k => X k.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) = X := by
      funext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
    rw [h1, aeval_X_left_apply]
  set g0 : MvPolynomial (Fin (n + 1)) K := rename Fin.castSucc (specializeLast 0 g)
  have hG0_poly : (SPFormula.substFormula
      (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).polynomial =
      g0 := by
    rw [SPFormula.polynomial_substFormula]
    have heq : (aeval (fun i => (SPFormula.constInput
        (Fin.lastCases (Sum.inr (0 : K)) (Sum.inl ∘ Fin.castSucc)) i).polynomial) :
        MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K).toRingHom =
        (rename Fin.castSucc).toRingHom.comp (specializeLast (0 : K)) := by
      refine ringHom_ext (fun a => by simp [specializeLast_apply]) (fun i => ?_)
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [specializeLast_apply, lastVariableEquiv_X_last]
      · simp [specializeLast_apply, lastVariableEquiv_X_castSucc]
    exact RingHom.congr_fun heq g
  unfold pseudoResultantProdFormula
  rw [pseudoResultantNum_eq_sub, pseudoResultantDen_eq_pow, pseudoQuotientNum_eq_ite]
  by_cases hle : dg ≤ ds
  · rw [ite_eq_left hle, ite_eq_left hle]
    set Kcut := ds - dg
    set R := D ^ 2 - 1
    have hscale_g0 : ∀ c : K,
        aeval (Fin.lastCases (C c * X (Fin.last n)) (fun k => X k.castSucc) :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) g0 = g0 := by
      intro c
      have heq : (aeval (Fin.lastCases (C c * X (Fin.last n)) (fun k => X k.castSucc) :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)).comp (rename Fin.castSucc) =
          rename Fin.castSucc := by
        apply MvPolynomial.algHom_ext; intro k; simp
      exact AlgHom.congr_fun heq (specializeLast 0 g)
    have hD_ge2 : 2 ≤ D := by omega
    have hR_bound : (derivSq f * ∑ i ∈ range (Kcut + 1), g0 ^ (Kcut - i) * (g0 - g) ^ i).degreeOf
        (Fin.last n) ≤ R := by
      have hg0_deg : g0.degreeOf (Fin.last n) = 0 := by
        rw [← natDegree_lastVariableEquiv]
        have hC : lastVariableEquiv K n g0 = Polynomial.C (specializeLast 0 g) := by
          have h : (lastVariableEquiv K n).toAlgHom.comp (rename Fin.castSucc) =
              (Polynomial.CAlgHom (R := K)).comp (AlgHom.id K _) := by
            apply MvPolynomial.algHom_ext; intro k; simp [lastVariableEquiv_X_castSucc]
          exact AlgHom.congr_fun h _
        rw [hC, Polynomial.natDegree_C]
      have hgdiff_deg : (g0 - g).degreeOf (Fin.last n) ≤ dg := by
        rw [sub_eq_add_neg]
        exact (degreeOf_add_le _ _ _).trans (max_le (by omega) (by rw [degreeOf_neg]))
      have hsum_deg : (∑ i ∈ range (Kcut + 1), g0 ^ (Kcut - i) * (g0 - g) ^ i).degreeOf
          (Fin.last n) ≤ Kcut * dg := by
        refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
        have hiK : i ≤ Kcut := Nat.lt_succ_iff.1 (mem_range.1 hi)
        refine (degreeOf_mul_le _ _ _).trans ?_
        have h1 : (g0 ^ (Kcut - i)).degreeOf (Fin.last n) = 0 :=
          Nat.le_zero.1 ((degreeOf_pow_le _ _ _).trans (by rw [hg0_deg, mul_zero]))
        have h2 : ((g0 - g) ^ i).degreeOf (Fin.last n) ≤ i * dg :=
          (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left i hgdiff_deg)
        have h3 : i * dg ≤ Kcut * dg := Nat.mul_le_mul_right dg hiK
        omega
      have htot : (derivSq f * ∑ i ∈ range (Kcut + 1), g0 ^ (Kcut - i) * (g0 - g) ^ i).degreeOf
          (Fin.last n) ≤ ds + Kcut * dg :=
        (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left hsum_deg ds)
      have hquad : ds + Kcut * dg ≤ D ^ 2 - 1 := by
        have hds_le : ds ≤ 2 * D - 2 := by omega
        have hq : 4 * (ds + Kcut * dg) ≤ 4 * (D ^ 2 - 1) := by
          dsimp only [Kcut]
          have hds_z : (ds : ℤ) ≤ 2 * (D : ℤ) - 2 := by omega
          zify [hle, hD_ge2, show 1 ≤ D ^ 2 by nlinarith]
          nlinarith [sq_nonneg (2 * (dg : ℤ) - (ds : ℤ))]
        omega
      exact htot.trans hquad
    -- Evaluate `Qnum`.
    have hQnum_poly : (SPFormula.sumOn ((range (R + 1)) ×ˢ (range (Kcut + 1)))
        (fun ji => ∑ r ∈ range (Kcut + 1), lagrangeCoeff K R r ji.1) fun ji =>
          SPFormula.mul (Fin.append (fun _ : Fin 2 => scaledDerivLastFormula Dy (ji.1 : K) F_form)
            (Fin.append (fun _ : Fin (Kcut - ji.2) => SPFormula.substFormula
              (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form)
              (fun _ : Fin ji.2 => SPFormula.add ![1, -1]
                ![SPFormula.substFormula (SPFormula.constInput
                    (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form,
                  SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form])))).polynomial =
        truncLastVar Kcut (derivSq f * ∑ i ∈ range (Kcut + 1), g0 ^ (Kcut - i) * (g0 - g) ^ i) := by
      rw [SPFormula.polynomial_sumOn, Finset.sum_product,
        truncLastVar_eq_sum_scale (Kcut := Kcut) (R := R) hR_bound]
      refine sum_congr rfl fun j _ => ?_
      dsimp only
      rw [← Finset.mul_sum]
      congr 1
      rw [map_mul, map_sum, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [SPFormula.polynomial_mul, Fin.prod_univ_add, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin,
        SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul, map_neg, neg_one_mul, ← sub_eq_add_neg,
        hG0_poly, hDf_poly, SPFormula.polynomial_substFormula,
        funext (polynomial_scaleLastInput (j : K))]
      rw [map_mul, map_pow, map_pow, map_sub, hscale_g0, derivSq_eq_sq, map_pow]
    -- Evaluate `term1` and `term2` and conclude.
    dsimp only [Dy, f] at hDf0_poly hQnum_poly
    rw [SPFormula.polynomial_add, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul,
      map_neg, neg_one_mul, ← sub_eq_add_neg, SPFormula.polynomial_mul, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_two,
      hDf0_poly, hG0_poly, hQnum_poly, map_pow, derivSq_eq_sq]
    have hpow2 : g0 ^ (2 * Kcut + 2) = g0 ^ (Kcut + 1) * g0 ^ (Kcut + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow2]
    dsimp only [g0, f, g]
    ring
  · rw [ite_eq_right hle, ite_eq_right hle]
    dsimp only [Dy, f] at hDf0_poly
    have hsub0 : ds - dg = 0 := by omega
    rw [hsub0, zero_add, pow_one, zero_mul, sub_zero, SPFormula.polynomial_mul, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hDf0_poly, hG0_poly,
      derivSq_eq_sq,
      sq, g0, f]
    ring

theorem productDepth_pseudoResultantProdFormula_le {K : Type*} [Field K] {n D : ℕ}
    (F_form G_form : SPFormula K (n + 1)) :
    (pseudoResultantProdFormula F_form G_form D).productDepth ≤
      max F_form.productDepth G_form.productDepth + 2 := by
  set Δ := max F_form.productDepth G_form.productDepth
  have hF : F_form.productDepth ≤ Δ := le_max_left _ _
  have hG : G_form.productDepth ≤ Δ := le_max_right _ _
  have hDf : ∀ c : K, (scaledDerivLastFormula (F_form.polynomial.degreeOf (Fin.last n)) c
      F_form).productDepth ≤ Δ := fun c =>
    (productDepth_scaledDerivLastFormula_le _ c F_form).trans hF
  have hG0 : (SPFormula.substFormula
      (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).productDepth ≤
      Δ :=
    ((SPFormula.productDepth_substFormula_le (B := 0)
      (fun i => (SPFormula.productDepth_constInput _ i).le) G_form).trans_eq (add_zero _)).trans hG
  unfold pseudoResultantProdFormula
  dsimp only
  split_ifs
  · set Kcut := (derivSq F_form.polynomial).degreeOf (Fin.last n) -
      G_form.polynomial.degreeOf (Fin.last n)
    set R := D ^ 2 - 1
    set Df0 := scaledDerivLastFormula (F_form.polynomial.degreeOf (Fin.last n)) 1 F_form
    set G0 := SPFormula.substFormula
      (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form
    set qnumTerm : ℕ × ℕ → SPFormula K (n + 1) := fun ji =>
      let Df_j := scaledDerivLastFormula (F_form.polynomial.degreeOf (Fin.last n)) (ji.1 : K) F_form
      let G_j := SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form
      let Gdiff_j := SPFormula.add ![1, -1] ![G0, G_j]
      SPFormula.mul (Fin.append (fun _ : Fin 2 => Df_j)
        (Fin.append (fun _ : Fin (Kcut - ji.2) => G0) (fun _ : Fin ji.2 => Gdiff_j)))
    set Qnum := SPFormula.sumOn ((range (R + 1)) ×ˢ (range (Kcut + 1)))
      (fun ji => ∑ r ∈ range (Kcut + 1), lagrangeCoeff K R r ji.1) qnumTerm
    set term1 := SPFormula.mul (Fin.append (fun _ : Fin 2 => Df0)
      (fun _ : Fin (2 * Kcut + 2) => G0))
    set term2 := SPFormula.mul (Fin.append ![Qnum, G_form] (fun _ : Fin (Kcut + 1) => G0))
    have hterm1 : term1.productDepth ≤ Δ + 2 := by
      rw [show term1 = SPFormula.mul _ from rfl, SPFormula.productDepth_mul]
      have hsup : Finset.univ.sup (fun k => (Fin.append (fun _ : Fin 2 => Df0)
          (fun _ : Fin (2 * Kcut + 2) => G0) k).productDepth) ≤ Δ :=
        Finset.sup_le fun k _ => Fin.addCases
          (fun _ => by simpa [Df0] using hDf 1) (fun _ => by simpa [G0] using hG0) k
      omega
    have hqnumTerm : ∀ ji, (qnumTerm ji).productDepth ≤ Δ + 1 := by
      intro ji
      rw [show qnumTerm ji = SPFormula.mul _ from rfl, SPFormula.productDepth_mul]
      have hGdiff : (SPFormula.add ![1, -1]
          ![G0, SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form]).productDepth ≤ Δ := by
        rw [SPFormula.productDepth_add]
        refine Finset.sup_le fun t _ => ?_
        fin_cases t
        · exact hG0
        · exact ((SPFormula.productDepth_substFormula_le (B := 0)
            (fun i => (productDepth_scaleLastInput _ i).le) G_form).trans_eq (add_zero _)).trans hG
      have hsup : Finset.univ.sup (fun m =>
          (Fin.append (fun _ : Fin 2 => scaledDerivLastFormula
              (F_form.polynomial.degreeOf (Fin.last n)) (ji.1 : K) F_form)
            (Fin.append (fun _ : Fin (Kcut - ji.2) => G0)
              (fun _ : Fin ji.2 => SPFormula.add ![1, -1]
                ![G0, SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form])) m).productDepth)
            ≤ Δ := by
        refine Finset.sup_le fun m _ => Fin.addCases (fun _ => by simpa using hDf (ji.1 : K))
          (fun b1 => Fin.addCases (fun _ => by simpa [G0] using hG0)
            (fun _ => by simpa using hGdiff) b1) m
      omega
    have hQnum : Qnum.productDepth ≤ Δ + 1 :=
      SPFormula.productDepth_sumOn_le _ fun ji _ => hqnumTerm ji
    have hterm2 : term2.productDepth ≤ Δ + 2 := by
      rw [show term2 = SPFormula.mul _ from rfl, SPFormula.productDepth_mul]
      have hsup : Finset.univ.sup (fun k => (Fin.append ![Qnum, G_form]
          (fun _ : Fin (Kcut + 1) => G0) k).productDepth) ≤ Δ + 1 := by
        refine Finset.sup_le fun k _ => Fin.addCases (fun a => ?_)
          (fun _ => by simpa [G0] using hG0.trans (Nat.le_succ Δ)) k
        fin_cases a
        · simpa using hQnum
        · simpa using hG.trans (Nat.le_succ Δ)
      omega
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact hterm1
    · exact hterm2
  · rw [SPFormula.productDepth_mul]
    have hsup : Finset.univ.sup (fun j : Fin 4 =>
        (![scaledDerivLastFormula (F_form.polynomial.degreeOf (Fin.last n)) 1 F_form,
          scaledDerivLastFormula (F_form.polynomial.degreeOf (Fin.last n)) 1 F_form,
          SPFormula.substFormula
            (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form,
          SPFormula.substFormula
            (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form]
          j).productDepth) ≤ Δ := by
      refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · exact hDf 1
      · exact hDf 1
      · exact hG0
      · exact hG0
    exact (Nat.add_le_add_right hsup 1).trans (by omega)

theorem nodeCount_pseudoResultantProdFormula_le {K : Type*} [Field K] [CharZero K] {n D s₁ s₂ : ℕ}
    {F_form G_form : SPFormula K (n + 1)}
    (hfmon : (lastVariableEquiv K n F_form.polynomial).Monic)
    (hgmon : (lastVariableEquiv K n G_form.polynomial).Monic)
    (hdvd : G_form.polynomial ∣ F_form.polynomial)
    (hgdeg : 1 ≤ G_form.polynomial.degreeOf (Fin.last n))
    (hg0 : specializeLast 0 G_form.polynomial ≠ 0)
    (hD : F_form.polynomial.totalDegree ≤ D)
    (hs₁ : F_form.nodeCount ≤ s₁) (hs₂ : G_form.nodeCount ≤ s₂) :
    (pseudoResultantProdFormula F_form G_form D).nodeCount ≤ 11 * s₁ * s₂ * D ^ 5 := by
  have hs1_ge3 : 3 ≤ s₁ :=
    (three_le_nodeCount_of_dvd_and_const hfmon hgmon hdvd hgdeg hg0).trans hs₁
  have hs2_ge3 : 3 ≤ s₂ :=
    (three_le_nodeCount_of_monic_and_const_ne_zero hgmon hgdeg hg0).trans hs₂
  set ds := (derivSq F_form.polynomial).degreeOf (Fin.last n)
  set dg := G_form.polynomial.degreeOf (Fin.last n)
  set Dy := F_form.polynomial.degreeOf (Fin.last n)
  have hDy_le_D : Dy ≤ D := (degreeOf_le_totalDegree F_form.polynomial (Fin.last n)).trans hD
  have hD_pos : 1 ≤ D := by
    have hfd : 1 ≤ Dy := by
      obtain ⟨h, hfh⟩ := hdvd
      have h1 := Polynomial.natDegree_le_of_dvd (show lastVariableEquiv K n G_form.polynomial ∣
        lastVariableEquiv K n F_form.polynomial from ⟨lastVariableEquiv K n h, by
          rw [← map_mul, ← hfh]⟩) hfmon.ne_zero
      rw [natDegree_lastVariableEquiv, natDegree_lastVariableEquiv] at h1
      omega
    omega
  have hds_eq : ds = 2 * (Dy - 1) := natDegree_derivSq_of_monic hfmon
  have hDf_le : ∀ c : K, (scaledDerivLastFormula Dy c F_form).nodeCount ≤ 3 * s₁ * (D + 1) + 1 :=
    fun c => (nodeCount_scaledDerivLastFormula_le Dy c F_form).trans (by nlinarith)
  have hG0_le :
      (SPFormula.substFormula
        (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).nodeCount
      ≤ s₂ :=
    ((SPFormula.nodeCount_substFormula_le (S := 1)
      (fun i => (SPFormula.nodeCount_constInput _ i).le) le_rfl G_form).trans_eq (mul_one _)).trans
      hs₂
  have hGj_le : ∀ c : K,
      (SPFormula.substFormula (scaleLastInput c) G_form).nodeCount ≤ 2 * s₂ := fun c =>
    (SPFormula.nodeCount_substFormula_le (S := 2)
      (fun i => nodeCount_scaleLastInput_le c i) (by norm_num) G_form).trans (by nlinarith)
  unfold pseudoResultantProdFormula
  dsimp only
  by_cases hle : dg ≤ ds
  · rw [ite_eq_left hle]
    have hD_ge2 : 2 ≤ D := by omega
    set Kcut := ds - dg
    set R := D ^ 2 - 1
    have hK_le : Kcut ≤ 2 * D - 3 := by omega
    have hK1_le : Kcut + 1 ≤ 2 * D - 2 := by omega
    have hR1_eq : R + 1 = D ^ 2 := Nat.sub_add_cancel (by nlinarith)
    -- Bound each inner product term of `Qnum`.
    have hterm_le : ∀ ji ∈ (range (R + 1)) ×ˢ (range (Kcut + 1)),
        (SPFormula.mul (Fin.append (fun _ : Fin 2 => scaledDerivLastFormula Dy (ji.1 : K) F_form)
          (Fin.append (fun _ : Fin (Kcut - ji.2) => SPFormula.substFormula
            (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form)
            (fun _ : Fin ji.2 => SPFormula.add ![1, -1]
              ![SPFormula.substFormula (SPFormula.constInput
                  (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form,
                SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form])))).nodeCount ≤
          6 * s₁ * s₂ * D := by
      intro ji hji
      have hi_le : ji.2 ≤ Kcut := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hji).2)
      rw [Formula.nodeCount_gate, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 := hDf_le (ji.1 : K)
      have h2 := hGj_le (ji.1 : K)
      have h3 : (Kcut - ji.2) * (SPFormula.substFormula
          (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).nodeCount +
          ji.2 * ((SPFormula.substFormula (SPFormula.constInput
            (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).nodeCount +
            (SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form).nodeCount + 1) ≤
          Kcut * (3 * s₂ + 1) := by
        have hsub : Kcut - ji.2 + ji.2 = Kcut := Nat.sub_add_cancel hi_le
        have hA : (Kcut - ji.2) *
            (SPFormula.substFormula
              (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc)))
              G_form).nodeCount ≤
            (Kcut - ji.2) * (3 * s₂ + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hB : ji.2 * ((SPFormula.substFormula (SPFormula.constInput
            (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).nodeCount +
            (SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form).nodeCount + 1) ≤
            ji.2 * (3 * s₂ + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        calc _ ≤ (Kcut - ji.2) * (3 * s₂ + 1) + ji.2 * (3 * s₂ + 1) := Nat.add_le_add hA hB
          _ = (Kcut - ji.2 + ji.2) * (3 * s₂ + 1) := (Nat.add_mul _ _ _).symm
          _ = Kcut * (3 * s₂ + 1) := by rw [hsub]
      have hK3 : Kcut * (3 * s₂ + 1) ≤ (2 * D - 3) * (3 * s₂ + 1) :=
        Nat.mul_le_mul_right _ hK_le
      have hPart1 : 2 * (3 * s₁ * (D + 1) + 1) ≤ 3 * s₁ * s₂ * D + 2 := by
        have hD2' : 6 * s₁ ≤ 3 * s₁ * D := by nlinarith
        have hs2' : 9 * (s₁ * D) ≤ 3 * s₂ * (s₁ * D) := Nat.mul_le_mul_right _ (by omega)
        linarith [show 3 * s₁ * s₂ * D = 3 * s₂ * (s₁ * D) by ring]
      have hPart2 : (2 * D - 3) * (3 * s₂ + 1) + 3 ≤ 3 * s₁ * s₂ * D := by
        have hsub_le : (2 * D - 3) * (3 * s₂ + 1) + 3 * (3 * s₂ + 1) = (2 * D) * (3 * s₂ + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ 2 * D)]
        have h7 : 7 * (s₂ * D) ≤ 3 * s₁ * (s₂ * D) := Nat.mul_le_mul_right _ (by omega)
        have h2D : 2 * D ≤ s₂ * D := Nat.mul_le_mul_right D (by omega)
        linarith [show 3 * s₁ * s₂ * D = 3 * s₁ * (s₂ * D) by ring,
          show 2 * D * (3 * s₂ + 1) = 6 * (s₂ * D) + 2 * D by ring]
      linarith [show 6 * s₁ * s₂ * D = 3 * s₁ * s₂ * D + 3 * s₁ * s₂ * D by ring]
    have hQnum_le : (SPFormula.sumOn ((range (R + 1)) ×ˢ (range (Kcut + 1)))
        (fun ji => ∑ r ∈ range (Kcut + 1), lagrangeCoeff K R r ji.1) fun ji =>
          SPFormula.mul (Fin.append (fun _ : Fin 2 => scaledDerivLastFormula Dy (ji.1 : K) F_form)
            (Fin.append (fun _ : Fin (Kcut - ji.2) => SPFormula.substFormula
              (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form)
              (fun _ : Fin ji.2 => SPFormula.add ![1, -1]
                ![SPFormula.substFormula (SPFormula.constInput
                    (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form,
                  SPFormula.substFormula (scaleLastInput (ji.1 : K)) G_form])))).nodeCount ≤
        D ^ 2 * (2 * D - 2) * (6 * s₁ * s₂ * D) + 1 := by
      rw [SPFormula.nodeCount_sumOn]
      refine Nat.add_le_add_right ((sum_le_sum hterm_le).trans ?_) 1
      rw [sum_const, card_product, card_range, card_range, hR1_eq, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK1_le)
    rw [Formula.nodeCount_gate, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Formula.nodeCount_gate,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, Fin.sum_univ_two]
    have h1 := hDf_le 1
    have hmul_K1 : (Kcut + 1) * (SPFormula.substFormula
        (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).nodeCount ≤
        (2 * D - 2) * s₂ := Nat.mul_le_mul hK1_le hG0_le
    have hmul_2K2 : (2 * Kcut + 2) * (SPFormula.substFormula
        (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc))) G_form).nodeCount ≤
        2 * (2 * D - 2) * s₂ := by
      have : 2 * Kcut + 2 = 2 * (Kcut + 1) := by omega
      rw [this, mul_assoc]
      simpa [mul_assoc] using Nat.mul_le_mul_left 2 hmul_K1
    have hQnum_bound : D ^ 2 * (2 * D - 2) * (6 * s₁ * s₂ * D) ≤ 6 * s₁ * s₂ * D ^ 5 := by
      have h1' : 2 * D - 2 ≤ D ^ 2 := by
        have : 2 * D ≤ D * D := Nat.mul_le_mul_right D hD_ge2
        rw [sq]; omega
      have h2' : D ^ 2 * (2 * D - 2) * D ≤ D ^ 5 := by
        calc D ^ 2 * (2 * D - 2) * D ≤ D ^ 2 * D ^ 2 * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left (D ^ 2) h1')
          _ = D ^ 5 := by ring
      calc D ^ 2 * (2 * D - 2) * (6 * s₁ * s₂ * D)
          = 6 * s₁ * s₂ * (D ^ 2 * (2 * D - 2) * D) := by ring
        _ ≤ 6 * s₁ * s₂ * D ^ 5 := Nat.mul_le_mul_left _ h2'
    have hD5_ge_Dp1 : D + 1 ≤ D ^ 5 := by
      have h2D : D + 1 ≤ 2 * D := by omega
      have hD2 : 2 * D ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right D hD_ge2
      have hD5 : D ^ 2 ≤ D ^ 5 := Nat.pow_le_pow_right hD_pos (by norm_num)
      omega
    have hD5_ge_2D : 2 * D - 2 ≤ D ^ 5 := by
      have hD2 : 2 * D - 2 ≤ D ^ 2 := by
        have : 2 * D ≤ D * D := Nat.mul_le_mul_right D hD_ge2
        rw [sq]; omega
      exact hD2.trans (Nat.pow_le_pow_right hD_pos (by norm_num))
    have h1_le_D5 : 1 ≤ D ^ 5 := Nat.one_le_pow 5 D hD_pos
    have hA : 6 * s₁ * (D + 1) ≤ 2 * s₁ * s₂ * D ^ 5 := by
      have h1a : 6 * s₁ * (D + 1) ≤ 6 * s₁ * D ^ 5 := Nat.mul_le_mul_left (6 * s₁) hD5_ge_Dp1
      have h1b : 6 * (s₁ * D ^ 5) ≤ 2 * s₂ * (s₁ * D ^ 5) := Nat.mul_le_mul_right _ (by omega)
      linarith [show 6 * s₁ * D ^ 5 = 6 * (s₁ * D ^ 5) by ring,
        show 2 * s₁ * s₂ * D ^ 5 = 2 * s₂ * (s₁ * D ^ 5) by ring]
    have hB : 2 * (2 * D - 2) * s₂ + (2 * D - 2) * s₂ + s₂ ≤ 2 * s₁ * s₂ * D ^ 5 := by
      have h2a : (2 * D - 2) * s₂ ≤ s₂ * D ^ 5 := by
        simpa [mul_comm] using Nat.mul_le_mul_right s₂ hD5_ge_2D
      have h2b : s₂ ≤ s₂ * D ^ 5 := by simpa using Nat.mul_le_mul_left s₂ h1_le_D5
      have h2c : 4 * (s₂ * D ^ 5) ≤ 2 * s₁ * (s₂ * D ^ 5) := Nat.mul_le_mul_right _ (by omega)
      linarith [show 2 * s₁ * s₂ * D ^ 5 = 2 * s₁ * (s₂ * D ^ 5) by ring]
    have hC : 6 ≤ s₁ * s₂ * D ^ 5 := by
      have h9 : 9 ≤ s₁ * s₂ := Nat.mul_le_mul hs1_ge3 hs2_ge3
      have := Nat.mul_le_mul h9 h1_le_D5
      omega
    have hrest : 2 * (3 * s₁ * (D + 1) + 1) + 2 * (2 * D - 2) * s₂ + 1 +
        (1 + s₂ + (2 * D - 2) * s₂ + 1) + 1 ≤ 5 * s₁ * s₂ * D ^ 5 := by
      linarith [show 2 * (3 * s₁ * (D + 1) + 1) = 6 * s₁ * (D + 1) + 2 by ring]
    dsimp only [Dy] at h1 hQnum_le
    have hsum11 : 11 * s₁ * s₂ * D ^ 5 = 6 * s₁ * s₂ * D ^ 5 + 5 * s₁ * s₂ * D ^ 5 := by ring
    linarith [hsum11]
  · rw [ite_eq_right hle, Formula.nodeCount_gate, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h1 := hDf_le 1
    dsimp only [Dy] at h1
    have hD5 : D + 1 ≤ 2 * D ^ 5 := by
      have : D ≤ D ^ 5 := Nat.le_self_pow (by norm_num) D
      omega
    have h1D5 : 1 ≤ D ^ 5 := Nat.one_le_pow 5 D hD_pos
    have hA : 6 * s₁ * (D + 1) ≤ 4 * s₁ * s₂ * D ^ 5 := by
      have h1a : 6 * s₁ * (D + 1) ≤ 6 * s₁ * (2 * D ^ 5) := Nat.mul_le_mul_left _ hD5
      have h1b : 12 * (s₁ * D ^ 5) ≤ 4 * s₂ * (s₁ * D ^ 5) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith [show 6 * s₁ * (2 * D ^ 5) = 12 * (s₁ * D ^ 5) by ring,
        show 4 * s₁ * s₂ * D ^ 5 = 4 * s₂ * (s₁ * D ^ 5) by ring]
    have hB : 2 * s₂ ≤ s₁ * s₂ * D ^ 5 := by
      have h2a : 2 * s₂ ≤ 2 * (s₂ * D ^ 5) := Nat.mul_le_mul_left 2
        (by simpa using Nat.mul_le_mul_left s₂ h1D5)
      have h2b : 2 * (s₂ * D ^ 5) ≤ s₁ * (s₂ * D ^ 5) := Nat.mul_le_mul_right _ (by omega)
      linarith [show s₁ * s₂ * D ^ 5 = s₁ * (s₂ * D ^ 5) by ring]
    have hC : 3 ≤ s₁ * s₂ * D ^ 5 := by
      have h9 : 9 ≤ s₁ * s₂ := Nat.mul_le_mul hs1_ge3 hs2_ge3
      have := Nat.mul_le_mul h9 h1D5
      omega
    linarith [show 2 * (3 * s₁ * (D + 1) + 1) = 6 * s₁ * (D + 1) + 2 by ring]

private theorem totalDegree_lastVarDeriv_le {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    (lastVarDeriv f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  rw [lastVarDeriv_eq_pderiv, totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hc : (pderiv (Fin.last n) f).coeff m ≠ 0 := mem_support_iff.1 hm
  rw [coeff_pderiv] at hc
  have hmem : m + Finsupp.single (Fin.last n) 1 ∈ f.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hc
    exact hc rfl
  have hle := le_totalDegree hmem
  have hsum : (m + Finsupp.single (Fin.last n) 1).sum (fun _ e => e) =
      m.sum (fun _ e => e) + 1 := by
    change (m + Finsupp.single (Fin.last n) 1).degree = m.degree + 1
    rw [map_add, Finsupp.degree_single]
  omega

private theorem totalDegree_derivSq_le {R : Type*} [CommRing R] {n D : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} (hD : f.totalDegree ≤ D) :
    (derivSq f).totalDegree ≤ 2 * (D - 1) := by
  have hd : (lastVarDeriv f).totalDegree ≤ D - 1 :=
    (totalDegree_lastVarDeriv_le f).trans (Nat.sub_le_sub_right hD 1)
  rw [derivSq_eq_sq, sq]
  exact (totalDegree_mul _ _).trans (by omega)

private theorem specializeLast_zero_eq_aeval {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) :
    specializeLast (0 : R) p = aeval (Fin.lastCases (0 : MvPolynomial (Fin n) R) X) p := by
  have heq : (specializeLast (0 : R) : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R) =
      (aeval (Fin.lastCases (0 : MvPolynomial (Fin n) R) X)).toRingHom := by
    refine ringHom_ext (fun a => by simp [specializeLast_apply]) (fun i => ?_)
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [specializeLast_apply, lastVariableEquiv_X_last]
    · simp [specializeLast_apply, lastVariableEquiv_X_castSucc]
  exact RingHom.congr_fun heq p

private theorem totalDegree_specializeLast_zero_le {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) :
    (specializeLast (0 : R) p).totalDegree ≤ p.totalDegree := by
  classical
  set gmap : Fin (n + 1) → MvPolynomial (Fin n) R :=
    Fin.lastCases (motive := fun _ => MvPolynomial (Fin n) R) 0 X
  rw [specializeLast_zero_eq_aeval]
  change (aeval gmap p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ i ∈ m.support,
      ((aeval gmap) ((X i : MvPolynomial (Fin (n + 1)) R) ^ m i)).totalDegree ≤ m i := by
    intro i _
    rw [map_pow]
    refine (totalDegree_pow _ _).trans ?_
    refine (Nat.mul_le_mul_left (m i) ?_).trans_eq (mul_one _)
    rw [aeval_X]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [gmap]
    · simpa [gmap] using totalDegree_X_le (R := R) k
  exact (sum_le_sum hterm).trans (le_totalDegree hm)

private theorem totalDegree_truncLastVar_le {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) :
    (truncLastVar k p).totalDegree ≤ p.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hcoeff_ne : (truncLastVar k p).coeff m ≠ 0 := mem_support_iff.1 hm
  have hcoeff_eq : (truncLastVar k p).coeff m =
      if m (Fin.last n) ≤ k then p.coeff m else 0 := by
    have h1 := congrArg (fun q : Polynomial (MvPolynomial (Fin n) R) =>
      (q.coeff (m (Fin.last n))).coeff
        (m.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn))
      (lastVariableEquiv_truncLastVar k p)
    rw [coeff_polyTrunc] at h1
    have hmatch : ∀ r : MvPolynomial (Fin (n + 1)) R,
        ((lastVariableEquiv R n r).coeff (m (Fin.last n))).coeff
          (m.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) = r.coeff m := by
      intro r
      induction r using MvPolynomial.induction_on' with
      | monomial s a =>
        have hlv : lastVariableEquiv R n (monomial s a) =
            Polynomial.monomial (s (Fin.last n))
              (monomial (s.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) a) := by
          rw [monomial_eq, map_mul, lastVariableEquiv_C, Finsupp.prod, map_prod]
          simp_rw [map_pow]
          have hfin : (Finset.univ : Finset (Fin (n + 1))).prod (fun i =>
              (lastVariableEquiv R n (X i)) ^ (s i)) =
              Polynomial.C (∏ j : Fin n, X j ^ (s j.castSucc)) *
                Polynomial.X ^ (s (Fin.last n)) := by
            rw [Fin.prod_univ_castSucc]
            simp only [lastVariableEquiv_X_castSucc, lastVariableEquiv_X_last, ← Polynomial.C_pow,
              ← map_prod]
          have hprod_eq : (s.support.prod fun i => lastVariableEquiv R n (X i) ^ s i) =
              (Finset.univ : Finset (Fin (n + 1))).prod
                (fun i => lastVariableEquiv R n (X i) ^ s i) :=
            Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
              rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
          rw [hprod_eq, hfin, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
          congr 1
          rw [monomial_eq, Finsupp.prod]
          congr 1
          refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          have hj0 : s j.castSucc = 0 := by
            simpa [Finsupp.notMem_support_iff] using hj
          rw [hj0, pow_zero]
        rw [hlv, Polynomial.coeff_monomial, coeff_monomial]
        simp only [Finsupp.single_apply]
        by_cases hlast : s (Fin.last n) = m (Fin.last n)
        · rw [ite_eq_left hlast, coeff_monomial]
          by_cases hpref : s.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn =
              m.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
          · have hsm : s = m := by
              ext i
              refine Fin.lastCases hlast (fun j => ?_) i
              have := congrArg (fun f : Fin n →₀ ℕ => f j) hpref
              simpa using this
            rw [ite_eq_left hpref, ite_eq_left hsm]
          · have hsm : s ≠ m := fun h => hpref (by rw [h])
            rw [ite_eq_right hpref, ite_eq_right hsm]
        · have hsm : s ≠ m := fun h => hlast (by rw [h])
          rw [ite_eq_right hlast, ite_eq_right hsm]
          rfl
      | add r₁ r₂ hr₁ hr₂ =>
        rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
        exact congrArg₂ (· + ·) hr₁ hr₂
    rw [hmatch] at h1
    rw [h1]
    split_ifs
    · exact hmatch p
    · rfl
  rw [hcoeff_eq] at hcoeff_ne
  split_ifs at hcoeff_ne with hle
  · exact le_totalDegree (mem_support_iff.2 hcoeff_ne)
  · exact absurd rfl hcoeff_ne

theorem totalDegree_pseudoResultantProd_le {K : Type*} [Field K] {n D : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) K}
    (hfmon : (lastVariableEquiv K n f).Monic) (hdvd : g ∣ f)
    (hgdeg : 1 ≤ g.degreeOf (Fin.last n)) (hD : f.totalDegree ≤ D) :
    (pseudoResultantNum f g * rename Fin.castSucc (pseudoResultantDen f g)).totalDegree ≤
      5 * D ^ 2 := by
  have hgD : g.totalDegree ≤ D := by
    obtain ⟨h, hfh⟩ := hdvd
    have hf0 : f ≠ 0 := fun h0 => hfmon.ne_zero (by rw [h0, map_zero])
    have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [hfh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [hfh, h0, mul_zero])
    have hsum := totalDegree_mul_eq_of_isDomain hg0 hh0
    rw [← hfh] at hsum
    omega
  have hg0D : (rename Fin.castSucc (specializeLast 0 g)).totalDegree ≤ D :=
    (totalDegree_rename_le Fin.castSucc _).trans ((totalDegree_specializeLast_zero_le g).trans hgD)
  set ds := (derivSq f).degreeOf (Fin.last n)
  set dg := g.degreeOf (Fin.last n)
  have hds_le : ds ≤ 2 * (D - 1) :=
    (degreeOf_le_totalDegree (derivSq f) (Fin.last n)).trans (totalDegree_derivSq_le hD)
  have hSf_le : (derivSq f).totalDegree ≤ 2 * (D - 1) := totalDegree_derivSq_le hD
  rw [pseudoResultantNum_eq_sub, pseudoResultantDen_eq_pow, pseudoQuotientNum_eq_ite]
  by_cases hle : dg ≤ ds
  · rw [ite_eq_left hle]
    set Kcut := ds - dg
    set g0 : MvPolynomial (Fin (n + 1)) K := rename Fin.castSucc (specializeLast 0 g)
    have hD_ge2 : 2 ≤ D := by omega
    have hK_le : Kcut + 1 ≤ 2 * D := by omega
    have hPden_le : (rename Fin.castSucc (specializeLast 0 g ^ (Kcut + 1))).totalDegree ≤
        (Kcut + 1) * D := by
      rw [map_pow]
      exact (totalDegree_pow g0 (Kcut + 1)).trans (Nat.mul_le_mul_left _ hg0D)
    have hQnum_le : (truncLastVar Kcut (derivSq f * ∑ i ∈ range (Kcut + 1),
        g0 ^ (Kcut - i) * (g0 - g) ^ i)).totalDegree ≤ 2 * (D - 1) + Kcut * D := by
      refine (totalDegree_truncLastVar_le Kcut _).trans ((totalDegree_mul _ _).trans ?_)
      refine Nat.add_le_add hSf_le (totalDegree_finsetSum_le fun i hi => ?_)
      have hiK : i ≤ Kcut := Nat.lt_succ_iff.1 (mem_range.1 hi)
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (g0 ^ (Kcut - i)).totalDegree ≤ (Kcut - i) * D :=
        (totalDegree_pow g0 _).trans (Nat.mul_le_mul_left _ hg0D)
      have hdiff : (g0 - g).totalDegree ≤ D :=
        (totalDegree_sub g0 g).trans (max_le hg0D hgD)
      have h2 : ((g0 - g) ^ i).totalDegree ≤ i * D :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hdiff)
      calc (g0 ^ (Kcut - i)).totalDegree + ((g0 - g) ^ i).totalDegree
          ≤ (Kcut - i) * D + i * D := Nat.add_le_add h1 h2
        _ = (Kcut - i + i) * D := (Nat.add_mul _ _ _).symm
        _ = Kcut * D := by rw [Nat.sub_add_cancel hiK]
    have hPnum_le : (rename Fin.castSucc (specializeLast 0 g ^ (Kcut + 1)) * derivSq f -
        truncLastVar Kcut (derivSq f * ∑ i ∈ range (Kcut + 1), g0 ^ (Kcut - i) * (g0 - g) ^ i) *
          g).totalDegree ≤ 2 * (D - 1) + (Kcut + 1) * D := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by omega)
      · exact (totalDegree_mul _ _).trans (by
          have : 2 * (D - 1) + Kcut * D + D = 2 * (D - 1) + (Kcut + 1) * D := by ring
          omega)
    refine (totalDegree_mul _ _).trans ?_
    have h2Dm1 : 2 * (D - 1) ≤ 2 * D := by omega
    have hKmul : (Kcut + 1) * D ≤ 2 * D * D := Nat.mul_le_mul_right D hK_le
    nlinarith
  · rw [ite_eq_right hle]
    have hsub0 : ds - dg = 0 := by omega
    rw [hsub0, zero_add, pow_one, zero_mul, sub_zero]
    have hD_pos : 1 ≤ D := by
      have : 1 ≤ g.totalDegree := hgdeg.trans (degreeOf_le_totalDegree g (Fin.last n))
      omega
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add hg0D hSf_le)) hg0D).trans ?_
    have h2Dm1 : 2 * (D - 1) ≤ 2 * D := by omega
    nlinarith

/-- **Lemma `lem:starting-point-for-newton-iteration`** (L374–401):
for `f = g * h ∈ F[x, y]` of degree at most `D`, monic in `y`, with `g` monic irreducible in `y`,
`g ∤ h`, `g(x, 0) ≠ 0`, and constant-depth formulas `F_form` (depth `≤ Δ₁`, size `≤ s₁`) and
`G_form` (depth `≤ Δ₂`, size `≤ s₂`), any hitting set `H` for `(n + 1)`-variate formulas of
product-depth `≤ max Δ₁ Δ₂ + 2`, size `≤ 11 * s₁ * s₂ * D ^ 5`, and degree `≤ 5 * D ^ 2`
contains a point `aVec = (a, a_{n+1}) ∈ H` such that `g(a, 0) ≠ 0` and
`R_{f(a, y), g(a, y)}(y) ≠ 0` (yielding a multiplicity-1 starting point for Newton iteration). -/
theorem starting_point_for_newton_iteration {F : Type*} [Field F] [CharZero F]
    {n D Δ₁ Δ₂ s₁ s₂ : ℕ}
    {f g h : MvPolynomial (Fin (n + 1)) F}
    (hfdeg : f.totalDegree ≤ D) (hfmon : (lastVariableEquiv F n f).Monic)
    (hfac : f = g * h) (hgmon : (lastVariableEquiv F n g).Monic)
    (hgirr : Irreducible g) (hndvd : ¬ g ∣ h) (hg0 : specializeLast 0 g ≠ 0)
    {F_form G_form : SPFormula F (n + 1)}
    (hF : F_form.polynomial = f) (hFΔ : F_form.productDepth ≤ Δ₁) (hFs : F_form.nodeCount ≤ s₁)
    (hG : G_form.polynomial = g) (hGΔ : G_form.productDepth ≤ Δ₂) (hGs : G_form.nodeCount ≤ s₂)
    {H : Finset (Fin (n + 1) → F)}
    (hH : IsHittingSet H {p : MvPolynomial (Fin (n + 1)) F |
      ∃ C : SPFormula F (n + 1), C.polynomial = p ∧ C.productDepth ≤ max Δ₁ Δ₂ + 2 ∧
        C.nodeCount ≤ 11 * s₁ * s₂ * D ^ 5 ∧ p.totalDegree ≤ 5 * D ^ 2}) :
    ∃ aVec ∈ H,
      eval (Fin.snoc (aVec ∘ Fin.castSucc) 0) g ≠ 0 ∧
      uniPseudoResultant (evalPrefixPoly (aVec ∘ Fin.castSucc) f)
        (evalPrefixPoly (aVec ∘ Fin.castSucc) g) ≠ 0 := by
  have hgdeg : 1 ≤ g.degreeOf (Fin.last n) := by
    by_contra hlt
    have h0 : g.degreeOf (Fin.last n) = 0 := by omega
    have hC : lastVariableEquiv F n g = Polynomial.C ((lastVariableEquiv F n g).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by rwa [natDegree_lastVariableEquiv])
    have hlc : (lastVariableEquiv F n g).coeff 0 = 1 := by
      have := hgmon.coeff_natDegree
      rwa [natDegree_lastVariableEquiv, h0] at this
    rw [hlc, map_one] at hC
    have hg1 : g = 1 := (lastVariableEquiv F n).injective (hC.trans (map_one _).symm)
    exact hgirr.not_isUnit (hg1 ▸ isUnit_one)
  set P := pseudoResultantNum f g * rename Fin.castSucc (pseudoResultantDen f g)
  obtain ⟨hPnum_ne, hPden_ne⟩ := pseudoResultantNum_ne_zero hfmon hfac hgirr hndvd hgdeg hg0
  have hP_ne : P ≠ 0 :=
    mul_ne_zero hPnum_ne (fun h0 => hPden_ne (rename_injective _ (Fin.castSucc_injective n)
      (h0.trans (map_zero _).symm)))
  have hP_mem : P ∈ {p : MvPolynomial (Fin (n + 1)) F |
      ∃ C : SPFormula F (n + 1), C.polynomial = p ∧ C.productDepth ≤ max Δ₁ Δ₂ + 2 ∧
        C.nodeCount ≤ 11 * s₁ * s₂ * D ^ 5 ∧ p.totalDegree ≤ 5 * D ^ 2} := by
    refine ⟨pseudoResultantProdFormula F_form G_form D, ?_, ?_, ?_, ?_⟩
    · rw [polynomial_pseudoResultantProdFormula (hF ▸ hfmon) (hG ▸ hgdeg) (hF ▸ hfdeg),
        hF, hG]
    · exact (productDepth_pseudoResultantProdFormula_le F_form G_form).trans
        (Nat.add_le_add_right (max_le_max hFΔ hGΔ) 2)
    · exact nodeCount_pseudoResultantProdFormula_le (hF ▸ hfmon) (hG ▸ hgmon)
        (hF ▸ hG ▸ ⟨h, hfac⟩) (hG ▸ hgdeg) (hG ▸ hg0) (hF ▸ hfdeg) hFs hGs
    · exact totalDegree_pseudoResultantProd_le hfmon ⟨h, hfac⟩ hgdeg hfdeg
  obtain ⟨aVec, haVec_mem, haVec_eval⟩ := hH P hP_mem hP_ne
  set a : Fin n → F := aVec ∘ Fin.castSucc
  rw [map_mul] at haVec_eval
  have hnum_ne : eval aVec (pseudoResultantNum f g) ≠ 0 := left_ne_zero_of_mul haVec_eval
  have hden_ren_ne : eval aVec (rename Fin.castSucc (pseudoResultantDen f g)) ≠ 0 :=
    right_ne_zero_of_mul haVec_eval
  have hden_ne : eval a (pseudoResultantDen f g) ≠ 0 := by
    rwa [eval_rename] at hden_ren_ne
  have hg0_a : eval (Fin.snoc a 0) g ≠ 0 := by
    intro h0
    have hsp0 : eval a (specializeLast 0 g) = 0 := by rwa [eval_specializeLast_zero]
    rw [pseudoResultantDen_eq_pow] at hden_ne
    rw [map_pow, hsp0, zero_pow (Nat.succ_ne_zero _)] at hden_ne
    exact hden_ne rfl
  have hR_ne : uniPseudoResultant (evalPrefixPoly a f) (evalPrefixPoly a g) ≠ 0 := by
    intro hR0
    have heq := evalPrefixPoly_pseudoResultantNum a hfmon
      (natDegree_evalPrefixPoly_of_monic' a hgmon) hg0_a
    rw [hR0, mul_zero] at heq
    have hsnoc : Fin.snoc a (aVec (Fin.last n)) = aVec := by
      funext i
      refine Fin.lastCases (by simp) (fun k => by simp [a]) i
    have hev0 := congrArg (Polynomial.eval (aVec (Fin.last n))) heq
    rw [Polynomial.eval_zero, eval_evalPrefixPoly, hsnoc] at hev0
    exact hnum_ne hev0.symm
  exact ⟨aVec, haVec_mem, hg0_a, hR_ne⟩

/-- **Companion starting-point lemma when `g(x, 0) = 0`** (i.e., `g = y`, Algorithm 1 edge case):
if `f = g * h` is monic in `y` with `g` monic irreducible in `y`, `g ∤ h`, and `g(x, 0) = 0`,
then `g = y`, `∂_y f(x, 0) = h(x, 0) ≠ 0`, and any hitting set `H` for `(n + 1)`-variate formulas
of depth `≤ max Δ₁ Δ₂ + 2`, size `≤ 11 * s₁ * s₂ * D ^ 5`, and degree `≤ 5 * D ^ 2` contains a
point `aVec ∈ H` such that with `a := aVec ∘ Fin.castSucc`, `u = 0` is a multiplicity-1 root of
`f(a, y)` with `g(a, 0) = 0`, `h(a, 0) ≠ 0`, and `(∂_y f)(a, 0) ≠ 0`. -/
theorem starting_point_of_zero_const_factor {F : Type*} [Field F] [CharZero F]
    {n D Δ₁ Δ₂ s₁ s₂ : ℕ}
    {f g h : MvPolynomial (Fin (n + 1)) F}
    (hfdeg : f.totalDegree ≤ D)
    (hfac : f = g * h) (hgmon : (lastVariableEquiv F n g).Monic)
    (hgirr : Irreducible g) (hndvd : ¬ g ∣ h) (hg0 : specializeLast 0 g = 0)
    {F_form : SPFormula F (n + 1)}
    (hF : F_form.polynomial = f) (hFΔ : F_form.productDepth ≤ Δ₁) (hFs : F_form.nodeCount ≤ s₁)
    (hs₂ : 1 ≤ s₂)
    {H : Finset (Fin (n + 1) → F)}
    (hH : IsHittingSet H {p : MvPolynomial (Fin (n + 1)) F |
      ∃ C : SPFormula F (n + 1), C.polynomial = p ∧ C.productDepth ≤ max Δ₁ Δ₂ + 2 ∧
        C.nodeCount ≤ 11 * s₁ * s₂ * D ^ 5 ∧ p.totalDegree ≤ 5 * D ^ 2}) :
    g = X (Fin.last n) ∧
      ∃ aVec ∈ H,
        let a := aVec ∘ Fin.castSucc
        (evalPrefixPoly a g).eval 0 = 0 ∧
        (evalPrefixPoly a f).eval 0 = 0 ∧
        (evalPrefixPoly a h).eval 0 ≠ 0 ∧
        (evalPrefixPoly a f).derivative.eval 0 ≠ 0 ∧
        (evalPrefixPoly a f).rootMultiplicity 0 = 1 := by
  have hy_dvd_g : X (Fin.last n) ∣ g := by
    have h0 : (lastVariableEquiv F n g).coeff 0 = 0 := by rwa [coeff_zero_lastVariableEquiv]
    have hXdvd : Polynomial.X ∣ lastVariableEquiv F n g :=
      Polynomial.X_dvd_iff.2 h0
    obtain ⟨q, hq⟩ := hXdvd
    refine ⟨(lastVariableEquiv F n).symm q, ?_⟩
    apply (lastVariableEquiv F n).injective
    rw [map_mul, lastVariableEquiv_X_last, (lastVariableEquiv F n).apply_symm_apply]
    exact hq
  have hy_irr : Irreducible (X (Fin.last n) : MvPolynomial (Fin (n + 1)) F) := by
    rw [← MulEquiv.irreducible_iff (f := (lastVariableEquiv F n).toMulEquiv)]
    change Irreducible (lastVariableEquiv F n (X (Fin.last n)))
    rw [lastVariableEquiv_X_last]
    exact Polynomial.irreducible_X
  have hg_eq_y : g = X (Fin.last n) := by
    obtain ⟨u, hu⟩ := hy_dvd_g
    rcases hgirr.isUnit_or_isUnit hu with hXu | hu_unit
    · exact absurd hXu hy_irr.not_isUnit
    · have hlc := congrArg (fun p => (lastVariableEquiv F n p).leadingCoeff) hu
      rw [hgmon.leadingCoeff, map_mul, lastVariableEquiv_X_last, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_X, one_mul] at hlc
      have hdeg_u : (lastVariableEquiv F n u).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit
          (hu_unit.map (lastVariableEquiv F n).toRingHom)
      have hu1 : u = 1 := by
        apply (lastVariableEquiv F n).injective
        rw [map_one, Polynomial.eq_C_of_natDegree_eq_zero hdeg_u]
        rw [Polynomial.leadingCoeff, hdeg_u] at hlc
        rw [← hlc, map_one]
      rw [hu1, mul_one] at hu
      exact hu
  refine ⟨hg_eq_y, ?_⟩
  have hh0_ne : specializeLast 0 h ≠ 0 := by
    intro h0
    apply hndvd
    rw [hg_eq_y]
    have hc0 : (lastVariableEquiv F n h).coeff 0 = 0 := by rwa [coeff_zero_lastVariableEquiv]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 hc0
    exact ⟨(lastVariableEquiv F n).symm q, by
      apply (lastVariableEquiv F n).injective
      rw [map_mul, lastVariableEquiv_X_last, (lastVariableEquiv F n).apply_symm_apply]
      exact hq⟩
  have hdf0_eq : specializeLast 0 (lastVarDeriv f) = specializeLast 0 h := by
    rw [← coeff_zero_lastVariableEquiv, ← coeff_zero_lastVariableEquiv,
      lastVariableEquiv_lastVarDeriv, hfac, hg_eq_y, map_mul, lastVariableEquiv_X_last,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_mul_zero, add_zero]
  set P := rename Fin.castSucc (specializeLast 0 (lastVarDeriv f))
  have hP_ne : P ≠ 0 := fun h0 =>
    hh0_ne (hdf0_eq ▸ rename_injective _ (Fin.castSucc_injective n) (h0.trans (map_zero _).symm))
  set Dy := f.degreeOf (Fin.last n)
  have hDy_pos : 1 ≤ Dy := by
    dsimp only [Dy]
    rw [← natDegree_lastVariableEquiv, hfac, hg_eq_y, map_mul, lastVariableEquiv_X_last]
    have hh_ne : lastVariableEquiv F n h ≠ 0 := fun h0 =>
      hh0_ne (by rw [← coeff_zero_lastVariableEquiv, h0, Polynomial.coeff_zero])
    rw [Polynomial.natDegree_X_mul hh_ne]
    omega
  have hD_pos : 1 ≤ D := hDy_pos.trans ((degreeOf_le_totalDegree f (Fin.last n)).trans hfdeg)
  have hs1_pos : 1 ≤ s₁ := (Nat.succ_le_of_lt (Formula.nodeCount_pos F_form)).trans hFs
  have hs2_pos : 1 ≤ s₂ := hs₂
  set C_form : SPFormula F (n + 1) :=
    SPFormula.substFormula (SPFormula.constInput (Fin.lastCases (.inr 0) (.inl ∘ Fin.castSucc)))
      (derivLastFormula 1 Dy F_form)
  have hC_poly : C_form.polynomial = P := by
    dsimp only [C_form]
    rw [SPFormula.polynomial_substFormula,
      polynomial_derivLastFormula (hF ▸ le_rfl) 1, hF, iteratedLastVarDeriv_one]
    have heq : (aeval (fun i => (SPFormula.constInput
        (Fin.lastCases (Sum.inr (0 : F)) (Sum.inl ∘ Fin.castSucc)) i).polynomial) :
        MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F).toRingHom =
        (rename Fin.castSucc).toRingHom.comp (specializeLast (0 : F)) := by
      refine ringHom_ext (fun a => by simp [specializeLast_apply]) (fun i => ?_)
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [specializeLast_apply, lastVariableEquiv_X_last]
      · simp [specializeLast_apply, lastVariableEquiv_X_castSucc]
    exact RingHom.congr_fun heq (lastVarDeriv f)
  have hC_depth : C_form.productDepth ≤ max Δ₁ Δ₂ + 2 := by
    have h1 : C_form.productDepth ≤ (derivLastFormula 1 Dy F_form).productDepth :=
      (SPFormula.productDepth_substFormula_le (B := 0)
        (fun i => (SPFormula.productDepth_constInput _ i).le)
        (derivLastFormula 1 Dy F_form)).trans_eq (add_zero _)
    have h2 := productDepth_derivLastFormula_le 1 Dy F_form
    omega
  have hC_size : C_form.nodeCount ≤ 11 * s₁ * s₂ * D ^ 5 := by
    have h1 : C_form.nodeCount ≤ (derivLastFormula 1 Dy F_form).nodeCount :=
      (SPFormula.nodeCount_substFormula_le (S := 1)
        (fun i => (SPFormula.nodeCount_constInput _ i).le) le_rfl
        (derivLastFormula 1 Dy F_form)).trans_eq (mul_one _)
    have hDy_le_D : Dy ≤ D := (degreeOf_le_totalDegree f (Fin.last n)).trans hfdeg
    have h2 := nodeCount_derivLastFormula_le_eight (r := 1) hDy_pos hFs
    have hD35 : Dy ^ 3 ≤ D ^ 5 := by
      calc Dy ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left hDy_le_D 3
        _ ≤ D ^ 5 := Nat.pow_le_pow_right hD_pos (by norm_num)
    have hmul : 8 * s₁ * Dy ^ 3 ≤ 11 * s₁ * s₂ * D ^ 5 := by
      have h1' : 8 * s₁ * Dy ^ 3 ≤ 8 * s₁ * D ^ 5 := Nat.mul_le_mul_left _ hD35
      have h2' : 8 * (s₁ * D ^ 5) ≤ 11 * s₂ * (s₁ * D ^ 5) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith [show 8 * s₁ * D ^ 5 = 8 * (s₁ * D ^ 5) by ring,
        show 11 * s₁ * s₂ * D ^ 5 = 11 * s₂ * (s₁ * D ^ 5) by ring]
    exact h1.trans (h2.trans hmul)
  have hP_deg : P.totalDegree ≤ 5 * D ^ 2 := by
    have h1 := totalDegree_specializeLast_zero_le (lastVarDeriv f)
    have h2 : (lastVarDeriv f).totalDegree ≤ D :=
      (totalDegree_lastVarDeriv_le f).trans ((Nat.sub_le _ _).trans hfdeg)
    have h3 : P.totalDegree ≤ D := (totalDegree_rename_le Fin.castSucc _).trans (h1.trans h2)
    nlinarith
  obtain ⟨aVec, haVec_mem, haVec_eval⟩ := hH P ⟨C_form, hC_poly, hC_depth, hC_size, hP_deg⟩ hP_ne
  refine ⟨aVec, haVec_mem, ?_⟩
  set a := aVec ∘ Fin.castSucc
  have hPa_ne : eval a (specializeLast 0 (lastVarDeriv f)) ≠ 0 := by
    simpa [P, eval_rename, a] using haVec_eval
  have hg_ev0 : (evalPrefixPoly a g).eval 0 = 0 := by
    rw [eval_evalPrefixPoly, ← eval_specializeLast_zero, hg0, map_zero]
  have hf_ev0 : (evalPrefixPoly a f).eval 0 = 0 := by
    rw [hfac, evalPrefixPoly_mul, Polynomial.eval_mul, hg_ev0, zero_mul]
  have hh_ev0 : (evalPrefixPoly a h).eval 0 ≠ 0 := by
    rw [eval_evalPrefixPoly, ← eval_specializeLast_zero, ← hdf0_eq]
    exact hPa_ne
  have hdf_ev0 : (evalPrefixPoly a f).derivative.eval 0 ≠ 0 := by
    rw [← evalPrefixPoly_lastVarDeriv, eval_evalPrefixPoly, ← eval_specializeLast_zero]
    exact hPa_ne
  have hfa_ne : evalPrefixPoly a f ≠ 0 := fun h0 =>
    hdf_ev0 (by rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero])
  have hmult1 : (evalPrefixPoly a f).rootMultiplicity 0 = 1 := by
    have hpos : 1 ≤ (evalPrefixPoly a f).rootMultiplicity 0 :=
      Nat.succ_le_iff.2 ((Polynomial.rootMultiplicity_pos hfa_ne).2 hf_ev0)
    have hle1 : (evalPrefixPoly a f).rootMultiplicity 0 ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (evalPrefixPoly a f).rootMultiplicity 0 := by omega
      obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd (evalPrefixPoly a f) 0
      simp only [map_zero, sub_zero] at hq
      have hX_dvd : Polynomial.X ∣ (evalPrefixPoly a f).derivative := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
          mul_one]
        have hp1 : (Polynomial.X : Polynomial F) ^ ((evalPrefixPoly a f).rootMultiplicity 0) =
            Polynomial.X *
              (Polynomial.X : Polynomial F) ^ ((evalPrefixPoly a f).rootMultiplicity 0 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        have hp2 : (Polynomial.X : Polynomial F) ^ ((evalPrefixPoly a f).rootMultiplicity 0 - 1) =
            Polynomial.X *
              (Polynomial.X : Polynomial F) ^ ((evalPrefixPoly a f).rootMultiplicity 0 - 2) := by
          rw [← pow_succ', show (evalPrefixPoly a f).rootMultiplicity 0 - 2 + 1 =
            (evalPrefixPoly a f).rootMultiplicity 0 - 1 by omega]
        refine dvd_add ?_ ?_
        · rw [hp2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
        · rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hc0 : (evalPrefixPoly a f).derivative.coeff 0 = 0 := Polynomial.X_dvd_iff.1 hX_dvd
      rw [Polynomial.coeff_zero_eq_eval_zero] at hc0
      exact hdf_ev0 hc0
    omega
  exact ⟨hg_ev0, hf_ev0, hh_ev0, hdf_ev0, hmult1⟩

end Papers.arxiv_2403_01965

end
