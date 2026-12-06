module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.SLPConstruct

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `PolySLP` Combinators and Chebyshev/Dirichlet Compilers

Reusable `PolySLP` constructions (`PolySLP.combine`, `PolySLP.add`, `PolySLP.sub`, `PolySLP.mul`,
`PolySLP.sq`, `PolySLP.ofIntSLP`, `PolySLP.chebyshevT`, `PolySLP.dirichlet`) together with their
evaluation specifications, gate-count bounds, and polynomial-time certificates, plus the Chebyshev
and Dirichlet kernel identity `T_{2r+1}(X) - 1 = (X - 1) D_r(X)^2`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Polynomial Turing.MultiTapeTM

/-! ### Chebyshev and Dirichlet Kernel Identities -/

/-- The Dirichlet-Chebyshev kernel `D_r(X) = 1 + 2 ∑_{t=1}^r T_t(X) ∈ ℤ[X]`. -/
noncomputable def dirichletPoly (r : ℕ) : ℤ[X] :=
  1 + 2 * ∑ t ∈ Finset.Icc 1 r, Chebyshev.T ℤ (t : ℤ)

private theorem dirichletPoly_zero : dirichletPoly 0 = 1 := by
  simp [dirichletPoly]

private theorem dirichletPoly_succ (r : ℕ) :
    dirichletPoly (r + 1) = dirichletPoly r + 2 * Chebyshev.T ℤ ((r + 1 : ℕ) : ℤ) := by
  unfold dirichletPoly
  rw [Finset.sum_Icc_succ_top (by omega)]
  ring

/-- Telescoping identity: `(X - 1) * D_r(X) = T_{r+1}(X) - T_r(X)`. -/
private theorem X_sub_one_mul_dirichletPoly (r : ℕ) :
    (X - 1) * dirichletPoly r = Chebyshev.T ℤ ((r + 1 : ℕ) : ℤ) - Chebyshev.T ℤ (r : ℤ) := by
  induction r with
  | zero =>
    simp [dirichletPoly_zero, Chebyshev.T_zero, Chebyshev.T_one]
  | succ r ih =>
    rw [dirichletPoly_succ, mul_add, ih]
    have hrec : Chebyshev.T ℤ (((r + 1 + 1 : ℕ) : ℤ)) =
        2 * X * Chebyshev.T ℤ ((r + 1 : ℕ) : ℤ) - Chebyshev.T ℤ (r : ℤ) := by
      have := Chebyshev.T_add_two (R := ℤ) (r : ℤ)
      rw [show (r : ℤ) + 2 = ((r + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring] at this
      exact this
    linear_combination -hrec

/-- Fundamental odd-Chebyshev factorization:
`T_{2r + 1}(X) - 1 = (X - 1) * (dirichletPoly r) ^ 2`. -/
theorem T_odd_sub_one_eq (r : ℕ) :
    Chebyshev.T ℤ ((2 * r + 1 : ℕ) : ℤ) - 1 = (X - 1) * (dirichletPoly r) ^ 2 := by
  induction r with
  | zero =>
    simp [dirichletPoly_zero, Chebyshev.T_one]
  | succ r ih =>
    have hdiff : (X - 1) * (dirichletPoly (r + 1)) ^ 2 - (X - 1) * (dirichletPoly r) ^ 2 =
        ((X - 1) * dirichletPoly (r + 1) + (X - 1) * dirichletPoly r) *
          (dirichletPoly (r + 1) - dirichletPoly r) := by ring
    rw [X_sub_one_mul_dirichletPoly (r + 1), X_sub_one_mul_dirichletPoly r,
      dirichletPoly_succ r] at hdiff
    have hprod1 := Chebyshev.T_mul_T (R := ℤ) ((r + 1 + 1 : ℕ) : ℤ) ((r + 1 : ℕ) : ℤ)
    have hprod2 := Chebyshev.T_mul_T (R := ℤ) (r : ℤ) ((r + 1 : ℕ) : ℤ)
    have hneg1 : Chebyshev.T ℤ ((r : ℤ) - ((r + 1 : ℕ) : ℤ)) = Chebyshev.T ℤ 1 := by
      rw [show (r : ℤ) - ((r + 1 : ℕ) : ℤ) = -1 by push_cast; ring, Chebyshev.T_neg_one,
        Chebyshev.T_one]
    have hpos1 : Chebyshev.T ℤ (((r + 1 + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = Chebyshev.T ℤ 1 := by
      rw [show ((r + 1 + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = 1 by push_cast; ring]
    have hsum1 : ((r + 1 + 1 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) = ((2 * (r + 1) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hsum2 : (r : ℤ) + ((r + 1 : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsum1, hpos1] at hprod1
    rw [hsum2, hneg1] at hprod2
    have hD : dirichletPoly (r + 1) = dirichletPoly r + 2 * Chebyshev.T ℤ ((r + 1 : ℕ) : ℤ) :=
      dirichletPoly_succ r
    rw [hD]
    linear_combination ih - hdiff - hprod1 + hprod2

/-- `D_r(1) = 2r + 1`. -/
theorem dirichletPoly_eval_one (r : ℕ) : (dirichletPoly r).eval 1 = (2 * r + 1 : ℤ) := by
  unfold dirichletPoly
  have hsum : (∑ t ∈ Finset.Icc 1 r, Chebyshev.T ℤ (t : ℤ)).eval 1 = (r : ℤ) := by
    change (Polynomial.evalRingHom (1 : ℤ)) (∑ t ∈ Finset.Icc 1 r, Chebyshev.T ℤ (t : ℤ)) = (r : ℤ)
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Chebyshev.T_eval_one, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [eval_add, eval_one, eval_mul, eval_ofNat, hsum]
  ring

/-- For `x > 1` and `m ≥ 1`, `(T ℝ m).eval x > 1`. -/
private theorem T_eval_gt_one_of_gt_one {x : ℝ} (hx : 1 < x) :
    ∀ m : ℕ, 1 ≤ m → 1 < (Chebyshev.T ℝ (m : ℤ)).eval x ∧
      (Chebyshev.T ℝ (m : ℤ)).eval x < (Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval x := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by rfl]
      simp only [Chebyshev.T_one, eval_X, Chebyshev.T_two, eval_sub, eval_mul, eval_pow,
        eval_ofNat, eval_one]
      exact ⟨hx, by nlinarith⟩
    | succ m =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hrec : (Chebyshev.T ℝ ((m + 3 : ℕ) : ℤ)).eval x =
          2 * x * (Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval x -
            (Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval x := by
        have h := congrArg (eval x) (Chebyshev.T_add_two (R := ℝ) ((m + 1 : ℕ) : ℤ))
        rw [show ((m + 1 : ℕ) : ℤ) + 2 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
          show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at h
        simpa [eval_sub, eval_mul, eval_X, eval_ofNat] using h
      refine ⟨lt_trans h1 h2, ?_⟩
      rw [hrec]
      nlinarith

/-- Characterization of real solutions to `T_m(x) = 1` for `m ≥ 1`:
`x = cos(2 π k / m)` for some `k : ℤ`. -/
theorem T_eval_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (Chebyshev.T ℝ (m : ℤ)).eval x = 1 ↔
      ∃ k : ℤ, x = Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
  constructor
  · intro h1
    have habs : |x| ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rcases lt_or_ge x 0 with hneg | hnn
      · have hgt1 : 1 < -x := by rw [abs_of_neg hneg] at hgt; exact hgt
        have hT := (T_eval_gt_one_of_gt_one hgt1 m hm).1
        have hnegT := Chebyshev.T_eval_neg (R := ℝ) (m : ℤ) (-x)
        rw [neg_neg] at hnegT
        have habs_sign : |(((m : ℤ).negOnePow : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (m : ℤ).negOnePow with h | h <;> simp [h]
        have habsT : |(Chebyshev.T ℝ (m : ℤ)).eval x| = |(Chebyshev.T ℝ (m : ℤ)).eval (-x)| := by
          rw [hnegT, abs_mul, habs_sign, one_mul]
        rw [h1, abs_one, abs_of_pos (by linarith)] at habsT
        linarith
      · have hgt1 : 1 < x := by rw [abs_of_nonneg hnn] at hgt; exact hgt
        linarith [(T_eval_gt_one_of_gt_one hgt1 m hm).1]
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp habs
    let θ : ℝ := Real.arccos x
    have hcosθ : Real.cos θ = x := Real.cos_arccos hx_mem.1 hx_mem.2
    have hcos_m : Real.cos ((m : ℝ) * θ) = 1 := by
      rw [← hcosθ, Chebyshev.T_real_cos] at h1
      simpa using h1
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_m
    refine ⟨k, ?_⟩
    rw [← hcosθ]
    congr 1
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hm_ne]
    linarith
  · rintro ⟨k, rfl⟩
    rw [Chebyshev.T_real_cos]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have harg : ((m : ℤ) : ℝ) * (2 * Real.pi * (k : ℝ) / (m : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hm_ne]
    rw [harg]
    exact (Real.cos_eq_one_iff _).mpr ⟨k, rfl⟩

/-! ### Polynomial SLP Combinators (`combine`, `ofIntSLP`, `chebyshevT`, `dirichlet`) -/

namespace PolySLP

/-- Helper: appending `gs₂.map (shiftTwo gs₁.length)` after `gs₁` evaluates `gs₂` on `[1, X]`. -/
private theorem evalRegs_append_shiftTwo {R : Type*} [Ring R] (c x : R) (gs₁ gs₂ : List SLPGate)
    (hvalid : IsValidGates 2 gs₂) :
    evalRegs (evalRegs [c, x] gs₁) (gs₂.map (shiftTwo gs₁.length)) =
      evalRegs [c, x] gs₁ ++ (evalRegs [c, x] gs₂).drop 2 := by
  induction gs₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    have hgs : IsValidGates 2 gs := fun i hi => by
      have := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    have hg : g.lhs < 2 + gs.length ∧ g.rhs < 2 + gs.length := by
      have := hvalid gs.length (by simp)
      simpa using this
    rw [List.map_append, List.map_singleton, evalRegs_append_singleton, ih hgs,
      evalRegs_append_singleton, List.drop_append_of_le_length (by simp), ← List.append_assoc]
    congr 2
    have hget : ∀ idx < 2 + gs.length,
        (evalRegs [c, x] gs₁ ++ (evalRegs [c, x] gs).drop 2).getD
          (if idx < 2 then idx else idx + gs₁.length) 0 =
        (evalRegs [c, x] gs).getD idx 0 := by
      intro idx hidx
      have hlen1 : (evalRegs [c, x] gs₁).length = 2 + gs₁.length := by simp
      have hlen2 : (evalRegs [c, x] gs).length = 2 + gs.length := by simp
      have hlenD : ((evalRegs [c, x] gs).drop 2).length = gs.length := by simp [hlen2]
      by_cases h2 : idx < 2
      · simp only [h2, ↓reduceIte]
        have h1 := getD_evalRegs_append_left [c, x] [] gs₁ (j := idx) (by simp; omega)
        have h2' := getD_evalRegs_append_left [c, x] [] gs (j := idx) (by simp; omega)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1]; omega),
          List.getElem_append_left (by rw [hlen1]; omega),
          ← List.getD_eq_getElem _ _ (by rw [hlen1]; omega)]
        simpa using h1.trans h2'.symm
      · simp only [h2, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlenD]; omega),
          List.getElem_append_right (by rw [hlen1]; omega)]
        have hsub : idx + gs₁.length - (evalRegs [c, x] gs₁).length = idx - 2 := by
          rw [hlen1]; omega
        simp only [hsub, List.getElem_drop]
        rw [List.getD_eq_getElem _ _ (by rw [hlen2]; omega)]
        congr 1; omega
    simp only [shiftTwo_op, shiftTwo_lhs, shiftTwo_rhs, hget g.lhs hg.1, hget g.rhs hg.2]

private theorem isValidGates_append_shiftTwo {gs₁ gs₂ : List SLPGate}
    (h₁ : IsValidGates 2 gs₁) (h₂ : IsValidGates 2 gs₂) :
    IsValidGates 2 (gs₁ ++ gs₂.map (shiftTwo gs₁.length)) := by
  refine isValidGates_append h₁ ?_
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map]
  have h := h₂ i hi
  simp only [shiftTwo_lhs, shiftTwo_rhs]
  constructor <;> split_ifs <;> omega

@[fun_prop]
private theorem computableInPolyTime_shiftTwo :
    ComputableInPolyTime (fun p : ℕ × SLPGate => shiftTwo p.1 p.2)
      (encPair encNat encSLPGate) encSLPGate := by
  have hoff :
      ComputableInPolyTime (fun p : ℕ × SLPGate => p.1) (encPair encNat encSLPGate) encNat := by
    fun_prop
  have hop : ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.op)
      (encPair encNat encSLPGate) encSLPOp := by fun_prop
  have hl : ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.lhs)
      (encPair encNat encSLPGate) encNat := by fun_prop
  have hr : ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.rhs)
      (encPair encNat encSLPGate) encNat := by fun_prop
  have hl' : ComputableInPolyTime
      (fun p : ℕ × SLPGate => if p.2.lhs < 2 then p.2.lhs else p.2.lhs + p.1)
      (encPair encNat encSLPGate) encNat :=
    (ComputableInPolyTime.ite (hl.binary_lt' (ComputableInPolyTime.const 2))
      hl (hl.binary_add' hoff)).of_enc_eq fun p => congrArg encNat (by
        by_cases h : p.2.lhs < 2 <;> simp [h])
  have hr' : ComputableInPolyTime
      (fun p : ℕ × SLPGate => if p.2.rhs < 2 then p.2.rhs else p.2.rhs + p.1)
      (encPair encNat encSLPGate) encNat :=
    (ComputableInPolyTime.ite (hr.binary_lt' (ComputableInPolyTime.const 2))
      hr (hr.binary_add' hoff)).of_enc_eq fun p => congrArg encNat (by
        by_cases h : p.2.rhs < 2 <;> simp [h])
  exact computableInPolyTime_slpGate_mk hop hl' hr'

/-- Combine two univariate polynomial SLPs with a binary ring operation `op`. -/
def combine (op : SLPOp) (P Q : PolySLP) : PolySLP :=
  let outQ := if Q.gates.length = 0 then 1 else 1 + P.gates.length + Q.gates.length
  let gs := P.gates ++ Q.gates.map (shiftTwo P.gates.length)
  ⟨gs ++ [⟨op, 1 + P.gates.length, outQ⟩], by
    refine isValidGates_append_singleton (isValidGates_append_shiftTwo P.valid Q.valid) ?_ ?_
    · simp [gs]; omega
    · simp only [gs, outQ, List.length_append, List.length_map]
      split_ifs <;> omega⟩

@[simp]
theorem eval_combine (op : SLPOp) (P Q : PolySLP) :
    (combine op P Q).eval = op.eval P.eval Q.eval := by
  unfold combine eval
  rw [evalOutput_append_singleton]
  set gs₂ := Q.gates.map (shiftTwo P.gates.length)
  have hregs : evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (P.gates ++ gs₂) =
      evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates ++
        (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) Q.gates).drop 2 := by
    rw [evalRegs_append]
    exact evalRegs_append_shiftTwo 1 Polynomial.X P.gates Q.gates Q.valid
  have hleft : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (P.gates ++ gs₂)).getD
      (1 + P.gates.length) 0 = P.eval := by
    rw [getD_evalRegs_append_left [1, Polynomial.X] P.gates gs₂ (by simp)]
    have h := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
      (by simp) P.gates
    have heq : ([1, Polynomial.X] : List (Polynomial ℤ)).length + P.gates.length - 1 =
        1 + P.gates.length := by simp
    rw [heq] at h
    simpa [eval] using h.symm
  have hright : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (P.gates ++ gs₂)).getD
      (if Q.gates.length = 0 then 1 else 1 + P.gates.length + Q.gates.length) 0 = Q.eval := by
    rw [hregs]
    by_cases hq : Q.gates.length = 0
    · have hnil : Q.gates = [] := List.eq_nil_of_length_eq_zero hq
      simp only [hnil, List.length_nil, ↓reduceIte, eval_eq_evalOutput, evalOutput_nil]
      have h1 := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] P.gates
        (j := 1) (by simp)
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_append, length_evalRegs]; simp; omega),
        List.getElem_append_left (by rw [length_evalRegs]; simp; omega),
        ← List.getD_eq_getElem _ 0 (by rw [length_evalRegs]; simp; omega)]
      simpa using h1
    · simp only [hq, ↓reduceIte]
      have hlenP : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).length =
          2 + P.gates.length := by simp
      have hlenQ : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) Q.gates).length =
          2 + Q.gates.length := by simp
      have hlenD : ((evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) Q.gates).drop 2).length =
          Q.gates.length := by simp [hlenQ]
      have hidx_lt : 1 + P.gates.length + Q.gates.length <
          (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates ++
            (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) Q.gates).drop 2).length := by
        rw [List.length_append, hlenP, hlenD]; omega
      rw [List.getD_eq_getElem _ 0 hidx_lt, List.getElem_append_right (by rw [hlenP]; omega)]
      have hsub : 1 + P.gates.length + Q.gates.length -
          (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).length =
          Q.gates.length - 1 := by rw [hlenP]; omega
      simp only [hsub, List.getElem_drop]
      have hQ := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
        (by simp) Q.gates
      have heqQ : ([1, Polynomial.X] : List (Polynomial ℤ)).length + Q.gates.length - 1 =
          1 + Q.gates.length := by simp
      rw [heqQ] at hQ
      rw [eval, hQ, List.getD_eq_getElem _ 0 (by rw [hlenQ]; omega)]
      congr 1; omega
  rw [hleft, hright]; rfl

@[simp]
theorem size_combine (op : SLPOp) (P Q : PolySLP) :
    (combine op P Q).size = P.size + Q.size + 1 := by
  simp [combine, size]; omega

@[fun_prop]
theorem computableInPolyTime_combine (op : SLPOp) :
    ComputableInPolyTime (fun p : PolySLP × PolySLP => combine op p.1 p.2)
      (encPair encPolySLP encPolySLP) encPolySLP := by
  have hP : ComputableInPolyTime (fun p : PolySLP × PolySLP => p.1.gates)
      (encPair encPolySLP encPolySLP) (encList encSLPGate) := by fun_prop
  have hQ : ComputableInPolyTime (fun p : PolySLP × PolySLP => p.2.gates)
      (encPair encPolySLP encPolySLP) (encList encSLPGate) := by fun_prop
  have hlenP : ComputableInPolyTime (fun p : PolySLP × PolySLP => p.1.gates.length)
      (encPair encPolySLP encPolySLP) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encSLPGate).comp hP)
  have hlenQ : ComputableInPolyTime (fun p : PolySLP × PolySLP => p.2.gates.length)
      (encPair encPolySLP encPolySLP) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encSLPGate).comp hQ)
  have hmapped := ComputableInPolyTime.mapWith computableInPolyTime_shiftTwo hlenP hQ
  have hpref := (ComputableInPolyTime.listAppend encSLPGate).comp (hP.prod hmapped)
  have h1P := (ComputableInPolyTime.const 1).binary_add' hlenP
  have hcond : ComputableInPolyTime (fun p : PolySLP × PolySLP => decide (p.2.gates.length = 0))
      (encPair encPolySLP encPolySLP) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hlenQ)).of_enc_eq
      fun p => congrArg encBool (by cases h : p.2.gates.length <;> simp [h])
  have houtQ : ComputableInPolyTime
      (fun p : PolySLP × PolySLP =>
        if p.2.gates.length = 0 then 1 else 1 + p.1.gates.length + p.2.gates.length)
      (encPair encPolySLP encPolySLP) encNat :=
    (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 1)
      (h1P.binary_add' hlenQ)).of_enc_eq fun p => congrArg encNat (by
        by_cases h : p.2.gates.length = 0 <;> simp [h])
  have hsing := ComputableInPolyTime.cons'
    (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const op) h1P houtQ)
    (ComputableInPolyTime.const [])
  have hall := (ComputableInPolyTime.listAppend encSLPGate).comp (hpref.prod hsing)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-- Add two univariate polynomial SLPs. -/
def add (P Q : PolySLP) : PolySLP := combine .add P Q
/-- Subtract two univariate polynomial SLPs. -/
def sub (P Q : PolySLP) : PolySLP := combine .sub P Q
/-- Multiply two univariate polynomial SLPs. -/
def mul (P Q : PolySLP) : PolySLP := combine .mul P Q

@[simp] theorem eval_add (P Q : PolySLP) : (add P Q).eval = P.eval + Q.eval := eval_combine .add P Q
@[simp] theorem eval_sub (P Q : PolySLP) : (sub P Q).eval = P.eval - Q.eval := eval_combine .sub P Q
@[simp] theorem eval_mul (P Q : PolySLP) : (mul P Q).eval = P.eval * Q.eval := eval_combine .mul P Q

@[fun_prop] theorem computableInPolyTime_add :
    ComputableInPolyTime (fun p : PolySLP × PolySLP => add p.1 p.2)
      (encPair encPolySLP encPolySLP) encPolySLP := computableInPolyTime_combine .add
@[fun_prop] theorem computableInPolyTime_sub :
    ComputableInPolyTime (fun p : PolySLP × PolySLP => sub p.1 p.2)
      (encPair encPolySLP encPolySLP) encPolySLP := computableInPolyTime_combine .sub
@[fun_prop] theorem computableInPolyTime_mul :
    ComputableInPolyTime (fun p : PolySLP × PolySLP => mul p.1 p.2)
      (encPair encPolySLP encPolySLP) encPolySLP := computableInPolyTime_combine .mul

/-- Square a univariate polynomial SLP in a single gate. -/
def sq (P : PolySLP) : PolySLP :=
  ⟨P.gates ++ [⟨.mul, 1 + P.gates.length, 1 + P.gates.length⟩],
    isValidGates_append_singleton P.valid (by dsimp; omega) (by dsimp; omega)⟩

@[simp]
theorem eval_sq (P : PolySLP) : P.sq.eval = P.eval ^ 2 := by
  unfold sq eval
  rw [evalOutput_append_singleton, SLPOp.eval_mul]
  have h := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
    (by simp) P.gates
  have heq : ([1, Polynomial.X] : List (Polynomial ℤ)).length + P.gates.length - 1 =
      1 + P.gates.length := by simp
  rw [heq] at h
  rw [← h, _root_.sq]

@[fun_prop]
theorem computableInPolyTime_sq : ComputableInPolyTime PolySLP.sq encPolySLP encPolySLP := by
  have hgs : ComputableInPolyTime PolySLP.gates encPolySLP (encList encSLPGate) := by fun_prop
  have hlen : ComputableInPolyTime (fun P : PolySLP => 1 + P.gates.length) encPolySLP encNat :=
    (ComputableInPolyTime.const 1).binary_add'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encSLPGate).comp hgs))
  have hsing := ComputableInPolyTime.cons'
    (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hlen hlen)
    (ComputableInPolyTime.const [])
  have hall := (ComputableInPolyTime.listAppend encSLPGate).comp (hgs.prod hsing)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-- Embed an integer SLP `Q` as a constant univariate polynomial SLP `C Q.eval`. -/
def ofIntSLP (Q : IntSLP) : PolySLP :=
  let outQ := if Q.gates.length = 0 then 0 else Q.gates.length + 1
  ⟨Q.gates.map (SLPGate.shiftNonzero 1) ++ [⟨.mul, 0, outQ⟩], by
    have hmap : IsValidGates 2 (Q.gates.map (SLPGate.shiftNonzero 1)) := by
      intro i hi
      rw [List.length_map] at hi
      rw [List.getElem_map]
      have h := Q.valid i hi
      simp only [SLPGate.shiftNonzero_lhs, SLPGate.shiftNonzero_rhs]
      constructor <;> split_ifs <;> omega
    refine isValidGates_append_singleton hmap (by simp) ?_
    simp only [outQ, List.length_map]
    split_ifs <;> omega⟩

@[simp]
theorem size_ofIntSLP (Q : IntSLP) : (ofIntSLP Q).size = Q.size + 1 := by
  simp [ofIntSLP, size_eq_length, IntSLP.size_eq_length]

@[simp]
theorem eval_ofIntSLP (Q : IntSLP) : (ofIntSLP Q).eval = Polynomial.C Q.eval := by
  have hgen : ∀ (gs : List SLPGate), IsValidGates 1 gs →
      evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (gs.map (SLPGate.shiftNonzero 1)) =
        [1, Polynomial.X] ++ ((evalRegs ([1] : List ℤ) gs).tail).map Polynomial.C := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton gs g ih =>
      intro hvalid
      have hgs : IsValidGates 1 gs := fun i hi => by
        have := hvalid i (by simp; omega)
        simpa [List.getElem_append_left hi] using this
      have hg : g.lhs < 1 + gs.length ∧ g.rhs < 1 + gs.length := by
        have := hvalid gs.length (by simp); simpa using this
      rw [List.map_append, List.map_singleton, evalRegs_append_singleton, ih hgs,
        evalRegs_append_singleton]
      have htail : (evalRegs ([1] : List ℤ) gs ++
          [g.op.eval ((evalRegs ([1] : List ℤ) gs).getD g.lhs 0)
            ((evalRegs ([1] : List ℤ) gs).getD g.rhs 0)]).tail =
          (evalRegs ([1] : List ℤ) gs).tail ++
            [g.op.eval ((evalRegs ([1] : List ℤ) gs).getD g.lhs 0)
              ((evalRegs ([1] : List ℤ) gs).getD g.rhs 0)] := by
        cases h : evalRegs ([1] : List ℤ) gs with
        | nil => have := congrArg List.length h; simp at this
        | cons a as => simp
      rw [htail, List.map_append, List.map_singleton, ← List.append_assoc, SLPOp.map_eval]
      congr 2
      have hget : ∀ idx < 1 + gs.length,
          ([1, Polynomial.X] ++ ((evalRegs ([1] : List ℤ) gs).tail).map Polynomial.C).getD
            (if idx = 0 then 0 else idx + 1) 0 =
          Polynomial.C ((evalRegs ([1] : List ℤ) gs).getD idx 0) := by
        intro idx hidx
        have hlen_gs : (evalRegs ([1] : List ℤ) gs).length = 1 + gs.length := by simp
        have hlen_t :
            (((evalRegs ([1] : List ℤ) gs).tail).map Polynomial.C).length = gs.length := by
          simp [hlen_gs]
        cases idx with
        | zero =>
          simp only [↓reduceIte, List.cons_append, List.getD_cons_zero]
          have h0 := getD_evalRegs_append_left ([1] : List ℤ) [] gs (j := 0) (by simp)
          have h0' : (evalRegs ([1] : List ℤ) gs).getD 0 0 = 1 := by simpa using h0
          rw [h0', map_one]
        | succ k =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          rw [List.getD_eq_getElem _ 0 (by simp; omega),
            List.getElem_append_right (by simp)]
          have hsub : k + 1 + 1 - ([1, Polynomial.X] : List (Polynomial ℤ)).length = k := by simp
          simp only [hsub, List.getElem_map]
          rw [List.getD_eq_getElem _ 0 (by rw [hlen_gs]; omega), List.getElem_tail _]
      simp only [SLPGate.shiftNonzero_op, SLPGate.shiftNonzero_lhs, SLPGate.shiftNonzero_rhs,
        hget g.lhs hg.1, hget g.rhs hg.2]
  unfold ofIntSLP eval
  rw [evalOutput_append_singleton, SLPOp.eval_mul, hgen Q.gates Q.valid]
  have h0 : ([1, Polynomial.X] ++ ((evalRegs ([1] : List ℤ) Q.gates).tail).map Polynomial.C).getD
      0 0 = 1 := by simp
  rw [h0, one_mul]
  cases hQ : Q.gates with
  | nil => simp [IntSLP.eval_eq_evalOutput, hQ]
  | cons g gs =>
    have hne : (g :: gs).length ≠ 0 := by simp
    simp only [hne, ↓reduceIte]
    have hlen_gs : (evalRegs ([1] : List ℤ) (g :: gs)).length = 1 + (g :: gs).length := by simp
    rw [List.getD_eq_getElem _ 0 (by simp),
      List.getElem_append_right (by simp)]
    have hsub : (g :: gs).length + 1 - ([1, Polynomial.X] : List (Polynomial ℤ)).length =
        gs.length := by simp
    simp only [hsub, List.getElem_map]
    have hQev := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) (g :: gs)
    simp only [List.length_singleton, Nat.add_sub_cancel_left] at hQev
    rw [IntSLP.eval_eq_evalOutput, hQ, hQev, List.getD_eq_getElem _ 0 (by rw [hlen_gs]; simp),
      List.getElem_tail _]
    simp

@[fun_prop]
theorem computableInPolyTime_ofIntSLP :
    ComputableInPolyTime ofIntSLP IntSLP.encIntSLP encPolySLP := by
  have hgs : ComputableInPolyTime IntSLP.gates IntSLP.encIntSLP (encList encSLPGate) := by fun_prop
  have hlen : ComputableInPolyTime (fun Q : IntSLP => Q.gates.length) IntSLP.encIntSLP encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encSLPGate).comp hgs)
  have hmap := ComputableInPolyTime.mapWith computableInPolyTime_shiftNonzero
    (ComputableInPolyTime.const 1) hgs
  have hout : ComputableInPolyTime
      (fun Q : IntSLP => if Q.gates.length = 0 then 0 else Q.gates.length + 1)
      IntSLP.encIntSLP encNat := by
    have hcond : ComputableInPolyTime (fun Q : IntSLP => decide (Q.gates.length = 0))
        IntSLP.encIntSLP encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hlen)).of_enc_eq
        fun Q => congrArg encBool (by cases h : Q.gates.length <;> simp [h])
    exact (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0)
      (hlen.binary_add' (ComputableInPolyTime.const 1))).of_enc_eq fun Q => congrArg encNat (by
        by_cases h : Q.gates.length = 0 <;> simp [h])
  have hsing := ComputableInPolyTime.cons'
    (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
      (ComputableInPolyTime.const 0) hout)
    (ComputableInPolyTime.const [])
  have hall := (ComputableInPolyTime.listAppend encSLPGate).comp (hmap.prod hsing)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-! #### Chebyshev `T_q(P)` and Dirichlet `D_r(P)` SLP Compilers -/

/-- Register index holding `T_k(U)` inside the Chebyshev block starting at register `b`. -/
def chebReg (b k : ℕ) : ℕ :=
  if k = 0 then b else if k = 1 then b + 1 else b + 3 + 2 * (k - 2) + 1

/-- Gate block appended to `gs` (with `b = 2 + gs.length`, `u < b` holding `U`) to compute
`T_0(U), ..., T_q(U)` at registers `chebReg b 0, ..., chebReg b q`, ending with `T_q(U)`. -/
def chebBlock (b u q : ℕ) : List SLPGate :=
  [⟨.mul, 0, 0⟩, ⟨.mul, 0, u⟩, ⟨.add, u, u⟩] ++
  (List.range (q - 1)).flatMap (fun k =>
    [⟨.mul, b + 2, chebReg b (k + 1)⟩, ⟨.sub, b + 3 + 2 * k, chebReg b k⟩]) ++
  [⟨.mul, 0, chebReg b q⟩]

private theorem length_chebBlock (b u q : ℕ) :
    (chebBlock b u q).length = 4 + 2 * (q - 1) := by
  have hflat : ((List.range (q - 1)).flatMap fun k =>
      [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
       SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)]).length = 2 * (q - 1) := by
    rw [List.length_flatMap]
    have hmap : ((List.range (q - 1)).map fun k =>
        ([SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
          SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)]).length) =
        List.replicate (q - 1) 2 := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  simp only [chebBlock, List.length_append, List.length_cons, List.length_nil, hflat]
  omega

private theorem chebBlock_valid {b u q : ℕ} (hu : u < b) (hb : 2 ≤ b) :
    IsValidGates b (chebBlock b u q) := by
  -- Prove validity of the prefix without the final copy gate by induction on `q - 1`.
  have hpref : ∀ m : ℕ,
      IsValidGates b ([SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
        (List.range m).flatMap (fun k =>
          [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
           SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.length_cons,
        List.length_nil] at hi
      match i with
      | 0 => simp; omega
      | 1 => simp; omega
      | 2 => simp; omega
      | i + 3 => omega
    | succ m ih =>
      have hlen : ([SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
          (List.range m).flatMap (fun k =>
            [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
             SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])).length =
          3 + 2 * m := by
        rw [List.length_append, List.length_flatMap]
        have hmap : ((List.range m).map fun k =>
            ([SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
              SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)]).length) = List.replicate m 2 := by
          apply List.ext_getElem (by simp); intro i _ _; simp
        rw [hmap, List.sum_replicate, smul_eq_mul]; simp; omega
      have hrew : [SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
          (List.range (m + 1)).flatMap (fun k =>
            [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
             SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)]) =
          (([SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
            (List.range m).flatMap (fun k =>
              [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
               SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])) ++
            [SLPGate.mk .mul (b + 2) (chebReg b (m + 1))]) ++
          [SLPGate.mk .sub (b + 3 + 2 * m) (chebReg b m)] := by
        simp [List.range_succ, List.flatMap_append, List.append_assoc]
      rw [hrew]
      have h1 := isValidGates_append_singleton ih (g := ⟨.mul, b + 2, chebReg b (m + 1)⟩)
        (by rw [hlen]; dsimp only; omega)
        (by rw [hlen]; dsimp only; unfold chebReg; split_ifs <;> omega)
      exact isValidGates_append_singleton h1 (g := ⟨.sub, b + 3 + 2 * m, chebReg b m⟩)
        (by rw [List.length_append, List.length_singleton, hlen]; dsimp only; omega)
        (by rw [List.length_append, List.length_singleton, hlen]; dsimp only
            unfold chebReg; split_ifs <;> omega)
  unfold chebBlock
  refine isValidGates_append_singleton (hpref (q - 1)) (by dsimp only; omega) ?_
  have hlen : ([SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
      (List.range (q - 1)).flatMap (fun k =>
        [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
         SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])).length =
      3 + 2 * (q - 1) := by
    have := length_chebBlock b u q
    simp only [chebBlock, List.length_append, List.length_cons, List.length_nil] at this
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [hlen]; dsimp only; unfold chebReg; split_ifs <;> omega

private theorem chebBlock_eval_regs {gs : List SLPGate} {u : ℕ}
    (hu : u < 2 + gs.length) (q : ℕ) :
    let b := 2 + gs.length
    let regs0 := evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs
    let U := regs0.getD u 0
    let regs := evalRegs regs0 (chebBlock b u q)
    (∀ k ≤ q, regs.getD (chebReg b k) 0 = (Chebyshev.T ℤ (k : ℤ)).comp U) ∧
      regs.getLastD 0 = (Chebyshev.T ℤ (q : ℤ)).comp U := by
  intro b regs0 U regs
  have hlen0 : regs0.length = b := by simp [regs0, b]
  have hreg0 : regs0.getD 0 0 = 1 := by
    have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] gs
      (j := 0) (by simp)
    simpa [regs0] using this
  -- First prove the register invariant on the prefix before the final copy gate.
  have hpref : ∀ m : ℕ,
      let pref := [SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
        (List.range m).flatMap (fun k =>
          [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
           SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])
      let r := evalRegs regs0 pref
      r.length = b + 3 + 2 * m ∧
      r.getD 0 0 = 1 ∧
      r.getD (b + 2) 0 = 2 * U ∧
      ∀ k ≤ m + 1, r.getD (chebReg b k) 0 = (Chebyshev.T ℤ (k : ℤ)).comp U := by
    intro m
    induction m with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, List.append_nil, mul_zero, add_zero]
      have hstep : evalRegs regs0 [⟨.mul, 0, 0⟩, ⟨.mul, 0, u⟩, ⟨.add, u, u⟩] =
          regs0 ++ [1, U, 2 * U] := by
        have hget0 : ∀ (l : List (Polynomial ℤ)) (x : Polynomial ℤ) (idx : ℕ),
            idx < l.length → (l ++ [x]).getD idx 0 = l.getD idx 0 := by
          intro l x idx hidx
          rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_left hidx,
            List.getD_eq_getElem _ 0 hidx]
        simp only [evalRegs_cons, evalRegs_nil, SLPOp.eval_mul, SLPOp.eval_add, hreg0, one_mul]
        rw [hget0 regs0 1 0 (by rw [hlen0]; omega), hget0 regs0 1 u (by rw [hlen0]; omega),
          hreg0, one_mul,
          hget0 (regs0 ++ [1]) U u (by simp [hlen0]; omega),
          hget0 regs0 1 u (by rw [hlen0]; omega)]
        simp only [List.append_assoc, List.cons_append, List.nil_append, U, two_mul]
      rw [hstep]
      refine ⟨by simp [hlen0], ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ 0 (by simp [hlen0]),
          List.getElem_append_left (by rw [hlen0]; omega),
          ← List.getD_eq_getElem _ 0 (by rw [hlen0]; omega), hreg0]
      · rw [List.getD_eq_getElem _ 0 (by simp [hlen0]),
          List.getElem_append_right (by rw [hlen0]; omega)]
        simp [hlen0]
      · intro k hk
        match k with
        | 0 =>
          simp only [chebReg, ↓reduceIte, Nat.cast_zero, Chebyshev.T_zero, one_comp]
          rw [List.getD_eq_getElem _ 0 (by simp [hlen0]),
            List.getElem_append_right (by rw [hlen0])]
          simp [hlen0]
        | 1 =>
          simp only [chebReg, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, Chebyshev.T_one, X_comp]
          rw [List.getD_eq_getElem _ 0 (by simp [hlen0]),
            List.getElem_append_right (by rw [hlen0]; omega)]
          simp [hlen0]
        | k + 2 => omega
    | succ m ih =>
      obtain ⟨hlenm, hr0, h2U, hT⟩ := ih
      set prefm := [SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
        (List.range m).flatMap (fun k =>
          [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
           SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])
      set rm := evalRegs regs0 prefm
      have hrew : [SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
          (List.range (m + 1)).flatMap (fun k =>
            [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
             SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)]) =
          (prefm ++ [⟨.mul, b + 2, chebReg b (m + 1)⟩]) ++
            [⟨.sub, b + 3 + 2 * m, chebReg b m⟩] := by
        simp [prefm, List.range_succ, List.flatMap_append, List.append_assoc]
      have hget_app : ∀ (l : List (Polynomial ℤ)) (x : Polynomial ℤ) (idx : ℕ),
          idx < l.length → (l ++ [x]).getD idx 0 = l.getD idx 0 := by
        intro l x idx hidx
        rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_left hidx,
          List.getD_eq_getElem _ 0 hidx]
      have hstep1 : evalRegs regs0 (prefm ++ [⟨.mul, b + 2, chebReg b (m + 1)⟩]) =
          rm ++ [2 * U * (Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)).comp U] := by
        rw [evalRegs_append_singleton, SLPOp.eval_mul, h2U, hT (m + 1) le_rfl]
      have hcheb_lt : chebReg b m < rm.length := by
        rw [hlenm]; unfold chebReg; split_ifs <;> omega
      have hstep2 : evalRegs regs0 ((prefm ++ [⟨.mul, b + 2, chebReg b (m + 1)⟩]) ++
          [⟨.sub, b + 3 + 2 * m, chebReg b m⟩]) =
          rm ++ [2 * U * (Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)).comp U,
            (Chebyshev.T ℤ ((m + 2 : ℕ) : ℤ)).comp U] := by
        rw [evalRegs_append_singleton, hstep1, SLPOp.eval_sub]
        have h1 : (rm ++ [2 * U * (Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)).comp U]).getD
            (b + 3 + 2 * m) 0 = 2 * U * (Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)).comp U := by
          rw [List.getD_eq_getElem _ 0 (by simp [hlenm]), List.getElem_append_right (by omega)]
          simp [hlenm]
        have h2 : (rm ++ [2 * U * (Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)).comp U]).getD
            (chebReg b m) 0 = (Chebyshev.T ℤ (m : ℤ)).comp U := by
          rw [hget_app _ _ _ hcheb_lt, hT m (by omega)]
        rw [h1, h2]
        have hTrec : (Chebyshev.T ℤ ((m + 2 : ℕ) : ℤ)).comp U =
            2 * U * (Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)).comp U -
              (Chebyshev.T ℤ (m : ℤ)).comp U := by
          have := congrArg (fun p => p.comp U) (Chebyshev.T_add_two (R := ℤ) (m : ℤ))
          push_cast at this ⊢
          simp [sub_comp, mul_comp, ofNat_comp, X_comp]
        rw [hTrec]; simp
      dsimp only
      rw [hrew, hstep2]
      refine ⟨by simp [hlenm]; omega, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ 0 (by simp [hlenm]),
          List.getElem_append_left (by rw [hlenm]; omega),
          ← List.getD_eq_getElem _ 0 (by rw [hlenm]; omega), hr0]
      · rw [List.getD_eq_getElem _ 0 (by simp [hlenm]; omega),
          List.getElem_append_left (by rw [hlenm]; omega),
          ← List.getD_eq_getElem _ 0 (by rw [hlenm]; omega), h2U]
      · intro k hk
        by_cases hlt : k ≤ m + 1
        · have hkl : chebReg b k < rm.length := by
            rw [hlenm]; unfold chebReg; split_ifs <;> omega
          rw [List.getD_eq_getElem _ 0 (by simp [hlenm]; omega),
            List.getElem_append_left hkl, ← List.getD_eq_getElem _ 0 hkl, hT k hlt]
        · have hkeq : k = m + 2 := by omega
          subst hkeq
          have hidx : chebReg b (m + 2) = rm.length + 1 := by
            rw [hlenm]; unfold chebReg; simp
          rw [hidx, List.getD_eq_getElem _ 0 (by simp), List.getElem_append_right (by omega)]
          simp
  obtain ⟨hlen_p, hr0, _, hTp⟩ := hpref (q - 1)
  have hcheb_lt : ∀ k ≤ q, chebReg b k < b + 3 + 2 * (q - 1) := fun k hk => by
    unfold chebReg; split_ifs <;> omega
  have hregs_eq : regs =
      evalRegs regs0 ([SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 u, SLPGate.mk .add u u] ++
        (List.range (q - 1)).flatMap (fun k =>
          [SLPGate.mk .mul (b + 2) (chebReg b (k + 1)),
           SLPGate.mk .sub (b + 3 + 2 * k) (chebReg b k)])) ++
      [(Chebyshev.T ℤ (q : ℤ)).comp U] := by
    dsimp only [regs, chebBlock]
    rw [evalRegs_append_singleton, SLPOp.eval_mul, hr0, hTp q (by omega), one_mul]
  constructor
  · intro k hk
    rw [hregs_eq, List.getD_eq_getElem _ 0 (by simp; have := hcheb_lt k hk; omega),
      List.getElem_append_left (by rw [hlen_p]; exact hcheb_lt k hk),
      ← List.getD_eq_getElem _ 0 (by rw [hlen_p]; exact hcheb_lt k hk)]
    exact hTp k (by omega)
  · rw [hregs_eq]; simp

/-- Compose a `PolySLP` `P` with the `q`-th Chebyshev polynomial `T_q`: computes `T_q(P.eval)`. -/
def chebyshevT (q : ℕ) (P : PolySLP) : PolySLP :=
  ⟨P.gates ++ chebBlock (2 + P.gates.length) (1 + P.gates.length) q,
    isValidGates_append P.valid (chebBlock_valid (by omega) (by omega))⟩

@[simp]
theorem eval_chebyshevT (q : ℕ) (P : PolySLP) :
    (chebyshevT q P).eval = (Chebyshev.T ℤ (q : ℤ)).comp P.eval := by
  rw [eval_eq_evalOutput, evalOutput_eq_getLastD]
  dsimp only [chebyshevT]
  rw [evalRegs_append]
  have h := (chebBlock_eval_regs (gs := P.gates) (u := 1 + P.gates.length) (by omega) q).2
  have hP := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
    (by simp) P.gates
  rw [h]
  congr 1
  have hlen : ([1, Polynomial.X] : List (Polynomial ℤ)).length + P.gates.length - 1 =
      1 + P.gates.length := by simp
  rw [hlen] at hP
  rw [eval_eq_evalOutput]
  exact hP.symm

@[simp]
theorem size_chebyshevT (q : ℕ) (P : PolySLP) :
    (chebyshevT q P).size = P.size + (4 + 2 * (q - 1)) := by
  simp [chebyshevT, size, length_chebBlock]

/-- Gate block appended after `chebBlock b u r` (starting at register `c = b + 4 + 2 * (r - 1)`)
to compute `D_r(U) = 1 + 2 * ∑_{t=1}^r T_t(U)`. -/
def dirichletSumBlock (b c r : ℕ) : List SLPGate :=
  [⟨.sub, 0, 0⟩] ++
  (List.range r).map (fun t => ⟨.add, c + t, chebReg b (t + 1)⟩) ++
  [⟨.add, c + r, c + r⟩, ⟨.add, 0, c + r + 1⟩]

/-- Compose a `PolySLP` `P` with `dirichletPoly r`: computes `D_r(P.eval)`. -/
def dirichlet (r : ℕ) (P : PolySLP) : PolySLP :=
  let b := 2 + P.gates.length
  let u := 1 + P.gates.length
  let cb := chebBlock b u r
  let c := b + cb.length
  ⟨P.gates ++ cb ++ dirichletSumBlock b c r, by
    have h1 := isValidGates_append P.valid (chebBlock_valid (b := b) (u := u) (q := r)
      (by omega) (by omega))
    refine isValidGates_append h1 ?_
    have hc : 2 + (P.gates ++ cb).length = c := by simp [c, b]; omega
    rw [hc]
    have hcb : cb.length = 4 + 2 * (r - 1) := length_chebBlock b u r
    have hsum : IsValidGates c ([SLPGate.mk .sub 0 0] ++
        (List.range r).map (fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))) := by
      intro i hi
      cases i with
      | zero => simp; omega
      | succ t =>
        simp only [List.length_append, List.length_singleton, List.length_map,
          List.length_range] at hi
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        have hcheb : chebReg b (t + 1) < c := by
          unfold chebReg; rw [show c = b + (4 + 2 * (r - 1)) by omega]
          split_ifs <;> omega
        omega
    have hlen_s : ([SLPGate.mk .sub 0 0] ++
        (List.range r).map (fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))).length =
        1 + r := by simp; omega
    have h2 := isValidGates_append_singleton hsum (g := ⟨.add, c + r, c + r⟩)
      (by rw [hlen_s]; dsimp only; omega) (by rw [hlen_s]; dsimp only; omega)
    have h3 := isValidGates_append_singleton h2 (g := ⟨.add, 0, c + r + 1⟩)
      (by dsimp only; omega)
      (by rw [List.length_append, List.length_singleton, hlen_s]; dsimp only; omega)
    simpa [dirichletSumBlock, List.append_assoc] using h3⟩

@[simp]
theorem eval_dirichlet (r : ℕ) (P : PolySLP) :
    (dirichlet r P).eval = (dirichletPoly r).comp P.eval := by
  set b := 2 + P.gates.length
  set u := 1 + P.gates.length
  set cb := chebBlock b u r
  set c := b + cb.length
  set regs1 := evalRegs (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates) cb
  have hP := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
    (by simp) P.gates
  have hU : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).getD u 0 = P.eval := by
    simpa [eval, u] using hP.symm
  have hT := (chebBlock_eval_regs (gs := P.gates) (u := u) (by omega) r).1
  simp only [hU] at hT
  have hlen1 : regs1.length = c := by simp [regs1, c, b]
  have hreg0 : regs1.getD 0 0 = 1 := by
    have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] (P.gates ++ cb)
      (j := 0) (by simp)
    simpa [regs1, evalRegs_append] using this
  have hacc : ∀ m ≤ r,
      let accRegs := evalRegs regs1
        ([SLPGate.mk .sub 0 0] ++
          (List.range m).map fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))
      accRegs.length = c + m + 1 ∧
      accRegs.getD 0 0 = 1 ∧
      (∀ t ≤ r, accRegs.getD (chebReg b t) 0 = (Chebyshev.T ℤ (t : ℤ)).comp P.eval) ∧
      accRegs.getD (c + m) 0 = ∑ t ∈ Finset.Icc 1 m, (Chebyshev.T ℤ (t : ℤ)).comp P.eval := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.map_nil, List.append_nil, add_zero]
      have hstep : evalRegs regs1 [SLPGate.mk .sub 0 0] = regs1 ++ [0] := by
        simp [evalRegs_cons]
      rw [hstep]
      refine ⟨by simp [hlen1], ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ 0 (by simp [hlen1]),
          List.getElem_append_left (by rw [hlen1]; omega),
          ← List.getD_eq_getElem _ 0 (by rw [hlen1]; omega), hreg0]
      · intro t ht
        have hlt : chebReg b t < regs1.length := by
          rw [hlen1, show c = b + (4 + 2 * (r - 1)) by simp [c, cb, length_chebBlock]]
          unfold chebReg; split_ifs <;> omega
        rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_left hlt,
          ← List.getD_eq_getElem _ 0 hlt]
        exact hT t ht
      · rw [List.getD_eq_getElem _ 0 (by simp [hlen1]), List.getElem_append_right (by omega)]
        simp [hlen1]
    | succ m ih =>
      intro hm
      obtain ⟨hlenm, h0m, hTm, hsumm⟩ := ih (by omega)
      have hrew : [SLPGate.mk .sub 0 0] ++
          (List.range (m + 1)).map (fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1))) =
          ([SLPGate.mk .sub 0 0] ++
            (List.range m).map (fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))) ++
          [SLPGate.mk .add (c + m) (chebReg b (m + 1))] := by
        simp [List.range_succ]
      set prev := evalRegs regs1
        ([SLPGate.mk .sub 0 0] ++
          (List.range m).map fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))
      have hstep : evalRegs regs1 ([SLPGate.mk .sub 0 0] ++
          (List.range (m + 1)).map (fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))) =
          prev ++ [∑ t ∈ Finset.Icc 1 (m + 1), (Chebyshev.T ℤ (t : ℤ)).comp P.eval] := by
        rw [hrew, evalRegs_append_singleton, SLPOp.eval_add, hsumm, hTm (m + 1) hm,
          Finset.sum_Icc_succ_top (by omega)]
      dsimp only
      rw [hstep]
      refine ⟨by simp [hlenm]; omega, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ 0 (by simp [hlenm]),
          List.getElem_append_left (by rw [hlenm]; omega),
          ← List.getD_eq_getElem _ 0 (by rw [hlenm]; omega), h0m]
      · intro t ht
        have hlt : chebReg b t < prev.length := by
          rw [hlenm, show c = b + (4 + 2 * (r - 1)) by simp [c, cb, length_chebBlock]]
          unfold chebReg; split_ifs <;> omega
        rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_left hlt,
          ← List.getD_eq_getElem _ 0 hlt]
        exact hTm t ht
      · rw [List.getD_eq_getElem _ 0 (by simp [hlenm]; omega),
          List.getElem_append_right (by rw [hlenm]; omega)]
        simp [hlenm]
  obtain ⟨hlenr, h0r, _, hsumr⟩ := hacc r le_rfl
  set accR := evalRegs regs1
    ([SLPGate.mk .sub 0 0] ++
      (List.range r).map fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1)))
  have hsteps : evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
      (P.gates ++ cb ++ dirichletSumBlock b c r) =
      evalRegs (evalRegs accR [SLPGate.mk .add (c + r) (c + r)])
        [SLPGate.mk .add 0 (c + r + 1)] := by
    unfold dirichletSumBlock
    calc evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
            (P.gates ++ cb ++ (([SLPGate.mk .sub 0 0] ++
              (List.range r).map fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1))) ++
              [SLPGate.mk .add (c + r) (c + r), SLPGate.mk .add 0 (c + r + 1)]))
        = evalRegs regs1 (([SLPGate.mk .sub 0 0] ++
            (List.range r).map fun t => SLPGate.mk .add (c + t) (chebReg b (t + 1))) ++
            [SLPGate.mk .add (c + r) (c + r), SLPGate.mk .add 0 (c + r + 1)]) := by
          rw [evalRegs_append]
          congr 1
          exact evalRegs_append _ _ _
      _ = evalRegs accR ([SLPGate.mk .add (c + r) (c + r)] ++
            [SLPGate.mk .add 0 (c + r + 1)]) := by
          rw [evalRegs_append]; rfl
      _ = _ := evalRegs_append _ _ _
  change (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
    (P.gates ++ cb ++ dirichletSumBlock b c r)).getLastD 0 = (dirichletPoly r).comp P.eval
  rw [hsteps]
  have h1 : evalRegs accR [SLPGate.mk .add (c + r) (c + r)] =
      accR ++ [(∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
        ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval] := by
    change accR ++ [accR.getD (c + r) 0 + accR.getD (c + r) 0] = _
    rw [hsumr]
  rw [h1]
  have h0_1 : (accR ++ [(∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
      ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval]).getD 0 0 = 1 := by
    rw [List.getD_eq_getElem _ 0 (by simp [hlenr]),
      List.getElem_append_left (by rw [hlenr]; omega),
      ← List.getD_eq_getElem _ 0 (by rw [hlenr]; omega), h0r]
  have hend : (accR ++ [(∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
      ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval]).getD (c + r + 1) 0 =
      (∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
        ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval := by
    rw [List.getD_eq_getElem _ 0 (by simp [hlenr]),
      List.getElem_append_right (by rw [hlenr])]
    simp [hlenr]
  have h2 : evalRegs (accR ++ [(∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
      ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval])
      [SLPGate.mk .add 0 (c + r + 1)] =
      (accR ++ [(∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
        ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval]) ++
      [1 + ((∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval) +
        ∑ t ∈ Finset.Icc 1 r, (Chebyshev.T ℤ (t : ℤ)).comp P.eval)] := by
    change (accR ++ [_]) ++ [(accR ++ [_]).getD 0 0 + (accR ++ [_]).getD (c + r + 1) 0] = _
    rw [h0_1, hend]
  rw [h2, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp only [List.getLast?_singleton, Option.getD_some, dirichletPoly, add_comp, one_comp, mul_comp,
    ofNat_comp, sum_comp]
  ring

@[fun_prop]
private theorem computableInPolyTime_chebReg :
    ComputableInPolyTime (fun p : ℕ × ℕ => chebReg p.1 p.2) (encPair encNat encNat) encNat := by
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat := by
    fun_prop
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat := by
    fun_prop
  have hc0 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
      (encPair encNat encNat) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hk)).of_enc_eq
      fun p => congrArg encBool (by cases h : p.2 <;> simp [h])
  have hc1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 1))
      (encPair encNat encNat) encBool :=
    (hk.binary_le' (ComputableInPolyTime.const 1)).bool_and'
      ((ComputableInPolyTime.const 1).binary_le' hk) |>.of_enc_eq fun p => congrArg encBool (by
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
  have helse := ((hb.binary_add' (ComputableInPolyTime.const 3)).binary_add'
    (ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod
        (hk.binary_sub' (ComputableInPolyTime.const 2))))).binary_add'
    (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.ite hc0 hb
    (ComputableInPolyTime.ite hc1 (hb.binary_add' (ComputableInPolyTime.const 1)) helse)).of_enc_eq
    fun p => congrArg encNat (by
      unfold chebReg
      by_cases h0 : p.2 = 0 <;> by_cases h1 : p.2 = 1 <;> simp [h0, h1])

@[fun_prop]
private theorem computableInPolyTime_chebBlock :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => chebBlock p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encUnary) (encList encSLPGate) := by
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encNat encNat) encUnary) encNat := by fun_prop
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by fun_prop
  have hqU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encNat encNat) encUnary) encUnary := by fun_prop
  have hqB := ComputableInPolyTime.unary_to_binary.comp hqU
  have hhead : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => [SLPGate.mk .mul 0 0, SLPGate.mk .mul 0 p.1.2,
        SLPGate.mk .add p.1.2 p.1.2])
      (encPair (encPair encNat encNat) encUnary) (encList encSLPGate) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const (SLPGate.mk .mul 0 0))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
          (ComputableInPolyTime.const 0) hu)
        (ComputableInPolyTime.cons'
          (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add) hu hu)
          (ComputableInPolyTime.const [])))
  have hstep : ComputableInPolyTime
      (fun q : ℕ × ℕ => [SLPGate.mk .mul (q.1 + 2) (chebReg q.1 (q.2 + 1)),
        SLPGate.mk .sub (q.1 + 3 + 2 * q.2) (chebReg q.1 q.2)])
      (encPair encNat encUnary) (encList encSLPGate) := by
    have hqb : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encNat encUnary) encNat := by
      fun_prop
    have hqk : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encPair encNat encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hqk1 := hqk.binary_add' (ComputableInPolyTime.const 1)
    have hg1 := computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
      (hqb.binary_add' (ComputableInPolyTime.const 2))
      (computableInPolyTime_chebReg.comp (hqb.prod hqk1))
    have hg2 := computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.sub)
      ((hqb.binary_add' (ComputableInPolyTime.const 3)).binary_add'
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hqk)))
      (computableInPolyTime_chebReg.comp (hqb.prod hqk))
    exact ComputableInPolyTime.cons' hg1
      (ComputableInPolyTime.cons' hg2 (ComputableInPolyTime.const []))
  have hmid := ComputableInPolyTime.flatMapWith hstep hb
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' hqU (ComputableInPolyTime.const 1)))
  have htail := ComputableInPolyTime.cons'
    (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
      (ComputableInPolyTime.const 0) (computableInPolyTime_chebReg.comp (hb.prod hqB)))
    (ComputableInPolyTime.const [])
  have h12 := (ComputableInPolyTime.listAppend encSLPGate).comp (hhead.prod hmid)
  exact (ComputableInPolyTime.listAppend encSLPGate).comp (h12.prod htail)

@[fun_prop]
theorem computableInPolyTime_chebyshevT :
    ComputableInPolyTime (fun p : ℕ × PolySLP => chebyshevT p.1 p.2)
      (encPair encUnary encPolySLP) encPolySLP := by
  have hq : ComputableInPolyTime (fun p : ℕ × PolySLP => p.1)
      (encPair encUnary encPolySLP) encUnary := by fun_prop
  have hgs : ComputableInPolyTime (fun p : ℕ × PolySLP => p.2.gates)
      (encPair encUnary encPolySLP) (encList encSLPGate) := by fun_prop
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length encSLPGate).comp hgs)
  have hb := (ComputableInPolyTime.const 2).binary_add' hlen
  have hu := (ComputableInPolyTime.const 1).binary_add' hlen
  have hcb := computableInPolyTime_chebBlock.comp ((hb.prod hu).prod hq)
  have hall := (ComputableInPolyTime.listAppend encSLPGate).comp (hgs.prod hcb)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

@[fun_prop]
theorem computableInPolyTime_dirichlet :
    ComputableInPolyTime (fun p : ℕ × PolySLP => dirichlet p.1 p.2)
      (encPair encUnary encPolySLP) encPolySLP := by
  have hrU : ComputableInPolyTime (fun p : ℕ × PolySLP => p.1)
      (encPair encUnary encPolySLP) encUnary := by fun_prop
  have hrB := ComputableInPolyTime.unary_to_binary.comp hrU
  have hgs : ComputableInPolyTime (fun p : ℕ × PolySLP => p.2.gates)
      (encPair encUnary encPolySLP) (encList encSLPGate) := by fun_prop
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length encSLPGate).comp hgs)
  have hb := (ComputableInPolyTime.const 2).binary_add' hlen
  have hu := (ComputableInPolyTime.const 1).binary_add' hlen
  have hcb := computableInPolyTime_chebBlock.comp ((hb.prod hu).prod hrU)
  have hcbLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length encSLPGate).comp hcb)
  have hc := hb.binary_add' hcbLen
  have hmapStep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => SLPGate.mk .add (q.1.2 + q.2) (chebReg q.1.1 (q.2 + 1)))
      (encPair (encPair encNat encNat) encUnary) encSLPGate := by
    have hqb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
        (encPair (encPair encNat encNat) encUnary) encNat := by fun_prop
    have hqc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2)
        (encPair (encPair encNat encNat) encUnary) encNat := by fun_prop
    have hqt := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
    exact computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add)
      (hqc.binary_add' hqt)
      (computableInPolyTime_chebReg.comp
        (hqb.prod (hqt.binary_add' (ComputableInPolyTime.const 1))))
  have hsumMap := ComputableInPolyTime.mapWith hmapStep (hb.prod hc)
    (ComputableInPolyTime.range.comp hrU)
  have hcr := hc.binary_add' hrB
  have hcr1 := hcr.binary_add' (ComputableInPolyTime.const 1)
  have hsumEnd : ComputableInPolyTime
      (fun p : ℕ × PolySLP =>
        let b := 2 + p.2.gates.length
        let c := b + (chebBlock b (1 + p.2.gates.length) p.1).length
        [SLPGate.mk .add (c + p.1) (c + p.1), SLPGate.mk .add 0 (c + p.1 + 1)])
      (encPair encUnary encPolySLP) (encList encSLPGate) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add) hcr hcr)
      (ComputableInPolyTime.cons'
        (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add)
          (ComputableInPolyTime.const 0) hcr1)
        (ComputableInPolyTime.const []))
  have hdirBlock := (ComputableInPolyTime.listAppend encSLPGate).comp
    ((ComputableInPolyTime.cons' (ComputableInPolyTime.const (SLPGate.mk .sub 0 0)) hsumMap).prod
      hsumEnd)
  have h12 := (ComputableInPolyTime.listAppend encSLPGate).comp (hgs.prod hcb)
  have hall := (ComputableInPolyTime.listAppend encSLPGate).comp (h12.prod hdirBlock)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall


@[simp]
theorem size_add (P Q : PolySLP) : (add P Q).size = P.size + Q.size + 1 := size_combine .add P Q

@[simp]
theorem size_sub (P Q : PolySLP) : (sub P Q).size = P.size + Q.size + 1 := size_combine .sub P Q

@[simp]
theorem size_mul (P Q : PolySLP) : (mul P Q).size = P.size + Q.size + 1 := size_combine .mul P Q

@[simp]
theorem size_sq (P : PolySLP) : P.sq.size = P.size + 1 := by simp [sq, size]

@[simp]
theorem size_dirichlet (r : ℕ) (P : PolySLP) :
    (dirichlet r P).size = P.size + (4 + 2 * (r - 1)) + (r + 3) := by
  simp [dirichlet, dirichletSumBlock, size, length_chebBlock]
  omega

end PolySLP


end Papers.arxiv_2403_00115
