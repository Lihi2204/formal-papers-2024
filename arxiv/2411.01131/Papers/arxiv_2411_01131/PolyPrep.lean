module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.ElementaryGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Polynomial Decomposition and Two-Qubit State Preparation

Reusable polynomial decomposition and elementary two-qubit state-preparation primitives for
`arXiv:2411.01131` (Section 3 & Appendix B, `main.tex:217-228`, `424-463`):

- `four_polynomial_decomp` (`main.tex:217-228`): any complex degree-`Q` polynomial decomposes as
  `α₀ P₀ + α₁ P₁ + i α₂ P₂ + i α₃ P₃` with real `α_s > 0` and `P_s` satisfying conditions (1)–(3).
- `twoQubitPrepCircuit`: explicit elementary 2-qubit state-preparation circuit (`6` 1q, `2` CNOTs)
  preparing any normalized 4-amplitude state `∑ w_s |s⟩` from `|00⟩`, together with its exact
  forward ket action, adjoint matrix elements, and data-register preservation.
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Polynomial Complex Finset Matrix

/-! ### Part 1: Four-Polynomial Decomposition (`main.tex:217-228`) -/

private theorem eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem finset_sum_coeff_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

/-- Four-polynomial decomposition (`main.tex:217-228`):
every complex polynomial `∑_{i=0}^Q σ_i x^i` decomposes as
`α 0 * P 0 + α 1 * P 1 + i * α 2 * P 2 + i * α 3 * P 3`
with strictly positive real scalars `α s > 0`, `P 0, P 2` of odd parity (parity `1`),
`P 1, P 3` of even parity (parity `0`), and each `P s` satisfying `IsValidPolyComponent`. -/
theorem four_polynomial_decomp (Q : ℕ) (σ : Fin (Q + 1) → ℂ) :
    ∃ (α : Fin 4 → ℝ) (P : Fin 4 → Polynomial ℝ),
      (∀ s : Fin 4, 0 < α s) ∧
      IsValidPolyComponent Q 1 (P 0) ∧
      IsValidPolyComponent Q 0 (P 1) ∧
      IsValidPolyComponent Q 1 (P 2) ∧
      IsValidPolyComponent Q 0 (P 3) ∧
      ∀ x : ℝ,
        (∑ i : Fin (Q + 1), σ i * (x : ℂ) ^ i.1) =
          (α 0 : ℂ) * (((P 0).eval x : ℝ) : ℂ) +
          (α 1 : ℂ) * (((P 1).eval x : ℝ) : ℂ) +
          Complex.I * (α 2 : ℂ) * (((P 2).eval x : ℝ) : ℂ) +
          Complex.I * (α 3 : ℂ) * (((P 3).eval x : ℝ) : ℂ) := by
  let buildComp (c : Fin (Q + 1) → ℝ) (p : ℕ) : Polynomial ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Q + 1) ↦ i.1 % 2 = p % 2), C (c i) * X ^ i.1
  have hbuild_deg (c : Fin (Q + 1) → ℝ) (p : ℕ) : (buildComp c p).natDegree ≤ Q := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  have hbuild_par (c : Fin (Q + 1) → ℝ) (p k : ℕ) (hk : k % 2 ≠ p % 2) :
      (buildComp c p).coeff k = 0 := by
    rw [finset_sum_coeff_real]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i.1 % 2 = p % 2 := (Finset.mem_filter.mp hi).2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  let scaleOf (R : Polynomial ℝ) : ℝ := 1 + ∑ k ∈ Finset.range (Q + 1), |R.coeff k|
  have hscale_pos (R : Polynomial ℝ) : 0 < scaleOf R := by
    dsimp only [scaleOf]
    have hnn : 0 ≤ ∑ k ∈ Finset.range (Q + 1), |R.coeff k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hvalid (c : Fin (Q + 1) → ℝ) (p : ℕ) :
      IsValidPolyComponent Q p (C (scaleOf (buildComp c p))⁻¹ * buildComp c p) := by
    set R := buildComp c p
    set α := scaleOf R
    have hα : 0 < α := hscale_pos R
    rw [isValidPolyComponent_iff]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hbuild_deg c p),
      fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Polynomial.coeff_C_mul, hbuild_par c p k hk, mul_zero]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hα]
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      have hRb : |R.eval x| ≤ ∑ k ∈ Finset.range (Q + 1), |R.coeff k| := by
        rw [Polynomial.eval_eq_sum_range' (n := Q + 1) (Nat.lt_succ_of_le (hbuild_deg c p))]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_pow]
        have hpow : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
        nlinarith [abs_nonneg (R.coeff k)]
      have hlt : |R.eval x| < α := by dsimp only [α, scaleOf]; linarith
      rw [inv_mul_lt_iff₀ hα, mul_one]
      exact hlt
  let R0 := buildComp (fun i ↦ (σ i).re) 1
  let R1 := buildComp (fun i ↦ (σ i).re) 0
  let R2 := buildComp (fun i ↦ (σ i).im) 1
  let R3 := buildComp (fun i ↦ (σ i).im) 0
  let α : Fin 4 → ℝ := ![scaleOf R0, scaleOf R1, scaleOf R2, scaleOf R3]
  let P : Fin 4 → Polynomial ℝ :=
    ![C (scaleOf R0)⁻¹ * R0, C (scaleOf R1)⁻¹ * R1,
      C (scaleOf R2)⁻¹ * R2, C (scaleOf R3)⁻¹ * R3]
  refine ⟨α, P, fun s ↦ by fin_cases s <;> exact hscale_pos _,
    hvalid _ 1, hvalid _ 0, hvalid _ 1, hvalid _ 0, fun x ↦ ?_⟩
  have hcancel (R : Polynomial ℝ) :
      (scaleOf R : ℂ) * (((C (scaleOf R)⁻¹ * R).eval x : ℝ) : ℂ) = ((R.eval x : ℝ) : ℂ) := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul, Complex.ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hscale_pos R).ne'), one_mul]
  simp only [α, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_assoc, hcancel]
  have hpart (c : Fin (Q + 1) → ℝ) :
      (buildComp c 1).eval x + (buildComp c 0).eval x = ∑ i : Fin (Q + 1), c i * x ^ i.1 := by
    simp only [buildComp, eval_finset_sum_real, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hcomp :
        (Finset.univ.filter fun i : Fin (Q + 1) ↦ i.1 % 2 = 0 % 2) =
          (Finset.univ.filter fun i : Fin (Q + 1) ↦ ¬(i.1 % 2 = 1 % 2)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  have hre := hpart (fun i ↦ (σ i).re)
  have him := hpart (fun i ↦ (σ i).im)
  have hsum :
      (∑ i : Fin (Q + 1), σ i * (x : ℂ) ^ i.1) =
        ((∑ i : Fin (Q + 1), (σ i).re * x ^ i.1 : ℝ) : ℂ) +
          Complex.I * ((∑ i : Fin (Q + 1), (σ i).im * x ^ i.1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    have hri := Complex.re_add_im (σ i)
    linear_combination (x : ℂ) ^ i.1 * hri.symm
  rw [hsum, ← hre, ← him]
  push_cast
  ring

/-! ### Part 2: Arbitrary Two-Qubit State Preparation (`twoQubitPrepCircuit`) -/

/-- Canonical equivalence between `Bool × Bool` and `Fin 2 → Bool`. -/
def boolPairEquiv : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun s := (s 0, s 1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv s := by funext i; fin_cases i <;> rfl

@[simp]
theorem boolPairEquiv_apply (p : Bool × Bool) : boolPairEquiv p = ![p.1, p.2] := by rfl

private noncomputable def unitaryFirstCol (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 then (if x 0 then (starRingEnd ℂ) a else b)
      else (if x 0 then -((starRingEnd ℂ) b) else a), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    have hsum :
        (∑ z : Fin 1 → Bool,
          (if y 0 then (if z 0 then (starRingEnd ℂ) a else b)
            else (if z 0 then -((starRingEnd ℂ) b) else a)) *
          star (if x 0 then (if z 0 then (starRingEnd ℂ) a else b)
            else (if z 0 then -((starRingEnd ℂ) b) else a))) =
        ∑ c : Bool,
          (if y 0 then (if c then (starRingEnd ℂ) a else b)
            else (if c then -((starRingEnd ℂ) b) else a)) *
          star (if x 0 then (if c then (starRingEnd ℂ) a else b)
            else (if c then -((starRingEnd ℂ) b) else a)) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool]
    have habC : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_add, hab, Complex.ofReal_one]
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, RCLike.star_def, map_neg,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    · linear_combination habC
    · ring
    · ring
    · linear_combination habC⟩

private theorem eval_placeOne_unitaryFirstCol_false {N : ℕ} (a b : ℂ)
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (w : Fin N) (x : Fin N → Bool) (hx : x w = false) :
    (placeOne (unitaryFirstCol a b hab) w).eval (ket x) =
      a • ket (Function.update x w false) + b • ket (Function.update x w true) := by
  rw [eval_placeOne_ket, hx]
  rfl

private theorem norm_sq_div_sqrt_pair (u v : ℂ) :
    let r : ℝ := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
    ‖(if r = 0 then (1 : ℂ) else u / (r : ℂ))‖ ^ 2 +
      ‖(if r = 0 then (0 : ℂ) else v / (r : ℂ))‖ ^ 2 = 1 := by
  intro r
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hne : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≠ 0 := by intro h0; apply hr0; simp [r, h0]
    simp only [hr0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_pow]
    rw [← add_div, Real.sq_sqrt (by positivity), div_self hne]

private theorem sqrt_mul_norm_branch (u v z : ℂ) (hz : ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2) :
    let r : ℝ := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
    (r : ℂ) * (if r = 0 then (1 : ℂ) else z / (r : ℂ)) = z ∧
    (r : ℂ) * (if r = 0 then (0 : ℂ) else z / (r : ℂ)) = z := by
  intro r
  by_cases h0 : r = 0
  · have hsum0 : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 0 := by
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h0
      simpa [r, Real.sq_sqrt (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2)] using hsq
    have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    simp [h0, hz0]
  · simp only [h0, ↓reduceIte, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0), and_self]

/-- Elementary 2-qubit state-preparation circuit (`6` 1q gates, `2` CNOTs) preparing
`∑ s : Fin 2 → Bool, w s • |s⟩` on wires `(w0, w1)` from `|00⟩`. -/
noncomputable def twoQubitPrepCircuit {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1) : Circuit N :=
  let w00 : ℂ := w ![false, false]
  let w01 : ℂ := w ![false, true]
  let w10 : ℂ := w ![true, false]
  let w11 : ℂ := w ![true, true]
  let r0 : ℝ := Real.sqrt (‖w00‖ ^ 2 + ‖w01‖ ^ 2)
  let r1 : ℝ := Real.sqrt (‖w10‖ ^ 2 + ‖w11‖ ^ 2)
  have hr : ‖(r0 : ℂ)‖ ^ 2 + ‖(r1 : ℂ)‖ ^ 2 = 1 := by
    have hsum4 : ‖w00‖ ^ 2 + ‖w01‖ ^ 2 + (‖w10‖ ^ 2 + ‖w11‖ ^ 2) = 1 := by
      have h1 : (∑ s : Fin 2 → Bool, ‖w s‖ ^ 2) =
          ‖w00‖ ^ 2 + ‖w01‖ ^ 2 + (‖w10‖ ^ 2 + ‖w11‖ ^ 2) := by
        rw [← Fintype.sum_equiv boolPairEquiv (fun p ↦ ‖w (boolPairEquiv p)‖ ^ 2)
          (fun s ↦ ‖w s‖ ^ 2) (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, boolPairEquiv, Equiv.coe_fn_mk]
        dsimp only [w00, w01, w10, w11]; ring
      linarith
    simp only [r0, r1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity : 0 ≤ ‖w00‖ ^ 2 + ‖w01‖ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ ‖w10‖ ^ 2 + ‖w11‖ ^ 2)]
    exact hsum4
  let U0 : Gate 1 := unitaryFirstCol (r0 : ℂ) (r1 : ℂ) hr
  let a0 : ℂ := if r0 = 0 then 1 else w00 / (r0 : ℂ)
  let b0 : ℂ := if r0 = 0 then 0 else w01 / (r0 : ℂ)
  let a1 : ℂ := if r1 = 0 then 1 else w10 / (r1 : ℂ)
  let b1 : ℂ := if r1 = 0 then 0 else w11 / (r1 : ℂ)
  let V0 : Gate 1 := unitaryFirstCol a0 b0 (norm_sq_div_sqrt_pair w00 w01)
  let V1 : Gate 1 := unitaryFirstCol a1 b1 (norm_sq_div_sqrt_pair w10 w11)
  [placeOne U0 w0, placeOne V0 w1] ++ ctrlOneCircuit true (V1 * V0⁻¹) w0 w1 h01

theorem isOver_elementary_twoQubitPrepCircuit {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1) :
    (twoQubitPrepCircuit w0 w1 h01 w hw).IsOver elementaryGateSet := by
  unfold twoQubitPrepCircuit
  refine isOver_append ?_ (isOver_elementary_ctrlOneCircuit _ _ _ _ _)
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact placeOne_mem_elementary _ _
  · simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _

theorem oneQubitCount_twoQubitPrepCircuit {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1) :
    oneQubitCount (twoQubitPrepCircuit w0 w1 h01 w hw) = 6 := by
  unfold twoQubitPrepCircuit
  simp [oneQubitCount_ctrlOneCircuit]

theorem cnotCount_twoQubitPrepCircuit {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1) :
    cnotCount (twoQubitPrepCircuit w0 w1 h01 w hw) = 2 := by
  unfold twoQubitPrepCircuit
  simp [cnotCount_ctrlOneCircuit]

theorem eval_twoQubitPrepCircuit_ket {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1)
    (x : Fin N → Bool) (hx0 : x w0 = false) (hx1 : x w1 = false) :
    Circuit.eval (twoQubitPrepCircuit w0 w1 h01 w hw) (ket x) =
      ∑ s : Fin 2 → Bool, w s • ket (Function.update (Function.update x w0 (s 0)) w1 (s 1)) := by
  unfold twoQubitPrepCircuit
  dsimp only
  set w00 : ℂ := w ![false, false]
  set w01 : ℂ := w ![false, true]
  set w10 : ℂ := w ![true, false]
  set w11 : ℂ := w ![true, true]
  rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_placeOne_unitaryFirstCol_false _ _ _ w0 x hx0, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul]
  have h01' : w1 ≠ w0 := h01.symm
  have hctrl_branch (b : Bool) (V0 V1 : Gate 1) :
      Circuit.eval (ctrlOneCircuit true (V1 * V0⁻¹) w0 w1 h01)
        ((placeOne V0 w1).eval (ket (Function.update x w0 b))) =
      (placeOne (if b then V1 else V0) w1).eval (ket (Function.update x w0 b)) := by
    rw [eval_placeOne_ket, map_add, map_smul, map_smul, eval_ctrlOneCircuit_ket,
      eval_ctrlOneCircuit_ket, Function.update_of_ne h01, Function.update_of_ne h01,
      Function.update_self]
    cases b
    · simp [eval_placeOne_ket]
    · simp only [↓reduceIte, ← map_smul, ← map_add, ← eval_placeOne_ket, ← eval_placeOne_mul,
        inv_mul_cancel_right]
  rw [hctrl_branch false, hctrl_branch true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eval_placeOne_unitaryFirstCol_false _ _ _ w1 _ (by rw [Function.update_of_ne h01', hx1]),
    eval_placeOne_unitaryFirstCol_false _ _ _ w1 _ (by rw [Function.update_of_ne h01', hx1]),
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [(sqrt_mul_norm_branch w00 w01 w00 (by linarith [sq_nonneg ‖w01‖])).1,
    (sqrt_mul_norm_branch w00 w01 w01 (by linarith [sq_nonneg ‖w00‖])).2,
    (sqrt_mul_norm_branch w10 w11 w10 (by linarith [sq_nonneg ‖w11‖])).1,
    (sqrt_mul_norm_branch w10 w11 w11 (by linarith [sq_nonneg ‖w10‖])).2]
  rw [← Fintype.sum_equiv boolPairEquiv
    (fun p ↦ w (boolPairEquiv p) •
      ket (Function.update (Function.update x w0 (boolPairEquiv p 0)) w1 (boolPairEquiv p 1)))
    _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, boolPairEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, w00, w01, w10, w11]
  abel

theorem eval_adjoint_twoQubitPrep_ofLp {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1)
    (u y : Fin N → Bool) (hy0 : y w0 = false) (hy1 : y w1 = false) :
    (Circuit.eval (adjointCircuit (twoQubitPrepCircuit w0 w1 h01 w hw)) (ket u)).ofLp y =
      if ∀ j : Fin N, j ≠ w0 → j ≠ w1 → u j = y j then
        (starRingEnd ℂ) (w ![u w0, u w1])
      else 0 := by
  let D := twoQubitPrepCircuit w0 w1 h01 w hw
  have h1 : (Circuit.eval (adjointCircuit D) (ket u)).ofLp y =
      (starRingEnd ℂ) ((Circuit.eval D (ket y)).ofLp u) := by
    rw [Circuit.eval, matrix_adjointCircuit, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hinv : ((D.matrix⁻¹ : Gate N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        star (D.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      let M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := D.matrix
      let Minv : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (D.matrix⁻¹ : Gate N)
      have hmul : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp D.matrix.2
      have hmul2 : Minv * M = 1 := by simp [M, Minv]
      change Minv = star M
      calc Minv = Minv * (M * star M) := by rw [hmul, mul_one]
        _ = (Minv * M) * star M := by rw [mul_assoc]
        _ = star M := by rw [hmul2, one_mul]
    rw [Finset.sum_eq_single u]
    · rw [ket_apply, ite_eq_left rfl, mul_one, hinv, Matrix.star_apply, RCLike.star_def]
      congr 1
      rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      simp [ket_apply]
    · intro z _ hz; simp [ket_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, eval_twoQubitPrepCircuit_ket w0 w1 h01 w hw y hy0 hy1, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hagree : ∀ j : Fin N, j ≠ w0 → j ≠ w1 → u j = y j
  · rw [ite_eq_left hagree, Finset.sum_eq_single (![u w0, u w1])]
    · have hu_eq : u = Function.update (Function.update y w0 (u w0)) w1 (u w1) := by
        funext j
        by_cases hj1 : j = w1
        · rw [hj1]; simp
        · rw [Function.update_of_ne hj1]
          by_cases hj0 : j = w0
          · rw [hj0]; simp
          · rw [Function.update_of_ne hj0]; exact hagree j hj0 hj1
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ite_eq_left hu_eq, mul_one]
    · intro s _ hs
      have hne : u ≠ Function.update (Function.update y w0 (s 0)) w1 (s 1) := fun h ↦ hs (by
        funext i; fin_cases i
        · have h0 := congrFun h w0
          rw [Function.update_of_ne h01, Function.update_self] at h0
          simpa using h0.symm
        · have h1 := congrFun h w1
          rw [Function.update_self] at h1
          simpa using h1.symm)
      simp [ket_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hagree, ← map_zero (starRingEnd ℂ)]
    congr 1
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : u ≠ Function.update (Function.update y w0 (s 0)) w1 (s 1) := fun h ↦ hagree (by
      intro j hj0 hj1
      have hj := congrFun h j
      rwa [Function.update_of_ne hj1, Function.update_of_ne hj0] at hj)
    simp [ket_apply, hne]

/-- `twoQubitPrepCircuit w0 w1` acts trivially on all wires outside `{w0, w1}`: every matrix entry
connecting two computational basis states that differ on some wire `j ∉ {w0, w1}` vanishes. -/
theorem matrix_twoQubitPrepCircuit_eq_zero_of_ne_outside {N : ℕ} (w0 w1 : Fin N) (h01 : w0 ≠ w1)
    (w : (Fin 2 → Bool) → ℂ) (hw : ∑ s : Fin 2 → Bool, ‖w s‖ ^ 2 = 1)
    (y x : Fin N → Bool) (h : ∃ j : Fin N, j ≠ w0 ∧ j ≠ w1 ∧ y j ≠ x j) :
    ((twoQubitPrepCircuit w0 w1 h01 w hw).matrix : Matrix _ _ ℂ) y x = 0 := by
  obtain ⟨j, hj0, hj1, hjne⟩ := h
  have hmul (U V : Gate N)
      (hU : ∀ a b : Fin N → Bool, a j ≠ b j → (U : Matrix _ _ ℂ) a b = 0)
      (hV : ∀ a b : Fin N → Bool, a j ≠ b j → (V : Matrix _ _ ℂ) a b = 0) :
      ∀ a b : Fin N → Bool, a j ≠ b j → ((U * V : Gate N) : Matrix _ _ ℂ) a b = 0 := by
    intro a b hab
    let MU : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U
    let MV : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := V
    change (MU * MV) a b = 0
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzb : z j = b j
    · rw [show MU a z = 0 from hU a z (by rw [hzb]; exact hab), zero_mul]
    · rw [show MV z b = 0 from hV z b hzb, mul_zero]
  have hmat_ket (U : Gate N) (b a : Fin N → Bool) :
      (unitaryEquiv U (ket b)).ofLp a = (U : Matrix _ _ ℂ) a b := by
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]; simp [ket_apply]
  have hplace1 (U : Gate 1) (w' : Fin N) (hw' : j ≠ w') :
      ∀ a b : Fin N → Bool, a j ≠ b j → ((placeOne U w').matrix : Matrix _ _ ℂ) a b = 0 := by
    intro a b hab
    rw [← hmat_ket]; change ((placeOne U w').eval (ket b)).ofLp a = 0
    rw [eval_placeOne_ket]
    have hupd (v : Bool) : a ≠ Function.update b w' v := fun h ↦ hab (by
      rw [h, Function.update_of_ne hw'])
    simp [ket_apply, hupd false, hupd true]
  have hctrl (U : Gate 1) :
      ∀ a b : Fin N → Bool, a j ≠ b j →
        ((ctrlOneCircuit true U w0 w1 h01).matrix : Matrix _ _ ℂ) a b = 0 := by
    intro a b hab
    rw [← hmat_ket]
    change (Circuit.eval (ctrlOneCircuit true U w0 w1 h01) (ket b)).ofLp a = 0
    rw [eval_ctrlOneCircuit_ket]
    by_cases hb0 : b w0 = true
    · rw [ite_eq_left hb0, eval_placeOne_ket]
      have hupd (v : Bool) : a ≠ Function.update b w1 v := fun h ↦ hab (by
        rw [h, Function.update_of_ne hj1])
      simp [ket_apply, hupd false, hupd true]
    · rw [ite_eq_right hb0, ket_apply, ite_eq_right (fun h ↦ hab (congrFun h j))]
  unfold twoQubitPrepCircuit
  simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  exact hmul _ _ (hctrl _) (hmul _ _ (hplace1 _ w1 hj1) (hplace1 _ w0 hj0)) y x hjne

end Papers.arxiv_2411_01131
