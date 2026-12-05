module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05332.CliffordVQA
public import Papers.arxiv_2405_05332.Concentration
public import Papers.arxiv_2405_05332.Examples
public import Papers.arxiv_2405_05332.PauliClifford
public import Papers.arxiv_2405_05332.Traps
public import Papers.arxiv_2405_05332.TrigPoly
public import Papers.arxiv_2405_05332.VariationalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 Counterexample, Random-Pauli Justification, Exact Local Minima, and Witnesses

This module formalizes the remaining main results and witnesses for Sections 3.2–3.5 of
*Barren plateaus are swamped with traps* (`arXiv:2405.05332`):

* `thm_minima_counterexample`: Case-1 disproof showing that under variance-only remainder
  assumptions (without mean/second-moment control), `IsApproxLocalMin` fails for all `0 ≤ ε < 1`
  with probability `1` on a `2n`-qubit 3-term `CliffordVQA`.
* `thm_minima_random_pauli_shift_bound`: Section 3.4 (L257) union bound showing that random Pauli
  strings jointly satisfy the shifted second-moment hypotheses of Theorem 2 with exponentially high
  probability.
* `exact_local_min_of_vanishing_remainder`: Section 3.5 (Eq. (13)) exact local minimum theorem
  under strictly positive-definite fixed-coordinate Hessian.
* `thm_zero_nonvacuity_witness`, `thm_minima_nonvacuity_witness`: non-degenerate intended-domain
  joint non-vacuity witnesses for Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2405_05332

open Matrix MeasureTheory ProbabilityTheory Finset
open Cslib.BitString Cslib.Quantum
open scoped ENNReal

/-! ### Case-1 Counterexample Disproof for Literal Theorem 2 -/

private theorem prod_cos_var_half_pow {ι : Type*} [Fintype ι]
    (hnonempty : Nonempty ι) :
    ∫ φ, (∏ k : ι, Real.cos (φ k)) ∂uniformAnglePiMeasure ι = 0 ∧
      variance (fun φ : ι → ℝ ↦ ∏ k : ι, Real.cos (φ k)) (uniformAnglePiMeasure ι) =
        (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  classical
  let L : (ι → ℝ) → ℝ := fun φ ↦ ∏ k : ι, Real.cos (φ k)
  have hL_deg : IsTrigPolyDegOne L := by
    refine isTrigPolyDegOne_of_slice fun φ k ↦ ?_
    rw [isTrigPolyDegOne1D_iff]
    refine ⟨0, ∏ j ∈ Finset.univ.erase k, Real.cos (φ j), 0, fun t ↦ ?_⟩
    simp only [L, zero_add, zero_mul, add_zero]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase k, Real.cos (Function.update φ k t j) =
        ∏ j ∈ Finset.univ.erase k, Real.cos (φ j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, mul_comm]
  have hmean : ∫ φ, L φ ∂uniformAnglePiMeasure ι = 0 := by
    rcases hnonempty with ⟨k0⟩
    rw [integral_uniformAnglePiMeasure_update hL_deg.toDegTwo k0]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    have hslice : ∀ t : ℝ,
        L (Function.update φ k0 t) =
          0 + (∏ j ∈ Finset.univ.erase k0, Real.cos (φ j)) * Real.cos t +
            0 * Real.sin t + 0 * Real.cos (2 * t) + 0 * Real.sin (2 * t) := fun t ↦ by
      simp only [L]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase k0, Real.cos (Function.update φ k0 t j) =
          ∏ j ∈ Finset.univ.erase k0, Real.cos (φ j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; ring
    simp_rw [hslice]
    exact integral_uniformAngleMeasure_trigPolyDegTwo1D
  refine ⟨hmean, ?_⟩
  rw [variance_eq_clifford_avg hL_deg]
  simp only [hmean, sub_zero]
  have hcos_sq : ∀ k : Fin 4, Real.cos (cliffordAngle k) ^ 2 =
      if (k = 0 ∨ k = 2) then (1 : ℝ) else 0 := fun k ↦ by
    fin_cases k
    · simp
    · simp
    · simp
    · have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      simp [hcos3]
  have hsum : ∑ a : ι → Fin 4, L (cliffordPoint a) ^ 2 = (2 : ℝ) ^ Fintype.card ι := by
    have hterm : ∀ a : ι → Fin 4,
        L (cliffordPoint a) ^ 2 = ∏ k : ι, Real.cos (cliffordAngle (a k)) ^ 2 := fun a ↦ by
      simp only [L, Finset.prod_pow, cliffordPoint_apply]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : ι) (x : Fin 4) ↦ Real.cos (cliffordAngle x) ^ 2)]
    have h1 : ∑ x : Fin 4, Real.cos (cliffordAngle x) ^ 2 = 2 := by
      simp_rw [hcos_sq]; rw [Fin.sum_univ_four]; norm_num
    simp [h1]
  rw [hsum, inv_pow]
  have h4 : (4 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  have h2n : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [h4]; field_simp [h2n]

/-- **Case-1 Disproof of literal Theorem 2 (`\label{thm minima}`, L202–230):** for every `n ≥ 1`,
there exists a `2n`-qubit, `2n`-parameter, `3`-term `CliffordVQA` with `O(1)` unit coefficients
and a fixed/free split (`n` fixed, `n` free parameters) with fixed Clifford point `a_θ` such that:
1. Term 0 is globally minimized (`L_0(θ_0, φ) = -1 = -|c_0|`) for all `φ`;
2. Every fixed-angle slice (including all 1- and 2-coordinate shifts) has strictly positive,
   exponentially vanishing remainder variance `Var_φ[R_0(θ', φ)] = 2^{-n}`;
3. Yet for EVERY `0 ≤ ε < 1` and EVERY `φ`, `(θ_0, φ)` fails to be an `ε`-approximate local
   minimum (indeed `∂_0 L(θ_0, φ) = 1` identically), so both the uniform and Clifford probabilities
   of `IsApproxLocalMin` equal `0`. -/
theorem thm_minima_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ (vqa : CliffordVQA (2 * n) (2 * n) 3)
      (free : Finset (Fin (2 * n)))
      (a_θ : {k : Fin (2 * n) // k ∉ free} → Fin 4),
      free.card = n ∧
      (∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
        vqa.termLoss 0 (mergeSplit free (cliffordPoint a_θ) φ) = -|vqa.observable.coeff 0|) ∧
      (∀ θ' : {k : Fin (2 * n) // k ∉ free} → ℝ,
        variance (fun φ : {k : Fin (2 * n) // k ∈ free} → ℝ ↦
          vqa.remainderLoss 0 (mergeSplit free θ' φ))
          (uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free}) = (2 : ℝ)⁻¹ ^ n) ∧
      (∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
        partialDeriv ⟨0, by omega⟩ vqa.loss (mergeSplit free (cliffordPoint a_θ) φ) = 1) ∧
      (∀ ε : ℝ, ε < 1 →
        uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free}
          {φ | IsApproxLocalMin vqa.loss ε (mergeSplit free (cliffordPoint a_θ) φ)} = 0) ∧
      cliffordProb (fun b : {k : Fin (2 * n) // k ∈ free} → Fin 4 ↦
        IsApproxLocalMin vqa.loss 0
          (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))) = 0 := by
  have h2n : 0 < 2 * n := by omega
  let q0 : Fin (2 * n) := ⟨0, h2n⟩
  let b1 : Fin (2 * n) → Bool := fun k ↦ decide (k.1 < n)
  let b3 : Fin (2 * n) → Bool := fun k ↦ decide (n ≤ k.1)
  let obs : PauliObservable (2 * n) 3 :=
    { coeff := ![1, 1, 1]
      pauli := ![(0, b1), (singleBit q0, b1), (0, b3)] }
  let vqa : CliffordVQA (2 * n) (2 * n) 3 :=
    { initState := allZeroState (2 * n)
      initState_stabilizer := isStabilizerState_allZeroState (2 * n)
      circuit := prodCosCircuit (2 * n)
      observable := obs }
  let free : Finset (Fin (2 * n)) := Finset.univ.filter fun k : Fin (2 * n) ↦ n ≤ k.1
  let a_θ : {k : Fin (2 * n) // k ∉ free} → Fin 4 := fun k ↦ if k.1.1 = 0 then 2 else 0
  have hfree_card : free.card = n := by
    have hbij : free.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨k.1 - n, by
          have : n ≤ k.1 := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 : n ≤ k₁.1 := (Finset.mem_filter.mp hk₁).2
          have h2 : n ≤ k₂.1 := (Finset.mem_filter.mp hk₂).2
          have hv : k₁.1 - n = k₂.1 - n := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨j.1 + n, by omega⟩, by simp [free], Fin.ext (by simp)⟩)
    simpa using hbij
  have hq0_not : q0 ∉ free := by simp [free, q0]; omega
  have hterm0 : ∀ ψ : Fin (2 * n) → ℝ,
      vqa.termLoss 0 ψ = ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ j.1 < n),
        Real.cos (ψ j) := fun ψ ↦ by
    rw [vqa.termLoss_eq_mul, vqa.unweightedTermLoss_eq]
    change 1 * expectVal (allZeroState (2 * n)) ((prodCosCircuit (2 * n)).unitary ψ)
      (hermitianPauli (0, b1)) = _
    rw [one_mul, prodCos_expectVal_Z]
    rfl
  have hterm1 : ∀ ψ : Fin (2 * n) → ℝ,
      vqa.termLoss 1 ψ = -Real.sin (ψ q0) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ 0 < j.1 ∧ j.1 < n),
          Real.cos (ψ j) := fun ψ ↦ by
    rw [vqa.termLoss_eq_mul, vqa.unweightedTermLoss_eq]
    change 1 * expectVal (allZeroState (2 * n)) ((prodCosCircuit (2 * n)).unitary ψ)
      (hermitianPauli (singleBit q0, b1)) = _
    have hb10 : b1 q0 = true := by simp [b1, q0]; omega
    rw [one_mul, prodCos_expectVal_Y0 h2n ψ hb10]
    rfl
  have hterm2 : ∀ ψ : Fin (2 * n) → ℝ,
      vqa.termLoss 2 ψ = ∏ j ∈ free, Real.cos (ψ j) := fun ψ ↦ by
    rw [vqa.termLoss_eq_mul, vqa.unweightedTermLoss_eq]
    change 1 * expectVal (allZeroState (2 * n)) ((prodCosCircuit (2 * n)).unitary ψ)
      (hermitianPauli (0, b3)) = _
    rw [one_mul, prodCos_expectVal_Z]
    rfl
  have hmin0 : ∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
      vqa.termLoss 0 (mergeSplit free (cliffordPoint a_θ) φ) = -|vqa.observable.coeff 0| := by
    intro φ
    rw [hterm0]
    have hq0_mem : q0 ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ j.1 < n) := by
      simp [q0]; omega
    rw [← Finset.mul_prod_erase _ _ hq0_mem]
    have hq0_val : Real.cos (mergeSplit free (cliffordPoint a_θ) φ q0) = -1 := by
      rw [mergeSplit_of_notMem free _ _ hq0_not, cliffordPoint_apply]
      simp [a_θ, q0]
    have hrest : ∏ j ∈ (Finset.univ.filter (fun j : Fin (2 * n) ↦ j.1 < n)).erase q0,
        Real.cos (mergeSplit free (cliffordPoint a_θ) φ j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : j ≠ q0 := (Finset.mem_erase.mp hj).1
      have hjlt : j.1 < n := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hjnot : j ∉ free := by simp [free]; omega
      have hj0 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
      rw [mergeSplit_of_notMem free _ _ hjnot, cliffordPoint_apply]
      simp [a_θ, hj0]
    rw [hq0_val, hrest, mul_one]
    change (-1 : ℝ) = -|(1 : ℝ)|
    norm_num
  have hrem_split : ∀ (θ' : {k : Fin (2 * n) // k ∉ free} → ℝ)
      (φ : {k : Fin (2 * n) // k ∈ free} → ℝ),
      vqa.remainderLoss 0 (mergeSplit free θ' φ) =
        vqa.termLoss 1 (mergeSplit free θ' (fun _ ↦ 0)) +
          ∏ j : {k : Fin (2 * n) // k ∈ free}, Real.cos (φ j) := fun θ' φ ↦ by
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [vqa.remainderLoss_eq_sum, herase, Finset.sum_pair (by decide)]
    congr 1
    · rw [hterm1, hterm1, mergeSplit_of_notMem free _ _ hq0_not,
        mergeSplit_of_notMem free _ _ hq0_not]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : j.1 < n := (Finset.mem_filter.mp hj).2.2
      have hjnot : j ∉ free := by simp [free]; omega
      rw [mergeSplit_of_notMem free _ _ hjnot, mergeSplit_of_notMem free _ _ hjnot]
    · rw [hterm2, ← Finset.prod_coe_sort free (fun j ↦ Real.cos (mergeSplit free θ' φ j))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mergeSplit_of_mem free _ _ j.2]
  have hvar_rem : ∀ θ' : {k : Fin (2 * n) // k ∉ free} → ℝ,
      variance (fun φ : {k : Fin (2 * n) // k ∈ free} → ℝ ↦
        vqa.remainderLoss 0 (mergeSplit free θ' φ))
        (uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free}) = (2 : ℝ)⁻¹ ^ n := fun θ' ↦ by
    let c₀ : ℝ := vqa.termLoss 1 (mergeSplit free θ' (fun _ ↦ 0))
    let G : ({k : Fin (2 * n) // k ∈ free} → ℝ) → ℝ := fun φ ↦ ∏ j, Real.cos (φ j)
    have hfun : (fun φ ↦ vqa.remainderLoss 0 (mergeSplit free θ' φ)) = fun φ ↦ c₀ + G φ :=
      funext fun φ ↦ hrem_split θ' φ
    have hnon : Nonempty {k : Fin (2 * n) // k ∈ free} :=
      ⟨⟨⟨n, by omega⟩, by simp [free]⟩⟩
    have hG := prod_cos_var_half_pow hnon
    have hG_deg : IsTrigPolyDegOne G := by
      have h2 := (vqa.termLoss_isTrigPolyDegOne 2).restrictFree free θ'
      have heq : (fun φ ↦ vqa.termLoss 2 (mergeSplit free θ' φ)) = G := funext fun φ ↦ by
        rw [hterm2, ← Finset.prod_coe_sort free (fun j ↦ Real.cos (mergeSplit free θ' φ j))]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [mergeSplit_of_mem free _ _ j.2]
      rwa [heq] at h2
    have hadd_deg : IsTrigPolyDegOne (fun φ ↦ c₀ + G φ) := (isTrigPolyDegOne_const c₀).add hG_deg
    have hmean_add : ∫ φ, (c₀ + G φ) ∂uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free} = c₀ := by
      rw [integral_add (integrable_const c₀) (hG_deg.toDegTwo.integrable _), integral_const,
        hG.1]
      simp
    rw [hfun, variance_eq_clifford_avg hadd_deg, hmean_add]
    have hsub : ∀ a : {k : Fin (2 * n) // k ∈ free} → Fin 4,
        (c₀ + G (cliffordPoint a) - c₀) ^ 2 = (G (cliffordPoint a) - 0) ^ 2 := fun a ↦ by ring
    simp_rw [hsub]
    have hvarG := variance_eq_clifford_avg hG_deg
    rw [hG.1] at hvarG
    rw [← hvarG, hG.2, Fintype.card_coe, hfree_card]
  have hgrad0 : ∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
      partialDeriv q0 vqa.loss (mergeSplit free (cliffordPoint a_θ) φ) = 1 := fun φ ↦ by
    let eq0 : Fin (2 * n) → ℝ := Pi.single q0 (Real.pi / 2)
    have hloss_sum : vqa.loss = fun ψ ↦ vqa.termLoss 0 ψ + (vqa.termLoss 1 ψ + vqa.termLoss 2 ψ) :=
      funext fun ψ ↦ by rw [vqa.loss_eq_sum_termLoss, Fin.sum_univ_three, add_assoc]
    have h12_deg : IsTrigPolyDegOne (fun ψ ↦ vqa.termLoss 1 ψ + vqa.termLoss 2 ψ) :=
      (vqa.termLoss_isTrigPolyDegOne 1).add (vqa.termLoss_isTrigPolyDegOne 2)
    rw [hloss_sum, partialDeriv_add (vqa.termLoss_isTrigPolyDegOne 0) h12_deg,
      partialDeriv_add (vqa.termLoss_isTrigPolyDegOne 1) (vqa.termLoss_isTrigPolyDegOne 2),
      partialDeriv_eq_zero_of_isLocalMin (vqa.isLocalMin_termLoss_of_eq_neg_abs 0 (hmin0 φ)) q0,
      zero_add]
    have hd2 : partialDeriv q0 (vqa.termLoss 2) (mergeSplit free (cliffordPoint a_θ) φ) = 0 := by
      rw [partialDeriv_eq_paramShift (vqa.termLoss_isTrigPolyDegOne 2)]
      change (1 / 2 : ℝ) * (vqa.termLoss 2 (mergeSplit free (cliffordPoint a_θ) φ + eq0) -
        vqa.termLoss 2 (mergeSplit free (cliffordPoint a_θ) φ - eq0)) = 0
      rw [hterm2, hterm2]
      have h1 : ∏ j ∈ free, Real.cos ((mergeSplit free (cliffordPoint a_θ) φ + eq0) j) =
          ∏ j ∈ free, Real.cos (mergeSplit free (cliffordPoint a_θ) φ j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hne : j ≠ q0 := fun h ↦ hq0_not (h ▸ hj)
          simp [eq0, Pi.single_eq_of_ne hne]
      have h2 : ∏ j ∈ free, Real.cos ((mergeSplit free (cliffordPoint a_θ) φ - eq0) j) =
          ∏ j ∈ free, Real.cos (mergeSplit free (cliffordPoint a_θ) φ j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hne : j ≠ q0 := fun h ↦ hq0_not (h ▸ hj)
          simp [eq0, Pi.single_eq_of_ne hne]
      rw [h1, h2, sub_self, mul_zero]
    have hd1 : partialDeriv q0 (vqa.termLoss 1) (mergeSplit free (cliffordPoint a_θ) φ) = 1 := by
      rw [partialDeriv_eq_paramShift (vqa.termLoss_isTrigPolyDegOne 1)]
      change (1 / 2 : ℝ) * (vqa.termLoss 1 (mergeSplit free (cliffordPoint a_θ) φ + eq0) -
        vqa.termLoss 1 (mergeSplit free (cliffordPoint a_θ) φ - eq0)) = 1
      rw [hterm1, hterm1]
      have hprod1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ 0 < j.1 ∧ j.1 < n),
          Real.cos ((mergeSplit free (cliffordPoint a_θ) φ + eq0) j) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2.1
        have hjlt : j.1 < n := (Finset.mem_filter.mp hj).2.2
        have hne : j ≠ q0 := fun h ↦ by have : j.1 = 0 := congrArg Fin.val h; omega
        have hjnot : j ∉ free := by simp [free]; omega
        simp [eq0, Pi.single_eq_of_ne hne, mergeSplit_of_notMem free _ _ hjnot,
          cliffordPoint_apply, a_θ, hpos.ne']
      have hprod2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ 0 < j.1 ∧ j.1 < n),
          Real.cos ((mergeSplit free (cliffordPoint a_θ) φ - eq0) j) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2.1
        have hjlt : j.1 < n := (Finset.mem_filter.mp hj).2.2
        have hne : j ≠ q0 := fun h ↦ by have : j.1 = 0 := congrArg Fin.val h; omega
        have hjnot : j ∉ free := by simp [free]; omega
        simp [eq0, Pi.single_eq_of_ne hne, mergeSplit_of_notMem free _ _ hjnot,
          cliffordPoint_apply, a_θ, hpos.ne']
      have hq0_ang : mergeSplit free (cliffordPoint a_θ) φ q0 = Real.pi := by
        rw [mergeSplit_of_notMem free _ _ hq0_not, cliffordPoint_apply]
        simp [a_θ, q0]
      rw [hprod1, hprod2]
      simp only [eq0, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, hq0_ang,
        Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two, Real.cos_pi]
      ring
    rw [hd1, hd2, add_zero]
  refine ⟨vqa, free, a_θ, hfree_card, hmin0, hvar_rem, hgrad0, fun ε hε ↦ ?_, ?_⟩
  · have hempty : {φ : {k : Fin (2 * n) // k ∈ free} → ℝ |
        IsApproxLocalMin vqa.loss ε (mergeSplit free (cliffordPoint a_θ) φ)} = ∅ := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hloc
      have hle : |partialDeriv q0 vqa.loss (mergeSplit free (cliffordPoint a_θ) φ)| ≤ ε :=
        ((isApproxLocalMin_iff _ _ _).mp hloc).1 q0
      rw [hgrad0 φ, abs_one] at hle
      linarith
    rw [hempty, measure_empty]
  · classical
    rw [cliffordProb_eq_sum_ite]
    have hzero : ∀ b : {k : Fin (2 * n) // k ∈ free} → Fin 4,
        ¬ IsApproxLocalMin vqa.loss 0 (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b)) := by
      intro b hloc
      have hle := ((isApproxLocalMin_iff _ _ _).mp hloc).1 q0
      rw [hgrad0 (cliffordPoint b), abs_one] at hle
      linarith
    simp [hzero]

/-! ### Section 3.4: Random Pauli instantiation of Theorem 2's shifted hypotheses -/

/-- **Section 3.4 (L257) random-Pauli justification of Theorem 2:** for any `CliffordCircuit`,
stabilizer initial state `ρ`, fixed/free split `(free, θ_i)`, and threshold `t > 0`, the fraction
of Pauli strings `p : PauliLabel n` whose restricted second moment `E_φ[L_p(θ', φ)^2]` is at least
`t` for SOME shift `θ'` in `ShiftedWithinTwo free θ_i` is at most
`(1 + 2 * (m - |free|) + 4 * (m - |free|)^2) * 2^{-n} / t`. -/
theorem thm_minima_random_pauli_shift_bound {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ)
    (free : Finset (Fin m)) (θ_i : {k : Fin m // k ∉ free} → ℝ) {t : ℝ} (ht : 0 < t) :
    let k_fix : ℕ := Fintype.card {k : Fin m // k ∉ free}
    (((@Finset.filter (PauliLabel n) (fun p : PauliLabel n ↦
        ∃ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' ∧
          t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
            ∂uniformAnglePiMeasure {k : Fin m // k ∈ free})
        (Classical.decPred _) Finset.univ).card : ℝ) / (4 ^ n : ℝ)) ≤
      (1 + 2 * (k_fix : ℝ) + 4 * (k_fix : ℝ) ^ 2) * ((2 : ℝ)⁻¹ ^ n / t) := by
  classical
  intro k_fix
  let bad : ({k : Fin m // k ∉ free} → ℝ) → Finset (PauliLabel n) := fun θ' ↦
    Finset.univ.filter fun p : PauliLabel n ↦
      t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
        ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}
  let S₁ : Finset (({k : Fin m // k ∉ free} × Bool)) := Finset.univ
  let S₂ : Finset (({k : Fin m // k ∉ free} × {k : Fin m // k ∉ free}) × (Bool × Bool)) :=
    Finset.univ
  let θ₁ : ({k : Fin m // k ∉ free} × Bool) → ({k : Fin m // k ∉ free} → ℝ) :=
    fun x ↦ θ_i + Pi.single x.1 (signVal x.2 * (Real.pi / 2))
  let θ₂ : (({k : Fin m // k ∉ free} × {k : Fin m // k ∉ free}) × (Bool × Bool)) →
      ({k : Fin m // k ∉ free} → ℝ) :=
    fun x ↦ θ_i + Pi.single x.1.1 (signVal x.2.1 * (Real.pi / 2)) +
      Pi.single x.1.2 (signVal x.2.2 * (Real.pi / 2))
  let allBad : Finset (PauliLabel n) :=
    bad θ_i ∪ (S₁.biUnion (fun x ↦ bad (θ₁ x)) ∪ S₂.biUnion (fun x ↦ bad (θ₂ x)))
  have hsub :
      (Finset.univ.filter fun p : PauliLabel n ↦
        ∃ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' ∧
          t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
            ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}) ⊆ allBad := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨θ', hsh, ht'⟩
    simp only [allBad, Finset.mem_union, Finset.mem_biUnion, S₁, S₂, Finset.mem_univ, true_and]
    rcases (shiftedWithinTwo_iff free θ_i θ').mp hsh with rfl | ⟨k, s, rfl⟩ | ⟨k, l, s₁, s₂, rfl⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ht'⟩)
    · exact Or.inr (Or.inl ⟨(k, s), Finset.mem_filter.mpr ⟨Finset.mem_univ p, ht'⟩⟩)
    · exact Or.inr (Or.inr ⟨((k, l), (s₁, s₂)), Finset.mem_filter.mpr ⟨Finset.mem_univ p, ht'⟩⟩)
  have hcard_le :
      ((Finset.univ.filter fun p : PauliLabel n ↦
        ∃ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' ∧
          t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
            ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}).card : ℝ) ≤
        (bad θ_i).card + (∑ x ∈ S₁, ((bad (θ₁ x)).card : ℝ)) +
          (∑ x ∈ S₂, ((bad (θ₂ x)).card : ℝ)) := by
    have hnat :
        (Finset.univ.filter fun p : PauliLabel n ↦
          ∃ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' ∧
            t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
              ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}).card ≤
          (bad θ_i).card + ((∑ x ∈ S₁, (bad (θ₁ x)).card) + ∑ x ∈ S₂, (bad (θ₂ x)).card) := by
      calc
        _ ≤ allBad.card := Finset.card_le_card hsub
        _ ≤ (bad θ_i).card + (S₁.biUnion (fun x ↦ bad (θ₁ x)) ∪
              S₂.biUnion (fun x ↦ bad (θ₂ x))).card := Finset.card_union_le _ _
        _ ≤ (bad θ_i).card + ((S₁.biUnion (fun x ↦ bad (θ₁ x))).card +
              (S₂.biUnion (fun x ↦ bad (θ₂ x))).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ (bad θ_i).card + ((∑ x ∈ S₁, (bad (θ₁ x)).card) + ∑ x ∈ S₂, (bad (θ₂ x)).card) :=
            Nat.add_le_add_left (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le) _
    have hcast : ((Finset.univ.filter fun p : PauliLabel n ↦
        ∃ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' ∧
          t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
            ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}).card : ℝ) ≤
        ((bad θ_i).card : ℝ) + ((∑ x ∈ S₁, ((bad (θ₁ x)).card : ℝ)) +
          ∑ x ∈ S₂, ((bad (θ₂ x)).card : ℝ)) := by exact_mod_cast hnat
    linarith
  have hbound : ∀ θ' : {k : Fin m // k ∉ free} → ℝ,
      ((bad θ').card : ℝ) / (4 ^ n : ℝ) ≤ (2 : ℝ)⁻¹ ^ n / t := fun θ' ↦
    random_pauli_second_moment_markov c hρ free θ' ht
  calc
    ((Finset.univ.filter fun p : PauliLabel n ↦
        ∃ θ' : {k : Fin m // k ∉ free} → ℝ, ShiftedWithinTwo free θ_i θ' ∧
          t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ' φ)) (hermitianPauli p) ^ 2
            ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}).card : ℝ) / (4 ^ n : ℝ)
      ≤ ((bad θ_i).card + (∑ x ∈ S₁, ((bad (θ₁ x)).card : ℝ)) +
          (∑ x ∈ S₂, ((bad (θ₂ x)).card : ℝ))) / (4 ^ n : ℝ) :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ((bad θ_i).card : ℝ) / (4 ^ n : ℝ) +
          (∑ x ∈ S₁, ((bad (θ₁ x)).card : ℝ) / (4 ^ n : ℝ)) +
          (∑ x ∈ S₂, ((bad (θ₂ x)).card : ℝ) / (4 ^ n : ℝ)) := by
        simp only [add_div, Finset.sum_div]
    _ ≤ (2 : ℝ)⁻¹ ^ n / t +
          (∑ _x ∈ S₁, (2 : ℝ)⁻¹ ^ n / t) +
          (∑ _x ∈ S₂, (2 : ℝ)⁻¹ ^ n / t) :=
        add_le_add (add_le_add (hbound θ_i) (Finset.sum_le_sum fun x _ ↦ hbound (θ₁ x)))
          (Finset.sum_le_sum fun x _ ↦ hbound (θ₂ x))
    _ = (1 + 2 * (k_fix : ℝ) + 4 * (k_fix : ℝ) ^ 2) * ((2 : ℝ)⁻¹ ^ n / t) := by
        simp only [S₁, S₂, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, k_fix]
        ring

/-! ### Section 3.5: Exact local minimum theorem (Eq. (13)) -/

private theorem hasDerivAt_third_comp_line {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (ψ v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun u : ℝ ↦ deriv (fun w : ℝ ↦ F (ψ + w • v)) u) s)
      (∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m,
        v k * v l * v r * partialDeriv r (partialDeriv l (partialDeriv k F)) (ψ + t • v)) t := by
  have hsecond :
      (fun s : ℝ ↦ deriv (fun u : ℝ ↦ deriv (fun w : ℝ ↦ F (ψ + w • v)) u) s) =
        fun s : ℝ ↦ ∑ k : Fin m, ∑ l : Fin m,
          v k * v l * partialDeriv l (partialDeriv k F) (ψ + s • v) := by
    ext s
    rw [(hasDerivAt_second_comp_line hF ψ v s).deriv]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsymm := congrFun (congrFun (hF.hessianMatrix_isHermitian (ψ + s • v)).eq l) k
    simp only [conjTranspose_apply, star_trivial, hessianMatrix_apply] at hsymm
    rw [hessianMatrix_apply, ← hsymm]
    ring
  rw [hsecond]
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦ ∑ k : Fin m, ∑ l : Fin m,
          v k * v l * partialDeriv l (partialDeriv k F) (ψ + s • v))
        (∑ k : Fin m, ∑ l : Fin m,
          v k * v l * ∑ r : Fin m,
            v r * partialDeriv r (partialDeriv l (partialDeriv k F)) (ψ + t • v)) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    have hdeg := (hF.isTrigPolyDegOne_partialDeriv k).isTrigPolyDegOne_partialDeriv l
    exact HasDerivAt.const_mul (v k * v l)
      (hasDerivAt_comp_line hdeg.toDegTwo.contDiff ψ v t)
  convert hsum using 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private theorem exists_third_deriv_bound {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k l r : Fin m) (ψ : Fin m → ℝ),
      |partialDeriv r (partialDeriv l (partialDeriv k F)) ψ| ≤ B := by
  classical
  have hex : ∀ p : (Fin m × Fin m) × Fin m,
      ∃ C : ℝ, ∀ ψ : Fin m → ℝ,
        |partialDeriv p.2 (partialDeriv p.1.2 (partialDeriv p.1.1 F)) ψ| ≤ C := fun p ↦ by
    have hdeg := ((hF.isTrigPolyDegOne_partialDeriv p.1.1).isTrigPolyDegOne_partialDeriv
      p.1.2).isTrigPolyDegOne_partialDeriv p.2
    exact hdeg.toDegTwo.bounded
  let C : (Fin m × Fin m) × Fin m → ℝ := fun p ↦ (hex p).choose
  let B : ℝ := ∑ p : (Fin m × Fin m) × Fin m, max (C p) 0
  refine ⟨B, Finset.sum_nonneg fun p _ ↦ le_max_right _ _, fun k l r ψ ↦ ?_⟩
  have h1 : |partialDeriv r (partialDeriv l (partialDeriv k F)) ψ| ≤
      max (C ((k, l), r)) 0 :=
    ((hex ((k, l), r)).choose_spec ψ).trans (le_max_left _ _)
  exact h1.trans (Finset.single_le_sum (fun p _ ↦ le_max_right (C p) 0)
    (Finset.mem_univ ((k, l), r)))

/-- **Section 3.5 (Eq. (13)), Exact Local Minimum Criterion:** suppose `θ_I` globally minimizes a
subset loss `L_I(θ_I, φ') = -∑_{i ∈ I} |c_i|` identically across all free parameters `φ'`, the
fixed-coordinate Hessian block of `L_I` at `(θ_I, φ)` is strictly positive definite (`PosDef`),
and the remainder `R_I` together with its fixed-coordinate gradient and Hessian vanishes identically
along `{θ_I} × ℝ^{free}`. Then `(θ_I, φ)` is an exact local minimum (`IsLocalMin`) of the full
loss `L`. -/
theorem exact_local_min_of_vanishing_remainder {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) (free : Finset (Fin m))
    (θ_I : {k : Fin m // k ∉ free} → ℝ) (φ : {k : Fin m // k ∈ free} → ℝ)
    (hminI : ∀ φ' : {k : Fin m // k ∈ free} → ℝ,
      vqa.subsetLoss I (mergeSplit free θ_I φ') = -∑ i ∈ I, |vqa.observable.coeff i|)
    (hposDef :
      (Matrix.of fun j k : {k : Fin m // k ∉ free} ↦
        hessianMatrix (vqa.subsetLoss I) (mergeSplit free θ_I φ) j.1 k.1).PosDef)
    (hR0 : ∀ φ' : {k : Fin m // k ∈ free} → ℝ,
      vqa.subsetRemainderLoss I (mergeSplit free θ_I φ') = 0)
    (hR1 : ∀ (φ' : {k : Fin m // k ∈ free} → ℝ) (j : {k : Fin m // k ∉ free}),
      partialDeriv j.1 (vqa.subsetRemainderLoss I) (mergeSplit free θ_I φ') = 0)
    (hR2 : ∀ (φ' : {k : Fin m // k ∈ free} → ℝ) (j k : {k : Fin m // k ∉ free}),
      hessianMatrix (vqa.subsetRemainderLoss I) (mergeSplit free θ_I φ') j.1 k.1 = 0) :
    IsLocalMin vqa.loss (mergeSplit free θ_I φ) := by
  let ψ₀ : Fin m → ℝ := mergeSplit free θ_I φ
  have hloss_split : vqa.loss = fun ψ ↦ vqa.subsetLoss I ψ + vqa.subsetRemainderLoss I ψ :=
    funext fun ψ ↦ vqa.loss_eq_subsetLoss_add_subsetRemainderLoss I ψ
  have hL0_eq : vqa.loss ψ₀ = -∑ i ∈ I, |vqa.observable.coeff i| := by
    rw [hloss_split]; simp [ψ₀, hminI φ, hR0 φ]
  by_cases hfix_empty : IsEmpty {k : Fin m // k ∉ free}
  · refine Filter.Eventually.of_forall fun ψ ↦ ?_
    let φ' : {k : Fin m // k ∈ free} → ℝ := fun k ↦ ψ k.1
    have hψ : ψ = mergeSplit free θ_I φ' := by
      ext k
      by_cases hk : k ∈ free
      · simp [φ', hk]
      · exact (hfix_empty.false ⟨k, hk⟩).elim
    rw [hψ, hloss_split]
    simp only [hminI, hR0, add_zero, le_refl]
  · have hfix_nonempty : Nonempty {k : Fin m // k ∉ free} := not_isEmpty_iff.mp hfix_empty
    let H₀ : Matrix {k : Fin m // k ∉ free} {k : Fin m // k ∉ free} ℝ :=
      Matrix.of fun j k ↦ hessianMatrix (vqa.subsetLoss I) ψ₀ j.1 k.1
    let lam : ℝ := (Finset.univ : Finset {k : Fin m // k ∉ free}).inf' Finset.univ_nonempty
      hposDef.isHermitian.eigenvalues
    have hlam_pos : 0 < lam := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact hposDef.eigenvalues_pos j
    have hquad0 : ∀ w : {k : Fin m // k ∉ free} → ℝ,
        lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H₀ *ᵥ w) := fun w ↦ by
      have hH := hposDef.isHermitian
      let U := hH.eigenvectorUnitary.1
      let u := Uᴴ *ᵥ w
      have hspec : H₀ = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
          star_eq_conjTranspose] using hH.spectral_theorem
      have hU : U * Uᴴ = 1 := by
        simpa [U, star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      have hwu : w ᵥ* U = u := by
        simp only [u, Matrix.conjTranspose_eq_transpose_of_trivial]
        simpa [Matrix.transpose_transpose] using (Matrix.vecMul_transpose Uᵀ w)
      have hww : w ⬝ᵥ w = u ⬝ᵥ u := by
        calc
          w ⬝ᵥ w = w ⬝ᵥ ((U * Uᴴ) *ᵥ w) := by rw [hU, Matrix.one_mulVec]
          _ = w ⬝ᵥ (U *ᵥ u) := by simp only [u, Matrix.mulVec_mulVec]
          _ = (w ᵥ* U) ⬝ᵥ u := Matrix.dotProduct_mulVec w U u
          _ = u ⬝ᵥ u := by rw [hwu]
      have hHw : w ⬝ᵥ (H₀ *ᵥ w) = ∑ j, hH.eigenvalues j * u j ^ 2 := by
        have hstep : w ⬝ᵥ (H₀ *ᵥ w) = w ⬝ᵥ ((U * Matrix.diagonal hH.eigenvalues * Uᴴ) *ᵥ w) := by
          conv_lhs => rw [hspec]
        calc
          w ⬝ᵥ (H₀ *ᵥ w) = w ⬝ᵥ ((U * Matrix.diagonal hH.eigenvalues * Uᴴ) *ᵥ w) := hstep
          _ = w ⬝ᵥ (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ u)) := by
              simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (w ᵥ* U) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ u) :=
              Matrix.dotProduct_mulVec w U _
          _ = u ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ u) := by rw [hwu]
          _ = ∑ j, hH.eigenvalues j * u j ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hww, hHw, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle : lam ≤ hH.eigenvalues j := Finset.inf'_le _ (Finset.mem_univ j)
      nlinarith [sq_nonneg (u j)]
    rcases exists_third_deriv_bound vqa.loss_isTrigPolyDegOne with ⟨B, hB_nn, hB⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      rcases hfix_nonempty with ⟨⟨k, _⟩⟩
      exact Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2)
    have hcont_entry : ∀ j k : {x : Fin m // x ∉ free},
        Continuous (fun φ' : {x : Fin m // x ∈ free} → ℝ ↦
          hessianMatrix (vqa.subsetLoss I) (mergeSplit free θ_I φ') j.1 k.1) := fun j k ↦ by
      have hdeg : IsTrigPolyDegOne (fun ψ ↦ hessianMatrix (vqa.subsetLoss I) ψ j.1 k.1) := by
        have heq : (fun ψ ↦ hessianMatrix (vqa.subsetLoss I) ψ j.1 k.1) =
            partialDeriv j.1 (partialDeriv k.1 (vqa.subsetLoss I)) :=
          funext fun ψ ↦ hessianMatrix_apply _ ψ j.1 k.1
        rw [heq]
        exact ((vqa.subsetLoss_isTrigPolyDegOne I).isTrigPolyDegOne_partialDeriv
          k.1).isTrigPolyDegOne_partialDeriv j.1
      exact (hdeg.restrictFree free θ_I).toDegTwo.continuous
    have hev_hess : ∀ᶠ φ' in nhds φ, ∀ j k : {x : Fin m // x ∉ free},
        |hessianMatrix (vqa.subsetLoss I) (mergeSplit free θ_I φ') j.1 k.1 - H₀ j k| ≤
          lam / (2 * (m : ℝ)) := by
      have hpos_tol : 0 < lam / (2 * (m : ℝ)) := by positivity
      have hall : ∀ p : {x : Fin m // x ∉ free} × {x : Fin m // x ∉ free},
          ∀ᶠ φ' in nhds φ,
            |hessianMatrix (vqa.subsetLoss I) (mergeSplit free θ_I φ') p.1.1 p.2.1 -
              H₀ p.1 p.2| < lam / (2 * (m : ℝ)) := fun p ↦ by
        have hc := (hcont_entry p.1 p.2).continuousAt (x := φ)
        have hdist := Metric.tendsto_nhds.mp hc.tendsto (lam / (2 * (m : ℝ))) hpos_tol
        exact hdist.mono fun φ' hφ' ↦ by
          simpa only [Real.dist_eq, H₀, Matrix.of_apply, ψ₀] using hφ'
      have hfin := Filter.eventually_all.mpr hall
      refine hfin.mono fun φ' hφ' j k ↦ le_of_lt (hφ' (j, k))
    rcases Metric.eventually_nhds_iff.mp hev_hess with ⟨ρ₁, hρ₁, hball₁⟩
    let ρ₂ : ℝ := (3 * lam) / (4 * (B + 1) * (m : ℝ) ^ 2)
    have hρ₂ : 0 < ρ₂ := by positivity
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨ρ, hρ, fun ψ hψ ↦ ?_⟩
    let φ' : {x : Fin m // x ∈ free} → ℝ := fun x ↦ ψ x.1
    let ψ_base : Fin m → ℝ := mergeSplit free θ_I φ'
    let v : Fin m → ℝ := fun k ↦ if hk : k ∈ free then 0 else ψ k - θ_I ⟨k, hk⟩
    have hψ_eq : ψ = ψ_base + v := by
      ext k
      by_cases hk : k ∈ free
      · simp [ψ_base, v, φ', hk]
      · simp [ψ_base, v, hk]
    have hdist_φ : dist φ' φ < ρ₁ := by
      rw [dist_pi_lt_iff hρ₁]
      intro x
      have hx := (dist_pi_lt_iff hρ).mp hψ x.1
      have hbase : mergeSplit free θ_I φ x.1 = φ x := mergeSplit_of_mem free θ_I φ x.2
      rw [hbase] at hx
      exact lt_of_lt_of_le hx (min_le_left _ _)
    have hv_lt : ∀ k : Fin m, |v k| < ρ₂ := fun k ↦ by
      by_cases hk : k ∈ free
      · simp [v, hk, hρ₂]
      · have hx := (dist_pi_lt_iff hρ).mp hψ k
        have hbase : mergeSplit free θ_I φ k = θ_I ⟨k, hk⟩ := mergeSplit_of_notMem free θ_I φ hk
        rw [hbase, Real.dist_eq] at hx
        simpa [v, hk] using lt_of_lt_of_le hx (min_le_right _ _)
    let g : ℝ → ℝ := fun t ↦ vqa.loss (ψ_base + t • v)
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      ContDiff.comp vqa.loss_isTrigPolyDegOne.toDegTwo.contDiff
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg0 : g 0 = vqa.loss ψ₀ := by
      simp only [g, zero_smul, add_zero, hloss_split, ψ_base, hminI φ', hR0 φ', add_zero, hL0_eq]
    have hg1 : g 1 = vqa.loss ψ := by simp [g, hψ_eq]
    have hdg0 : deriv g 0 = 0 := by
      rw [(hasDerivAt_comp_line vqa.loss_isTrigPolyDegOne.toDegTwo.contDiff ψ_base v 0).deriv]
      simp only [zero_smul, add_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ free
      · simp [v, hk]
      · rw [hloss_split, partialDeriv_add (vqa.subsetLoss_isTrigPolyDegOne I)
          (vqa.subsetRemainderLoss_isTrigPolyDegOne I),
          partialDeriv_eq_zero_of_isLocalMin
            (vqa.isLocalMin_subsetLoss_of_eq_neg_sum_abs I (hminI φ')) k,
          hR1 φ' ⟨k, hk⟩, add_zero, mul_zero]
    let w : {x : Fin m // x ∉ free} → ℝ := fun x ↦ v x.1
    have hddg0 : deriv (deriv g) 0 =
        ∑ j : {x : Fin m // x ∉ free}, ∑ k : {x : Fin m // x ∉ free},
          w j * hessianMatrix (vqa.subsetLoss I) ψ_base j.1 k.1 * w k := by
      rw [(hasDerivAt_second_comp_line vqa.loss_isTrigPolyDegOne ψ_base v 0).deriv]
      simp only [zero_smul, add_zero, dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hsplit_sum : ∀ f : Fin m → ℝ, (∀ k ∈ free, f k = 0) →
          ∑ k : Fin m, f k = ∑ j : {x : Fin m // x ∉ free}, f j.1 := fun f hf ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ free) f]
        have hz : ∑ k ∈ Finset.univ.filter (· ∈ free), f k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hf k (Finset.mem_filter.mp hk).2
        rw [hz, zero_add]
        refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsplit_sum _ (fun k hk ↦ by simp [v, hk])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsplit_sum _ (fun k hk ↦ by simp [v, hk])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hloss_split, hessianMatrix_add (vqa.subsetLoss_isTrigPolyDegOne I)
        (vqa.subsetRemainderLoss_isTrigPolyDegOne I), Matrix.add_apply, hR2 φ' j k, add_zero]
      dsimp only [w]; ring
    have hw_sq : ∑ k : Fin m, v k ^ 2 = w ⬝ᵥ w := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ free) (fun k ↦ v k ^ 2)]
      have hz : ∑ k ∈ Finset.univ.filter (· ∈ free), v k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [v, (Finset.mem_filter.mp hk).2]
      rw [hz, zero_add, dotProduct]
      refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ ↦ by dsimp only [w]; ring)
    have hddg_ge : (lam / 2) * (w ⬝ᵥ w) ≤ deriv (deriv g) 0 := by
      rw [hddg0]
      have hdiff :
          |∑ j : {x : Fin m // x ∉ free}, ∑ k : {x : Fin m // x ∉ free},
            w j * (hessianMatrix (vqa.subsetLoss I) ψ_base j.1 k.1 - H₀ j k) * w k| ≤
            (lam / 2) * (w ⬝ᵥ w) := by
        have hcard_le : (Fintype.card {x : Fin m // x ∉ free} : ℝ) ≤ (m : ℝ) := by
          have : Fintype.card {x : Fin m // x ∉ free} ≤ m :=
            (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m)
          exact_mod_cast this
        have hcs : (∑ j : {x : Fin m // x ∉ free}, |w j|) ^ 2 ≤ (m : ℝ) * (w ⬝ᵥ w) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {x : Fin m // x ∉ free})
            (fun _ ↦ (1 : ℝ)) (fun j ↦ |w j|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one, sq_abs] at h1
          have hdot : ∑ j : {x : Fin m // x ∉ free}, w j ^ 2 = w ⬝ᵥ w := by
            simp only [dotProduct, sq]
          rw [hdot] at h1
          have hwnn : 0 ≤ w ⬝ᵥ w := by
            rw [← hdot]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          exact h1.trans (mul_le_mul_of_nonneg_right hcard_le hwnn)
        calc
          |∑ j, ∑ k, w j * (hessianMatrix (vqa.subsetLoss I) ψ_base j.1 k.1 - H₀ j k) * w k|
            ≤ ∑ j, ∑ k, |w j * (hessianMatrix (vqa.subsetLoss I) ψ_base j.1 k.1 - H₀ j k) * w k| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ j, ∑ k, |w j| * (lam / (2 * (m : ℝ))) * |w k| := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_mul]
              have htol := hball₁ hdist_φ j k
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htol (abs_nonneg _)) (abs_nonneg _)
          _ = (lam / (2 * (m : ℝ))) * (∑ j, |w j|) ^ 2 := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ (lam / (2 * (m : ℝ))) * ((m : ℝ) * (w ⬝ᵥ w)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (lam / 2) * (w ⬝ᵥ w) := by field_simp [hm_pos.ne']
      have hdecomp :
          ∑ j : {x : Fin m // x ∉ free}, ∑ k : {x : Fin m // x ∉ free},
              w j * hessianMatrix (vqa.subsetLoss I) ψ_base j.1 k.1 * w k =
            w ⬝ᵥ (H₀ *ᵥ w) +
              ∑ j : {x : Fin m // x ∉ free}, ∑ k : {x : Fin m // x ∉ free},
                w j * (hessianMatrix (vqa.subsetLoss I) ψ_base j.1 k.1 - H₀ j k) * w k := by
        have hHw : w ⬝ᵥ (H₀ *ᵥ w) =
            ∑ j : {x : Fin m // x ∉ free}, ∑ k : {x : Fin m // x ∉ free},
              w j * H₀ j k * w k := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hHw, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdecomp]
      linarith [(abs_le.mp hdiff).1, hquad0 w]
    have hthird_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |deriv (deriv (deriv g)) t| ≤ (B + 1) * (m : ℝ) ^ 2 * ρ₂ * (w ⬝ᵥ w) := fun t _ ↦ by
      rw [(hasDerivAt_third_comp_line vqa.loss_isTrigPolyDegOne ψ_base v t).deriv]
      have hsum_v : (∑ k : Fin m, |v k|) ≤ (m : ℝ) * ρ₂ := by
        calc
          ∑ k : Fin m, |v k| ≤ ∑ _k : Fin m, ρ₂ :=
            Finset.sum_le_sum fun k _ ↦ le_of_lt (hv_lt k)
          _ = (m : ℝ) * ρ₂ := by simp
      have hcs_v : (∑ k : Fin m, |v k|) ^ 2 ≤ (m : ℝ) * (w ⬝ᵥ w) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ ↦ (1 : ℝ)) (fun k ↦ |v k|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at h1
        rwa [hw_sq] at h1
      calc
        |∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m,
            v k * v l * v r *
              partialDeriv r (partialDeriv l (partialDeriv k vqa.loss)) (ψ_base + t • v)|
          ≤ ∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m,
              |v k * v l * v r *
                partialDeriv r (partialDeriv l (partialDeriv k vqa.loss)) (ψ_base + t • v)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m, |v k| * |v l| * |v r| * (B + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
              Finset.sum_le_sum fun r _ ↦ ?_
            rw [abs_mul, abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((hB k l r (ψ_base + t • v)).trans (by linarith)) (by positivity)
        _ = (B + 1) * ((∑ k : Fin m, |v k|) ^ 2 * (∑ k : Fin m, |v k|)) := by
            rw [sq]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ (B + 1) * (((m : ℝ) * (w ⬝ᵥ w)) * ((m : ℝ) * ρ₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hcs_v hsum_v (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg m) (by
                rw [← hw_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = (B + 1) * (m : ℝ) ^ 2 * ρ₂ * (w ⬝ᵥ w) := by ring
    have htay := taylor_quad_remainder_bound hg_smooth hthird_bound
    rw [hg1, hg0, hdg0, add_zero] at htay
    have hcoeff : ((B + 1) * (m : ℝ) ^ 2 * ρ₂) / 6 = lam / 8 := by
      dsimp only [ρ₂]
      have hB1 : (B + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hB1, hm_pos.ne']
      ring
    have hwnn : 0 ≤ w ⬝ᵥ w := by
      rw [← hw_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlow := (abs_le.mp htay).1
    have hrem_eq : (B + 1) * (m : ℝ) ^ 2 * ρ₂ * (w ⬝ᵥ w) / 6 = (lam / 8) * (w ⬝ᵥ w) := by
      rw [mul_div_right_comm, hcoeff]
    rw [hrem_eq] at hlow
    nlinarith

/-! ### Non-degenerate joint non-vacuity witnesses for Theorems 1 and 2 -/

/-- **Joint Non-Vacuity Witness for Theorem 1 (`thm_zero_sum_variance_bound` &
`thm_zero_gap_bound`):** for every `n ≥ 2`, `prodCosCircuit n` with observable `Z_0 ⋯ Z_{n-1}` is
a non-degenerate `n`-qubit, `n`-parameter `CliffordVQA` with mean `0`, strictly positive variance
`2^{-n} > 0`, unit Clifford gap `δ = 1`, and Clifford nonzero probability equal to `2^{-n}`. -/
theorem thm_zero_nonvacuity_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ vqa : CliffordVQA n n 1,
      ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin n) = 0 ∧
      variance vqa.loss (uniformAnglePiMeasure (Fin n)) = (2 : ℝ)⁻¹ ^ n ∧
      (∀ a : Fin n → Fin 4,
        vqa.loss (cliffordPoint a) = ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin n) ∨
          (1 : ℝ) ≤ |vqa.loss (cliffordPoint a) -
            ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin n)|) ∧
      cliffordProb (fun a : Fin n → Fin 4 ↦
        0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin n)|) =
        (2 : ℝ)⁻¹ ^ n := by
  let obs : PauliObservable n 1 :=
    { coeff := fun _ ↦ 1
      pauli := fun _ ↦ (0, fun _ ↦ true) }
  let vqa : CliffordVQA n n 1 :=
    { initState := allZeroState n
      initState_stabilizer := isStabilizerState_allZeroState n
      circuit := prodCosCircuit n
      observable := obs }
  have hloss : vqa.loss = fun φ ↦
      expectVal (allZeroState n) ((prodCosCircuit n).unitary φ)
        (hermitianPauli (0, fun _ ↦ true)) := by
    ext φ
    rw [vqa.loss_eq_sum_termLoss, Fin.sum_univ_one, vqa.termLoss_eq_mul, vqa.unweightedTermLoss_eq]
    simp [vqa, obs]
  have happ := app_null_example (by omega : 1 ≤ n)
  refine ⟨vqa, ?_, ?_, ?_, ?_⟩
  · rw [hloss]; exact happ.2.1
  · rw [hloss]; exact happ.2.2.1
  · intro a
    rw [hloss, happ.2.1, sub_zero]
    rcases vqa.unweightedTermLoss_clifford_values 0 a with h0 | h1 | hm1
    · left; simpa [CliffordVQA.unweightedTermLoss_eq, vqa, obs] using h0
    · right
      have h1' : expectVal (allZeroState n) ((prodCosCircuit n).unitary (cliffordPoint a))
          (hermitianPauli (0, fun _ ↦ true)) = 1 := by
        simpa [CliffordVQA.unweightedTermLoss_eq, vqa, obs] using h1
      dsimp only
      rw [h1']; norm_num
    · right
      have hm1' : expectVal (allZeroState n) ((prodCosCircuit n).unitary (cliffordPoint a))
          (hermitianPauli (0, fun _ ↦ true)) = -1 := by
        simpa [CliffordVQA.unweightedTermLoss_eq, vqa, obs] using hm1
      dsimp only
      rw [hm1']; norm_num
  · rw [hloss, singlePauli_clifford_nonzero_prob_eq_variance _ (isStabilizerState_allZeroState n)]
    exact happ.2.2.1

/-- **Joint Non-Vacuity Witness for Theorem 2 (`thm_minima_uniform` & `thm_minima_clifford`):**
for every `n ≥ 2`, there exists a non-degenerate `2n`-qubit, `2n`-parameter, `2`-term `CliffordVQA`
with `n` fixed and `n` free parameters and Clifford assignment `a_θ` simultaneously satisfying all
hypotheses of `thm_minima_uniform` and `thm_minima_clifford` with `v = 2^{-n} > 0`, yielding the
explicit uniform and Clifford approximate local minimum probability bounds. -/
theorem thm_minima_nonvacuity_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (vqa : CliffordVQA (2 * n) (2 * n) 2)
      (free : Finset (Fin (2 * n)))
      (a_θ : {k : Fin (2 * n) // k ∉ free} → Fin 4),
      free.card = n ∧
      (∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
        vqa.termLoss 0 (mergeSplit free (cliffordPoint a_θ) φ) = -|vqa.observable.coeff 0|) ∧
      (∀ θ' : {k : Fin (2 * n) // k ∉ free} → ℝ, ShiftedWithinTwo free (cliffordPoint a_θ) θ' →
        ∫ φ, vqa.remainderLoss 0 (mergeSplit free θ' φ) ^ 2
          ∂uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free} = (2 : ℝ)⁻¹ ^ n) ∧
      (∀ a' : {k : Fin (2 * n) // k ∉ free} → Fin 4, CliffordShiftedWithinTwo free a_θ a' →
        ∑ j ∈ Finset.univ.erase (0 : Fin 2),
          ∫ φ, vqa.unweightedTermLoss j (mergeSplit free (cliffordPoint a') φ) ^ 2
            ∂uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free} = (2 : ℝ)⁻¹ ^ n) ∧
      1 - (2 * (2 * n : ℝ) + 4 * (2 * n : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ n ≤
        cliffordProb (fun b : {k : Fin (2 * n) // k ∈ free} → Fin 4 ↦
          IsApproxLocalMin vqa.loss 0
            (mergeSplit free (cliffordPoint a_θ) (cliffordPoint b))) := by
  have h2n : 0 < 2 * n := by omega
  let q0 : Fin (2 * n) := ⟨0, h2n⟩
  let b1 : Fin (2 * n) → Bool := fun k ↦ decide (k.1 < n)
  let b2 : Fin (2 * n) → Bool := fun k ↦ decide (n ≤ k.1)
  let obs : PauliObservable (2 * n) 2 :=
    { coeff := ![1, 1]
      pauli := ![(0, b1), (0, b2)] }
  let vqa : CliffordVQA (2 * n) (2 * n) 2 :=
    { initState := allZeroState (2 * n)
      initState_stabilizer := isStabilizerState_allZeroState (2 * n)
      circuit := prodCosCircuit (2 * n)
      observable := obs }
  let free : Finset (Fin (2 * n)) := Finset.univ.filter fun k : Fin (2 * n) ↦ n ≤ k.1
  let a_θ : {k : Fin (2 * n) // k ∉ free} → Fin 4 := fun k ↦ if k.1.1 = 0 then 2 else 0
  have hfree_card : free.card = n := by
    have hbij : free.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨k.1 - n, by
          have : n ≤ k.1 := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 : n ≤ k₁.1 := (Finset.mem_filter.mp hk₁).2
          have h2 : n ≤ k₂.1 := (Finset.mem_filter.mp hk₂).2
          have hv : k₁.1 - n = k₂.1 - n := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨j.1 + n, by omega⟩, by simp [free], Fin.ext (by simp)⟩)
    simpa using hbij
  have hterm0 : ∀ ψ : Fin (2 * n) → ℝ,
      vqa.termLoss 0 ψ = ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ j.1 < n),
        Real.cos (ψ j) := fun ψ ↦ by
    rw [vqa.termLoss_eq_mul, vqa.unweightedTermLoss_eq]
    change 1 * expectVal (allZeroState (2 * n)) ((prodCosCircuit (2 * n)).unitary ψ)
      (hermitianPauli (0, b1)) = _
    rw [one_mul, prodCos_expectVal_Z]
    rfl
  have hterm1 : ∀ ψ : Fin (2 * n) → ℝ,
      vqa.unweightedTermLoss 1 ψ = ∏ j ∈ free, Real.cos (ψ j) := fun ψ ↦ by
    rw [vqa.unweightedTermLoss_eq]
    change expectVal (allZeroState (2 * n)) ((prodCosCircuit (2 * n)).unitary ψ)
      (hermitianPauli (0, b2)) = _
    rw [prodCos_expectVal_Z]
    rfl
  have hmin0 : ∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
      vqa.termLoss 0 (mergeSplit free (cliffordPoint a_θ) φ) = -|vqa.observable.coeff 0| := by
    intro φ
    rw [hterm0]
    have hq0_mem : q0 ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ j.1 < n) := by
      simp [q0]; omega
    rw [← Finset.mul_prod_erase _ _ hq0_mem]
    have hq0_not : q0 ∉ free := by simp [free, q0]; omega
    have hq0_val : Real.cos (mergeSplit free (cliffordPoint a_θ) φ q0) = -1 := by
      rw [mergeSplit_of_notMem free _ _ hq0_not, cliffordPoint_apply]
      simp [a_θ, q0]
    have hrest : ∏ j ∈ (Finset.univ.filter (fun j : Fin (2 * n) ↦ j.1 < n)).erase q0,
        Real.cos (mergeSplit free (cliffordPoint a_θ) φ j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : j ≠ q0 := (Finset.mem_erase.mp hj).1
      have hjlt : j.1 < n := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hjnot : j ∉ free := by simp [free]; omega
      have hj0 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
      rw [mergeSplit_of_notMem free _ _ hjnot, cliffordPoint_apply]
      simp [a_θ, hj0]
    rw [hq0_val, hrest, mul_one]
    change (-1 : ℝ) = -|(1 : ℝ)|
    norm_num
  have hmom : ∀ θ' : {k : Fin (2 * n) // k ∉ free} → ℝ,
      ∫ φ, vqa.unweightedTermLoss 1 (mergeSplit free θ' φ) ^ 2
        ∂uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free} = (2 : ℝ)⁻¹ ^ n := fun θ' ↦ by
    have hnon : Nonempty {k : Fin (2 * n) // k ∈ free} := ⟨⟨⟨n, by omega⟩, by simp [free]⟩⟩
    have hG := prod_cos_var_half_pow hnon
    have hfun : ∀ φ : {k : Fin (2 * n) // k ∈ free} → ℝ,
        vqa.unweightedTermLoss 1 (mergeSplit free θ' φ) = ∏ j, Real.cos (φ j) := fun φ ↦ by
      rw [hterm1, ← Finset.prod_coe_sort free (fun j ↦ Real.cos (mergeSplit free θ' φ j))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mergeSplit_of_mem free _ _ j.2]
    have hdeg := (vqa.unweightedTermLoss_isTrigPolyDegOne 1).restrictFree free θ'
    have hvar := variance_eq_sub
      (μ := uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free})
      (hdeg.toDegTwo.memLp_two _)
    have hfun_eq : (fun φ : {k : Fin (2 * n) // k ∈ free} → ℝ ↦
        vqa.unweightedTermLoss 1 (mergeSplit free θ' φ)) = fun φ ↦ ∏ j, Real.cos (φ j) :=
      funext hfun
    simp_rw [hfun]
    rw [hfun_eq, hG.1, zero_pow two_ne_zero, sub_zero] at hvar
    simpa only [Pi.pow_apply, Fintype.card_coe, hfree_card] using hvar.symm.trans hG.2
  have hrem_eq : ∀ θ' : {k : Fin (2 * n) // k ∉ free} → ℝ,
      ∫ φ, vqa.remainderLoss 0 (mergeSplit free θ' φ) ^ 2
        ∂uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free} = (2 : ℝ)⁻¹ ^ n := fun θ' ↦ by
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have hfun : ∀ φ, vqa.remainderLoss 0 (mergeSplit free θ' φ) =
        vqa.unweightedTermLoss 1 (mergeSplit free θ' φ) := fun φ ↦ by
      rw [vqa.remainderLoss_eq_sum, herase, Finset.sum_singleton, vqa.termLoss_eq_mul]
      change (1 : ℝ) * _ = _
      rw [one_mul]
    simp_rw [hfun]
    exact hmom θ'
  have hclif_eq : ∀ a' : {k : Fin (2 * n) // k ∉ free} → Fin 4,
      ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ∫ φ, vqa.unweightedTermLoss j (mergeSplit free (cliffordPoint a') φ) ^ 2
          ∂uniformAnglePiMeasure {k : Fin (2 * n) // k ∈ free} = (2 : ℝ)⁻¹ ^ n := fun a' ↦ by
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    exact hmom (cliffordPoint a')
  refine ⟨vqa, free, a_θ, hfree_card, hmin0, fun θ' _ ↦ hrem_eq θ', fun a' _ ↦ hclif_eq a', ?_⟩
  have hbound := thm_minima_clifford vqa 0 free a_θ hmin0 (fun a' _ ↦ le_of_eq (hclif_eq a'))
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound

end Papers.arxiv_2405_05332
