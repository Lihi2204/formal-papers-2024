module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List
public import Papers.arxiv_2402_13324.CombinatorsRep
public import Papers.arxiv_2402_13324.Concentration
public import Papers.arxiv_2402_13324.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2402_13324.Combinators

/-!
# Helpers and BS23 Candidate PD-OWF Construction (Theorem `thm:OWF`)

Supporting definitions and lemmas for the Barhoush–Salvail (2023) short-PRS to PD-OWF reduction
(**Theorem `thm:OWF`**, `main.tex:319-322`):

## Main definitions

* `classicalZeroStepQPT`: zero-step classical `QPTAlgorithm` wrapper.
* `bs23Dim`, `bs23Len`, `bs23Idx`, `bs23ExtractBits`, `bs23MkQuery`, `bs23OWF`: the candidate
  PD-OWF `F : {0,1}^{ℓ(λ)} → {0,1}^{ℓ(λ)}` with `ℓ(λ) = 2^{⌊n(λ)/6⌋}`.

## Main results

* `sum_tensorPow_count_eq_bernWeight`, `tensorPow_coord_hoeffding_le`: product-measure Bernoulli
  marginalization and two-sided Hoeffding tail for computational-basis sampling.
* `evalOWF_bs23OWF`, `bs23OWF_output_length`, `bs23_poly_params`: exact PMF semantics, output
  length, and polynomial parameter schedules for `bs23OWF`.
-/

open Cslib Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM MeasureTheory
open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2402_13324

/-! ### Encoding, classical zero-step, and probability helpers -/

/-- Decoder for `encPair encBits encBits`. -/
def decBitsPairS : Decoder (encPair encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Decoder for `encPair encUnary encBits`. -/
def decLamXS : Decoder (encPair encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

theorem fst_le_length_encLamXS (lam : ℕ) (x : List Bool) :
    lam ≤ (encPair encUnary encBits (lam, x)).length := by
  rw [length_encPair]
  dsimp only
  have h1 : (encUnary lam).length = lam := List.length_replicate
  omega

/-- Purely classical zero-step `QPTAlgorithm` computing `f : List Bool → List Bool`. -/
def classicalZeroStepQPT (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) : QPTAlgorithm where
  qWidth := fun _ => 0
  width := fun _ => 0
  steps := fun _ => 0
  stepOp := fun _ => .noop
  finish := fun p => f p.1
  computableInPolyTime_qWidth := by fun_prop
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_steps := by fun_prop
  computableInPolyTime_stepOp := by
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.const (encIn := encPair encBits encBits) (encOut := encQOp) QOp.noop)
  computableInPolyTime_finish := hf.comp (ComputableInPolyTime.fst _ _)
  qWidth_le_width := fun _ => le_rfl

theorem classicalAcceptProb_classicalZeroStepQPT (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (O : QuantumOracle) (x : List Bool) :
    (classicalZeroStepQPT f hf).classicalAcceptProb O x =
      if (f x).headD false then 1 else 0 := by
  rw [QPTAlgorithm.classicalAcceptProb_eq, QPTAlgorithm.acceptProb_eq_sum]
  change (∑ h : Fin 0 → Bool,
      if (f x).headD false = true then
        ‖(classicalZeroStepQPT f hf).evalBranch O x (ket fun _ => false) 0 h‖ ^ 2
      else 0) = _
  simp only [QPTAlgorithm.evalBranch_zero, initState_ket_false, norm_ket, one_pow]
  rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
  · intro h _ hne
    exact (hne (funext fun i => Fin.elim0 i)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Truncating `R` i.i.d. draws to the first `M ≤ R` draws preserves the pushforward PMF. -/
theorem iidListPMF_map_take {α : Type*} (p : PMF α) (f : List α → List Bool) :
    ∀ {M R : ℕ}, M ≤ R →
      (iidListPMF p R).map (fun outs => f (outs.take M)) = (iidListPMF p M).map f
  | M, R, hMR => by
    induction R with
    | zero =>
      have hM0 : M = 0 := Nat.le_zero.mp hMR
      subst hM0
      ext y
      have hrew : ∀ g : List α → List Bool,
          ((iidListPMF p 0).map g) y =
            ∑' outs, iidListPMF p 0 outs * (if y = g outs then 1 else 0) := fun g => by
        rw [PMF.map_apply]
        refine tsum_congr fun outs => by split_ifs <;> simp
      rw [hrew, hrew, tsum_iidListPMF_mul, tsum_iidListPMF_mul]
      simp
    | succ R ih =>
      by_cases hle : M ≤ R
      · ext y
        rw [← ih hle]
        have hrew : ∀ (q : PMF (List α)),
            (q.map (fun outs => f (outs.take M))) y =
              ∑' outs, q outs * (if y = f (outs.take M) then 1 else 0) := fun q => by
          rw [PMF.map_apply]
          refine tsum_congr fun outs => by split_ifs <;> simp
        rw [hrew, hrew, tsum_iidListPMF_mul p (fun outs => if y = f (outs.take M) then 1 else 0)
          (R + 1)]
        refine tsum_congr fun outs => ?_
        by_cases hsupp : outs ∈ (iidListPMF p R).support
        · have hlen : outs.length = R := length_of_mem_support_iidListPMF p hsupp
          have htake : ∀ z : α, (outs ++ [z]).take M = outs.take M := fun z =>
            List.take_append_of_le_length (by omega)
          simp_rw [htake, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
        · have h0 : iidListPMF p R outs = 0 := by
            rwa [PMF.mem_support_iff, not_not] at hsupp
          simp [h0]
      · have hEq : M = R + 1 := by omega
        subst hEq
        ext y
        simp only [PMF.map_apply]
        refine tsum_congr fun outs => ?_
        by_cases hsupp : outs ∈ (iidListPMF p (R + 1)).support
        · have hlen := length_of_mem_support_iidListPMF p hsupp
          rw [← hlen, List.take_length]
        · have h0 : iidListPMF p (R + 1) outs = 0 := by
            rwa [PMF.mem_support_iff, not_not] at hsupp
          simp [h0]

/-- Product-distribution marginalization: counting occurrences of a single basis vector `w` among
`M` i.i.d. computational-basis samples from a unit state `ν` follows `Bernoulli(‖ν_w‖²)`. -/
theorem sum_tensorPow_count_eq_bernWeight {n M : ℕ} {ν : Qubits n} (hν : ‖ν‖ = 1)
    (w : Fin n → Bool) (P : ℕ → Prop) [DecidablePred P] :
    (∑ zs : Fin M → Fin n → Bool,
        if P (Finset.univ.filter fun r : Fin M => zs r = w).card then
          ∏ r : Fin M, ‖ν.ofLp (zs r)‖ ^ 2
        else 0) =
      ∑ v : Fin M → Bool,
        if P (countTrue v) then bernWeight (‖ν.ofLp w‖ ^ 2) v else 0 := by
  let ind : (Fin M → Fin n → Bool) → (Fin M → Bool) := fun zs r => decide (zs r = w)
  have hcount : ∀ zs : Fin M → Fin n → Bool,
      (Finset.univ.filter fun r : Fin M => zs r = w).card = countTrue (ind zs) := fun zs => by
    rw [countTrue_eq]
    congr 1
  simp_rw [hcount]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ind) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hpull : (∑ zs ∈ Finset.univ.filter (fun zs => ind zs = v),
        if P (countTrue (ind zs)) then ∏ r : Fin M, ‖ν.ofLp (zs r)‖ ^ 2 else 0) =
      if P (countTrue v) then
        ∑ zs ∈ Finset.univ.filter (fun zs => ind zs = v), ∏ r : Fin M, ‖ν.ofLp (zs r)‖ ^ 2
      else 0 := by
    by_cases hP : P (countTrue v)
    · rw [ite_eq_left hP]
      refine Finset.sum_congr rfl fun zs hzs => ?_
      have hv : ind zs = v := (Finset.mem_filter.mp hzs).2
      rw [hv, ite_eq_left hP]
    · rw [ite_eq_right hP]
      refine Finset.sum_eq_zero fun zs hzs => ?_
      have hv : ind zs = v := (Finset.mem_filter.mp hzs).2
      rw [hv, ite_eq_right hP]
  rw [hpull]
  split_ifs with hP
  · have hfilt : (∑ zs ∈ Finset.univ.filter (fun zs => ind zs = v),
          ∏ r : Fin M, ‖ν.ofLp (zs r)‖ ^ 2) =
        ∑ zs : Fin M → Fin n → Bool,
          ∏ r : Fin M, (if decide (zs r = w) = v r then ‖ν.ofLp (zs r)‖ ^ 2 else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun zs _ => ?_
      by_cases hv : ind zs = v
      · rw [ite_eq_left hv]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hr : decide (zs r = w) = v r := congrFun hv r
        rw [ite_eq_left hr]
      · rw [ite_eq_right hv]
        have hex : ∃ r : Fin M, decide (zs r = w) ≠ v r := by
          by_contra h
          push Not at h
          exact hv (funext h)
        rcases hex with ⟨r₀, hr₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
    rw [hfilt, ← Fintype.prod_sum (fun (r : Fin M) (z : Fin n → Bool) =>
      if decide (z = w) = v r then ‖ν.ofLp z‖ ^ 2 else 0)]
    rw [bernWeight_eq]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases hv : v r
    · have hsum_all : ∑ z : Fin n → Bool, ‖ν.ofLp z‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hν, one_pow]
      have hsplit := Finset.add_sum_erase Finset.univ (fun z : Fin n → Bool => ‖ν.ofLp z‖ ^ 2)
        (Finset.mem_univ w)
      have hsum_ne : (∑ z : Fin n → Bool,
            if decide (z = w) = false then ‖ν.ofLp z‖ ^ 2 else 0) =
          ∑ z ∈ Finset.univ.erase w, ‖ν.ofLp z‖ ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext z
        simp
      rw [hsum_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · rw [Finset.sum_eq_single w]
      · simp
      · intro z _ hzw; simp [hzw]
      · simp
  · rfl

theorem listRows_blockSplitEquiv_symm {t n : ℕ} (zs : Fin t → Fin n → Bool) :
    Cslib.BitString.listRows t n (List.ofFn ((blockSplitEquiv t n).symm zs)) =
      List.ofFn fun r : Fin t => List.ofFn (zs r) := by
  rw [Cslib.BitString.listRows_ofFn]
  congr 1
  funext r
  congr 1
  funext j
  rw [Cslib.BitString.block_apply]
  have h1 := congrFun (congrFun ((blockSplitEquiv t n).apply_symm_apply zs) r) j
  rwa [blockSplitEquiv_apply, blockSplit_apply] at h1

theorem listCount_ofFn_ofFn {M n : ℕ} (zs : Fin M → Fin n → Bool) (w : Fin n → Bool) :
    (List.ofFn fun r : Fin M => List.ofFn (zs r)).count (List.ofFn w) =
      (Finset.univ.filter fun r : Fin M => zs r = w).card := by
  rw [List.count_eq_countP, List.countP_ofFn]
  congr 1
  ext r
  simp [List.ofFn_inj]

theorem sum_all_tensor_norm_sq {n M : ℕ} {ν : Qubits n} (hν : ‖ν‖ = 1) :
    ∑ zs : Fin M → Fin n → Bool, ∏ r : Fin M, ‖ν.ofLp (zs r)‖ ^ 2 = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin M) (z : Fin n → Bool) => ‖ν.ofLp z‖ ^ 2)]
  have h1 : ∑ z : Fin n → Bool, ‖ν.ofLp z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hν, one_pow]
  simp [h1]

theorem coord_norm_sq_le_one {n : ℕ} {ν : Qubits n} (hν : ‖ν‖ = 1) (z : Fin n → Bool) :
    ‖ν.ofLp z‖ ^ 2 ≤ 1 := by
  have h1 : ‖ν.ofLp z‖ ^ 2 ≤ ∑ w : Fin n → Bool, ‖ν.ofLp w‖ ^ 2 :=
    Finset.single_le_sum (f := fun w => ‖ν.ofLp w‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  rwa [← EuclideanSpace.norm_sq_eq, hν, one_pow] at h1

/-- Two-sided Hoeffding tail for the empirical frequency of a basis outcome `w` among `M` i.i.d.
computational-basis samples from a unit state `ν`. -/
theorem tensorPow_coord_hoeffding_le {n M : ℕ} {ν : Qubits n} (hν : ‖ν‖ = 1)
    (w : Fin n → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ zs : Fin M → Fin n → Bool,
      if ((M : ℝ) * (‖ν.ofLp w‖ ^ 2 + δ) ≤
            ((Finset.univ.filter fun r : Fin M => zs r = w).card : ℝ)) ∨
          (((Finset.univ.filter fun r : Fin M => zs r = w).card : ℝ) ≤
            (M : ℝ) * (‖ν.ofLp w‖ ^ 2 - δ)) then
        ∏ r : Fin M, ‖ν.ofLp (zs r)‖ ^ 2
      else 0) ≤
      2 * Real.exp (-2 * (M : ℝ) * δ ^ 2) := by
  let p := ‖ν.ofLp w‖ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := coord_norm_sq_le_one hν w
  rw [sum_tensorPow_count_eq_bernWeight hν w
    (P := fun cnt => (M : ℝ) * (p + δ) ≤ (cnt : ℝ) ∨ (cnt : ℝ) ≤ (M : ℝ) * (p - δ)),
    ← Finset.sum_filter]
  let S₁ : Finset (Fin M → Bool) :=
    Finset.univ.filter fun v : Fin M → Bool => (M : ℝ) * (p + δ) ≤ (countTrue v : ℝ)
  let S₂ : Finset (Fin M → Bool) :=
    Finset.univ.filter fun v : Fin M → Bool => (countTrue v : ℝ) ≤ (M : ℝ) * (p - δ)
  have hunion : (Finset.univ.filter fun v : Fin M → Bool =>
        (M : ℝ) * (p + δ) ≤ (countTrue v : ℝ) ∨ (countTrue v : ℝ) ≤ (M : ℝ) * (p - δ)) ⊆
      S₁ ∪ S₂ := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂] at hv ⊢
    exact hv
  have hsum_un : ∑ v ∈ S₁ ∪ S₂, bernWeight p v ≤
      (∑ v ∈ S₁, bernWeight p v) + ∑ v ∈ S₂, bernWeight p v := by
    have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := bernWeight p)
    have hnn : 0 ≤ ∑ v ∈ S₁ ∩ S₂, bernWeight p v :=
      Finset.sum_nonneg fun v _ => bernWeight_nonneg hp0 hp1 v
    linarith
  calc ∑ v ∈ Finset.univ.filter (fun v : Fin M → Bool =>
            (M : ℝ) * (p + δ) ≤ (countTrue v : ℝ) ∨ (countTrue v : ℝ) ≤ (M : ℝ) * (p - δ)),
          bernWeight p v
      ≤ ∑ v ∈ S₁ ∪ S₂, bernWeight p v :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => bernWeight_nonneg hp0 hp1 _
    _ ≤ (∑ v ∈ S₁, bernWeight p v) + ∑ v ∈ S₂, bernWeight p v := hsum_un
    _ ≤ Real.exp (-2 * (M : ℝ) * δ ^ 2) + Real.exp (-2 * (M : ℝ) * δ ^ 2) :=
        add_le_add (bernoulli_upper_tail_le hp0 hp1 hδ) (bernoulli_lower_tail_le hp0 hp1 hδ)
    _ = 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2) := by ring

/-! ### Elementary `Negligible` decay lemmas -/

theorem negligible_two_pow_mul_exp_neg_two :
    Negligible (fun lam : ℕ => Real.toNNReal ((2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ)))) := by
  rw [negligible_iff]
  intro k δ hδ
  have hlo := (Real.isLittleO_pow_exp_atTop (n := k)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hten : Filter.Tendsto (fun lam : ℕ => ((lam : ℝ) ^ k) / Real.exp (lam : ℝ))
      Filter.atTop (nhds 0) := hlo.tendsto_div_nhds_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hten.eventually (gt_mem_nhds (show (0 : ℝ) < δ from hδ)))
  refine ⟨N, fun lam hlam => ?_⟩
  have hstep : (2 : ℝ) * Real.exp (-2) ≤ Real.exp (-1) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add, ← mul_assoc]
    have hmul : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      calc (2 : ℝ) * (Real.exp 1)⁻¹ ≤ Real.exp 1 * (Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hpos.le)
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    calc (2 : ℝ) * Real.exp (-1) * Real.exp (-1)
        ≤ 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = Real.exp (-1) := one_mul _
  have hpow : (2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ)) ≤ (Real.exp (lam : ℝ))⁻¹ := by
    have hlhs : (2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ)) = ((2 : ℝ) * Real.exp (-2)) ^ lam := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hrhs : (Real.exp (lam : ℝ))⁻¹ = (Real.exp (-1)) ^ lam := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hlhs, hrhs]
    exact pow_le_pow_left₀ (by positivity) hstep lam
  have hreal : ((lam ^ k * Real.toNNReal ((2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ))) : ℝ≥0) : ℝ) <
      (δ : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    calc (lam : ℝ) ^ k * ((2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ)))
        ≤ (lam : ℝ) ^ k * (Real.exp (lam : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((lam : ℝ) ^ k) / Real.exp (lam : ℝ) := by rw [div_eq_mul_inv]
      _ < (δ : ℝ) := hN lam hlam
  exact_mod_cast hreal

theorem negligible_const_mul_inv_two_pow (C : ℝ) (hC : 0 ≤ C) :
    Negligible (fun lam : ℕ => Real.toNNReal (C * ((1 / 2 : ℝ) ^ lam))) := by
  have hbase : Negligible (fun lam : ℕ => Real.toNNReal ((1 / 2 : ℝ) ^ lam)) := by
    rw [negligible_iff]
    intro k δ hδ
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hten := (Real.isLittleO_pow_exp_atTop (n := k)).comp_tendsto
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlog_pos)
    have hdiv : Filter.Tendsto
        (fun lam : ℕ => ((Real.log 2 * (lam : ℝ)) ^ k) / Real.exp (Real.log 2 * (lam : ℝ)))
        Filter.atTop (nhds 0) := hten.tendsto_div_nhds_zero
    have hscale : Filter.Tendsto
        (fun lam : ℕ => ((Real.log 2) ^ k)⁻¹ *
          (((Real.log 2 * (lam : ℝ)) ^ k) / Real.exp (Real.log 2 * (lam : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using hdiv.const_mul (((Real.log 2) ^ k)⁻¹)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hscale.eventually (gt_mem_nhds (show (0 : ℝ) < δ from hδ)))
    refine ⟨N, fun lam hlam => ?_⟩
    have h2pow : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have heq : (lam : ℝ) ^ k * (1 / 2 : ℝ) ^ lam =
        ((Real.log 2) ^ k)⁻¹ *
          (((Real.log 2 * (lam : ℝ)) ^ k) / Real.exp (Real.log 2 * (lam : ℝ))) := by
      rw [h2pow, mul_pow, one_div, inv_pow]
      field_simp [hlog_pos.ne']
    have hreal : ((lam ^ k * Real.toNNReal ((1 / 2 : ℝ) ^ lam) : ℝ≥0) : ℝ) < (δ : ℝ) := by
      push_cast
      rw [Real.coe_toNNReal _ (by positivity), heq]
      exact hN lam hlam
    exact_mod_cast hreal
  have hCnn : Negligible
      (fun lam : ℕ => (Real.toNNReal C) * Real.toNNReal ((1 / 2 : ℝ) ^ lam)) := by
    have hpoly : PolynomiallyBounded (fun _ : ℕ => Nat.ceil C + 1) :=
      polynomiallyBounded_iff_le.mpr ⟨Nat.ceil C + 1, 0, fun _ => by simp⟩
    refine negligible_of_le (hbase.polynomiallyBounded_mul hpoly) fun lam => ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    have hle : C ≤ (Nat.ceil C + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil C]
    have hcoe : (Real.toNNReal C : ℝ) ≤ (Nat.ceil C + 1 : ℕ) := by
      rwa [Real.coe_toNNReal _ hC]
    exact_mod_cast hcoe
  refine hCnn.congr' (Filter.Eventually.of_forall fun lam => ?_)
  exact (Real.toNNReal_mul hC).symm

theorem negligible_poly_mul_exp_neg_two {f : ℕ → ℕ} {C K : ℕ}
    (hf : ∀ lam, f lam ≤ C * (lam + 1) ^ K) :
    Negligible (fun lam : ℕ =>
      Real.toNNReal (2 * (f lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)))) := by
  have h1 : Negligible (fun lam : ℕ => Real.toNNReal (Real.exp (-2 * (lam : ℝ)))) := by
    refine negligible_of_le negligible_two_pow_mul_exp_neg_two fun lam => ?_
    apply Real.toNNReal_le_toNNReal
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ lam := one_le_pow₀ (by norm_num)
    nlinarith [Real.exp_pos (-2 * (lam : ℝ))]
  have hf2 : PolynomiallyBounded (fun lam => 2 * f lam) :=
    polynomiallyBounded_iff_le.mpr ⟨2 * C, K, fun lam => by have := hf lam; nlinarith⟩
  refine negligible_of_le (h1.polynomiallyBounded_mul hf2) fun lam => ?_
  have hreal : (Real.toNNReal (2 * (f lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ))) : ℝ) ≤
      (((2 * f lam : ℕ) : ℝ≥0) * Real.toNNReal (Real.exp (-2 * (lam : ℝ))) : ℝ≥0) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    have hexp : Real.exp (-2 * (lam + 1 : ℝ)) ≤ Real.exp (-2 * (lam : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) (f lam)]
  exact_mod_cast hreal

/-! ### BS23 dimension schedules, bit extractor, and candidate PD-OWF `bs23OWF` -/

/-- Hilbert-space dimension `d(λ) = 2^{n(λ)}` of the short-PRS output space. -/
def bs23Dim (n : ℕ → ℕ) (lam : ℕ) : ℕ := 2 ^ n lam

/-- Input/output bit length `ℓ(λ) = 2^{⌊n(λ)/6⌋}` of the BS23 PD-OWF. -/
def bs23Len (n : ℕ → ℕ) (lam : ℕ) : ℕ := 2 ^ (n lam / 6)

theorem bs23Dim_eq (n : ℕ → ℕ) (lam : ℕ) : bs23Dim n lam = 2 ^ n lam := by rfl

theorem bs23Len_eq (n : ℕ → ℕ) (lam : ℕ) : bs23Len n lam = 2 ^ (n lam / 6) := by rfl

theorem one_le_bs23Dim (n : ℕ → ℕ) (lam : ℕ) : 1 ≤ bs23Dim n lam :=
  Nat.one_le_pow _ _ two_pos

theorem one_le_bs23Len (n : ℕ → ℕ) (lam : ℕ) : 1 ≤ bs23Len n lam :=
  Nat.one_le_pow _ _ two_pos

theorem bs23Len_le_bs23Dim (n : ℕ → ℕ) (lam : ℕ) : bs23Len n lam ≤ bs23Dim n lam :=
  Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)

/-- The `j`-th target basis vector of length `n(λ)` in the canonical `enumList` ordering. -/
def bs23Idx (n : ℕ → ℕ) (lam : ℕ) (j : Fin (bs23Len n lam)) : Fin (n lam) → Bool :=
  (Cslib.BitString.equivFin (n lam)).symm
    ⟨j.val, lt_of_lt_of_le j.isLt (bs23Len_le_bs23Dim n lam)⟩

theorem bs23Idx_injective (n : ℕ → ℕ) (lam : ℕ) : Function.Injective (bs23Idx n lam) := by
  intro j₁ j₂ h
  have h1 := (Cslib.BitString.equivFin (n lam)).symm.injective h
  exact Fin.ext (by simpa [Fin.ext_iff] using h1)

theorem take_enumList_eq_bs23Idx (n : ℕ → ℕ) (lam : ℕ) :
    (Cslib.BitString.enumList (n lam)).take (bs23Len n lam) =
      List.ofFn fun j : Fin (bs23Len n lam) => List.ofFn (bs23Idx n lam j) := by
  rw [Cslib.BitString.enumList_eq_ofFn]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    exact Nat.min_eq_left (bs23Len_le_bs23Dim n lam)
  · intro j hj₁ hj₂
    simp only [List.length_ofFn] at hj₂
    simp [bs23Idx]

theorem computableInPolyTime_bs23Enum {n : ℕ → ℕ}
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) :
    ComputableInPolyTime (fun lam => Cslib.BitString.enumList (n lam))
      encUnary (encList encBits) :=
  ComputableInPolyTime.bitsEnumList_of_polyBounded hn_poly hd_pb

theorem computableInPolyTime_bs23Dim {n : ℕ → ℕ}
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) :
    ComputableInPolyTime (bs23Dim n) encUnary encUnary := by
  have he := computableInPolyTime_bs23Enum hn_poly hd_pb
  have hlen : ComputableInPolyTime (fun lam => (Cslib.BitString.enumList (n lam)).length)
      encUnary encUnary := (ComputableInPolyTime.length encBits).comp he
  exact hlen.of_enc_eq fun lam => by simp [bs23Dim, Cslib.BitString.length_enumList]

theorem computableInPolyTime_bs23Len {n : ℕ → ℕ}
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) :
    ComputableInPolyTime (bs23Len n) encUnary encUnary := by
  have hn6 : ComputableInPolyTime (fun lam => n lam / 6) encUnary encUnary :=
    (ComputableInPolyTime.unary_div_const 6).comp hn_poly
  have hℓ_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (fun lam => 2 ^ (n lam / 6)) := by
    obtain ⟨C, K, h⟩ := hd_pb.exists_le
    refine ⟨fun m => C * (m + 1) ^ K, polynomiallyBounded_iff_le.mpr ⟨C, K, fun _ => le_rfl⟩,
      fun lam => (bs23Len_le_bs23Dim n lam).trans (h lam)⟩
  have he := ComputableInPolyTime.bitsEnumList_of_polyBounded hn6 hℓ_pb
  have hlen : ComputableInPolyTime (fun lam => (Cslib.BitString.enumList (n lam / 6)).length)
      encUnary encUnary := (ComputableInPolyTime.length encBits).comp he
  exact hlen.of_enc_eq fun lam => by simp [bs23Len, Cslib.BitString.length_enumList]

/-- Deterministic thresholding map turning `t(λ)` measured basis strings into an `ℓ(λ)`-bit
output by comparing empirical counts against `7 / (10 * d(λ))`. -/
def bs23ExtractBits (n : ℕ → ℕ) (t : Polynomial ℕ) (q : ℕ × List (List Bool)) : List Bool :=
  let lam := q.1
  let samples := q.2.take (t.eval lam)
  let targets := (Cslib.BitString.enumList (n lam)).take (bs23Len n lam)
  targets.map fun w => decide (7 * t.eval lam ≤ 10 * bs23Dim n lam * samples.count w)

theorem length_bs23ExtractBits (n : ℕ → ℕ) (t : Polynomial ℕ) (lam : ℕ)
    (outs : List (List Bool)) :
    (bs23ExtractBits n t (lam, outs)).length = bs23Len n lam := by
  simp only [bs23ExtractBits, List.length_map, List.length_take, Cslib.BitString.length_enumList]
  exact Nat.min_eq_left (bs23Len_le_bs23Dim n lam)

theorem bs23ExtractBits_ofFn (n : ℕ → ℕ) (t : Polynomial ℕ) (lam : ℕ)
    (zs : Fin (t.eval lam) → Fin (n lam) → Bool) :
    bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) =
      List.ofFn fun j : Fin (bs23Len n lam) =>
        decide (7 * t.eval lam ≤
          10 * bs23Dim n lam *
            (Finset.univ.filter fun r : Fin (t.eval lam) => zs r = bs23Idx n lam j).card) := by
  dsimp only [bs23ExtractBits]
  rw [List.take_of_length_le
      (by simp : (List.ofFn fun r : Fin (t.eval lam) => List.ofFn (zs r)).length ≤ t.eval lam),
    take_enumList_eq_bs23Idx, List.map_ofFn]
  congr 1
  funext j
  simp [listCount_ofFn_ofFn]

theorem computableInPolyTime_bs23ExtractBits {n : ℕ → ℕ} (t : Polynomial ℕ)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) :
    ComputableInPolyTime (bs23ExtractBits n t)
      (encPair encUnary (encList encBits)) encBits := by
  have henum := computableInPolyTime_bs23Enum hn_poly hd_pb
  have hd_poly := computableInPolyTime_bs23Dim hn_poly hd_pb
  have hℓ_poly := computableInPolyTime_bs23Len hn_poly hd_pb
  have ht_poly : ComputableInPolyTime t.eval encUnary encUnary := ComputableInPolyTime.unary_eval t
  have hlam : ComputableInPolyTime (fun q : ℕ × List (List Bool) => q.1)
      (encPair encUnary (encList encBits)) encUnary := ComputableInPolyTime.fst _ _
  have houts : ComputableInPolyTime (fun q : ℕ × List (List Bool) => q.2)
      (encPair encUnary (encList encBits)) (encList encBits) := ComputableInPolyTime.snd _ _
  have htarg : ComputableInPolyTime
      (fun q : ℕ × List (List Bool) => (Cslib.BitString.enumList (n q.1)).take (bs23Len n q.1))
      (encPair encUnary (encList encBits)) (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput (henum.comp hlam) (hℓ_poly.comp hlam)
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool =>
        decide (7 * t.eval p.1.1 ≤ 10 * bs23Dim n p.1.1 * (p.1.2.take (t.eval p.1.1)).count p.2))
      (encPair (encPair encUnary (encList encBits)) encBits) encBool := by
    have hp_lam : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1)
        (encPair (encPair encUnary (encList encBits)) encBits) encUnary :=
      hlam.comp (ComputableInPolyTime.fst _ _)
    have hp_outs : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.2)
        (encPair (encPair encUnary (encList encBits)) encBits) (encList encBits) :=
      houts.comp (ComputableInPolyTime.fst _ _)
    have hp_w : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.2)
        (encPair (encPair encUnary (encList encBits)) encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have hp_samp : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => p.1.2.take (t.eval p.1.1))
        (encPair (encPair encUnary (encList encBits)) encBits) (encList encBits) :=
      ComputableInPolyTime.listTakeWithInput hp_outs (ht_poly.comp hp_lam)
    have hp_cnt : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => (p.1.2.take (t.eval p.1.1)).count p.2)
        (encPair (encPair encUnary (encList encBits)) encBits) encUnary :=
      ComputableInPolyTime.countWithInput hp_samp hp_w
    have hp_lhs : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => 7 * t.eval p.1.1)
        (encPair (encPair encUnary (encList encBits)) encBits) encUnary := by
      have h1 := ht_poly.comp hp_lam
      fun_prop
    have hp_rhs : ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool =>
          10 * bs23Dim n p.1.1 * (p.1.2.take (t.eval p.1.1)).count p.2)
        (encPair (encPair encUnary (encList encBits)) encBits) encUnary := by
      have h1 := hd_poly.comp hp_lam
      fun_prop
    exact ComputableInPolyTime.unary_le.comp (hp_lhs.prod hp_rhs)
  exact ComputableInPolyTime.mapToBitsWithInput htarg hbody

/-- Extract the `lam`-bit PRS key prefix from `encPair encUnary encBits (lam, x)`, padding short
inputs with `false` so the query length is always exactly `lam`. -/
def bs23MkQuery (u : List Bool) : List Bool :=
  let p := decLamXS.decode u
  p.2.take p.1 ++ (List.range (p.1 - p.2.length)).map fun _ => false

theorem computableInPolyTime_bs23MkQuery : ComputableInPolyTime bs23MkQuery encBits encBits := by
  have hlam : ComputableInPolyTime (fun u : List Bool => (decLamXS.decode u).1)
      encBits encUnary := by fun_prop
  have hx : ComputableInPolyTime (fun u : List Bool => (decLamXS.decode u).2)
      encBits encBits := by fun_prop
  have htake : ComputableInPolyTime
      (fun u : List Bool => (decLamXS.decode u).2.take (decLamXS.decode u).1)
      encBits encBits := ComputableInPolyTime.bitsTakeWithInput hx hlam
  have hpad : ComputableInPolyTime
      (fun u : List Bool =>
        (List.range ((decLamXS.decode u).1 - (decLamXS.decode u).2.length)).map fun _ => false)
      encBits encBits := by
    have hdiff : ComputableInPolyTime
        (fun u : List Bool => (decLamXS.decode u).1 - (decLamXS.decode u).2.length)
        encBits encUnary := by fun_prop
    have hrng : ComputableInPolyTime
        (fun u : List Bool => List.range ((decLamXS.decode u).1 - (decLamXS.decode u).2.length))
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp hdiff
    exact ComputableInPolyTime.mapToBitsWithInput hrng
      (ComputableInPolyTime.const (encIn := encPair encBits encUnary) (encOut := encBool) false)
  exact ComputableInPolyTime.bitsAppend htake hpad

theorem length_bs23MkQuery (lam : ℕ) (x : List Bool) :
    (bs23MkQuery (encPair encUnary encBits (lam, x))).length = lam := by
  simp only [bs23MkQuery, decLamXS.decode_enc, List.length_append, List.length_take,
    List.length_map, List.length_range]
  omega

theorem bs23MkQuery_of_le_length (lam : ℕ) (x : List Bool) (hle : lam ≤ x.length) :
    bs23MkQuery (encPair encUnary encBits (lam, x)) = x.take lam := by
  have hsub : lam - x.length = 0 := Nat.sub_eq_zero_of_le hle
  simp only [bs23MkQuery, decLamXS.decode_enc, hsub, List.range_zero, List.map_nil,
    List.append_nil]

/-- The Barhoush–Salvail candidate PD-OWF `F` built from a single-sample PRS generator `S`. -/
def bs23OWF (n : ℕ → ℕ) (t : Polynomial ℕ) (S : QPTAlgorithm)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) : QPTAlgorithm :=
  repeatCall S t.eval id bs23MkQuery
    (fun q => bs23ExtractBits n t ((decLamXS.decode q.1).1, q.2))
    (ComputableInPolyTime.unary_eval t)
    ComputableInPolyTime.id'
    computableInPolyTime_bs23MkQuery
    (by
      have h1 : ComputableInPolyTime
          (fun q : List Bool × List (List Bool) => (decLamXS.decode q.1).1)
          (encPair encBits (encList encBits)) encUnary := by fun_prop
      exact (computableInPolyTime_bs23ExtractBits t hn_poly hd_pb).comp
        (h1.prod (ComputableInPolyTime.snd _ _)))

theorem bs23OWF_qWidth (n : ℕ → ℕ) (t : Polynomial ℕ) (S : QPTAlgorithm)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) (m : ℕ) :
    (bs23OWF n t S hn_poly hd_pb).qWidth m = 0 :=
  repeatCall_qWidth _ _ _ _ _ _ _ _ _ m

theorem evalOWF_bs23OWF (n : ℕ → ℕ) (t : Polynomial ℕ) (S : QPTAlgorithm)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n))
    (ht_mono : Monotone t.eval) (O : QuantumOracle) (lam : ℕ) (x : List Bool) :
    evalOWF O (bs23OWF n t S hn_poly hd_pb) lam x =
      (iidListPMF (S.classicalOutputPMF O (bs23MkQuery (encPair encUnary encBits (lam, x))))
        (t.eval lam)).map (fun outs => bs23ExtractBits n t (lam, outs)) := by
  let u := encPair encUnary encBits (lam, x)
  have hlen : (bs23MkQuery u).length ≤ id u.length := by
    simp only [id_eq, u, length_bs23MkQuery]
    exact fst_le_length_encLamXS lam x
  rw [evalOWF_eq, bs23OWF, classicalOutputPMF_repeatCall _ _ _ _ _ _ _ _ _ O u hlen]
  have hpost_u : (fun outs => bs23ExtractBits n t ((decLamXS.decode u).1, outs)) =
      fun outs => bs23ExtractBits n t (lam, outs.take (t.eval lam)) := by
    funext outs
    simp only [u, decLamXS.decode_enc, bs23ExtractBits, List.take_take, min_self]
  rw [hpost_u]
  exact iidListPMF_map_take _ (fun outs => bs23ExtractBits n t (lam, outs))
    (ht_mono (fst_le_length_encLamXS lam x))

theorem bs23OWF_output_length (n : ℕ → ℕ) (t : Polynomial ℕ) (S : QPTAlgorithm)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n))
    (ht_mono : Monotone t.eval) (O : QuantumOracle) (lam : ℕ) (x : List Bool)
    (_hx : x.length = bs23Len n lam) :
    ∀ y ∈ (evalOWF O (bs23OWF n t S hn_poly hd_pb) lam x).support, y.length = bs23Len n lam := by
  intro y hy
  rw [evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨outs, _, rfl⟩
  exact length_bs23ExtractBits n t lam outs

/-- Exact `ENNReal` expectation over `R` i.i.d. draws from a single-sample PRS generator `S`. -/
theorem tsum_iidListPMF_singleSampleGen {n : ℕ → ℕ} {S : QPTAlgorithm} {O : QuantumOracle}
    {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam)}
    (hS : ∀ (lam : ℕ) (k : Fin lam → Bool) (g : List Bool → ENNReal),
      ∑' y, S.classicalOutputPMF O (List.ofFn k) y * g y =
        ∑ z : Fin (n lam) → Bool, ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z))
    (lam : ℕ) (k : Fin lam → Bool) :
    ∀ (R : ℕ) (g : List (List Bool) → ENNReal),
      ∑' outs, iidListPMF (S.classicalOutputPMF O (List.ofFn k)) R outs * g outs =
        ∑ zs : Fin R → Fin (n lam) → Bool,
          ENNReal.ofReal (∏ r : Fin R, ‖(φ lam k).ofLp (zs r)‖ ^ 2) *
            g (List.ofFn fun r : Fin R => List.ofFn (zs r))
  | 0, g => by
    rw [tsum_iidListPMF_mul, Finset.sum_eq_single (fun r : Fin 0 => Fin.elim0 r)]
    · simp
    · intro z _ hz; exact (hz (funext fun r => Fin.elim0 r)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | R + 1, g => by
    rw [tsum_iidListPMF_mul]
    have hinner : ∀ outs : List (List Bool),
        ∑' z, S.classicalOutputPMF O (List.ofFn k) z * g (outs ++ [z]) =
          ∑ w : Fin (n lam) → Bool,
            ENNReal.ofReal (‖(φ lam k).ofLp w‖ ^ 2) * g (outs ++ [List.ofFn w]) := fun outs =>
      hS lam k (fun z => g (outs ++ [z]))
    simp_rw [hinner]
    rw [tsum_iidListPMF_singleSampleGen hS lam k R]
    let e : (Fin R → Fin (n lam) → Bool) × (Fin (n lam) → Bool) ≃
        (Fin (R + 1) → Fin (n lam) → Bool) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Fin (n lam) → Bool) p.1 p.2
        invFun := fun zs => (fun r => zs r.castSucc, zs (Fin.last R))
        left_inv := fun p => by ext r i <;> simp
        right_inv := fun zs => by
          funext r
          refine Fin.lastCases ?_ (fun i => ?_) r <;> simp }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun zs _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprod : ∏ r : Fin (R + 1), ‖(φ lam k).ofLp (e (zs, w) r)‖ ^ 2 =
        (∏ r : Fin R, ‖(φ lam k).ofLp (zs r)‖ ^ 2) * ‖(φ lam k).ofLp w‖ ^ 2 := by
      rw [Fin.prod_univ_castSucc]
      simp [e]
    have hlist : (List.ofFn fun r : Fin (R + 1) => List.ofFn (e (zs, w) r)) =
        (List.ofFn fun r : Fin R => List.ofFn (zs r)) ++ [List.ofFn w] := by
      rw [List.ofFn_succ']
      simp [e, List.concat_eq_append]
    rw [hprod, hlist, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => sq_nonneg _), mul_assoc]

/-! ### Polynomial bounds and asymptotics for `(c log λ)`-short output schedules -/

/-- Extract explicit polynomial bounds and the sample-count polynomial `t` from
`IsLogOutput c n`. -/
theorem bs23_poly_params {c : ℝ} (hc : 12 < c) {n : ℕ → ℕ} (hn_log : IsLogOutput c n) :
    ∃ (Cpow Kdeg : ℕ) (t : Polynomial ℕ),
      1 ≤ Cpow ∧
      (∀ lam, bs23Dim n lam ≤ Cpow * (lam + 1) ^ Kdeg) ∧
      PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n) ∧
      Monotone t.eval ∧
      (∀ lam, 10000 * (lam + 1) * (bs23Dim n lam) ^ 2 * (bs23Len n lam) ^ 4 ≤ t.eval lam) ∧
      (∀ᶠ lam : ℕ in Filter.atTop,
        (lam : ℝ) ^ (c / 6) / 2 ≤ (bs23Len n lam : ℝ) ∧
          (bs23Len n lam : ℝ) ≤ (lam : ℝ) ^ (c / 6)) := by
  rw [isLogOutput_iff] at hn_log
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hn_log
  let Kdeg : ℕ := Nat.ceil c + 1
  let Cpow : ℕ := max 1 (Finset.sup (Finset.range N₀) (fun i => 2 ^ n i))
  have hCpow_pos : 1 ≤ Cpow := le_max_left _ _
  have hd_le_poly : ∀ lam : ℕ, bs23Dim n lam ≤ Cpow * (lam + 1) ^ Kdeg := fun lam => by
    rw [bs23Dim_eq]
    by_cases hlt : lam < N₀
    · have h1 : 2 ^ n lam ≤ Cpow :=
        (Finset.le_sup (f := fun i => 2 ^ n i) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      have hpow1 : 1 ≤ (lam + 1) ^ Kdeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow1)
    · have hge : N₀ ≤ lam := Nat.le_of_not_lt hlt
      have hleR : (2 : ℝ) ^ n lam ≤ (lam : ℝ) ^ c := (hN₀ lam hge).2
      have hlam_le : (lam : ℝ) ^ c ≤ ((lam + 1 : ℕ) : ℝ) ^ Kdeg := by
        have h1 : (lam : ℝ) ≤ (lam + 1 : ℕ) := by push_cast; linarith
        have h2 : (1 : ℝ) ≤ (lam + 1 : ℕ) := by push_cast; linarith
        have hcK : c ≤ (Kdeg : ℝ) := by
          dsimp only [Kdeg]; push_cast; linarith [Nat.le_ceil c]
        calc (lam : ℝ) ^ c
            ≤ ((lam + 1 : ℕ) : ℝ) ^ c :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by linarith)
          _ ≤ ((lam + 1 : ℕ) : ℝ) ^ (Kdeg : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2 hcK
          _ = ((lam + 1 : ℕ) : ℝ) ^ Kdeg := Real.rpow_natCast _ _
      have hnat : 2 ^ n lam ≤ (lam + 1) ^ Kdeg := by exact_mod_cast hleR.trans hlam_le
      calc 2 ^ n lam ≤ 1 * (lam + 1) ^ Kdeg := by omega
        _ ≤ Cpow * (lam + 1) ^ Kdeg := Nat.mul_le_mul_right _ hCpow_pos
  have hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n) :=
    ⟨fun m => Cpow * (m + 1) ^ Kdeg,
      polynomiallyBounded_iff_le.mpr ⟨Cpow, Kdeg, fun _ => le_rfl⟩,
      fun lam => by
        dsimp only
        have h1 : (encUnary lam).length = lam := List.length_replicate
        rw [h1]
        exact hd_le_poly lam⟩
  let t : Polynomial ℕ :=
    Polynomial.C (10000 * Cpow ^ 6) * (Polynomial.X + 1) ^ (6 * Kdeg + 1)
  have ht_eval : ∀ lam : ℕ, t.eval lam = 10000 * Cpow ^ 6 * (lam + 1) ^ (6 * Kdeg + 1) :=
    fun lam => by simp [t]
  have ht_mono : Monotone t.eval := fun a b hab => by
    dsimp only
    rw [ht_eval, ht_eval]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _)
  have ht_ge : ∀ lam : ℕ,
      10000 * (lam + 1) * (bs23Dim n lam) ^ 2 * (bs23Len n lam) ^ 4 ≤ t.eval lam := fun lam => by
    rw [ht_eval]
    have h1 : bs23Dim n lam ≤ Cpow * (lam + 1) ^ Kdeg := hd_le_poly lam
    have h2 : bs23Len n lam ≤ Cpow * (lam + 1) ^ Kdeg := (bs23Len_le_bs23Dim n lam).trans h1
    have hsq : (bs23Dim n lam) ^ 2 ≤ Cpow ^ 2 * (lam + 1) ^ (2 * Kdeg) := by
      calc (bs23Dim n lam) ^ 2 ≤ (Cpow * (lam + 1) ^ Kdeg) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = Cpow ^ 2 * (lam + 1) ^ (2 * Kdeg) := by rw [mul_pow, ← pow_mul]; ring
    have hquad : (bs23Len n lam) ^ 4 ≤ Cpow ^ 4 * (lam + 1) ^ (4 * Kdeg) := by
      calc (bs23Len n lam) ^ 4 ≤ (Cpow * (lam + 1) ^ Kdeg) ^ 4 := Nat.pow_le_pow_left h2 4
        _ = Cpow ^ 4 * (lam + 1) ^ (4 * Kdeg) := by rw [mul_pow, ← pow_mul]; ring
    calc 10000 * (lam + 1) * (bs23Dim n lam) ^ 2 * (bs23Len n lam) ^ 4
        ≤ 10000 * (lam + 1) * (Cpow ^ 2 * (lam + 1) ^ (2 * Kdeg)) *
            (Cpow ^ 4 * (lam + 1) ^ (4 * Kdeg)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hquad
      _ = 10000 * Cpow ^ 6 * (lam + 1) ^ (6 * Kdeg + 1) := by
          have : (lam + 1) ^ (6 * Kdeg + 1) =
              (lam + 1) * (lam + 1) ^ (2 * Kdeg) * (lam + 1) ^ (4 * Kdeg) := by
            rw [mul_assoc, ← pow_add, ← pow_succ']
            congr 1; omega
          rw [this]; ring
  have hℓ_asymp : ∀ᶠ lam : ℕ in Filter.atTop,
      (lam : ℝ) ^ (c / 6) / 2 ≤ (bs23Len n lam : ℝ) ∧
        (bs23Len n lam : ℝ) ≤ (lam : ℝ) ^ (c / 6) := by
    filter_upwards [hn_log, Filter.eventually_ge_atTop 1] with lam hlog h1
    have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast h1
    have hq_le : 6 * (n lam / 6) ≤ n lam := Nat.mul_div_le (n lam) 6
    have hpow_hi : (bs23Len n lam : ℝ) ^ 6 ≤ (2 : ℝ) ^ n lam := by
      rw [bs23Len_eq]
      have : (2 ^ (n lam / 6)) ^ 6 = 2 ^ (6 * (n lam / 6)) := by rw [← pow_mul, mul_comm]
      exact_mod_cast (this.le.trans (Nat.pow_le_pow_right two_pos hq_le))
    have hpow_lo : (2 : ℝ) ^ n lam ≤ 32 * (bs23Len n lam : ℝ) ^ 6 := by
      rw [bs23Len_eq]
      have hle5 : n lam ≤ 6 * (n lam / 6) + 5 := by omega
      have hnat : 2 ^ n lam ≤ 32 * (2 ^ (n lam / 6)) ^ 6 := by
        calc 2 ^ n lam ≤ 2 ^ (6 * (n lam / 6) + 5) := Nat.pow_le_pow_right two_pos hle5
          _ = 32 * (2 ^ (n lam / 6)) ^ 6 := by rw [pow_add, mul_comm 6, pow_mul]; ring
      exact_mod_cast hnat
    constructor
    · have h6 : ((lam : ℝ) ^ (c / 6) / 2) ^ 6 ≤ (bs23Len n lam : ℝ) ^ 6 := by
        rw [div_pow, ← Real.rpow_natCast ((lam : ℝ) ^ (c / 6)), ← Real.rpow_mul hlam_pos.le]
        have hmul : c / 6 * (6 : ℕ) = c := by push_cast; ring
        rw [hmul]
        have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
        rw [h64]
        linarith [hlog.1]
      exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (Nat.cast_nonneg _) h6
    · have h6 : (bs23Len n lam : ℝ) ^ 6 ≤ ((lam : ℝ) ^ (c / 6)) ^ 6 := by
        rw [← Real.rpow_natCast ((lam : ℝ) ^ (c / 6)), ← Real.rpow_mul hlam_pos.le]
        have hmul : c / 6 * (6 : ℕ) = c := by push_cast; ring
        rw [hmul]
        exact hpow_hi.trans hlog.2
      exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (Real.rpow_nonneg hlam_pos.le _) h6
  exact ⟨Cpow, Kdeg, t, hCpow_pos, hd_le_poly, hd_pb, ht_mono, ht_ge, hℓ_asymp⟩

end Papers.arxiv_2402_13324
