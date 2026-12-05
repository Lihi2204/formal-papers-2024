module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18648.Reduction
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit gate lower bounds for `IP` and `Disj` and sharpness witnesses (Section 5.2)

This module formalizes Section 5.2 of `arXiv:2402.18648` ("Linear gate bounds against natural
functions for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May),
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2402_18648.frouting_ip_gate_lower_bound` and `fbb84_ip_gate_lower_bound`:
  repaired **Theorem (`eq:fRgatelowerboundexplicit`, L1149-1156)** with the composed effective
  error `ε'' = δ + (1 - δ) (ε / ε₀) < 1 / 2`, plus measurement-free versions with `ε' = δ < 1 / 2`
  and sharpness witness `frouting_ip_half_fraction_zero_gates` at `δ = 1 / 2`.
* `Papers.arxiv_2402_18648.frouting_disj_uniform_counterexample` and
  `fbb84_disj_uniform_counterexample`: uniform-distribution counterexamples to the Disjointness
  Corollary (L1160-1167) for fixed `δ > 0`.
* `Papers.arxiv_2402_18648.frouting_disj_worst_gate_lower_bound` and
  `fbb84_disj_worst_gate_lower_bound`: sharp repaired worst-case (`δ = 0`) `Ω(√n)` lower bounds
  for `Disj_n`.
* `Papers.arxiv_2402_18648.pvProtocol_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness on `n = 2`, `q = 2` with nontrivial entanglement, gates, and
  measurements.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Section 5.2: Explicit gate lower bounds for `IP` and `Disj` + sharpness witnesses -/

section ExplicitBounds

/-- **Theorem (`eq:fRgatelowerboundexplicit`, Section 5.2, L1149-1156, `f`-routing case, sharp
repair)**: For any operational `f`-routing protocol `P` for `IP_n` that is `ε`-correct on a
`1 - δ` fraction of inputs, letting `ε'' = δ + (1 - δ) * (ε / (√3 / 4)) < 1 / 2`, we have
`max{(1/2) n + 2 log₂(1 - 2 ε''), (1 - 2 ε'')⁴ n - 1/2} ≤ (log₂ q + 1)(2 C_G + C_M)`. -/
theorem frouting_ip_gate_lower_bound {n : ℕ} (P : PVProtocol n) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε_lt : ε < Real.sqrt 3 / 4) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcomb : δ + (1 - δ) * (ε / (Real.sqrt 3 / 4)) < 1 / 2)
    (hcorr : P.IsFRoutingCorrect (ipFunc (n := n)) ε δ) :
    let ε'' := δ + (1 - δ) * (ε / (Real.sqrt 3 / 4))
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * ε'')) ((1 - 2 * ε'') ^ 4 * n - 1 / 2) ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  have hθ : (0 : ℝ) < Real.sqrt 3 / 4 := by positivity
  have hε'0 : 0 ≤ ε / (Real.sqrt 3 / 4) := div_nonneg hε0 hθ.le
  have hε'1 : ε / (Real.sqrt 3 / 4) ≤ 1 := (div_le_one hθ).mpr hε_lt.le
  exact (smpStar_ip_lower_bound n hε'0 hε'1 hδ0 hδ1 hcomb).trans
    (frouting_reduction_to_smpStar P hcorr)

/-- **Theorem (`eq:fRgatelowerboundexplicit`, Section 5.2, L1149-1156, `f`-BB84 case, sharp
repair)**: For any operational `f`-BB84 protocol `P` for `IP_n` that is `ε`-correct on a `1 - δ`
fraction of inputs, letting `ε'' = δ + (1 - δ) * (ε / 0.11) < 1 / 2`, we have
`max{(1/2) n + 2 log₂(1 - 2 ε''), (1 - 2 ε'')⁴ n - 1/2} ≤ (log₂ q + 1)(2 C_G + C_M)`. -/
theorem fbb84_ip_gate_lower_bound {n : ℕ} (P : PVProtocol n) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε_lt : ε < 11 / 100) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcomb : δ + (1 - δ) * (ε / (11 / 100)) < 1 / 2)
    (hcorr : P.IsFBB84Correct (ipFunc (n := n)) ε δ) :
    let ε'' := δ + (1 - δ) * (ε / (11 / 100))
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * ε'')) ((1 - 2 * ε'') ^ 4 * n - 1 / 2) ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  have hθ : (0 : ℝ) < 11 / 100 := by norm_num
  have hε'0 : 0 ≤ ε / (11 / 100) := div_nonneg hε0 hθ.le
  have hε'1 : ε / (11 / 100) ≤ 1 := (div_le_one hθ).mpr hε_lt.le
  exact (smpStar_ip_lower_bound n hε'0 hε'1 hδ0 hδ1 hcomb).trans
    (fbb84_reduction_to_smpStar P hcorr)

/-- Measurement-free (`C_M = 0`) version of `frouting_ip_gate_lower_bound`, yielding the exact
error parameter `ε' = δ < 1 / 2` for every `ε < √3 / 4`. -/
theorem frouting_ip_gate_lower_bound_noMeas {n : ℕ} (P : PVProtocol n) {ε δ : ℝ}
    (hM : P.numMeas = 0) (hε_lt : ε < Real.sqrt 3 / 4) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcorr : P.IsFRoutingCorrect (ipFunc (n := n)) ε δ) :
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * δ)) ((1 - 2 * δ) ^ 4 * n - 1 / 2) ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ)) :=
  (smpStar_ip_lower_bound_zero_err n hδ0 hδ).trans
    (frouting_reduction_to_smpStar_noMeas P hM hε_lt hcorr)

/-- Measurement-free (`C_M = 0`) version of `fbb84_ip_gate_lower_bound`, yielding the exact
error parameter `ε' = δ < 1 / 2` for every `ε < 0.11`. -/
theorem fbb84_ip_gate_lower_bound_noMeas {n : ℕ} (P : PVProtocol n) {ε δ : ℝ}
    (hM : P.numMeas = 0) (hε_lt : ε < 11 / 100) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcorr : P.IsFBB84Correct (ipFunc (n := n)) ε δ) :
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * δ)) ((1 - 2 * δ) ^ 4 * n - 1 / 2) ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ)) :=
  (smpStar_ip_lower_bound_zero_err n hδ0 hδ).trans
    (fbb84_reduction_to_smpStar_noMeas P hM hε_lt hcorr)

/-- Zero-gate, zero-measurement `q = 1` protocol that keeps the input qubit `Q` untouched on
Alice's side `M` (`M = BitString 1`, `M' = BitString 1`). -/
private noncomputable def keepAtAliceProtocol (n : ℕ) : PVProtocol n where
  q := 1
  hq := le_rfl
  M := BitString 1
  M' := BitString 1
  instFintypeM := inferInstance
  instDecidableEqM := inferInstance
  instFintypeM' := inferInstance
  instDecidableEqM' := inferInstance
  routeEquiv := Equiv.refl _
  resource := Matrix.single (fun _ => false, fun _ => false) (fun _ => false, fun _ => false) 1
  resource_isDensity := isDensityMatrix_single _
  gateSetA := standardGate4Set 1
  gateSetB := standardGate4Set 1
  schedA := []
  schedB := []
  aliceCircuit := fun _ => .nil
  bobCircuit := fun _ => .nil

/-- `keepAtAliceProtocol` recovers `|Ψ⁺⟩_{RQ}` with exact `0` purified distance on every input
where the target bit is `false`. -/
private theorem keepAtAliceProtocol_frouting_false (n : ℕ) (x y : BitString n) :
    (keepAtAliceProtocol n).IsFRoutingCorrectOn x y false 0 := by
  let P := keepAtAliceProtocol n
  let e1 : BitString 1 ≃ Bool :=
    { toFun := fun s => s 0
      invFun := fun b _ => b
      left_inv := fun s => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  let 𝒟 : QuantumChannel (BitString 1) Bool :=
    { numKraus := 1
      kraus := fun _ => Matrix.of fun b s => if s 0 = b then 1 else 0
      tracePreserving := by
        ext s₁ s₂
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply,
          conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Fintype.sum_bool]
        by_cases h : s₁ = s₂
        · subst h; cases s₁ 0 <;> simp
        · have hne : s₁ 0 ≠ s₂ 0 := fun h0 => h (by funext i; fin_cases i; exact h0)
          cases h1 : s₁ 0 <;> cases h2 : s₂ 0 <;> simp_all }
  refine ⟨fun _ _ => 𝒟, ?_⟩
  have hprob : P.prob x y () () = 1 := by
    have hsum := P.sum_prob_eq_one x y
    have h1 := sum_opTranscript_nil (q := 1) (f := fun τA => ∑ τB : OpTranscript 1 [],
      P.prob x y τA τB)
    have h2 := sum_opTranscript_nil (q := 1) (f := fun τB => P.prob x y () τB)
    exact h2.symm.trans (h1.symm.trans hsum)
  have hsum_eq :
      ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
        (P.prob x y τ.1 τ.2 : ℂ) •
          (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refCondState τ.1 τ.2)) =
      (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refCondState () ())) := by
    rw [Fintype.sum_prod_type]
    change ∑ τA : OpTranscript 1 [], ∑ τB : OpTranscript 1 [],
      (P.prob x y τA τB : ℂ) •
        (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refCondState τA τB)) = _
    rw [sum_opTranscript_nil, sum_opTranscript_nil, hprob, Complex.ofReal_one, one_smul]
  change purifiedDistance
    (∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
      (P.prob x y τ.1 τ.2 : ℂ) •
        (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refCondState τ.1 τ.2)))
    (pureState bell) ≤ 0
  rw [hsum_eq]
  let ρ0 : Matrix (Bool × (BitString 1 × BitString 1))
      (Bool × (BitString 1 × BitString 1)) ℂ := P.initState
  have href_eq : (P.refCondState () () :
      Matrix (Bool × (BitString 1 × BitString 1)) (Bool × (BitString 1 × BitString 1)) ℂ) = ρ0 := by
    have h1 : P.refUnnormState () () = ρ0 := by
      have hK : ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (transcriptOp P.gateSetA P.schedA () ⊗ₖ transcriptOp P.gateSetB P.schedB ())) = 1 := by
        change ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((1 : Matrix (BitString 1) (BitString 1) ℂ) ⊗ₖ
            (1 : Matrix (BitString 1) (BitString 1) ℂ))) = 1
        rw [one_kronecker_one, one_kronecker_one]
      refine (P.refUnnormState_eq () ()).trans ?_
      rw [hK, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
    have hp1 : P.refProb () () = 1 := by
      refine (P.refProb_eq () ()).trans ?_
      have htr : (P.refUnnormState () ()).trace = 1 := by
        rw [h1]; exact P.isDensityMatrix_initState.trace_eq_one
      rw [htr, Complex.one_re]
    refine (P.refCondState_eq () ()).trans ?_
    simp only [hp1, zero_lt_one, ite_true, inv_one, one_smul]
    exact h1
  have htr3 (r₁ : Bool) (a₁ : BitString 1) (r₂ : Bool) (a₂ : BitString 1) :
      traceOutThird ρ0 (r₁, a₁) (r₂, a₂) = pureState bell (r₁, a₁ 0) (r₂, a₂ 0) := by
    rw [traceOutThird_apply]
    let z0 : BitString 1 := fun _ => false
    have h0 (s : BitString 0) : s = (fun _ => false) := by funext i; exact Fin.elim0 i
    rw [Finset.sum_eq_single z0]
    · refine (P.initState_apply r₁ r₂ a₁ z0 a₂ z0).trans ?_
      dsimp only [P, keepAtAliceProtocol]
      simp [z0, h0]
    · intro b _ hb
      have hne : (fun _ : Fin 0 => false, z0) ≠ (fun _ : Fin 0 => false, b) :=
        fun h => hb (congrArg Prod.snd h).symm
      refine (P.initState_apply r₁ r₂ a₁ b a₂ b).trans ?_
      dsimp only [P, keepAtAliceProtocol]
      simp [z0, h0, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hout : (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird ρ0) = pureState bell := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    rw [QuantumChannel.idTensor_apply, Matrix.sum_apply, Finset.univ_unique, Finset.sum_singleton]
    dsimp only [𝒟]
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    let f1 : BitString 1 := fun _ => q₁
    let f2 : BitString 1 := fun _ => q₂
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single f2]
      · rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single f1]
          · simp only [ite_true, one_mul, mul_one, star_one, f1, f2]
            exact htr3 r₁ (fun _ => q₁) r₂ (fun _ => q₂)
          · intro s _ hs
            have hne : s 0 ≠ q₁ := fun h0 => hs (by funext i; fin_cases i; exact h0)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs
        have hne : s 0 ≠ q₂ := fun h0 => hs (by funext i; fin_cases i; exact h0)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  change purifiedDistance
    ((QuantumChannel.idTensor Bool 𝒟).apply
      (traceOutThird (B := BitString 1) (C := BitString 1) (P.refCondState () ())))
    (pureState bell) ≤ 0
  rw [href_eq, hout, purifiedDistance_self (isDensityMatrix_pureState norm_bell)]

/-- **Sharpness witness for Theorem `eq:fRgatelowerboundexplicit` (Section 5.2, L1149-1156)**:
At `δ = 1 / 2` and `ε = 0`, the bound `ε'' < 1 / 2` is tight: for every `n : ℕ`, there exists a
`0`-gate, `0`-measurement `f`-routing protocol on `q = 1` qubit per side that succeeds with error
`0` on all of `IP_n⁻¹(0)`, which has size `(4^n + 2^n) / 2 ≥ (1 / 2) · 4^n`. -/
theorem frouting_ip_half_fraction_zero_gates (n : ℕ) :
    ∃ P : PVProtocol n,
      P.q = 1 ∧ P.numGates = 0 ∧ P.numMeas = 0 ∧
      P.IsFRoutingCorrect (ipFunc (n := n)) 0 (1 / 2) := by
  refine ⟨keepAtAliceProtocol n, rfl, rfl, rfl, ?_⟩
  let S := Finset.univ.filter fun p : BitString n × BitString n => ipFunc p.1 p.2 = false
  refine ⟨S, ?_, fun ⟨x, y⟩ hp => ?_⟩
  · -- Prove `|IP_n⁻¹(0)| ≥ (1 / 2) · 4^n` via the exact sum `∑_{x, y} (-1)^{x · y} = 2^n ≥ 0`.
    have hsum_sign : ∑ x : BitString n, ∑ y : BitString n, signVal (ipFunc x y) = (2 : ℝ) ^ n := by
      have hinner (x : BitString n) :
          ∑ y : BitString n, signVal (ipFunc x y) = if x = 0 then (2 : ℝ) ^ n else 0 := by
        have h := sum_signVal_dotProduct_mul_signVal_dotProduct (ι := Fin n) x 0
        have h0 : signVal (0 : Bool) = 1 := rfl
        simpa [ipFunc_eq_dotProduct, h0, Fintype.card_fin] using h
      simp_rw [hinner]
      rw [Finset.sum_eq_single (0 : BitString n)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsplit :
        ∑ p : BitString n × BitString n, signVal (ipFunc p.1 p.2) =
          (S.card : ℝ) -
            (((Finset.univ : Finset (BitString n × BitString n)).card - S.card : ℕ) : ℝ) := by
      have hcard_compl : (Finset.univ.filter fun p : BitString n × BitString n =>
          ¬ipFunc p.1 p.2 = false).card =
          (Finset.univ : Finset (BitString n × BitString n)).card - S.card := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString n × BitString n)))
          (p := fun p => ipFunc p.1 p.2 = false)
        change S.card + _ = _ at h
        omega
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun p : BitString n × BitString n => ipFunc p.1 p.2 = false)]
      have h1 : ∑ p ∈ S, signVal (ipFunc p.1 p.2) = (S.card : ℝ) := by
        have hconst : ∀ p ∈ S, signVal (ipFunc p.1 p.2) = 1 := fun p hp => by
          simp only [S, Finset.mem_filter] at hp; rw [hp.2]; rfl
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ p ∈ Finset.univ.filter (fun p : BitString n × BitString n =>
          ¬ipFunc p.1 p.2 = false), signVal (ipFunc p.1 p.2) =
          -(((Finset.univ : Finset (BitString n × BitString n)).card - S.card : ℕ) : ℝ) := by
        have hconst : ∀ p ∈ Finset.univ.filter (fun p : BitString n × BitString n =>
            ¬ipFunc p.1 p.2 = false), signVal (ipFunc p.1 p.2) = -1 := fun p hp => by
          simp only [Finset.mem_filter] at hp
          have ht : ipFunc p.1 p.2 = true := by cases h : ipFunc p.1 p.2 <;> simp_all
          rw [ht]; rfl
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_compl, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have huniv : (Finset.univ : Finset (BitString n × BitString n)).card = 2 ^ (2 * n) := by
      simp [Fintype.card_prod, two_mul, pow_add]
    have hle_univ : S.card ≤ (Finset.univ : Finset (BitString n × BitString n)).card :=
      Finset.card_le_univ S
    rw [Fintype.sum_prod_type, hsum_sign] at hsplit
    rw [Nat.cast_sub hle_univ, huniv] at hsplit
    push_cast at hsplit
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    linarith
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
    exact keepAtAliceProtocol_frouting_false n x y

/-- **Uniform-distribution counterexample to Disjointness Corollary (Section 5.2, L1160-1167,
`f`-routing)**: Under the uniform distribution, `Disj_n = false` on a `1 - (3 / 4)^n` fraction of
inputs, so for every `n : ℕ` and every `δ ≥ (3 / 4)^n`, a `0`-gate, `0`-measurement `f`-routing
protocol on `q = 1` qubit succeeds with error `0` on a `1 - δ` fraction of inputs. -/
theorem frouting_disj_uniform_counterexample (n : ℕ) {δ : ℝ} (hδ : (3 / 4 : ℝ) ^ n ≤ δ) :
    ∃ P : PVProtocol n,
      P.q = 1 ∧ P.numGates = 0 ∧ P.numMeas = 0 ∧
      P.IsFRoutingCorrect (disjFunc (n := n)) 0 δ := by
  refine ⟨keepAtAliceProtocol n, rfl, rfl, rfl, ?_⟩
  let S := Finset.univ.filter fun p : BitString n × BitString n => disjFunc p.1 p.2 = false
  refine ⟨S, ?_, fun ⟨x, y⟩ hp => ?_⟩
  · have hcard := card_disjFunc_eq_false n
    have h34 : (3 : ℝ) ^ n ≤ δ * (2 : ℝ) ^ (2 * n) := by
      have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
        rw [pow_mul]; norm_num
      rw [h4]
      have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have hmul := mul_le_mul_of_nonneg_right hδ hpow_pos.le
      rwa [div_pow, div_mul_cancel₀ _ hpow_pos.ne'] at hmul
    have hle : 3 ^ n ≤ 2 ^ (2 * n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
    have hcast : (S.card : ℝ) = (2 : ℝ) ^ (2 * n) - (3 : ℝ) ^ n := by
      rw [show S.card = 2 ^ (2 * n) - 3 ^ n from hcard, Nat.cast_sub hle]
      push_cast; rfl
    rw [hcast]; linarith
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
    exact keepAtAliceProtocol_frouting_false n x y

/-- Zero-gate, 1-measurement `q = 1` protocol where Alice measures `Q` in the computational basis;
both sides can then guess the `Z`-basis measurement of `R` with probability `1`. -/
private noncomputable def measureZAtAliceProtocol (n : ℕ) : PVProtocol n where
  q := 1
  hq := le_rfl
  M := BitString 1
  M' := BitString 1
  instFintypeM := inferInstance
  instDecidableEqM := inferInstance
  instFintypeM' := inferInstance
  instDecidableEqM' := inferInstance
  routeEquiv := Equiv.refl _
  resource := Matrix.single (fun _ => false, fun _ => false) (fun _ => false, fun _ => false) 1
  resource_isDensity := (keepAtAliceProtocol n).resource_isDensity
  gateSetA := standardGate4Set 1
  gateSetB := standardGate4Set 1
  schedA := [.meas]
  schedB := []
  aliceCircuit := fun _ => .meas 0 (fun _ => .nil)
  bobCircuit := fun _ => .nil

/-- **Uniform-distribution counterexample to Disjointness Corollary (Section 5.2, L1160-1167,
`f`-BB84)**: For every `n : ℕ` and every `δ ≥ (3 / 4)^n`, a `0`-gate, `1`-measurement `f`-BB84
protocol on `q = 1` qubit succeeds with error `0` on a `1 - δ` fraction of inputs (yielding
`(log₂ q + 1)(2 C_G + C_M) = 1`, constant independent of `n`). -/
theorem fbb84_disj_uniform_counterexample (n : ℕ) {δ : ℝ} (hδ : (3 / 4 : ℝ) ^ n ≤ δ) :
    ∃ P : PVProtocol n,
      P.q = 1 ∧ P.numGates = 0 ∧ P.numMeas = 1 ∧
      P.IsFBB84Correct (disjFunc (n := n)) 0 δ := by
  let P := measureZAtAliceProtocol n
  refine ⟨P, rfl, rfl, rfl, ?_⟩
  let S := Finset.univ.filter fun p : BitString n × BitString n => disjFunc p.1 p.2 = false
  refine ⟨S, ?_, fun ⟨x, y⟩ hp => ?_⟩
  · have hcard := card_disjFunc_eq_false n
    have h34 : (3 : ℝ) ^ n ≤ δ * (2 : ℝ) ^ (2 * n) := by
      have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
      rw [h4]
      have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have hmul := mul_le_mul_of_nonneg_right hδ hpow_pos.le
      rwa [div_pow, div_mul_cancel₀ _ hpow_pos.ne'] at hmul
    have hle : 3 ^ n ≤ 2 ^ (2 * n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
    have hcast : (S.card : ℝ) = (2 : ℝ) ^ (2 * n) - (3 : ℝ) ^ n := by
      rw [show S.card = 2 ^ (2 * n) - 3 ^ n from hcard, Nat.cast_sub hle]
      push_cast; rfl
    rw [hcast]; linarith
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
    -- Alice and Bob both output the measurement outcome `b` recorded in `τA = ((0, b), ())`.
    let Λ : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → POVM Bool (BitString 1) :=
      fun τA _ => POVM.const τA.1.2
    refine ⟨Λ, Λ, ?_⟩
    let w0 : Fin P.q := ⟨0, P.hq⟩
    have hsucc (b : Bool) :
        fbb84SuccessProb (P.refCondState ((w0, b), ()) ()) false
          (POVM.const b) (POVM.const b) = 1 := by
      -- Compute `refUnnormState ((w0, b), ()) ()` explicitly: it is `(1/2) |b, b, 0⟩⟨b, b, 0|`.
      let fb : BitString 1 := fun _ => b
      let z0 : BitString 1 := fun _ => false
      have hunnorm : P.refUnnormState ((w0, b), ()) () =
          ((2⁻¹ : ℝ) : ℂ) • Matrix.single (b, (fb, z0)) (b, (fb, z0)) 1 := by
        have hre (A : Matrix (Bool × (BitString P.q × BitString P.q))
            (Bool × (BitString P.q × BitString P.q)) ℂ) :
            reindex P.fullRouteEquiv P.fullRouteEquiv A = A := by
          ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
        let ρ0 : Matrix (Bool × (BitString 1 × BitString 1))
            (Bool × (BitString 1 × BitString 1)) ℂ := P.initState
        have hinit (r₁ r₂ : Bool) (a₁ b₁ a₂ b₂ : BitString 1) :
            ρ0 (r₁, a₁, b₁) (r₂, a₂, b₂) =
              pureState bell (r₁, a₁ 0) (r₂, a₂ 0) *
                if b₁ = z0 ∧ b₂ = z0 then 1 else 0 := by
          refine (P.initState_apply r₁ r₂ a₁ b₁ a₂ b₂).trans ?_
          dsimp only [P, measureZAtAliceProtocol]
          simp only [Matrix.single_apply]
          have h0 (s : BitString 0) : s = (fun _ => false) := by funext i; exact Fin.elim0 i
          by_cases h1 : b₁ = z0 <;> by_cases h2 : b₂ = z0
          · subst h1; subst h2; simp [z0, h0]
          · have hne : (fun _ : Fin 0 => false, z0) ≠ (fun _ : Fin 0 => false, b₂) :=
              fun h => h2 (congrArg Prod.snd h).symm
            simp [z0, h0, h1, h2, hne]
          · have hne : (fun _ : Fin 0 => false, z0) ≠ (fun _ : Fin 0 => false, b₁) :=
              fun h => h1 (congrArg Prod.snd h).symm
            simp [z0, h0, h1, h2, hne]
          · have hne : (fun _ : Fin 0 => false, z0) ≠ (fun _ : Fin 0 => false, b₁) :=
              fun h => h1 (congrArg Prod.snd h).symm
            simp [z0, h0, h1, h2, hne]
        refine (P.refUnnormState_eq ((w0, b), ()) ()).trans ?_
        rw [hre]
        have hKA : transcriptOp P.gateSetA P.schedA ((w0, b), ()) = measProj P.q w0 b := by
          exact (transcriptOp_cons_meas (standardGate4Set 1) (s := []) w0 b ()).trans
            (by rw [transcriptOp_nil, Matrix.one_mul]; rfl)
        have hKB : transcriptOp P.gateSetB P.schedB () = 1 := rfl
        rw [hKA, hKB]
        change ((1 : Matrix Bool Bool ℂ) ⊗ₖ
            (measProj 1 0 b ⊗ₖ (1 : Matrix (BitString 1) (BitString 1) ℂ))) * ρ0 *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ
              (measProj 1 0 b ⊗ₖ (1 : Matrix (BitString 1) (BitString 1) ℂ)))ᴴ =
          ((2⁻¹ : ℝ) : ℂ) • Matrix.single (b, (fb, z0)) (b, (fb, z0)) 1
        ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
        simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
          measProj_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul]
        have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
            ((2⁻¹ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
            Real.sq_sqrt (by norm_num)]
        rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single b₂]
            · rw [Finset.sum_eq_single r₁]
              · rw [Finset.sum_eq_single a₁]
                · rw [Finset.sum_eq_single b₁]
                  · simp only [ite_true, one_mul, mul_one, hinit, pureState_apply, bell_apply]
                    by_cases ha1 : a₁ 0 = b <;> by_cases ha2 : a₂ 0 = b
                    · have hfa1 : a₁ = fb := by funext i; fin_cases i; exact ha1
                      have hfa2 : a₂ = fb := by funext i; fin_cases i; exact ha2
                      subst hfa1; subst hfa2
                      by_cases hall : r₁ = b ∧ r₂ = b ∧ b₁ = z0 ∧ b₂ = z0
                      · rcases hall with ⟨rfl, rfl, rfl, rfl⟩
                        simp only [fb, ite_true, one_mul, mul_one, star_one, and_self]
                        exact hs2
                      · have hne_rhs : ¬((b, (fb, z0)) = (r₁, (fb, b₁)) ∧
                            (b, (fb, z0)) = (r₂, (fb, b₂))) := by
                          rintro ⟨h1, h2⟩
                          exact hall ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h2).1.symm,
                            (Prod.mk.inj (Prod.mk.inj h1).2).2.symm,
                            (Prod.mk.inj (Prod.mk.inj h2).2).2.symm⟩
                        simp only [hne_rhs, ite_false, mul_zero]
                        by_cases hr1 : r₁ = b <;> by_cases hr2 : r₂ = b <;>
                          by_cases hb1 : b₁ = z0 <;> by_cases hb2 : b₂ = z0 <;>
                          simp_all
                    · have hfa2 : fb ≠ a₂ := fun h => ha2 (by rw [← h])
                      simp [ha1, ha2, hfa2]
                    · have hfa1 : fb ≠ a₁ := fun h => ha1 (by rw [← h])
                      simp [ha1, ha2, hfa1]
                    · have hfa1 : fb ≠ a₁ := fun h => ha1 (by rw [← h])
                      simp [ha1, ha2, hfa1]
                  · intro b' _ hb'; simp [Ne.symm hb']
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a' _ ha'; simp [Ne.symm ha']
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro r' _ hr'; simp [Ne.symm hr']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'; simp [Ne.symm ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hprob_val : P.refProb ((w0, b), ()) () = 2⁻¹ := by
        refine (P.refProb_eq ((w0, b), ()) ()).trans ?_
        have htr : (P.refUnnormState ((w0, b), ()) ()).trace =
            (((2⁻¹ : ℝ) : ℂ) • Matrix.single (b, (fb, z0)) (b, (fb, z0)) (1 : ℂ)).trace :=
          congrArg Matrix.trace hunnorm
        rw [htr, trace_smul]
        simp [Matrix.trace]
      have hcond : P.refCondState ((w0, b), ()) () =
          Matrix.single (b, (fb, z0)) (b, (fb, z0)) 1 := by
        refine (P.refCondState_eq ((w0, b), ()) ()).trans ?_
        rw [hprob_val]
        simp only [show (0 : ℝ) < 2⁻¹ by norm_num, ite_true, hunnorm, inv_inv]
        have hsm : (2 : ℝ) • (((2⁻¹ : ℝ) : ℂ) •
            Matrix.single (b, (fb, z0)) (b, (fb, z0)) (1 : ℂ)) =
            Matrix.single (b, (fb, z0)) (b, (fb, z0)) 1 := by
          ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
          simp only [Complex.real_smul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          split_ifs <;> norm_num
        exact hsm
      rw [hcond]
      refine (fbb84SuccessProb_eq_sum _ _ _ _).trans ?_
      rw [Finset.sum_eq_single b]
      · simp only [POVM.const, ite_true, one_kronecker_one]
        have htr : ((bb84Proj false b ⊗ₖ
            (1 : Matrix (BitString 1 × BitString 1) (BitString 1 × BitString 1) ℂ)) *
            Matrix.single (b, (fb, z0)) (b, (fb, z0)) 1).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, bb84Proj_false, compBasisProj_apply, Matrix.one_apply,
            Matrix.single_apply]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single fb]
            · rw [Finset.sum_eq_single z0]
              · rw [Finset.sum_eq_single b]
                · rw [Finset.sum_eq_single fb]
                  · rw [Finset.sum_eq_single z0]
                    · simp
                    · intro c _ hc; simp [Ne.symm hc]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro a _ ha; simp [Ne.symm ha]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro r _ hr; simp [Ne.symm hr]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c _ hc; simp [Ne.symm hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr; simp [Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact (congrArg Complex.re htr).trans Complex.one_re
      · intro b' _ hb'
        simp only [POVM.const, hb', ite_false, kronecker_zero]
        have hz : ((0 : Matrix (Bool × (BitString 1 × BitString 1))
            (Bool × (BitString 1 × BitString 1)) ℂ) *
            Matrix.single (b, (fb, z0)) (b, (fb, z0)) 1).trace.re = 0 := by
          simp
        exact hz
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum1 : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
        P.prob x y τ.1 τ.2 *
          fbb84SuccessProb (P.refCondState τ.1 τ.2) false (Λ τ.1 τ.2) (Λ τ.1 τ.2) =
        ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB, P.prob x y τ.1 τ.2 := by
      refine Finset.sum_congr rfl fun ⟨⟨⟨i, b⟩, ()⟩, ()⟩ _ => ?_
      have hi : i = w0 := by
        have hq1 : P.q = 1 := rfl
        have hi2 : i.1 < 1 := hq1 ▸ i.2
        exact Fin.ext (by dsimp only [w0]; omega)
      rw [hi]
      change P.prob x y ((w0, b), ()) () *
        fbb84SuccessProb (P.refCondState ((w0, b), ()) ()) false (POVM.const b) (POVM.const b) =
        P.prob x y ((w0, b), ()) ()
      rw [hsucc b, mul_one]
    change 1 - 0 ≤ ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
      P.prob x y τ.1 τ.2 *
        fbb84SuccessProb (P.refCondState τ.1 τ.2) false (Λ τ.1 τ.2) (Λ τ.1 τ.2)
    rw [hsum1, Fintype.sum_prod_type, P.sum_prob_eq_one]
    linarith

/-- **Repaired Disjointness Corollary (Section 5.2, L1160-1167, `f`-routing, worst-case `δ = 0`)**:
For every fixed `ε ∈ [0, √3 / 8)`, there exist `C > 0` and `N₀` such that for all `n ≥ N₀` and
every operational `f`-routing protocol `P` that is `(ε, 0)`-correct for `Disj_n`,
`C * √n ≤ (log₂ q + 1)(2 C_G + C_M)`. -/
theorem frouting_disj_worst_gate_lower_bound {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_lt : ε < Real.sqrt 3 / 8) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀, ∀ P : PVProtocol n,
      P.IsFRoutingCorrect (disjFunc (n := n)) ε 0 →
        C * Real.sqrt n ≤
          (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  have hθ : (0 : ℝ) < Real.sqrt 3 / 4 := by positivity
  have hε'0 : 0 ≤ ε / (Real.sqrt 3 / 4) := div_nonneg hε0 hθ.le
  have hε'half : ε / (Real.sqrt 3 / 4) < 1 / 2 := by
    rw [div_lt_iff₀ hθ]; linarith
  obtain ⟨C, N₀, hC_pos, hbound⟩ := razborov_disj_worst_lower_bound hε'0 hε'half
  refine ⟨C, N₀, hC_pos, fun n hn P hcorr => ?_⟩
  calc
    C * Real.sqrt n
        ≤ twoWayStarWorstComplexity (disjFunc (n := n)) (ε / (Real.sqrt 3 / 4)) := hbound n hn
    _ ≤ oneWayStarComplexity (disjFunc (n := n)) (ε / (Real.sqrt 3 / 4)) 0 :=
          twoWayStarWorstComplexity_le_oneWayStarComplexity disjFunc hε'0
    _ ≤ smpStarComplexity (disjFunc (n := n)) (ε / (Real.sqrt 3 / 4)) 0 :=
          oneWayStarComplexity_le_smpStarComplexity disjFunc hε'0 le_rfl
    _ ≤ (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) :=
          frouting_reduction_to_smpStar P hcorr

/-- **Repaired Disjointness Corollary (Section 5.2, L1160-1167, `f`-BB84, worst-case `δ = 0`)**:
For every fixed `ε ∈ [0, 11 / 200)`, there exist `C > 0` and `N₀` such that for all `n ≥ N₀` and
every operational `f`-BB84 protocol `P` that is `(ε, 0)`-correct for `Disj_n`,
`C * √n ≤ (log₂ q + 1)(2 C_G + C_M)`. -/
theorem fbb84_disj_worst_gate_lower_bound {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_lt : ε < 11 / 200) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀, ∀ P : PVProtocol n,
      P.IsFBB84Correct (disjFunc (n := n)) ε 0 →
        C * Real.sqrt n ≤
          (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  have hθ : (0 : ℝ) < 11 / 100 := by norm_num
  have hε'0 : 0 ≤ ε / (11 / 100) := div_nonneg hε0 hθ.le
  have hε'half : ε / (11 / 100) < 1 / 2 := by
    rw [div_lt_iff₀ hθ]; linarith
  obtain ⟨C, N₀, hC_pos, hbound⟩ := razborov_disj_worst_lower_bound hε'0 hε'half
  refine ⟨C, N₀, hC_pos, fun n hn P hcorr => ?_⟩
  calc
    C * Real.sqrt n
        ≤ twoWayStarWorstComplexity (disjFunc (n := n)) (ε / (11 / 100)) := hbound n hn
    _ ≤ oneWayStarComplexity (disjFunc (n := n)) (ε / (11 / 100)) 0 :=
          twoWayStarWorstComplexity_le_oneWayStarComplexity disjFunc hε'0
    _ ≤ smpStarComplexity (disjFunc (n := n)) (ε / (11 / 100)) 0 :=
          oneWayStarComplexity_le_smpStarComplexity disjFunc hε'0 le_rfl
    _ ≤ (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) :=
          fbb84_reduction_to_smpStar P hcorr

private theorem posSemidef_eq_zero_of_trace_eq_zero {α : Type*} [Fintype α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  classical
  have hH := hA.isHermitian
  have hsum : ∑ i : α, hH.eigenvalues i = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [htr] at ht
    have hc : ((∑ i : α, hH.eigenvalues i : ℝ) : ℂ) = 0 := by push_cast; exact ht.symm
    exact Complex.ofReal_eq_zero.mp hc
  have heig (i : α) : hH.eigenvalues i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hA.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  rw [hH.spectral_theorem]
  have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues : α → ℂ) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, heig]
  rw [hdiag, map_zero]

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness**: constructs a concrete
`PVProtocol 2` on `q = 2` qubits per side with a genuinely entangled Bell resource state, nonzero
gates (`C_G = 2`, using `{T, X, Z, CNOT}`), and nonzero measurements (`C_M = 1`), satisfying all
hypotheses of `frouting_reduction_to_smpStar` for `f = fun _ _ => false` with `ε = 0, δ = 0`. -/
theorem pvProtocol_nonvacuity_witness :
    ∃ P : PVProtocol 2,
      P.q = 2 ∧ P.numGates = 2 ∧ P.numMeas = 1 ∧
      P.IsFRoutingCorrect (fun _ _ => false) 0 0 := by
  let eRes : BitString 1 × BitString 2 ≃ (Bool × Bool) × Bool :=
    { toFun := fun p => ((p.1 0, p.2 0), p.2 1)
      invFun := fun q => (fun _ => q.1.1, fun i => if i.1 = 0 then q.1.2 else q.2)
      left_inv := fun ⟨a, b⟩ => by
        ext i
        · fin_cases i; rfl
        · fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let resMat : Matrix (BitString 1 × BitString 2) (BitString 1 × BitString 2) ℂ :=
    reindex eRes.symm eRes.symm (pureState bell ⊗ₖ Matrix.single false false 1)
  have hres_dm : IsDensityMatrix resMat :=
    isDensityMatrix_reindex eRes.symm
      (isDensityMatrix_kronecker (isDensityMatrix_pureState norm_bell)
        (isDensityMatrix_single false))
  -- Alice applies `X` on wire `1` twice (which leaves wire `0` = `Q` untouched!), Bob measures
  -- wire `1` (which also leaves `Q` untouched!).
  let P : PVProtocol 2 :=
    { q := 2
      hq := by norm_num
      M := BitString 2
      M' := BitString 2
      instFintypeM := inferInstance
      instDecidableEqM := inferInstance
      instFintypeM' := inferInstance
      instDecidableEqM' := inferInstance
      routeEquiv := Equiv.refl _
      resource := resMat
      resource_isDensity := hres_dm
      gateSetA := standardGate4Set 2
      gateSetB := standardGate4Set 2
      schedA := [.gate, .gate]
      schedB := [.meas]
      aliceCircuit := fun _ => .gate 1 1 1 (.gate 1 1 1 .nil)
      bobCircuit := fun _ => .meas 1 (fun _ => .nil) }
  refine ⟨P, rfl, rfl, rfl, Finset.univ, ?_, fun ⟨x, y⟩ _ => ?_⟩
  · norm_num [Fintype.card_prod]
  · -- Decoder on `M = BitString 2` simply traces out Alice's auxiliary wire `1` and keeps wire `0`.
    let 𝒟 : QuantumChannel (BitString 2) Bool :=
      { numKraus := 2
        kraus := fun k => Matrix.of fun b s =>
          if s 0 = b ∧ s 1 = decide (k.1 = 1) then 1 else 0
        tracePreserving := by
          ext s₁ s₂
          simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, conjTranspose_apply,
            Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool]
          by_cases h : s₁ = s₂
          · subst h
            cases h0 : s₁ 0 <;> cases h1 : s₁ 1 <;> simp
          · have hne : s₁ 0 ≠ s₂ 0 ∨ s₁ 1 ≠ s₂ 1 := by
              by_contra hall
              push Not at hall
              exact h (by
                funext i
                fin_cases i
                · exact hall.1
                · exact hall.2)
            cases h01 : s₁ 0 <;> cases h02 : s₂ 0 <;>
              cases h11 : s₁ 1 <;> cases h12 : s₂ 1 <;> simp_all }
    refine ⟨fun _ _ => 𝒟, ?_⟩
    -- Notice `∑_τ prob τ • (id ⊗ 𝒟)(tr_{M'}(refCondState τ))` collapses to `pureState bell`
    -- and tracing out Bob + Alice wire `1` after unitaries on Alice wire `1` and measurement on Bob
    -- leaves `|Ψ⁺⟩⟨Ψ⁺|_{RQ}` completely invariant!
    have hmix :
        (∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
          (P.prob x y τ.1 τ.2 : ℂ) •
            (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refCondState τ.1 τ.2))) =
        pureState bell := by
      -- First rewrite each weighted term using `P.prob` and `refUnnormState`.
      have htr_smul (c : ℝ) (M : Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ) :
          traceOutThird (c • M) = c • traceOutThird M := by
        ext _ _; simp [traceOutThird_apply, Finset.mul_sum, Complex.real_smul]
      have hterm (τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB) :
          (P.prob x y τ.1 τ.2 : ℂ) •
            (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refCondState τ.1 τ.2)) =
          if (P.aliceCircuit x).Matches τ.1 ∧ (P.bobCircuit y).Matches τ.2 then
            (QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird (P.refUnnormState τ.1 τ.2))
          else 0 := by
        by_cases hM : (P.aliceCircuit x).Matches τ.1 ∧ (P.bobCircuit y).Matches τ.2
        · simp only [PVProtocol.prob_eq, hM, and_self, ite_true]
          rw [PVProtocol.refCondState_eq]
          by_cases hpos : 0 < P.refProb τ.1 τ.2
          · simp only [hpos, ite_true]
            have htr_c : traceOutThird (((P.refProb τ.1 τ.2)⁻¹ : ℝ) • P.refUnnormState τ.1 τ.2) =
                (((P.refProb τ.1 τ.2)⁻¹ : ℝ) : ℂ) • traceOutThird (P.refUnnormState τ.1 τ.2) := by
              rw [htr_smul]; ext _ _; simp [Complex.real_smul]
            rw [htr_c, (QuantumChannel.idTensor Bool 𝒟).apply_smul, smul_smul,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
          · have hp0 : P.refProb τ.1 τ.2 = 0 :=
              le_antisymm (not_lt.mp hpos) (P.refProb_nonneg τ.1 τ.2)
            have htr0 : (P.refUnnormState τ.1 τ.2).trace = 0 := by
              rw [← P.trace_refUnnormState_eq_ofReal, hp0, Complex.ofReal_zero]
            have h0 : P.refUnnormState τ.1 τ.2 = 0 :=
              posSemidef_eq_zero_of_trace_eq_zero (P.posSemidef_refUnnormState τ.1 τ.2) htr0
            rw [hp0, h0, Complex.ofReal_zero, zero_smul]
            have hz : traceOutThird
                (0 : Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ) = 0 := by
              ext _ _; simp [traceOutThird_apply]
            rw [hz, show (QuantumChannel.idTensor Bool 𝒟).apply 0 = 0 by
              simpa using (QuantumChannel.idTensor Bool 𝒟).apply_smul 0 0]
        · simp [PVProtocol.prob_eq, hM]
      simp_rw [hterm]
      -- Now only Alice's unique transcript `τA0 = ((1, 1, 1), ((1, 1, 1), ()))` and Bob's two
      -- transcripts `((1, b), ())` survive; moreover `X_1 * X_1 = 1`!
      let τA0 : OpTranscript 2 [.gate, .gate] := ((1, 1, 1), ((1, 1, 1), ()))
      have hKA : transcriptOp P.gateSetA P.schedA τA0 = 1 := by
        have hKA_mat : transcriptOp P.gateSetA P.schedA τA0 =
            standardGate4Matrix 2 1 1 1 * standardGate4Matrix 2 1 1 1 := by
          refine (transcriptOp_cons_gate (standardGate4Set 2) (s := [.gate]) 1 1 1
            ((1, 1, 1), ())).trans ?_
          refine (congrArg (· * (standardGate4Set 2).mat 1 1 1)
            (transcriptOp_cons_gate (standardGate4Set 2) (s := []) 1 1 1 ())).trans ?_
          rw [transcriptOp_nil, standardGate4Set_mat, Matrix.one_mul]
        refine hKA_mat.trans ?_
        rw [standardGate4Matrix_one]
        ext a b
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (Function.update a 1 (!a 1))]
        · by_cases hab : a = b
          · subst hab; simp
          · have hneq : Function.update a 1 (!a 1) ≠ Function.update b 1 (!b 1) := by
              intro heq
              apply hab; funext i
              have hi := congrFun heq i
              by_cases h1 : i = 1
              · subst h1
                simp only [Function.update_self] at hi
                cases ha : a 1 <;> cases hb : b 1 <;> simp_all
              · simpa [h1] using hi
            simp [hab, hneq]
        · intro c _ hc
          have hneq : a ≠ Function.update c 1 (!c 1) := by
            intro heq; apply hc; rw [heq]; funext i; by_cases h1 : i = 1 <;> simp [h1]
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Sum over `τA` collapses to `τA0`, and sum over `τB` sums `P_{1, false}` and `P_{1, true}`!
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single τA0]
      · have hMA : (P.aliceCircuit x).Matches τA0 = true := rfl
        simp_rw [hMA, true_and]
        rw [sum_opTranscript_cons]
        change ∑ step : Fin 2 × Bool, ∑ rest : OpTranscript 2 [], _ = _
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 2)]
        · simp_rw [sum_opTranscript_nil]
          have hMB (b : Bool) : (P.bobCircuit y).Matches ((1, b), ()) = true := rfl
          simp_rw [hMB, ite_true]
          rw [← (QuantumChannel.idTensor Bool 𝒟).apply_sum]
          have hsum_tr : ∑ b : Bool, traceOutThird (P.refUnnormState τA0 ((1, b), ())) =
              traceOutThird P.initState := by
            ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
            rw [Matrix.sum_apply, traceOutThird_apply]
            have hre (b : Bool) :
                traceOutThird (P.refUnnormState τA0 ((1, b), ())) (r₁, a₁) (r₂, a₂) =
                ∑ b₀ : BitString 2,
                  (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix (BitString 2) (BitString 2) ℂ) ⊗ₖ
                      measProj 2 1 b)) * P.initState *
                    ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix (BitString 2) (BitString 2) ℂ) ⊗ₖ
                      measProj 2 1 b))ᴴ) (r₁, a₁, b₀) (r₂, a₂, b₀) := by
              rw [traceOutThird_apply]
              refine Finset.sum_congr rfl fun b₀ _ => ?_
              have hKB : transcriptOp P.gateSetB P.schedB ((1, b), ()) = measProj 2 1 b :=
                (transcriptOp_cons_meas (standardGate4Set 2) (s := []) 1 b ()).trans
                  (by rw [transcriptOp_nil, Matrix.one_mul])
              refine (congrFun (congrFun (P.refUnnormState_eq τA0 ((1, b), ())) _) _).trans ?_
              rw [hKA, hKB]
              rfl
            simp_rw [hre]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₀ _ => ?_
            have hterm_b (b : Bool) :
                (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix (BitString 2) (BitString 2) ℂ) ⊗ₖ
                    measProj 2 1 b)) * P.initState *
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix (BitString 2) (BitString 2) ℂ) ⊗ₖ
                    measProj 2 1 b))ᴴ) (r₁, a₁, b₀) (r₂, a₂, b₀) =
                if b₀ 1 = b then P.initState (r₁, a₁, b₀) (r₂, a₂, b₀) else 0 := by
              simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
                Matrix.one_apply, measProj_apply, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single r₂]
              · rw [Finset.sum_eq_single a₂]
                · rw [Finset.sum_eq_single b₀]
                  · rw [Finset.sum_eq_single r₁]
                    · rw [Finset.sum_eq_single a₁]
                      · rw [Finset.sum_eq_single b₀]
                        · by_cases hb : b₀ 1 = b <;> simp [hb]
                        · intro c _ hc; simp [Ne.symm hc]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      · intro c _ hc; simp [Ne.symm hc]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro c _ hc; simp [Ne.symm hc]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro c _ hc; simp [Ne.symm hc]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro c _ hc; simp [Ne.symm hc]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c _ hc; simp [Ne.symm hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hterm_b]
            rw [Fintype.sum_bool]
            cases b₀ 1 <;> simp
          rw [hsum_tr]
          -- Finally `(id ⊗ 𝒟)(tr_{M'}(initState)) = pureState bell` because `tr(resource) = 1`!
          have htr3_init (r₁ r₂ : Bool) (a₁ a₂ : BitString 2) :
              traceOutThird P.initState (r₁, a₁) (r₂, a₂) =
                pureState bell (r₁, a₁ 0) (r₂, a₂ 0) *
                  ∑ b : BitString 2, resMat (fun _ => a₁ 1, b) (fun _ => a₂ 1, b) := by
            rw [traceOutThird_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [PVProtocol.initState_apply]
            rfl
          ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
          rw [QuantumChannel.idTensor_apply, Matrix.sum_apply, Fin.sum_univ_two]
          dsimp only [𝒟]
          simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
            Matrix.of_apply, Fintype.sum_prod_type]
          simp_rw [htr3_init]
          have hsum_k (k : Fin 2) :
              ∑ r' : Bool, ∑ a' : BitString 2,
                (∑ r'' : Bool, ∑ a'' : BitString 2,
                  (if r₁ = r'' then 1 else 0) *
                    (if a'' 0 = q₁ ∧ a'' 1 = decide (k.1 = 1) then (1 : ℂ) else 0) *
                    (pureState bell (r'', a'' 0) (r', a' 0) *
                      ∑ b : BitString 2, resMat (fun _ => a'' 1, b) (fun _ => a' 1, b))) *
                  star ((if r₂ = r' then 1 else 0) *
                    (if a' 0 = q₂ ∧ a' 1 = decide (k.1 = 1) then (1 : ℂ) else 0)) =
              pureState bell (r₁, q₁) (r₂, q₂) *
                ∑ b : BitString 2,
                  resMat (fun _ => decide (k.1 = 1), b) (fun _ => decide (k.1 = 1), b) := by
            let a1 : BitString 2 := fun i => if i.1 = 0 then q₁ else decide (k.1 = 1)
            let a2 : BitString 2 := fun i => if i.1 = 0 then q₂ else decide (k.1 = 1)
            rw [Finset.sum_eq_single r₂]
            · rw [Finset.sum_eq_single a2]
              · rw [Finset.sum_eq_single r₁]
                · rw [Finset.sum_eq_single a1]
                  · simp [a1, a2]
                  · intro s _ hs
                    have hne : ¬(s 0 = q₁ ∧ s 1 = decide (k.1 = 1)) := fun ⟨h0, h1⟩ =>
                      hs (by
                        funext i
                        fin_cases i
                        · exact h0
                        · exact h1)
                    simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro r _ hr; simp [Ne.symm hr]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro s _ hs
                have hne : ¬(s 0 = q₂ ∧ s 1 = decide (k.1 = 1)) := fun ⟨h0, h1⟩ =>
                  hs (by
                    funext i
                    fin_cases i
                    · exact h0
                    · exact h1)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hk0 := hsum_k 0
          have hk1 := hsum_k 1
          dsimp only [Fin.val_zero, Fin.val_one] at hk0 hk1 ⊢
          rw [hk0, hk1, ← mul_add]
          have htr_res :
              (∑ b : BitString 2, resMat (fun _ => false, b) (fun _ => false, b)) +
              (∑ b : BitString 2, resMat (fun _ => true, b) (fun _ => true, b)) = 1 := by
            have ht := hres_dm.trace_eq_one
            rw [Matrix.trace, Fintype.sum_prod_type] at ht
            have heq : ∑ a : BitString 1, ∑ b : BitString 2, resMat (a, b) (a, b) =
                (∑ b : BitString 2, resMat (fun _ => false, b) (fun _ => false, b)) +
                (∑ b : BitString 2, resMat (fun _ => true, b) (fun _ => true, b)) := by
              let e1 : BitString 1 ≃ Bool :=
                { toFun := fun s => s 0
                  invFun := fun b _ => b
                  left_inv := fun s => by funext i; fin_cases i; rfl
                  right_inv := fun _ => rfl }
              rw [← e1.symm.sum_comp, Fintype.sum_bool, add_comm]
              rfl
            simpa [Matrix.diag_apply, heq] using ht
          simpa using congrArg (pureState bell (r₁, q₁) (r₂, q₂) * ·) htr_res
        · intro i _ hi
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun rest _ => ?_
          have hne : (1 : Fin 2) ≠ i := hi.symm
          dsimp only [P]
          rw [AdaptiveCircuit.matches_meas]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro τA _ hne
        refine Finset.sum_eq_zero fun τB _ => ?_
        have hfalse : (P.aliceCircuit x).Matches τA = false := by
          rcases τA with ⟨⟨g1, i1, j1⟩, ⟨g2, i2, j2⟩, u⟩
          cases u
          change (decide (((1 : Fin 4), (1 : Fin 2), (1 : Fin 2)) = (g1, i1, j1)) &&
            (decide (((1 : Fin 4), (1 : Fin 2), (1 : Fin 2)) = (g2, i2, j2)) && true)) = false
          by_cases h1 : ((1 : Fin 4), (1 : Fin 2), (1 : Fin 2)) = (g1, i1, j1)
          · by_cases h2 : ((1 : Fin 4), (1 : Fin 2), (1 : Fin 2)) = (g2, i2, j2)
            · exfalso; apply hne
              rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
            · rw [decide_eq_true h1, decide_eq_false h2]; rfl
          · rw [decide_eq_false h1]; rfl
        simp [hfalse]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmix, purifiedDistance_self (isDensityMatrix_pureState norm_bell)]

end ExplicitBounds

end Papers.arxiv_2402_18648
