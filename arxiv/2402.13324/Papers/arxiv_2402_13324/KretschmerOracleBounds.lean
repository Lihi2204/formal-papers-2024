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

public import Papers.arxiv_2402_13324.KretschmerOracleDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Monoid

/-!
# Kretschmer Oracle Perturbation Bounds and Stratified Classical Oracle

Analytic perturbation bounds, measurability lemmas, and the stratified classical QMA oracle for
Theorem `thm:kre21` (`main.tex:345-353`):

* `norm_applyOracle_sub_le`, `norm_kretschmerOracle_sub_le`,
  `abs_acceptProb_kretschmerOracle_sub_le`: operator-norm and acceptance-probability Lipschitz
  bounds for `kretschmerOracle C Ψ`.
* `maxAcceptProb`, `measurable_evalBranch_kretschmerOracle`,
  `measurable_acceptProb_kretschmerOracle`, `measurable_maxAcceptProb_kretschmerOracle`:
  maximal QMA acceptance probability and its measurability via a countable dense witness sequence.
* `tomographyCoordIdx`, `approxState`, `norm_normalizeQubits_sub_unit_le`: empirical state
  tomography reconstruction and Hilbert-space normalization stability.
* `decodeQPT`, `encKretschmerQuery`, `tailAvgMaxAccept`, `kretschmerClassicalOracle`, and
  `kretschmerClassicalOracle_spec`: well-founded stratified classical QMA oracle.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-! ### General `applyOracle` perturbation bound and Kretschmer Lipschitz lemmas -/

/-- Lifting an operator-norm gate difference bound to `applyOracle` on any wire list `wires`. -/
theorem norm_applyOracle_sub_le {O₁ O₂ : QuantumOracle} {W : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgate : ∀ k ≤ W, ∀ u : Qubits k,
      ‖unitaryEquiv (O₁ k) u - unitaryEquiv (O₂ k) u‖ ≤ Δ * ‖u‖)
    (wires : List ℕ) (v : Qubits W) :
    ‖applyOracle O₁ W wires v - applyOracle O₂ W wires v‖ ≤ Δ * ‖v‖ := by
  by_cases hvalid : wires.Nodup ∧ ∀ i ∈ wires, i < W
  · have hlen : wires.length ≤ W := by
      have hinj := (wiresEmb wires hvalid.1 hvalid.2).injective
      simpa using Fintype.card_le_of_injective _ hinj
    rw [applyOracle_eq_of_nodup_lt O₁ hvalid.1 hvalid.2,
      applyOracle_eq_of_nodup_lt O₂ hvalid.1 hvalid.2]
    set A : Fin wires.length ↪ Fin W := wiresEmb wires hvalid.1 hvalid.2
    let slice : ({j // ¬∃ i, A i = j} → Bool) → Qubits wires.length := fun r =>
      WithLp.toLp 2 fun b => v.ofLp ((splitEquiv A).symm (b, r))
    have hplace_eval : ∀ (O : QuantumOracle) (b : Fin wires.length → Bool)
        (r : {j // ¬∃ i, A i = j} → Bool),
        ((PlacedGate.mk wires.length (O wires.length) A).eval v).ofLp
            ((splitEquiv A).symm (b, r)) =
          (unitaryEquiv (O wires.length) (slice r)).ofLp b := fun O b r => by
      simp only [PlacedGate.eval, PlacedGate.matrix, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [← (splitEquiv A).symm.sum_comp, Fintype.sum_prod_type]
      have hrow : ∀ p : (Fin wires.length → Bool) × ({j // ¬∃ i, A i = j} → Bool),
          (place A (O wires.length) : Matrix _ _ ℂ)
              ((splitEquiv A).symm (b, r)) ((splitEquiv A).symm p) =
            if p.2 = r then (O wires.length : Matrix _ _ ℂ) b p.1 else 0 := fun p => by
        rw [place_apply]
        have hcomp1 : ((splitEquiv A).symm (b, r)) ∘ A = b := by
          funext i; exact splitEquiv_symm_apply_wire A b r i
        have hcomp2 : ((splitEquiv A).symm p) ∘ A = p.1 := by
          funext i; exact splitEquiv_symm_apply_wire A p.1 p.2 i
        have hiff : (∀ j, (¬∃ i, A i = j) →
            (splitEquiv A).symm (b, r) j = (splitEquiv A).symm p j) ↔ p.2 = r := by
          constructor
          · intro h
            funext ⟨j, hj⟩
            have hj' := h j hj
            rw [splitEquiv_symm_apply_of_not A b r j hj,
              splitEquiv_symm_apply_of_not A p.1 p.2 j hj] at hj'
            exact hj'.symm
          · intro h j hj
            rw [splitEquiv_symm_apply_of_not A b r j hj,
              splitEquiv_symm_apply_of_not A p.1 p.2 j hj, h]
        rw [hcomp1, hcomp2]
        by_cases hp : p.2 = r
        · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
        · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
      have hsum : ∑ b' : Fin wires.length → Bool,
            ∑ r' : {j // ¬∃ i, A i = j} → Bool,
              (place A (O wires.length) : Matrix _ _ ℂ)
                ((splitEquiv A).symm (b, r)) ((splitEquiv A).symm (b', r')) *
                v.ofLp ((splitEquiv A).symm (b', r')) =
          ∑ b' : Fin wires.length → Bool,
            (O wires.length : Matrix _ _ ℂ) b b' * (slice r).ofLp b' := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [hrow (b', r)]; simp [slice]
        · intro r' _ hr'; rw [hrow (b', r')]; simp [hr']
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      exact hsum
    have hsq : ‖(PlacedGate.mk wires.length (O₁ wires.length) A).eval v -
          (PlacedGate.mk wires.length (O₂ wires.length) A).eval v‖ ^ 2 ≤
        (Δ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← (splitEquiv A).symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      have hterm : ∀ r : {j // ¬∃ i, A i = j} → Bool,
          (∑ b : Fin wires.length → Bool,
            ‖((PlacedGate.mk wires.length (O₁ wires.length) A).eval v -
              (PlacedGate.mk wires.length (O₂ wires.length) A).eval v).ofLp
                ((splitEquiv A).symm (b, r))‖ ^ 2) =
          ‖unitaryEquiv (O₁ wires.length) (slice r) -
            unitaryEquiv (O₂ wires.length) (slice r)‖ ^ 2 := fun r => by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [WithLp.ofLp_sub, Pi.sub_apply, hplace_eval]
      simp_rw [hterm]
      have hv_sq : ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖slice r‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← (splitEquiv A).symm.sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
      calc ∑ r, ‖unitaryEquiv (O₁ wires.length) (slice r) -
              unitaryEquiv (O₂ wires.length) (slice r)‖ ^ 2
          ≤ ∑ r, (Δ * ‖slice r‖) ^ 2 :=
            Finset.sum_le_sum fun r _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hgate wires.length hlen (slice r)) 2
        _ = Δ ^ 2 * ∑ r, ‖slice r‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (Δ * ‖v‖) ^ 2 := by rw [hv_sq, mul_pow]
    nlinarith [norm_nonneg ((PlacedGate.mk wires.length (O₁ wires.length) A).eval v -
      (PlacedGate.mk wires.length (O₂ wires.length) A).eval v),
      mul_nonneg hΔ (norm_nonneg v)]
  · rw [applyOracle_eq_refl_of_not O₁ hvalid, applyOracle_eq_refl_of_not O₂ hvalid, sub_self,
      norm_zero]
    exact mul_nonneg hΔ (norm_nonneg v)

/-- Gate-level Lipschitz bound for `kretschmerOracle C Ψ` vs `kretschmerOracle C Φ`. -/
theorem norm_kretschmerOracle_sub_le (C : List Bool → Bool) {Ψ Φ : StateSpace} {W : ℕ}
    (hΨ : ∀ p ∈ activeIdxFinset W, ‖Ψ p‖ = 1)
    (hΦ : ∀ p ∈ activeIdxFinset W, ‖Φ p‖ = 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdist : ∀ p ∈ activeIdxFinset W, ‖Ψ p - Φ p‖ ≤ Δ)
    {m : ℕ} (hm : m ≤ W) (v : Qubits m) :
    ‖unitaryEquiv (kretschmerOracle C Ψ m) v - unitaryEquiv (kretschmerOracle C Φ m) v‖ ≤
      3 * Δ * ‖v‖ := by
  rw [unitaryEquiv_kretschmerOracle, unitaryEquiv_kretschmerOracle]
  by_cases h3 : 3 ≤ m
  · by_cases hodd : m % 2 = 1
    · set lam := (m - 3) / 2
      have hlam : 2 * lam + 3 = m := by omega
      have hsq : ‖kretschmerOracleFun C Ψ m v - kretschmerOracleFun C Φ m v‖ ^ 2 ≤
          (3 * Δ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hzero_off : ∀ z : Fin m → Bool,
            ¬ (z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true) →
            ‖(kretschmerOracleFun C Ψ m v - kretschmerOracleFun C Φ m v).ofLp z‖ ^ 2 = 0 := by
          intro z hnot
          simp only [WithLp.ofLp_sub, Pi.sub_apply, kretschmerOracleFun_ofLp_of_ge_three C _ h3]
          by_cases hz0 : z ⟨0, by omega⟩ = false
          · simp [hz0]
          · have hz0t : z ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false hz0
            have hz1 : z ⟨1, by omega⟩ = false := by
              by_contra h1
              exact hnot ⟨hz0t, Bool.eq_true_of_not_eq_false h1⟩
            simp [hz0, hz1]
        have honly : ∑ z : Fin m → Bool,
              ‖(kretschmerOracleFun C Ψ m v - kretschmerOracleFun C Φ m v).ofLp z‖ ^ 2 =
            ∑ z : Fin m → Bool,
              if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true then
                ‖(kretschmerOracleFun C Ψ m v - kretschmerOracleFun C Φ m v).ofLp z‖ ^ 2
              else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with h
          · rfl
          · exact hzero_off z h
        rw [honly, sum_stateBlock_norm_sq hlam]
        have hv_block : ∑ k : Fin lam → Bool, ‖stateSlice hlam k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [← sum_stateBlock_norm_sq hlam, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _
        calc ∑ k : Fin lam → Bool,
                ‖stateSlice hlam k (kretschmerOracleFun C Ψ m v -
                  kretschmerOracleFun C Φ m v)‖ ^ 2
            = ∑ k : Fin lam → Bool,
                ‖swapReflection (Ψ ⟨lam, k⟩) (stateSlice hlam k v) -
                  swapReflection (Φ ⟨lam, k⟩) (stateSlice hlam k v)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_sub, stateSlice_kretschmerOracleFun C Ψ hlam k v,
                stateSlice_kretschmerOracleFun C Φ hlam k v]
          _ ≤ ∑ k : Fin lam → Bool, (3 * Δ * ‖stateSlice hlam k v‖) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hmem : (⟨lam, k⟩ : StateIdx) ∈ activeIdxFinset W := by
                rw [mem_activeIdxFinset]
                dsimp only
                omega
              have hlip := norm_swapReflection_sub_le (hΨ _ hmem) (hΦ _ hmem) (stateSlice hlam k v)
              have hbd : 3 * ‖Ψ ⟨lam, k⟩ - Φ ⟨lam, k⟩‖ * ‖stateSlice hlam k v‖ ≤
                  3 * Δ * ‖stateSlice hlam k v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hdist _ hmem) (by norm_num)) (norm_nonneg _)
              exact pow_le_pow_left₀ (norm_nonneg _) (hlip.trans hbd) 2
          _ = (3 * Δ) ^ 2 * ∑ k : Fin lam → Bool, ‖stateSlice hlam k v‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ ≤ (3 * Δ) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hv_block (sq_nonneg _)
          _ = (3 * Δ * ‖v‖) ^ 2 := by ring
      nlinarith [norm_nonneg (kretschmerOracleFun C Ψ m v - kretschmerOracleFun C Φ m v),
        mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * Δ) (norm_nonneg v)]
    · have heq : kretschmerOracleFun C Ψ m v = kretschmerOracleFun C Φ m v := by
        ext z
        simp only [kretschmerOracleFun_ofLp_of_ge_three C _ h3, hodd, ↓reduceDIte]
      rw [heq, sub_self, norm_zero]
      positivity
  · rw [kretschmerOracleFun_of_lt_three C Ψ h3, kretschmerOracleFun_of_lt_three C Φ h3,
      sub_self, norm_zero]
    positivity

/-- End-to-end acceptance-probability Lipschitz bound for any `QPTAlgorithm` under
`kretschmerOracle C Ψ`. -/
theorem abs_acceptProb_kretschmerOracle_sub_le (A : QPTAlgorithm) (C : List Bool → Bool)
    (x : List Bool) {ψ : Qubits (A.qWidth x.length)} (hψ : ‖ψ‖ = 1)
    {Ψ Φ : StateSpace}
    (hΨ : ∀ p ∈ activeIdxFinset (A.width x.length), ‖Ψ p‖ = 1)
    (hΦ : ∀ p ∈ activeIdxFinset (A.width x.length), ‖Φ p‖ = 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdist : ∀ p ∈ activeIdxFinset (A.width x.length), ‖Ψ p - Φ p‖ ≤ Δ) :
    |A.acceptProb (kretschmerOracle C Ψ) x ψ - A.acceptProb (kretschmerOracle C Φ) x ψ| ≤
      6 * (A.steps x.length : ℝ) * Δ := by
  have hstep : ∀ r : Fin (A.steps x.length),
      A.stepOracleDiff (kretschmerOracle C Ψ) (kretschmerOracle C Φ) x ψ r.val ≤ 3 * Δ := by
    intro r
    rw [QPTAlgorithm.stepOracleDiff_eq]
    have hsum_le : (∑ h : Fin r.val → Bool,
          match A.stepOp (x, List.ofFn h) with
          | .oracle ws =>
            ‖applyOracle (kretschmerOracle C Ψ) (A.width x.length) ws
                (A.evalBranch (kretschmerOracle C Φ) x ψ r.val h) -
              applyOracle (kretschmerOracle C Φ) (A.width x.length) ws
                (A.evalBranch (kretschmerOracle C Φ) x ψ r.val h)‖ ^ 2
          | _ => 0) ≤ (3 * Δ) ^ 2 := by
      calc (∑ h : Fin r.val → Bool, _)
          ≤ ∑ h : Fin r.val → Bool,
              (3 * Δ) ^ 2 * ‖A.evalBranch (kretschmerOracle C Φ) x ψ r.val h‖ ^ 2 := by
            refine Finset.sum_le_sum fun h _ => ?_
            cases A.stepOp (x, List.ofFn h) with
            | oracle ws =>
              have hgate := norm_applyOracle_sub_le (W := A.width x.length) (Δ := 3 * Δ)
                (by positivity)
                (fun k hk u => norm_kretschmerOracle_sub_le C hΨ hΦ hΔ hdist hk u)
                ws (A.evalBranch (kretschmerOracle C Φ) x ψ r.val h)
              simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hgate 2
            | gate _ | measure _ | noop => positivity
        _ = (3 * Δ) ^ 2 * ∑ h : Fin r.val → Bool,
              ‖A.evalBranch (kretschmerOracle C Φ) x ψ r.val h‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (3 * Δ) ^ 2 := by
            rw [A.sum_norm_sq_evalBranch, hψ, one_pow, mul_one]
    calc Real.sqrt _ ≤ Real.sqrt ((3 * Δ) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = 3 * Δ := Real.sqrt_sq (by positivity)
  calc |A.acceptProb (kretschmerOracle C Ψ) x ψ - A.acceptProb (kretschmerOracle C Φ) x ψ|
      ≤ 2 * A.branchDist (kretschmerOracle C Ψ) (kretschmerOracle C Φ) x ψ (A.steps x.length) :=
        A.abs_acceptProb_sub_le_two_mul_branchDist _ _ x hψ
    _ ≤ 2 * ∑ r : Fin (A.steps x.length),
          A.stepOracleDiff (kretschmerOracle C Ψ) (kretschmerOracle C Φ) x ψ r.val :=
        mul_le_mul_of_nonneg_left (A.branchDist_le_sum_stepOracleDiff _ _ x ψ _) (by norm_num)
    _ ≤ 2 * ∑ _r : Fin (A.steps x.length), (3 * Δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hstep r) (by norm_num)
    _ = 6 * (A.steps x.length : ℝ) * Δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Maximal QMA acceptance probability and measurability -/

/-- Maximum acceptance probability of verifier `V` on input `x` over all unit quantum witnesses. -/
noncomputable def maxAcceptProb (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) : ℝ :=
  sSup {r : ℝ | ∃ ψ : Qubits (V.qWidth x.length), ‖ψ‖ = 1 ∧ r = V.acceptProb O x ψ}

private theorem maxAcceptProb_bddAbove (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    BddAbove {r : ℝ | ∃ ψ : Qubits (V.qWidth x.length), ‖ψ‖ = 1 ∧ r = V.acceptProb O x ψ} := by
  refine ⟨1, ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  exact V.acceptProb_le_one O x hψ

private theorem maxAcceptProb_nonempty (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    ({r : ℝ | ∃ ψ : Qubits (V.qWidth x.length), ‖ψ‖ = 1 ∧ r = V.acceptProb O x ψ}).Nonempty :=
  ⟨V.acceptProb O x (zeroKet _), zeroKet _, norm_zeroKet _, rfl⟩

theorem acceptProb_le_maxAcceptProb (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    {ψ : Qubits (V.qWidth x.length)} (hψ : ‖ψ‖ = 1) :
    V.acceptProb O x ψ ≤ maxAcceptProb V O x :=
  le_csSup (maxAcceptProb_bddAbove V O x) ⟨ψ, hψ, rfl⟩

theorem maxAcceptProb_le (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) {b : ℝ}
    (hb : ∀ ψ : Qubits (V.qWidth x.length), ‖ψ‖ = 1 → V.acceptProb O x ψ ≤ b) :
    maxAcceptProb V O x ≤ b := by
  refine csSup_le (maxAcceptProb_nonempty V O x) ?_
  rintro r ⟨ψ, hψ, rfl⟩
  exact hb ψ hψ

theorem maxAcceptProb_nonneg (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    0 ≤ maxAcceptProb V O x :=
  (V.acceptProb_nonneg O x (zeroKet _)).trans
    (acceptProb_le_maxAcceptProb V O x (norm_zeroKet _))

theorem maxAcceptProb_le_one (V : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    maxAcceptProb V O x ≤ 1 :=
  maxAcceptProb_le V O x fun _ hψ => V.acceptProb_le_one O x hψ

theorem maxAcceptProb_congr_oracle (V : QPTAlgorithm) {O₁ O₂ : QuantumOracle} (x : List Bool)
    (hO : ∀ k ≤ V.width x.length, O₁ k = O₂ k) :
    maxAcceptProb V O₁ x = maxAcceptProb V O₂ x := by
  unfold maxAcceptProb
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩; exact ⟨ψ, hψ, V.acceptProb_congr_oracle x hO ψ⟩
  · rintro ⟨ψ, hψ, rfl⟩; exact ⟨ψ, hψ, (V.acceptProb_congr_oracle x hO ψ).symm⟩

theorem abs_maxAcceptProb_sub_le (V : QPTAlgorithm) (O₁ O₂ : QuantumOracle) (x : List Bool)
    {ε : ℝ}
    (hε : ∀ ψ : Qubits (V.qWidth x.length), ‖ψ‖ = 1 →
      |V.acceptProb O₁ x ψ - V.acceptProb O₂ x ψ| ≤ ε) :
    |maxAcceptProb V O₁ x - maxAcceptProb V O₂ x| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : maxAcceptProb V O₁ x ≤ maxAcceptProb V O₂ x + ε := by
      refine maxAcceptProb_le V O₁ x fun ψ hψ => ?_
      have hsub := (abs_sub_le_iff.mp (hε ψ hψ)).1
      linarith [acceptProb_le_maxAcceptProb V O₂ x hψ]
    linarith
  · have h2 : maxAcceptProb V O₂ x ≤ maxAcceptProb V O₁ x + ε := by
      refine maxAcceptProb_le V O₂ x fun ψ hψ => ?_
      have hsub := (abs_sub_le_iff.mp (hε ψ hψ)).2
      linarith [acceptProb_le_maxAcceptProb V O₁ x hψ]
    linarith

/-- Measurability of `StateSpace ↦ A.evalBranch (kretschmerOracle C Ψ) x ψ t h` via finite
algebraic combinations of measurable `normalizeQubits` coordinates. -/
theorem measurable_evalBranch_kretschmerOracle (A : QPTAlgorithm) (C : List Bool → Bool)
    (x : List Bool) (ψ : Qubits (A.qWidth x.length)) :
    ∀ (t : ℕ) (h : Fin t → Bool),
      Measurable fun Ψ : StateSpace => A.evalBranch (kretschmerOracle C Ψ) x ψ t h := by
  have hmeas_swap : ∀ (lam : ℕ) (f : StateSpace → Qubits lam) (g : StateSpace → Qubits (lam + 1)),
      Measurable f → Measurable g →
      Measurable fun Ψ => swapReflection (f Ψ) (g Ψ) := by
    intro lam f g hf hg
    have hu : Measurable fun Ψ => swapAxis (f Ψ) := by
      simp_rw [swapAxis_eq]
      refine measurable_const.sub ?_
      have hone : Continuous (oneState (lam := lam)) := by
        have heq_one : (oneState (lam := lam)) =
            fun ψ => WithLp.toLp 2 fun z => if z 0 then ψ.ofLp (fun i => z i.succ) else 0 :=
          funext fun ψ => by ext z; exact oneState_ofLp ψ z
        rw [heq_one]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin (lam + 1) → Bool => ℂ)).comp ?_
        refine continuous_pi fun z => ?_
        by_cases hz : z 0 = true
        · simp only [hz, ↓reduceIte]
          exact (continuous_apply (fun i => z i.succ)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin lam → Bool => ℂ))
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          exact continuous_const
      exact hone.measurable.comp ((measurable_normalizeQubits lam).comp hf)
    have hinner : Measurable fun Ψ => inner ℂ (swapAxis (f Ψ)) (g Ψ) :=
      continuous_inner.measurable.comp (hu.prodMk hg)
    simp_rw [swapReflection_apply]
    exact hg.sub (hinner.smul hu)
  have hmeas_oracle_apply : ∀ (m : ℕ) (g : StateSpace → Qubits m), Measurable g →
      Measurable fun Ψ => unitaryEquiv (kretschmerOracle C Ψ m) (g Ψ) := by
    intro m g hg
    have heq : (fun Ψ => unitaryEquiv (kretschmerOracle C Ψ m) (g Ψ)) =
        fun Ψ => kretschmerOracleFun C Ψ m (g Ψ) :=
      funext fun Ψ => unitaryEquiv_kretschmerOracle C Ψ m (g Ψ)
    rw [heq]
    by_cases h3 : 3 ≤ m
    · have hfun : (fun Ψ => kretschmerOracleFun C Ψ m (g Ψ)) =
          fun Ψ => WithLp.toLp 2 fun z =>
            if z ⟨0, by omega⟩ = false then (g Ψ).ofLp z
            else if z ⟨1, by omega⟩ = false then (g Ψ).ofLp (classicalFlip C h3 z)
            else if hodd : m % 2 = 1 then
              let lam := (m - 3) / 2
              have hlam : 2 * lam + 3 = m := by omega
              (swapReflection (Ψ ⟨lam, stateKeyBits hlam z⟩)
                (stateSlice hlam (stateKeyBits hlam z) (g Ψ))).ofLp (stateTargetBits hlam z)
            else (g Ψ).ofLp z :=
        funext fun Ψ => by ext z; exact kretschmerOracleFun_ofLp_of_ge_three C Ψ h3 (g Ψ) z
      rw [hfun]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin m → Bool => ℂ)).measurable.comp ?_
      refine measurable_pi_iff.mpr fun z => ?_
      by_cases hz0 : z ⟨0, by omega⟩ = false
      · simp only [hz0, ↓reduceIte]
        exact ((continuous_apply z).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin m → Bool => ℂ))).measurable.comp hg
      · by_cases hz1 : z ⟨1, by omega⟩ = false
        · simp only [hz0, hz1, ↓reduceIte]
          exact ((continuous_apply (classicalFlip C h3 z)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin m → Bool => ℂ))).measurable.comp hg
        · by_cases hodd : m % 2 = 1
          · simp only [hz0, hz1, hodd, ↓reduceDIte]
            set lam := (m - 3) / 2
            have hlam : 2 * lam + 3 = m := by omega
            have hslice : Measurable fun Ψ => stateSlice hlam (stateKeyBits hlam z) (g Ψ) := by
              have hc : Continuous (stateSlice hlam (stateKeyBits hlam z)) :=
                (stateSlice hlam (stateKeyBits hlam z)).continuous_of_finiteDimensional
              exact hc.measurable.comp hg
            have hsw := hmeas_swap lam (fun Ψ => Ψ ⟨lam, stateKeyBits hlam z⟩) _
              (measurable_pi_apply _) hslice
            exact ((continuous_apply (stateTargetBits hlam z)).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin (lam + 1) → Bool => ℂ))).measurable.comp hsw
          · simp only [hz0, hz1, hodd, ↓reduceDIte]
            exact ((continuous_apply z).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin m → Bool => ℂ))).measurable.comp hg
    · simp_rw [kretschmerOracleFun_of_lt_three C _ h3]
      exact hg
  have hmeas_applyOracle : ∀ (W : ℕ) (ws : List ℕ) (g : StateSpace → Qubits W), Measurable g →
      Measurable fun Ψ => applyOracle (kretschmerOracle C Ψ) W ws (g Ψ) := by
    intro W ws g hg
    by_cases hvalid : ws.Nodup ∧ ∀ i ∈ ws, i < W
    · simp_rw [applyOracle_eq_of_nodup_lt _ hvalid.1 hvalid.2]
      set emb : Fin ws.length ↪ Fin W := wiresEmb ws hvalid.1 hvalid.2
      have hfun_eq : (fun Ψ : StateSpace =>
            (PlacedGate.mk ws.length (kretschmerOracle C Ψ ws.length) emb).eval (g Ψ)) =
          fun Ψ => WithLp.toLp 2 fun y =>
            ∑ x' : Fin W → Bool,
              (if ∀ j, (¬∃ i, emb i = j) → y j = x' j then
                (unitaryEquiv (kretschmerOracle C Ψ ws.length) (ket (x' ∘ emb))).ofLp (y ∘ emb)
              else 0) * (g Ψ).ofLp x' := by
        funext Ψ
        ext y
        simp only [PlacedGate.eval, PlacedGate.matrix, unitaryEquiv_apply, Matrix.mulVec,
          dotProduct, place_apply]
        refine Finset.sum_congr rfl fun x' _ => ?_
        congr 1
        split_ifs
        · exact kretschmerOracle_matrix_apply C Ψ ws.length (y ∘ emb) (x' ∘ emb)
        · rfl
      rw [hfun_eq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin W → Bool => ℂ)).measurable.comp ?_
      refine measurable_pi_iff.mpr fun y => ?_
      refine Finset.measurable_sum Finset.univ fun x' _ => Measurable.mul ?_ ?_
      · by_cases hoff : ∀ j : Fin W, (¬∃ i, emb i = j) → y j = x' j
        · simp_rw [ite_eq_left hoff]
          exact ((continuous_apply (y ∘ emb)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin ws.length → Bool => ℂ))).measurable.comp
            (hmeas_oracle_apply ws.length (fun _ => ket (x' ∘ emb)) measurable_const)
        · simp_rw [ite_eq_right hoff]
          exact measurable_const
      · exact ((continuous_apply x').comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin W → Bool => ℂ))).measurable.comp hg
    · simp_rw [applyOracle_eq_refl_of_not _ hvalid]
      exact hg
  intro t
  induction t with
  | zero =>
    intro h
    simp_rw [QPTAlgorithm.evalBranch_zero]
    exact measurable_const
  | succ t ih =>
    intro h
    simp_rw [QPTAlgorithm.evalBranch_succ]
    have hg := ih fun i => h i.castSucc
    cases A.stepOp (x, List.ofFn fun i : Fin t => h i.castSucc) with
    | gate g =>
      cases h (Fin.last t)
      · simp only [QPTAlgorithm.stepBranch_gate, ↓reduceIte]
        exact (applyPhaseGate (A.width x.length) g).continuous.measurable.comp hg
      · simp only [QPTAlgorithm.stepBranch_gate, Bool.true_eq_false, ↓reduceIte]
        exact measurable_const
    | oracle ws =>
      cases h (Fin.last t)
      · simp only [QPTAlgorithm.stepBranch_oracle, ↓reduceIte]
        exact hmeas_applyOracle (A.width x.length) ws _ hg
      · simp only [QPTAlgorithm.stepBranch_oracle, Bool.true_eq_false, ↓reduceIte]
        exact measurable_const
    | measure wire =>
      simp only [QPTAlgorithm.stepBranch_measure]
      exact (projectWire (A.width x.length) wire (h (Fin.last t))).continuous_of_finiteDimensional
        |>.measurable.comp hg
    | noop =>
      cases h (Fin.last t)
      · simp only [QPTAlgorithm.stepBranch_noop, ↓reduceIte]; exact hg
      · simp only [QPTAlgorithm.stepBranch_noop, Bool.true_eq_false, ↓reduceIte]
        exact measurable_const

theorem measurable_acceptProb_kretschmerOracle (A : QPTAlgorithm) (C : List Bool → Bool)
    (x : List Bool) (ψ : Qubits (A.qWidth x.length)) :
    Measurable fun Ψ : StateSpace => A.acceptProb (kretschmerOracle C Ψ) x ψ := by
  simp_rw [QPTAlgorithm.acceptProb_eq_sum]
  refine Finset.measurable_sum Finset.univ fun h _ => ?_
  by_cases hb : (A.finish (x, List.ofFn h)).headD false = true
  · simp only [hb, ↓reduceIte]
    exact (continuous_norm.pow 2).measurable.comp
      (measurable_evalBranch_kretschmerOracle A C x ψ (A.steps x.length) h)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact measurable_const

theorem measurable_maxAcceptProb_kretschmerOracle (V : QPTAlgorithm) (C : List Bool → Bool)
    (x : List Bool) :
    Measurable fun Ψ : StateSpace => maxAcceptProb V (kretschmerOracle C Ψ) x := by
  let S := {ψ : Qubits (V.qWidth x.length) // ‖ψ‖ = 1}
  have hne : Nonempty S := ⟨⟨zeroKet _, norm_zeroKet _⟩⟩
  let seq : ℕ → S := TopologicalSpace.denseSeq S
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq S
  have heq : (fun Ψ : StateSpace => maxAcceptProb V (kretschmerOracle C Ψ) x) =
      fun Ψ => ⨆ i : ℕ, V.acceptProb (kretschmerOracle C Ψ) x (seq i).1 := by
    funext Ψ
    refine le_antisymm ?_ ?_
    · refine maxAcceptProb_le V (kretschmerOracle C Ψ) x fun ψ hψ => ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hdense ⟨ψ, hψ⟩ (ε / 2) (by linarith)
      rw [Subtype.dist_eq, dist_eq_norm] at hi
      have hlip := V.abs_acceptProb_input_sub_le (kretschmerOracle C Ψ) x hψ (seq i).2
      have hbdd : BddAbove (Set.range fun j : ℕ =>
          V.acceptProb (kretschmerOracle C Ψ) x (seq j).1) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; exact V.acceptProb_le_one _ _ (seq j).2⟩
      have hle_sup : V.acceptProb (kretschmerOracle C Ψ) x (seq i).1 ≤
          ⨆ j : ℕ, V.acceptProb (kretschmerOracle C Ψ) x (seq j).1 := le_ciSup hbdd i
      linarith [(abs_sub_le_iff.mp hlip).1]
    · refine ciSup_le fun i => acceptProb_le_maxAcceptProb V (kretschmerOracle C Ψ) x (seq i).2
  rw [heq]
  exact Measurable.iSup fun i => measurable_acceptProb_kretschmerOracle V C x (seq i).1

/-! ### Empirical state reconstruction and stratified classical oracle -/

/-- Flat index of `(lam, k, z, isImag)` in the rectangular tomography grid of cutoff `M`. -/
def tomographyCoordIdx (M lam : ℕ) (k z : Fin lam → Bool) (isImag : Bool) : ℕ :=
  let D := 2 ^ M
  (((lam * D + bitsToNat (List.ofFn k)) * D + bitsToNat (List.ofFn z)) * 2) +
    if isImag then 1 else 0

theorem tomographyCoordIdx_eq (M lam : ℕ) (k z : Fin lam → Bool) (isImag : Bool) :
    tomographyCoordIdx M lam k z isImag =
      (((lam * 2 ^ M + bitsToNat (List.ofFn k)) * 2 ^ M + bitsToNat (List.ofFn z)) * 2) +
        if isImag then 1 else 0 := by
  rfl

/-- Total number of coordinates in the rectangular tomography grid of cutoff `M`. -/
def tomographyNumCoords (M : ℕ) : ℕ :=
  2 * M * 2 ^ M * 2 ^ M

theorem tomographyNumCoords_eq (M : ℕ) :
    tomographyNumCoords M = 2 * M * 2 ^ M * 2 ^ M := by
  rfl

theorem tomographyCoordIdx_lt {M lam : ℕ} (hlam : lam < M) (k z : Fin lam → Bool)
    (isImag : Bool) :
    tomographyCoordIdx M lam k z isImag < tomographyNumCoords M := by
  unfold tomographyCoordIdx tomographyNumCoords
  set D := 2 ^ M
  have hk : bitsToNat (List.ofFn k) < D := by
    have h1 := bitsToNat_lt_two_pow (List.ofFn k)
    rw [List.length_ofFn] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlam.le)
  have hz : bitsToNat (List.ofFn z) < D := by
    have h1 := bitsToNat_lt_two_pow (List.ofFn z)
    rw [List.length_ofFn] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlam.le)
  have h1 : lam * D + bitsToNat (List.ofFn k) + 1 ≤ M * D := by
    have : (lam + 1) * D ≤ M * D := Nat.mul_le_mul_right D hlam
    nlinarith
  have h2 : (lam * D + bitsToNat (List.ofFn k)) * D + bitsToNat (List.ofFn z) + 1 ≤
      M * D * D := by
    have : (lam * D + bitsToNat (List.ofFn k) + 1) * D ≤ M * D * D :=
      Nat.mul_le_mul_right D h1
    nlinarith
  cases isImag <;> simp <;> nlinarith

/-- Reconstruct an unnormalized `lam`-qubit state from empirical Hadamard-test counts `counts`
out of `R` repetitions per coordinate. -/
noncomputable def approxRawState (M R : ℕ) (counts : List ℕ) (lam : ℕ) (k : Fin lam → Bool) :
    Qubits lam :=
  WithLp.toLp 2 fun z =>
    let cRe : ℝ := (counts.getD (tomographyCoordIdx M lam k z false) 0 : ℝ)
    let cIm : ℝ := (counts.getD (tomographyCoordIdx M lam k z true) 0 : ℝ)
    (((2 * cRe - (R : ℝ)) / (R : ℝ) : ℝ) : ℂ) +
      (((2 * cIm - (R : ℝ)) / (R : ℝ) : ℝ) : ℂ) * Complex.I

theorem approxRawState_ofLp (M R : ℕ) (counts : List ℕ) (lam : ℕ) (k z : Fin lam → Bool) :
    (approxRawState M R counts lam k).ofLp z =
      (((2 * (counts.getD (tomographyCoordIdx M lam k z false) 0 : ℝ) - (R : ℝ)) /
          (R : ℝ) : ℝ) : ℂ) +
        (((2 * (counts.getD (tomographyCoordIdx M lam k z true) 0 : ℝ) - (R : ℝ)) /
            (R : ℝ) : ℝ) : ℂ) * Complex.I := by
  rfl

/-- Normalized reconstructed state for `(lam, k)`. -/
noncomputable def approxState (M R : ℕ) (counts : List ℕ) (lam : ℕ) (k : Fin lam → Bool) :
    Qubits lam :=
  normalizeQubits lam (approxRawState M R counts lam k)

theorem approxState_eq (M R : ℕ) (counts : List ℕ) (lam : ℕ) (k : Fin lam → Bool) :
    approxState M R counts lam k = normalizeQubits lam (approxRawState M R counts lam k) := by
  rfl

theorem norm_approxState (M R : ℕ) (counts : List ℕ) (lam : ℕ) (k : Fin lam → Bool) :
    ‖approxState M R counts lam k‖ = 1 :=
  norm_normalizeQubits lam _

/-- Elementary Hilbert-space normalization stability: if `‖ψ‖ = 1` and `‖v - ψ‖ < 1`, then
`‖normalizeQubits lam v - ψ‖ ≤ 2 * ‖v - ψ‖`. -/
theorem norm_normalizeQubits_sub_unit_le {lam : ℕ} {v ψ : Qubits lam}
    (hψ : ‖ψ‖ = 1) (hlt : ‖v - ψ‖ < 1) :
    ‖normalizeQubits lam v - ψ‖ ≤ 2 * ‖v - ψ‖ := by
  have hv0 : ‖v‖ ≠ 0 := by
    intro h0
    have : ‖v - ψ‖ = 1 := by
      rw [norm_eq_zero.mp h0, zero_sub, norm_neg, hψ]
    linarith
  rw [normalizeQubits_of_norm_ne_zero hv0]
  have htri : ‖(‖v‖⁻¹ : ℂ) • v - ψ‖ ≤ ‖(‖v‖⁻¹ : ℂ) • v - v‖ + ‖v - ψ‖ := by
    have heq : (‖v‖⁻¹ : ℂ) • v - ψ = ((‖v‖⁻¹ : ℂ) • v - v) + (v - ψ) := by abel
    rw [heq]
    exact norm_add_le _ _
  have h1 : ‖(‖v‖⁻¹ : ℂ) • v - v‖ = |1 - ‖v‖| := by
    have heq : (‖v‖⁻¹ : ℂ) • v - v = (((‖v‖⁻¹ - 1 : ℝ) : ℂ)) • v := by
      push_cast; rw [sub_smul, one_smul]
    calc ‖(‖v‖⁻¹ : ℂ) • v - v‖
        = |‖v‖⁻¹ - 1| * ‖v‖ := by rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ = |‖v‖⁻¹ - 1| * |‖v‖| := by rw [abs_of_nonneg (norm_nonneg v)]
      _ = |(‖v‖⁻¹ - 1) * ‖v‖| := (abs_mul _ _).symm
      _ = |1 - ‖v‖| := by rw [sub_mul, inv_mul_cancel₀ hv0, one_mul]
  have h2 : |1 - ‖v‖| ≤ ‖v - ψ‖ := by
    rw [← hψ, abs_sub_comm]
    exact abs_norm_sub_norm_le v ψ
  linarith

/-- Build a full `StateSpace` using `Φ_low` for `p.1 < M` and `Ψ_high` on `highIdxFinset M W`
(and `zeroKet` elsewhere). -/
noncomputable def mergeStateSpace (M W : ℕ) (Φ_low : StateSpace)
    (Ψ_high : (p : highIdxFinset M W) → Qubits p.1.1) : StateSpace := fun p =>
  if p.1 < M then Φ_low p
  else if h : p ∈ highIdxFinset M W then Ψ_high ⟨p, h⟩
  else zeroKet p.1

theorem mergeStateSpace_apply (M W : ℕ) (Φ_low : StateSpace)
    (Ψ_high : (p : highIdxFinset M W) → Qubits p.1.1) (p : StateIdx) :
    mergeStateSpace M W Φ_low Ψ_high p =
      if p.1 < M then Φ_low p
      else if h : p ∈ highIdxFinset M W then Ψ_high ⟨p, h⟩
      else zeroKet p.1 := by
  rfl

theorem measurable_mergeStateSpace (M W : ℕ) (Φ_low : StateSpace) :
    Measurable (mergeStateSpace M W Φ_low) := by
  refine measurable_pi_iff.mpr fun p => ?_
  unfold mergeStateSpace
  split_ifs with h1 h2
  · exact measurable_const
  · exact measurable_pi_apply (⟨p, h2⟩ : highIdxFinset M W)
  · exact measurable_const

theorem mergeStateSpace_eq_of_mem_active {M W : ℕ} (Ψ : StateSpace) {p : StateIdx}
    (hp : p ∈ activeIdxFinset W) :
    mergeStateSpace M W Ψ (fun q => Ψ q.1) p = Ψ p := by
  unfold mergeStateSpace
  by_cases hlt : p.1 < M
  · simp [hlt]
  · have hmem : p ∈ highIdxFinset M W :=
      mem_highIdxFinset.mpr ⟨by omega, mem_activeIdxFinset.mp hp⟩
    simp [hlt, hmem]

/-- A trivial zero-step `QPTAlgorithm` witnessing `Nonempty QPTAlgorithm`. -/
def trivialQPTAlgorithm : QPTAlgorithm where
  width _ := 0
  qWidth _ := 0
  steps _ := 0
  stepOp _ := QOp.noop
  finish _ := []
  computableInPolyTime_width := ComputableInPolyTime.const 0
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := ComputableInPolyTime.const 0
  computableInPolyTime_stepOp := ComputableInPolyTime.const QOp.noop
  computableInPolyTime_finish := ComputableInPolyTime.const []
  qWidth_le_width _ := le_rfl

instance instNonemptyQPTAlgorithm : Nonempty QPTAlgorithm :=
  ⟨trivialQPTAlgorithm⟩

/-- Fixed surjection `ℕ → QPTAlgorithm` obtained from `Countable QPTAlgorithm`. -/
noncomputable def decodeQPT : ℕ → QPTAlgorithm :=
  Classical.choose (exists_surjective_nat QPTAlgorithm)

theorem surjective_decodeQPT : Function.Surjective decodeQPT :=
  Classical.choose_spec (exists_surjective_nat QPTAlgorithm)

/-- Structured query passed to Kretschmer's classical oracle `C`:
`(((vCode, x), (M_cut, R_rep)), (counts, pad))`. -/
abbrev KretschmerQuery := ((ℕ × List Bool) × (ℕ × ℕ)) × (List ℕ × List Bool)

/-- Canonical polynomial-time binary encoding of `KretschmerQuery`. -/
def encKretschmerQuery : KretschmerQuery ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encBits) (encPair encUnary encUnary))
    (encPair (encList encUnary) encBits)

theorem encKretschmerQuery_eq (q : KretschmerQuery) :
    encKretschmerQuery q =
      encPair
        (encPair (encPair encUnary encBits) (encPair encUnary encUnary))
        (encPair (encList encUnary) encBits) q := by
  rfl

/-- Tail-averaged maximal QMA acceptance probability of `V` on `x` with fixed classical oracle `C`,
low-level states `Φ_low`, and Haar-random high-level states on `highIdxFinset M W`. -/
noncomputable def tailAvgMaxAccept (C : List Bool → Bool) (V : QPTAlgorithm) (x : List Bool)
    (M : ℕ) (Φ_low : StateSpace) : ℝ :=
  ∫ Ψ_high,
    maxAcceptProb V (kretschmerOracle C (mergeStateSpace M (V.width x.length) Φ_low Ψ_high)) x
    ∂(Measure.pi fun p : highIdxFinset M (V.width x.length) => haarStateMeasure p.1.1)

theorem tailAvgMaxAccept_eq (C : List Bool → Bool) (V : QPTAlgorithm) (x : List Bool)
    (M : ℕ) (Φ_low : StateSpace) :
    tailAvgMaxAccept C V x M Φ_low =
      ∫ Ψ_high,
        maxAcceptProb V (kretschmerOracle C (mergeStateSpace M (V.width x.length) Φ_low Ψ_high)) x
        ∂(Measure.pi fun p : highIdxFinset M (V.width x.length) => haarStateMeasure p.1.1) := by
  rfl

/-- **Stratified classical oracle** `kretschmerClassicalOracle : List Bool → Bool`, defined by
well-founded strong recursion on query length `q.length`. On a valid encoded query
`(((vCode, x), (M, R)), (counts, pad))` with `V.width x.length ≤ q.length` (so every classical
subquery made by `V` on `x` is strictly shorter than `q`), it returns `true` iff the tail-averaged
maximal acceptance probability of `V` with empirically reconstructed low-level states is at least
`1 / 2`. -/
noncomputable def kretschmerClassicalOracle : List Bool → Bool :=
  WellFounded.fix (measure List.length).wf fun q C_prev =>
    @dite _ (∃ t : KretschmerQuery, encKretschmerQuery t = q) (Classical.propDecidable _)
      (fun h =>
        let t := Classical.choose h
        let V := decodeQPT t.1.1.1
        let x := t.1.1.2
        let M := t.1.2.1
        let R := t.1.2.2
        let counts := t.2.1
        if V.width x.length ≤ q.length then
          let C_trunc : List Bool → Bool := fun q' =>
            if hlt : q'.length < q.length then C_prev q' hlt else false
          let Φ_low : StateSpace := fun p => approxState M R counts p.1 p.2
          @decide ((1 / 2 : ℝ) ≤ tailAvgMaxAccept C_trunc V x M Φ_low) (Classical.propDecidable _)
        else false)
      (fun _ => false)

/-- Exact specification of `kretschmerClassicalOracle` on any well-formed sufficiently padded
query `q = encKretschmerQuery (((vCode, x), (M, R)), (counts, pad))`. -/
theorem kretschmerClassicalOracle_spec (vCode : ℕ) (x : List Bool) (M R : ℕ)
    (counts : List ℕ) (pad : List Bool)
    (hpad : (decodeQPT vCode).width x.length ≤
      (encKretschmerQuery (((vCode, x), (M, R)), (counts, pad))).length) :
    kretschmerClassicalOracle (encKretschmerQuery (((vCode, x), (M, R)), (counts, pad))) =
      @decide
        ((1 / 2 : ℝ) ≤
          tailAvgMaxAccept kretschmerClassicalOracle (decodeQPT vCode) x M
            (fun p => approxState M R counts p.1 p.2))
        (Classical.propDecidable _) := by
  let t : KretschmerQuery := (((vCode, x), (M, R)), (counts, pad))
  let q := encKretschmerQuery t
  have hex : ∃ t' : KretschmerQuery, encKretschmerQuery t' = q := ⟨t, rfl⟩
  have ht_eq : Classical.choose hex = t :=
    encKretschmerQuery.injective (Classical.choose_spec hex)
  have hstep : kretschmerClassicalOracle q =
      if (decodeQPT vCode).width x.length ≤ q.length then
        @decide
          ((1 / 2 : ℝ) ≤
            tailAvgMaxAccept
              (fun q' => if q'.length < q.length then kretschmerClassicalOracle q' else false)
              (decodeQPT vCode) x M (fun p => approxState M R counts p.1 p.2))
          (Classical.propDecidable _)
      else false := by
    conv_lhs => unfold kretschmerClassicalOracle
    rw [WellFounded.fix_eq, dite_eq_left hex]
    change (if (decodeQPT (Classical.choose hex).1.1.1).width (Classical.choose hex).1.1.2.length ≤
          q.length then
        @decide ((1 / 2 : ℝ) ≤
          tailAvgMaxAccept
            (fun q' => if q'.length < q.length then kretschmerClassicalOracle q' else false)
            (decodeQPT (Classical.choose hex).1.1.1) (Classical.choose hex).1.1.2
            (Classical.choose hex).1.2.1
            (fun p => approxState (Classical.choose hex).1.2.1 (Classical.choose hex).1.2.2
              (Classical.choose hex).2.1 p.1 p.2))
          (Classical.propDecidable _)
      else false) = _
    rw [ht_eq]
  rw [show kretschmerClassicalOracle (encKretschmerQuery (((vCode, x), (M, R)), (counts, pad))) =
    kretschmerClassicalOracle q from rfl, hstep, ite_eq_left hpad]
  have htail_eq :
      tailAvgMaxAccept
        (fun q' => if q'.length < q.length then kretschmerClassicalOracle q' else false)
        (decodeQPT vCode) x M (fun p => approxState M R counts p.1 p.2) =
      tailAvgMaxAccept kretschmerClassicalOracle (decodeQPT vCode) x M
        (fun p => approxState M R counts p.1 p.2) := by
    unfold tailAvgMaxAccept
    refine integral_congr_ae (Filter.Eventually.of_forall fun Ψ_high => ?_)
    refine maxAcceptProb_congr_oracle (decodeQPT vCode) x fun k hk => ?_
    refine kretschmerOracle_congr_classical _ (hk.trans hpad) fun q' hq' => ?_
    have hq'' : q'.length < q.length := hq'
    simp [hq'']
  rw [htail_eq]

end Papers.arxiv_2402_13324
