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

public import Papers.arxiv_2402_18648.Teleportation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `12 n`-EPR-pair garden-hose upper bound for inner product (Section 5.3)

This module proves the exact quantum garden-hose upper bound for `IP_n` in Section 5.3 of
`arXiv:2402.18648` ("Linear gate bounds against natural functions for position-verification" by
Vahid Asadi, Richard Cleve, Eric Culf, and Alex May), unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2402_18648.gardenHose_ip_upper_bound` (Section 5.3, L1187-1210): for every
  `n : ℕ`, `ipGardenHoseProtocol n` uses `12 n` EPR pairs (`q = 12 n + 1` qubits per side), zero
  round-1 quantum communication, and `C_M ≤ 12 n` pairwise disjoint two-qubit Bell measurements,
  achieving exact `0` purified distance for `IP_n` on all inputs.
* `Papers.arxiv_2402_18648.gardenHose_ip_upper_bound_paper_counts`: verifies both measurement
  counts stated in Section 5.3 (`≤ 24 n` at L1209 and `≤ 30 n` at L1187).
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

section GardenHoseUpperBound

/-- **Theorem (Section 5.3, L1187-1210, nearly matching upper bound for `IP_n`)**:
For every `n : ℕ`, `ipGardenHoseProtocol n` is an exact (`ε = 0`) quantum garden-hose `f`-routing
protocol for `IP_n` with `q = 12 * n + 1` qubits per side (using `12 * n` EPR pairs), zero round-1
quantum communication, and `C_M ≤ 12 * n` (hence `≤ 24 * n` and `≤ 30 * n`) two-qubit Bell
measurements. -/
theorem gardenHose_ip_upper_bound (n : ℕ) :
    (ipGardenHoseProtocol n).q = 12 * n + 1 ∧
    (ipGardenHoseProtocol n).numMeas ≤ 12 * n ∧
    (ipGardenHoseProtocol n).IsCorrect (ipFunc (n := n)) 0 := by
  cases n with
  | zero =>
      refine ⟨rfl, le_rfl, fun x y => ?_⟩
      have h0 : ipFunc x y = false := ipFunc_zero_dim x y
      rw [h0]
      let P := ipGardenHoseProtocol 0
      let 𝒟 : QuantumChannel (BitString 1) Bool :=
        extractWireChannel (0 : Fin 1) 1 (one_mem _)
      refine ⟨fun _ _ => 𝒟, ?_⟩
      let fA : Fin P.cA → Bool × Bool := fun i => Fin.elim0 i
      let fB : Fin P.cB → Bool × Bool := fun i => Fin.elim0 i
      have huniqA (g : Fin P.cA → Bool × Bool) : g = fA := by funext i; exact Fin.elim0 i
      have huniqB (g : Fin P.cB → Bool × Bool) : g = fB := by funext i; exact Fin.elim0 i
      have hsum_eq :
          (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
            (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
              (QuantumChannel.idTensor Bool 𝒟).apply
                (traceOutThird (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2))) =
          (P.outProb (P.alicePairs x) (P.bobPairs y) fA fB : ℂ) •
            (QuantumChannel.idTensor Bool 𝒟).apply
              (traceOutThird (P.condState (P.alicePairs x) (P.bobPairs y) fA fB)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single fA, Finset.sum_eq_single fB]
        · intro g _ hg; exact absurd (huniqB g) hg
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro g _ hg; exact absurd (huniqA g) hg
        · intro h; exact absurd (Finset.mem_univ _) h
      change purifiedDistance
        (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
          (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
            (QuantumChannel.idTensor Bool 𝒟).apply
              (traceOutThird (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
        (pureState bell) ≤ 0
      rw [hsum_eq]
      let ψ₀ : (Wire 1 → Bool) → ℂ := fun s =>
        bell.ofLp (s none, s (some (false, 0))) * (if s (some (true, 0)) = false then 1 else 0)
      let ρ0 : Matrix (Bool × (BitString 1 × BitString 1))
          (Bool × (BitString 1 × BitString 1)) ℂ := P.initState
      have hinit_eq : ρ0 = pureState (WithLp.toLp 2 (ψ₀ ∘ (wireStateEquiv 1).symm)) := by
        ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
        refine (P.initState_apply r₁ r₂ a₁ b₁ a₂ b₂).trans ?_
        change pureState bell (r₁, a₁ 0) (r₂, a₂ 0) *
            pureState (eprResourceVec 0) (fun i : Fin 0 => a₁ ⟨i.1 + 1, by omega⟩, b₁)
              (fun i : Fin 0 => a₂ ⟨i.1 + 1, by omega⟩, b₂) = _
        simp only [pureState_apply, eprResourceVec_apply, Function.comp_apply,
          wireStateEquiv_symm_apply, ψ₀, star_mul']
        have hpe (a b : BitString 1) :
            (∏ x : Fin (12 * 0), bell.ofLp (a ⟨x.1 + 1, by omega⟩, b x.succ)) = 1 :=
          Finset.prod_eq_one fun e _ => Fin.elim0 e
        rw [hpe a₁ b₁, hpe a₂ b₂, star_one]
        exact (by intros; ring : ∀ A B C D : ℂ,
          (A * B) * ((C * 1) * (D * 1)) = (A * C) * (B * D)) _ _ _ _
      have hunnorm : P.unnormState (P.alicePairs x) (P.bobPairs y) fA fB = ρ0 := by
        have hre (M : Matrix (Bool × (BitString 1 × BitString 1))
            (Bool × (BitString 1 × BitString 1)) ℂ) :
            reindex P.fullRouteEquiv P.fullRouteEquiv M = M := by
          ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
        refine (P.unnormState_eq (P.alicePairs x) (P.bobPairs y) fA fB).trans ?_
        have hK : ((1 : Matrix Bool Bool ℂ) ⊗ₖ
            (bellSeqOp 1 (P.alicePairs x) fA ⊗ₖ bellSeqOp 1 (P.bobPairs y) fB)) = 1 := by
          change ((1 : Matrix Bool Bool ℂ) ⊗ₖ
            ((1 : Matrix (BitString 1) (BitString 1) ℂ) ⊗ₖ
              (1 : Matrix (BitString 1) (BitString 1) ℂ))) = 1
          rw [one_kronecker_one, one_kronecker_one]
        change reindex P.fullRouteEquiv P.fullRouteEquiv
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ
              (bellSeqOp 1 (P.alicePairs x) fA ⊗ₖ bellSeqOp 1 (P.bobPairs y) fB)) * ρ0 *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ
              (bellSeqOp 1 (P.alicePairs x) fA ⊗ₖ bellSeqOp 1 (P.bobPairs y) fB))ᴴ) = ρ0
        rw [hre, hK, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      have hprob1 : P.outProb (P.alicePairs x) (P.bobPairs y) fA fB = 1 := by
        refine (P.outProb_eq (P.alicePairs x) (P.bobPairs y) fA fB).trans ?_
        have htr : (P.unnormState (P.alicePairs x) (P.bobPairs y) fA fB).trace =
            P.initState.trace := congrArg Matrix.trace hunnorm
        rw [htr, P.isDensityMatrix_initState.trace_eq_one, Complex.one_re]
      have hcond : P.condState (P.alicePairs x) (P.bobPairs y) fA fB = ρ0 := by
        refine (P.condState_eq (P.alicePairs x) (P.bobPairs y) fA fB).trans ?_
        simp only [hprob1, zero_lt_one, ite_true, inv_one, one_smul]
        exact hunnorm
      rw [hprob1, Complex.ofReal_one, one_smul, hcond, hinit_eq]
      obtain ⟨c, _, happly, htr⟩ := extractWireChannel_of_factor (q := 1) false 0 1
        (one_mem _) bell.ofLp
        (fun r x => by rw [Fintype.sum_bool]; cases x <;> simp)
        ψ₀ (fun s => if s (some (true, 0)) = false then 1 else 0)
        (fun _ => rfl)
        (fun s₁ s₂ hEq => by
          have hm : (some (true, 0) : Wire 1) ∈
              (Finset.univ.erase none).erase (some (false, 0)) := by decide
          dsimp only
          rw [hEq _ hm])
      have hc1 : (c : ℂ) = 1 := by
        rw [← htr, ← hinit_eq]
        exact P.isDensityMatrix_initState.trace_eq_one
      simp only [Bool.false_eq_true, ite_false] at happly
      have hfinal :
          (QuantumChannel.idTensor Bool 𝒟).apply
            (traceOutThird (pureState (WithLp.toLp 2 (ψ₀ ∘ (wireStateEquiv 1).symm)))) =
          pureState bell := by
        change (QuantumChannel.idTensor Bool (extractWireChannel (0 : Fin 1) 1 (one_mem _))).apply
          (traceOutThird (pureState (WithLp.toLp 2 (ψ₀ ∘ (wireStateEquiv 1).symm)))) = _
        rw [happly, hc1, one_smul]
      exact (congrArg (fun ρ => purifiedDistance ρ (pureState bell)) hfinal).trans_le
        (purifiedDistance_self (isDensityMatrix_pureState norm_bell)).le
  | succ m =>
      refine ⟨rfl, by rw [ipGardenHoseProtocol_succ_numMeas]; omega, ?_⟩
      intro x y
      let P := ipGardenHoseProtocol (m + 1)
      let q := 12 * (m + 1) + 1
      let pA : Fin (6 * m + 2) → Fin q × Fin q := ipAlicePairs x
      let pB : Fin (6 * m + 2) → Fin q × Fin q := ipBobPairs y
      -- Construct the exact teleportation chain `pathChain` along the hose graph for `(x, y)`!
      -- For each round `i : Fin (m + 1)`:
      --   Let `r_i := ipPrefix x y i.1 (Nat.le_of_lt i.2)` (parity before round `i`),
      --   `aIn_i := alicePerm (x i) (if r_i then 1 else 0)`,
      --   `bOut_i := bobPerm (y i) aIn_i` (= `alicePerm (x i) (if r_{i+1} then 1 else 0)`).
      let rBit (k : ℕ) (hk : k ≤ m + 1) : Fin 6 := if ipPrefix x y k hk then 1 else 0
      let aIn (i : Fin (m + 1)) : Fin 6 := alicePerm (x i) (rBit i.1 (Nat.le_of_lt i.2))
      let bOut (i : Fin (m + 1)) : Fin 6 := bobPerm (y i) (aIn i)
      have hbOut_eq (i : Fin (m + 1)) :
          bOut i = alicePerm (x i) (rBit (i.1 + 1) i.2) := by
        have hstep : stepPerm (x i) (y i) (rBit i.1 (Nat.le_of_lt i.2)) =
            rBit (i.1 + 1) i.2 := by
          dsimp only [rBit]
          have heq : ipPrefix x y (i.1 + 1) i.2 =
              xor (ipPrefix x y i.1 (Nat.le_of_lt i.2)) (x i && y i) := rfl
          rw [heq]
          cases ipPrefix x y i.1 (Nat.le_of_lt i.2)
          · simp only [Bool.false_eq_true, ite_false, Bool.false_xor]
            exact stepPerm_apply_zero _ _
          · simp only [ite_true, Bool.true_xor]
            rw [stepPerm_apply_one]
            cases (x i && y i) <;> rfl
        have hinv := alicePerm_mul_self (x i)
        calc
          bOut i = (alicePerm (x i) * alicePerm (x i)) (bobPerm (y i) (aIn i)) := by
                rw [hinv]; rfl
          _ = alicePerm (x i) (stepPerm (x i) (y i) (rBit i.1 (Nat.le_of_lt i.2))) := by
                simp [stepPerm_eq, aIn, Equiv.Perm.mul_apply]
          _ = alicePerm (x i) (rBit (i.1 + 1) i.2) := by rw [hstep]
      have haIn0_eq : aIn ⟨0, Nat.succ_pos m⟩ = 0 ∨ aIn ⟨0, Nat.succ_pos m⟩ = 2 := by
        simp only [aIn, rBit, ipPrefix_zero, Bool.false_eq_true, ite_false]
        cases x ⟨0, Nat.succ_pos m⟩ <;> decide
      have haIn0_ne5 : aIn ⟨0, Nat.succ_pos m⟩ ≠ 5 := by
        rcases haIn0_eq with h | h <;> (rw [h]; decide)
      -- Identify the exact measurement index in `P.alicePairs x` / `P.bobPairs y` for each hop!
      let bobIdx (i : Fin (m + 1)) : Fin (6 * m + 2) :=
        if hi : i.1 = 0 then
          if aIn ⟨0, Nat.succ_pos m⟩ = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        else
          ⟨2 + 6 * (i.1 - 1) + (aIn i).1, by have := (aIn i).2; omega⟩
      let aliceLinkIdx (i : Fin m) : Fin (6 * m + 2) :=
        ⟨2 + 6 * i.1 + (bOut ⟨i.1, by omega⟩).1, by have := (bOut ⟨i.1, by omega⟩).2; omega⟩
      -- Verify each measurement pair matches the expected wires!
      have halice0 : pA ⟨0, by omega⟩ =
          ((0 : Fin q), hoseWire ⟨0, Nat.succ_pos m⟩ false (aIn ⟨0, Nat.succ_pos m⟩)) := by
        dsimp only [pA, aIn, rBit]
        rw [ipAlicePairs_eq, ipPrefix_zero]; rfl
      have halice1 : pA ⟨1, by omega⟩ =
          (hoseWire ⟨m, Nat.lt_succ_self m⟩ true (alicePerm (x ⟨m, Nat.lt_succ_self m⟩) 1),
            hoseWire ⟨0, Nat.succ_pos m⟩ false 5) := by
        dsimp only [pA]; rw [ipAlicePairs_eq]; rfl
      have haliceLink (i : Fin m) : pA (aliceLinkIdx i) =
          (hoseWire ⟨i.1, by omega⟩ true (bOut ⟨i.1, by omega⟩),
            hoseWire ⟨i.1 + 1, by omega⟩ false (aIn ⟨i.1 + 1, by omega⟩)) := by
        have hne0 : (aliceLinkIdx i).1 ≠ 0 := by dsimp only [aliceLinkIdx]; omega
        have hne1 : (aliceLinkIdx i).1 ≠ 1 := by dsimp only [aliceLinkIdx]; omega
        dsimp only [pA]; rw [ipAlicePairs_eq]; simp only [hne0, hne1, ↓reduceDIte]
        have hdiv : (aliceLinkIdx i).1 - 2 = 6 * i.1 + (bOut ⟨i.1, by omega⟩).1 := by
          dsimp only [aliceLinkIdx]; omega
        have hq6 : ((aliceLinkIdx i).1 - 2) / 6 = i.1 := by
          rw [hdiv]; have := (bOut ⟨i.1, by omega⟩).2; omega
        have hr6 : ((aliceLinkIdx i).1 - 2) % 6 = (bOut ⟨i.1, by omega⟩).1 := by
          rw [hdiv]; have := (bOut ⟨i.1, by omega⟩).2; omega
        have hk_eq : (⟨((aliceLinkIdx i).1 - 2) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) =
            bOut ⟨i.1, by omega⟩ := Fin.ext hr6
        rw [show (⟨(⟨((aliceLinkIdx i).1 - 2) / 6, by omega⟩ : Fin m).1, by omega⟩ : Fin (m + 1)) =
            ⟨i.1, by omega⟩ from Fin.ext (by dsimp only; exact hq6),
          show (⟨(⟨((aliceLinkIdx i).1 - 2) / 6, by omega⟩ : Fin m).1 + 1,
            by omega⟩ : Fin (m + 1)) =
            ⟨i.1 + 1, by omega⟩ from Fin.ext (by dsimp only; omega), hk_eq]
        congr 1
        rw [hbOut_eq ⟨i.1, by omega⟩]
        have hinv := alicePerm_mul_self (x ⟨i.1, by omega⟩)
        have hperm : (alicePerm (x ⟨i.1 + 1, by omega⟩) * alicePerm (x ⟨i.1, by omega⟩))
            (alicePerm (x ⟨i.1, by omega⟩) (rBit (i.1 + 1) (by omega))) =
            alicePerm (x ⟨i.1 + 1, by omega⟩) (rBit (i.1 + 1) (by omega)) := by
          change alicePerm (x ⟨i.1 + 1, by omega⟩)
            ((alicePerm (x ⟨i.1, by omega⟩) * alicePerm (x ⟨i.1, by omega⟩))
              (rBit (i.1 + 1) (by omega))) = _
          rw [hinv]; rfl
        rw [hperm]
      have hbobIdx (i : Fin (m + 1)) : pB (bobIdx i) =
          (hoseWire i false (aIn i), hoseWire i true (bOut i)) := by
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext hi
          subst hi0
          simp only [bobIdx, ↓reduceDIte]
          rcases haIn0_eq with h0 | h2
          · simp only [h0, ite_true, pB, bOut]; rw [ipBobPairs_eq]; rfl
          · have h2ne0 : (2 : Fin 6) ≠ 0 := by decide
            simp only [h2, h2ne0, ite_false, pB, bOut]; rw [ipBobPairs_eq]; rfl
        · have hne0 : (bobIdx i).1 ≠ 0 := by dsimp only [bobIdx]; simp only [hi, ↓reduceDIte]; omega
          have hne1 : (bobIdx i).1 ≠ 1 := by dsimp only [bobIdx]; simp only [hi, ↓reduceDIte]; omega
          dsimp only [pB]; rw [ipBobPairs_eq]; simp only [hne0, hne1, ↓reduceDIte]
          have hdiv : (bobIdx i).1 - 2 = 6 * (i.1 - 1) + (aIn i).1 := by
            dsimp only [bobIdx]; simp only [hi, ↓reduceDIte]; omega
          have hq6 : ((bobIdx i).1 - 2) / 6 = i.1 - 1 := by
            rw [hdiv]; have := (aIn i).2; omega
          have hr6 : ((bobIdx i).1 - 2) % 6 = (aIn i).1 := by
            rw [hdiv]; have := (aIn i).2; omega
          have hi1 : (⟨((bobIdx i).1 - 2) / 6 + 1, by omega⟩ : Fin (m + 1)) = i :=
            Fin.ext (by dsimp only; rw [hq6]; omega)
          have hk : (⟨((bobIdx i).1 - 2) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = aIn i :=
            Fin.ext hr6
          rw [show (⟨(⟨((bobIdx i).1 - 2) / 6, by omega⟩ : Fin m).1 + 1, by omega⟩ : Fin (m + 1)) =
              i from hi1, hk]
      -- Pairwise disjointness of all `6 * m + 2` Alice pairs and all `6 * m + 2` Bob pairs!
      have halice_disj {idx₁ idx₂ : Fin (6 * m + 2)} (hne : idx₁ ≠ idx₂) :
          (pA idx₁).1 ≠ (pA idx₂).1 ∧ (pA idx₁).1 ≠ (pA idx₂).2 ∧
          (pA idx₁).2 ≠ (pA idx₂).1 ∧ (pA idx₁).2 ≠ (pA idx₂).2 := by
        have hval_ne : idx₁.1 ≠ idx₂.1 := fun h => hne (Fin.ext h)
        dsimp only [pA]; rw [ipAlicePairs_eq, ipAlicePairs_eq]; dsimp only
        have hft : true ≠ false := by decide
        split_ifs with h10 h20 h21 h11 h20' h21' h20'' h21''
        · omega
        · refine ⟨(hoseWire_ne_zero _ _ _).symm, (hoseWire_ne_zero _ _ _).symm,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1, fun h => ?_⟩
          have hk := (hoseWire_injective h).2.2
          cases hx0 : x ⟨0, Nat.succ_pos m⟩ <;> (rw [hx0] at hk; exact absurd hk (by decide))
        · refine ⟨(hoseWire_ne_zero _ _ _).symm, (hoseWire_ne_zero _ _ _).symm,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1, fun h => ?_⟩
          have ⟨hi, _, _⟩ := hoseWire_injective h
          have := congrArg Fin.val hi; simp at this
        · refine ⟨hoseWire_ne_zero _ _ _, fun h => hft (hoseWire_injective h).2.1,
            hoseWire_ne_zero _ _ _, fun h => ?_⟩
          have hk := (hoseWire_injective h).2.2
          cases hx0 : x ⟨0, Nat.succ_pos m⟩ <;> (rw [hx0] at hk; exact absurd hk (by decide))
        · omega
        · refine ⟨fun h => ?_, fun h => hft (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1, fun h => ?_⟩
          · have ⟨hi, _, _⟩ := hoseWire_injective h
            have := congrArg Fin.val hi; simp at this; omega
          · have ⟨hi, _, _⟩ := hoseWire_injective h
            have := congrArg Fin.val hi; simp at this
        · refine ⟨hoseWire_ne_zero _ _ _, fun h => hft (hoseWire_injective h).2.1,
            hoseWire_ne_zero _ _ _, fun h => ?_⟩
          have ⟨hi, _, _⟩ := hoseWire_injective h
          have := congrArg Fin.val hi; simp at this
        · refine ⟨fun h => ?_, fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1, fun h => ?_⟩
          · have ⟨hi, _, _⟩ := hoseWire_injective h
            have := congrArg Fin.val hi; simp at this; omega
          · have ⟨hi, _, _⟩ := hoseWire_injective h
            have := congrArg Fin.val hi; simp at this
        · refine ⟨fun h => ?_, fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1, fun h => ?_⟩
          · have ⟨hi, _, hk⟩ := hoseWire_injective h
            have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hk
            simp at h1 h2; omega
          · have ⟨hi, _, hk⟩ := hoseWire_injective h
            have h1 := congrArg Fin.val hi; simp at h1
            have hi0 : (⟨(idx₁.1 - 2) / 6, by omega⟩ : Fin (m + 1)) =
                ⟨(idx₂.1 - 2) / 6, by omega⟩ := Fin.ext (by omega)
            have hi1 : (⟨(idx₁.1 - 2) / 6 + 1, by omega⟩ : Fin (m + 1)) =
                ⟨(idx₂.1 - 2) / 6 + 1, by omega⟩ := Fin.ext (by omega)
            rw [hi0, hi1] at hk
            have hkeq := Equiv.injective _ hk
            have h2 := congrArg Fin.val hkeq
            simp at h2; omega
      have hbob_disj {idx₁ idx₂ : Fin (6 * m + 2)} (hne : idx₁ ≠ idx₂) :
          (pB idx₁).1 ≠ (pB idx₂).1 ∧ (pB idx₁).1 ≠ (pB idx₂).2 ∧
          (pB idx₁).2 ≠ (pB idx₂).1 ∧ (pB idx₁).2 ≠ (pB idx₂).2 := by
        have hval_ne : idx₁.1 ≠ idx₂.1 := fun h => hne (Fin.ext h)
        dsimp only [pB]; rw [ipBobPairs_eq, ipBobPairs_eq]; dsimp only
        split_ifs with h10 h20 h21 h11 h20' h21' h20'' h21''
        · omega
        · refine ⟨fun h => (by decide : (0 : Fin 6) ≠ 2) (hoseWire_injective h).2.2,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => (by decide : (0 : Fin 6) ≠ 2) (Equiv.injective _ (hoseWire_injective h).2.2)⟩
        · refine ⟨fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this⟩
        · refine ⟨fun h => (by decide : (2 : Fin 6) ≠ 0) (hoseWire_injective h).2.2,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => (by decide : (2 : Fin 6) ≠ 0) (Equiv.injective _ (hoseWire_injective h).2.2)⟩
        · omega
        · refine ⟨fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this⟩
        · refine ⟨fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this⟩
        · refine ⟨fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this,
            fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1,
            fun h => by have := congrArg Fin.val (hoseWire_injective h).1; simp at this⟩
        · refine ⟨fun h => ?_, fun h => Bool.false_ne_true (hoseWire_injective h).2.1,
            fun h => Bool.false_ne_true.symm (hoseWire_injective h).2.1, fun h => ?_⟩
          · have ⟨hi, _, hk⟩ := hoseWire_injective h
            have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hk
            simp at h1 h2; omega
          · have ⟨hi, _, hk⟩ := hoseWire_injective h
            have h1 := congrArg Fin.val hi; simp at h1
            have hi1 : (⟨(idx₁.1 - 2) / 6 + 1, by omega⟩ : Fin (m + 1)) =
                ⟨(idx₂.1 - 2) / 6 + 1, by omega⟩ := Fin.ext (by omega)
            rw [hi1] at hk
            have hkeq := Equiv.injective _ hk
            have h2 := congrArg Fin.val hkeq
            simp at h2; omega
      -- Helper: any two pairwise-disjoint lists of Bell measurements that are permutations of each
      -- other give the exact same `wireBellSeq` action!
      have hperm_seq : ∀ {l₁ l₂ : List ((Wire q × Wire q) × (Bool × Bool))},
          l₁.Perm l₂ →
          l₁.Pairwise (fun e₁ e₂ =>
            e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2) →
          ∀ φ, wireBellSeq q l₁ φ = wireBellSeq q l₂ φ := by
        intro l₁ l₂ hperm
        induction hperm with
        | nil => intro _ _; rfl
        | cons hd _ ih =>
            intro hpw φ
            exact ih (List.pairwise_cons.mp hpw).2 _
        | swap e₂ e₁ tl =>
            intro hpw φ
            have h12 := (List.pairwise_cons.mp hpw).1 e₂ (List.mem_cons_self ..)
            rw [wireBellSeq_cons, wireBellSeq_cons, wireBellSeq_cons, wireBellSeq_cons,
              wireBellProj_comm h12.1 h12.2.1 h12.2.2.1 h12.2.2.2]
        | trans h12 h23 ih12 ih23 =>
            intro hpw φ
            have hpw2 := (h12.pairwise_iff (fun {a b} h =>
              ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩)).mp hpw
            exact (ih12 hpw φ).trans (ih23 hpw2 φ)
      -- Express `bellSeqOp` of `pA` and `pB` via `wireBellSeq`.
      let mkA (oA : Fin (6 * m + 2) → Bool × Bool) (idx : Fin (6 * m + 2)) :
          (Wire q × Wire q) × (Bool × Bool) :=
        ((some (false, (pA idx).1), some (false, (pA idx).2)), oA idx)
      let mkB (oB : Fin (6 * m + 2) → Bool × Bool) (idx : Fin (6 * m + 2)) :
          (Wire q × Wire q) × (Bool × Bool) :=
        ((some (true, (pB idx).1), some (true, (pB idx).2)), oB idx)
      let allMeas (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          List ((Wire q × Wire q) × (Bool × Bool)) :=
        (List.finRange (6 * m + 2)).map (mkA oA) ++ (List.finRange (6 * m + 2)).map (mkB oB)
      -- `allMeas` is pairwise disjoint!
      have hallMeas_pw (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          (allMeas oA oB).Pairwise (fun e₁ e₂ =>
            e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2) := by
        dsimp only [allMeas]
        rw [List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_map]
          refine (List.nodup_finRange _).imp_of_mem fun {i₁ i₂} _ _ hne => ?_
          obtain ⟨h1, h2, h3, h4⟩ := halice_disj hne
          exact ⟨by simp [mkA, h1], by simp [mkA, h2], by simp [mkA, h3], by simp [mkA, h4]⟩
        · rw [List.pairwise_map]
          refine (List.nodup_finRange _).imp_of_mem fun {i₁ i₂} _ _ hne => ?_
          obtain ⟨h1, h2, h3, h4⟩ := hbob_disj hne
          exact ⟨by simp [mkB, h1], by simp [mkB, h2], by simp [mkB, h3], by simp [mkB, h4]⟩
        · intro e₁ he₁ e₂ he₂
          rcases List.mem_map.mp he₁ with ⟨_, _, rfl⟩
          rcases List.mem_map.mp he₂ with ⟨_, _, rfl⟩
          simp [mkA, mkB]
      -- Initial state vector `ψ₀` on `Wire q → Bool`.
      let ψ₀ : (Wire q → Bool) → ℂ := fun s =>
        bell.ofLp (s none, s (some (false, 0))) *
          ((if s (some (true, 0)) = false then (1 : ℂ) else 0) *
            ∏ e : Fin (12 * (m + 1)), bell.ofLp (s (some (false, e.succ)), s (some (true, e.succ))))
      let ρ0 : Matrix (Bool × (BitString q × BitString q))
          (Bool × (BitString q × BitString q)) ℂ := P.initState
      have hinit_eq : ρ0 = pureState (WithLp.toLp 2 (ψ₀ ∘ (wireStateEquiv q).symm)) := by
        ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
        refine (P.initState_apply r₁ r₂ a₁ b₁ a₂ b₂).trans ?_
        change pureState bell (r₁, a₁ 0) (r₂, a₂ 0) *
            pureState (eprResourceVec (m + 1)) (fun i : Fin (12 * (m + 1)) => a₁ i.succ, b₁)
              (fun i : Fin (12 * (m + 1)) => a₂ i.succ, b₂) = _
        simp only [pureState_apply, eprResourceVec_apply, Function.comp_apply,
          wireStateEquiv_symm_apply, ψ₀, star_mul']
        exact (by intros; ring : ∀ A B C D E F : ℂ,
          (A * B) * ((C * D) * (E * F)) = (A * (C * D)) * (B * (E * F))) _ _ _ _ _ _
      -- Relating `P.unnormState` to `pureState (wireBellSeq q (allMeas oA oB) ψ₀)`!
      have hunnorm_eq (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
          P.unnormState (P.alicePairs x) (P.bobPairs y) oA oB =
            pureState (WithLp.toLp 2
              (wireBellSeq q (allMeas oA oB) ψ₀ ∘ (wireStateEquiv q).symm)) := by
        have hseq_alice : ∀ {c : ℕ} (ps : Fin c → Fin q × Fin q) (os : Fin c → Bool × Bool)
            (φ : (Wire q → Bool) → ℂ),
            (((1 : Matrix Bool Bool ℂ) ⊗ₖ
                (bellSeqOp q ps os ⊗ₖ (1 : Matrix (BitString q) (BitString q) ℂ))) *ᵥ
              (φ ∘ (wireStateEquiv q).symm)) =
            (wireBellSeq q ((List.finRange c).map fun idx =>
              ((some (false, (ps idx).1), some (false, (ps idx).2)), os idx)) φ) ∘
              (wireStateEquiv q).symm := by
          intro c
          induction c with
          | zero =>
              intro ps os φ
              funext p
              simp [bellSeqOp_zero, wireBellSeq_nil]
          | succ c' ihc =>
              intro ps os φ
              have hsplit : ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  (bellSeqOp q ps os ⊗ₖ (1 : Matrix (BitString q) (BitString q) ℂ))) =
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                    (bellSeqOp q (fun k => ps k.succ) (fun k => os k.succ) ⊗ₖ
                      (1 : Matrix (BitString q) (BitString q) ℂ))) *
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                    (bellMeasProj q (ps 0).1 (ps 0).2 (os 0).1 (os 0).2 ⊗ₖ
                      (1 : Matrix (BitString q) (BitString q) ℂ))) := by
                simp only [bellSeqOp_succ, ← mul_kronecker_mul, Matrix.one_mul]
              rw [hsplit, ← mulVec_mulVec]
              have hstep0 :
                  (((1 : Matrix Bool Bool ℂ) ⊗ₖ
                      (bellMeasProj q (ps 0).1 (ps 0).2 (os 0).1 (os 0).2 ⊗ₖ
                        (1 : Matrix (BitString q) (BitString q) ℂ))) *ᵥ
                    (φ ∘ (wireStateEquiv q).symm)) =
                  (wireBellProj q (some (false, (ps 0).1)) (some (false, (ps 0).2))
                    (os 0).1 (os 0).2 φ) ∘ (wireStateEquiv q).symm := by
                funext p
                have h := wireBellProj_alice_eq (ps 0).1 (ps 0).2 (os 0).1 (os 0).2 φ
                  ((wireStateEquiv q).symm p)
                simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
              rw [hstep0, ihc (fun k => ps k.succ) (fun k => os k.succ)]
              rw [List.finRange_succ, List.map_cons, List.map_map]
              rfl
        have hseq_bob : ∀ {c : ℕ} (ps : Fin c → Fin q × Fin q) (os : Fin c → Bool × Bool)
            (φ : (Wire q → Bool) → ℂ),
            (((1 : Matrix Bool Bool ℂ) ⊗ₖ
                ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ bellSeqOp q ps os)) *ᵥ
              (φ ∘ (wireStateEquiv q).symm)) =
            (wireBellSeq q ((List.finRange c).map fun idx =>
              ((some (true, (ps idx).1), some (true, (ps idx).2)), os idx)) φ) ∘
              (wireStateEquiv q).symm := by
          intro c
          induction c with
          | zero =>
              intro ps os φ
              funext p
              simp [bellSeqOp_zero, wireBellSeq_nil]
          | succ c' ihc =>
              intro ps os φ
              have hsplit : ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ bellSeqOp q ps os)) =
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                    ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ
                      bellSeqOp q (fun k => ps k.succ) (fun k => os k.succ))) *
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                    ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ
                      bellMeasProj q (ps 0).1 (ps 0).2 (os 0).1 (os 0).2)) := by
                simp only [bellSeqOp_succ, ← mul_kronecker_mul, Matrix.one_mul]
              rw [hsplit, ← mulVec_mulVec]
              have hstep0 :
                  (((1 : Matrix Bool Bool ℂ) ⊗ₖ
                      ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ
                        bellMeasProj q (ps 0).1 (ps 0).2 (os 0).1 (os 0).2)) *ᵥ
                    (φ ∘ (wireStateEquiv q).symm)) =
                  (wireBellProj q (some (true, (ps 0).1)) (some (true, (ps 0).2))
                    (os 0).1 (os 0).2 φ) ∘ (wireStateEquiv q).symm := by
                funext p
                have h := wireBellProj_bob_eq (ps 0).1 (ps 0).2 (os 0).1 (os 0).2 φ
                  ((wireStateEquiv q).symm p)
                simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
              rw [hstep0, ihc (fun k => ps k.succ) (fun k => os k.succ)]
              rw [List.finRange_succ, List.map_cons, List.map_map]
              rfl
        have hK_mulVec :
            (((1 : Matrix Bool Bool ℂ) ⊗ₖ
                (bellSeqOp q pA oA ⊗ₖ bellSeqOp q pB oB)) *ᵥ
              (ψ₀ ∘ (wireStateEquiv q).symm)) =
            (wireBellSeq q (allMeas oA oB) ψ₀) ∘ (wireStateEquiv q).symm := by
          have hfacK :
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp q pA oA ⊗ₖ bellSeqOp q pB oB)) =
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ bellSeqOp q pB oB)) *
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                (bellSeqOp q pA oA ⊗ₖ (1 : Matrix (BitString q) (BitString q) ℂ))) := by
            simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          rw [hfacK, ← mulVec_mulVec, hseq_alice pA oA ψ₀, hseq_bob pB oB _,
            ← wireBellSeq_append]
        have hpure_mul (K : Matrix (Bool × (BitString q × BitString q))
            (Bool × (BitString q × BitString q)) ℂ)
            (v : EuclideanSpace ℂ (Bool × (BitString q × BitString q))) :
            K * pureState v * Kᴴ = pureState (WithLp.toLp 2 (K *ᵥ v.ofLp)) := by
          ext p₁ p₂
          simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, mulVec, dotProduct,
            star_sum, star_mul']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c₁ _ => by ring
        have hreidx_refl (M : Matrix (Bool × (BitString q × BitString q))
            (Bool × (BitString q × BitString q)) ℂ) :
            reindex P.fullRouteEquiv P.fullRouteEquiv M = M := by
          ext ⟨_, _, _⟩ ⟨_, _, _⟩; rfl
        change reindex P.fullRouteEquiv P.fullRouteEquiv
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp q pA oA ⊗ₖ bellSeqOp q pB oB)) * ρ0 *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp q pA oA ⊗ₖ bellSeqOp q pB oB))ᴴ) = _
        rw [hreidx_refl, hinit_eq, hpure_mul]
        congr 1
        ext p
        exact congrFun hK_mulVec p
      -- Now build the exact simple teleportation path `chain` (2*(m+1) hops if `IP = 0`,
      -- `2*(m+1) + 1` hops if `IP = 1`) and prove that for every outcome `(oA, oB)` the
      -- state factors as `(pauliXZList outs bell.ofLp)(s none, s w_out) * env s`!
      -- Build the base `2 * (m + 1)`-hop chain from `some (false, 0)` to
      -- `some (false, hoseWire ⟨m, _⟩ true (bOut ⟨m, _⟩))`!
      let baseChain (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          List ((Wire q × Wire q) × (Bool × Bool)) :=
        (List.finRange (m + 1)).flatMap fun i =>
          let oEnter : Bool × Bool :=
            if hi : i.1 = 0 then oA ⟨0, by omega⟩ else oA (aliceLinkIdx ⟨i.1 - 1, by omega⟩)
          let e1 : (Wire q × Wire q) × (Bool × Bool) :=
            ((some (false, hoseWire i false (aIn i)),
              some (true, hoseWire i false (aIn i))), oEnter)
          let e2 : (Wire q × Wire q) × (Bool × Bool) :=
            ((some (true, hoseWire i true (bOut i)), some (false, hoseWire i true (bOut i))),
              oB (bobIdx i))
          [e1, e2]
      let baseEPR : List (Fin (12 * (m + 1))) :=
        (List.finRange (m + 1)).flatMap fun i =>
          [hoseIdx i false (aIn i), hoseIdx i true (bOut i)]
      let fullChain (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          List ((Wire q × Wire q) × (Bool × Bool)) :=
        if ipFunc x y then
          baseChain oA oB ++
            [((some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5),
               some (true, hoseWire ⟨0, Nat.succ_pos m⟩ false 5)), oA ⟨1, by omega⟩)]
        else baseChain oA oB
      let fullEPR : List (Fin (12 * (m + 1))) :=
        if ipFunc x y then baseEPR ++ [hoseIdx ⟨0, Nat.succ_pos m⟩ false 5] else baseEPR
      let outWire : Fin q :=
        if ipFunc x y then hoseWire ⟨0, Nat.succ_pos m⟩ false 5
        else hoseWire ⟨m, Nat.lt_succ_self m⟩ true (bOut ⟨m, Nat.lt_succ_self m⟩)
      -- Verify the endpoint of `fullChain` is `some (ipFunc x y, outWire)`!
      have hbase_last (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          (baseChain oA oB).foldl (fun _ e => e.1.2) (some (false, 0)) =
            some (false, hoseWire ⟨m, Nat.lt_succ_self m⟩ true (bOut ⟨m, Nat.lt_succ_self m⟩)) := by
        have hgen : ∀ (l : List (Fin (m + 1))) (cur : Wire q) (hl : l ≠ []),
            (l.flatMap fun i =>
              [((some (false, hoseWire i false (aIn i)), some (true, hoseWire i false (aIn i))),
                  if hi : i.1 = 0 then oA ⟨0, by omega⟩ else oA (aliceLinkIdx ⟨i.1 - 1, by omega⟩)),
               ((some (true, hoseWire i true (bOut i)), some (false, hoseWire i true (bOut i))),
                  oB (bobIdx i))]).foldl (fun _ e => e.1.2) cur =
            some (false, hoseWire (l.getLast hl) true (bOut (l.getLast hl))) := by
          intro l
          induction l with
          | nil => intro _ h; exact absurd rfl h
          | cons a tl ihl =>
              intro cur _
              cases tl with
              | nil => simp
              | cons b tl' =>
                  simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
                    List.getLast_cons (List.cons_ne_nil b tl')]
                  exact ihl (some (false, hoseWire a true (bOut a))) (List.cons_ne_nil b tl')
        have hne : List.finRange (m + 1) ≠ [] := by simp [List.finRange_succ]
        have hlast : (List.finRange (m + 1)).getLast hne = ⟨m, Nat.lt_succ_self m⟩ := by
          rw [List.getLast_eq_getElem]
          simp [List.length_finRange, List.getElem_finRange]
        simpa [baseChain, hlast] using hgen (List.finRange (m + 1)) (some (false, 0)) hne
      have hfull_last (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          (fullChain oA oB).foldl (fun _ e => e.1.2) (some (false, 0)) =
            some (ipFunc x y, outWire) := by
        unfold fullChain outWire
        cases ipFunc x y
        · simp [hbase_last]
        · simp [List.foldl_append, hbase_last]
      -- Verify `Nodup` of all wires along `fullChain`!
      have hfull_nodup (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          (none :: some (false, 0) :: (fullChain oA oB).flatMap fun e => [e.1.1, e.1.2]).Nodup := by
        have hbaseEPR_nd : baseEPR.Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun i _ => ?_, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_false_eq_true, List.nodup_nil, and_true]
            intro h
            exact Bool.false_ne_true (hoseWire_injective (congrArg Fin.succ h)).2.1
          · refine (List.nodup_finRange _).imp_of_mem fun {i₁ i₂} _ _ hne => ?_
            intro e he₁ he₂
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
            rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;>
              exact hne (hoseWire_injective (congrArg Fin.succ h)).1
        have h5_notin : hoseIdx ⟨0, Nat.succ_pos m⟩ false 5 ∉ baseEPR := by
          intro hmem
          rcases List.mem_flatMap.mp hmem with ⟨i, _, hi⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with h | h
          · have ⟨hi0, _, hk⟩ := hoseWire_injective (congrArg Fin.succ h)
            have hi' : i = ⟨0, Nat.succ_pos m⟩ := hi0.symm
            subst hi'
            exact haIn0_ne5 hk.symm
          · exact Bool.false_ne_true (hoseWire_injective (congrArg Fin.succ h)).2.1
        have hfullEPR_nd : fullEPR.Nodup := by
          unfold fullEPR
          split_ifs
          · rw [List.nodup_append]
            exact ⟨hbaseEPR_nd, List.nodup_singleton _, fun a ha b hb => by
              rw [List.mem_singleton] at hb; subst hb; exact fun h => h5_notin (h ▸ ha)⟩
          · exact hbaseEPR_nd
        -- Each EPR index `e ∈ fullEPR` contributes two distinct wires `some (false, e.succ)` and
        -- `some (true, e.succ)` (ordered depending on hop direction), all distinct from `none` and
        -- `some (false, 0)`.
        have hflat_perm :
            ((fullChain oA oB).flatMap fun e => [e.1.1, e.1.2]).Perm
              (fullEPR.flatMap fun e => [some (false, e.succ), some (true, e.succ)]) := by
          have hbase_perm :
              ((baseChain oA oB).flatMap fun e => [e.1.1, e.1.2]).Perm
                (baseEPR.flatMap fun e => [some (false, e.succ), some (true, e.succ)]) := by
            have hgen : ∀ l : List (Fin (m + 1)),
                ((l.flatMap fun i =>
                  [((some (false, hoseWire i false (aIn i)), some (true, hoseWire i false (aIn i))),
                      if hi : i.1 = 0 then oA ⟨0, by omega⟩
                      else oA (aliceLinkIdx ⟨i.1 - 1, by omega⟩)),
                   ((some (true, hoseWire i true (bOut i)), some (false, hoseWire i true (bOut i))),
                      oB (bobIdx i))]).flatMap fun e => [e.1.1, e.1.2]).Perm
                ((l.flatMap fun i => [hoseIdx i false (aIn i), hoseIdx i true (bOut i)]).flatMap
                  fun e => [some (false, e.succ), some (true, e.succ)]) := by
              intro l
              induction l with
              | nil => simp
              | cons a tl ihl =>
                  simp only [List.flatMap_cons, List.cons_append, List.nil_append, hoseWire_eq_succ]
                  exact (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
                    (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ihl))))
            exact hgen (List.finRange (m + 1))
          unfold fullChain fullEPR
          split_ifs
          · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hoseWire_eq_succ]
            exact hbase_perm.append_right _
          · exact hbase_perm
        have hfull_wires_nd :
            (fullEPR.flatMap fun e => [some (false, e.succ), some (true, e.succ)]).Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun e _ => by simp, hfullEPR_nd.imp_of_mem fun {e₁ e₂} _ _ hne => ?_⟩
          intro w hw₁ hw₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> simp_all
        have hnd2 : ((fullChain oA oB).flatMap fun e => [e.1.1, e.1.2]).Nodup :=
          hflat_perm.nodup_iff.mpr hfull_wires_nd
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hnd2⟩
        · simp only [List.mem_cons, reduceCtorEq, false_or]
          intro hmem
          have hmem' := hflat_perm.subset hmem
          rcases List.mem_flatMap.mp hmem' with ⟨_, _, hw⟩
          simp at hw
        · intro hmem
          have hmem' := hflat_perm.subset hmem
          rcases List.mem_flatMap.mp hmem' with ⟨e, _, hw⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with h | h
          · exact Fin.succ_ne_zero e (congrArg Prod.snd (Option.some.inj h)).symm
          · simp at h
      -- Verify the path's Bell measurements form a sublist (up to permutation) of `allMeas oA oB`!
      let pathMeas (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          List ((Wire q × Wire q) × (Bool × Bool)) :=
        ((fullChain oA oB).foldl
          (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
            (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (some (false, 0), [])).2
      let pathAliceIdxs : List (Fin (6 * m + 2)) :=
        ⟨0, by omega⟩ :: (List.finRange m).map aliceLinkIdx ++
          (if ipFunc x y then [⟨1, by omega⟩] else [])
      let pathBobIdxs : List (Fin (6 * m + 2)) :=
        (List.finRange (m + 1)).map bobIdx
      have hpathAlice_nd : pathAliceIdxs.Nodup := by
        have hlink_nd : ((List.finRange m).map aliceLinkIdx).Nodup := by
          rw [List.nodup_map_iff_inj_on (List.nodup_finRange m)]
          intro i₁ _ i₂ _ h
          have hv := congrArg Fin.val h
          simp only [aliceLinkIdx] at hv
          have h1 := (bOut ⟨i₁.1, by omega⟩).2; have h2 := (bOut ⟨i₂.1, by omega⟩).2
          exact Fin.ext (by omega)
        have h0_notin : (⟨0, by omega⟩ : Fin (6 * m + 2)) ∉ (List.finRange m).map aliceLinkIdx := by
          intro h; rcases List.mem_map.mp h with ⟨i, _, hi⟩
          have := congrArg Fin.val hi; simp [aliceLinkIdx] at this
        have h1_notin : (⟨1, by omega⟩ : Fin (6 * m + 2)) ∉ (List.finRange m).map aliceLinkIdx := by
          intro h; rcases List.mem_map.mp h with ⟨i, _, hi⟩
          have := congrArg Fin.val hi; dsimp only [aliceLinkIdx] at this; omega
        dsimp only [pathAliceIdxs]
        split_ifs
        · rw [List.cons_append, List.nodup_cons, List.nodup_append]
          refine ⟨by
              simp only [List.mem_append, h0_notin, false_or, List.mem_singleton]
              intro h; have := congrArg Fin.val h; simp at this,
            hlink_nd, List.nodup_singleton _, fun a ha b hb => by
              rw [List.mem_singleton] at hb; subst hb; exact fun h => h1_notin (h ▸ ha)⟩
        · rw [List.append_nil, List.nodup_cons]
          exact ⟨h0_notin, hlink_nd⟩
      have hpathBob_nd : pathBobIdxs.Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange (m + 1))]
        intro i₁ _ i₂ _ h
        have hv := congrArg Fin.val h
        by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
        · exact Fin.ext (by omega)
        · simp only [bobIdx, h1, h2, ↓reduceDIte] at hv
          split_ifs at hv <;> (dsimp only at hv; omega)
        · simp only [bobIdx, h1, h2, ↓reduceDIte] at hv
          split_ifs at hv <;> (dsimp only at hv; omega)
        · simp only [bobIdx, h1, h2, ↓reduceDIte] at hv
          have ha1 := (aIn i₁).2; have ha2 := (aIn i₂).2
          exact Fin.ext (by omega)
      -- Prove `pathMeas oA oB` is a permutation of Alice's `pathAliceIdxs` + Bob's `pathBobIdxs`!
      have hpathMeas_perm (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          (pathMeas oA oB).Perm (pathAliceIdxs.map (mkA oA) ++ pathBobIdxs.map (mkB oB)) := by
        -- Compute `pathMeas` on `baseChain` explicitly by induction on `k ≤ m + 1`!
        let stepA (i : Fin (m + 1)) : (Wire q × Wire q) × (Bool × Bool) :=
          if hi : i.1 = 0 then mkA oA ⟨0, by omega⟩ else mkA oA (aliceLinkIdx ⟨i.1 - 1, by omega⟩)
        let stepB (i : Fin (m + 1)) : (Wire q × Wire q) × (Bool × Bool) := mkB oB (bobIdx i)
        have hbase_fold :
            ((baseChain oA oB).foldl
              (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (some (false, 0), [])).2 =
            (List.finRange (m + 1)).flatMap fun i => [stepA i, stepB i] := by
          -- Induct on prefix `k : ℕ`, `hk : k ≤ m + 1` of `List.finRange (m + 1)`!
          let pref (k : ℕ) (hk : k ≤ m + 1) : List (Fin (m + 1)) :=
            (List.finRange k).map fun j => ⟨j.1, by omega⟩
          have hpref_full : pref (m + 1) le_rfl = List.finRange (m + 1) := by
            apply List.ext_getElem
            · simp [pref]
            · intro i h1 h2; simp [pref]
          have hpref_succ (k : ℕ) (hk : k + 1 ≤ m + 1) :
              pref (k + 1) hk = pref k (Nat.le_of_succ_le hk) ++ [⟨k, hk⟩] := by
            apply List.ext_getElem
            · simp [pref]
            · intro i h1 h2
              simp only [pref, List.length_map, List.length_finRange] at h1
              by_cases hik : i < k
              · simp [pref, List.getElem_append_left, hik]
              · have hik' : i = k := by omega
                subst hik'
                simp [pref, List.getElem_append_right]
          have hind : ∀ (k : ℕ) (hk : k ≤ m + 1),
              let ch := (pref k hk).flatMap fun i =>
                let oEnter : Bool × Bool :=
                  if hi : i.1 = 0 then oA ⟨0, by omega⟩ else oA (aliceLinkIdx ⟨i.1 - 1, by omega⟩)
                [((some (false, hoseWire i false (aIn i)),
                    some (true, hoseWire i false (aIn i))), oEnter),
                 ((some (true, hoseWire i true (bOut i)), some (false, hoseWire i true (bOut i))),
                    oB (bobIdx i))]
              (ch.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (some (false, 0), [])) =
              (if hk0 : k = 0 then some (false, 0)
               else some (false, hoseWire ⟨k - 1, by omega⟩ true (bOut ⟨k - 1, by omega⟩)),
               (pref k hk).flatMap fun i => [stepA i, stepB i]) := by
            intro k
            induction k with
            | zero => intro hk; simp [pref]
            | succ k ihk =>
                intro hk
                rw [hpref_succ k hk]
                simp only [List.flatMap_append, List.foldl_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil]
                rw [ihk (Nat.le_of_succ_le hk)]
                simp only [List.foldl_cons, List.foldl_nil]
                have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
                simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
                congr 1
                rw [List.append_assoc]
                congr 1
                by_cases hk0 : k = 0
                · subst hk0
                  simp only [↓reduceDIte, stepA, stepB, mkA, mkB, halice0, hbobIdx]
                  rfl
                · simp only [hk0, ↓reduceDIte, stepA, stepB, mkA, mkB, hbobIdx]
                  have hlk := haliceLink ⟨k - 1, by omega⟩
                  have hsub1 : (⟨(⟨k - 1, by omega⟩ : Fin m).1, by omega⟩ : Fin (m + 1)) =
                      ⟨k - 1, by omega⟩ := rfl
                  have hsub2 :
                      (⟨(⟨k - 1, by omega⟩ : Fin m).1 + 1,
                        Nat.succ_lt_succ (Fin.is_lt _)⟩ : Fin (m + 1)) =
                      ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                  rw [hsub1, hsub2] at hlk
                  rw [hlk]
                  rfl
          have hfull := congrArg Prod.snd (hind (m + 1) le_rfl)
          simpa only [hpref_full, baseChain] using hfull
        -- Split `[stepA i, stepB i]` into `(map stepA) ++ (map stepB)`.
        have hsplit_AB :
            ((List.finRange (m + 1)).flatMap fun i => [stepA i, stepB i]).Perm
              ((List.finRange (m + 1)).map stepA ++ (List.finRange (m + 1)).map stepB) := by
          have hgen : ∀ l : List (Fin (m + 1)),
              (l.flatMap fun i => [stepA i, stepB i]).Perm (l.map stepA ++ l.map stepB) := by
            intro l; induction l with
            | nil => simp
            | cons hd tl ihl =>
                simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
                exact (List.Perm.cons (stepA hd) (List.Perm.cons (stepB hd) ihl)).trans
                  (List.Perm.cons (stepA hd) List.perm_middle.symm)
          exact hgen _
        have hstepA_eq :
            (List.finRange (m + 1)).map stepA =
              (⟨0, by omega⟩ :: (List.finRange m).map aliceLinkIdx).map (mkA oA) := by
          simp only [List.finRange_succ, List.map_cons, List.map_map]
          congr 1
        have hstepB_eq : (List.finRange (m + 1)).map stepB = pathBobIdxs.map (mkB oB) := by
          dsimp only [pathBobIdxs]
          rw [List.map_map]
          rfl
        -- Handle both `ipFunc x y = false` and `ipFunc x y = true`!
        unfold pathMeas fullChain
        cases hf : ipFunc x y
        · simp only [Bool.false_eq_true, ite_false]
          rw [hbase_fold]
          refine hsplit_AB.trans ?_
          rw [hstepA_eq, hstepB_eq]
          dsimp only [pathAliceIdxs]
          rw [hf]
          simp only [Bool.false_eq_true, ite_false, List.append_nil]
          exact List.Perm.refl _
        · simp only [ite_true, List.foldl_append]
          have hfold_fst : ∀ (l : List ((Wire q × Wire q) × (Bool × Bool))) (cur : Wire q)
              (acc : List ((Wire q × Wire q) × (Bool × Bool))),
              (l.foldl (fun (a : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                (e.1.2, a.2 ++ [((a.1, e.1.1), e.2)])) (cur, acc)).1 =
              l.foldl (fun _ e => e.1.2) cur := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons _ _ ih => intro cur acc; exact ih _ _
          have hbase_pair :
              (baseChain oA oB).foldl
                (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                  (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (some (false, 0), []) =
              (some (false, hoseWire ⟨m, Nat.lt_succ_self m⟩ true (bOut ⟨m, Nat.lt_succ_self m⟩)),
                (List.finRange (m + 1)).flatMap fun i => [stepA i, stepB i]) := by
            ext1
            · rw [hfold_fst]; exact hbase_last oA oB
            · exact hbase_fold
          rw [hbase_pair]
          simp only [List.foldl_cons, List.foldl_nil]
          have hlast_bOut : bOut ⟨m, Nat.lt_succ_self m⟩ =
              alicePerm (x ⟨m, Nat.lt_succ_self m⟩) 1 := by
            rw [hbOut_eq ⟨m, Nat.lt_succ_self m⟩]
            dsimp only [rBit]
            rw [ipPrefix_full, hf]; rfl
          have hlast_meas :
              ((some (false, hoseWire ⟨m, Nat.lt_succ_self m⟩ true (bOut ⟨m, Nat.lt_succ_self m⟩)),
                some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5)),
                oA (⟨1, by omega⟩ : Fin (6 * m + 2))) =
              mkA oA ⟨1, by omega⟩ := by
            dsimp only [mkA]
            rw [hlast_bOut, halice1]
          rw [hlast_meas]
          refine (hsplit_AB.append_right _).trans ?_
          rw [hstepA_eq, hstepB_eq]
          simp only [pathAliceIdxs, hf, ite_true, List.cons_append, List.map_cons, List.map_append,
            List.map_nil]
          exact List.Perm.cons _ (by
            rw [List.append_assoc, List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm)
      -- Complete `pathMeas` to a permutation of `allMeas` by appending the remaining spectator
      -- Alice and Bob measurements `specMeas`!
      let specAliceIdxs := (List.finRange (6 * m + 2)).filter (· ∉ pathAliceIdxs)
      let specBobIdxs := (List.finRange (6 * m + 2)).filter (· ∉ pathBobIdxs)
      have hpermA : (List.finRange (6 * m + 2)).Perm (pathAliceIdxs ++ specAliceIdxs) := by
        rw [List.perm_iff_count]
        intro a
        rw [List.count_append, List.count_eq_one_of_mem (List.nodup_finRange _)
          (List.mem_finRange a)]
        by_cases ha : a ∈ pathAliceIdxs
        · rw [List.count_eq_one_of_mem hpathAlice_nd ha,
            List.count_eq_zero.mpr (by simp [specAliceIdxs, ha])]
        · rw [List.count_eq_zero.mpr ha,
            List.count_eq_one_of_mem ((List.nodup_finRange _).filter _) (by simp [ha])]
      have hpermB : (List.finRange (6 * m + 2)).Perm (pathBobIdxs ++ specBobIdxs) := by
        rw [List.perm_iff_count]
        intro a
        rw [List.count_append, List.count_eq_one_of_mem (List.nodup_finRange _)
          (List.mem_finRange a)]
        by_cases ha : a ∈ pathBobIdxs
        · rw [List.count_eq_one_of_mem hpathBob_nd ha,
            List.count_eq_zero.mpr (by simp [specBobIdxs, ha])]
        · rw [List.count_eq_zero.mpr ha,
            List.count_eq_one_of_mem ((List.nodup_finRange _).filter _) (by simp [ha])]
      let specMeas (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          List ((Wire q × Wire q) × (Bool × Bool)) :=
        specAliceIdxs.map (mkA oA) ++ specBobIdxs.map (mkB oB)
      have hall_perm (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          (allMeas oA oB).Perm (pathMeas oA oB ++ specMeas oA oB) := by
        have h1 : (allMeas oA oB).Perm
            ((pathAliceIdxs.map (mkA oA) ++ specAliceIdxs.map (mkA oA)) ++
             (pathBobIdxs.map (mkB oB) ++ specBobIdxs.map (mkB oB))) := by
          dsimp only [allMeas]
          exact ((hpermA.map _).trans (by rw [List.map_append])).append
            ((hpermB.map _).trans (by rw [List.map_append]))
        refine h1.trans ?_
        have hswap : ∀ {α : Type} (l1 l2 l3 l4 : List α),
            ((l1 ++ l2) ++ (l3 ++ l4)).Perm ((l1 ++ l3) ++ (l2 ++ l4)) := fun l1 l2 l3 l4 => by
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left l1 ?_
          rw [← List.append_assoc l2 l3 l4, ← List.append_assoc l3 l2 l4]
          exact List.perm_append_comm.append_right l4
        dsimp only [specMeas]
        exact (hswap _ _ _ _).trans ((hpathMeas_perm oA oB).symm.append_right _)
      -- Crucially, no wire in `specMeas` touches `{none, some (ipFunc x y, outWire)}`!
      have hspec_avoid (oA oB : Fin (6 * m + 2) → Bool × Bool)
          (e : (Wire q × Wire q) × (Bool × Bool)) (he : e ∈ specMeas oA oB) :
          e.1.1 ≠ none ∧ e.1.2 ≠ none ∧
          e.1.1 ≠ some (ipFunc x y, outWire) ∧ e.1.2 ≠ some (ipFunc x y, outWire) := by
        dsimp only [specMeas] at he
        rw [List.mem_append] at he
        rcases he with hA | hB
        · rcases List.mem_map.mp hA with ⟨idx, hidx, rfl⟩
          simp only [specAliceIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            at hidx
          refine ⟨by simp [mkA], by simp [mkA], ?_, ?_⟩
          · cases hf : ipFunc x y
            · simp only [mkA, outWire, hf, Bool.false_eq_true, ite_false, ne_eq, Option.some.injEq,
                Prod.mk.injEq, true_and]
              have hbOut_last : bOut ⟨m, Nat.lt_succ_self m⟩ =
                  alicePerm (x ⟨m, Nat.lt_succ_self m⟩) 0 := by
                rw [hbOut_eq ⟨m, Nat.lt_succ_self m⟩]; dsimp only [rBit]
                rw [ipPrefix_full, hf]; rfl
              dsimp only [pA]; rw [ipAlicePairs_eq]
              split_ifs with h0 h1
              · exact (hoseWire_ne_zero _ _ _).symm
              · rw [hbOut_last]
                intro h
                have hk := Equiv.injective _ (hoseWire_injective h).2.2
                exact (by decide : (1 : Fin 6) ≠ 0) hk
              · intro h
                have hi := congrArg Fin.val (hoseWire_injective h).1
                simp at hi; omega
            · simp [mkA]
          · cases hf : ipFunc x y
            · simp only [mkA, outWire, hf, Bool.false_eq_true, ite_false, ne_eq, Option.some.injEq,
                Prod.mk.injEq, true_and]
              dsimp only [pA]; rw [ipAlicePairs_eq]
              split_ifs with h0 h1
              · intro h; exact Bool.false_ne_true (hoseWire_injective h).2.1
              · intro h; exact Bool.false_ne_true (hoseWire_injective h).2.1
              · intro h; exact Bool.false_ne_true (hoseWire_injective h).2.1
            · simp [mkA]
        · rcases List.mem_map.mp hB with ⟨idx, hidx, rfl⟩
          refine ⟨by simp [mkB], by simp [mkB], ?_, ?_⟩
          · cases hf : ipFunc x y
            · simp [mkB]
            · simp only [mkB, outWire, hf, ite_true, ne_eq, Option.some.injEq, Prod.mk.injEq,
                true_and]
              dsimp only [pB]; rw [ipBobPairs_eq]
              split_ifs with h0 h1
              · intro h; exact (by decide : (0 : Fin 6) ≠ 5) (hoseWire_injective h).2.2
              · intro h; exact (by decide : (2 : Fin 6) ≠ 5) (hoseWire_injective h).2.2
              · intro h; have hi := congrArg Fin.val (hoseWire_injective h).1; simp at hi
          · cases hf : ipFunc x y
            · simp [mkB]
            · simp only [mkB, outWire, hf, ite_true, ne_eq, Option.some.injEq, Prod.mk.injEq,
                true_and]
              dsimp only [pB]; rw [ipBobPairs_eq]
              split_ifs with h0 h1
              · intro h; exact Bool.false_ne_true.symm (hoseWire_injective h).2.1
              · intro h; exact Bool.false_ne_true.symm (hoseWire_injective h).2.1
              · intro h; exact Bool.false_ne_true.symm (hoseWire_injective h).2.1
      -- Also `pathMeas` does not touch wires outside `fullChain`!
      -- Split `ψ₀ = ψ_path * ψ_spec` where `ψ_path` holds `R, Q` and `fullEPR` EPR pairs,
      -- and `ψ_spec` holds Bob's `0`-ancilla and all remaining EPR pairs!
      have hfactor (oA oB : Fin (6 * m + 2) → Bool × Bool) :
          ∃ env : (Wire q → Bool) → ℂ,
            DependsOn ((Finset.univ.erase none).erase (some (ipFunc x y, outWire))) env ∧
            ∀ s, wireBellSeq q (allMeas oA oB) ψ₀ s =
              pauliXZList ((fullChain oA oB).map Prod.snd) bell.ofLp
                (s none, s (some (ipFunc x y, outWire))) * env s := by
        rw [hperm_seq (hall_perm oA oB) (hallMeas_pw oA oB), wireBellSeq_append]
        let Spath : Finset (Wire q) :=
          (none :: some (false, 0) :: (fullChain oA oB).flatMap fun e => [e.1.1, e.1.2]).toFinset
        let Sspec : Finset (Wire q) := Spathᶜ
        have hdisj_ps : Disjoint Spath Sspec := disjoint_compl_right
        let ψ_path : (Wire q → Bool) → ℂ := fun s =>
          bell.ofLp (s none, s (some (false, 0))) *
            ∏ e ∈ (fullChain oA oB).toFinset, bell.ofLp (s e.1.1, s e.1.2)
        let ψ_spec : (Wire q → Bool) → ℂ := fun s =>
          (if s (some (true, 0)) = false then (1 : ℂ) else 0) *
            ∏ e ∈ Finset.univ.filter (· ∉ fullEPR.toFinset),
              bell.ofLp (s (some (false, e.succ)), s (some (true, e.succ)))
        have hψ0_split : ψ₀ = fun s => ψ_path s * ψ_spec s := by
          funext s
          have hbell_sym (a b : Bool) : bell.ofLp (a, b) = bell.ofLp (b, a) := by
            cases a <;> cases b <;> simp [bell_apply]
          have hprod_eq :
              ∏ e ∈ (fullChain oA oB).toFinset, bell.ofLp (s e.1.1, s e.1.2) =
              ∏ e ∈ fullEPR.toFinset,
                bell.ofLp (s (some (false, e.succ)), s (some (true, e.succ))) := by
            have hbase_prod :
                ∏ e ∈ (baseChain oA oB).toFinset, bell.ofLp (s e.1.1, s e.1.2) =
                ∏ e ∈ baseEPR.toFinset,
                  bell.ofLp (s (some (false, e.succ)), s (some (true, e.succ))) := by
              have hnod_bc : (baseChain oA oB).Nodup := by
                have hnd := hfull_nodup oA oB
                have hsub : ∀ l : List ((Wire q × Wire q) × (Bool × Bool)),
                    (l.flatMap fun e => [e.1.1, e.1.2]).Nodup → l.Nodup := by
                  intro l
                  induction l with
                  | nil => intro _; exact List.nodup_nil
                  | cons hd tl ihl =>
                      intro h
                      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                        List.nodup_cons] at h
                      rw [List.nodup_cons]
                      refine ⟨fun hm =>
                        h.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨hd, hm, by simp⟩)),
                        ihl h.2.2⟩
                have hfull_nd := hsub (fullChain oA oB) (List.nodup_cons.mp
                  (List.nodup_cons.mp hnd).2).2
                unfold fullChain at hfull_nd
                split_ifs at hfull_nd
                · exact (List.nodup_append.mp hfull_nd).1
                · exact hfull_nd
              have hnod_be : baseEPR.Nodup := by
                rw [List.nodup_flatMap]
                refine ⟨fun i _ => ?_, (List.nodup_finRange _).imp_of_mem fun {i₁ i₂} _ _ hne => ?_⟩
                · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_false_eq_true, List.nodup_nil, and_true]
                  intro h; exact Bool.false_ne_true (hoseWire_injective (congrArg Fin.succ h)).2.1
                · intro e he₁ he₂
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
                  rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;>
                    exact hne (hoseWire_injective (congrArg Fin.succ h)).1
              rw [List.prod_toFinset _ hnod_bc, List.prod_toFinset _ hnod_be]
              have hgen : ∀ l : List (Fin (m + 1)),
                  ((l.flatMap fun i =>
                    [((some (false, hoseWire i false (aIn i)),
                        some (true, hoseWire i false (aIn i))),
                        if hi : i.1 = 0 then oA ⟨0, by omega⟩
                        else oA (aliceLinkIdx ⟨i.1 - 1, by omega⟩)),
                     ((some (true, hoseWire i true (bOut i)),
                        some (false, hoseWire i true (bOut i))),
                        oB (bobIdx i))]).map fun e => bell.ofLp (s e.1.1, s e.1.2)).prod =
                  ((l.flatMap fun i => [hoseIdx i false (aIn i), hoseIdx i true (bOut i)]).map
                    fun e => bell.ofLp
                      (s (some (false, e.succ)), s (some (true, e.succ)))).prod := by
                intro l; induction l with
                | nil => rfl
                | cons a tl ihl =>
                    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
                      List.prod_cons]
                    rw [ihl]
                    simp only [hoseWire_eq_succ]
                    rw [hbell_sym (s (some (true, (hoseIdx a true (bOut a)).succ)))
                      (s (some (false, (hoseIdx a true (bOut a)).succ)))]
              exact hgen (List.finRange (m + 1))
            unfold fullChain fullEPR
            split_ifs
            · have hnd := hfull_nodup oA oB
              have hlast_not : ((some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5),
                  some (true, hoseWire ⟨0, Nat.succ_pos m⟩ false 5)), oA ⟨1, by omega⟩) ∉
                  baseChain oA oB := by
                have hfc_nd := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
                simp only [fullChain, ‹ipFunc x y = true›, ite_true, List.flatMap_append,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append] at hfc_nd
                intro hm
                have hmem : some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5) ∈
                    (baseChain oA oB).flatMap fun e => [e.1.1, e.1.2] :=
                  List.mem_flatMap.mpr ⟨_, hm, by simp⟩
                exact hfc_nd.2.2 _ hmem _ (by simp) rfl
              have h5_notin : hoseIdx ⟨0, Nat.succ_pos m⟩ false 5 ∉ baseEPR := by
                intro hm
                rcases List.mem_flatMap.mp hm with ⟨i, _, hi⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with h | h
                · have ⟨hi0, _, hk⟩ := hoseWire_injective (congrArg Fin.succ h)
                  have hi' : i = ⟨0, Nat.succ_pos m⟩ := hi0.symm
                  subst hi'
                  exact haIn0_ne5 hk.symm
                · exact Bool.false_ne_true (hoseWire_injective (congrArg Fin.succ h)).2.1
              have hlast_not' : ((some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5),
                  some (true, hoseWire ⟨0, Nat.succ_pos m⟩ false 5)), oA ⟨1, by omega⟩) ∉
                  (baseChain oA oB).toFinset := by
                rwa [List.mem_toFinset]
              have h5_notin' : hoseIdx ⟨0, Nat.succ_pos m⟩ false 5 ∉ baseEPR.toFinset := by
                rwa [List.mem_toFinset]
              simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.union_insert, Finset.union_empty]
              rw [Finset.prod_insert hlast_not', Finset.prod_insert h5_notin', hbase_prod]
              rfl
            · exact hbase_prod
          dsimp only [ψ₀, ψ_path, ψ_spec]
          rw [hprod_eq]
          have hsplit_epr := Finset.prod_filter_mul_prod_filter_not
            (s := (Finset.univ : Finset (Fin (12 * (m + 1)))))
            (p := fun e => e ∈ fullEPR.toFinset)
            (f := fun e => bell.ofLp (s (some (false, e.succ)), s (some (true, e.succ))))
          have hfilt_eq : Finset.univ.filter (fun e => e ∈ fullEPR.toFinset) =
              fullEPR.toFinset := by
            ext e; simp
          rw [hfilt_eq] at hsplit_epr
          rw [← hsplit_epr]; ring
        -- `ψ_spec` depends only on `Sspec = Spathᶜ`, and all `pathMeas` act inside `Spath`!
        have hdep_spec : DependsOn Sspec ψ_spec := by
          intro s₁ s₂ hEq
          have hT0 : (some (true, 0) : Wire q) ∈ Sspec := by
            simp only [Sspec, Finset.mem_compl, Spath, List.toFinset_cons, Finset.mem_insert,
              List.mem_toFinset, not_or]
            refine ⟨by simp, by simp, fun hm => ?_⟩
            rcases List.mem_flatMap.mp hm with ⟨e, he, hw⟩
            have he' : e ∈ baseChain oA oB ∨
                e = ((some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5),
                  some (true, hoseWire ⟨0, Nat.succ_pos m⟩ false 5)), oA ⟨1, by omega⟩) := by
              unfold fullChain at he
              split_ifs at he
              · rw [List.mem_append, List.mem_singleton] at he; exact he
              · exact Or.inl he
            rcases he' with hbc | rfl
            · rcases List.mem_flatMap.mp hbc with ⟨i, _, hi⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl <;>
                (simp only [List.mem_cons, List.not_mem_nil, or_false] at hw;
                 rcases hw with h | h <;>
                 exact hoseWire_ne_zero _ _ _ (Prod.mk.inj (Option.some.inj h)).2.symm)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h | h <;>
                exact hoseWire_ne_zero _ _ _ (Prod.mk.inj (Option.some.inj h)).2.symm
          dsimp only [ψ_spec]
          rw [hEq _ hT0]
          congr 1
          refine Finset.prod_congr rfl fun e he => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at he
          have hmem_compl (side : Bool) : some (side, e.succ) ∈ Sspec := by
            simp only [Sspec, Finset.mem_compl, Spath, List.toFinset_cons, Finset.mem_insert,
              List.mem_toFinset, not_or]
            refine ⟨by simp, by intro h; cases side <;> simp at h, fun hm => ?_⟩
            rcases List.mem_flatMap.mp hm with ⟨ep, hep, hw⟩
            have hep' : ep ∈ baseChain oA oB ∨
                ep = ((some (false, hoseWire ⟨0, Nat.succ_pos m⟩ false 5),
                  some (true, hoseWire ⟨0, Nat.succ_pos m⟩ false 5)), oA ⟨1, by omega⟩) := by
              unfold fullChain at hep
              split_ifs at hep
              · rw [List.mem_append, List.mem_singleton] at hep; exact hep
              · exact Or.inl hep
            apply he
            rcases hep' with hbc | rfl
            · rcases List.mem_flatMap.mp hbc with ⟨i, hi_mem, hi⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl <;>
                (simp only [List.mem_cons, List.not_mem_nil, or_false] at hw;
                 rcases hw with h | h <;>
                 (have heq : e = _ := Fin.succ_injective _ (by
                    simpa [hoseWire_eq_succ] using congrArg Prod.snd (Option.some.inj h));
                  subst heq; unfold fullEPR; split_ifs
                  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi_mem, by simp⟩)
                  · exact List.mem_flatMap.mpr ⟨i, hi_mem, by simp⟩))
            · have hif : ipFunc x y = true := by
                by_contra hnf
                have hf : ipFunc x y = false := by cases h : ipFunc x y <;> simp_all
                unfold fullChain at hep; simp only [hf, Bool.false_eq_true, ite_false] at hep
                rcases List.mem_flatMap.mp hep with ⟨i, _, hi⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with h | h
                · have h1 := congrArg (fun z => z.1.1) h
                  have ⟨hi0, _, hk⟩ := hoseWire_injective (congrArg Prod.snd (Option.some.inj h1))
                  have hi' : i = ⟨0, Nat.succ_pos m⟩ := hi0.symm
                  subst hi'
                  exact haIn0_ne5 hk.symm
                · have h1 := congrArg (fun z => z.1.1) h
                  simp at h1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h | h <;>
                (have heq : e = hoseIdx ⟨0, Nat.succ_pos m⟩ false 5 := Fin.succ_injective _ (by
                   simpa [hoseWire_eq_succ] using congrArg Prod.snd (Option.some.inj h));
                 subst heq; simp [fullEPR, hif])
          rw [hEq _ (hmem_compl false), hEq _ (hmem_compl true)]
        have hpath_in_Spath : ∀ e ∈ pathMeas oA oB, e.1.1 ∈ Spath ∧ e.1.2 ∈ Spath := by
          have hgen : ∀ (l : List ((Wire q × Wire q) × (Bool × Bool))) (cur : Wire q),
              cur ∈ Spath → (∀ e ∈ l, e.1.1 ∈ Spath ∧ e.1.2 ∈ Spath) →
              ∀ m ∈ (l.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (cur, [])).2,
              m.1.1 ∈ Spath ∧ m.1.2 ∈ Spath := by
            intro l; induction l with
            | nil => intro _ _ _ _ hm; simp at hm
            | cons hd tl ihl =>
                intro cur hcur hl m hm
                have hsplit : (List.foldl
                    (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                    (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (cur, []) (hd :: tl)).2 =
                    ((cur, hd.1.1), hd.2) ::
                      (tl.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                        (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (hd.1.2, [])).2 := by
                  have hgen2 : ∀ (ls : List ((Wire q × Wire q) × (Bool × Bool))) (c0 : Wire q)
                      (pref : List ((Wire q × Wire q) × (Bool × Bool))),
                      (ls.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                        (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (c0, pref)).2 =
                      pref ++ (ls.foldl
                        (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                        (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (c0, [])).2 := by
                    intro ls; induction ls with
                    | nil => intros; simp
                    | cons x xs ihx =>
                        intro c0 pref; simp only [List.foldl_cons, List.nil_append]
                        rw [ihx x.1.2 (pref ++ [((c0, x.1.1), x.2)]),
                          ihx x.1.2 [((c0, x.1.1), x.2)],
                          List.append_assoc]
                  simp only [List.foldl_cons, List.nil_append]
                  exact hgen2 tl hd.1.2 [((cur, hd.1.1), hd.2)]
                rw [hsplit, List.mem_cons] at hm
                have hhd := hl hd (List.mem_cons_self ..)
                rcases hm with rfl | hm'
                · exact ⟨hcur, hhd.1⟩
                · exact ihl hd.1.2 hhd.2 (fun e he => hl e (List.mem_cons_of_mem _ he)) m hm'
          refine hgen (fullChain oA oB) (some (false, 0)) (by simp [Spath]) fun e he => ?_
          exact ⟨by
              simp only [Spath, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
              exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)),
            by
              simp only [Spath, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
              exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨e, he, by simp⟩))⟩
        have hpull_path : ∀ (ms : List ((Wire q × Wire q) × (Bool × Bool)))
            (f : (Wire q → Bool) → ℂ),
            (∀ e ∈ ms, e.1.1 ∈ Spath ∧ e.1.2 ∈ Spath) →
            wireBellSeq q ms (fun s => f s * ψ_spec s) =
            fun s => wireBellSeq q ms f s * ψ_spec s := by
          intro ms; induction ms with
          | nil => intro _ _; rfl
          | cons hd tl ihms =>
              intro f hm
              rw [wireBellSeq_cons, wireBellSeq_cons]
              have h0 := hm hd (List.mem_cons_self ..)
              rw [wireBellProj_mul_left hdisj_ps h0.1 h0.2 hd.2.1 hd.2.2 hdep_spec]
              exact ihms _ fun e he => hm e (List.mem_cons_of_mem _ he)
        rw [hψ0_split, hpull_path (pathMeas oA oB) ψ_path hpath_in_Spath]
        -- Apply multi-hop teleportation theorem to `wireBellSeq q (pathMeas oA oB) ψ_path`!
        obtain ⟨c_ch, tailAmp, hdep_tail, htele⟩ :=
          wireBellSeq_teleport_chain none (fullChain oA oB) (some (false, 0)) bell.ofLp
            (hfull_nodup oA oB)
        rw [show pathMeas oA oB = ((fullChain oA oB).foldl
            (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
              (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (some (false, 0), [])).2 from rfl,
          htele, hfull_last oA oB]
        -- Now pull `pauliXZList ... (s none, s (some (ipFunc x y, outWire)))` out past `specMeas`!
        let Skeep : Finset (Wire q) := {none, some (ipFunc x y, outWire)}
        let Senv : Finset (Wire q) := (Finset.univ.erase none).erase (some (ipFunc x y, outWire))
        have hdisj_ke : Disjoint Skeep Senv := by
          rw [Finset.disjoint_left]
          intro w hw
          simp only [Skeep, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [Senv]
        let Mfun : (Wire q → Bool) → ℂ := fun s =>
          pauliXZList ((fullChain oA oB).map Prod.snd) bell.ofLp
            (s none, s (some (ipFunc x y, outWire)))
        have hdep_M : DependsOn Skeep Mfun := fun s₁ s₂ hEq => by
          simp only [Mfun, hEq none (by simp [Skeep]),
            hEq (some (ipFunc x y, outWire)) (by simp [Skeep])]
        let env0 : (Wire q → Bool) → ℂ := fun s => c_ch * tailAmp s * ψ_spec s
        have hdep_env0 : DependsOn Senv env0 := by
          intro s₁ s₂ hEq
          have htail_eq : tailAmp s₁ = tailAmp s₂ := by
            refine hdep_tail s₁ s₂ fun w hw => hEq w ?_
            rw [hfull_last oA oB, Finset.mem_erase] at hw
            have hwnone : w ≠ none := by
              intro rfl
              have hnd := hfull_nodup oA oB
              exact (List.nodup_cons.mp hnd).1 (List.mem_toFinset.mp hw.2)
            simp [Senv, hw.1, hwnone]
          have hspec_eq : ψ_spec s₁ = ψ_spec s₂ := by
            refine hdep_spec s₁ s₂ fun w hw => hEq w ?_
            have hwnone : w ≠ none := by
              intro rfl
              simp [Sspec, Spath] at hw
            have hwout : w ≠ some (ipFunc x y, outWire) := by
              intro h
              subst h
              have hmem_path : some (ipFunc x y, outWire) ∈ Spath := by
                rw [← hfull_last oA oB]
                have hgen : ∀ (l : List ((Wire q × Wire q) × (Bool × Bool))) (cur : Wire q),
                    cur ∈ Spath → (∀ e ∈ l, e.1.2 ∈ Spath) →
                      l.foldl (fun _ e => e.1.2) cur ∈ Spath := by
                  intro l; induction l with
                  | nil => intro cur h _; exact h
                  | cons hd tl ihl =>
                      intro cur _ hl
                      exact ihl hd.1.2 (hl hd (List.mem_cons_self ..))
                        fun e he => hl e (List.mem_cons_of_mem _ he)
                exact hgen (fullChain oA oB) (some (false, 0)) (by simp [Spath]) fun e he => by
                  simp only [Spath, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
                  exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨e, he, by simp⟩))
              exact Finset.mem_compl.mp hw hmem_path
            simp [Senv, hwnone, hwout]
          simp [env0, htail_eq, hspec_eq]
        have hrew_prod :
            (fun s => c_ch * tailAmp s *
              pauliXZList ((fullChain oA oB).map Prod.snd) bell.ofLp
                (s none, s (some (ipFunc x y, outWire))) * ψ_spec s) =
            (fun s => Mfun s * env0 s) := by
          funext s; simp only [Mfun, env0]; ring
        have hspec_in_Senv : ∀ e ∈ specMeas oA oB, e.1.1 ∈ Senv ∧ e.1.2 ∈ Senv := by
          intro e he
          obtain ⟨h1, h2, h3, h4⟩ := hspec_avoid oA oB e he
          exact ⟨by simp [Senv, h1, h3], by simp [Senv, h2, h4]⟩
        have hpull_spec : ∀ (ms : List ((Wire q × Wire q) × (Bool × Bool)))
            (g : (Wire q → Bool) → ℂ),
            (∀ e ∈ ms, e.1.1 ∈ Senv ∧ e.1.2 ∈ Senv) →
            DependsOn Senv g →
            wireBellSeq q ms (fun s => Mfun s * g s) =
              (fun s => Mfun s * wireBellSeq q ms g s) ∧
            DependsOn Senv (wireBellSeq q ms g) := by
          intro ms; induction ms with
          | nil => intro g _ hg; exact ⟨rfl, hg⟩
          | cons hd tl ihms =>
              intro g hm hg
              rw [wireBellSeq_cons, wireBellSeq_cons]
              have h0 := hm hd (List.mem_cons_self ..)
              rw [wireBellProj_mul_right hdisj_ke h0.1 h0.2 hd.2.1 hd.2.2 hdep_M]
              exact ihms _ (fun e he => hm e (List.mem_cons_of_mem _ he))
                (wireBellProj_dependsOn h0.1 h0.2 hd.2.1 hd.2.2 hg)
        rw [hrew_prod]
        obtain ⟨hseq_eq, hdep_final⟩ := hpull_spec (specMeas oA oB) env0 hspec_in_Senv hdep_env0
        exact ⟨wireBellSeq q (specMeas oA oB) env0, hdep_final, fun s => congrFun hseq_eq s⟩
      -- Finally construct the Pauli-frame decoder channel on `outWire`
      -- and verify exact `0` purified distance!
      let dec (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
          QuantumChannel (BitString q) Bool :=
        extractWireChannel outWire
          (pauliCorrList ((fullChain oA oB).map Prod.snd))
          (pauliCorrList_mem_unitaryGroup _)
      have htr3_smul (r : ℝ)
          (M : Matrix (Bool × (BitString q × BitString q))
            (Bool × (BitString q × BitString q)) ℂ) :
          traceOutThird (r • M) = (r : ℂ) • traceOutThird M := by
        ext _ _; simp [traceOutThird_apply, Complex.real_smul, Finset.mul_sum]
      have htr2_smul (r : ℝ)
          (M : Matrix (Bool × (BitString q × BitString q))
            (Bool × (BitString q × BitString q)) ℂ) :
          traceOutSecond (r • M) = (r : ℂ) • traceOutSecond M := by
        ext _ _; simp [traceOutSecond_apply, Complex.real_smul, Finset.mul_sum]
      have hdec_each (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
          let M : Matrix (Bool × (BitString q × BitString q))
              (Bool × (BitString q × BitString q)) ℂ :=
            P.condState (P.alicePairs x) (P.bobPairs y) oA oB
          (P.outProb (P.alicePairs x) (P.bobPairs y) oA oB : ℂ) •
            (QuantumChannel.idTensor Bool (dec oA oB)).apply
              (if ipFunc x y then traceOutSecond M else traceOutThird M) =
          (P.outProb (P.alicePairs x) (P.bobPairs y) oA oB : ℂ) • pureState bell := by
        intro M
        let p : ℝ := P.outProb (P.alicePairs x) (P.bobPairs y) oA oB
        let U : Matrix (Bool × (BitString q × BitString q))
            (Bool × (BitString q × BitString q)) ℂ :=
          P.unnormState (P.alicePairs x) (P.bobPairs y) oA oB
        change (p : ℂ) • _ = (p : ℂ) • pureState bell
        by_cases hpos : 0 < p
        · obtain ⟨env, henv, hfac⟩ := hfactor oA oB
          obtain ⟨c, _, happly, htr⟩ := extractWireChannel_of_factor (ipFunc x y) outWire
            (pauliCorrList ((fullChain oA oB).map Prod.snd))
            (pauliCorrList_mem_unitaryGroup _)
            (pauliXZList ((fullChain oA oB).map Prod.snd) bell.ofLp)
            (fun r b => pauliCorrList_apply _ bell.ofLp r b)
            (wireBellSeq q (allMeas oA oB) ψ₀) env hfac henv
          have hU_eq : U = pureState (WithLp.toLp 2
              (wireBellSeq q (allMeas oA oB) ψ₀ ∘ (wireStateEquiv q).symm)) := hunnorm_eq oA oB
          have hc_eq : (c : ℂ) = (p : ℂ) := by
            have htr' : U.trace = (c : ℂ) := by rw [hU_eq, htr]
            rw [← htr']
            exact (P.trace_unnormState_eq_ofReal (P.alicePairs x) (P.bobPairs y) oA oB).symm
          have hcond_eq : M = p⁻¹ • U := by
            refine (P.condState_eq (P.alicePairs x) (P.bobPairs y) oA oB).trans ?_
            rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
            rfl
          have htr_smul :
              (if ipFunc x y then traceOutSecond (p⁻¹ • U) else traceOutThird (p⁻¹ • U)) =
              ((p⁻¹ : ℝ) : ℂ) •
                (if ipFunc x y then traceOutSecond U else traceOutThird U) := by
            cases ipFunc x y
            · simp only [Bool.false_eq_true, ite_false]; exact htr3_smul _ _
            · simp only [ite_true]; exact htr2_smul _ _
          rw [hcond_eq, htr_smul, (QuantumChannel.idTensor Bool (dec oA oB)).apply_smul,
            hU_eq, happly, hc_eq, smul_smul, smul_smul, Complex.ofReal_inv,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
        · have hp0 : p = 0 :=
            le_antisymm (not_lt.mp hpos) (P.outProb_nonneg (P.alicePairs x) (P.bobPairs y) oA oB)
          simp [hp0]
      have hsum_bell :
          (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
            (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) • pureState bell) =
          pureState bell := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum,
          P.sum_outProb_eq_one (P.alicePairs x) (P.bobPairs y), Complex.ofReal_one, one_smul]
      cases hf : ipFunc x y
      · refine ⟨dec, ?_⟩
        have hsum_eq :
            (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
              (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
                (QuantumChannel.idTensor Bool (dec o.1 o.2)).apply
                  (traceOutThird (B := BitString q) (C := BitString q)
                    (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2))) =
            pureState bell := by
          have hrew (o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool)) :
              (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
                (QuantumChannel.idTensor Bool (dec o.1 o.2)).apply
                  (traceOutThird (B := BitString q) (C := BitString q)
                    (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)) =
              (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) • pureState bell := by
            have h := hdec_each o.1 o.2
            simp only [hf, Bool.false_eq_true, ite_false] at h
            exact h
          rw [Finset.sum_congr rfl fun o _ => hrew o, hsum_bell]
        exact (congrArg (fun ρ => purifiedDistance ρ (pureState bell)) hsum_eq).trans_le
          (purifiedDistance_self (isDensityMatrix_pureState norm_bell)).le
      · refine ⟨dec, ?_⟩
        have hsum_eq :
            (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
              (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
                (QuantumChannel.idTensor Bool (dec o.1 o.2)).apply
                  (traceOutSecond (B := BitString q) (C := BitString q)
                    (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2))) =
            pureState bell := by
          have hrew (o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool)) :
              (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
                (QuantumChannel.idTensor Bool (dec o.1 o.2)).apply
                  (traceOutSecond (B := BitString q) (C := BitString q)
                    (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)) =
              (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) • pureState bell := by
            have h := hdec_each o.1 o.2
            simp only [hf, ite_true] at h
            exact h
          rw [Finset.sum_congr rfl fun o _ => hrew o, hsum_bell]
        exact (congrArg (fun ρ => purifiedDistance ρ (pureState bell)) hsum_eq).trans_le
          (purifiedDistance_self (isDensityMatrix_pureState norm_bell)).le

/-- Corollary matching both measurement counts cited in Section 5.3 (`≤ 24 n` at L1209 and
`≤ 30 n` at L1187). -/
theorem gardenHose_ip_upper_bound_paper_counts (n : ℕ) :
    (ipGardenHoseProtocol n).numMeas ≤ 24 * n ∧ (ipGardenHoseProtocol n).numMeas ≤ 30 * n := by
  have h := (gardenHose_ip_upper_bound n).2.1
  omega

end GardenHoseUpperBound

end Papers.arxiv_2402_18648
