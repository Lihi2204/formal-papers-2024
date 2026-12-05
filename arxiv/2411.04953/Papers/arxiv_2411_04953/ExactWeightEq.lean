module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.ExactNor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Hamming-Weight Equality in `QNC^0_{wf}`

Unconditional exact depth-12, size-`O(n^2)` `QNC^0_{wf}` circuits computing `I_{|x| = a}` via
Fourier phase estimation and exact `NOR_t` (Høyer–Špalek 2005; Takahashi–Tani 2016).

## Main definitions

* `eqAnc`, `exactWeightEqCircuit`: exact depth-12, size-`O(n^2)` Hamming-weight-equality circuit
  over `qncWfGates`.

## Main results

* `depth_exactWeightEqCircuit_le`, `size_exactWeightEqCircuit_le`, `isOver_exactWeightEqCircuit`,
  `exactImplements_exactWeightEqCircuit`: exact specification and resource bounds.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Exact Hamming-Weight Equality `ExactWeightEq(n, a)` (Depth 12, Size `O(n^2)`) -/

/-- Exact 2-adic valuation helper for positive naturals (`2^v ∣ d` and `Odd (d / 2^v)`). -/
private def twoVal : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then twoVal ((n + 1) / 2) + 1 else 0

private theorem twoVal_spec (d : ℕ) (hd : 0 < d) :
    2 ^ twoVal d ∣ d ∧ (d / 2 ^ twoVal d) % 2 = 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => omega
    | succ m =>
      rw [twoVal]
      by_cases hev : (m + 1) % 2 = 0
      · rw [ite_eq_left hev]
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) one_lt_two
        have hpos : 0 < (m + 1) / 2 := by omega
        obtain ⟨hdvd, hodd⟩ := ih ((m + 1) / 2) hlt hpos
        obtain ⟨k, hk⟩ := hdvd
        have hmul : m + 1 = 2 ^ (twoVal ((m + 1) / 2) + 1) * k := by
          have h2 : m + 1 = 2 * ((m + 1) / 2) := by omega
          conv_lhs => rw [h2, hk]
          rw [pow_succ]; ring
        refine ⟨⟨k, hmul⟩, ?_⟩
        have hdiv : (m + 1) / 2 ^ (twoVal ((m + 1) / 2) + 1) = k := by
          conv_lhs => arg 1; rw [hmul]
          exact Nat.mul_div_cancel_left k (by positivity)
        have hdiv' : (m + 1) / 2 / 2 ^ twoVal ((m + 1) / 2) = k := by
          conv_lhs => arg 1; rw [hk]
          exact Nat.mul_div_cancel_left k (by positivity)
        rw [hdiv]
        rwa [hdiv'] at hodd
      · rw [ite_eq_right hev]
        exact ⟨by simp, by omega⟩

private def eqBits (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

private theorem lt_two_pow_eqBits (n : ℕ) : n < 2 ^ eqBits n :=
  Nat.lt_pow_succ_log_self one_lt_two n

private theorem two_pow_eqBits_le (n : ℕ) : 2 ^ eqBits n ≤ 2 * (n + 1) := by
  rw [eqBits, pow_succ]
  cases n with
  | zero => simp
  | succ m =>
    have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
    linarith

private theorem eqBits_le (n : ℕ) : eqBits n ≤ n + 1 := by
  cases n with
  | zero => simp [eqBits]
  | succ m =>
    have hlog : Nat.log 2 (m + 1) ≤ m := by
      have h1 : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
      omega
    dsimp [eqBits]; omega

private def phaseWidth (n : ℕ) : ℕ :=
  n + eqBits n + n * eqBits n + eqBits n * n

/-- Number of ancilla qubits used by the exact `QNC^0_{wf}` `ExactWeight_{n, k}` circuit. -/
def eqAnc (n : ℕ) : ℕ :=
  eqBits n + n * eqBits n + eqBits n * n + norAnc (eqBits n)

theorem eqAnc_le (n : ℕ) : eqAnc n ≤ 12 * (n + 1) ^ 2 := by
  have ht : eqBits n ≤ n + 1 := eqBits_le n
  have hpow : 2 ^ eqBits n ≤ 2 * (n + 1) := two_pow_eqBits_le n
  dsimp only [eqAnc]; rw [norAnc_eq]
  nlinarith

private def phXEmb (n : ℕ) : Fin n ↪ Fin (phaseWidth n) :=
  ⟨fun i => ⟨i.1, by dsimp [phaseWidth]; omega⟩, fun i j h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem phXEmb_val (n : ℕ) (i : Fin n) : (phXEmb n i).1 = i.1 := rfl

private def phQEmb (n : ℕ) : Fin (eqBits n) ↪ Fin (phaseWidth n) :=
  ⟨fun r => ⟨n + r.1, by dsimp [phaseWidth]; omega⟩, fun r₁ r₂ h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem phQEmb_val (n : ℕ) (r : Fin (eqBits n)) : (phQEmb n r).1 = n + r.1 := rfl

private def phXCEmb (n : ℕ) (i : Fin n) (r : Fin (eqBits n)) : Fin (phaseWidth n) :=
  ⟨n + eqBits n + i.1 * eqBits n + r.1, by
    dsimp [phaseWidth]
    have hmul : (i.1 + 1) * eqBits n ≤ n * eqBits n := Nat.mul_le_mul_right _ i.isLt
    nlinarith [r.isLt]⟩

private theorem phXCEmb_val (n : ℕ) (i : Fin n) (r : Fin (eqBits n)) :
    (phXCEmb n i r).1 = n + eqBits n + i.1 * eqBits n + r.1 := rfl

private theorem phXCEmb_inj (n : ℕ) {i₁ i₂ : Fin n} {r₁ r₂ : Fin (eqBits n)}
    (h : phXCEmb n i₁ r₁ = phXCEmb n i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h
  rw [phXCEmb_val, phXCEmb_val] at hv
  have h1 : i₁.1 * eqBits n + r₁.1 = i₂.1 * eqBits n + r₂.1 := by omega
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.1 + 1) * eqBits n ≤ i₂.1 * eqBits n := Nat.mul_le_mul_right _ hlt
      nlinarith [r₁.isLt, r₂.isLt]
    · have : (i₂.1 + 1) * eqBits n ≤ i₁.1 * eqBits n := Nat.mul_le_mul_right _ hgt
      nlinarith [r₁.isLt, r₂.isLt]
  exact ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

private def phQCEmb (n : ℕ) (r : Fin (eqBits n)) (i : Fin n) : Fin (phaseWidth n) :=
  ⟨n + eqBits n + n * eqBits n + r.1 * n + i.1, by
    dsimp [phaseWidth]
    have hmul : (r.1 + 1) * n ≤ eqBits n * n := Nat.mul_le_mul_right _ r.isLt
    nlinarith [i.isLt]⟩

private theorem phQCEmb_val (n : ℕ) (r : Fin (eqBits n)) (i : Fin n) :
    (phQCEmb n r i).1 = n + eqBits n + n * eqBits n + r.1 * n + i.1 := rfl

private theorem phQCEmb_inj (n : ℕ) {r₁ r₂ : Fin (eqBits n)} {i₁ i₂ : Fin n}
    (h : phQCEmb n r₁ i₁ = phQCEmb n r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  rw [phQCEmb_val, phQCEmb_val] at hv
  have h1 : r₁.1 * n + i₁.1 = r₂.1 * n + i₂.1 := by omega
  have hr : r₁.1 = r₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁.1 + 1) * n ≤ r₂.1 * n := Nat.mul_le_mul_right _ hlt
      nlinarith [i₁.isLt, i₂.isLt]
    · have : (r₂.1 + 1) * n ≤ r₁.1 * n := Nat.mul_le_mul_right _ hgt
      nlinarith [i₁.isLt, i₂.isLt]
  exact ⟨Fin.ext hr, Fin.ext (by nlinarith)⟩

private def phFanXEmb (n : ℕ) (i : Fin n) : Fin (eqBits n + 1) ↪ Fin (phaseWidth n) :=
  ⟨fun k => if hk : k.1 = 0 then phXEmb n i else phXCEmb n i ⟨k.1 - 1, by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [phXEmb_val, phXCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [phXEmb_val, phXCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val (phXCEmb_inj n h).2; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem phFanXEmb_apply (n : ℕ) (i : Fin n) (k : Fin (eqBits n + 1)) :
    phFanXEmb n i k =
      if hk : k.1 = 0 then phXEmb n i else phXCEmb n i ⟨k.1 - 1, by omega⟩ := rfl

private def phFanQEmb (n : ℕ) (r : Fin (eqBits n)) : Fin (n + 1) ↪ Fin (phaseWidth n) :=
  ⟨fun k => if hk : k.1 = 0 then phQEmb n r else phQCEmb n r ⟨k.1 - 1, by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [phQEmb_val, phQCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [phQEmb_val, phQCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val (phQCEmb_inj n h).2; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem phFanQEmb_apply (n : ℕ) (r : Fin (eqBits n)) (k : Fin (n + 1)) :
    phFanQEmb n r k =
      if hk : k.1 = 0 then phQEmb n r else phQCEmb n r ⟨k.1 - 1, by omega⟩ := rfl

/-- Parallel fanout of `x_i → xc_{i, ·}` and `q_r → qc_{r, ·}` in depth 1, size `n + eqBits n`. -/
private noncomputable def phFanLayer (n : ℕ) : LayeredCircuit (phaseWidth n) :=
  let fanX : List (PlacedGate (phaseWidth n)) :=
    (List.finRange n).map fun i => ⟨eqBits n + 1, fanoutGate (eqBits n), phFanXEmb n i⟩
  let fanQ : List (PlacedGate (phaseWidth n)) :=
    (List.finRange (eqBits n)).map fun r => ⟨n + 1, fanoutGate n, phFanQEmb n r⟩
  have hXdisj : fanX.Pairwise PlacedGateDisjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp fun {i j} hij =>
      placedGateDisjoint_iff.mpr fun a b h => ?_
    change phFanXEmb n i a = phFanXEmb n j b at h
    rw [phFanXEmb_apply, phFanXEmb_apply] at h
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · rw [dite_eq_left ha, dite_eq_left hb] at h; exact hij ((phXEmb n).injective h)
    · rw [dite_eq_left ha, dite_eq_right hb] at h
      have hv := congrArg Fin.val h; rw [phXEmb_val, phXCEmb_val] at hv; omega
    · rw [dite_eq_right ha, dite_eq_left hb] at h
      have hv := congrArg Fin.val h; rw [phXEmb_val, phXCEmb_val] at hv; omega
    · rw [dite_eq_right ha, dite_eq_right hb] at h; exact hij (phXCEmb_inj n h).1
  have hQdisj : fanQ.Pairwise PlacedGateDisjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (eqBits n))).imp
      fun {r₁ r₂} hr => placedGateDisjoint_iff.mpr fun a b h => ?_
    change phFanQEmb n r₁ a = phFanQEmb n r₂ b at h
    rw [phFanQEmb_apply, phFanQEmb_apply] at h
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · rw [dite_eq_left ha, dite_eq_left hb] at h; exact hr ((phQEmb n).injective h)
    · rw [dite_eq_left ha, dite_eq_right hb] at h
      have hv := congrArg Fin.val h; rw [phQEmb_val, phQCEmb_val] at hv; omega
    · rw [dite_eq_right ha, dite_eq_left hb] at h
      have hv := congrArg Fin.val h; rw [phQEmb_val, phQCEmb_val] at hv; omega
    · rw [dite_eq_right ha, dite_eq_right hb] at h; exact hr (phQCEmb_inj n h).1
  have hXQdisj : ∀ g₁ ∈ fanX, ∀ g₂ ∈ fanQ, PlacedGateDisjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂
    rw [placedGateDisjoint_iff]
    intro a b h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg₂
    change phFanXEmb n i a = phFanQEmb n r b at h
    rw [phFanXEmb_apply, phFanQEmb_apply] at h
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · rw [dite_eq_left ha, dite_eq_left hb] at h
      have hv := congrArg Fin.val h; rw [phXEmb_val, phQEmb_val] at hv; omega
    · rw [dite_eq_left ha, dite_eq_right hb] at h
      have hv := congrArg Fin.val h; rw [phXEmb_val, phQCEmb_val] at hv; omega
    · rw [dite_eq_right ha, dite_eq_left hb] at h
      have hv := congrArg Fin.val h; rw [phXCEmb_val, phQEmb_val] at hv; omega
    · rw [dite_eq_right ha, dite_eq_right hb] at h
      have hv := congrArg Fin.val h; rw [phXCEmb_val, phQCEmb_val] at hv
      have hmul : (i.1 + 1) * eqBits n ≤ n * eqBits n := Nat.mul_le_mul_right _ i.isLt
      have ha_lt : a.1 < eqBits n + 1 := a.isLt
      have ha1 : a.1 - 1 < eqBits n := by omega
      dsimp only at hv; nlinarith
  { layers := [{ singles := []
                 multis := fanX ++ fanQ
                 singles_arity := fun _ h => nomatch h
                 multis_disjoint := List.pairwise_append.mpr ⟨hXdisj, hQdisj, hXQdisj⟩ }]
    finalSingles := []
    finalSingles_arity := fun _ h => nomatch h }

private noncomputable def phAngle (n : ℕ) (r : Fin (eqBits n)) : ℝ :=
  2 * Real.pi * (2 ^ r.1 : ℝ) / (2 ^ eqBits n : ℝ)

private def phCPPairEmb (n : ℕ) (i : Fin n) (r : Fin (eqBits n)) : Fin 2 ↪ Fin (phaseWidth n) :=
  ⟨fun k => if k = 0 then phXCEmb n i r else phQCEmb n r i, fun a b h => by
    fin_cases a <;> fin_cases b
    · rfl
    · have hv := congrArg Fin.val h
      simp only [Fin.mk_zero, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        phXCEmb_val, phQCEmb_val] at hv
      have hmul : (i.1 + 1) * eqBits n ≤ n * eqBits n := Nat.mul_le_mul_right _ i.isLt
      nlinarith [r.isLt]
    · have hv := congrArg Fin.val h
      simp only [Fin.mk_zero, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        phXCEmb_val, phQCEmb_val] at hv
      have hmul : (i.1 + 1) * eqBits n ≤ n * eqBits n := Nat.mul_le_mul_right _ i.isLt
      nlinarith [r.isLt]
    · rfl⟩

private theorem phCPPairEmb_apply (n : ℕ) (i : Fin n) (r : Fin (eqBits n)) (k : Fin 2) :
    phCPPairEmb n i r k = if k = 0 then phXCEmb n i r else phQCEmb n r i := rfl

/-- Parallel layer of `n * eqBits n` controlled-phase gates on `(xc_{i, r}, qc_{r, i})`. -/
private noncomputable def phCPhaseLayer (n : ℕ) : LayeredCircuit (phaseWidth n) :=
  let pairs : List (Fin n × Fin (eqBits n)) :=
    (List.finRange n).flatMap fun i => (List.finRange (eqBits n)).map fun r => (i, r)
  have hpnd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange _).map (fun r₁ r₂ h => by injection h), ?_⟩
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp fun {i j} hij p hp1 hp2 => by
      obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨r₂, _, hEq⟩ := List.mem_map.mp hp2
      exact hij (Prod.mk.inj hEq).1.symm
  { layers := [{ singles := []
                 multis := pairs.map fun p => ⟨2, cphaseGate (phAngle n p.2), phCPPairEmb n p.1 p.2⟩
                 singles_arity := fun _ h => nomatch h
                 multis_disjoint := by
                   rw [List.pairwise_map]
                   refine (List.nodup_iff_pairwise_ne.mp hpnd).imp fun {p₁ p₂} hne =>
                     placedGateDisjoint_iff.mpr fun a b h => ?_
                   change phCPPairEmb n p₁.1 p₁.2 a = phCPPairEmb n p₂.1 p₂.2 b at h
                   fin_cases a <;> fin_cases b <;>
                     simp only [phCPPairEmb_apply, Fin.mk_zero, Fin.mk_one, Fin.one_eq_zero_iff,
                       Nat.reduceEqDiff, ↓reduceIte] at h
                   · obtain ⟨hi, hr⟩ := phXCEmb_inj n h; exact hne (Prod.ext hi hr)
                   · have hv := congrArg Fin.val h; rw [phXCEmb_val, phQCEmb_val] at hv
                     have hmul : (p₁.1.1 + 1) * eqBits n ≤ n * eqBits n :=
                       Nat.mul_le_mul_right _ p₁.1.isLt
                     nlinarith [p₁.2.isLt]
                   · have hv := congrArg Fin.val h; rw [phXCEmb_val, phQCEmb_val] at hv
                     have hmul : (p₂.1.1 + 1) * eqBits n ≤ n * eqBits n :=
                       Nat.mul_le_mul_right _ p₂.1.isLt
                     nlinarith [p₂.2.isLt]
                   · obtain ⟨hr, hi⟩ := phQCEmb_inj n h; exact hne (Prod.ext hi hr) }]
    finalSingles := []
    finalSingles_arity := fun _ h => nomatch h }

/-- Depth-3 Fourier phase-encoding circuit `U_phase(n, a)` on `phaseWidth n` qubits. -/
private noncomputable def weightPhaseCircuit (n a : ℕ) : LayeredCircuit (phaseWidth n) :=
  LayeredCircuit.seq
    [parallelHadamard (phQEmb n), phFanLayer n, phCPhaseLayer n, phFanLayer n,
      parallelPhase (phQEmb n) (fun r => -((a : ℝ) * phAngle n r)),
      parallelHadamard (phQEmb n)]

private theorem depth_weightPhaseCircuit (n a : ℕ) : (weightPhaseCircuit n a).depth = 3 := by
  rw [weightPhaseCircuit, LayeredCircuit.depth_seq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    depth_parallelHadamard, depth_parallelPhase]
  simp [phFanLayer, phCPhaseLayer, LayeredCircuit.depth_eq]

private theorem size_weightPhaseCircuit (n a : ℕ) :
    (weightPhaseCircuit n a).size = 2 * (n + eqBits n) + n * eqBits n := by
  have h1 : (phFanLayer n).size = n + eqBits n := by
    simp [phFanLayer, LayeredCircuit.size_eq]
  have h2 : (phCPhaseLayer n).size = n * eqBits n := by
    simp only [phCPhaseLayer, LayeredCircuit.size_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.length_map, List.length_flatMap, List.length_finRange]
    simp [List.map_const']
  simp [weightPhaseCircuit, h1, h2, LayeredCircuit.size_seq, size_parallelHadamard,
    size_parallelPhase]
  ring

private theorem isOver_weightPhaseCircuit (n a : ℕ) :
    (weightPhaseCircuit n a).IsOver qncWfGates := by
  refine LayeredCircuit.isOver_seq fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  have hF : (phFanLayer n).IsOver qncWfGates := by
    rw [LayeredCircuit.isOver_iff]
    intro L hL g hg
    simp only [phFanLayer, List.mem_singleton] at hL; subst hL
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩ | ⟨r, _, rfl⟩
    · exact fanoutGate_mem_qncWfGates _
    · exact fanoutGate_mem_qncWfGates _
  have hCP : (phCPhaseLayer n).IsOver qncWfGates := by
    rw [LayeredCircuit.isOver_iff]
    intro L hL g hg
    simp only [phCPhaseLayer, List.mem_singleton] at hL; subst hL
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
    exact qncGates_subset_qncWfGates (cphaseGate_mem_qncGates _)
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isOver_parallelHadamard _ _
  · exact hF
  · exact hCP
  · exact hF
  · exact isOver_parallelPhase _ _ _
  · exact isOver_parallelHadamard _ _

private def phStateXQ (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool)
    (s : Bool) : Fin (phaseWidth n) → Bool := fun p =>
  if h1 : p.1 < n then x ⟨p.1, h1⟩
  else if h2 : p.1 < n + eqBits n then q ⟨p.1 - n, by omega⟩
  else if s then
    if h3 : p.1 < n + eqBits n + n * eqBits n then
      x ⟨(p.1 - (n + eqBits n)) / eqBits n, by
        have htpos : 0 < eqBits n := Nat.succ_pos _
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
    else
      q ⟨(p.1 - (n + eqBits n + n * eqBits n)) / n, by
        have hpos : 0 < n := by
          by_contra h0; push Not at h0
          have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
          have hlt := p.isLt; subst hn0; simp [phaseWidth] at hlt; omega
        exact Nat.div_lt_of_lt_mul (by
          have hcomm : n * eqBits n = eqBits n * n := mul_comm _ _
          have hlt := p.isLt; dsimp [phaseWidth] at hlt; omega)⟩
  else false

private theorem phStateXQ_x (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool) (s : Bool)
    (i : Fin n) : phStateXQ n x q s (phXEmb n i) = x i := by
  simp [phStateXQ, phXEmb_val, i.isLt]

private theorem phStateXQ_q (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool) (s : Bool)
    (r : Fin (eqBits n)) : phStateXQ n x q s (phQEmb n r) = q r := by
  have h1 : ¬(n + r.1 < n) := by omega
  have h2 : n + r.1 < n + eqBits n := by omega
  simp [phStateXQ, phQEmb_val, h1, h2]

private theorem phStateXQ_xc (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool) (s : Bool)
    (i : Fin n) (r : Fin (eqBits n)) :
    phStateXQ n x q s (phXCEmb n i r) = (if s then x i else false) := by
  have h1 : ¬((phXCEmb n i r).1 < n) := by rw [phXCEmb_val]; omega
  have h2 : ¬((phXCEmb n i r).1 < n + eqBits n) := by rw [phXCEmb_val]; omega
  have h3 : (phXCEmb n i r).1 < n + eqBits n + n * eqBits n := by
    rw [phXCEmb_val]
    have hmul : (i.1 + 1) * eqBits n ≤ n * eqBits n := Nat.mul_le_mul_right _ i.isLt
    nlinarith [r.isLt]
  dsimp only [phStateXQ]
  rw [dite_eq_right h1, dite_eq_right h2]
  cases s
  · simp
  · rw [ite_eq_left rfl, dite_eq_left h3]
    congr 1; apply Fin.ext; dsimp only
    rw [phXCEmb_val]
    have hsub : n + eqBits n + i.1 * eqBits n + r.1 - (n + eqBits n) = r.1 + eqBits n * i.1 := by
      have : i.1 * eqBits n = eqBits n * i.1 := mul_comm _ _
      omega
    have htpos : 0 < eqBits n := Nat.succ_pos _
    rw [hsub, Nat.add_mul_div_left r.1 i.1 htpos, Nat.div_eq_of_lt r.isLt, zero_add]

private theorem phStateXQ_qc (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool) (s : Bool)
    (r : Fin (eqBits n)) (i : Fin n) :
    phStateXQ n x q s (phQCEmb n r i) = (if s then q r else false) := by
  have h1 : ¬((phQCEmb n r i).1 < n) := by rw [phQCEmb_val]; omega
  have h2 : ¬((phQCEmb n r i).1 < n + eqBits n) := by rw [phQCEmb_val]; omega
  have h3 : ¬((phQCEmb n r i).1 < n + eqBits n + n * eqBits n) := by rw [phQCEmb_val]; omega
  dsimp only [phStateXQ]
  rw [dite_eq_right h1, dite_eq_right h2]
  cases s
  · simp
  · rw [ite_eq_left rfl, dite_eq_right h3]
    congr 1; apply Fin.ext; dsimp only
    rw [phQCEmb_val]
    have hsub : n + eqBits n + n * eqBits n + r.1 * n + i.1 - (n + eqBits n + n * eqBits n) =
        i.1 + n * r.1 := by
      have : r.1 * n = n * r.1 := mul_comm _ _
      omega
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by have := i.isLt; omega)
    rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, zero_add]

private theorem placedGate_eval_embedState {k N : ℕ} (U : Gate k) (e : Fin k ↪ Fin N)
    (u : Fin N → Bool) (ψ : Qubits k) :
    PlacedGate.eval ⟨k, U, e⟩ (embedState e u ψ) = embedState e u (unitaryEquiv U ψ) := by
  have h1 : PlacedGate.eval ⟨k, U, e⟩ (embedState e u ψ) =
      ((LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).mapWires e).eval
        (embedState e u ψ) := by
    simp [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_mapWires, Circuit.mapWires,
      PlacedGate.mapWires, Function.Embedding.refl_trans]
  rw [h1, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
    LayeredCircuit.matrix_singleGate]
  have hmat : (⟨k, U, Function.Embedding.refl _⟩ : PlacedGate k).matrix = U := by
    apply Subtype.ext; ext a b
    rw [PlacedGate.matrix_apply, ite_eq_left (fun j hj => absurd ⟨j, rfl⟩ hj)]; rfl
  rw [hmat]

private theorem eval_phFanLayer_ket (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool)
    (s : Bool) :
    (phFanLayer n).eval (ket (phStateXQ n x q s)) = ket (phStateXQ n x q (!s)) := by
  -- Evaluate the list of disjoint fanout gates sequentially!
  rw [LayeredCircuit.eval_eq]
  simp only [phFanLayer, LayeredCircuit.toCircuit_eq, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil]
  rw [Circuit.eval_append]
  -- Intermediate state: xc flipped, qc still at `s`
  let mid : Fin (phaseWidth n) → Bool := fun p =>
    if p.1 < n + eqBits n + n * eqBits n then phStateXQ n x q (!s) p else phStateXQ n x q s p
  have hstepX : ∀ (ls : List (Fin n)) (hnd : ls.Nodup) (u : Fin (phaseWidth n) → Bool),
      (∀ i : Fin n, u (phXEmb n i) = x i) →
      (∀ i ∈ ls, ∀ r : Fin (eqBits n), u (phXCEmb n i r) = if s then x i else false) →
      Circuit.eval (ls.map fun i =>
          (⟨eqBits n + 1, fanoutGate (eqBits n), phFanXEmb n i⟩ : PlacedGate (phaseWidth n)))
          (ket u) =
        ket (fun p =>
          if hp : ∃ i ∈ ls, ∃ r : Fin (eqBits n), phXCEmb n i r = p then
            if !s then x hp.choose else false
          else u p) := by
    intro ls
    induction ls with
    | nil => intro _ u _ _; simp
    | cons i rest ih =>
      intro hnd u hux huxc
      obtain ⟨hinot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, Circuit.eval_cons]
      have hg : PlacedGate.eval (⟨eqBits n + 1, fanoutGate (eqBits n), phFanXEmb n i⟩ :
          PlacedGate (phaseWidth n)) (ket u) =
          ket (fun p => if ∃ r : Fin (eqBits n), phXCEmb n i r = p then
            if !s then x i else false else u p) := by
        have hu_emb : ket u = embedState (phFanXEmb n i) u
            (ket (consBit (x i) (fun _ : Fin (eqBits n) => if s then x i else false))) := by
          rw [embedState_ket]; congr 1; funext p
          by_cases hp : ∃ k, phFanXEmb n i k = p
          · obtain ⟨k, rfl⟩ := hp; rw [glue_apply_emb, phFanXEmb_apply]
            by_cases hk0 : k.1 = 0
            · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero, hux]
            · rw [dite_eq_right hk0]
              have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
              conv_rhs => rw [hs]
              rw [consBit_apply, Fin.cons_succ, huxc i List.mem_cons_self]
          · exact (glue_of_not _ _ _ (forall_not_of_not_exists hp)).symm
        rw [hu_emb, placedGate_eval_embedState, eval_fanoutGate_ket, embedState_ket]
        congr 1; funext p
        by_cases hp : ∃ k, phFanXEmb n i k = p
        · obtain ⟨k, rfl⟩ := hp; rw [glue_apply_emb, phFanXEmb_apply]
          by_cases hk0 : k.1 = 0
          · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
            have hnot : ¬∃ r : Fin (eqBits n), phXCEmb n i r = phXEmb n i := by
              rintro ⟨r, h⟩; have hv :=
                congrArg Fin.val h; rw [phXCEmb_val, phXEmb_val] at hv; omega
            rw [ite_eq_right hnot, hux]
          · rw [dite_eq_right hk0]
            have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hex : ∃ r : Fin (eqBits n), phXCEmb n i r = phXCEmb n i ⟨k.1 - 1, by omega⟩ :=
              ⟨⟨k.1 - 1, by omega⟩, rfl⟩
            conv_lhs => rw [hs]
            rw [consBit_apply, Fin.cons_succ, ite_eq_left hex]
            cases s <;> cases x i <;> rfl
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hp)]
          have hnot : ¬∃ r : Fin (eqBits n), phXCEmb n i r = p := by
            rintro ⟨r, rfl⟩
            exact hp ⟨⟨r.1 + 1, by have := r.isLt; omega⟩,
              by rw [phFanXEmb_apply, dite_eq_right (Nat.succ_ne_zero r.1)]; rfl⟩
          rw [ite_eq_right hnot]
      rw [hg]
      set u1 : Fin (phaseWidth n) → Bool := fun p =>
        if ∃ r : Fin (eqBits n), phXCEmb n i r = p then if !s then x i else false else u p
      have hu1x (j : Fin n) : u1 (phXEmb n j) = x j := by
        have hnot : ¬∃ r : Fin (eqBits n), phXCEmb n i r = phXEmb n j := by
          rintro ⟨r, h⟩; have hv := congrArg Fin.val h; rw [phXCEmb_val, phXEmb_val] at hv; omega
        dsimp only [u1]; rw [ite_eq_right hnot, hux]
      have hu1xc (j : Fin n) (hj : j ∈ rest) (r : Fin (eqBits n)) :
          u1 (phXCEmb n j r) = if s then x j else false := by
        have hnot : ¬∃ r' : Fin (eqBits n), phXCEmb n i r' = phXCEmb n j r := by
          rintro ⟨r', h⟩; exact hinot ((phXCEmb_inj n h).1 ▸ hj)
        dsimp only [u1]; rw [ite_eq_right hnot, huxc j (List.mem_cons_of_mem _ hj) r]
      rw [ih hnd' u1 hu1x hu1xc]
      congr 1; funext p
      by_cases hpi : ∃ r : Fin (eqBits n), phXCEmb n i r = p
      · have hnotR : ¬∃ j ∈ rest, ∃ r : Fin (eqBits n), phXCEmb n j r = p := by
          rintro ⟨j, hj, r', hr'⟩; obtain ⟨r, hr⟩ := hpi
          exact hinot ((phXCEmb_inj n (hr.trans hr'.symm)).1 ▸ hj)
        have hexC : ∃ j ∈ i :: rest, ∃ r : Fin (eqBits n), phXCEmb n j r = p :=
          ⟨i, List.mem_cons_self, hpi⟩
        have hch : hexC.choose = i := by
          obtain ⟨_, r', hr'⟩ := hexC.choose_spec; obtain ⟨r, hr⟩ := hpi
          exact (phXCEmb_inj n (hr'.trans hr.symm)).1
        rw [dite_eq_right hnotR, dite_eq_left hexC, hch]
        dsimp only [u1]; rw [ite_eq_left hpi]
      · have hiff : (∃ j ∈ rest, ∃ r : Fin (eqBits n), phXCEmb n j r = p) ↔
            (∃ j ∈ i :: rest, ∃ r : Fin (eqBits n), phXCEmb n j r = p) :=
          ⟨fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩, fun ⟨j, hj, h⟩ =>
            (List.mem_cons.mp hj).elim (fun hji => absurd (hji ▸ h) hpi) fun hr => ⟨j, hr, h⟩⟩
        by_cases hR : ∃ j ∈ rest, ∃ r : Fin (eqBits n), phXCEmb n j r = p
        · have hC := hiff.mp hR
          have hch : hR.choose = hC.choose := by
            obtain ⟨_, r₁, h₁⟩ := hR.choose_spec; obtain ⟨_, r₂, h₂⟩ := hC.choose_spec
            exact (phXCEmb_inj n (h₁.trans h₂.symm)).1
          rw [dite_eq_left hR, dite_eq_left hC, hch]
        · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
          dsimp only [u1]; rw [ite_eq_right hpi]
  have hstepQ : ∀ (ls : List (Fin (eqBits n))) (hnd : ls.Nodup) (u : Fin (phaseWidth n) → Bool),
      (∀ r : Fin (eqBits n), u (phQEmb n r) = q r) →
      (∀ r ∈ ls, ∀ i : Fin n, u (phQCEmb n r i) = if s then q r else false) →
      Circuit.eval (ls.map fun r =>
          (⟨n + 1, fanoutGate n, phFanQEmb n r⟩ : PlacedGate (phaseWidth n)))
          (ket u) =
        ket (fun p =>
          if hp : ∃ r ∈ ls, ∃ i : Fin n, phQCEmb n r i = p then
            if !s then q hp.choose else false
          else u p) := by
    intro ls
    induction ls with
    | nil => intro _ u _ _; simp
    | cons r rest ih =>
      intro hnd u huq huqc
      obtain ⟨hrnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, Circuit.eval_cons]
      have hg : PlacedGate.eval (⟨n + 1, fanoutGate n, phFanQEmb n r⟩ :
          PlacedGate (phaseWidth n)) (ket u) =
          ket (fun p => if ∃ i : Fin n, phQCEmb n r i = p then
            if !s then q r else false else u p) := by
        have hu_emb : ket u = embedState (phFanQEmb n r) u
            (ket (consBit (q r) (fun _ : Fin n => if s then q r else false))) := by
          rw [embedState_ket]; congr 1; funext p
          by_cases hp : ∃ k, phFanQEmb n r k = p
          · obtain ⟨k, rfl⟩ := hp; rw [glue_apply_emb, phFanQEmb_apply]
            by_cases hk0 : k.1 = 0
            · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero, huq]
            · rw [dite_eq_right hk0]
              have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
              conv_rhs => rw [hs]
              rw [consBit_apply, Fin.cons_succ, huqc r List.mem_cons_self]
          · exact (glue_of_not _ _ _ (forall_not_of_not_exists hp)).symm
        rw [hu_emb, placedGate_eval_embedState, eval_fanoutGate_ket, embedState_ket]
        congr 1; funext p
        by_cases hp : ∃ k, phFanQEmb n r k = p
        · obtain ⟨k, rfl⟩ := hp; rw [glue_apply_emb, phFanQEmb_apply]
          by_cases hk0 : k.1 = 0
          · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
            have hnot : ¬∃ i : Fin n, phQCEmb n r i = phQEmb n r := by
              rintro ⟨i, h⟩; have hv :=
                congrArg Fin.val h; rw [phQCEmb_val, phQEmb_val] at hv; omega
            rw [ite_eq_right hnot, huq]
          · rw [dite_eq_right hk0]
            have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hex : ∃ i : Fin n, phQCEmb n r i = phQCEmb n r ⟨k.1 - 1, by omega⟩ :=
              ⟨⟨k.1 - 1, by omega⟩, rfl⟩
            conv_lhs => rw [hs]
            rw [consBit_apply, Fin.cons_succ, ite_eq_left hex]
            cases s <;> cases q r <;> rfl
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hp)]
          have hnot : ¬∃ i : Fin n, phQCEmb n r i = p := by
            rintro ⟨i, rfl⟩
            exact hp ⟨⟨i.1 + 1, by have := i.isLt; omega⟩,
              by rw [phFanQEmb_apply, dite_eq_right (Nat.succ_ne_zero i.1)]; rfl⟩
          rw [ite_eq_right hnot]
      rw [hg]
      set u1 : Fin (phaseWidth n) → Bool := fun p =>
        if ∃ i : Fin n, phQCEmb n r i = p then if !s then q r else false else u p
      have hu1q (r' : Fin (eqBits n)) : u1 (phQEmb n r') = q r' := by
        have hnot : ¬∃ i : Fin n, phQCEmb n r i = phQEmb n r' := by
          rintro ⟨i, h⟩; have hv := congrArg Fin.val h; rw [phQCEmb_val, phQEmb_val] at hv; omega
        dsimp only [u1]; rw [ite_eq_right hnot, huq]
      have hu1qc (r' : Fin (eqBits n)) (hr' : r' ∈ rest) (i : Fin n) :
          u1 (phQCEmb n r' i) = if s then q r' else false := by
        have hnot : ¬∃ i' : Fin n, phQCEmb n r i' = phQCEmb n r' i := by
          rintro ⟨i', h⟩; exact hrnot ((phQCEmb_inj n h).1 ▸ hr')
        dsimp only [u1]; rw [ite_eq_right hnot, huqc r' (List.mem_cons_of_mem _ hr') i]
      rw [ih hnd' u1 hu1q hu1qc]
      congr 1; funext p
      by_cases hpr : ∃ i : Fin n, phQCEmb n r i = p
      · have hnotR : ¬∃ r' ∈ rest, ∃ i : Fin n, phQCEmb n r' i = p := by
          rintro ⟨r', hr', i', hi'⟩; obtain ⟨i, hi⟩ := hpr
          exact hrnot ((phQCEmb_inj n (hi.trans hi'.symm)).1 ▸ hr')
        have hexC : ∃ r' ∈ r :: rest, ∃ i : Fin n, phQCEmb n r' i = p :=
          ⟨r, List.mem_cons_self, hpr⟩
        have hch : hexC.choose = r := by
          obtain ⟨_, i', hi'⟩ := hexC.choose_spec; obtain ⟨i, hi⟩ := hpr
          exact (phQCEmb_inj n (hi'.trans hi.symm)).1
        rw [dite_eq_right hnotR, dite_eq_left hexC, hch]
        dsimp only [u1]; rw [ite_eq_left hpr]
      · have hiff : (∃ r' ∈ rest, ∃ i : Fin n, phQCEmb n r' i = p) ↔
            (∃ r' ∈ r :: rest, ∃ i : Fin n, phQCEmb n r' i = p) :=
          ⟨fun ⟨r', hr', h⟩ => ⟨r', List.mem_cons_of_mem _ hr', h⟩, fun ⟨r', hr', h⟩ =>
            (List.mem_cons.mp hr').elim (fun hrr => absurd (hrr ▸ h) hpr) fun hr => ⟨r', hr, h⟩⟩
        by_cases hR : ∃ r' ∈ rest, ∃ i : Fin n, phQCEmb n r' i = p
        · have hC := hiff.mp hR
          have hch : hR.choose = hC.choose := by
            obtain ⟨_, i₁, h₁⟩ := hR.choose_spec; obtain ⟨_, i₂, h₂⟩ := hC.choose_spec
            exact (phQCEmb_inj n (h₁.trans h₂.symm)).1
          rw [dite_eq_left hR, dite_eq_left hC, hch]
        · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
          dsimp only [u1]; rw [ite_eq_right hpr]
  rw [hstepX (List.finRange n) (List.nodup_finRange n) (phStateXQ n x q s)
    (phStateXQ_x n x q s) (fun i _ r => phStateXQ_xc n x q s i r)]
  have hmid_eq : (fun p => if hp : ∃ i ∈ List.finRange n, ∃ r : Fin (eqBits n), phXCEmb n i r = p
      then if !s then x hp.choose else false else phStateXQ n x q s p) = mid := by
    funext p
    by_cases h1 : p.1 < n
    · have hnot : ¬∃ i ∈ List.finRange n, ∃ r : Fin (eqBits n), phXCEmb n i r = p := by
        rintro ⟨i, _, r, h⟩; have hv := congrArg Fin.val h; rw [phXCEmb_val] at hv; omega
      rw [dite_eq_right hnot]; dsimp only [mid]; rw [ite_eq_left (by omega)]
      simp [phStateXQ, h1]
    · by_cases h2 : p.1 < n + eqBits n
      · have hnot : ¬∃ i ∈ List.finRange n, ∃ r : Fin (eqBits n), phXCEmb n i r = p := by
          rintro ⟨i, _, r, h⟩; have hv := congrArg Fin.val h; rw [phXCEmb_val] at hv; omega
        rw [dite_eq_right hnot]; dsimp only [mid]; rw [ite_eq_left (by omega)]
        simp [phStateXQ, h1, h2]
      · by_cases h3 : p.1 < n + eqBits n + n * eqBits n
        · let i₀ : Fin n := ⟨(p.1 - (n + eqBits n)) / eqBits n,
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          let r₀ : Fin (eqBits n) := ⟨(p.1 - (n + eqBits n)) % eqBits n,
            Nat.mod_lt _ (Nat.succ_pos _)⟩
          have hp_eq : phXCEmb n i₀ r₀ = p := Fin.ext (by
            rw [phXCEmb_val]; dsimp only [i₀, r₀]
            have hdm := Nat.div_add_mod (p.1 - (n + eqBits n)) (eqBits n)
            rw [mul_comm] at hdm; omega)
          have hex : ∃ i ∈ List.finRange n, ∃ r : Fin (eqBits n), phXCEmb n i r = p :=
            ⟨i₀, List.mem_finRange i₀, r₀, hp_eq⟩
          have hch : hex.choose = i₀ := by
            obtain ⟨_, r', hr'⟩ := hex.choose_spec
            exact (phXCEmb_inj n (hr'.trans hp_eq.symm)).1
          rw [dite_eq_left hex, hch]; dsimp only [mid]; rw [ite_eq_left h3, ← hp_eq, phStateXQ_xc]
        · have hnot : ¬∃ i ∈ List.finRange n, ∃ r : Fin (eqBits n), phXCEmb n i r = p := by
            rintro ⟨i, _, r, h⟩; have hv := congrArg Fin.val h; rw [phXCEmb_val] at hv
            have hmul : (i.1 + 1) * eqBits n ≤ n * eqBits n := Nat.mul_le_mul_right _ i.isLt
            nlinarith [r.isLt]
          rw [dite_eq_right hnot]; dsimp only [mid]; rw [ite_eq_right h3]
  rw [hmid_eq]
  have hmid_q (r : Fin (eqBits n)) : mid (phQEmb n r) = q r := by
    dsimp only [mid]; rw [ite_eq_left (by rw [phQEmb_val]; omega), phStateXQ_q]
  have hmid_qc (r : Fin (eqBits n)) (_ : r ∈ List.finRange (eqBits n)) (i : Fin n) :
      mid (phQCEmb n r i) = if s then q r else false := by
    dsimp only [mid]; rw [ite_eq_right (by rw [phQCEmb_val]; omega), phStateXQ_qc]
  rw [hstepQ (List.finRange (eqBits n)) (List.nodup_finRange _) mid hmid_q hmid_qc]
  congr 1; funext p
  by_cases h3 : p.1 < n + eqBits n + n * eqBits n
  · have hnot : ¬∃ r ∈ List.finRange (eqBits n), ∃ i : Fin n, phQCEmb n r i = p := by
      rintro ⟨r, _, i, h⟩; have hv := congrArg Fin.val h; rw [phQCEmb_val] at hv; omega
    rw [dite_eq_right hnot]; dsimp only [mid]; rw [ite_eq_left h3]
  · have hn : 0 < n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
      have hlt := p.isLt; subst hn0; simp [phaseWidth] at hlt; omega
    let r₀ : Fin (eqBits n) := ⟨(p.1 - (n + eqBits n + n * eqBits n)) / n,
      Nat.div_lt_of_lt_mul (by
        have hcomm : n * eqBits n = eqBits n * n := mul_comm _ _
        have := p.isLt; dsimp [phaseWidth] at this; omega)⟩
    let i₀ : Fin n := ⟨(p.1 - (n + eqBits n + n * eqBits n)) % n, Nat.mod_lt _ hn⟩
    have hp_eq : phQCEmb n r₀ i₀ = p := Fin.ext (by
      rw [phQCEmb_val]; dsimp only [r₀, i₀]
      have hdm := Nat.div_add_mod (p.1 - (n + eqBits n + n * eqBits n)) n
      rw [mul_comm] at hdm; omega)
    have hex : ∃ r ∈ List.finRange (eqBits n), ∃ i : Fin n, phQCEmb n r i = p :=
      ⟨r₀, List.mem_finRange r₀, i₀, hp_eq⟩
    have hch : hex.choose = r₀ := by
      obtain ⟨_, i', hi'⟩ := hex.choose_spec
      exact (phQCEmb_inj n (hi'.trans hp_eq.symm)).1
    rw [dite_eq_left hex, hch, ← hp_eq, phStateXQ_qc]

private theorem eval_phCPhaseLayer_ket (n : ℕ) (x : Fin n → Bool) (q : Fin (eqBits n) → Bool) :
    (phCPhaseLayer n).eval (ket (phStateXQ n x q true)) =
      (∏ r : Fin (eqBits n),
        (if q r then Complex.exp (((hammingWeight x : ℝ) * phAngle n r : ℝ) * Complex.I) else 1)) •
      ket (phStateXQ n x q true) := by
  let pairs : List (Fin n × Fin (eqBits n)) :=
    (List.finRange n).flatMap fun i => (List.finRange (eqBits n)).map fun r => (i, r)
  have heval_list : ∀ (ls : List (Fin n × Fin (eqBits n))) (w : Fin (phaseWidth n) → Bool),
      Circuit.eval (ls.map fun p =>
          (⟨2, cphaseGate (phAngle n p.2), phCPPairEmb n p.1 p.2⟩ : PlacedGate (phaseWidth n)))
          (ket w) =
        (ls.map fun p => if w (phXCEmb n p.1 p.2) && w (phQCEmb n p.2 p.1) then
            Complex.exp ((phAngle n p.2 : ℂ) * Complex.I) else 1).prod • ket w := by
    intro ls w
    induction ls with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, Circuit.eval_cons, List.prod_cons]
      have h1 : PlacedGate.eval
          (⟨2, cphaseGate (phAngle n p.2), phCPPairEmb n p.1 p.2⟩ : PlacedGate (phaseWidth n))
          (ket w) =
          (if w (phXCEmb n p.1 p.2) && w (phQCEmb n p.2 p.1) then
            Complex.exp ((phAngle n p.2 : ℂ) * Complex.I) else 1) • ket w := by
        ext y
        rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, ket_apply]
        rw [Finset.sum_eq_single w]
        · rw [ket_apply, ite_eq_left rfl, mul_one, PlacedGate.matrix_apply, cphaseGate_apply]
          by_cases hyw : y = w
          · subst hyw
            rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_left rfl]
            simp [phCPPairEmb_apply]
          · rw [ite_eq_right hyw, mul_zero]
            by_cases hA : ∀ j, (¬∃ k : Fin 2, phCPPairEmb n p.1 p.2 k = j) → y j = w j
            · rw [ite_eq_left hA]
              have hne : y ∘ phCPPairEmb n p.1 p.2 ≠ w ∘ phCPPairEmb n p.1 p.2 := fun h =>
                hyw (funext fun j => by
                  by_cases hj : ∃ k : Fin 2, phCPPairEmb n p.1 p.2 k = j
                  · obtain ⟨k, rfl⟩ := hj; exact congrFun h k
                  · exact hA j hj)
              rw [ite_eq_right hne]
            · rw [ite_eq_right hA]
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, map_smul, ih, smul_smul, mul_comm]
  rw [LayeredCircuit.eval_eq]
  simp only [phCPhaseLayer, LayeredCircuit.toCircuit_eq, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil]
  rw [heval_list]
  congr 1
  have hpnd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange _).map (fun r₁ r₂ h => by injection h), ?_⟩
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp fun {i j} hij p hp1 hp2 => by
      obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨r₂, _, hEq⟩ := List.mem_map.mp hp2
      exact hij (Prod.mk.inj hEq).1.symm
  rw [← List.prod_toFinset _ hpnd]
  have htf : pairs.toFinset = Finset.univ := by
    ext ⟨i, r⟩
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true, pairs, List.mem_flatMap, List.mem_map]
    exact ⟨i, List.mem_finRange i, r, List.mem_finRange r, rfl⟩
  rw [htf, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hxc (i : Fin n) : phStateXQ n x q true (phXCEmb n i r) = x i := by
    simp [phStateXQ_xc]
  have hqc (i : Fin n) : phStateXQ n x q true (phQCEmb n r i) = q r := by
    simp [phStateXQ_qc]
  rw [Finset.prod_congr rfl fun i _ => by rw [hxc i, hqc i]]
  cases q r
  · simp
  · simp only [Bool.and_true, ↓reduceIte]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x i = true)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
        (if x i then Complex.exp ((phAngle n r : ℂ) * Complex.I) else 1)) =
        (Complex.exp ((phAngle n r : ℂ) * Complex.I)) ^ hammingWeight x := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2,
        Finset.prod_const, hammingWeight_eq]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true),
        (if x i then Complex.exp ((phAngle n r : ℂ) * Complex.I) else 1)) = 1 := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2,
        Finset.prod_const_one]
    rw [h1, h2, mul_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring

private noncomputable def weightBitAmp (n a : ℕ) (x : Fin n → Bool) (r : Fin (eqBits n))
    (bit : Bool) : ℂ :=
  (2 : ℂ)⁻¹ * (1 + (if bit then (-1 : ℂ) else 1) *
    Complex.exp (((((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I))

private theorem eval_weightPhaseCircuit_ket (n a : ℕ) (x : Fin n → Bool) :
    (weightPhaseCircuit n a).eval (ket (phStateXQ n x (fun _ => false) false)) =
      ∑ q' : Fin (eqBits n) → Bool,
        (∏ r : Fin (eqBits n), weightBitAmp n a x r (q' r)) •
          ket (phStateXQ n x q' false) := by
  simp only [weightPhaseCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  have hglueQ (q q' : Fin (eqBits n) → Bool) :
      glue (phQEmb n) q' (phStateXQ n x q false) = phStateXQ n x q' false := by
    funext p
    by_cases hp : ∃ r : Fin (eqBits n), phQEmb n r = p
    · obtain ⟨r, rfl⟩ := hp; rw [glue_apply_emb, phStateXQ_q]
    · rw [glue_of_not _ _ _ (forall_not_of_not_exists hp)]
      have hnot : ¬(n ≤ p.1 ∧ p.1 < n + eqBits n) := fun ⟨hge, hlt⟩ =>
        hp ⟨⟨p.1 - n, by omega⟩, Fin.ext (by rw [phQEmb_val]; dsimp only; omega)⟩
      dsimp only [phStateXQ]
      by_cases h1 : p.1 < n
      · rw [dite_eq_left h1, dite_eq_left h1]
      · have h2 : ¬(p.1 < n + eqBits n) := fun h => hnot ⟨by omega, h⟩
        rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2]
        simp
  rw [eval_parallelHadamard_ket]
  have hfirst : (∑ u : Fin (eqBits n) → Bool,
      (∏ r : Fin (eqBits n),
        (if u r && phStateXQ n x (fun _ => false) false (phQEmb n r) then (-1 : ℂ) else 1)) •
      ket (glue (phQEmb n) u (phStateXQ n x (fun _ => false) false))) =
      ∑ u : Fin (eqBits n) → Bool, ket (phStateXQ n x u false) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hglueQ]; simp [phStateXQ_q]
  rw [hfirst, map_smul, map_sum]
  have hmid (u : Fin (eqBits n) → Bool) :
      (parallelPhase (phQEmb n) (fun r => -((a : ℝ) * phAngle n r))).eval
        ((phFanLayer n).eval ((phCPhaseLayer n).eval
          ((phFanLayer n).eval (ket (phStateXQ n x u false))))) =
        (∏ r : Fin (eqBits n),
          (if u r then
            Complex.exp (((((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
          else 1)) •
        ket (phStateXQ n x u false) := by
    rw [eval_phFanLayer_ket, Bool.not_false, eval_phCPhaseLayer_ket, map_smul, eval_phFanLayer_ket,
      Bool.not_true, map_smul, eval_parallelPhase_ket, smul_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [phStateXQ_q]
    cases u r
    · simp
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 1; push_cast; ring
  have hmid_all : (parallelPhase (phQEmb n) (fun r => -((a : ℝ) * phAngle n r))).eval
      ((phFanLayer n).eval ((phCPhaseLayer n).eval
        ((phFanLayer n).eval ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
          ∑ u : Fin (eqBits n) → Bool, ket (phStateXQ n x u false))))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
        ∑ u : Fin (eqBits n) → Bool,
          (∏ r : Fin (eqBits n),
            (if u r then
              Complex.exp (((((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
            else 1)) •
          ket (phStateXQ n x u false) := by
    simp only [map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => hmid u
  -- Apply `hmid_all` and the final parallel Hadamard
  have hrew : (parallelHadamard (phQEmb n)).eval
      ((parallelPhase (phQEmb n) (fun r => -((a : ℝ) * phAngle n r))).eval
        ((phFanLayer n).eval ((phCPhaseLayer n).eval
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
            ∑ u : Fin (eqBits n) → Bool, (phFanLayer n).eval (ket (phStateXQ n x u false)))))) =
      (parallelHadamard (phQEmb n)).eval
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
          ∑ u : Fin (eqBits n) → Bool,
            (∏ r : Fin (eqBits n),
              (if u r then
                Complex.exp (((((hammingWeight x : ℤ) -
                  (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
              else 1)) •
            ket (phStateXQ n x u false)) := by
    congr 1
    rw [← map_sum, ← map_smul]
    exact hmid_all
  rw [hrew, map_smul, map_sum]
  simp only [map_smul, eval_parallelHadamard_ket, hglueQ, phStateXQ_q]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n =
      (2 : ℂ)⁻¹ ^ eqBits n := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hswap : (∑ u : Fin (eqBits n) → Bool,
      (∏ r, if u r then
          Complex.exp (((((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
        else 1) •
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
        ∑ q' : Fin (eqBits n) → Bool,
          (∏ r, if q' r && u r then (-1 : ℂ) else 1) • ket (phStateXQ n x q' false))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
        ∑ q' : Fin (eqBits n) → Bool,
          (∑ u : Fin (eqBits n) → Bool,
            (∏ r, if u r then
                Complex.exp (((((hammingWeight x : ℤ) -
                  (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
              else 1) *
            (∏ r, if q' r && u r then (-1 : ℂ) else 1)) •
          ket (phStateXQ n x q' false) := by
    rw [Finset.smul_sum]
    have h1 : ∀ u : Fin (eqBits n) → Bool,
        (∏ r, if u r then
            Complex.exp (((((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
          else 1) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n •
          ∑ q' : Fin (eqBits n) → Bool,
            (∏ r, if q' r && u r then (-1 : ℂ) else 1) • ket (phStateXQ n x q' false)) =
        ∑ q' : Fin (eqBits n) → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ eqBits n *
            ((∏ r, if u r then
                Complex.exp (((((hammingWeight x : ℤ) -
                  (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
              else 1) *
            (∏ r, if q' r && u r then (-1 : ℂ) else 1))) • ket (phStateXQ n x q' false) := by
      intro u
      rw [smul_comm, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q' _ => by rw [smul_smul, smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [smul_smul]
  rw [hswap, smul_smul, hsq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [smul_smul]
  congr 1
  rw [Finset.sum_congr rfl fun u _ => (Finset.prod_mul_distrib).symm,
    ← Fintype.prod_sum (fun r b =>
      (if b then Complex.exp (((((hammingWeight x : ℤ) -
        (a : ℤ)) : ℝ) * phAngle n r : ℝ) * Complex.I)
        else 1) *
      (if q' r && b then (-1 : ℂ) else 1)),
    show (2 : ℂ)⁻¹ ^ eqBits n = ∏ _r : Fin (eqBits n), (2 : ℂ)⁻¹ by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, weightBitAmp]
  cases q' r <;> simp <;> ring

private def eqPhaseEmb (n : ℕ) : Fin (phaseWidth n) ↪ Fin ((n + 1) + eqAnc n) :=
  ⟨fun p => ⟨p.1 + 1, by dsimp [phaseWidth, eqAnc]; omega⟩, fun p₁ p₂ h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem eqPhaseEmb_val (n : ℕ) (p : Fin (phaseWidth n)) : (eqPhaseEmb n p).1 = p.1 + 1 :=
    rfl

private def eqNorEmb (n : ℕ) : Fin ((eqBits n + 1) + norAnc (eqBits n)) ↪ Fin ((n + 1) + eqAnc n) :=
  ⟨fun k =>
    if hk0 : k.1 = 0 then ⟨0, by omega⟩
    else if hkq : k.1 < eqBits n + 1 then ⟨n + 1 + (k.1 - 1), by dsimp [eqAnc]; omega⟩
    else ⟨n + 1 + eqBits n + n * eqBits n + eqBits n * n + (k.1 - (eqBits n + 1)), by
      dsimp [eqAnc]; omega⟩,
    fun k₁ k₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h10, dite_eq_right h20] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      · rw [dite_eq_right h10, dite_eq_left h20] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      · rw [dite_eq_right h10, dite_eq_right h20] at hv
        by_cases h1q : k₁.1 < eqBits n + 1 <;> by_cases h2q : k₂.1 < eqBits n + 1
        · rw [dite_eq_left h1q, dite_eq_left h2q] at hv; dsimp only at hv; exact Fin.ext (by omega)
        · rw [dite_eq_left h1q, dite_eq_right h2q] at hv; dsimp only at hv; omega
        · rw [dite_eq_right h1q, dite_eq_left h2q] at hv; dsimp only at hv; omega
        · rw [dite_eq_right h1q,
          dite_eq_right h2q] at hv; dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem eqNorEmb_apply (n : ℕ) (k : Fin ((eqBits n + 1) + norAnc (eqBits n))) :
    eqNorEmb n k =
      if hk0 : k.1 = 0 then ⟨0, by omega⟩
      else if hkq : k.1 < eqBits n + 1 then ⟨n + 1 + (k.1 - 1), by dsimp [eqAnc]; omega⟩
      else ⟨n + 1 + eqBits n + n * eqBits n + eqBits n * n + (k.1 - (eqBits n + 1)), by
        dsimp [eqAnc]; omega⟩ := rfl

/-- Exact Hamming-weight equality circuit `|b, x, 0⟩ ↦ |b ⊕ I_{|x| = a}, x, 0⟩` over `qncWfGates`
(depth `≤ 12`, size `≤ 4 * (n + eqBits n) + 2 * n * eqBits n + 2 * eqBits n + 2 * 2^(eqBits n) +
  2`). -/
noncomputable def exactWeightEqCircuit (n a : ℕ) : LayeredCircuit ((n + 1) + eqAnc n) :=
  if a ≤ n then
    LayeredCircuit.seq
      [(weightPhaseCircuit n a).mapWires (eqPhaseEmb n),
       (norCircuit (eqBits n)).mapWires (eqNorEmb n),
       (weightPhaseCircuit n a).dagger.mapWires (eqPhaseEmb n)]
  else
    LayeredCircuit.empty ((n + 1) + eqAnc n)

theorem depth_exactWeightEqCircuit_le (n a : ℕ) : (exactWeightEqCircuit n a).depth ≤ 12 := by
  dsimp only [exactWeightEqCircuit]
  split_ifs
  · simp only [LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_dagger,
        depth_weightPhaseCircuit]
    have hnor := depth_norCircuit_le (eqBits n)
    omega
  · simp

theorem size_exactWeightEqCircuit_le (n a : ℕ) :
    (exactWeightEqCircuit n a).size ≤ 20 * (n + 1) ^ 2 := by
  dsimp only [exactWeightEqCircuit]
  split_ifs
  · simp only [LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, LayeredCircuit.size_mapWires, LayeredCircuit.size_dagger, size_weightPhaseCircuit,
      size_norCircuit]
    have ht := eqBits_le n
    have hpow := two_pow_eqBits_le n
    nlinarith
  · simp

theorem isOver_exactWeightEqCircuit (n a : ℕ) :
    (exactWeightEqCircuit n a).IsOver qncWfGates := by
  dsimp only [exactWeightEqCircuit]
  split_ifs
  · refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · exact LayeredCircuit.isOver_mapWires _ (isOver_weightPhaseCircuit n a)
    · exact LayeredCircuit.isOver_mapWires _ (isOver_norCircuit _)
    · exact LayeredCircuit.isOver_mapWires _
        (LayeredCircuit.isOver_dagger starClosed_qncWfGates (isOver_weightPhaseCircuit n a))
  · exact LayeredCircuit.isOver_empty _ _

theorem exactImplements_exactWeightEqCircuit (n a : ℕ) :
    ExactImplements (boolFuncGateLeft (fun x : Fin n → Bool => decide (hammingWeight x = a)))
      (exactWeightEqCircuit n a) := by
  rw [exactImplements_iff]
  intro ψ
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => congrArg (ψ.ofLp w • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← consBit_zero_tailBits w,
    eval_boolFuncGateLeft_ket, embedZero_ket, embedZero_ket]
  set b := w 0
  set x := tailBits w
  by_cases ha : a ≤ n
  · dsimp only [exactWeightEqCircuit]; rw [ite_eq_left ha]
    simp only [LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
    let fullState (c : Bool) (q : Fin (eqBits n) → Bool) : Fin ((n + 1) + eqAnc n) → Bool :=
      glue (eqPhaseEmb n) (phStateXQ n x q false)
        (inputPad (n + 1) (eqAnc n) (consBit c x))
    have hfull0 (c : Bool) :
        inputPad (n + 1) (eqAnc n) (consBit c x) = fullState c (fun _ => false) := by
      funext k
      by_cases hk : ∃ p : Fin (phaseWidth n), eqPhaseEmb n p = k
      · obtain ⟨p, rfl⟩ := hk
        dsimp only [fullState]; rw [glue_apply_emb]
        simp only [inputPad_apply, eqPhaseEmb_val]
        by_cases hp : p.1 < n
        · have hp1 : p.1 + 1 < n + 1 := by omega
          simp only [hp1, ↓reduceDIte]
          have hs : (⟨p.1 + 1, hp1⟩ : Fin (n + 1)) = Fin.succ ⟨p.1, hp⟩ := Fin.ext rfl
          rw [hs, consBit_apply, Fin.cons_succ]
          simp [phStateXQ, hp]
        · have hp1 : ¬(p.1 + 1 < n + 1) := by omega
          simp only [hp1, ↓reduceDIte]
          dsimp only [phStateXQ]
          rw [dite_eq_right hp]
          by_cases h2 : p.1 < n + eqBits n <;> simp [h2]
      · dsimp only [fullState]; exact (glue_of_not _ _ _ (forall_not_of_not_exists hk)).symm
    have hnor_act (c : Bool) (q : Fin (eqBits n) → Bool) :
        ((norCircuit (eqBits n)).mapWires (eqNorEmb n)).eval (ket (fullState c q)) =
          ket (fullState (c ^^ decide (∀ r, q r = false)) q) := by
      have hfs_emb : ket (fullState c q) =
          embedState (eqNorEmb n) (fullState c q)
            (ket (inputPad (eqBits n + 1) (norAnc (eqBits n)) (consBit c q))) := by
        rw [embedState_ket]; congr 1; funext j
        by_cases hj : ∃ k, eqNorEmb n k = j
        · obtain ⟨k, rfl⟩ := hj
          rw [glue_apply_emb, eqNorEmb_apply]
          by_cases hk0 : k.1 = 0
          · rw [dite_eq_left hk0, inputPad_apply, dite_eq_left (by omega : k.1 < eqBits n + 1)]
            have h0 : (⟨k.1, by omega⟩ : Fin (eqBits n + 1)) = 0 := Fin.ext hk0
            rw [h0, consBit_zero]
            have hnot : ¬∃ p : Fin (phaseWidth n), eqPhaseEmb n p = ⟨0, by omega⟩ := by
              rintro ⟨p, h⟩; have hv := congrArg Fin.val h; rw [eqPhaseEmb_val] at hv
              dsimp only at hv; omega
            dsimp only [fullState]; rw [glue_of_not _ _ _ (forall_not_of_not_exists hnot)]
            simp [inputPad_apply, consBit_zero]
          · rw [dite_eq_right hk0]
            by_cases hkq : k.1 < eqBits n + 1
            · rw [dite_eq_left hkq, inputPad_apply, dite_eq_left hkq]
              have hs : (⟨k.1, hkq⟩ : Fin (eqBits n + 1)) = Fin.succ ⟨k.1 - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hs, consBit_apply, Fin.cons_succ]
              have heqP : (⟨n + 1 + (k.1 - 1), by dsimp [eqAnc]; omega⟩ : Fin ((n + 1) + eqAnc n)) =
                  eqPhaseEmb n (phQEmb n ⟨k.1 - 1, by omega⟩) :=
                Fin.ext (by rw [eqPhaseEmb_val, phQEmb_val]; dsimp only; omega)
              dsimp only [fullState]; rw [heqP, glue_apply_emb, phStateXQ_q]
            · rw [dite_eq_right hkq, inputPad_apply, dite_eq_right hkq]
              have hnot : ¬∃ p : Fin (phaseWidth n), eqPhaseEmb n p =
                  ⟨n + 1 + eqBits n + n * eqBits n + eqBits n * n + (k.1 - (eqBits n + 1)), by
                    dsimp [eqAnc]; omega⟩ := by
                rintro ⟨p, h⟩; have hv := congrArg Fin.val h; rw [eqPhaseEmb_val] at hv
                dsimp only at hv; have := p.isLt; dsimp [phaseWidth] at this; omega
              dsimp only [fullState]; rw [glue_of_not _ _ _ (forall_not_of_not_exists hnot)]
              simp [inputPad_apply, show ¬(n + 1 + eqBits n + n * eqBits n + eqBits n * n +
                (k.1 - (eqBits n + 1)) < n + 1) by omega]
        · exact (glue_of_not _ _ _ (forall_not_of_not_exists hj)).symm
      rw [hfs_emb, LayeredCircuit.eval_mapWires_embedState]
      have hnor := (exactImplements_iff.mp (exactImplements_norCircuit (eqBits n)))
        (ket (consBit c q))
      rw [eval_boolFuncGateLeft_ket, embedZero_ket, embedZero_ket] at hnor
      rw [hnor, embedState_ket]
      congr 1; funext j
      by_cases hj : ∃ k, eqNorEmb n k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [glue_apply_emb, eqNorEmb_apply]
        by_cases hk0 : k.1 = 0
        · rw [dite_eq_left hk0, inputPad_apply, dite_eq_left (by omega : k.1 < eqBits n + 1)]
          have h0 : (⟨k.1, by omega⟩ : Fin (eqBits n + 1)) = 0 := Fin.ext hk0
          rw [h0, consBit_zero]
          have hnot : ¬∃ p : Fin (phaseWidth n), eqPhaseEmb n p = ⟨0, by omega⟩ := by
            rintro ⟨p, h⟩; have hv := congrArg Fin.val h; rw [eqPhaseEmb_val] at hv
            dsimp only at hv; omega
          dsimp only [fullState]; rw [glue_of_not _ _ _ (forall_not_of_not_exists hnot)]
          simp [inputPad_apply, consBit_zero]
        · rw [dite_eq_right hk0]
          by_cases hkq : k.1 < eqBits n + 1
          · rw [dite_eq_left hkq, inputPad_apply, dite_eq_left hkq]
            have hs : (⟨k.1, hkq⟩ : Fin (eqBits n + 1)) = Fin.succ ⟨k.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hs, consBit_apply, Fin.cons_succ]
            have heqP : (⟨n + 1 + (k.1 - 1), by dsimp [eqAnc]; omega⟩ : Fin ((n + 1) + eqAnc n)) =
                eqPhaseEmb n (phQEmb n ⟨k.1 - 1, by omega⟩) :=
              Fin.ext (by rw [eqPhaseEmb_val, phQEmb_val]; dsimp only; omega)
            dsimp only [fullState]; rw [heqP, glue_apply_emb, phStateXQ_q]
          · rw [dite_eq_right hkq, inputPad_apply, dite_eq_right hkq]
            have hnot : ¬∃ p : Fin (phaseWidth n), eqPhaseEmb n p =
                ⟨n + 1 + eqBits n + n * eqBits n + eqBits n * n + (k.1 - (eqBits n + 1)), by
                  dsimp [eqAnc]; omega⟩ := by
              rintro ⟨p, h⟩; have hv := congrArg Fin.val h; rw [eqPhaseEmb_val] at hv
              dsimp only at hv; have := p.isLt; dsimp [phaseWidth] at this; omega
            dsimp only [fullState]; rw [glue_of_not _ _ _ (forall_not_of_not_exists hnot)]
            simp [inputPad_apply, show ¬(n + 1 + eqBits n + n * eqBits n + eqBits n * n +
              (k.1 - (eqBits n + 1)) < n + 1) by omega]
      · rw [glue_of_not _ _ _ (forall_not_of_not_exists hj)]
        have hj0 : j ≠ ⟨0, by omega⟩ := fun h => hj ⟨0, by
          subst h; apply Fin.ext; simp [eqNorEmb]⟩
        by_cases hjp : ∃ p : Fin (phaseWidth n), eqPhaseEmb n p = j
        · obtain ⟨p, rfl⟩ := hjp; dsimp only [fullState]; rw [glue_apply_emb, glue_apply_emb]
        · dsimp only [fullState]
          rw [glue_of_not _ _ _ (forall_not_of_not_exists hjp),
            glue_of_not _ _ _ (forall_not_of_not_exists hjp)]
          simp only [inputPad_apply]
          by_cases hlt : j.1 < n + 1
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            have hpos : j.1 ≠ 0 := fun h0 => hj0 (Fin.ext h0)
            have hs : (⟨j.1, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨j.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hs, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
          · rw [dite_eq_right hlt, dite_eq_right hlt]
    -- Now split on `hammingWeight x = a`!
    by_cases hxa : hammingWeight x = a
    · simp only [hxa, decide_true]
      have hphase_id : (weightPhaseCircuit n a).eval (ket (phStateXQ n x (fun _ => false) false)) =
          ket (phStateXQ n x (fun _ => false) false) := by
        rw [eval_weightPhaseCircuit_ket, Finset.sum_eq_single (fun _ => false)]
        · have hamp : ∀ r : Fin (eqBits n), weightBitAmp n a x r false = 1 := fun r => by
            simp [weightBitAmp, hxa]; ring
          rw [Finset.prod_congr rfl fun r _ => hamp r, Finset.prod_const_one, one_smul]
        · intro q' _ hq'
          have hex : ∃ r : Fin (eqBits n), q' r = true := by
            by_contra h; push Not at h
            exact hq' (funext fun r => Bool.eq_false_iff.mpr (h r))
          obtain ⟨r, hr⟩ := hex
          have h0 : weightBitAmp n a x r (q' r) = 0 := by simp [weightBitAmp, hxa, hr]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hphase_dag : (weightPhaseCircuit n a).dagger.eval
          (ket (phStateXQ n x (fun _ => false) false)) =
          ket (phStateXQ n x (fun _ => false) false) := by
        conv_lhs => rw [← hphase_id]
        exact (weightPhaseCircuit n a).eval_dagger_eval _
      rw [hfull0 b]
      have hfs_ket (c : Bool) : ket (fullState c (fun _ => false)) =
          embedState (eqPhaseEmb n) (inputPad (n + 1) (eqAnc n) (consBit c x))
            (ket (phStateXQ n x (fun _ => false) false)) := (embedState_ket ..).symm
      rw [hfs_ket b, LayeredCircuit.eval_mapWires_embedState, hphase_id, embedState_ket,
        hnor_act b (fun _ => false)]
      simp only [implies_true, decide_true]
      rw [hfs_ket (b ^^ true), LayeredCircuit.eval_mapWires_embedState, hphase_dag, embedState_ket]
      exact congrArg ket (hfull0 (b ^^ true)).symm
    · simp only [hxa, decide_false, Bool.xor_false]
      -- Find bit `r₀` where `weightBitAmp n a x r₀ false = 0`!
      let diff : ℤ := (hammingWeight x : ℤ) - (a : ℤ)
      have hdiff_ne : diff ≠ 0 := by dsimp [diff]; omega
      let d : ℕ := diff.natAbs
      have hd_pos : 0 < d := Int.natAbs_pos.mpr hdiff_ne
      have hd_le : d ≤ n := by
        have hle := hammingWeight_le x; dsimp [d, diff]; omega
      have hd_lt : d < 2 ^ eqBits n := lt_of_le_of_lt hd_le (lt_two_pow_eqBits n)
      obtain ⟨hdvd, hodd⟩ := twoVal_spec d hd_pos
      have hv_lt : twoVal d < eqBits n := by
        have h1 : 2 ^ twoVal d ≤ d := Nat.le_of_dvd hd_pos hdvd
        have h2 : 2 ^ twoVal d < 2 ^ eqBits n := lt_of_le_of_lt h1 hd_lt
        exact (Nat.pow_lt_pow_iff_right one_lt_two).mp h2
      let r₀ : Fin (eqBits n) := ⟨eqBits n - 1 - twoVal d, by omega⟩
      have hamp0 : weightBitAmp n a x r₀ false = 0 := by
        rw [weightBitAmp]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        obtain ⟨k, hk⟩ := hdvd
        have hodd_k : k % 2 = 1 := by
          have hpos2 : 0 < 2 ^ twoVal d := Nat.pos_of_ne_zero (by positivity)
          have h1 : (2 ^ twoVal d * k) / 2 ^ twoVal d % 2 = 1 := by
            conv_lhs => rw [← hk]
            exact hodd
          rwa [Nat.mul_div_cancel_left k hpos2] at h1
        have hexp_neg1 : Complex.exp (((((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) *
            phAngle n r₀ : ℝ) * Complex.I) = -1 := by
          have hpow_eq : (2 ^ eqBits n : ℝ) = (2 ^ (twoVal d) : ℝ) * (2 ^ r₀.1 : ℝ) * 2 := by
            have hsum : eqBits n = twoVal d + r₀.1 + 1 := by dsimp [r₀]; omega
            conv_lhs => rw [hsum]
            rw [pow_add, pow_add, pow_one]
          have hd_real : (d : ℝ) * phAngle n r₀ = (k : ℝ) * Real.pi := by
            rw [phAngle, hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow_eq]
            field_simp [show (2 : ℝ) ^ twoVal d ≠ 0 by positivity,
              show (2 : ℝ) ^ r₀.1 ≠ 0 by positivity]
          have hpm : (((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) = (d : ℝ) ∨
              (((hammingWeight x : ℤ) - (a : ℤ)) : ℝ) = -(d : ℝ) := by
            rcases Int.natAbs_eq diff with hpos | hneg
            · left
              have h1 : (hammingWeight x : ℤ) - (a : ℤ) = (d : ℤ) := hpos
              exact_mod_cast h1
            · right
              have h1 : (hammingWeight x : ℤ) - (a : ℤ) = -(d : ℤ) := hneg
              exact_mod_cast h1
          have hk_exp : Complex.exp (((k : ℝ) * Real.pi : ℝ) * Complex.I) = -1 := by
            obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
            rw [hm]; push_cast
            have harg : ((2 * (m : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I =
                (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
            rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul,
              Complex.exp_two_pi_mul_I, one_pow, mul_one]
          rcases hpm with hpos | hneg
          · rw [hpos, hd_real, hk_exp]
          · rw [hneg, neg_mul, hd_real, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hk_exp,
              inv_neg, inv_one]
        rw [hexp_neg1]; ring
      -- Therefore `norCircuit` acts as identity on `(weightPhaseCircuit).eval (ket ...)`!
      have hfs_ket : ket (fullState b (fun _ => false)) =
          embedState (eqPhaseEmb n) (inputPad (n + 1) (eqAnc n) (consBit b x))
            (ket (phStateXQ n x (fun _ => false) false)) := (embedState_ket ..).symm
      have hnor_id : ((norCircuit (eqBits n)).mapWires (eqNorEmb n)).eval
          (((weightPhaseCircuit n a).mapWires (eqPhaseEmb n)).eval
            (ket (inputPad (n + 1) (eqAnc n) (consBit b x)))) =
          ((weightPhaseCircuit n a).mapWires (eqPhaseEmb n)).eval
            (ket (inputPad (n + 1) (eqAnc n) (consBit b x))) := by
        rw [hfull0 b, hfs_ket, LayeredCircuit.eval_mapWires_embedState, eval_weightPhaseCircuit_ket,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [map_smul, map_smul, embedState_ket]
        by_cases hq0 : q' r₀ = false
        · have h0 : (∏ r : Fin (eqBits n), weightBitAmp n a x r (q' r)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hq0, hamp0])
          rw [h0, zero_smul, zero_smul]
        · have hfalse : ¬∀ r : Fin (eqBits n), q' r = false := fun h => hq0 (h r₀)
          change _ • ((norCircuit (eqBits n)).mapWires (eqNorEmb n)).eval (ket (fullState b q')) = _
          rw [hnor_act b q']
          simp [hfalse]; rfl
      rw [hnor_id, hfull0 b, hfs_ket, LayeredCircuit.eval_mapWires_embedState,
        LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_dagger_eval, embedState_ket]
  · dsimp only [exactWeightEqCircuit]; rw [ite_eq_right ha, LayeredCircuit.eval_empty]
    have hne : hammingWeight x ≠ a := fun h => ha (h ▸ hammingWeight_le x)
    simp [hne]


end Papers.arxiv_2411_04953
