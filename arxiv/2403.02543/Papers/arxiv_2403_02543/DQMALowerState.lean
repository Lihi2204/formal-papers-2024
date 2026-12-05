module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02543.DQMALowerCore

import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMAFiber
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Post-Initialization State Trajectory, Block Invariance, and History-Support Helpers

Proves exact post-initialization amplitudes (`dqmaInitState`), checkpoint restoration across
conflict-escape blocks and hash-juggling steps, gate-slice extraction, fiber/block invariance,
positive-probability history support preservation, and exponential decay bounds for `NEXP ⊆ DQMA`.

## Main definitions

* `Papers.arxiv_2403_02543.dqmaPostState`, `dqmaInitState`: exact basis states and superposition
  immediately after the initialization and fiber-projection prefix.

## Main results

* `Papers.arxiv_2403_02543.stateAt_dqmaLowerGates_init`, `stateAt_dqmaLowerGates_sample`,
  `stateAt_dqmaLowerGates_afterConf`, `stateAt_dqmaLowerGates_confSubround`: exact checkpoint
  quantum states across all super-rounds and conflict-escape subrounds.
* `Papers.arxiv_2403_02543.hvHistoryProb_pos_mem_supp`, `hvHistoryProb_pos_block_preserve`:
  positive-probability hidden-variable histories remain in the state support and invariant blocks.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-! ### Part 4: Post-Initialization State, Checkpoint Restoration, and Block Invariance -/

/-- Exact basis bitstring on `m` qubits after `H^{\otimes R}` and `codesToDQPGates (gen x)` on
witness basis state `wBits` and random coins `r` (zeros on all ancillas `≥ outStart + outL`). -/
@[expose] def dqmaPostState (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (m : ℕ)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) : Fin m → Bool :=
  fun j =>
    if h1 : j.val < fiberWitLen K N x.length then wBits ⟨j.val, h1⟩
    else if _h2 : j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length then
      r ⟨j.val - fiberWitLen K N x.length, by omega⟩
    else if _h3 : outStart x.length ≤ j.val ∧ j.val < outStart x.length + fiberOutLen K N x.length
    then (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - outStart x.length) false
    else false

theorem dqmaPostState_apply (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (m : ℕ)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) (j : Fin m) :
    dqmaPostState K V_pcp C N outStart x m wBits r j =
      if h1 : j.val < fiberWitLen K N x.length then wBits ⟨j.val, h1⟩
      else if _h2 : j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length then
        r ⟨j.val - fiberWitLen K N x.length, by omega⟩
      else if _h3 : outStart x.length ≤ j.val ∧
          j.val < outStart x.length + fiberOutLen K N x.length
      then (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - outStart x.length) false
      else false := rfl

theorem dqmaPostState_injective (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m) :
    Function.Injective (fun p : (Fin (fiberWitLen K N x.length) → Bool) ×
        (Fin (fiberCoinsLen K C N x.length) → Bool) =>
      dqmaPostState K V_pcp C N outStart x m p.1 p.2) := by
  rintro ⟨w₁, r₁⟩ ⟨w₂, r₂⟩ h
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have := congrFun h ⟨i.val, by omega⟩; simpa [dqmaPostState, i.isLt] using this
  · have := congrFun h ⟨fiberWitLen K N x.length + j.val, by omega⟩
    have h1 : ¬ fiberWitLen K N x.length + j.val < fiberWitLen K N x.length := by omega
    have h2 : fiberWitLen K N x.length + j.val <
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by omega
    simp only [dqmaPostState, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left] at this
    exact this

private theorem dqmaPostState_eq_of_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    {w₁ w₂ : Fin (fiberWitLen K N x.length) → Bool}
    {r₁ r₂ : Fin (fiberCoinsLen K C N x.length) → Bool}
    (h : dqmaPostState K V_pcp C N outStart x m w₁ r₁ =
      dqmaPostState K V_pcp C N outStart x m w₂ r₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have := congrFun h ⟨i.val, by omega⟩; simpa [dqmaPostState, i.isLt] using this
  · have := congrFun h ⟨fiberWitLen K N x.length + j.val, by omega⟩
    have h1 : ¬ fiberWitLen K N x.length + j.val < fiberWitLen K N x.length := by omega
    have h2 : fiberWitLen K N x.length + j.val <
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by omega
    simp only [dqmaPostState, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left] at this
    exact this

theorem dqmaPostState_wit_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ} (hW : fiberWitLen K N x.length ≤ m)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    (fun i : Fin (fiberWitLen K N x.length) =>
      dqmaPostState K V_pcp C N outStart x m wBits r ⟨i.val, by omega⟩) = wBits := by
  funext i; simp only [dqmaPostState, i.isLt, ↓reduceDIte]

theorem dqmaPostState_out_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hOS_in : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ outStart x.length)
    (hm : outStart x.length + fiberOutLen K N x.length ≤ m)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (k : ℕ) (hk : k < fiberOutLen K N x.length) :
    dqmaPostState K V_pcp C N outStart x m wBits r ⟨outStart x.length + k, by omega⟩ =
      (pdqmaOutBits K V_pcp C N x wBits r).getD k false := by
  have h1 : ¬ outStart x.length + k < fiberWitLen K N x.length := by omega
  have h2 : ¬ outStart x.length + k < fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
    omega
  have h3 : outStart x.length ≤ outStart x.length + k ∧
      outStart x.length + k < outStart x.length + fiberOutLen K N x.length := ⟨by omega, by omega⟩
  simp only [dqmaPostState, h1, h2, h3.1, h3.2, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem dqmaPostState_anc_zero (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hOS_in : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ outStart x.length)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (j : Fin m) (hj : outStart x.length + fiberOutLen K N x.length ≤ j.val) :
    dqmaPostState K V_pcp C N outStart x m wBits r j = false := by
  have h1 : ¬ j.val < fiberWitLen K N x.length := by omega
  have h2 : ¬ j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by omega
  have h3 : ¬ (outStart x.length ≤ j.val ∧ j.val < outStart x.length + fiberOutLen K N x.length) :=
    by omega
  simp only [dqmaPostState, h1, h2, h3, ↓reduceDIte]

theorem dqmaPostState_drop_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hC_ge : V_pcp.coins x ≤ C x.length)
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    let n := x.length
    let W := fiberWitLen K N n
    ((List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).drop W).take
        (min (C n) (V_pcp.coins x)) = (List.ofFn r).take (V_pcp.coins x) ∧
    extractDirsNat (fiberPrime K N n) (fiberRandBits K N n) (N n)
        ((List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).drop (W + C n)) =
      extractDirsNat (fiberPrime K N n) (fiberRandBits K N n) (N n) ((List.ofFn r).drop (C n)) ∧
    (List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).take W = List.ofFn wBits := by
  have htake_eq : (List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).take
        (fiberWitLen K N x.length + fiberCoinsLen K C N x.length) =
      (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
        (fiberWitLen K N x.length + fiberCoinsLen K C N x.length) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hWR] at hi
    simp only [List.getElem_take, List.getElem_ofFn, dqmaPostState, pdqmaPostState_apply]
    by_cases h1 : i < fiberWitLen K N x.length
    · simp [h1]
    · simp [h1, hi]
  have ⟨h1, h2, h3⟩ := pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR wBits r
  dsimp only at h1 h2 h3 ⊢
  have htakeW : (List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).take
        (fiberWitLen K N x.length) =
      (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
        (fiberWitLen K N x.length) := by
    rw [← Nat.min_eq_left (Nat.le_add_right (fiberWitLen K N x.length)
        (fiberCoinsLen K C N x.length)), ← List.take_take, htake_eq, List.take_take]
  have hρ_eq : ((List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).drop
        (fiberWitLen K N x.length)).take (min (C x.length) (V_pcp.coins x)) =
      ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop
        (fiberWitLen K N x.length)).take (min (C x.length) (V_pcp.coins x)) := by
    have hle : fiberWitLen K N x.length + min (C x.length) (V_pcp.coins x) ≤
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
      rw [fiberCoinsLen_eq]; omega
    simp only [List.take_drop]
    rw [← Nat.min_eq_left hle, ← List.take_take, htake_eq, List.take_take]
  have hv_eq : extractDirsNat (fiberPrime K N x.length) (fiberRandBits K N x.length) (N x.length)
        ((List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r)).drop
          (fiberWitLen K N x.length + C x.length)) =
      extractDirsNat (fiberPrime K N x.length) (fiberRandBits K N x.length) (N x.length)
        ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop
          (fiberWitLen K N x.length + C x.length)) := by
    have hL := extractDirsNat_drop_eq (fiberPrime K N x.length) (fiberRandBits K N x.length)
      (N x.length) (C x.length) (fiberWitLen K N x.length)
      (List.ofFn (dqmaPostState K V_pcp C N outStart x m wBits r))
      (by rw [List.length_ofFn]; rw [fiberCoinsLen_eq] at hWR; omega)
    have hR := extractDirsNat_drop_eq (fiberPrime K N x.length) (fiberRandBits K N x.length)
      (N x.length) (C x.length) (fiberWitLen K N x.length)
      (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r))
      (by rw [List.length_ofFn]; rw [fiberCoinsLen_eq] at hWR; omega)
    rw [hL, hR]
    have hsum_eq : fiberWitLen K N x.length +
        (C x.length + 4 * N x.length * fiberRandBits K N x.length) =
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
      rw [fiberCoinsLen_eq]
    rw [hsum_eq, htake_eq]
  exact ⟨hρ_eq.trans h1, hv_eq.trans h2, htakeW.trans h3⟩

/-- Exact post-prefix quantum superposition on `m` qubits after `H^{\otimes R}` and `gen x`. -/
@[expose] noncomputable def dqmaInitState (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (m : ℕ)
    (φ : Qubits (fiberWitLen K N x.length)) : Qubits m :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (fiberCoinsLen K C N x.length) •
    ∑ r : Fin (fiberCoinsLen K C N x.length) → Bool,
      ∑ wBits : Fin (fiberWitLen K N x.length) → Bool,
        φ.ofLp wBits • ket (dqmaPostState K V_pcp C N outStart x m wBits r)

theorem dqmaInitState_apply (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length)) (s : Fin m → Bool) :
    (dqmaInitState K V_pcp C N outStart x m φ).ofLp s =
      if h : ∃ p : (Fin (fiberWitLen K N x.length) → Bool) ×
          (Fin (fiberCoinsLen K C N x.length) → Bool),
          dqmaPostState K V_pcp C N outStart x m p.1 p.2 = s then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (fiberCoinsLen K C N x.length) *
          φ.ofLp h.choose.1
      else 0 := by
  classical
  dsimp only [dqmaInitState]
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · set w₀ := h.choose.1
    set r₀ := h.choose.2
    have heq : dqmaPostState K V_pcp C N outStart x m w₀ r₀ = s := h.choose_spec
    congr 1
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single w₀]
      · simp [heq]
      · intro w₁ _ hne
        have hne' : s ≠ dqmaPostState K V_pcp C N outStart x m w₁ r₀ := fun h1 =>
          hne (dqmaPostState_eq_of_eq K V_pcp C N outStart x hWR (heq.trans h1)).1.symm
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ w₀) hm
    · intro r₁ _ hne
      refine Finset.sum_eq_zero fun w₁ _ => ?_
      have hne' : s ≠ dqmaPostState K V_pcp C N outStart x m w₁ r₁ := fun h1 =>
        hne (dqmaPostState_eq_of_eq K V_pcp C N outStart x hWR (heq.trans h1)).2.symm
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ r₀) hm
  · rw [Finset.sum_eq_zero, mul_zero]
    intro r₁ _
    refine Finset.sum_eq_zero fun w₁ _ => ?_
    have hne : s ≠ dqmaPostState K V_pcp C N outStart x m w₁ r₁ := fun h1 => h ⟨(w₁, r₁), h1.symm⟩
    simp [hne]

theorem dqmaInitState_apply_post (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length))
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    (dqmaInitState K V_pcp C N outStart x m φ).ofLp
        (dqmaPostState K V_pcp C N outStart x m wBits r) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (fiberCoinsLen K C N x.length) * φ.ofLp wBits := by
  classical
  rw [dqmaInitState_apply K V_pcp C N outStart x hWR]
  have hex : ∃ p : (Fin (fiberWitLen K N x.length) → Bool) ×
      (Fin (fiberCoinsLen K C N x.length) → Bool),
      dqmaPostState K V_pcp C N outStart x m p.1 p.2 =
        dqmaPostState K V_pcp C N outStart x m wBits r := ⟨(wBits, r), rfl⟩
  rw [dite_eq_left hex]
  have hp := dqmaPostState_eq_of_eq K V_pcp C N outStart x hWR hex.choose_spec
  rw [hp.1]

theorem dqmaInitState_norm_sq_post (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length))
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
        (dqmaPostState K V_pcp C N outStart x m wBits r)‖ ^ 2 =
      (1 / (2 : ℝ) ^ (fiberCoinsLen K C N x.length)) * ‖φ.ofLp wBits‖ ^ 2 := by
  rw [dqmaInitState_apply_post K V_pcp C N outStart x hWR, norm_mul, mul_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, inv_pow, ← pow_mul,
    mul_comm _ 2, pow_mul, Real.sq_sqrt (by norm_num), one_div]

theorem dqmaInitState_zero_anc (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hOS_in : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ outStart x.length)
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length)) :
    ∀ z : Fin m → Bool, (dqmaInitState K V_pcp C N outStart x m φ).ofLp z ≠ 0 →
      ∀ j : Fin m, outStart x.length + fiberOutLen K N x.length ≤ j.val → z j = false := by
  classical
  intro z hz j hj
  rw [dqmaInitState_apply K V_pcp C N outStart x hWR] at hz
  split_ifs at hz with hex
  · rw [← hex.choose_spec]
    exact dqmaPostState_anc_zero K V_pcp C N outStart x hOS_in hex.choose.1 hex.choose.2 j hj
  · exact absurd rfl hz

theorem stateAt_dqmaLowerGates_init {K : ℕ} (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    {C N outStart hashOutStart : ℕ → ℕ} {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W → IsClassical W (gen x))
    (hgen_sem : ∀ (x : List Bool) (W : ℕ), outStart x.length + fiberOutLen K N x.length ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, fiberInLen K C N x.length ≤ p → p < outStart x.length → readBit X p = false) →
      let inp := (List.range (fiberInLen K C N x.length)).map (readBit X)
      ∀ p, readBit (classicalRun (gen x) X) p =
        if outStart x.length ≤ p ∧ p < outStart x.length + fiberOutLen K N x.length then
          readBit X p ^^ (fiberMapBits K V_pcp C N (x.length, inp ++ x)).getD
            (p - outStart x.length) false
        else readBit X p)
    (x : List Bool) (φ : Qubits (fiberWitLen K N x.length)) :
    let n := x.length
    let W := fiberWitLen K N n
    let R := fiberCoinsLen K C N n
    let anc := dqmaTotalWidth K N outStart hashOutStart n - W
    let m := W + anc
    stateAt m (dqmaLowerGates K C N outStart gen hashGen x) (witnessInitState (anc := anc) φ)
      (R + (gen x).length) = dqmaInitState K V_pcp C N outStart x m φ := by
  intro n W R anc m
  have hOS_in : W + R + n + 1 ≤ outStart n := hOS_ge n
  have hm_eq : m = dqmaTotalWidth K N outStart hashOutStart n :=
    Nat.add_sub_of_le (by rw [dqmaTotalWidth_eq]; dsimp only; omega)
  have hWR_le : W + R ≤ m := by rw [hm_eq, dqmaTotalWidth_eq]; dsimp only; omega
  have hOS_le : outStart n + fiberOutLen K N n ≤ m := by
    rw [hm_eq, dqmaTotalWidth_eq]; dsimp only; omega
  let initR (wBits : Fin W → Bool) (r : Fin R → Bool) : Fin m → Bool := fun j =>
    if h1 : j.val < W then wBits ⟨j.val, h1⟩
    else if _h2 : j.val < W + R then r ⟨j.val - W, by omega⟩
    else false
  have hinitR_inj (w₁ w₂ : Fin W → Bool) (r₁ r₂ : Fin R → Bool)
      (h : initR w₁ r₁ = initR w₂ r₂) : w₁ = w₂ ∧ r₁ = r₂ := by
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have := congrFun h ⟨i.val, by omega⟩; simpa [initR, i.isLt] using this
    · have := congrFun h ⟨W + j.val, by omega⟩
      simp only [initR, show ¬ W + j.val < W by omega, show W + j.val < W + R by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left] at this
      exact this
  rw [dqmaLowerGates_eq]
  rw [List.append_assoc,
    stateAt_append_left m (hadamardSeq W R ++ codesToDQPGates (gen x)) _ _
      (by simp [length_hadamardSeq, codesToDQPGates_eq]),
    show R + (gen x).length = (hadamardSeq W R).length + (gen x).length by
      rw [length_hadamardSeq],
    stateAt_append_right, length_hadamardSeq]
  have hhad_eq : stateAt m (hadamardSeq W R) (witnessInitState (anc := anc) φ) R =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R •
        ∑ r : Fin R → Bool, ∑ wBits : Fin W → Bool, φ.ofLp wBits • ket (initR wBits r) := by
    ext y
    rw [stateAt_hadamardSeq_apply hWR_le, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, mul_ite, mul_one, mul_zero]
    rw [Complex.ofReal_pow]
    congr 1
    rw [Finset.sum_eq_single (fun _ : Fin R => false)]
    · have hsign : hadSign W R hWR_le y (fun _ => false) = 1 := by
        rw [hadSign_eq]; exact Finset.prod_eq_one fun _ _ => by simp
      rw [hsign, one_mul]
      by_cases hzero : ∀ j : Fin m, W + R ≤ j.val → y j = false
      · have hy_eq : y = initR (fun i : Fin W => y ⟨i.val, by omega⟩)
            (fun i : Fin R => y ⟨W + i.val, by omega⟩) := by
          funext j; dsimp only [initR]
          by_cases h1 : j.val < W
          · simp [h1]
          · by_cases h2 : j.val < W + R
            · simp only [h1, h2, ↓reduceDIte]
              exact congrArg y (Fin.ext (by dsimp; omega))
            · simp only [h1, h2, ↓reduceDIte]; exact hzero j (by omega)
        have hagree : AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc))
            (patchBits W R hWR_le y (fun _ => false)) (fun _ => false) := by
          intro j hj
          have hge : W ≤ j.val := by by_contra hlt; exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
          rw [patchBits_apply]
          by_cases h2 : j.val < W + R
          · simp [hge, h2]
          · rw [dite_eq_right (by omega)]; exact hzero j (by omega)
        rw [witnessInitState_eq, embedState_apply, ite_eq_left_of_eq_true _ _ (eq_true hagree)]
        have hphi : (patchBits W R hWR_le y (fun _ => false) ∘
              Fin.castLEEmb (Nat.le_add_right W anc)) =
            fun i : Fin W => y ⟨i.val, by omega⟩ := funext fun i => by
          dsimp only [Function.comp_apply, Fin.castLEEmb_apply]
          rw [patchBits_apply, dite_eq_right (by dsimp; omega)]
          exact congrArg y (Fin.ext rfl)
        let w0 : Fin W → Bool := fun i => y ⟨i.val, by omega⟩
        let r0 : Fin R → Bool := fun i => y ⟨W + i.val, by omega⟩
        have hy_eq' : y = initR w0 r0 := hy_eq
        rw [hphi, Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single w0]
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hy_eq')]
          · intro w₁ _ hne
            have hne' : y ≠ initR w₁ r0 := fun h1 =>
              hne (hinitR_inj w0 w₁ r0 r0 (hy_eq'.symm.trans h1)).1.symm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro r₁ _ hne
          refine Finset.sum_eq_zero fun w₁ _ => ?_
          have hne' : y ≠ initR w₁ r₁ := fun h1 =>
            hne (hinitR_inj w0 w₁ r0 r₁ (hy_eq'.symm.trans h1)).2.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · push Not at hzero
        obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hzero
        have hnot_ag : ¬ AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc))
            (patchBits W R hWR_le y (fun _ => false)) (fun _ => false) := by
          intro h
          have h1 := h j₀ fun a ha => by have := congrArg Fin.val ha; dsimp at this; omega
          simp only [patchBits_apply, show ¬ (W ≤ j₀.val ∧ j₀.val < W + R) by omega,
            ↓reduceDIte] at h1
          exact hj₀_ne h1
        rw [witnessInitState_eq, embedState_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot_ag)]
        symm
        refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun w₁ _ => ?_
        have hne : y ≠ initR w₁ r₁ := fun h1 => by
          have := congrFun h1 j₀
          simp only [initR, show ¬ j₀.val < W by omega, show ¬ j₀.val < W + R by omega,
            ↓reduceDIte] at this
          exact hj₀_ne this
        simp [hne]
    · intro u _ hu
      have hex : ∃ j : Fin R, u j = true := by
        by_contra hno; apply hu; funext j; cases hj : u j
        · rfl
        · exact absurd ⟨j, hj⟩ hno
      obtain ⟨j, hj⟩ := hex
      have hnot_ag : ¬ AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc))
          (patchBits W R hWR_le y u) (fun _ => false) := by
        intro h
        have h1 := h ⟨W + j.val, by omega⟩ fun a ha => by
          have := congrArg Fin.val ha; dsimp at this; omega
        rw [patchBits_apply] at h1
        rw [dite_eq_left (by dsimp only; omega)] at h1
        have hjeq : (⟨W + j.val - W, by omega⟩ : Fin R) = j := Fin.ext (by dsimp; omega)
        rw [hjeq, hj] at h1; exact Bool.noConfusion h1
      rw [witnessInitState_eq, embedState_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot_ag),
        mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hhad_eq, stateAt_smul, stateAt_sum]
  dsimp only [dqmaInitState]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [stateAt_sum]
  refine Finset.sum_congr rfl fun wBits _ => ?_
  rw [stateAt_smul, stateAt_codesToDQPGates_ket (hgen_cls x m hOS_le)]
  congr 2
  have hzero : ∀ p', fiberInLen K C N n ≤ p' → p' < outStart n →
      readBit (initR wBits r) p' = false := by
    intro p' hp1 hp2
    have hpm : p' < m := by omega
    rw [readBit_of_lt _ hpm]
    simp only [initR, show ¬ p' < W by rw [fiberInLen_eq] at hp1; omega,
      show ¬ p' < W + R by rw [fiberInLen_eq] at hp1; omega, ↓reduceDIte]
  have hinp : (List.range (fiberInLen K C N n)).map (readBit (initR wBits r)) =
      List.ofFn wBits ++ List.ofFn r := by
    apply List.ext_getElem (by simp [fiberInLen_eq, W, R])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    have him : i < m := by rw [fiberInLen_eq] at hi; omega
    rw [List.getElem_map, List.getElem_range, readBit_of_lt _ him]
    by_cases h1 : i < W
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
      simp [initR, h1]
    · rw [List.getElem_append_right (by simp; omega)]
      have h2 : i < W + R := by rw [fiberInLen_eq] at hi; exact hi
      simp only [List.length_ofFn, List.getElem_ofFn, initR, h1, h2, ↓reduceDIte]
  funext j
  have hsem := hgen_sem x m hOS_le (initR wBits r) hzero j.val
  rw [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt, hinp] at hsem
  rw [hsem]
  change (if outStart n ≤ j.val ∧ j.val < outStart n + fiberOutLen K N n then
      initR wBits r j ^^ (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - outStart n) false
    else initR wBits r j) = dqmaPostState K V_pcp C N outStart x m wBits r j
  by_cases h3 : outStart n ≤ j.val ∧ j.val < outStart n + fiberOutLen K N n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
    have hinit0 : initR wBits r j = false := by
      dsimp only [initR]
      rw [dite_eq_right (by omega : ¬ j.val < W), dite_eq_right (by omega : ¬ j.val < W + R)]
    rw [hinit0, Bool.false_xor]
    dsimp only [dqmaPostState]
    rw [dite_eq_right (by dsimp only [W, n] at *; omega : ¬ j.val < fiberWitLen K N x.length),
      dite_eq_right (by dsimp only [W, R, n] at *; omega :
        ¬ j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length),
      dite_eq_left (h3 : outStart x.length ≤ j.val ∧
        j.val < outStart x.length + fiberOutLen K N x.length)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
    dsimp only [initR, dqmaPostState]
    by_cases h1 : j.val < W
    · rw [dite_eq_left h1, dite_eq_left (h1 : j.val < fiberWitLen K N x.length)]
    · by_cases h2 : j.val < W + R
      · rw [dite_eq_right h1, dite_eq_left h2,
          dite_eq_right (h1 : ¬ j.val < fiberWitLen K N x.length),
          dite_eq_left (h2 : j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length)]
      · rw [dite_eq_right h1, dite_eq_right h2,
          dite_eq_right (h1 : ¬ j.val < fiberWitLen K N x.length),
          dite_eq_right (h2 : ¬ j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length),
          dite_eq_right (h3 : ¬ (outStart x.length ≤ j.val ∧
            j.val < outStart x.length + fiberOutLen K N x.length))]

theorem stateAt_dqmaLowerConfBlock_self {K : ℕ} {N outStart hashOutStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberWitLen K N n ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (n : ℕ) (ψ : Qubits (dqmaTotalWidth K N outStart hashOutStart n)) :
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerConfBlock K N outStart hashGen n) ψ
      (dqmaLowerConfBlock K N outStart hashGen n).length = ψ := by
  rw [dqmaLowerConfBlock_eq, length_repeatCircuit]
  have h1 := hOS_ge n
  have hNb : N n * fiberElemBits K N n + fiberElemBits K N n ≤ outStart n + fiberOutLen K N n := by
    have : fiberWitLen K N n = (N n + 1) * fiberElemBits K N n := rfl
    rw [Nat.succ_mul] at this; omega
  exact stateAt_repeatCircuit_checkpoint
    (stateAt_escapeSweep_self hHOS_ge hHcls hNb (by rw [dqmaTotalWidth_eq]; dsimp only; omega)) ψ
    le_rfl

theorem stateAt_dqmaLowerSuperRound_self {K : ℕ} {N outStart hashOutStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberWitLen K N n ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (n : ℕ) (ψ : Qubits (dqmaTotalWidth K N outStart hashOutStart n)) :
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerSuperRound K N outStart hashGen n) ψ
      (dqmaLowerSuperRound K N outStart hashGen n).length = ψ := by
  rw [dqmaLowerSuperRound_eq, List.length_append, stateAt_append_right,
    stateAt_dqmaLowerConfBlock_self hOS_ge hHOS_ge hHcls n ψ]
  have h1 := hOS_ge n
  exact stateAt_hashJuggleStep_self hHOS_ge hHcls (by omega)
    (by rw [dqmaTotalWidth_eq]; dsimp only; omega) ψ

private theorem dqmaLowerGates_prefix_len (K : ℕ) (C N : ℕ → ℕ)
    (gen : List Bool → List GateCode) (x : List Bool) :
    (hadamardSeq (fiberWitLen K N x.length) (fiberCoinsLen K C N x.length) ++
      codesToDQPGates (gen x)).length = fiberCoinsLen K C N x.length + (gen x).length := by
  simp [length_hadamardSeq, codesToDQPGates_eq]

private theorem getElem_dqmaLowerGates_superRound (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool) {r s : ℕ}
    (hr : r < dqmaJuggleRounds K N x.length)
    (hs : s < (dqmaLowerSuperRound K N outStart hashGen x.length).length) :
    let t0 := fiberCoinsLen K C N x.length + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
    ∃ hlt : t0 + r * L_sr + s < (dqmaLowerGates K C N outStart gen hashGen x).length,
      (dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + s]'hlt =
        (dqmaLowerSuperRound K N outStart hashGen x.length)[s]'hs := by
  intro t0 L_sr
  have ht0 := dqmaLowerGates_prefix_len K C N gen x
  have hmul : (r + 1) * L_sr ≤ dqmaJuggleRounds K N x.length * L_sr := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hmul
  have hpre_lt : t0 + r * L_sr + s <
      ((hadamardSeq (fiberWitLen K N x.length) (fiberCoinsLen K C N x.length) ++
        codesToDQPGates (gen x)) ++
        repeatCircuit (dqmaJuggleRounds K N x.length)
          (dqmaLowerSuperRound K N outStart hashGen x.length)).length := by
    rw [List.length_append, ht0, length_repeatCircuit]
    dsimp only [t0, L_sr] at hmul ⊢; omega
  refine ⟨by rw [dqmaLowerGates_eq, List.length_append]; omega, ?_⟩
  simp only [dqmaLowerGates_eq]
  rw [List.getElem_append_left hpre_lt, List.getElem_append_right (by rw [ht0]; omega)]
  have hrep := getElem_repeatCircuit (R := dqmaJuggleRounds K N x.length) (r := r) (s := s)
    (step := dqmaLowerSuperRound K N outStart hashGen x.length) hr hs
  convert hrep using 2
  rw [ht0]; dsimp only [t0, L_sr]; omega

private theorem getElem_dqmaLowerGates_confBlock (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool) {r s : ℕ}
    (hr : r ≤ dqmaJuggleRounds K N x.length)
    (hs : s < (dqmaLowerConfBlock K N outStart hashGen x.length).length) :
    let t0 := fiberCoinsLen K C N x.length + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
    ∃ hlt : t0 + r * L_sr + s < (dqmaLowerGates K C N outStart gen hashGen x).length,
      (dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + s]'hlt =
        (dqmaLowerConfBlock K N outStart hashGen x.length)[s]'hs := by
  intro t0 L_sr
  by_cases hlt : r < dqmaJuggleRounds K N x.length
  · have hs_sr : s < L_sr := by
      dsimp only [L_sr]; rw [dqmaLowerSuperRound_eq, List.length_append]; omega
    obtain ⟨h1, h2⟩ := getElem_dqmaLowerGates_superRound K C N outStart gen hashGen x hlt hs_sr
    refine ⟨h1, h2.trans ?_⟩
    simp only [dqmaLowerSuperRound_eq]
    exact List.getElem_append_left hs
  · have hreq : r = dqmaJuggleRounds K N x.length := by omega
    subst hreq
    have ht0 := dqmaLowerGates_prefix_len K C N gen x
    have hpre_len : ((hadamardSeq (fiberWitLen K N x.length) (fiberCoinsLen K C N x.length) ++
          codesToDQPGates (gen x)) ++
          repeatCircuit (dqmaJuggleRounds K N x.length)
            (dqmaLowerSuperRound K N outStart hashGen x.length)).length =
        t0 + dqmaJuggleRounds K N x.length * L_sr := by
      rw [List.length_append, ht0, length_repeatCircuit]
    refine ⟨by rw [dqmaLowerGates_eq, List.length_append, hpre_len]; omega, ?_⟩
    simp only [dqmaLowerGates_eq]
    rw [List.getElem_append_right (by rw [hpre_len]; omega)]
    congr 1; rw [hpre_len]; omega

theorem stateAt_dqmaLowerGates_sample {K : ℕ} {C N outStart hashOutStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (x : List Bool) (ψ₀ : Qubits (dqmaTotalWidth K N outStart hashOutStart x.length))
    {r : ℕ} (hr : r ≤ dqmaJuggleRounds K N x.length) :
    let n := x.length
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ (t0 + r * L_sr) =
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ t0 := by
  dsimp only
  let t0 := fiberCoinsLen K C N x.length + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  change stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ (t0 + r * L_sr) =
    stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ t0
  have hOSW : ∀ k, fiberWitLen K N k ≤ outStart k := fun k => by
    have := hOS_ge k; rw [fiberInLen_eq] at this; omega
  have ht0_len : (hadamardSeq (fiberWitLen K N x.length) (fiberCoinsLen K C N x.length) ++
      codesToDQPGates (gen x)).length = t0 := dqmaLowerGates_prefix_len K C N gen x
  rw [dqmaLowerGates_eq]
  conv_lhs =>
    rw [stateAt_append_left _ _ _ _ (by
      rw [List.length_append, ht0_len, length_repeatCircuit]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _),
      ← ht0_len, stateAt_append_right, ht0_len]
  conv_rhs =>
    rw [stateAt_append_left _ _ _ _ (by rw [List.length_append, ht0_len]; omega),
      stateAt_append_left _ _ _ _ (by rw [ht0_len])]
  exact stateAt_repeatCircuit_checkpoint
    (stateAt_dqmaLowerSuperRound_self hOSW hHOS_ge hHcls x.length) _ hr

theorem stateAt_dqmaLowerGates_afterConf {K : ℕ} {C N outStart hashOutStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (x : List Bool) (ψ₀ : Qubits (dqmaTotalWidth K N outStart hashOutStart x.length))
    {r : ℕ} (hr : r ≤ dqmaJuggleRounds K N x.length) :
    let n := x.length
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    let L_conf := (dqmaLowerConfBlock K N outStart hashGen n).length
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ (t0 + r * L_sr + L_conf) =
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ t0 := by
  dsimp only
  let t0 := fiberCoinsLen K C N x.length + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  let L_conf := (dqmaLowerConfBlock K N outStart hashGen x.length).length
  change stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ (t0 + r * L_sr + L_conf) =
    stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ t0
  have hOSW : ∀ k, fiberWitLen K N k ≤ outStart k := fun k => by
    have := hOS_ge k; rw [fiberInLen_eq] at this; omega
  have hbase := stateAt_dqmaLowerGates_sample (gen := gen) (hashOutStart := hashOutStart)
    hOS_ge hHOS_ge hHcls x ψ₀ hr
  dsimp only at hbase
  have hslice_conf : ∀ s ≤ L_conf,
      stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
        (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ (t0 + r * L_sr + s) =
      stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
        (dqmaLowerConfBlock K N outStart hashGen x.length)
        (stateAt (dqmaTotalWidth K N outStart hashOutStart x.length)
          (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ t0) s := by
    intro s hs
    induction s with
    | zero => simp only [add_zero, stateAt_zero]; exact hbase
    | succ s ih =>
      obtain ⟨hlt, hgt⟩ := getElem_dqmaLowerGates_confBlock K C N outStart gen hashGen x hr
        (by omega : s < L_conf)
      have hgate : (dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + s]? =
          some ((dqmaLowerConfBlock K N outStart hashGen x.length)[s]'(by omega)) := by
        rw [List.getElem?_eq_getElem hlt, hgt]
      rw [show t0 + r * L_sr + (s + 1) = (t0 + r * L_sr + s) + 1 by omega]
      simp only [stateAt_succ, hgate, List.getElem?_eq_getElem (by omega : s < L_conf),
        ih (by omega)]
  rw [hslice_conf L_conf le_rfl]
  exact stateAt_dqmaLowerConfBlock_self hOSW hHOS_ge hHcls x.length _

theorem getElem_dqmaLowerGates_confSweep (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool)
    {r j s : ℕ} (hr : r ≤ dqmaJuggleRounds K N x.length) (hj : j < dqmaConfSweeps K N x.length)
    (hs : s < (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
      (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length) :
    let n := x.length
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    let swLen := (escapeSweep hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
      (outStart n + fiberOutLen K N n)).length
    ∃ hlt : t0 + r * L_sr + j * swLen + s < (dqmaLowerGates K C N outStart gen hashGen x).length,
      (dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + j * swLen + s]'hlt =
        (escapeSweep hashGen (N n * fiberElemBits K N n) (fiberElemBits K N n)
          (outStart n + fiberOutLen K N n))[s]'hs := by
  dsimp only
  let t0 := fiberCoinsLen K C N x.length + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  let swLen := (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
    (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length
  have hjs_lt : j * swLen + s < (dqmaLowerConfBlock K N outStart hashGen x.length).length := by
    rw [dqmaLowerConfBlock_eq, length_repeatCircuit]
    have h1 : (j + 1) * swLen ≤ dqmaConfSweeps K N x.length * swLen := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h1
    change s < swLen at hs
    change j * swLen + s < dqmaConfSweeps K N x.length * swLen
    omega
  have hconf_get : (dqmaLowerConfBlock K N outStart hashGen x.length)[j * swLen + s]'hjs_lt =
      (escapeSweep hashGen (N x.length * fiberElemBits K N x.length) (fiberElemBits K N x.length)
        (outStart x.length + fiberOutLen K N x.length))[s]'hs :=
    getElem_repeatCircuit hj hs
  obtain ⟨hlt, hgt⟩ := getElem_dqmaLowerGates_confBlock K C N outStart gen hashGen x hr hjs_lt
  have hadd : t0 + r * L_sr + j * swLen + s = t0 + r * L_sr + (j * swLen + s) := by omega
  refine ⟨by rw [hadd]; exact hlt, ?_⟩
  exact Eq.trans (by convert hgt using 2) hconf_get

theorem getElem_dqmaLowerGates_juggle (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen hashGen : List Bool → List GateCode) (x : List Bool)
    {r s : ℕ} (hr : r < dqmaJuggleRounds K N x.length)
    (hs : s < (dqmaLowerJuggleStep K N outStart hashGen x.length).length) :
    let n := x.length
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    let L_conf := (dqmaLowerConfBlock K N outStart hashGen n).length
    ∃ hlt : t0 + r * L_sr + L_conf + s < (dqmaLowerGates K C N outStart gen hashGen x).length,
      (dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + L_conf + s]'hlt =
        (dqmaLowerJuggleStep K N outStart hashGen x.length)[s]'hs := by
  dsimp only
  let t0 := fiberCoinsLen K C N x.length + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  let L_conf := (dqmaLowerConfBlock K N outStart hashGen x.length).length
  have hcs_sr : L_conf + s < L_sr := by
    dsimp only [L_sr, L_conf]; rw [dqmaLowerSuperRound_eq, List.length_append]; omega
  obtain ⟨hlt, hgt⟩ := getElem_dqmaLowerGates_superRound K C N outStart gen hashGen x hr hcs_sr
  have hadd : t0 + r * L_sr + L_conf + s = t0 + r * L_sr + (L_conf + s) := by omega
  refine ⟨by rw [hadd]; exact hlt, ?_⟩
  have hsr_get : (dqmaLowerSuperRound K N outStart hashGen x.length)[L_conf + s]'hcs_sr =
      (dqmaLowerJuggleStep K N outStart hashGen x.length)[s]'hs := by
    simp only [dqmaLowerSuperRound_eq]
    rw [List.getElem_append_right (Nat.le_add_right L_conf s)]
    have hsub : L_conf + s - (dqmaLowerConfBlock K N outStart hashGen x.length).length = s := by
      dsimp only [L_conf]; omega
    simp only [hsub]
  exact Eq.trans (by convert hgt using 2) hsr_get

theorem isMatrixBlock_dqmaLowerGates_fiber {K : ℕ} {C N outStart hashOutStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (x : List Bool)
    {B : Set (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart x.length))}
    (hB : ∀ (t : Fin (dqmaTotalWidth K N outStart hashOutStart x.length)),
      (t.val < fiberWitLen K N x.length ∨ outStart x.length + fiberOutLen K N x.length ≤ t.val) →
      ∀ z : Fin (dqmaTotalWidth K N outStart hashOutStart x.length) → Bool,
        BitString.equivFin _ z ∈ B ↔
          BitString.equivFin _ (Function.update z t (!z t)) ∈ B)
    {s : ℕ} (hs_lo : fiberCoinsLen K C N x.length + (gen x).length ≤ s)
    (hs_hi : s < (dqmaLowerGates K C N outStart gen hashGen x).length) :
    IsMatrixBlock (((dqmaLowerGates K C N outStart gen hashGen x)[s]'hs_hi).unitary
      (dqmaTotalWidth K N outStart hashOutStart x.length) :
      Matrix (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart x.length))
        (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart x.length)) ℂ) B := by
  let W := fiberWitLen K N x.length
  let b := fiberElemBits K N x.length
  let ancStart := outStart x.length + fiberOutLen K N x.length
  let m := dqmaTotalWidth K N outStart hashOutStart x.length
  have hOS_in : W + fiberCoinsLen K C N x.length + x.length + 1 ≤ outStart x.length :=
    hOS_ge x.length
  have hNb_le : N x.length * b + b ≤ ancStart := by
    have : W = (N x.length + 1) * b := rfl
    rw [Nat.succ_mul] at this; omega
  have hNb_W : N x.length * b + b = W := by
    have : W = (N x.length + 1) * b := rfl
    rw [Nat.succ_mul] at this; exact this.symm
  have hconf_blk : ∀ g ∈ dqmaLowerConfBlock K N outStart hashGen x.length,
      IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
    intro g hg
    simp only [dqmaLowerConfBlock_eq, repeatCircuit_eq, List.mem_flatten, List.mem_replicate] at hg
    obtain ⟨_, ⟨_, rfl⟩, hgm⟩ := hg
    refine isMatrixBlock_escapeSweep_of_invariant hHOS_ge hHcls hNb_le
      (by dsimp only [m, ancStart, b]; rw [dqmaTotalWidth_eq]; dsimp only; omega)
      (fun t ht => hB t (by dsimp only [W, ancStart, b] at *; omega)) g hgm
  have hjug_blk : ∀ g ∈ dqmaLowerJuggleStep K N outStart hashGen x.length,
      IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
    intro g hg
    refine isMatrixBlock_hashStep_of_invariant hHOS_ge hHcls (by omega)
      (by rw [dqmaTotalWidth_eq]; dsimp only; omega)
      (fun t ht => hB t (by dsimp only [W, ancStart] at *; omega))
      (wellFormed_hadamardRound (by rw [dqmaTotalWidth_eq]; dsimp only; omega))
      (fun g' hg' => by
        simp only [hadamardRound_eq, hadamardSeq_eq, List.mem_append, List.mem_reverse,
          List.mem_map, List.mem_range] at hg'
        rcases hg' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
          (rw [DQPGate.targetWire_hadamard]; omega)) g hg
  have ht0_len := dqmaLowerGates_prefix_len K C N gen x
  have hmem : (dqmaLowerGates K C N outStart gen hashGen x)[s]'hs_hi ∈
      repeatCircuit (dqmaJuggleRounds K N x.length)
          (dqmaLowerSuperRound K N outStart hashGen x.length) ++
        dqmaLowerConfBlock K N outStart hashGen x.length := by
    have hsplit : dqmaLowerGates K C N outStart gen hashGen x =
        (hadamardSeq W (fiberCoinsLen K C N x.length) ++ codesToDQPGates (gen x)) ++
          (repeatCircuit (dqmaJuggleRounds K N x.length)
              (dqmaLowerSuperRound K N outStart hashGen x.length) ++
            dqmaLowerConfBlock K N outStart hashGen x.length) := by
      rw [dqmaLowerGates_eq, List.append_assoc]
    have hs_ge : (hadamardSeq W (fiberCoinsLen K C N x.length) ++
        codesToDQPGates (gen x)).length ≤ s := by
      rw [ht0_len]; exact hs_lo
    have hget : ((hadamardSeq W (fiberCoinsLen K C N x.length) ++ codesToDQPGates (gen x)) ++
        (repeatCircuit (dqmaJuggleRounds K N x.length)
            (dqmaLowerSuperRound K N outStart hashGen x.length) ++
          dqmaLowerConfBlock K N outStart hashGen x.length))[s]'(by
            rw [← hsplit]; exact hs_hi) =
        (repeatCircuit (dqmaJuggleRounds K N x.length)
            (dqmaLowerSuperRound K N outStart hashGen x.length) ++
          dqmaLowerConfBlock K N outStart hashGen x.length)[s -
            (hadamardSeq W (fiberCoinsLen K C N x.length) ++ codesToDQPGates (gen x)).length]'(by
              have hlen := congrArg List.length hsplit
              rw [List.length_append] at hlen; omega) :=
      List.getElem_append_right hs_ge
    have hmem' := List.getElem_mem (l := repeatCircuit (dqmaJuggleRounds K N x.length)
      (dqmaLowerSuperRound K N outStart hashGen x.length) ++
      dqmaLowerConfBlock K N outStart hashGen x.length)
      (n := s - (hadamardSeq W (fiberCoinsLen K C N x.length) ++ codesToDQPGates (gen x)).length)
      (by have hlen := congrArg List.length hsplit; rw [List.length_append] at hlen; omega)
    rw [← hget] at hmem'
    simpa only [← hsplit] using hmem'
  rcases List.mem_append.mp hmem with h1 | h2
  · simp only [repeatCircuit_eq, List.mem_flatten, List.mem_replicate] at h1
    obtain ⟨_, ⟨_, rfl⟩, hgm⟩ := h1
    rcases List.mem_append.mp hgm with h1a | h1b
    · exact hconf_blk _ h1a
    · exact hjug_blk _ h1b
  · exact hconf_blk _ h2

theorem isMatrixBlock_dqmaLowerGates_confBlock {K : ℕ} {C N outStart hashOutStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (x : List Bool)
    {B : Set (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart x.length))}
    (hB : ∀ (t : Fin (dqmaTotalWidth K N outStart hashOutStart x.length)),
      ((N x.length * fiberElemBits K N x.length ≤ t.val ∧
          t.val < N x.length * fiberElemBits K N x.length + fiberElemBits K N x.length) ∨
        outStart x.length + fiberOutLen K N x.length ≤ t.val) →
      ∀ z : Fin (dqmaTotalWidth K N outStart hashOutStart x.length) → Bool,
        BitString.equivFin _ z ∈ B ↔
          BitString.equivFin _ (Function.update z t (!z t)) ∈ B)
    {r s : ℕ} (hr : r ≤ dqmaJuggleRounds K N x.length)
    (hs : s < (dqmaLowerConfBlock K N outStart hashGen x.length).length) :
    let n := x.length
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    ∃ hlt : t0 + r * L_sr + s < (dqmaLowerGates K C N outStart gen hashGen x).length,
      IsMatrixBlock (((dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + s]'hlt).unitary
        (dqmaTotalWidth K N outStart hashOutStart n) :
        Matrix (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart n))
          (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart n)) ℂ) B := by
  dsimp only
  let t0 := fiberCoinsLen K C N x.length + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  change ∃ hlt : t0 + r * L_sr + s < (dqmaLowerGates K C N outStart gen hashGen x).length,
    IsMatrixBlock (((dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + s]'hlt).unitary
      (dqmaTotalWidth K N outStart hashOutStart x.length) :
      Matrix (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart x.length))
        (Fin (2 ^ dqmaTotalWidth K N outStart hashOutStart x.length)) ℂ) B
  let b := fiberElemBits K N x.length
  let ancStart := outStart x.length + fiberOutLen K N x.length
  let swLen := (escapeSweep hashGen (N x.length * b) b ancStart).length
  have hsw_pos : 0 < swLen := by
    by_contra h0; push Not at h0
    have hsw0 : swLen = 0 := by omega
    rw [dqmaLowerConfBlock_eq, length_repeatCircuit] at hs
    change s < dqmaConfSweeps K N x.length * swLen at hs
    rw [hsw0, mul_zero] at hs; omega
  have hs_lt : s < dqmaConfSweeps K N x.length * swLen := by
    rw [dqmaLowerConfBlock_eq, length_repeatCircuit] at hs; exact hs
  have hj : s / swLen < dqmaConfSweeps K N x.length := (Nat.div_lt_iff_lt_mul hsw_pos).mpr hs_lt
  have hrem : s % swLen < swLen := Nat.mod_lt s hsw_pos
  obtain ⟨hlt, hgt⟩ := getElem_dqmaLowerGates_confSweep K C N outStart gen hashGen x hr hj hrem
  have hidx_eq : t0 + r * L_sr + s = t0 + r * L_sr + (s / swLen) * swLen + s % swLen := by
    have hdm := Nat.div_add_mod s swLen; rw [mul_comm] at hdm; omega
  refine ⟨by rw [hidx_eq]; exact hlt, ?_⟩
  have hge : (dqmaLowerGates K C N outStart gen hashGen x)[t0 + r * L_sr + s]'(by
      rw [hidx_eq]; exact hlt) =
      (escapeSweep hashGen (N x.length * b) b ancStart)[s % swLen]'hrem := by
    convert hgt using 2
  rw [hge]
  have hOS_in := hOS_ge x.length
  have hNb_le : N x.length * b + b ≤ ancStart := by
    have h1 : fiberWitLen K N x.length = (N x.length + 1) * b := rfl
    rw [Nat.succ_mul] at h1; rw [fiberInLen_eq] at hOS_in; omega
  exact isMatrixBlock_escapeSweep_of_invariant hHOS_ge hHcls hNb_le
    (by rw [dqmaTotalWidth_eq]; dsimp only [ancStart, b]; omega) hB _ (List.getElem_mem hrem)

/-! ### Part 1: Elementary Decay, History-Support, and Subround-State Helpers -/

private theorem two_mul_exp_neg_one_le : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
  exact h1

private theorem exp_neg_30_le : Real.exp (-30 : ℝ) ≤ 1 / 1000 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  calc Real.exp (-30 : ℝ) = Real.exp ((30 : ℕ) * (-1 : ℝ)) := by norm_num
    _ = (Real.exp (-1 : ℝ)) ^ 30 := Real.exp_nat_mul (-1) 30
    _ ≤ (1 / 2 : ℝ) ^ 30 := pow_le_pow_left₀ (Real.exp_pos _).le h2 30
    _ ≤ 1 / 1000 := by norm_num

theorem dqma_visit_miss_le {p b : ℕ} (hp : 1 ≤ p) (hb_lt : p < 2 ^ b) :
    (p ^ 6 : ℝ) * (1 - 1 / (16 * (p ^ 6 : ℝ))) ^ (16 * p ^ 6 * (7 * b + 30)) ≤ 1 / 1000 := by
  set M := p ^ 6
  have hM : 1 ≤ M := Nat.pow_pos hp
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 : 1 - 1 / (16 * (M : ℝ)) ≤ Real.exp (-(1 / (16 * (M : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (16 * (M : ℝ))))]
  have hnn : 0 ≤ 1 - 1 / (16 * (M : ℝ)) := by
    have : 1 / (16 * (M : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hpow : (1 - 1 / (16 * (M : ℝ))) ^ (16 * M * (7 * b + 30)) ≤
      Real.exp (-((7 * b + 30 : ℕ) : ℝ)) := by
    calc _ ≤ (Real.exp (-(1 / (16 * (M : ℝ))))) ^ (16 * M * (7 * b + 30)) :=
          pow_le_pow_left₀ hnn h1 _
      _ = Real.exp (((16 * M * (7 * b + 30) : ℕ) : ℝ) * -(1 / (16 * (M : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((7 * b + 30 : ℕ) : ℝ)) := by
          congr 1; push_cast
          have hMne : (M : ℝ) ≠ 0 := by positivity
          field_simp [hMne]
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (7 * b) := by
    have h1 : M ≤ (2 ^ b) ^ 6 := Nat.pow_le_pow_left hb_lt.le 6
    have h2 : (2 ^ b) ^ 6 ≤ 2 ^ (7 * b) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans h2
  have hcast : ((p ^ 6 : ℕ) : ℝ) = (p : ℝ) ^ 6 := by push_cast; rfl
  rw [← hcast]
  calc (M : ℝ) * (1 - 1 / (16 * (M : ℝ))) ^ (16 * M * (7 * b + 30))
      ≤ (2 : ℝ) ^ (7 * b) * Real.exp (-((7 * b + 30 : ℕ) : ℝ)) :=
        mul_le_mul hM_le hpow (pow_nonneg hnn _) (by positivity)
    _ = ((2 : ℝ) * Real.exp (-1)) ^ (7 * b) * Real.exp (-30 : ℝ) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ 1 ^ (7 * b) * (1 / 1000 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) two_mul_exp_neg_one_le _)
          exp_neg_30_le (Real.exp_pos _).le (by norm_num)
    _ = 1 / 1000 := by simp

theorem dqma_conflict_union_le {p b : ℕ} (hp : 1 ≤ p) (hb24 : 24 ≤ b)
    (hb_lt : p < 2 ^ b) (hb_ub : 2 ^ b ≤ 2 ^ 24 + 2 * p) :
    ((16 * p ^ 6 * (7 * b + 30) + 1 : ℕ) : ℝ) *
      (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^
        (6400 * b * (2 ^ 24 + 2 * p) * (7 * b + 30)) ≤ 1 / 1000 := by
  set D := 6400 * b * (2 ^ 24 + 2 * p)
  have hb_pos : 0 < b := by omega
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) hb_pos) (by omega)
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hle_D : 6400 * (b : ℝ) * (2 ^ b : ℝ) ≤ (D : ℝ) := by
    have h1 : 6400 * b * 2 ^ b ≤ D := Nat.mul_le_mul_left _ hb_ub
    exact_mod_cast h1
  have hinv_le : 1 / (D : ℝ) ≤ 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hle_D
  have hbase_le : 1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ)) ≤ Real.exp (-(1 / (D : ℝ))) := by
    have h1 := Real.add_one_le_exp (-(1 / (D : ℝ)))
    linarith
  have hbase_nn : 0 ≤ 1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ)) := by
    have : 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      have h2b : (1 : ℝ) ≤ (2 ^ b : ℝ) := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hpow : (1 - 1 / (6400 * (b : ℝ) * (2 ^ b : ℝ))) ^ (D * (7 * b + 30)) ≤
      Real.exp (-((7 * b + 30 : ℕ) : ℝ)) := by
    calc _ ≤ (Real.exp (-(1 / (D : ℝ)))) ^ (D * (7 * b + 30)) :=
          pow_le_pow_left₀ hbase_nn hbase_le _
      _ = Real.exp (((D * (7 * b + 30) : ℕ) : ℝ) * -(1 / (D : ℝ))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((7 * b + 30 : ℕ) : ℝ)) := by
          congr 1; push_cast; field_simp [hDr.ne']
  have hR_le : 16 * p ^ 6 * (7 * b + 30) + 1 ≤ 2 ^ (7 * b) := by
    have hlin : ∀ k, 24 ≤ k → 16 * (7 * k + 30) + 1 ≤ 2 ^ k := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ']; omega
    have h1 : 16 * (7 * b + 30) + 1 ≤ 2 ^ b := hlin b hb24
    have h2 : p ^ 6 ≤ 2 ^ (6 * b) := by
      have := Nat.pow_le_pow_left hb_lt.le 6; rwa [← pow_mul, mul_comm] at this
    have hp6_pos : 1 ≤ p ^ 6 := Nat.pow_pos hp
    calc 16 * p ^ 6 * (7 * b + 30) + 1
        ≤ p ^ 6 * (16 * (7 * b + 30) + 1) := by nlinarith
      _ ≤ 2 ^ (6 * b) * 2 ^ b := Nat.mul_le_mul h2 h1
      _ = 2 ^ (7 * b) := by rw [← pow_add]; congr 1; omega
  have hRr : ((16 * p ^ 6 * (7 * b + 30) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (7 * b) := by
    exact_mod_cast hR_le
  calc _ ≤ (2 : ℝ) ^ (7 * b) * Real.exp (-((7 * b + 30 : ℕ) : ℝ)) :=
        mul_le_mul hRr hpow (pow_nonneg hbase_nn _) (by positivity)
    _ = ((2 : ℝ) * Real.exp (-1)) ^ (7 * b) * Real.exp (-30 : ℝ) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ 1 ^ (7 * b) * (1 / 1000 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) two_mul_exp_neg_one_le _)
          exp_neg_30_le (Real.exp_pos _).le (by norm_num)
    _ = 1 / 1000 := by simp

theorem hvHistoryProb_pos_mem_supp {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    (h : Fin (gs.length + 1) → Fin (2 ^ m)) (hpos : 0 < hiddenVariableHistoryProb T m gs ψ₀ h)
    (t : Fin (gs.length + 1)) :
    0 < ‖(stateAt m gs ψ₀ t.val).ofLp ((BitString.equivFin m).symm (h t))‖ ^ 2 := by
  have haux : ∀ k (hk : k ≤ gs.length),
      0 < ‖(stateAt m gs ψ₀ k).ofLp ((BitString.equivFin m).symm (h ⟨k, by omega⟩))‖ ^ 2 := by
    intro k; induction k with
    | zero =>
      intro _
      rw [hiddenVariableHistoryProb_eq] at hpos
      have hprod_nn : 0 ≤ ∏ s : Fin gs.length,
          T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ s.val)) ((gs[s.val]).unitary m)
            (h ⟨s.val, by omega⟩) (h ⟨s.val + 1, by omega⟩) :=
        Finset.prod_nonneg fun s _ =>
          (T.rowStochastic (2 ^ m) _ _ (isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ₀]))).1
            _ _
      exact pos_of_mul_pos_left hpos hprod_nn
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hk_lt : k < gs.length := by omega
      have hst_pos : 0 < hvStep T m gs ψ₀ k (h ⟨k, by omega⟩) (h ⟨k + 1, by omega⟩) := by
        have hnn := (isRowStochastic_hvStep T m gs hψ₀ k).1 (h ⟨k, by omega⟩) (h ⟨k + 1, by omega⟩)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hS0 : T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ k)) ((gs[k]'hk_lt).unitary m)
            (h ⟨k, by omega⟩) (h ⟨k + 1, by omega⟩) = 0 := by
          simpa [hvStep_eq, hk_lt] using h0.symm
        have hp0 : hiddenVariableHistoryProb T m gs ψ₀ h = 0 := by
          rw [hiddenVariableHistoryProb_eq]
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk_lt⟩ : Fin gs.length)) hS0, mul_zero]
        linarith
      have hmarg := hvStep_marginal hM m gs hψ₀ hk_lt (h ⟨k + 1, by omega⟩)
      have hst := isRowStochastic_hvStep T m gs hψ₀ k
      have hle := Finset.single_le_sum
        (f := fun i => hvStep T m gs ψ₀ k i (h ⟨k + 1, by omega⟩) *
          ‖(stateAt m gs ψ₀ k).ofLp ((BitString.equivFin m).symm i)‖ ^ 2)
        (fun i _ => mul_nonneg (hst.1 i _) (sq_nonneg _)) (Finset.mem_univ (h ⟨k, by omega⟩))
      rw [hmarg] at hle
      exact lt_of_lt_of_le (mul_pos hst_pos hprev) hle
  exact haux t.val (Nat.lt_succ_iff.mp t.isLt)

theorem hvHistoryProb_pos_block_preserve {T : HiddenVariableTheory}
    (hI : IndifferenceAxiom T) (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    (h : Fin (gs.length + 1) → Fin (2 ^ m)) (hpos : 0 < hiddenVariableHistoryProb T m gs ψ₀ h)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ gs.length) (B : Set (Fin (2 ^ m)))
    (hB : ∀ s : ℕ, t₁ ≤ s → (hs : s < t₂) →
      IsMatrixBlock ((gs[s]'(by omega)).unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B) :
    h ⟨t₁, by omega⟩ ∈ B ↔ h ⟨t₂, by omega⟩ ∈ B := by
  induction ht₁₂ with
  | refl => exact Iff.rfl
  | @step k hk ih =>
    have h1 := ih (by omega) (fun s hs1 hs2 => hB s hs1 (by omega))
    have hblk := isMatrixBlock_hvStep hI m gs hψ₀ (by omega : k < gs.length)
      (hB k hk (Nat.lt_succ_self k))
    have hstep_pos : 0 < hvStep T m gs ψ₀ k (h ⟨k, by omega⟩) (h ⟨k + 1, by omega⟩) := by
      have hnn := (isRowStochastic_hvStep T m gs hψ₀ k).1 (h ⟨k, by omega⟩) (h ⟨k + 1, by omega⟩)
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hk_lt : k < gs.length := by omega
      have hS0 : T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ k)) ((gs[k]'hk_lt).unitary m)
          (h ⟨k, by omega⟩) (h ⟨k + 1, by omega⟩) = 0 := by
        simpa [hvStep_eq, hk_lt] using h0.symm
      have hp0 : hiddenVariableHistoryProb T m gs ψ₀ h = 0 := by
        rw [hiddenVariableHistoryProb_eq]
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk_lt⟩ : Fin gs.length)) hS0, mul_zero]
      linarith
    have hstep_iff : h ⟨k, by omega⟩ ∈ B ↔ h ⟨k + 1, by omega⟩ ∈ B := by
      constructor
      · intro hin; by_contra hout
        have := hblk _ _ (Or.inl ⟨hin, hout⟩); linarith
      · intro hin; by_contra hout
        have := hblk _ _ (Or.inr ⟨hout, hin⟩); linarith
    exact h1.trans hstep_iff

theorem stateAt_dqmaLowerGates_confSubround {K : ℕ} {C N outStart hashOutStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (x : List Bool) (ψ₀ : Qubits (dqmaTotalWidth K N outStart hashOutStart x.length))
    {r j idx : ℕ} (hr : r ≤ dqmaJuggleRounds K N x.length)
    (hj : j < dqmaConfSweeps K N x.length) (hidx : idx ≤ 8 * fiberElemBits K N x.length) :
    let n := x.length
    let b := fiberElemBits K N n
    let ancStart := outStart n + fiberOutLen K N n
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    let swLen := (escapeSweep hashGen (N n * b) b ancStart).length
    let off := escapeSweepOffset hashGen (N n * b) b ancStart idx
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ (t0 + r * L_sr + j * swLen + off) =
    stateAt (dqmaTotalWidth K N outStart hashOutStart n)
      (dqmaLowerGates K C N outStart gen hashGen x) ψ₀ t0 := by
  dsimp only
  let t0 := fiberCoinsLen K C N x.length + (gen x).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  let sw := escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
    (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)
  let swLen := sw.length
  let off := escapeSweepOffset hashGen (N x.length * fiberElemBits K N x.length)
    (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length) idx
  let m := dqmaTotalWidth K N outStart hashOutStart x.length
  let gs := dqmaLowerGates K C N outStart gen hashGen x
  let ψa := stateAt m gs ψ₀ t0
  change stateAt m gs ψ₀ (t0 + r * L_sr + j * swLen + off) = ψa
  have hOS_in := hOS_ge x.length
  have hNb_le : N x.length * fiberElemBits K N x.length + fiberElemBits K N x.length ≤
      outStart x.length + fiberOutLen K N x.length := by
    have h1 : fiberWitLen K N x.length = (N x.length + 1) * fiberElemBits K N x.length := rfl
    rw [Nat.succ_mul] at h1; rw [fiberInLen_eq] at hOS_in; omega
  have hanc_m : outStart x.length + fiberOutLen K N x.length +
      (hashOutStart (fiberElemBits K N x.length + (fiberElemBits K N x.length + 1)) +
        (fiberElemBits K N x.length + (fiberElemBits K N x.length + 1))) ≤ m := by
    dsimp only [m]; rw [dqmaTotalWidth_eq]; dsimp only; omega
  have hst_sweep (j' : ℕ) (hj' : j' ≤ dqmaConfSweeps K N x.length) :
      stateAt m gs ψ₀ (t0 + r * L_sr + j' * swLen) = ψa := by
    induction j' with
    | zero =>
      simp only [zero_mul, add_zero]
      exact stateAt_dqmaLowerGates_sample (gen := gen) (hashOutStart := hashOutStart)
        hOS_ge hHOS_ge hHcls x ψ₀ hr
    | succ j' ih =>
      have hsl : ∀ s ≤ swLen,
          stateAt m gs ψ₀ (t0 + r * L_sr + j' * swLen + s) =
            stateAt m sw ψa s := by
        intro s hs; induction s with
        | zero => simp only [add_zero]; exact ih (by omega)
        | succ s ihs =>
          rw [show t0 + r * L_sr + j' * swLen + (s + 1) =
            (t0 + r * L_sr + j' * swLen + s) + 1 by omega]
          have hs_sw : s < (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
              (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length :=
            by dsimp only [swLen, sw] at *; omega
          obtain ⟨hlt, hgt⟩ := getElem_dqmaLowerGates_confSweep K C N outStart gen hashGen x hr
            (j := j') (by omega) hs_sw
          rw [stateAt_succ, stateAt_succ, ihs (by omega)]
          dsimp only [t0, L_sr, swLen, sw, gs]
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hs_sw, hgt]
      rw [show t0 + r * L_sr + (j' + 1) * swLen = t0 + r * L_sr + j' * swLen + swLen by
        rw [Nat.succ_mul]; omega, hsl swLen le_rfl]
      exact stateAt_escapeSweep_self hHOS_ge hHcls hNb_le hanc_m ψa
  have hoff_le : off ≤ swLen := escapeSweepOffset_le_length _ _ _ _ hidx
  have hsl : ∀ s ≤ off,
      stateAt m gs ψ₀ (t0 + r * L_sr + j * swLen + s) =
        stateAt m sw ψa s := by
    intro s hs; induction s with
    | zero => simp only [add_zero]; exact hst_sweep j (by omega)
    | succ s ihs =>
      rw [show t0 + r * L_sr + j * swLen + (s + 1) = (t0 + r * L_sr + j * swLen + s) + 1 by omega]
      have hs_sw : s < (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
          (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length :=
        by dsimp only [swLen, sw] at *; omega
      obtain ⟨hlt, hgt⟩ := getElem_dqmaLowerGates_confSweep K C N outStart gen hashGen x hr hj hs_sw
      rw [stateAt_succ, stateAt_succ, ihs (by omega)]
      dsimp only [t0, L_sr, swLen, sw, gs]
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hs_sw, hgt]
  rw [hsl off le_rfl]
  exact stateAt_escapeSweep_prefix hHOS_ge hHcls hidx hNb_le hanc_m ψa

theorem pdqmaOutBits_eq_of_same_z (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool) (hC_ge : V_pcp.coins x ≤ C x.length)
    {p : ℕ} [Fact p.Prime] (_hp_eq : p = fiberPrime K N x.length)
    (hb_lt : p < 2 ^ fiberElemBits K N x.length)
    (z : Fin (N x.length) → ZMod p) (y₁ y₂ : ZMod p)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    pdqmaOutBits K V_pcp C N x (encZY hb_lt z y₁) r =
      pdqmaOutBits K V_pcp C N x (encZY hb_lt z y₂) r := by
  let w₁ : Fin (fiberWitLen K N x.length) → Bool := encZY hb_lt z y₁
  let w₂ : Fin (fiberWitLen K N x.length) → Bool := encZY hb_lt z y₂
  have h1 := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge w₁ r
  have h2 := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge w₂ r
  have htake : (List.ofFn w₁).take (N x.length * fiberElemBits K N x.length) =
      (List.ofFn w₂).take (N x.length * fiberElemBits K N x.length) := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    change (List.ofFn (encZY hb_lt z y₁)).take (N x.length * fiberElemBits K N x.length) =
      (List.ofFn (encZY hb_lt z y₂)).take (N x.length * fiberElemBits K N x.length)
    rw [ofFn_encZY, ofFn_encZY, encZYBits_eq, encZYBits_eq]
    have hlen : (packNatList p (fiberElemBits K N x.length)
        (List.ofFn fun i => (z i).val)).length =
        N x.length * fiberElemBits K N x.length := by
      rw [length_packNatList hp hb_lt, List.length_ofFn]
    rw [List.take_left' hlen, List.take_left' hlen]
  change pdqmaOutBits K V_pcp C N x w₁ r = pdqmaOutBits K V_pcp C N x w₂ r
  rw [h1, h2, htake]

theorem ySlice_binaryValue_eq_iff {m xStart xLen : ℕ} (hxl : xStart + xLen ≤ m)
    (u v : Fin m → Bool) :
    binaryValue (((List.ofFn u).drop xStart).take xLen) =
      binaryValue (((List.ofFn v).drop xStart).take xLen) ↔
      sliceBits xStart xLen hxl u = sliceBits xStart xLen hxl v := by
  have hof (w : Fin m → Bool) : ((List.ofFn w).drop xStart).take xLen =
      List.ofFn (sliceBits xStart xLen hxl w) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hi
    simp [sliceBits_apply]
  rw [hof u, hof v]
  constructor
  · intro h
    have hlist := binaryValue_injective_of_length_eq (by simp) h
    funext i
    have hget := congrArg (fun l : List Bool => l.getD i.val false) hlist
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn, List.getElem_ofFn] at hget
    exact hget
  · intro h; rw [h]

end Papers.arxiv_2403_02543
