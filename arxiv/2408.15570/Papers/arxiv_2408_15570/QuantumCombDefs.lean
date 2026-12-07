module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.QuantumTrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic

/-!
# Finite-Horizon Quantum Stopping Combs and Tree-to-Comb Encoding

Section 5 (`Proof_continuity.tex:190–204`) of Daiki Suruga, *Direct sum theorems beyond query
complexity* (`arXiv:2408.15570v1`):

## Main definitions & results

* `QuantumTree.fallbackTree`: bounded-cutoff zero-error fallback combinator replacing any branch
  exceeding `B` oracle queries by a fixed zero-error fallback tree `t₀`.
* `StopComb`, `StopComb.IsValid`, `StopComb.combCost`, `StopComb.combErr`: finite-horizon quantum
  stopping combs with `rem` remaining query slots and classical output buckets `Fin mOut`.
* `treeToComb`, `treeToComb_spec`: exact representation of any bounded-depth `QuantumTree` as a
  valid `StopComb` preserving expected query cost and Born-rule error probability.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

universe v v'

/-! ### Part 1: Additive PSD Evaluation and Zero-Error Fallback on `QuantumTree` -/

namespace QuantumTree

section AdditivityAndFallback

variable {Idx QIn QOut HOut COut : Type*}
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut]

/-- `expectedCost` is additive in the input matrix `ρ₁ + ρ₂`. -/
theorem expectedCost_add (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    (ρ₁ ρ₂ : Matrix (Fin anc) (Fin anc) ℂ) :
    t.expectedCost E (ρ₁ + ρ₂) = t.expectedCost E ρ₁ + t.expectedCost E ρ₂ := by
  induction t with
  | halt => simp
  | measure _ _ op _ _ ih =>
    simp only [expectedCost_measure, QuantumCPMap.apply_add, ih, sum_add_distrib]
  | call anc idx _ ih =>
    simp only [expectedCost_call, Matrix.trace_add, Complex.add_re, QuantumChannel.apply_add, ih]
    ring

/-- `expectedCost` distributes over finite sums of matrices. -/
theorem expectedCost_sum {ι : Type*} (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (s : Finset ι)
    (f : ι → Matrix (Fin anc) (Fin anc) ℂ) :
    t.expectedCost E (∑ i ∈ s, f i) = ∑ i ∈ s, t.expectedCost E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.expectedCost_real_smul E 0 0
  | insert a s ha ih => rw [sum_insert ha, t.expectedCost_add, ih, sum_insert ha]

/-- Under classical output (`[Subsingleton HOut]`), `errorProb` is additive on positive semidefinite
matrices `ρ₁, ρ₂`. -/
theorem errorProb_add_posSemidef [Subsingleton HOut] [Nonempty HOut]
    (E : Idx → QuantumChannel QIn QOut) (S : Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ₁ ρ₂ : Matrix (Fin anc) (Fin anc) ℂ} (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) :
    t.errorProb E S (ρ₁ + ρ₂) = t.errorProb E S ρ₁ + t.errorProb E S ρ₂ := by
  classical
  let σ₀ : DensityState HOut := DensityState.basis (Classical.arbitrary HOut)
  induction t with
  | halt m op hTP cout =>
    rw [errorProb_halt_subsingleton E S σ₀ m op hTP cout (hρ₁.add hρ₂),
      errorProb_halt_subsingleton E S σ₀ m op hTP cout hρ₁,
      errorProb_halt_subsingleton E S σ₀ m op hTP cout hρ₂, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · simp
    · simp [QuantumCPMap.apply_add, Matrix.trace_add]
  | measure _ _ op _ _ ih =>
    simp only [errorProb_measure, QuantumCPMap.apply_add]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ₁) ((op a).posSemidef_apply hρ₂)
  | call anc idx _ ih =>
    simp only [errorProb_call, QuantumChannel.apply_add]
    exact ih (((E idx).amplified anc).posSemidef_apply hρ₁)
      (((E idx).amplified anc).posSemidef_apply hρ₂)

/-- Under classical output (`[Subsingleton HOut]`), `errorProb` distributes over finite sums of
positive semidefinite matrices. -/
theorem errorProb_sum_posSemidef [Subsingleton HOut] [Nonempty HOut] {ι : Type*}
    (E : Idx → QuantumChannel QIn QOut) (S : Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (s : Finset ι)
    (f : ι → Matrix (Fin anc) (Fin anc) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    t.errorProb E S (∑ i ∈ s, f i) = ∑ i ∈ s, t.errorProb E S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.errorProb_real_smul E S le_rfl Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [sum_insert ha,
      t.errorProb_add_posSemidef E S (hf a (mem_insert_self a s))
        (posSemidef_sum _ fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi)), sum_insert ha]

/-- Sharp Markov query-tail inequality `(B + 1) · Pr[T > B] ≤ E[T]` on a normalized
`QuantumTree`. -/
theorem succ_mul_tailProb_le_expectedCost (E : Idx → QuantumChannel QIn QOut)
    (t : QuantumTree Idx QIn QOut HOut COut 1) (B : ℕ) :
    ((B : ℝ) + 1) * t.tailProb E initAncilla B ≤ t.expectedCost E initAncilla := by
  rw [t.expectedCost_eq_sum_stepProb E initAncilla le_rfl, tailProb_eq_sum, mul_sum]
  refine (sum_le_sum fun k hk ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
      mul_nonneg (Nat.cast_nonneg k) (t.stepProb_nonneg E posSemidef_initAncilla k))
  have hlt : B + 1 ≤ k := Nat.succ_le_of_lt (mem_filter.mp hk).2
  have hle : (B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
  exact mul_le_mul_of_nonneg_right hle (t.stepProb_nonneg E posSemidef_initAncilla k)

omit [DecidableEq QIn] in
/-- Run `t` for at most `B` oracle queries; if `t` attempts a `(B + 1)`-st query, trace out the
current ancilla to `initAncilla` and execute the fallback tree `t₀` instead. -/
noncomputable def fallbackTree (t₀ : QuantumTree Idx QIn QOut HOut COut 1) :
    ℕ → ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      QuantumTree Idx QIn QOut HOut COut anc
  | _, _, .halt m op hTP cout => .halt m op hTP cout
  | B, _, .measure m anc' op hTP next =>
      .measure m anc' op hTP fun a ↦ fallbackTree t₀ B (next a)
  | 0, _, .call anc _ _ =>
      let reset := QuantumChannel.constState (Fin (anc * Fintype.card QIn)) (DensityState.basis 0)
      .measure 1 1 (fun _ ↦ reset.toQuantumCPMap) reset.isTracePreservingFamily_singleton
        fun _ ↦ t₀
  | B + 1, _, .call anc idx next =>
      .call anc idx (fallbackTree t₀ B next)

private theorem basis_zero_fin1_eq_initAncilla :
    (DensityState.basis (0 : Fin 1)).mat = initAncilla := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simp [DensityState.basis_mat_apply, initAncilla_eq_one]

omit [DecidableEq QIn] in
/-- Worst-case query depth of `fallbackTree t₀ B t` is at most `B + t₀.queryDepth`. -/
theorem queryDepth_fallbackTree_le (t₀ : QuantumTree Idx QIn QOut HOut COut 1) :
    ∀ (B : ℕ) {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc),
      (fallbackTree t₀ B t).queryDepth ≤ B + t₀.queryDepth
  | _, _, .halt _ _ _ _ => Nat.zero_le _
  | B, _, .measure _ _ _ _ next => by
      simp only [fallbackTree, queryDepth]
      exact Finset.sup_le fun a _ ↦ queryDepth_fallbackTree_le t₀ B (next a)
  | 0, _, .call _ _ _ => by simp [fallbackTree]
  | B + 1, _, .call _ _ next => by
      simp only [fallbackTree, queryDepth]
      have h := queryDepth_fallbackTree_le t₀ B next
      omega

/-- When `t₀` has zero error on `(E, S)`, `fallbackTree t₀ B t` has error at most `t.errorProb`. -/
theorem errorProb_fallbackTree_le (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut))
    {t₀ : QuantumTree Idx QIn QOut HOut COut 1} (ht₀ : t₀.errorProb E S initAncilla = 0) :
    ∀ (B : ℕ) {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc)
      {ρ : Matrix (Fin anc) (Fin anc) ℂ} (_ : ρ.PosSemidef),
      (fallbackTree t₀ B t).errorProb E S ρ ≤ t.errorProb E S ρ
  | _, _, .halt _ _ _ _, _, _ => le_rfl
  | B, _, .measure _ _ op _ next, _, hρ =>
      sum_le_sum fun a _ ↦ errorProb_fallbackTree_le E S ht₀ B (next a) ((op a).posSemidef_apply hρ)
  | 0, _, .call anc idx next, ρ, hρ => by
      simp only [fallbackTree, errorProb, Finset.univ_unique, Fin.default_eq_zero, sum_singleton]
      have hreset : ((QuantumChannel.constState (Fin (anc * Fintype.card QIn))
          (DensityState.basis 0)).toQuantumCPMap).apply ρ = ρ.trace.re • initAncilla := by
        change (QuantumChannel.constState _ _).apply ρ = _
        rw [QuantumChannel.apply_constState, basis_zero_fin1_eq_initAncilla,
          ← posSemidef_trace_eq_ofReal_re hρ]
        ext i j; simp [Complex.real_smul]
      rw [hreset, t₀.errorProb_real_smul E S (posSemidef_trace_re_nonneg hρ) posSemidef_initAncilla,
        ht₀, mul_zero]
      exact next.errorProb_nonneg E S (((E idx).amplified anc).posSemidef_apply hρ)
  | B + 1, _, .call anc idx next, _, hρ =>
      errorProb_fallbackTree_le E S ht₀ B next (((E idx).amplified anc).posSemidef_apply hρ)

/-- Expected query cost of `fallbackTree t₀ B t` is bounded by
`t.expectedCost + t₀.queryDepth · t.tailProb B`. -/
theorem expectedCost_fallbackTree_le (E : Idx → QuantumChannel QIn QOut)
    (t₀ : QuantumTree Idx QIn QOut HOut COut 1) :
    ∀ (B : ℕ) {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc)
      {ρ : Matrix (Fin anc) (Fin anc) ℂ} (_ : ρ.PosSemidef),
      (fallbackTree t₀ B t).expectedCost E ρ ≤
        t.expectedCost E ρ + (t₀.queryDepth : ℝ) * t.tailProb E ρ B
  | B, _, .halt _ _ _ _, _, hρ => by
      simp only [fallbackTree, expectedCost, zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) (tailProb_nonneg E _ hρ B)
  | B, _, .measure _ _ op hTP next, ρ, hρ => by
      have htail : (QuantumTree.measure _ _ op hTP next).tailProb E ρ B =
          ∑ a, (next a).tailProb E ((op a).apply ρ) B := by
        let M := (QuantumTree.measure _ _ op hTP next).queryDepth
        rw [tailProb_eq_sum_filter _ _ _ B M le_rfl]
        simp only [stepProb_measure]
        rw [sum_comm]
        exact sum_congr rfl fun a _ ↦
          ((next a).tailProb_eq_sum_filter E _ B M
            (le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a))).symm
      dsimp only [fallbackTree]
      rw [expectedCost_measure, expectedCost_measure, htail, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun a _ ↦
        expectedCost_fallbackTree_le E t₀ B (next a) ((op a).posSemidef_apply hρ)
  | 0, _, .call anc idx next, ρ, hρ => by
      have htail : (QuantumTree.call anc idx next).tailProb E ρ 0 = ρ.trace.re := by
        rw [← (QuantumTree.call anc idx next).sum_stepProb E ρ le_rfl, tailProb_eq_sum,
          queryDepth_call, sum_range_succ']
        have h0 : (QuantumTree.call anc idx next).stepProb E ρ 0 = 0 := rfl
        rw [h0, add_zero]
        have hfilt : (range (1 + next.queryDepth + 1)).filter (0 < ·) =
            (range (1 + next.queryDepth)).image (· + 1) := by
          ext k
          simp only [mem_filter, mem_range, mem_image]
          refine ⟨fun ⟨hk, hpos⟩ ↦ ⟨k - 1, by omega, by omega⟩, ?_⟩
          rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, sum_image fun _ _ _ _ h ↦ by omega]
      rw [htail]
      simp only [fallbackTree, expectedCost_measure, Finset.univ_unique, Fin.default_eq_zero,
        sum_singleton]
      have hreset : ((QuantumChannel.constState (Fin (anc * Fintype.card QIn))
          (DensityState.basis 0)).toQuantumCPMap).apply ρ = ρ.trace.re • initAncilla := by
        change (QuantumChannel.constState _ _).apply ρ = _
        rw [QuantumChannel.apply_constState, basis_zero_fin1_eq_initAncilla,
          ← posSemidef_trace_eq_ofReal_re hρ]
        ext i j; simp [Complex.real_smul]
      rw [hreset, t₀.expectedCost_real_smul E]
      have hle : t₀.expectedCost E initAncilla ≤ t₀.queryDepth := by
        simpa using t₀.expectedCost_le_queryDepth E posSemidef_initAncilla
      have hmul_le : ρ.trace.re * t₀.expectedCost E initAncilla ≤
          (t₀.queryDepth : ℝ) * ρ.trace.re := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (posSemidef_trace_re_nonneg hρ)
      have hnn : 0 ≤ (QuantumTree.call anc idx next).expectedCost E ρ :=
        expectedCost_nonneg E (QuantumTree.call anc idx next) hρ
      linarith
  | B + 1, _, .call anc idx next, ρ, hρ => by
      have htail : (QuantumTree.call anc idx next).tailProb E ρ (B + 1) =
          next.tailProb E (((E idx).amplified anc).apply ρ) B := by
        rw [tailProb_eq_sum, tailProb_eq_sum, queryDepth_call]
        have hfilt : (range (1 + next.queryDepth + 1)).filter (B + 1 < ·) =
            ((range (next.queryDepth + 1)).filter (B < ·)).image (· + 1) := by
          ext k
          simp only [mem_filter, mem_range, mem_image]
          refine ⟨fun ⟨hk, hpos⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
          rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; omega
        rw [hfilt, sum_image fun _ _ _ _ h ↦ by omega]
        rfl
      rw [htail]
      dsimp only [fallbackTree]
      rw [expectedCost_call, expectedCost_call]
      linarith [expectedCost_fallbackTree_le E t₀ B next
        (((E idx).amplified anc).posSemidef_apply hρ)]

end AdditivityAndFallback

end QuantumTree

/-! ### Part 2: Finite-Horizon Quantum Stopping Combs (`StopComb`) and `treeToComb` -/

/-- Bilinear real trace pairing `Re(∑_{p₁, p₂} G p₁ p₂ · A p₁ p₂)` between environment history
matrix `G` and algorithm comb operator `A`. -/
@[expose] def pairMat {P : Type*} [Fintype P] (G A : Matrix P P ℂ) : ℝ :=
  (∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ * A p₁ p₂).re

theorem pairMat_eq_re_sum {P : Type*} [Fintype P] (G A : Matrix P P ℂ) :
    pairMat G A = (∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ * A p₁ p₂).re := rfl

@[simp] theorem pairMat_zero_left {P : Type*} [Fintype P] (A : Matrix P P ℂ) :
    pairMat 0 A = 0 := by simp [pairMat]

theorem pairMat_eq_trace_mul_transpose {P : Type*} [Fintype P]
    (G A : Matrix P P ℂ) : pairMat G A = (G * Aᵀ).trace.re := by
  unfold pairMat; simp [Matrix.trace, Matrix.mul_apply]

@[simp] theorem pairMat_zero {P : Type*} [Fintype P] (G : Matrix P P ℂ) :
    pairMat G 0 = 0 := by simp [pairMat]

theorem pairMat_add {P : Type*} [Fintype P] (G A B : Matrix P P ℂ) :
    pairMat G (A + B) = pairMat G A + pairMat G B := by
  simp only [pairMat, Matrix.add_apply, mul_add, sum_add_distrib, Complex.add_re]

theorem continuous_pairMat_right {P : Type*} [Fintype P] (G : Matrix P P ℂ) :
    Continuous fun A : Matrix P P ℂ ↦ pairMat G A :=
  Complex.continuous_re.comp <| continuous_finsetSum _ fun p₁ _ ↦
    continuous_finsetSum _ fun p₂ _ ↦
      continuous_const.mul ((continuous_apply p₂).comp (continuous_apply p₁))

/-- One-step Choi-history evolution `G' ((p₁, x₁), y₁) ((p₂, x₂), y₂) = G p₁ p₂ · Φ(|x₁⟩⟨x₂|) y₁ y₂`
under CPTP oracle `Φ`. -/
@[expose] def nextHist {P QIn QOut : Type*} [Fintype QIn] [Fintype QOut] [DecidableEq QIn]
    (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ) :
    Matrix ((P × QIn) × QOut) ((P × QIn) × QOut) ℂ :=
  Matrix.of fun q₁ q₂ ↦ G q₁.1.1 q₂.1.1 * (Φ.apply (Matrix.single q₁.1.2 q₂.1.2 1)) q₁.2 q₂.2

theorem nextHist_apply {P QIn QOut : Type*} [Fintype QIn] [Fintype QOut] [DecidableEq QIn]
    (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ) (q₁ q₂ : (P × QIn) × QOut) :
    nextHist Φ G q₁ q₂ =
      G q₁.1.1 q₂.1.1 * (Φ.apply (Matrix.single q₁.1.2 q₂.1.2 1)) q₁.2 q₂.2 := rfl

/-- `nextHist Φ` preserves positive semidefiniteness. -/
theorem posSemidef_nextHist {P QIn QOut : Type*}
    [Finite P] [Fintype QIn] [Fintype QOut] [DecidableEq QIn]
    (Φ : QuantumChannel QIn QOut) {G : Matrix P P ℂ} (hG : G.PosSemidef) :
    (nextHist Φ G).PosSemidef := by
  let _ := Fintype.ofFinite P
  classical
  obtain ⟨S, hSh, hS2⟩ := exists_conjTranspose_mul_self_of_posSemidef hG
  have hS2' : Sᴴ * S = G := by rw [hSh, hS2]
  let v : P → Fin Φ.rank → ((P × QIn) × QOut) → ℂ :=
    fun q r py ↦ star (S q py.1.1) * Φ.kraus r py.2 py.1.2
  have heq : nextHist Φ G =
      ∑ q : P, ∑ r : Fin Φ.rank, vecMulVec (v q r) (star (v q r)) := by
    ext ⟨⟨p₁, x₁⟩, y₁⟩ ⟨⟨p₂, x₂⟩, y₂⟩
    have hG_eq : G p₁ p₂ = ∑ q : P, star (S q p₁) * S q p₂ := by
      simpa [Matrix.mul_apply] using (congrFun (congrFun hS2' p₁) p₂).symm
    have hΦ_eq : (Φ.apply (Matrix.single x₁ x₂ 1)) y₁ y₂ =
        ∑ r : Fin Φ.rank, Φ.kraus r y₁ x₁ * star (Φ.kraus r y₂ x₂) := by
      simp only [QuantumChannel.apply_eq_cpApply, QuantumCPMap.apply_eq_sum, Matrix.sum_apply,
        Matrix.mul_apply, conjTranspose_apply]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [sum_eq_single x₂ (fun x' _ hx ↦ by simp [Ne.symm hx]) (by simp),
        sum_eq_single x₁ (fun x' _ hx ↦ by simp [Ne.symm hx]) (by simp)]
      simp
    simp only [nextHist, Matrix.of_apply, hG_eq, hΦ_eq, sum_mul, mul_sum, Matrix.sum_apply,
      vecMulVec_apply, Pi.star_apply, v, star_mul', star_star]
    rw [sum_comm]
    exact sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ by ring
  rw [heq]
  exact posSemidef_sum _ fun q _ ↦ posSemidef_sum _ fun r _ ↦ posSemidef_vecMulVec_self_star _

/-- Finite-horizon adaptive quantum stopping comb with `rem` remaining query slots, classical output
buckets `Fin mOut`, and accumulated Choi history `P : Type (max v v')`. -/
inductive StopComb (QIn : Type v) (QOut : Type v') (mOut : ℕ) :
    ℕ → Type (max v v') → Type (max v v' + 1) where
  | zero {P : Type (max v v')} (haltNow : Fin mOut → Matrix P P ℂ) : StopComb QIn QOut mOut 0 P
  | succ {rem : ℕ} {P : Type (max v v')}
      (haltNow : Fin mOut → Matrix P P ℂ)
      (go : Matrix P P ℂ)
      (prep : Matrix (P × QIn) (P × QIn) ℂ)
      (child : StopComb QIn QOut mOut rem ((P × QIn) × QOut)) :
      StopComb QIn QOut mOut (rem + 1) P

namespace StopComb

/-- Zero stopping comb (`0` everywhere). -/
@[expose] def zeroComb {QIn : Type v} {QOut : Type v'} {mOut : ℕ} :
    ∀ (rem : ℕ) (P : Type (max v v')), StopComb QIn QOut mOut rem P
  | 0, _ => .zero fun _ ↦ 0
  | rem + 1, P => .succ (fun _ ↦ 0) 0 0
      (zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem ((P × QIn) × QOut))

/-- Pointwise addition of two stopping combs. -/
@[expose] def add {QIn : Type v} {QOut : Type v'} {mOut : ℕ} :
    ∀ {rem : ℕ} {P : Type (max v v')}, StopComb QIn QOut mOut rem P →
      StopComb QIn QOut mOut rem P → StopComb QIn QOut mOut rem P
  | 0, _, .zero h₁, .zero h₂ => .zero fun b ↦ h₁ b + h₂ b
  | _ + 1, _, .succ h₁ g₁ p₁ c₁, .succ h₂ g₂ p₂ c₂ =>
      .succ (fun b ↦ h₁ b + h₂ b) (g₁ + g₂) (p₁ + p₂) (c₁.add c₂)

/-- Finite sum of stopping combs. -/
@[expose] def sumFin {QIn : Type v} {QOut : Type v'} {mOut : ℕ} {rem : ℕ}
    {P : Type (max v v')} :
    ∀ (m : ℕ), (Fin m → StopComb QIn QOut mOut rem P) → StopComb QIn QOut mOut rem P
  | 0, _ => zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem P
  | m + 1, f => (f 0).add (sumFin m fun i ↦ f i.succ)

/-- Quantum comb causal and positive-semidefiniteness constraints relative to slot-input `M`. -/
@[expose] def IsValid {QIn : Type v} {QOut : Type v'} [Fintype QIn] [Fintype QOut]
    [DecidableEq QOut] {mOut : ℕ} :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P],
      StopComb QIn QOut mOut rem P → Matrix P P ℂ → Prop
  | 0, _, _, .zero haltNow, M =>
      (∀ b, (haltNow b).PosSemidef) ∧ ∑ b : Fin mOut, haltNow b = M
  | _ + 1, _, _, .succ haltNow go prep child, M =>
      (∀ b, (haltNow b).PosSemidef) ∧ go.PosSemidef ∧ prep.PosSemidef ∧
        go + ∑ b : Fin mOut, haltNow b = M ∧
        Cslib.Quantum.partialTraceRight prep = go ∧
        child.IsValid (prep ⊗ₖ (1 : Matrix QOut QOut ℂ))

theorem isValid_zero_iff {QIn : Type v} {QOut : Type v'} [Fintype QIn] [Fintype QOut]
    [DecidableEq QOut] {mOut : ℕ} {P : Type (max v v')} [Fintype P]
    (haltNow : Fin mOut → Matrix P P ℂ) (M : Matrix P P ℂ) :
    (StopComb.zero (QIn := QIn) (QOut := QOut) haltNow).IsValid M ↔
      (∀ b, (haltNow b).PosSemidef) ∧ ∑ b : Fin mOut, haltNow b = M := Iff.rfl

theorem isValid_succ_iff {QIn : Type v} {QOut : Type v'} [Fintype QIn] [Fintype QOut]
    [DecidableEq QOut] {mOut rem : ℕ} {P : Type (max v v')} [Fintype P]
    (haltNow : Fin mOut → Matrix P P ℂ) (go : Matrix P P ℂ)
    (prep : Matrix (P × QIn) (P × QIn) ℂ)
    (child : StopComb QIn QOut mOut rem ((P × QIn) × QOut)) (M : Matrix P P ℂ) :
    (StopComb.succ haltNow go prep child).IsValid M ↔
      (∀ b, (haltNow b).PosSemidef) ∧ go.PosSemidef ∧ prep.PosSemidef ∧
        go + ∑ b : Fin mOut, haltNow b = M ∧
        Cslib.Quantum.partialTraceRight prep = go ∧
        child.IsValid (prep ⊗ₖ (1 : Matrix QOut QOut ℂ)) := Iff.rfl

/-- Expected query cost evaluated on a `StopComb` against channel `Φ` and history `G`. -/
@[expose] noncomputable def combCost {QIn : Type v} {QOut : Type v'} [Fintype QIn]
    [DecidableEq QIn] [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P], StopComb QIn QOut mOut rem P → Matrix P P ℂ → ℝ
  | 0, _, _, .zero _, _ => 0
  | _ + 1, _, _, .succ _ go _ child, G =>
      pairMat G go + child.combCost Φ (nextHist Φ G)

@[simp] theorem combCost_zero {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) {P : Type (max v v')} [Fintype P]
    (haltNow : Fin mOut → Matrix P P ℂ) (G : Matrix P P ℂ) :
    (StopComb.zero (QIn := QIn) (QOut := QOut) haltNow).combCost Φ G = 0 := rfl

@[simp] theorem combCost_succ {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut rem : ℕ} (Φ : QuantumChannel QIn QOut) {P : Type (max v v')} [Fintype P]
    (haltNow : Fin mOut → Matrix P P ℂ) (go : Matrix P P ℂ)
    (prep : Matrix (P × QIn) (P × QIn) ℂ)
    (child : StopComb QIn QOut mOut rem ((P × QIn) × QOut)) (G : Matrix P P ℂ) :
    (StopComb.succ haltNow go prep child).combCost Φ G =
      pairMat G go + child.combCost Φ (nextHist Φ G) := rfl

/-- Error probability evaluated on a `StopComb` against channel `Φ`, bad-bucket predicate `bad`,
and history `G`. -/
@[expose] noncomputable def combErr {QIn : Type v} {QOut : Type v'} [Fintype QIn]
    [DecidableEq QIn] [Fintype QOut] {mOut : ℕ}
    (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P], StopComb QIn QOut mOut rem P → Matrix P P ℂ → ℝ
  | 0, _, _, .zero haltNow, G =>
      ∑ b : Fin mOut, if bad b then pairMat G (haltNow b) else 0
  | _ + 1, _, _, .succ haltNow _ _ child, G =>
      (∑ b : Fin mOut, if bad b then pairMat G (haltNow b) else 0) +
        child.combErr Φ bad (nextHist Φ G)

@[simp] theorem combErr_zero {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool)
    {P : Type (max v v')} [Fintype P] (haltNow : Fin mOut → Matrix P P ℂ) (G : Matrix P P ℂ) :
    (StopComb.zero (QIn := QIn) (QOut := QOut) haltNow).combErr Φ bad G =
      ∑ b : Fin mOut, if bad b then pairMat G (haltNow b) else 0 := rfl

@[simp] theorem combErr_succ {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut rem : ℕ} (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool)
    {P : Type (max v v')} [Fintype P] (haltNow : Fin mOut → Matrix P P ℂ) (go : Matrix P P ℂ)
    (prep : Matrix (P × QIn) (P × QIn) ℂ)
    (child : StopComb QIn QOut mOut rem ((P × QIn) × QOut)) (G : Matrix P P ℂ) :
    (StopComb.succ haltNow go prep child).combErr Φ bad G =
      (∑ b : Fin mOut, if bad b then pairMat G (haltNow b) else 0) +
        child.combErr Φ bad (nextHist Φ G) := rfl

private theorem partialTraceRight_add_eq {α β : Type*} [Fintype β]
    (A B : Matrix (α × β) (α × β) ℂ) :
    Cslib.Quantum.partialTraceRight (A + B) =
      Cslib.Quantum.partialTraceRight A + Cslib.Quantum.partialTraceRight B := by
  ext i j; simp [Cslib.Quantum.partialTraceRight_apply, sum_add_distrib]

private theorem add_kronecker_one {α β : Type*} [DecidableEq β]
    (A B : Matrix α α ℂ) :
    (A + B) ⊗ₖ (1 : Matrix β β ℂ) = A ⊗ₖ 1 + B ⊗ₖ 1 := by
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩; simp [add_mul]

private theorem zero_kronecker_one {α β : Type*} [DecidableEq β] :
    (0 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ) = 0 := by
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩; simp

theorem isValid_zeroComb {QIn : Type v} {QOut : Type v'} [Fintype QIn] [Fintype QOut]
    [DecidableEq QOut] {mOut : ℕ} :
    ∀ (rem : ℕ) (P : Type (max v v')) [Fintype P],
      (zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem P).IsValid 0
  | 0, _, _ => ⟨fun _ ↦ Matrix.PosSemidef.zero, by simp⟩
  | rem + 1, P, _ =>
      ⟨fun _ ↦ Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero,
        by simp, by ext; simp [Cslib.Quantum.partialTraceRight_apply],
        by rw [zero_kronecker_one]; exact
          isValid_zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem ((P × QIn) × QOut)⟩

theorem isValid_add {QIn : Type v} {QOut : Type v'} [Fintype QIn] [Fintype QOut]
    [DecidableEq QOut] {mOut : ℕ} :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P]
      {c₁ c₂ : StopComb QIn QOut mOut rem P} {M₁ M₂ : Matrix P P ℂ},
      c₁.IsValid M₁ → c₂.IsValid M₂ → (c₁.add c₂).IsValid (M₁ + M₂)
  | 0, _, _, .zero _, .zero _, _, _, hv1, hv2 => by
      obtain ⟨h1, hs1⟩ := hv1
      obtain ⟨h2, hs2⟩ := hv2
      exact ⟨fun b ↦ (h1 b).add (h2 b), by rw [sum_add_distrib, hs1, hs2]⟩
  | _ + 1, _, _, .succ _ _ _ c₁, .succ _ _ _ c₂, _, _, hv1, hv2 => by
      obtain ⟨hh1, hg1, hp1, hm1, hpt1, hc1⟩ := hv1
      obtain ⟨hh2, hg2, hp2, hm2, hpt2, hc2⟩ := hv2
      exact ⟨fun b ↦ (hh1 b).add (hh2 b), hg1.add hg2, hp1.add hp2,
        by rw [sum_add_distrib, ← hm1, ← hm2]; abel,
        by rw [partialTraceRight_add_eq, hpt1, hpt2],
        by rw [add_kronecker_one]; exact isValid_add hc1 hc2⟩

theorem isValid_sumFin {QIn : Type v} {QOut : Type v'} [Fintype QIn] [Fintype QOut]
    [DecidableEq QOut] {mOut : ℕ} {rem : ℕ} {P : Type (max v v')} [Fintype P] :
    ∀ (m : ℕ) (cs : Fin m → StopComb QIn QOut mOut rem P) (Ms : Fin m → Matrix P P ℂ),
      (∀ a, (cs a).IsValid (Ms a)) → (sumFin m cs).IsValid (∑ a, Ms a)
  | 0, _, _, _ => by
      simpa [sumFin] using isValid_zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem P
  | m + 1, cs, Ms, h => by
      rw [Fin.sum_univ_succ]
      exact isValid_add (h 0) (isValid_sumFin m _ _ fun i ↦ h i.succ)

theorem combCost_zeroComb {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) :
    ∀ (rem : ℕ) (P : Type (max v v')) [Fintype P] (G : Matrix P P ℂ),
      (zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem P).combCost Φ G = 0
  | 0, _, _, _ => rfl
  | rem + 1, P, _, G => by
      simp [zeroComb, combCost_zeroComb (mOut := mOut) Φ rem ((P × QIn) × QOut)]

theorem combCost_add {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P]
      (c₁ c₂ : StopComb QIn QOut mOut rem P) (G : Matrix P P ℂ),
      (c₁.add c₂).combCost Φ G = c₁.combCost Φ G + c₂.combCost Φ G
  | 0, _, _, .zero _, .zero _, _ => by simp [add, combCost]
  | _ + 1, _, _, .succ _ _ _ c₁, .succ _ _ _ c₂, G => by
      simp only [add, combCost, pairMat_add, combCost_add Φ c₁ c₂]
      ring

theorem combCost_sumFin {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) {rem : ℕ}
    {P : Type (max v v')} [Fintype P] :
    ∀ (m : ℕ) (cs : Fin m → StopComb QIn QOut mOut rem P) (G : Matrix P P ℂ),
      (sumFin m cs).combCost Φ G = ∑ a : Fin m, (cs a).combCost Φ G
  | 0, _, G => by simp [sumFin, combCost_zeroComb]
  | m + 1, cs, G => by
      rw [Fin.sum_univ_succ, sumFin, combCost_add, combCost_sumFin Φ m]

theorem combErr_zeroComb {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) :
    ∀ (rem : ℕ) (P : Type (max v v')) [Fintype P] (G : Matrix P P ℂ),
      (zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem P).combErr Φ bad G = 0
  | 0, _, _, _ => by simp [zeroComb]
  | rem + 1, P, _, G => by
      simp [zeroComb, combErr_zeroComb Φ bad rem ((P × QIn) × QOut)]

theorem combErr_add {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P]
      (c₁ c₂ : StopComb QIn QOut mOut rem P) (G : Matrix P P ℂ),
      (c₁.add c₂).combErr Φ bad G = c₁.combErr Φ bad G + c₂.combErr Φ bad G
  | 0, _, _, .zero h₁, .zero h₂, G => by
      simp only [add, combErr, pairMat_add, ← sum_add_distrib]
      exact sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  | _ + 1, _, _, .succ h₁ _ _ c₁, .succ h₂ _ _ c₂, G => by
      simp only [add, combErr, pairMat_add, combErr_add Φ bad c₁ c₂]
      have hs : (∑ b : Fin mOut, if bad b then pairMat G (h₁ b) + pairMat G (h₂ b) else 0) =
          (∑ b : Fin mOut, if bad b then pairMat G (h₁ b) else 0) +
            ∑ b : Fin mOut, if bad b then pairMat G (h₂ b) else 0 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      rw [hs]; ring

theorem combErr_sumFin {QIn : Type v} {QOut : Type v'} [Fintype QIn] [DecidableEq QIn]
    [Fintype QOut] {mOut : ℕ} (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool)
    {rem : ℕ} {P : Type (max v v')} [Fintype P] :
    ∀ (m : ℕ) (cs : Fin m → StopComb QIn QOut mOut rem P) (G : Matrix P P ℂ),
      (sumFin m cs).combErr Φ bad G = ∑ a : Fin m, (cs a).combErr Φ bad G
  | 0, _, G => by simp [sumFin, combErr_zeroComb]
  | m + 1, cs, G => by
      rw [Fin.sum_univ_succ, sumFin, combErr_add, combErr_sumFin Φ bad m]

end StopComb

/-! ### `treeToComb`: Converting any bounded-depth `QuantumTree` into a `StopComb` -/

/-- Contract Choi-history-ancilla matrix `Ω` against environment history `G`. -/
@[expose] def stateOf {P : Type*} [Fintype P] {anc : ℕ}
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) (G : Matrix P P ℂ) :
    Matrix (Fin anc) (Fin anc) ℂ :=
  Matrix.of fun i₁ i₂ ↦ ∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ * Ω (p₁, i₁) (p₂, i₂)

theorem stateOf_apply {P : Type*} [Fintype P] {anc : ℕ}
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) (G : Matrix P P ℂ) (i₁ i₂ : Fin anc) :
    stateOf Ω G i₁ i₂ = ∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ * Ω (p₁, i₁) (p₂, i₂) := rfl

private theorem posSemidef_stateOf {P : Type*} [Fintype P] {anc : ℕ}
    {Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ} (hΩ : Ω.PosSemidef)
    {G : Matrix P P ℂ} (hG : G.PosSemidef) :
    (stateOf Ω G).PosSemidef := by
  classical
  obtain ⟨S, hSh, hS2⟩ := exists_conjTranspose_mul_self_of_posSemidef hG
  obtain ⟨R, hRh, hR2⟩ := exists_conjTranspose_mul_self_of_posSemidef hΩ
  have hS2' : Sᴴ * S = G := by rw [hSh, hS2]
  have hR2' : Rᴴ * R = Ω := by rw [hRh, hR2]
  let W : Matrix (P × (P × Fin anc)) (Fin anc) ℂ :=
    Matrix.of fun qr i ↦ ∑ p : P, S qr.1 p * R qr.2 (p, i)
  have heq : stateOf Ω G = Wᴴ * W := by
    ext i₁ i₂
    have hG_eq : ∀ p₁ p₂, G p₁ p₂ = ∑ q : P, star (S q p₁) * S q p₂ := fun p₁ p₂ ↦ by
      simpa [Matrix.mul_apply] using (congrFun (congrFun hS2' p₁) p₂).symm
    have hΩ_eq : ∀ p₁ p₂, Ω (p₁, i₁) (p₂, i₂) =
        ∑ r : P × Fin anc, star (R r (p₁, i₁)) * R r (p₂, i₂) := fun p₁ p₂ ↦ by
      simpa [Matrix.mul_apply] using (congrFun (congrFun hR2' (p₁, i₁)) (p₂, i₂)).symm
    have hlhs : stateOf Ω G i₁ i₂ =
        ∑ p₁ : P, ∑ p₂ : P, ∑ q : P, ∑ r : P × Fin anc,
          (star (S q p₁) * S q p₂) * (star (R r (p₁, i₁)) * R r (p₂, i₂)) := by
      simp only [stateOf, Matrix.of_apply, hG_eq, hΩ_eq, sum_mul, mul_sum]
    have hrhs : (Wᴴ * W) i₁ i₂ =
        ∑ q : P, ∑ r : P × Fin anc, ∑ p₁ : P, ∑ p₂ : P,
          (star (S q p₁) * star (R r (p₁, i₁))) * (S q p₂ * R r (p₂, i₂)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
      simp only [conjTranspose_apply, W, Matrix.of_apply, star_sum, star_mul', sum_mul, mul_sum]
      rw [sum_comm]
    rw [hlhs, hrhs]
    conv_lhs => arg 2; ext p₁; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    conv_lhs => arg 2; ext p₁; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun p₂ _ ↦ by ring
  rw [heq]
  exact posSemidef_conjTranspose_mul_self W

private theorem trace_re_stateOf {P : Type*} [Fintype P] {anc : ℕ}
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) (G : Matrix P P ℂ) :
    (stateOf Ω G).trace.re = pairMat G (Cslib.Quantum.partialTraceRight Ω) := by
  unfold pairMat
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, stateOf, Matrix.of_apply,
    Cslib.Quantum.partialTraceRight_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p₁ _ ↦ sum_comm

private theorem stateOf_amplifyLeft {P : Type*} [Fintype P] [DecidableEq P] {anc anc' : ℕ}
    (Φ : QuantumCPMap (Fin anc) (Fin anc'))
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) (G : Matrix P P ℂ) :
    stateOf ((Φ.amplifyLeft P).apply Ω) G = Φ.apply (stateOf Ω G) := by
  ext j₁ j₂
  simp only [stateOf, Matrix.of_apply, QuantumCPMap.apply_eq_sum, QuantumCPMap.rank_amplifyLeft,
    QuantumCPMap.kraus_amplifyLeft, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, star_mul', apply_ite star, star_one,
    star_zero]
  have h1 : ∀ (p₁ p₂ : P) (r : Fin Φ.rank),
      (∑ p' : P, ∑ i₂ : Fin anc,
        (∑ p'' : P, ∑ i₁ : Fin anc,
          (if p₁ = p'' then 1 else 0) * Φ.kraus r j₁ i₁ * Ω (p'', i₁) (p', i₂)) *
        ((if p₂ = p' then 1 else 0) * star (Φ.kraus r j₂ i₂))) =
      ∑ i₂ : Fin anc, (∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
        star (Φ.kraus r j₂ i₂) := fun p₁ p₂ r ↦ by
    rw [sum_eq_single p₂]
    · simp only [↓reduceIte, one_mul]
      refine sum_congr rfl fun i₂ _ ↦ ?_
      congr 1
      rw [sum_eq_single p₁ (fun p'' _ hp ↦ by simp [Ne.symm hp]) (by simp)]
      simp
    · intro p' _ hp; simp [Ne.symm hp]
    · simp
  have h2 : (∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ *
      ∑ r : Fin Φ.rank,
        ∑ p' : P, ∑ i₂ : Fin anc,
          (∑ p'' : P, ∑ i₁ : Fin anc,
            (if p₁ = p'' then 1 else 0) * Φ.kraus r j₁ i₁ * Ω (p'', i₁) (p', i₂)) *
          ((if p₂ = p' then 1 else 0) * star (Φ.kraus r j₂ i₂))) =
      ∑ p₁ : P, ∑ p₂ : P, ∑ r : Fin Φ.rank,
        G p₁ p₂ * (∑ i₂ : Fin anc, (∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
          star (Φ.kraus r j₂ i₂)) :=
    sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun p₂ _ ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun r _ ↦ by rw [h1]
  refine h2.trans ?_
  calc ∑ p₁ : P, ∑ p₂ : P, ∑ r : Fin Φ.rank,
        G p₁ p₂ * (∑ i₂ : Fin anc, (∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
          star (Φ.kraus r j₂ i₂))
      = ∑ p₁ : P, ∑ r : Fin Φ.rank, ∑ p₂ : P,
          G p₁ p₂ * (∑ i₂ : Fin anc, (∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
            star (Φ.kraus r j₂ i₂)) :=
        sum_congr rfl fun p₁ _ ↦ sum_comm
    _ = ∑ r : Fin Φ.rank, ∑ p₁ : P, ∑ p₂ : P,
          G p₁ p₂ * (∑ i₂ : Fin anc, (∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
            star (Φ.kraus r j₂ i₂)) := sum_comm
    _ = ∑ r : Fin Φ.rank, ∑ i₂ : Fin anc,
          (∑ i₁ : Fin anc,
            Φ.kraus r j₁ i₁ * ∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ * Ω (p₁, i₁) (p₂, i₂)) *
            star (Φ.kraus r j₂ i₂) := by
        refine sum_congr rfl fun r _ ↦ ?_
        calc ∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ *
              (∑ i₂ : Fin anc, (∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
                star (Φ.kraus r j₂ i₂))
            = ∑ p₁ : P, ∑ i₂ : Fin anc, ∑ p₂ : P,
                G p₁ p₂ * ((∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
                  star (Φ.kraus r j₂ i₂)) := by
              refine sum_congr rfl fun p₁ _ ↦ ?_
              simp_rw [mul_sum]
              exact sum_comm
          _ = ∑ i₂ : Fin anc, ∑ p₁ : P, ∑ p₂ : P,
                G p₁ p₂ * ((∑ i₁ : Fin anc, Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂)) *
                  star (Φ.kraus r j₂ i₂)) := sum_comm
          _ = ∑ i₂ : Fin anc,
                (∑ i₁ : Fin anc,
                  Φ.kraus r j₁ i₁ * ∑ p₁ : P, ∑ p₂ : P, G p₁ p₂ * Ω (p₁, i₁) (p₂, i₂)) *
                  star (Φ.kraus r j₂ i₂) := by
              refine sum_congr rfl fun i₂ _ ↦ ?_
              simp_rw [sum_mul, mul_sum, sum_mul]
              calc ∑ p₁ : P, ∑ p₂ : P, ∑ i₁ : Fin anc,
                    G p₁ p₂ * (Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂) * star (Φ.kraus r j₂ i₂))
                  = ∑ p₁ : P, ∑ i₁ : Fin anc, ∑ p₂ : P,
                      G p₁ p₂ *
                        (Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂) * star (Φ.kraus r j₂ i₂)) :=
                    sum_congr rfl fun p₁ _ ↦ sum_comm
                _ = ∑ i₁ : Fin anc, ∑ p₁ : P, ∑ p₂ : P,
                      G p₁ p₂ *
                        (Φ.kraus r j₁ i₁ * Ω (p₁, i₁) (p₂, i₂) * star (Φ.kraus r j₂ i₂)) :=
                    sum_comm
                _ = ∑ i₁ : Fin anc, ∑ p₁ : P, ∑ p₂ : P,
                      Φ.kraus r j₁ i₁ * (G p₁ p₂ * Ω (p₁, i₁) (p₂, i₂)) *
                        star (Φ.kraus r j₂ i₂) :=
                    sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun p₁ _ ↦
                      sum_congr rfl fun p₂ _ ↦ by ring

theorem reindex_refl_eq {α β : Type*} (M : Matrix α β ℂ) :
    Matrix.reindex (Equiv.refl α) (Equiv.refl β) M = M := by
  ext; simp

private theorem pairMat_partialTraceRight_amplifyLeft {P HOut : Type*}
    [Fintype P] [DecidableEq P] [Fintype HOut] {anc : ℕ}
    (Φ : QuantumCPMap (Fin anc) HOut)
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) (G : Matrix P P ℂ) :
    pairMat G (Cslib.Quantum.partialTraceRight ((Φ.amplifyLeft P).apply Ω)) =
      (Φ.apply (stateOf Ω G)).trace.re := by
  let eH := Fintype.equivFin HOut
  let Ψ : QuantumCPMap (Fin anc) (Fin (Fintype.card HOut)) := Φ.reindex (Equiv.refl _) eH
  have h1 : Cslib.Quantum.partialTraceRight ((Ψ.amplifyLeft P).apply Ω) =
      Cslib.Quantum.partialTraceRight ((Φ.amplifyLeft P).apply Ω) := by
    have hre : (Ψ.amplifyLeft P).apply Ω =
        Matrix.reindex (Equiv.prodCongr (Equiv.refl P) eH) (Equiv.prodCongr (Equiv.refl P) eH)
          ((Φ.amplifyLeft P).apply Ω) := by
      ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
      rw [QuantumCPMap.apply_eq_sum, QuantumCPMap.apply_eq_sum]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Matrix.sum_apply]
      refine sum_congr rfl fun r _ ↦ ?_
      have hk : ∀ (r' : Fin Φ.rank), (Ψ.amplifyLeft P).kraus r' =
          Matrix.reindex (Equiv.prodCongr (Equiv.refl P) eH) (Equiv.refl _)
            ((Φ.amplifyLeft P).kraus r') := fun r' ↦ by
        rw [QuantumCPMap.kraus_amplifyLeft P Ψ r', QuantumCPMap.kraus_amplifyLeft P Φ r']
        dsimp only [Ψ]
        rw [QuantumCPMap.kraus_reindex]
        ext ⟨q₁, k₁⟩ ⟨q₂, i₂⟩
        simp [kroneckerMap_apply]
      rw [hk r]
      simp [Matrix.mul_apply, conjTranspose_apply]
    rw [hre]
    ext p₁ p₂
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply]
    exact Equiv.sum_comp eH.symm fun h ↦ ((Φ.amplifyLeft P).apply Ω) (p₁, h) (p₂, h)
  have h2 : (Ψ.apply (stateOf Ω G)).trace = (Φ.apply (stateOf Ω G)).trace := by
    dsimp only [Ψ]
    rw [QuantumCPMap.apply_reindex, Equiv.refl_symm, reindex_refl_eq, trace_reindex_eq]
  rw [← h1, ← trace_re_stateOf, stateOf_amplifyLeft, h2]

private def bellVec (QOut : Type*) [DecidableEq QOut] : QOut × QOut → ℂ :=
  fun q ↦ if q.1 = q.2 then 1 else 0

private def bellMat (QOut : Type*) [DecidableEq QOut] : Matrix (QOut × QOut) (QOut × QOut) ℂ :=
  vecMulVec (bellVec QOut) (star (bellVec QOut))

private theorem posSemidef_bellMat (QOut : Type*) [DecidableEq QOut] :
    (bellMat QOut).PosSemidef :=
  posSemidef_vecMulVec_self_star _

private theorem partialTraceRight_bellMat (QOut : Type*) [Fintype QOut] [DecidableEq QOut] :
    Cslib.Quantum.partialTraceRight (bellMat QOut) = (1 : Matrix QOut QOut ℂ) := by
  ext y₁ y₂
  simp only [Cslib.Quantum.partialTraceRight_apply, bellMat, vecMulVec_apply, Pi.star_apply,
    bellVec, apply_ite star, star_one, star_zero, Matrix.one_apply]
  by_cases h : y₁ = y₂
  · subst h
    rw [sum_eq_single y₁ (fun y' _ hy ↦ by simp [Ne.symm hy]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun y' _ ↦ ?_
    by_cases h1 : y₁ = y'
    · subst h1; simp [Ne.symm h]
    · simp [h1]

private noncomputable def ePrepEquiv (P QIn : Type*) [Fintype QIn] (anc : ℕ) :
    P × Fin (anc * Fintype.card QIn) ≃ (P × QIn) × Fin anc where
  toFun q :=
    let ax := QuantumChannel.ancProdEquiv anc QIn q.2
    ((q.1, ax.2), ax.1)
  invFun r := (r.1.1, (QuantumChannel.ancProdEquiv anc QIn).symm (r.2, r.1.2))
  left_inv q := by rcases q with ⟨p, j⟩; simp
  right_inv r := by rcases r with ⟨⟨p, x⟩, a⟩; simp

private noncomputable def eNextEquiv (P QIn QOut : Type*) [Fintype QOut] (anc : ℕ) :
    ((P × QIn) × Fin anc) × (QOut × QOut) ≃
      ((P × QIn) × QOut) × Fin (anc * Fintype.card QOut) where
  toFun q := (((q.1.1, q.2.1)), (QuantumChannel.ancProdEquiv anc QOut).symm (q.1.2, q.2.2))
  invFun r :=
    let ay := QuantumChannel.ancProdEquiv anc QOut r.2
    ((r.1.1, ay.1), (r.1.2, ay.2))
  left_inv q := by rcases q with ⟨⟨⟨p, x⟩, a⟩, ⟨y, y'⟩⟩; simp
  right_inv r := by rcases r with ⟨⟨⟨p, x⟩, y⟩, k⟩; simp

/-- Convert any `QuantumTree` of query depth `≤ rem` acting on Choi-history-ancilla state `Ω` into
an equivalent valid `StopComb`. -/
noncomputable def treeToComb {QIn : Type v} {QOut : Type v'} {HOut : Type*}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [DecidableEq QOut] [Fintype HOut] {mOut : ℕ} :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P] [DecidableEq P] {anc : ℕ}
      (t : QuantumTree Unit QIn QOut HOut (Fin mOut) anc),
      t.queryDepth ≤ rem →
      Matrix (P × Fin anc) (P × Fin anc) ℂ →
      StopComb QIn QOut mOut rem P
  | 0, P, _, _, _, .halt m op _ cout, _, Ω =>
      .zero fun b ↦ ∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
        Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)
  | rem + 1, P, _, _, _, .halt m op _ cout, _, Ω =>
      .succ
        (fun b ↦ ∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
          Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω))
        0 0 (StopComb.zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut) rem ((P × QIn) × QOut))
  | rem, P, _, _, _, .measure m _ op _ next, hrem, Ω =>
      StopComb.sumFin (QIn := QIn) (QOut := QOut) (mOut := mOut) m fun a ↦
        treeToComb (next a)
          ((le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)).trans hrem)
          (((op a).amplifyLeft P).apply Ω)
  | 0, _, _, _, _, .call _ _ _, hrem, _ =>
      absurd hrem (by simp [QuantumTree.queryDepth])
  | rem + 1, P, _, _, _, .call anc () next, hrem, Ω =>
      let Ω_prep := Matrix.reindex (ePrepEquiv P QIn anc) (ePrepEquiv P QIn anc) Ω
      let go := Cslib.Quantum.partialTraceRight Ω
      let prep := Cslib.Quantum.partialTraceRight Ω_prep
      let Ω_next := Matrix.reindex (eNextEquiv P QIn QOut anc) (eNextEquiv P QIn QOut anc)
        (Ω_prep ⊗ₖ bellMat QOut)
      .succ (fun _ ↦ 0) go prep
        (treeToComb next (by simp only [QuantumTree.queryDepth_call] at hrem; omega) Ω_next)

private theorem sum_amplifyLeft_partialTraceRight {P HOut : Type*}
    [Fintype P] [DecidableEq P] [Fintype HOut] {anc m : ℕ}
    (op : Fin m → QuantumCPMap (Fin anc) HOut) (hTP : IsTracePreservingFamily op)
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) :
    ∑ a : Fin m, Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω) =
      Cslib.Quantum.partialTraceRight Ω := by
  have hsum_tr : ∀ p₁ p₂ : P,
      ∑ a : Fin m, (Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)) p₁ p₂ =
        (Cslib.Quantum.partialTraceRight Ω) p₁ p₂ := fun p₁ p₂ ↦ by
    let blk : Matrix (Fin anc) (Fin anc) ℂ := Matrix.of fun i₁ i₂ ↦ Ω (p₁, i₁) (p₂, i₂)
    have heach : ∀ a : Fin m,
        (Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)) p₁ p₂ =
          ((op a).apply blk).trace := fun a ↦ by
      simp only [Cslib.Quantum.partialTraceRight_apply, QuantumCPMap.apply_eq_sum,
        QuantumCPMap.rank_amplifyLeft, QuantumCPMap.kraus_amplifyLeft, Matrix.sum_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        conjTranspose_apply, Matrix.trace, Matrix.diag_apply, blk, Matrix.of_apply]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun h _ ↦ ?_
      rw [sum_eq_single p₂]
      · simp only [↓reduceIte, one_mul]
        refine sum_congr rfl fun i₂ _ ↦ ?_
        congr 1
        rw [sum_eq_single p₁ (fun p'' _ hp ↦ by simp [Ne.symm hp]) (by simp)]
        simp
      · intro p' _ hp; simp [Ne.symm hp]
      · simp
    simp_rw [heach]
    rw [sum_trace_of_isTracePreservingFamily hTP blk]
    simp [Matrix.trace, Matrix.diag_apply, blk, Cslib.Quantum.partialTraceRight_apply]
  ext p₁ p₂
  rw [Matrix.sum_apply, hsum_tr]

private theorem halt_partition_sum {P HOut : Type*} [Fintype P] [DecidableEq P] [Fintype HOut]
    {mOut anc m : ℕ} (op : Fin m → QuantumCPMap (Fin anc) HOut)
    (hTP : IsTracePreservingFamily op) (cout : Fin m → Fin mOut)
    (Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ) :
    (∑ b : Fin mOut, ∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
      Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)) =
      Cslib.Quantum.partialTraceRight Ω := by
  rw [← Finset.sum_biUnion]
  · have hcov : univ.biUnion (fun b : Fin mOut ↦ univ.filter (fun a : Fin m ↦ cout a = b)) =
        univ := by ext a; simp
    rw [hcov]
    exact sum_amplifyLeft_partialTraceRight op hTP Ω
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

private theorem halt_combErr_eq {P QIn QOut HOut : Type*}
    [Fintype P] [DecidableEq P] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [Subsingleton HOut] [Nonempty HOut]
    {mOut anc m : ℕ} (op : Fin m → QuantumCPMap (Fin anc) HOut)
    (hTP : IsTracePreservingFamily op) (cout : Fin m → Fin mOut)
    {Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ} (hΩ : Ω.PosSemidef)
    (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool)
    {G : Matrix P P ℂ} (hG : G.PosSemidef) :
    (∑ b : Fin mOut, if bad b then
      pairMat G (∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
        Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)) else 0) =
      (QuantumTree.halt (Idx := Unit) (QIn := QIn) (QOut := QOut) m op hTP cout).errorProb
        (fun _ ↦ Φ) {q | bad q.2 = false} (stateOf Ω G) := by
  classical
  let σ₀ : DensityState HOut := DensityState.basis (Classical.arbitrary HOut)
  rw [QuantumTree.errorProb_halt_subsingleton _ _ σ₀ m op hTP cout (posSemidef_stateOf hΩ hG)]
  have h1 : ∀ b : Fin mOut,
      (if bad b then
        pairMat G (∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
          Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)) else 0) =
      ∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
        if bad (cout a) then ((op a).apply (stateOf Ω G)).trace.re else 0 := fun b ↦ by
    have hps : pairMat G (∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
        Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω)) =
        ∑ a ∈ univ.filter (fun a : Fin m ↦ cout a = b),
          ((op a).apply (stateOf Ω G)).trace.re := by
      induction (univ.filter (fun a : Fin m ↦ cout a = b)) using Finset.induction_on with
      | empty => simp [pairMat_zero]
      | insert a s ha ih =>
        rw [sum_insert ha, pairMat_add, pairMat_partialTraceRight_amplifyLeft, ih, sum_insert ha]
    by_cases hb : bad b = true
    · simp only [hb, ↓reduceIte, hps]
      exact sum_congr rfl fun a ha ↦ by simp [(mem_filter.mp ha).2, hb]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      symm
      exact sum_eq_zero fun a ha ↦ by simp [(mem_filter.mp ha).2, hb]
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · have hcov : univ.biUnion (fun b : Fin mOut ↦ univ.filter (fun a : Fin m ↦ cout a = b)) =
        univ := by ext a; simp
    rw [hcov]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hb : bad (cout a) = true <;> simp [hb]
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Exact validity, expected-cost, and error-probability specification of `treeToComb`. -/
theorem treeToComb_spec {QIn : Type v} {QOut : Type v'} {HOut : Type*}
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [DecidableEq QOut]
    [Fintype HOut] [Subsingleton HOut] [Nonempty HOut] {mOut : ℕ} :
    ∀ {rem : ℕ} {P : Type (max v v')} [Fintype P] [DecidableEq P] {anc : ℕ}
      (t : QuantumTree Unit QIn QOut HOut (Fin mOut) anc) (hrem : t.queryDepth ≤ rem)
      {Ω : Matrix (P × Fin anc) (P × Fin anc) ℂ} (_ : Ω.PosSemidef),
      (treeToComb t hrem Ω).IsValid (Cslib.Quantum.partialTraceRight Ω) ∧
      (∀ (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ),
        (treeToComb t hrem Ω).combCost Φ G =
          t.expectedCost (fun _ ↦ Φ) (stateOf Ω G)) ∧
      (∀ (Φ : QuantumChannel QIn QOut) (bad : Fin mOut → Bool) (G : Matrix P P ℂ),
        G.PosSemidef →
        (treeToComb t hrem Ω).combErr Φ bad G =
          t.errorProb (fun _ ↦ Φ) {q | bad q.2 = false} (stateOf Ω G))
  | 0, P, _, _, _, .halt m op hTP cout, _, Ω, hΩ =>
      ⟨⟨fun b ↦ posSemidef_sum _ fun a _ ↦ Cslib.Quantum.posSemidef_partialTraceRight
          (((op a).amplifyLeft P).posSemidef_apply hΩ),
        halt_partition_sum op hTP cout Ω⟩,
       fun _ _ ↦ rfl,
       fun Φ bad _ hG ↦ halt_combErr_eq op hTP cout hΩ Φ bad hG⟩
  | rem + 1, P, _, _, _, .halt m op hTP cout, _, Ω, hΩ =>
      ⟨⟨fun b ↦ posSemidef_sum _ fun a _ ↦ Cslib.Quantum.posSemidef_partialTraceRight
          (((op a).amplifyLeft P).posSemidef_apply hΩ),
        Matrix.PosSemidef.zero, Matrix.PosSemidef.zero,
        by rw [zero_add, halt_partition_sum op hTP cout Ω],
        by ext; simp [Cslib.Quantum.partialTraceRight_apply],
        by
          have h0 : (0 : Matrix (P × QIn) (P × QIn) ℂ) ⊗ₖ (1 : Matrix QOut QOut ℂ) = 0 := by
            ext ⟨_, _⟩ ⟨_, _⟩; simp
          rw [h0]
          exact StopComb.isValid_zeroComb (QIn := QIn) (QOut := QOut) (mOut := mOut)
            rem ((P × QIn) × QOut)⟩,
       fun Φ G ↦ by
         simp [treeToComb, pairMat_zero,
           StopComb.combCost_zeroComb (mOut := mOut) Φ rem ((P × QIn) × QOut)],
       fun Φ bad G hG ↦ by
         simp only [treeToComb, StopComb.combErr,
           StopComb.combErr_zeroComb Φ bad rem ((P × QIn) × QOut), add_zero]
         exact halt_combErr_eq op hTP cout hΩ Φ bad hG⟩
  | rem, P, _, _, _, .measure m _ op hTP next, hrem, Ω, hΩ => by
      have hsub := fun a : Fin m ↦ treeToComb_spec (next a)
        ((le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)).trans hrem)
        (((op a).amplifyLeft P).posSemidef_apply hΩ)
      refine ⟨?_, fun Φ G ↦ ?_, fun Φ bad G hG ↦ ?_⟩
      · rw [treeToComb]
        have hv := StopComb.isValid_sumFin (QIn := QIn) (QOut := QOut) (mOut := mOut) m
          (fun a ↦ treeToComb (next a)
            ((le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)).trans hrem)
            (((op a).amplifyLeft P).apply Ω))
          (fun a ↦ Cslib.Quantum.partialTraceRight (((op a).amplifyLeft P).apply Ω))
          (fun a ↦ (hsub a).1)
        rwa [sum_amplifyLeft_partialTraceRight op hTP Ω] at hv
      · simp only [treeToComb, StopComb.combCost_sumFin, QuantumTree.expectedCost_measure]
        exact sum_congr rfl fun a _ ↦
          ((hsub a).2.1 Φ G).trans (by rw [stateOf_amplifyLeft])
      · simp only [treeToComb, StopComb.combErr_sumFin, QuantumTree.errorProb_measure]
        exact sum_congr rfl fun a _ ↦
          ((hsub a).2.2 Φ bad G hG).trans (by rw [stateOf_amplifyLeft])
  | 0, _, _, _, _, .call _ _ _, hrem, _, _ =>
      absurd hrem (by simp)
  | rem + 1, P, _, _, _, .call anc () next, hrem, Ω, hΩ => by
      let Ω_prep := Matrix.reindex (ePrepEquiv P QIn anc) (ePrepEquiv P QIn anc) Ω
      let go := Cslib.Quantum.partialTraceRight Ω
      let prep := Cslib.Quantum.partialTraceRight Ω_prep
      let Ω_next := Matrix.reindex (eNextEquiv P QIn QOut anc) (eNextEquiv P QIn QOut anc)
        (Ω_prep ⊗ₖ bellMat QOut)
      have hΩ_prep : Ω_prep.PosSemidef := posSemidef_reindex _ hΩ
      have hΩ_next : Ω_next.PosSemidef :=
        posSemidef_reindex _ (posSemidef_kronecker hΩ_prep (posSemidef_bellMat QOut))
      have hrem' : next.queryDepth ≤ rem := by
        simp only [QuantumTree.queryDepth_call] at hrem; omega
      obtain ⟨hval_c, hcost_c, herr_c⟩ := treeToComb_spec next hrem' hΩ_next
      have hpt_prep : Cslib.Quantum.partialTraceRight prep = go := by
        ext p₁ p₂
        simp only [Cslib.Quantum.partialTraceRight_apply, prep, Ω_prep, Matrix.reindex_apply,
          Matrix.submatrix_apply, ePrepEquiv, Equiv.coe_fn_symm_mk, go]
        rw [sum_comm]
        exact (Fintype.sum_prod_type fun yx : Fin anc × QIn ↦
          Ω (p₁, (QuantumChannel.ancProdEquiv anc QIn).symm yx)
            (p₂, (QuantumChannel.ancProdEquiv anc QIn).symm yx)).symm.trans
          (Equiv.sum_comp (QuantumChannel.ancProdEquiv anc QIn).symm fun k ↦ Ω (p₁, k) (p₂, k))
      have hpt_next : Cslib.Quantum.partialTraceRight Ω_next =
          prep ⊗ₖ (1 : Matrix QOut QOut ℂ) := by
        ext ⟨⟨p₁, x₁⟩, y₁⟩ ⟨⟨p₂, x₂⟩, y₂⟩
        simp only [Cslib.Quantum.partialTraceRight_apply, Ω_next, Matrix.reindex_apply,
          Matrix.submatrix_apply, eNextEquiv, Equiv.coe_fn_symm_mk, kroneckerMap_apply]
        rw [← Equiv.sum_comp (QuantumChannel.ancProdEquiv anc QOut).symm]
        simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, ← sum_mul, ← mul_sum]
        have hb : ∑ y' : QOut, bellMat QOut (y₁, y') (y₂, y') =
            (1 : Matrix QOut QOut ℂ) y₁ y₂ := by
          simpa [Cslib.Quantum.partialTraceRight_apply] using
            congrFun (congrFun (partialTraceRight_bellMat QOut) y₁) y₂
        rw [hb]
        simp [prep, Cslib.Quantum.partialTraceRight_apply]
      have hstate_next : ∀ (Φ : QuantumChannel QIn QOut) (G : Matrix P P ℂ),
          stateOf Ω_next (nextHist Φ G) = ((Φ.amplified anc).apply (stateOf Ω G)) := fun Φ G ↦ by
        ext k₁ k₂
        rw [QuantumChannel.apply_amplified_eq]
        rcases hk₁ : QuantumChannel.ancProdEquiv anc QOut k₁ with ⟨a₁, y₁'⟩
        rcases hk₂ : QuantumChannel.ancProdEquiv anc QOut k₂ with ⟨a₂, y₂'⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hk₁, hk₂,
          Matrix.of_apply]
        have hlin : Φ.apply (Matrix.of fun x₁ x₂ : QIn ↦
            stateOf Ω G ((QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
              ((QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂))) =
            ∑ x₁ : QIn, ∑ x₂ : QIn,
              stateOf Ω G ((QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                ((QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) •
                Φ.apply (Matrix.single x₁ x₂ 1) := by
          have hdec : (Matrix.of fun x₁ x₂ : QIn ↦
              stateOf Ω G ((QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                ((QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂))) =
              ∑ x₁ : QIn, ∑ x₂ : QIn,
                stateOf Ω G ((QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                  ((QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) •
                  Matrix.single x₁ x₂ (1 : ℂ) := by
            ext u₁ u₂
            simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
              smul_eq_mul, mul_ite, mul_one, mul_zero]
            rw [sum_eq_single u₁ (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
              sum_eq_single u₂ (fun _ _ h ↦ by simp [h]) (by simp)]
            simp
          conv_lhs => rw [hdec]
          simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul]
        rw [hlin]
        simp only [stateOf, Matrix.of_apply, Ω_next, Matrix.reindex_apply, Matrix.submatrix_apply,
          eNextEquiv, Equiv.coe_fn_symm_mk, hk₁, hk₂, kroneckerMap_apply, nextHist, bellMat,
          vecMulVec_apply, Pi.star_apply, bellVec, apply_ite star, star_one, star_zero, Ω_prep,
          ePrepEquiv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
        have hcollapse : ∀ p₁ x₁ p₂ x₂,
            (∑ y₁ : QOut, ∑ y₂ : QOut,
              G p₁ p₂ * (Φ.apply (Matrix.single x₁ x₂ 1)) y₁ y₂ *
                (Ω (p₁, (QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                    (p₂, (QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) *
                  ((if y₁ = y₁' then 1 else 0) * (if y₂ = y₂' then 1 else 0)))) =
            G p₁ p₂ * Ω (p₁, (QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                (p₂, (QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) *
              (Φ.apply (Matrix.single x₁ x₂ 1)) y₁' y₂' := fun p₁ x₁ p₂ x₂ ↦ by
          rw [sum_eq_single y₁'
              (fun y₁ _ hy₁ ↦ sum_eq_zero fun y₂ _ ↦ by simp [hy₁]) (by simp),
            sum_eq_single y₂' (fun y₂ _ hy₂ ↦ by simp [hy₂]) (by simp)]
          simp; ring
        have hswap : (∑ p₁ : P, ∑ x₁ : QIn, ∑ y₁ : QOut, ∑ p₂ : P, ∑ x₂ : QIn, ∑ y₂ : QOut,
            G p₁ p₂ * (Φ.apply (Matrix.single x₁ x₂ 1)) y₁ y₂ *
              (Ω (p₁, (QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                  (p₂, (QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) *
                ((if y₁ = y₁' then 1 else 0) * (if y₂ = y₂' then 1 else 0)))) =
            ∑ p₁ : P, ∑ x₁ : QIn, ∑ p₂ : P, ∑ x₂ : QIn,
              G p₁ p₂ * Ω (p₁, (QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
                  (p₂, (QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) *
                (Φ.apply (Matrix.single x₁ x₂ 1)) y₁' y₂' := by
          refine sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
          rw [sum_comm]
          refine sum_congr rfl fun p₂ _ ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun x₂ _ ↦ hcollapse p₁ x₁ p₂ x₂
        rw [hswap]
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x₁ _ ↦ ?_
        trans ∑ p₁ : P, ∑ x₂ : QIn, ∑ p₂ : P,
          G p₁ p₂ * Ω (p₁, (QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
            (p₂, (QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) *
            (Φ.apply (Matrix.single x₁ x₂ 1)) y₁' y₂'
        · exact sum_congr rfl fun p₁ _ ↦ sum_comm
        · exact sum_comm
      refine ⟨?_, fun Φ G ↦ ?_, fun Φ bad G hG ↦ ?_⟩
      · rw [treeToComb]
        exact ⟨fun _ ↦ Matrix.PosSemidef.zero,
          Cslib.Quantum.posSemidef_partialTraceRight hΩ,
          Cslib.Quantum.posSemidef_partialTraceRight hΩ_prep,
          by simp, hpt_prep, hpt_next ▸ hval_c⟩
      · rw [treeToComb, StopComb.combCost, QuantumTree.expectedCost_call, ← trace_re_stateOf]
        congr 1
        exact (hcost_c Φ (nextHist Φ G)).trans (by rw [hstate_next])
      · rw [treeToComb, StopComb.combErr]
        simp only [pairMat_zero, ite_self, sum_const_zero, zero_add, QuantumTree.errorProb_call]
        exact (herr_c Φ bad (nextHist Φ G) (posSemidef_nextHist Φ hG)).trans
          (by rw [hstate_next])

end Papers.arxiv_2408_15570
