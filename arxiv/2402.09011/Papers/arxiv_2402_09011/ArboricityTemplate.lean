module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.ArboricityBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic `k`-Phase MWIS Approximation Template (Algorithm 4, Lemma 4.3 / 1.4)

This module formalizes Section 4.2's generic `k`-phase sparsification template
(`main.tex:499-560`):

1. **Uniform-bandwidth multi-phase sequencer (`seqPhases`)**: executes a sequence of `m`
   `BroadcastProtocol` phases `phase 0, ..., phase (m - 1)` sharing a common state type `S`,
   message type `M`, and per-phase round count `T > 0` in `m * T` synchronous `CONGEST` rounds
   with **zero** message-type growth in `m`.
2. **Algorithm 4 (`alg:template`, `templateProtocol`)**: for parameters `k ≥ 1` and `α ≥ 1`,
   runs `k - 1` sparsification phases `t = 0, ..., k - 2` (each invoking `BE_Partition` with
   `a_t = α ^ ((k - t) / k)` and `ε = 1 / 100`, BEG arbdefective coloring with
   `p = ⌈9 * α ^ (1 / k)⌉`, and `Sparse_Set` with `f = ⌊4 * α ^ (1 / k)⌋` on bichromatic edges)
   followed by Algorithm 3 (`simpleArboricityProtocol`) on `G(X_{k-1})` with `a = α ^ (1 / k)` and
   `ε = 1 / 100`.
3. **Analysis**: proves Observation 4.4 (`observation:c-and-alpha`), Observation 4.5
   (`observation:Xt`), Lemma 4.6 (`lemma:opt-bound`), and Lemma 4.3 / 1.4 (`lemma:template`):
   an `(8 ^ k * α)`-approximation for MWIS in `O(k * (α ^ (1 / k) * log n + log* N))` synchronous
   `CONGEST` rounds.

## Main definitions

* `seqPhases`: constant-bandwidth multi-phase `BroadcastProtocol` sequencer.
* `templateArbTarget`, `templateArbParam`, `templateSparseParam`, `templatePhaseCore`,
  `templatePhaseRounds`, `templateProtocol`, `templateRounds`: Algorithm 4 (`alg:template`).

## Main results

* `arboricity_mono`: monotonicity of arboricity under spanning subgraphs.
* `templatePhase_step`: single-phase invariant proving Observation 4.4 (`observation:c-and-alpha`)
  and Observation 4.5 (`observation:Xt`) for `0 ≤ t ≤ k - 2`.
* `lemma_template`: Lemma 4.3 / 1.4 (`lemma:template`) together with Lemma 4.6
  (`lemma:opt-bound`).
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

section SeqPhases

/-- Execute a family of `BroadcastProtocol` phases `phase 0, phase 1, ...` sharing common state
type `S`, message type `M`, and fixed per-phase round count `T > 0`, intersecting each vertex's
active flag `Bool` with the boolean output of each phase and keeping message bandwidth identical
to `M`. -/
@[expose] def seqPhases {I S M : Type*} (T : ℕ)
    (phase : ℕ → BroadcastProtocol (Bool × I) S M Bool) :
    BroadcastProtocol (Bool × I) ((Bool × I) × S) M (Bool × I) where
  init x := (x, (phase 0).init x)
  send r st := (phase (r / T)).send (r % T) st.2
  recv r st ms :=
    let idx := r / T
    let s' := (phase idx).recv (r % T) st.2 ms
    if r % T + 1 = T then
      let b' := (phase idx).output s'
      let x' := (st.1.1 && b', st.1.2)
      (x', (phase (idx + 1)).init x')
    else
      (st.1, s')
  output st := st.1

theorem protocolHasCongestBandwidth_seqPhases {I S M : Type*} {T w b r : ℕ}
    {phase : ℕ → BroadcastProtocol (Bool × I) S M Bool}
    (hM : HasCongestBandwidth M w b r) :
    ProtocolHasCongestBandwidth (seqPhases T phase) w b r :=
  hM

/-- Inductive active-input state after `m` phases of `seqPhases`. -/
@[expose] def seqPhasesInput {V I S M : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℕ)
    (phase : ℕ → BroadcastProtocol (Bool × I) S M Bool) (x₀ : V → Bool × I) :
    ℕ → V → Bool × I
  | 0 => x₀
  | m + 1 => fun v =>
      let prev := seqPhasesInput G T phase x₀ m
      ((prev v).1 && (phase m).run G prev T v, (prev v).2)

private theorem seqPhases_state_phase {V I S M : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ} (hT : 0 < T)
    (phase : ℕ → BroadcastProtocol (Bool × I) S M Bool) (x₀ : V → Bool × I) :
    ∀ m : ℕ,
      (∀ v : V,
        (seqPhases T phase).state G x₀ (m * T) v =
          (seqPhasesInput G T phase x₀ m v,
            (phase m).init (seqPhasesInput G T phase x₀ m v))) ∧
      ∀ j < T, ∀ v : V,
        (seqPhases T phase).state G x₀ (m * T + j) v =
          (seqPhasesInput G T phase x₀ m v,
            (phase m).state G (seqPhasesInput G T phase x₀ m) j v) := by
  intro m
  induction m with
  | zero =>
    have h0 : ∀ v : V, (seqPhases T phase).state G x₀ (0 * T) v =
        (seqPhasesInput G T phase x₀ 0 v, (phase 0).init (seqPhasesInput G T phase x₀ 0 v)) := by
      intro v; simp [seqPhases, seqPhasesInput]
    refine ⟨h0, ?_⟩
    intro j hj
    induction j with
    | zero => intro v; simpa using h0 v
    | succ j ihj =>
      intro v
      have hdiv : (0 * T + j) / T = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (0 * T + j) % T = j := by
        rw [zero_mul, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hne : j + 1 ≠ T := by omega
      rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
      change (let idx := (0 * T + j) / T
        let s' := (phase idx).recv ((0 * T + j) % T)
          ((seqPhases T phase).state G x₀ (0 * T + j) v).2
          ((G.neighborFinset v).val.map fun w =>
            (phase idx).send ((0 * T + j) % T) ((seqPhases T phase).state G x₀ (0 * T + j) w).2)
        if (0 * T + j) % T + 1 = T then _
        else (((seqPhases T phase).state G x₀ (0 * T + j) v).1, s')) = _
      simp only [hdiv, hmod, hne, ↓reduceIte]
      rw [ihj (by omega) v, BroadcastProtocol.state_succ]
      congr 1
      congr 1
      exact Multiset.map_congr rfl fun w _ => by rw [ihj (by omega) w]
  | succ m ihm =>
    obtain ⟨_, ih_in⟩ := ihm
    have hboundary : ∀ v : V,
        (seqPhases T phase).state G x₀ ((m + 1) * T) v =
          (seqPhasesInput G T phase x₀ (m + 1) v,
            (phase (m + 1)).init (seqPhasesInput G T phase x₀ (m + 1) v)) := by
      intro v
      have hrew : (m + 1) * T = m * T + (T - 1) + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv : (m * T + (T - 1)) / T = m := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (m * T + (T - 1)) % T = T - 1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have heqT : T - 1 + 1 = T := by omega
      rw [hrew, BroadcastProtocol.state_succ]
      change (let idx := (m * T + (T - 1)) / T
        let s' := (phase idx).recv ((m * T + (T - 1)) % T)
          ((seqPhases T phase).state G x₀ (m * T + (T - 1)) v).2
          ((G.neighborFinset v).val.map fun w =>
            (phase idx).send ((m * T + (T - 1)) % T)
              ((seqPhases T phase).state G x₀ (m * T + (T - 1)) w).2)
        if (m * T + (T - 1)) % T + 1 = T then
          let b' := (phase idx).output s'
          let x' := (((seqPhases T phase).state G x₀ (m * T + (T - 1)) v).1.1 && b',
            ((seqPhases T phase).state G x₀ (m * T + (T - 1)) v).1.2)
          (x', (phase (idx + 1)).init x')
        else _) = _
      simp only [hdiv, hmod, heqT, ↓reduceIte]
      have hst_prev := ih_in (T - 1) (by omega)
      have hmap :
          ((G.neighborFinset v).val.map fun w =>
            (phase m).send (T - 1) ((seqPhases T phase).state G x₀ (m * T + (T - 1)) w).2) =
          (G.neighborFinset v).val.map fun w =>
            (phase m).send (T - 1)
              ((phase m).state G (seqPhasesInput G T phase x₀ m) (T - 1) w) :=
        Multiset.map_congr rfl fun w _ => by rw [hst_prev w]
      rw [hst_prev v, hmap]
      have hs_eq : (phase m).recv (T - 1)
          ((phase m).state G (seqPhasesInput G T phase x₀ m) (T - 1) v)
          ((G.neighborFinset v).val.map fun w =>
            (phase m).send (T - 1)
              ((phase m).state G (seqPhasesInput G T phase x₀ m) (T - 1) w)) =
          (phase m).state G (seqPhasesInput G T phase x₀ m) T v := by
        have hst_succ := BroadcastProtocol.state_succ (phase m) G
          (seqPhasesInput G T phase x₀ m) (T - 1) v
        rw [heqT] at hst_succ
        exact hst_succ.symm
      rw [hs_eq]
      rfl
    refine ⟨hboundary, ?_⟩
    intro j hj
    induction j with
    | zero => intro v; simpa using hboundary v
    | succ j ihj =>
      intro v
      have hdiv : ((m + 1) * T + j) / T = m + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : ((m + 1) * T + j) % T = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hne : j + 1 ≠ T := by omega
      rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
      change (let idx := ((m + 1) * T + j) / T
        let s' := (phase idx).recv (((m + 1) * T + j) % T)
          ((seqPhases T phase).state G x₀ ((m + 1) * T + j) v).2
          ((G.neighborFinset v).val.map fun w =>
            (phase idx).send (((m + 1) * T + j) % T)
              ((seqPhases T phase).state G x₀ ((m + 1) * T + j) w).2)
        if ((m + 1) * T + j) % T + 1 = T then _
        else (((seqPhases T phase).state G x₀ ((m + 1) * T + j) v).1, s')) = _
      simp only [hdiv, hmod, hne, ↓reduceIte]
      rw [ihj (by omega) v, BroadcastProtocol.state_succ]
      congr 1
      congr 1
      exact Multiset.map_congr rfl fun w _ => by rw [ihj (by omega) w]

theorem seqPhases_run {V I S M : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ} (hT : 0 < T)
    (phase : ℕ → BroadcastProtocol (Bool × I) S M Bool) (x₀ : V → Bool × I)
    (m : ℕ) (v : V) :
    (seqPhases T phase).run G x₀ (m * T) v = seqPhasesInput G T phase x₀ m v := by
  change ((seqPhases T phase).state G x₀ (m * T) v).1 = _
  rw [(seqPhases_state_phase G hT phase x₀ m).1 v]

end SeqPhases

section ArboricityHelper

/-- Monotonicity of arboricity under spanning subgraphs
(`H₁ ≤ H₂ → arboricity H₁ ≤ arboricity H₂`). -/
theorem arboricity_mono {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    arboricity H₁ ≤ arboricity H₂ := by
  obtain ⟨F, hacyc, hFle, hFsup, hFdisj⟩ := arboricity_le_iff.1 (le_refl (arboricity H₂))
  refine arboricity_le_of_hasForestPartition ⟨fun i => F i ⊓ H₁, ?_, ?_, ?_, ?_⟩
  · intro i _ w hw
    exact hacyc i (w.mapLe inf_le_left) (hw.mapLe inf_le_left)
  · intro i
    exact inf_le_right
  · apply le_antisymm (iSup_le fun _ => inf_le_right)
    intro u v huv
    rw [SimpleGraph.iSup_adj]
    have huv₂ : H₂.Adj u v := hle huv
    rw [← hFsup, SimpleGraph.iSup_adj] at huv₂
    obtain ⟨i, hi⟩ := huv₂
    exact ⟨i, hi, huv⟩
  · intro i j hij
    exact (hFdisj hij).mono (SimpleGraph.edgeSet_mono inf_le_left)
      (SimpleGraph.edgeSet_mono inf_le_left)

end ArboricityHelper

/-! ### Algorithm 4 (`alg:template`, `main.tex:506-559`) -/

section Algorithm4

/-- Arboricity target `a_t = α ^ ((k - t) / k)` at phase `t` (`0 ≤ t ≤ k - 1`) of Algorithm 4. -/
@[expose] noncomputable def templateArbTarget (α k t : ℕ) : ℝ :=
  (α : ℝ) ^ (((k - t : ℕ) : ℝ) / (k : ℝ))

/-- Arbdefective coloring parameter `p = ⌈9 * α ^ (1 / k)⌉` (independent of phase index `t`). -/
@[expose] noncomputable def templateArbParam (α k : ℕ) : ℕ :=
  Nat.ceil (9 * (α : ℝ) ^ (1 / (k : ℝ)))

/-- `Sparse_Set` parameter `f = ⌊4 * α ^ (1 / k)⌋` (independent of phase index `t`). -/
@[expose] noncomputable def templateSparseParam (α k : ℕ) : ℕ :=
  Nat.floor (4 * (α : ℝ) ^ (1 / (k : ℝ)))

/-- Bichromatic edge-keep predicate on `Fin C`. -/
@[expose] def bichromaticKeep {C : ℕ} (a b : Fin C) : Bool :=
  decide (a ≠ b)

theorem bichromaticKeep_symm {C : ℕ} (a b : Fin C) :
    bichromaticKeep a b = bichromaticKeep b a := by
  unfold bichromaticKeep
  by_cases h : a = b <;> simp [h, ne_comm]

theorem templateArbParam_ge_nine {α k : ℕ} (hα : 1 ≤ α) (_hk : 1 ≤ k) :
    9 ≤ templateArbParam α k := by
  unfold templateArbParam
  have h1 : (1 : ℝ) ≤ (α : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hα) (by positivity)
  have h9 : (9 : ℝ) ≤ 9 * (α : ℝ) ^ (1 / (k : ℝ)) := by linarith
  exact_mod_cast (h9.trans (Nat.le_ceil _))

theorem templateSparseParam_ge_four {α k : ℕ} (hα : 1 ≤ α) (_hk : 1 ≤ k) :
    4 ≤ templateSparseParam α k := by
  unfold templateSparseParam
  have h1 : (1 : ℝ) ≤ (α : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hα) (by positivity)
  exact Nat.le_floor (by linarith)

theorem three_mul_rpow_lt_templateSparseParam {α k : ℕ} (hα : 1 ≤ α) (_hk : 1 ≤ k) :
    3 * (α : ℝ) ^ (1 / (k : ℝ)) < (templateSparseParam α k : ℝ) := by
  unfold templateSparseParam
  have h1 : (1 : ℝ) ≤ (α : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hα) (by positivity)
  have hfl := Nat.sub_one_lt_floor (4 * (α : ℝ) ^ (1 / (k : ℝ)))
  linarith

/-- Per-phase core protocol on `G(X_t)` for phase `t` of Algorithm 4 (`main.tex:512-517`):
runs `BE_Partition(a_t, 1/100)`, per-layer BEG arbdefective coloring with
`p = templateArbParam α k`, and `Sparse_Set(c_t, f)` on the bichromatic subgraph `(X_t, B_t)`. Note
that state type, message type, and round count are completely independent of `t`. -/
@[expose] noncomputable def templatePhaseCore (n N α k t : ℕ) :=
  let Δ_t := beThreshold (templateArbTarget α k t) (1 / 100)
  let p := templateArbParam α k
  let f := templateSparseParam α k
  let ℓ := bePartitionRounds n (1 / 100)
  let C := begPrime p
  (beLayerColoringProtocol n N Δ_t C (1 / 100) (begArbdefectiveProtocol Δ_t p N)).seq
    (beLayerColoringRounds n (1 / 100) (begArbdefectiveRounds p N))
    ((onFilteredSubgraph (bichromaticKeep (C := ℓ * C)) (sparseSetProtocol (ℓ * C) f)).comapInput
      fun q : Fin (ℓ * C) × ℝ => (q.1, q))

/-- Fixed per-phase round count `T_phase = O(α^(1/k) * log n + log* N)` (independent of `t`). -/
@[expose] noncomputable def templatePhaseRounds (n N α k : ℕ) : ℕ :=
  let p := templateArbParam α k
  let ℓ := bePartitionRounds n (1 / 100)
  let C := begPrime p
  beLayerColoringRounds n (1 / 100) (begArbdefectiveRounds p N) + sparseSetRounds (ℓ * C)

theorem templatePhaseRounds_pos (n N α k : ℕ) : 0 < templatePhaseRounds n N α k := by
  dsimp only [templatePhaseRounds]
  rw [beLayerColoringRounds_eq]
  have := bePartitionRounds_pos n (1 / 100)
  omega

theorem templatePhaseRounds_le (n N α k : ℕ) :
    let p := templateArbParam α k
    let ℓ := bePartitionRounds n (1 / 100)
    templatePhaseRounds n N α k ≤
      ℓ + (2 * Nat.logStar N + 256 * p + 5) + (2 * (ℓ * (256 * p + 2)) + 2) := by
  intro p ℓ
  dsimp only [templatePhaseRounds, p, ℓ]
  rw [beLayerColoringRounds_eq, sparseSetRounds_eq]
  have h1 := begArbdefectiveRounds_le (templateArbParam α k) N
  have h2 := begPrime_le (templateArbParam α k)
  have h3 : bePartitionRounds n (1 / 100) * begPrime (templateArbParam α k) ≤
      bePartitionRounds n (1 / 100) * (256 * templateArbParam α k + 2) :=
    Nat.mul_le_mul_left _ h2
  omega

/-- Wrapped phase `t` running `templatePhaseCore n N α k t` on the induced subgraph `G(X_t)`. -/
@[expose] noncomputable def templatePhaseOnSubgraph (n N α k t : ℕ) :=
  (onInducedSubgraph (templatePhaseCore n N α k t)).mapOutput fun q => q.1 && q.2

theorem protocolHasCongestBandwidth_templatePhase (n N α k t : ℕ) :
    let p := templateArbParam α k
    let ℓ := bePartitionRounds n (1 / 100)
    let C := begPrime p
    ProtocolHasCongestBandwidth (templatePhaseOnSubgraph n N α k t)
      10 (max (max 7 (ℓ * C)) (max (max 2 N) C)) 1 := by
  intro p ℓ C
  let Δ_t := beThreshold (templateArbTarget α k t) (1 / 100)
  have h1 := protocolHasCongestBandwidth_beLayerColoring n N Δ_t C (1 / 100)
    (protocolHasCongestBandwidth_begArbdefective Δ_t p N)
  have h2 : ProtocolHasCongestBandwidth
      (onFilteredSubgraph (bichromaticKeep (C := ℓ * C))
        (sparseSetProtocol (ℓ * C) (templateSparseParam α k)))
      (1 + 3 + 2) (max (max 2 1) (max (ℓ * C) (max 4 (ℓ * C)))) (0 + 1) :=
    protocolHasCongestBandwidth_onFilteredSubgraph (keep := bichromaticKeep (C := ℓ * C))
      (hasCongestBandwidth_fin (ℓ * C))
      (protocolHasCongestBandwidth_sparseSetProtocol (ℓ * C) (templateSparseParam α k))
  have hsum := hasCongestBandwidth_sum h1 h2
  have hsum' : ProtocolHasCongestBandwidth (templatePhaseCore n N α k t)
      9 (max (max 7 (ℓ * C)) (max (max 2 N) C)) 1 := by
    refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
    have hCpos : 0 < C := begPrime_pos p
    have hℓ_le : ℓ ≤ ℓ * C := Nat.le_mul_of_pos_right ℓ hCpos
    omega
  have hopt := hasCongestBandwidth_option (by omega) hsum'
  exact hasCongestBandwidth_mono hopt (by omega) (by omega) (by omega)

/-- **Algorithm 4 (`alg:template`, `main.tex:506-523`)**: executes `k - 1` sparsification phases
via `seqPhases`, then runs Algorithm 3 (`simpleArboricityProtocol`) on the final induced subgraph
`G(X_{k-1})` with parameters `a = α ^ (1 / k)` and `ε = 1 / 100`. -/
@[expose] noncomputable def templateProtocol (n N α k : ℕ) :=
  let prefixProto :=
    (seqPhases (templatePhaseRounds n N α k) (templatePhaseOnSubgraph n N α k)).comapInput
      fun p : Fin N × ℝ => (true, p)
  let finalProto :=
    (onInducedSubgraph (simpleArboricityProtocol n N ((α : ℝ) ^ (1 / (k : ℝ))) (1 / 100))).mapOutput
      fun q => q.1 && q.2
  prefixProto.seq ((k - 1) * templatePhaseRounds n N α k) finalProto

/-- Total synchronous `CONGEST` round count of Algorithm 4 (`templateProtocol n N α k`). -/
@[expose] noncomputable def templateRounds (n N α k : ℕ) : ℕ :=
  (k - 1) * templatePhaseRounds n N α k +
    simpleArboricityRounds n N ((α : ℝ) ^ (1 / (k : ℝ))) (1 / 100)

theorem protocolHasCongestBandwidth_template (n N α k : ℕ) :
    let p := templateArbParam α k
    let ℓ := bePartitionRounds n (1 / 100)
    let C := begPrime p
    let δ_f := beThreshold ((α : ℝ) ^ (1 / (k : ℝ))) (1 / 100)
    ProtocolHasCongestBandwidth (templateProtocol n N α k)
      11 (max (max (max 7 (ℓ * C)) (max 4 (ℓ * (δ_f + 1))))
        (max (max 2 N) (max C (begPrime (δ_f + 1))))) 1 := by
  intro p ℓ C δ_f
  have h1 : ProtocolHasCongestBandwidth
      ((seqPhases (templatePhaseRounds n N α k) (templatePhaseOnSubgraph n N α k)).comapInput
        fun q : Fin N × ℝ => (true, q))
      10 (max (max 7 (ℓ * C)) (max (max 2 N) C)) 1 :=
    protocolHasCongestBandwidth_templatePhase n N α k 0
  have h2_core := protocolHasCongestBandwidth_simpleArboricity n N ((α : ℝ) ^ (1 / (k : ℝ)))
    (1 / 100)
  have h2 : HasCongestBandwidth _ 9
      (max (max 4 (ℓ * (δ_f + 1))) (max (max 2 N) (begPrime (δ_f + 1)))) 1 :=
    hasCongestBandwidth_option (by omega) h2_core
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  omega

/-- Explicit upper bound on `templateRounds n N α k` showing `O(k * (α^(1/k) * log n + log* N))`. -/
theorem templateRounds_le (n N α k : ℕ) :
    let ℓ := bePartitionRounds n (1 / 100)
    let p := templateArbParam α k
    let δ_f := beThreshold ((α : ℝ) ^ (1 / (k : ℝ))) (1 / 100)
    templateRounds n N α k ≤
      (k - 1) * (ℓ + (2 * Nat.logStar N + 256 * p + 5) + (2 * (ℓ * (256 * p + 2)) + 2)) +
      (ℓ + (2 * Nat.logStar N + 512 * δ_f + 519) + (2 * (ℓ * (δ_f + 1)) + 2)) := by
  intro ℓ p δ_f
  unfold templateRounds
  have h1 := templatePhaseRounds_le n N α k
  have h2 := simpleArboricityRounds_le n N ((α : ℝ) ^ (1 / (k : ℝ))) (1 / 100)
  exact Nat.add_le_add (Nat.mul_le_mul_left (k - 1) h1) h2

/-- **Single-Phase Analysis (Observations 4.4 & 4.5, `main.tex:528-548`)**:
given an active subset `X_t ⊆ V` with `(arboricity (G.induce X_t) : ℝ) ≤ a_t = α ^ ((k - t) / k)`
for `t < k - 1`, executing `templatePhaseOnSubgraph n N α k t` produces `X_{t+1} ⊆ X_t` such that:
1. `(arboricity (G.induce X_{t+1}) : ℝ) ≤ a_{t+1} = α ^ ((k - (t + 1)) / k)` (Observation 4.4);
2. `w(X_t) ≤ 8 * α ^ (1 / k) * w(X_{t+1})` (Observation 4.5). -/
theorem templatePhase_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n N α k t : ℕ} (hn : Fintype.card V ≤ n) (hα : 1 ≤ α) (hk : 1 ≤ k) (ht : t + 1 < k)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (Xt : Finset V) (harb_t : (arboricity (G.induce (Xt : Set V)) : ℝ) ≤ templateArbTarget α k t) :
    let inp : V → Bool × Fin N × ℝ := fun v => (decide (v ∈ Xt), (uid v, w v))
    let Xt1 := Finset.univ.filter fun v =>
      v ∈ Xt ∧ (templatePhaseOnSubgraph n N α k t).run G inp (templatePhaseRounds n N α k) v = true
    Xt1 ⊆ Xt ∧
    (arboricity (G.induce (Xt1 : Set V)) : ℝ) ≤ templateArbTarget α k (t + 1) ∧
    weightSum w Xt ≤ 8 * (α : ℝ) ^ (1 / (k : ℝ)) * weightSum w Xt1 := by
  classical
  intro inp Xt1
  have hsub_Xt : Xt1 ⊆ Xt := fun v hv => (Finset.mem_filter.1 hv).2.1
  let GXt := G.induce (Xt : Set V)
  let uidXt : ↥(Xt : Set V) → Fin N := fun v => uid v.1
  let wXt : ↥(Xt : Set V) → ℝ := fun v => w v.1
  have huidXt : Function.Injective uidXt := fun u v h => Subtype.ext (huid h)
  have hcard_Xt : Fintype.card ↥(Xt : Set V) ≤ n :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hn
  set a_t := templateArbTarget α k t
  set a_next := templateArbTarget α k (t + 1)
  set rpow := (α : ℝ) ^ (1 / (k : ℝ))
  have hαR_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.2 (by omega)
  have hαR_ge1 : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.2 hα
  have hrpow_ge1 : (1 : ℝ) ≤ rpow := Real.one_le_rpow hαR_ge1 (by positivity)
  have hrpow_pos : (0 : ℝ) < rpow := lt_of_lt_of_le zero_lt_one hrpow_ge1
  have ha_t_pos : (0 : ℝ) < a_t := Real.rpow_pos_of_pos hαR_pos _
  have ha_next_pos : (0 : ℝ) < a_next := Real.rpow_pos_of_pos hαR_pos _
  have ha_mul : a_next * rpow = a_t := by
    dsimp only [a_next, a_t, rpow, templateArbTarget]
    rw [← Real.rpow_add hαR_pos]
    congr 1
    have hsub : ((k - (t + 1) : ℕ) : ℝ) + 1 = ((k - t : ℕ) : ℝ) := by
      exact_mod_cast (show k - (t + 1) + 1 = k - t by omega)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← add_div, hsub]
  set Δ_t := beThreshold a_t (1 / 100)
  set p := templateArbParam α k
  set f := templateSparseParam α k
  set ℓ := bePartitionRounds n (1 / 100)
  set C := begPrime p
  have hp9 : 9 ≤ p := templateArbParam_ge_nine hα hk
  have hp1 : 1 ≤ p := by omega
  have hf4 : 4 ≤ f := templateSparseParam_ge_four hα hk
  have hf1 : 1 ≤ f := by omega
  -- Step 1: `BE_Partition` on `G(X_t)`.
  obtain ⟨layer, hrun_layer, hdeg_layer⟩ :=
    bePartition_spec_of_card_le GXt hcard_Xt ha_t_pos harb_t (by norm_num : (0 : ℝ) < 1 / 100)
  -- Step 2: BEG arbdefective coloring on `layerSubgraph GXt layer`.
  have hmax_layer : (layerSubgraph GXt layer).maxDegree ≤ Δ_t :=
    layerSubgraph_maxDegree_le GXt layer hdeg_layer
  obtain ⟨_, harb_col, _⟩ :=
    begArbdefective_spec (layerSubgraph GXt layer) hp1 hmax_layer uidXt huidXt
  let φ : ↥(Xt : Set V) → Fin C :=
    (begArbdefectiveProtocol Δ_t p N).run (layerSubgraph GXt layer) uidXt
      (begArbdefectiveRounds p N)
  let ct : ↥(Xt : Set V) → Fin (ℓ * C) := combineLayerAndColoring layer φ
  -- Step 3: Bichromatic subgraph `B_t` and `Sparse_Set(c_t, f)` on `B_t`.
  let Bt := edgeFilterSubgraph GXt ct (bichromaticKeep (C := ℓ * C)) bichromaticKeep_symm
  have hct_bounded_Δ : IsBetaBoundedColoring Bt Δ_t ct := by
    refine ⟨fun u v huv => of_decide_eq_true huv.2, fun v => ?_⟩
    have hsub : largerNeighbors Bt ct v ⊆ (GXt.neighborFinset v).filter fun u =>
        layer v ≤ layer u := by
      intro u hu
      obtain ⟨huv, hlt⟩ := mem_largerNeighbors.1 hu
      refine Finset.mem_filter.2 ⟨(GXt.mem_neighborFinset v u).2 huv.1, ?_⟩
      change (layer v).1 * C + (φ v).1 < (layer u).1 * C + (φ u).1 at hlt
      change (layer v).1 ≤ (layer u).1
      by_contra hgt
      have h1 : (layer u).1 + 1 ≤ (layer v).1 := Nat.lt_of_not_ge hgt
      have h2 : (φ u).1 < C := (φ u).2
      nlinarith
    exact (Finset.card_le_card hsub).trans (hdeg_layer v)
  let β_t := max f Δ_t
  have hct_bounded : IsBetaBoundedColoring Bt β_t ct :=
    ⟨hct_bounded_Δ.1, fun v => (hct_bounded_Δ.2 v).trans (le_max_right f Δ_t)⟩
  have hf_le_β : f ≤ β_t := le_max_left f Δ_t
  have hβ_pos : 0 < β_t := lt_of_lt_of_le (by omega) hf_le_β
  let Xsub : Finset ↥(Xt : Set V) := sparseSetSet Bt wXt ct f
  have hsparse := sparseSet_spec Bt wXt ct f hβ_pos hf1 hct_bounded
  have harb_Bt : (arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) : ℝ) <
      (β_t : ℝ) / (f : ℝ) :=
    arboricity_sparseSet_lt Bt wXt ct f hβ_pos hf1 hct_bounded
  -- Step 4: Identify `Xt1` with `Xsub.map Subtype.val`.
  have hmem_Xt1 : ∀ v : V, v ∈ Xt1 ↔ ∃ hv : v ∈ Xt, ⟨v, hv⟩ ∈ Xsub := by
    intro v
    simp only [Xt1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hrun⟩
      refine ⟨hv, ?_⟩
      rw [templatePhaseOnSubgraph, BroadcastProtocol.mapOutput_run] at hrun
      have hind := onInducedSubgraph_run (templatePhaseCore n N α k t) G Xt
        (fun u => (uid u, w u)) (templatePhaseRounds n N α k) ⟨v, hv⟩
      rw [hind] at hrun
      simp only [Bool.true_and] at hrun
      rw [templatePhaseCore, templatePhaseRounds, BroadcastProtocol.seq_run] at hrun
      have hpre :
          (beLayerColoringProtocol n N Δ_t C (1 / 100) (begArbdefectiveProtocol Δ_t p N)).run GXt
            (fun u => (uidXt u, wXt u))
            (beLayerColoringRounds n (1 / 100) (begArbdefectiveRounds p N)) =
          fun u => (ct u, wXt u) :=
        funext (beLayerColoring_run GXt (begArbdefectiveProtocol Δ_t p N)
          (begArbdefectiveRounds p N) uidXt wXt hrun_layer)
      rw [hpre, BroadcastProtocol.comapInput_run] at hrun
      have hfilt := onFilteredSubgraph_run (sparseSetProtocol (ℓ * C) f) GXt ct
        (bichromaticKeep (C := ℓ * C)) bichromaticKeep_symm (fun u => (ct u, wXt u))
        (sparseSetRounds (ℓ * C)) ⟨v, hv⟩
      change (onFilteredSubgraph (bichromaticKeep (C := ℓ * C)) (sparseSetProtocol (ℓ * C) f)).run
        GXt (fun u => (ct u, (ct u, wXt u))) (sparseSetRounds (ℓ * C)) ⟨v, hv⟩ = true at hrun
      rw [hfilt] at hrun
      exact (mem_sparseSetCoreSet_run_iff Bt wXt ct f false ⟨v, hv⟩).2 hrun
    · rintro ⟨hv, hmem⟩
      refine ⟨hv, ?_⟩
      rw [templatePhaseOnSubgraph, BroadcastProtocol.mapOutput_run]
      have hind := onInducedSubgraph_run (templatePhaseCore n N α k t) G Xt
        (fun u => (uid u, w u)) (templatePhaseRounds n N α k) ⟨v, hv⟩
      rw [hind]
      simp only [Bool.true_and]
      rw [templatePhaseCore, templatePhaseRounds, BroadcastProtocol.seq_run]
      have hpre :
          (beLayerColoringProtocol n N Δ_t C (1 / 100) (begArbdefectiveProtocol Δ_t p N)).run GXt
            (fun u => (uidXt u, wXt u))
            (beLayerColoringRounds n (1 / 100) (begArbdefectiveRounds p N)) =
          fun u => (ct u, wXt u) :=
        funext (beLayerColoring_run GXt (begArbdefectiveProtocol Δ_t p N)
          (begArbdefectiveRounds p N) uidXt wXt hrun_layer)
      rw [hpre, BroadcastProtocol.comapInput_run]
      have hfilt := onFilteredSubgraph_run (sparseSetProtocol (ℓ * C) f) GXt ct
        (bichromaticKeep (C := ℓ * C)) bichromaticKeep_symm (fun u => (ct u, wXt u))
        (sparseSetRounds (ℓ * C)) ⟨v, hv⟩
      change (onFilteredSubgraph (bichromaticKeep (C := ℓ * C)) (sparseSetProtocol (ℓ * C) f)).run
        GXt (fun u => (ct u, (ct u, wXt u))) (sparseSetRounds (ℓ * C)) ⟨v, hv⟩ = true
      rw [hfilt]
      exact (mem_sparseSetCoreSet_run_iff Bt wXt ct f false ⟨v, hv⟩).1 hmem
  -- Step 5: Arboricity bound for `G(X_{t+1})` (`≤ a_{t+1}`).
  have harb_next : (arboricity (G.induce (Xt1 : Set V)) : ℝ) ≤ a_next := by
    -- Pull `G.induce Xt1` into `GXt.induce Xsub` via the canonical vertex bijection.
    let e : ↥(Xt1 : Set V) ≃ ↥(Xsub : Set ↥(Xt : Set V)) :=
      { toFun := fun v => ⟨⟨v.1, hsub_Xt v.2⟩, ((hmem_Xt1 v.1).1 v.2).2⟩
        invFun := fun u => ⟨u.1.1, (hmem_Xt1 u.1.1).2 ⟨u.1.2, u.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have harb_eq : arboricity (G.induce (Xt1 : Set V)) ≤
        arboricity (GXt.induce (Xsub : Set ↥(Xt : Set V))) := by
      obtain ⟨F, hacyc, hFle, hFsup, hFdisj⟩ :=
        arboricity_le_iff.1 (le_refl (arboricity (GXt.induce (Xsub : Set ↥(Xt : Set V)))))
      let F' : Fin (arboricity (GXt.induce (Xsub : Set ↥(Xt : Set V)))) →
          SimpleGraph ↥(Xt1 : Set V) := fun i =>
        { Adj := fun u v => (F i).Adj (e u) (e v)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => (F i).irrefl h⟩ }
      refine arboricity_le_of_hasForestPartition ⟨F', ?_, ?_, ?_, ?_⟩
      · intro i _ w hw
        let iso : F' i ≃g F i :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        exact hacyc i (w.map iso.toHom) (hw.map iso.injective)
      · intro i u v huv
        exact hFle i huv
      · apply le_antisymm (iSup_le fun i u v huv => hFle i huv)
        intro u v huv
        rw [SimpleGraph.iSup_adj]
        have huv' : (GXt.induce (Xsub : Set ↥(Xt : Set V))).Adj (e u) (e v) := huv
        rw [← hFsup, SimpleGraph.iSup_adj] at huv'
        exact huv'
      · intro i j hij
        rw [Set.disjoint_left]
        intro s hs1 hs2
        induction s using Sym2.ind with
        | _ u v =>
          exact Set.disjoint_left.1 (hFdisj hij)
            ((F i).mem_edgeSet.2 hs1) ((F j).mem_edgeSet.2 hs2)
    -- Split `GXt.induce Xsub` into monochromatic and bichromatic edges.
    let M := monochromaticSubgraph GXt ct
    have hsplit_le : GXt.induce (Xsub : Set ↥(Xt : Set V)) ≤
        M.induce (Xsub : Set ↥(Xt : Set V)) ⊔ Bt.induce (Xsub : Set ↥(Xt : Set V)) := by
      intro u v huv
      by_cases hct : ct u.1 = ct v.1
      · left; exact ⟨huv, hct⟩
      · right; exact ⟨huv, decide_eq_true hct⟩
    have harb_M_le : arboricity M ≤ Δ_t / p := by
      have hM_le : M ≤ monochromaticSubgraph (layerSubgraph GXt layer) φ := by
        intro u v ⟨huv, hct⟩
        have hval : (layer u).1 * C + (φ u).1 = (layer v).1 * C + (φ v).1 := congrArg Fin.val hct
        have hCpos : 0 < C := begPrime_pos p
        have hlu : (layer u).1 = (layer v).1 := by
          have h1 : ((layer u).1 * C + (φ u).1) / C = (layer u).1 := by
            rw [Nat.mul_comm _ C, Nat.mul_add_div hCpos, Nat.div_eq_of_lt (φ u).2, Nat.add_zero]
          have h2 : ((layer v).1 * C + (φ v).1) / C = (layer v).1 := by
            rw [Nat.mul_comm _ C, Nat.mul_add_div hCpos, Nat.div_eq_of_lt (φ v).2, Nat.add_zero]
          rw [← h1, ← h2, hval]
        have hφ_eq : φ u = φ v := Fin.ext (by rw [hlu] at hval; omega)
        exact ⟨⟨huv, decide_eq_true (Fin.ext hlu)⟩, hφ_eq⟩
      exact (arboricity_mono hM_le).trans (arboricity_monochromatic_le_of_isArbdefective harb_col)
    have harb_sum : arboricity (G.induce (Xt1 : Set V)) ≤
        Δ_t / p + arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) := by
      calc
        arboricity (G.induce (Xt1 : Set V))
          ≤ arboricity (GXt.induce (Xsub : Set ↥(Xt : Set V))) := harb_eq
        _ ≤ arboricity (M.induce (Xsub : Set ↥(Xt : Set V)) ⊔
              Bt.induce (Xsub : Set ↥(Xt : Set V))) := arboricity_mono hsplit_le
        _ ≤ arboricity (M.induce (Xsub : Set ↥(Xt : Set V))) +
              arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) := arboricity_sup_le _ _
        _ ≤ arboricity M + arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) :=
              Nat.add_le_add_right (arboricity_induce_le M _) _
        _ ≤ Δ_t / p + arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) :=
              Nat.add_le_add_right harb_M_le _
    -- Bound the two terms in `ℝ`: `Δ_t / p ≤ (1/4) * a_{t+1}` and `arb(B) ≤ (3/4) * a_{t+1}`.
    have hΔ_le : (Δ_t : ℝ) ≤ (2 + 1 / 100 : ℝ) * a_t :=
      Nat.floor_le (by positivity)
    have hp_ge : 9 * rpow ≤ (p : ℝ) := Nat.le_ceil _
    have hterm1 : ((Δ_t / p : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * a_next := by
      have h1 : ((Δ_t / p : ℕ) : ℝ) ≤ (Δ_t : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.2 hp1)]
        exact_mod_cast Nat.div_mul_le_self Δ_t p
      have h2 : (Δ_t : ℝ) / (p : ℝ) ≤ ((2 + 1 / 100 : ℝ) * a_t) / (9 * rpow) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 hp1) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) Δ_t]
      have h3 : ((2 + 1 / 100 : ℝ) * a_t) / (9 * rpow) = (201 / 900 : ℝ) * a_next := by
        rw [← ha_mul]
        field_simp [hrpow_pos.ne']
        ring
      linarith
    have hterm2 : (arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) : ℝ) ≤
        (3 / 4 : ℝ) * a_next := by
      by_cases hle_f : Δ_t ≤ f
      · have hβ_eq : β_t = f := max_eq_left hle_f
        rw [hβ_eq, div_self (Nat.cast_ne_zero.2 (by omega))] at harb_Bt
        have harb0 : arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ (arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) : ℝ) :=
            Nat.one_le_cast.2 (Nat.pos_of_ne_zero hne)
          linarith
        rw [harb0, Nat.cast_zero]
        positivity
      · have hβ_eq : β_t = Δ_t := max_eq_right (le_of_not_ge hle_f)
        rw [hβ_eq] at harb_Bt
        have hf_gt : 3 * rpow < (f : ℝ) := three_mul_rpow_lt_templateSparseParam hα hk
        have hdiv : (Δ_t : ℝ) / (f : ℝ) ≤ ((2 + 1 / 100 : ℝ) * a_t) / (3 * rpow) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.2 hf1) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) Δ_t]
        have h3 : ((2 + 1 / 100 : ℝ) * a_t) / (3 * rpow) = (201 / 300 : ℝ) * a_next := by
          rw [← ha_mul]
          field_simp [hrpow_pos.ne']
          ring
        linarith
    have hcast : (arboricity (G.induce (Xt1 : Set V)) : ℝ) ≤
        ((Δ_t / p : ℕ) : ℝ) + (arboricity (Bt.induce (Xsub : Set ↥(Xt : Set V))) : ℝ) := by
      exact_mod_cast harb_sum
    linarith
  -- Step 6: Weight bound `w(X_t) ≤ 8 * α^(1/k) * w(X_{t+1})` (Observation 4.5).
  have hwt_next : weightSum w Xt ≤ 8 * rpow * weightSum w Xt1 := by
    have hwt_Xt : weightSum w Xt = weightSum wXt Finset.univ :=
      weightSum_coe_sort w Xt
    have hwt_Xt1 : weightSum w Xt1 = weightSum wXt Xsub := by
      let emb : ↥(Xt : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have heq : Xt1 = Xsub.map emb := by
        ext v
        simp only [hmem_Xt1, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨_, hv⟩, h, hEq⟩ => ⟨hEq ▸ hv, hEq ▸ h⟩⟩
      rw [heq, weightSum_map]
      rfl
    have hprop3 : weightSum wXt Finset.univ ≤ 2 * (f : ℝ) * weightSum wXt Xsub := hsparse.2.2.2
    have hwt_Xsub_nn : 0 ≤ weightSum wXt Xsub := weightSum_nonneg (fun v => hw v.1) Xsub
    have hf_le : (f : ℝ) ≤ 4 * rpow := Nat.floor_le (by positivity)
    rw [hwt_Xt, hwt_Xt1]
    nlinarith
  exact ⟨hsub_Xt, harb_next, hwt_next⟩

/-- **Lemma 4.3 / Lemma 1.4 (`lemma:template`, `main.tex:198-200, 502-559`)** together with
**Lemma 4.6 (`lemma:opt-bound`)**: for any graph `G` with `arboricity G ≤ α` (`1 ≤ α`),
nonnegative weights `w : V → ℝ` (`∀ v, 0 ≤ w v`), injective UIDs `uid : V → Fin N`, and integer
`k ≥ 1`, Algorithm 4 (`templateProtocol`) computes an `(8 ^ k * α)`-approximation for MWIS in
`templateRounds n N α k = O(k * (α ^ (1 / k) * log n + log* N))` synchronous `CONGEST` rounds. -/
theorem lemma_template {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N k : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) (hk : 1 ≤ k)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let n := Fintype.card V
    let ℓ := bePartitionRounds n (1 / 100)
    let p := templateArbParam α k
    let C := begPrime p
    let δ_f := beThreshold ((α : ℝ) ^ (1 / (k : ℝ))) (1 / 100)
    let Xk := Finset.univ.filter fun v =>
      (templateProtocol n N α k).run G (fun u => (uid u, w u))
        (templateRounds n N α k) v = true
    ProtocolHasCongestBandwidth (templateProtocol n N α k)
      11 (max (max (max 7 (ℓ * C)) (max 4 (ℓ * (δ_f + 1))))
        (max (max 2 N) (max C (begPrime (δ_f + 1))))) 1 ∧
    templateRounds n N α k ≤
      (k - 1) * (ℓ + (2 * Nat.logStar N + 256 * p + 5) + (2 * (ℓ * (256 * p + 2)) + 2)) +
      (ℓ + (2 * Nat.logStar N + 512 * δ_f + 519) + (2 * (ℓ * (δ_f + 1)) + 2)) ∧
    IsApproxMWIS G w ((8 : ℝ) ^ k * (α : ℝ)) Xk ∧
    weightSum w Finset.univ ≤ (8 : ℝ) ^ k * (α : ℝ) * weightSum w Xk := by
  intro n ℓ p C δ_f Xk
  refine ⟨protocolHasCongestBandwidth_template n N α k, templateRounds_le n N α k, ?_⟩
  let T := templatePhaseRounds n N α k
  let ph := templatePhaseOnSubgraph n N α k
  let x₀ : V → Bool × Fin N × ℝ := fun v => (true, (uid v, w v))
  let Xseq : ℕ → Finset V := fun t =>
    Finset.univ.filter fun v => (seqPhasesInput G T ph x₀ t v).1 = true
  have hsnd : ∀ t v, (seqPhasesInput G T ph x₀ t v).2 = (uid v, w v) := by
    intro t
    induction t with
    | zero => intro v; rfl
    | succ t ih => intro v; exact ih v
  have hinp_eq : ∀ t, seqPhasesInput G T ph x₀ t =
      fun v => (decide (v ∈ Xseq t), (uid v, w v)) := by
    intro t
    funext v
    have h1 : (seqPhasesInput G T ph x₀ t v).1 = decide (v ∈ Xseq t) := by
      cases hb : (seqPhasesInput G T ph x₀ t v).1 <;> simp [Xseq, hb]
    exact Prod.ext h1 (hsnd t v)
  set rpow := (α : ℝ) ^ (1 / (k : ℝ))
  have hαR_ge1 : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.2 hα
  have hrpow_ge1 : (1 : ℝ) ≤ rpow := Real.one_le_rpow hαR_ge1 (by positivity)
  -- Induction across phases `t = 0, ..., k - 1` (Observations 4.4 & 4.5).
  have hphase_inv : ∀ t ≤ k - 1,
      (arboricity (G.induce (Xseq t : Set V)) : ℝ) ≤ templateArbTarget α k t ∧
      weightSum w Finset.univ ≤ (8 * rpow) ^ t * weightSum w (Xseq t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hX0 : Xseq 0 = Finset.univ := by ext v; simp [Xseq, seqPhasesInput, x₀]
      have htarget0 : templateArbTarget α k 0 = (α : ℝ) := by
        unfold templateArbTarget
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        simp [div_self hk_ne]
      rw [hX0, htarget0, pow_zero, one_mul]
      refine ⟨?_, le_rfl⟩
      have h1 : arboricity (G.induce ((Finset.univ : Finset V) : Set V)) ≤ arboricity G :=
        arboricity_induce_le G _
      exact_mod_cast h1.trans harb
    | succ t ih =>
      intro ht
      obtain ⟨harb_t, hwt_t⟩ := ih (by omega)
      have hstep := templatePhase_step G (n := n) (N := N) (α := α) (k := k) (t := t)
        le_rfl hα hk (by omega) uid huid w hw (Xseq t) harb_t
      have hX_succ : Xseq (t + 1) = Finset.univ.filter fun v =>
          v ∈ Xseq t ∧ (ph t).run G (fun u => (decide (u ∈ Xseq t), (uid u, w u))) T v = true := by
        ext v
        simp only [Xseq, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [seqPhasesInput, Bool.and_eq_true, hinp_eq t]
        simp only [decide_eq_true_eq]
      rw [hX_succ]
      refine ⟨hstep.2.1, ?_⟩
      have hpow_nn : (0 : ℝ) ≤ (8 * rpow) ^ t := by positivity
      calc
        weightSum w Finset.univ
          ≤ (8 * rpow) ^ t * weightSum w (Xseq t) := hwt_t
        _ ≤ (8 * rpow) ^ t * (8 * rpow * weightSum w _) :=
            mul_le_mul_of_nonneg_left hstep.2.2 hpow_nn
        _ = (8 * rpow) ^ (t + 1) * weightSum w _ := by rw [pow_succ]; ring
  -- Base phase `t = k - 1`: Algorithm 3 on `G(X_{k-1})` with `a = α ^ (1 / k)`.
  obtain ⟨harb_last, hwt_last⟩ := hphase_inv (k - 1) le_rfl
  let Xlast := Xseq (k - 1)
  have htarget_last : templateArbTarget α k (k - 1) = rpow := by
    unfold templateArbTarget
    have hsub : k - (k - 1) = 1 := by omega
    rw [hsub, Nat.cast_one]
  rw [htarget_last] at harb_last
  let GXlast := G.induce (Xlast : Set V)
  let uidLast : ↥(Xlast : Set V) → Fin N := fun v => uid v.1
  let wLast : ↥(Xlast : Set V) → ℝ := fun v => w v.1
  have hcard_last : Fintype.card ↥(Xlast : Set V) ≤ n :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hfinal := simpleArboricity_spec GXlast hcard_last hrpow_ge1 harb_last
    (by norm_num : (0 : ℝ) < 1 / 100) uidLast (fun u v h => Subtype.ext (huid h)) wLast
  let Xk_sub : Finset ↥(Xlast : Set V) := Finset.univ.filter fun v =>
    (simpleArboricityProtocol n N rpow (1 / 100)).run GXlast (fun u => (uidLast u, wLast u))
      (simpleArboricityRounds n N rpow (1 / 100)) v = true
  have hmem_Xk : ∀ v : V, v ∈ Xk ↔ ∃ hv : v ∈ Xlast, ⟨v, hv⟩ ∈ Xk_sub := by
    intro v
    simp only [Xk, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [templateProtocol, templateRounds, BroadcastProtocol.seq_run,
      BroadcastProtocol.mapOutput_run]
    have hpre :
        ((seqPhases T ph).comapInput fun p : Fin N × ℝ => (true, p)).run G
          (fun u => (uid u, w u)) ((k - 1) * T) =
        fun u => (decide (u ∈ Xlast), (uid u, w u)) := by
      funext u
      rw [BroadcastProtocol.comapInput_run]
      have hcomp : (fun p : Fin N × ℝ => (true, p)) ∘ (fun z : V => (uid z, w z)) = x₀ := rfl
      rw [hcomp, seqPhases_run G (templatePhaseRounds_pos n N α k) ph x₀ (k - 1) u, hinp_eq (k - 1)]
    rw [hpre]
    by_cases hv : v ∈ Xlast
    · have hind := onInducedSubgraph_run (simpleArboricityProtocol n N rpow (1 / 100)) G Xlast
        (fun u => (uid u, w u)) (simpleArboricityRounds n N rpow (1 / 100)) ⟨v, hv⟩
      rw [hind]
      simp only [Bool.true_and, Xk_sub, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
    · have hst := (onInducedSubgraph_state (simpleArboricityProtocol n N rpow (1 / 100)) G Xlast
        (fun u => (uid u, w u)) (simpleArboricityRounds n N rpow (1 / 100))).1 v
      have h1 : ((onInducedSubgraph (simpleArboricityProtocol n N rpow (1 / 100))).run G
          (fun u => (decide (u ∈ Xlast), (uid u, w u)))
          (simpleArboricityRounds n N rpow (1 / 100)) v).1 = false := by
        rw [BroadcastProtocol.run]
        exact hst.trans (decide_eq_false hv)
      change (((onInducedSubgraph (simpleArboricityProtocol n N rpow (1 / 100))).run G
          (fun u => (decide (u ∈ Xlast), (uid u, w u)))
          (simpleArboricityRounds n N rpow (1 / 100)) v).1 && _) = true ↔ _
      rw [h1]
      simp [hv]
  have hXk_ind : G.IsIndepSet (Xk : Set V) := by
    intro u hu v hv hne huv
    obtain ⟨huL, hu'⟩ := (hmem_Xk u).1 hu
    obtain ⟨hvL, hv'⟩ := (hmem_Xk v).1 hv
    exact hfinal.2.2.1.1 hu' hv' (fun h => hne (congrArg Subtype.val h)) huv
  have hwt_Xk : weightSum w Xk = weightSum wLast Xk_sub := by
    let emb : ↥(Xlast : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : Xk = Xk_sub.map emb := by
      ext v
      simp only [hmem_Xk, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨_, hv⟩, h, hEq⟩ => ⟨hEq ▸ hv, hEq ▸ h⟩⟩
    rw [heq, weightSum_map]
    rfl
  have hwt_Xlast : weightSum w Xlast = weightSum wLast Finset.univ :=
    weightSum_coe_sort w Xlast
  have hδf_le : (δ_f : ℝ) ≤ (2 + 1 / 100 : ℝ) * rpow := Nat.floor_le (by positivity)
  have hwt_Xk_nn : 0 ≤ weightSum w Xk := weightSum_nonneg hw Xk
  have hwt_last_step : weightSum w Xlast ≤ 8 * rpow * weightSum w Xk := by
    have h1 : weightSum w Xlast ≤ 2 * (δ_f : ℝ) * weightSum w Xk := by
      rw [hwt_Xlast, hwt_Xk]; exact hfinal.2.2.2
    nlinarith
  have hwt_total : weightSum w Finset.univ ≤ (8 : ℝ) ^ k * (α : ℝ) * weightSum w Xk := by
    have hpow_eq : (8 * rpow) ^ k = (8 : ℝ) ^ k * (α : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast rpow k]
      dsimp only [rpow]
      rw [← Real.rpow_mul (Nat.cast_nonneg α),
        one_div_mul_cancel (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
    have hpow_nn : (0 : ℝ) ≤ (8 * rpow) ^ (k - 1) := by positivity
    calc
      weightSum w Finset.univ
        ≤ (8 * rpow) ^ (k - 1) * weightSum w Xlast := hwt_last
      _ ≤ (8 * rpow) ^ (k - 1) * (8 * rpow * weightSum w Xk) :=
          mul_le_mul_of_nonneg_left hwt_last_step hpow_nn
      _ = (8 * rpow) ^ (k - 1 + 1) * weightSum w Xk := by rw [pow_succ]; ring
      _ = (8 * rpow) ^ k * weightSum w Xk := by rw [Nat.sub_add_cancel hk]
      _ = (8 : ℝ) ^ k * (α : ℝ) * weightSum w Xk := by rw [hpow_eq]
  exact ⟨⟨hXk_ind, (optMWIS_le_weightSum_univ G hw).trans hwt_total⟩, hwt_total⟩

end Algorithm4

end Papers.arxiv_2402_09011
