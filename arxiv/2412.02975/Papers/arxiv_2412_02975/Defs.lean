module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-Layer Transformer Lower Bounds (`arXiv:2412.02975`)

This module defines the mathematical objects of Lijie Chen, Binghui Peng, and Hongxun Wu,
*"Theoretical limitations of multi-layer Transformer"* (`arXiv:2412.02975`):

- **Parameters** (§2.2, §4.1): `sqrtK`, `paramK`, `paramM`, `paramNStep`, `paramN`, `paramX`,
  `deltaExp`, `paramDelta`, `paramTheta` (Eqs. `eq:parameter1`–`eq:def-delta`).
- **$L$-Sequential Function Composition** (Definition 2.1, `def:composition`): `SeqCompParams`,
  `SeqCompInput`, `partialComp`, and `seqComp`.
- **Autoregressive Communication Model** (§3, Constructions 1–2): `ARState`,
  `AutoregressiveProtocol`, state evolution, transcripts, locality, and indistinguishability
  propagation.
- **Finite-Precision Transformer Architecture** (§2.1, Appendix A–B): `toFixed`, `fromFixed`,
  `AttentionHead`, `TransformerLayer`, `Transformer`, `NonUniformTransformer`, decoder/encoder
  and Chain-of-Thought evaluation, and block-wise prompt encodings for $L$-`FuncComp`.
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Parameters (Eqs. `eq:parameter1`–`eq:def-delta`) -/

/-- The exact integer square root `√K = (B * L)^4 * 8^(L^2)` of the paper parameter `K`
(`eq:parameter1`), where `B = H * d * p`. -/
def sqrtK (L B : ℕ) : ℕ :=
  (B * L) ^ 4 * 8 ^ (L ^ 2)

/-- The paper parameter `K = (B * L)^8 * 8^(2 * L^2) = (sqrtK L B)^2` (`eq:parameter1`). -/
def paramK (L B : ℕ) : ℕ :=
  (sqrtK L B) ^ 2

/-- The base domain size `m = K^(∑_{i=0}^{L-1} 8^i + 1)` (`eq:parameter1`). -/
def paramM (L B : ℕ) : ℕ :=
  (paramK L B) ^ ((∑ i ∈ Finset.range L, 8 ^ i) + 1)

/-- The step size `n_ℓ = K^(4 * 8^(L - ℓ - 1))` for `1 ≤ ℓ ≤ L - 1` (`eq:parameter1`). -/
def paramNStep (L B ℓ : ℕ) : ℕ :=
  (paramK L B) ^ (4 * 8 ^ (L - ℓ - 1))

/-- The cumulative domain size `N_ℓ = m * ∏_{j=1}^ℓ n_j` for `0 ≤ ℓ ≤ L - 1` (`eq:parameter2`). -/
def paramN (L B ℓ : ℕ) : ℕ :=
  paramM L B * ∏ j ∈ Finset.Icc 1 ℓ, paramNStep L B j

/-- The subset size parameter `x_ℓ = K^(8^(L - ℓ - 1))` for `0 ≤ ℓ ≤ L - 1` (`eq:parameter3`). -/
def paramX (L B ℓ : ℕ) : ℕ :=
  (paramK L B) ^ (8 ^ (L - ℓ - 1))

/-- The exponent of `2` in `Δ_ℓ = 2^(4 √K (x_0 ⋯ x_{ℓ-2}) (n_1 ⋯ n_{L-1}))` (`eq:def-delta`). -/
def deltaExp (L B ℓ : ℕ) : ℕ :=
  4 * sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
    (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)

/-- The entropy loss parameter `Δ_ℓ = 2^(deltaExp L B ℓ)` for `2 ≤ ℓ ≤ L` (`eq:def-delta`). -/
def paramDelta (L B ℓ : ℕ) : ℕ :=
  2 ^ (deltaExp L B ℓ)

/-- The cover size threshold `Θ_ℓ = 8^(-L*ℓ) (x_0 ⋯ x_ℓ) (n_1 ⋯ n_{ℓ-1})` (`eq:def-delta`).
Exact integer division holds for `1 ≤ ℓ ≤ L - 1` because `8^(L*ℓ) ∣ K ∣ x_ℓ`. -/
def paramTheta (L B ℓ : ℕ) : ℕ :=
  ((∏ j ∈ Finset.range (ℓ + 1), paramX L B j) *
    (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j)) / 8 ^ (L * ℓ)

theorem paramK_eq (L B : ℕ) : paramK L B = (B * L) ^ 8 * 8 ^ (2 * L ^ 2) := by
  unfold paramK sqrtK
  rw [mul_pow, ← pow_mul, ← pow_mul]
  congr 1
  ring_nf

theorem paramK_eq_sq (L B : ℕ) : paramK L B = (sqrtK L B) ^ 2 := by rfl

theorem sqrtK_eq (L B : ℕ) : sqrtK L B = (B * L) ^ 4 * 8 ^ (L ^ 2) := by rfl

theorem paramM_eq (L B : ℕ) :
    paramM L B = (paramK L B) ^ ((∑ i ∈ Finset.range L, 8 ^ i) + 1) := by rfl

theorem paramNStep_eq (L B ℓ : ℕ) :
    paramNStep L B ℓ = (paramK L B) ^ (4 * 8 ^ (L - ℓ - 1)) := by rfl

theorem paramN_eq (L B ℓ : ℕ) :
    paramN L B ℓ = paramM L B * ∏ j ∈ Finset.Icc 1 ℓ, paramNStep L B j := by rfl

theorem paramX_eq (L B ℓ : ℕ) :
    paramX L B ℓ = (paramK L B) ^ (8 ^ (L - ℓ - 1)) := by rfl

theorem deltaExp_eq (L B ℓ : ℕ) :
    deltaExp L B ℓ =
      4 * sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by rfl

theorem paramDelta_eq (L B ℓ : ℕ) : paramDelta L B ℓ = 2 ^ (deltaExp L B ℓ) := by rfl

theorem paramTheta_eq (L B ℓ : ℕ) :
    paramTheta L B ℓ =
      ((∏ j ∈ Finset.range (ℓ + 1), paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j)) / 8 ^ (L * ℓ) := by rfl

theorem sqrtK_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) : 0 < sqrtK L B := by
  unfold sqrtK
  positivity

theorem paramK_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) : 0 < paramK L B := by
  unfold paramK
  exact pow_pos (sqrtK_pos hL hB) 2

theorem paramM_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) : 0 < paramM L B := by
  unfold paramM
  exact pow_pos (paramK_pos hL hB) _

theorem paramNStep_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (ℓ : ℕ) : 0 < paramNStep L B ℓ := by
  unfold paramNStep
  exact pow_pos (paramK_pos hL hB) _

theorem paramN_zero (L B : ℕ) : paramN L B 0 = paramM L B := by
  simp [paramN]

theorem paramN_succ (L B ℓ : ℕ) :
    paramN L B (ℓ + 1) = paramN L B ℓ * paramNStep L B (ℓ + 1) := by
  unfold paramN
  have hmem : ℓ + 1 ∉ Finset.Icc 1 ℓ := by simp
  have hIcc : Finset.Icc 1 (ℓ + 1) = insert (ℓ + 1) (Finset.Icc 1 ℓ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert hmem]
  ring

theorem paramN_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (ℓ : ℕ) : 0 < paramN L B ℓ := by
  induction ℓ with
  | zero => rw [paramN_zero]; exact paramM_pos hL hB
  | succ k ih => rw [paramN_succ]; exact Nat.mul_pos ih (paramNStep_pos hL hB _)

theorem paramX_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (ℓ : ℕ) : 0 < paramX L B ℓ := by
  unfold paramX
  exact pow_pos (paramK_pos hL hB) _

theorem paramDelta_pos (L B ℓ : ℕ) : 0 < paramDelta L B ℓ := by
  unfold paramDelta
  exact pow_pos (by norm_num) _

/-! ## Sequential Function Composition (Definition 2.1, `def:composition`) -/

/-- Parameter tuple `(m, n_1, ..., n_{L-1})` for the `L`-sequential function composition task
`L-FuncComp` (Definition 2.1, `def:composition`). -/
@[ext]
structure SeqCompParams (L : ℕ) where
  /-- Base domain size `m = N_0`. -/
  m : ℕ
  /-- Query step sizes `n_1, ..., n_{L-1}` (indexed `0 .. L - 2`). -/
  nStep : Fin (L - 1) → ℕ
  /-- Positivity of `m`. -/
  hm : 0 < m
  /-- Positivity of every `n_ℓ`. -/
  hnStep : ∀ i, 0 < nStep i

namespace SeqCompParams

/-- Cumulative domain sizes `N_0 = m`, `N_{k+1} = N_k * n_{k+1}` (`eq:parameter2`). -/
@[expose] def N {L : ℕ} (P : SeqCompParams L) : ℕ → ℕ
  | 0 => P.m
  | k + 1 => if h : k < L - 1 then P.N k * P.nStep ⟨k, h⟩ else P.N k

@[simp]
theorem N_zero {L : ℕ} (P : SeqCompParams L) : P.N 0 = P.m := rfl

theorem N_succ {L : ℕ} (P : SeqCompParams L) {k : ℕ} (hk : k < L - 1) :
    P.N (k + 1) = P.N k * P.nStep ⟨k, hk⟩ := by
  simp [N, hk]

theorem N_pos {L : ℕ} (P : SeqCompParams L) (k : ℕ) : 0 < P.N k := by
  induction k with
  | zero => exact P.hm
  | succ k ih =>
    unfold N
    split_ifs with h
    · exact Nat.mul_pos ih (P.hnStep ⟨k, h⟩)
    · exact ih

/-- Canonical bijection `Fin (N_k) × Fin (n_{k+1}) ≃ Fin (N_{k+1})` implementing the pairing
`(i_{k+1}, w_{k+1}) ↦ [N_{k+1}]` in `eq:function`. -/
def pairIdx {L : ℕ} (P : SeqCompParams L) (k : ℕ) (hk : k < L - 1) :
    Fin (P.N k) × Fin (P.nStep ⟨k, hk⟩) ≃ Fin (P.N (k + 1)) :=
  finProdFinEquiv.trans (finCongr (P.N_succ hk).symm)

/-- The query domain `A_{-1} = [n_1] × ⋯ × [n_{L-1}]`. -/
abbrev Query {L : ℕ} (P : SeqCompParams L) : Type :=
  ∀ i : Fin (L - 1), Fin (P.nStep i)

theorem card_query_eq {L : ℕ} (P : SeqCompParams L) :
    Fintype.card P.Query = ∏ r : Fin (L - 1), P.nStep r := by
  simp [Query, Fintype.card_pi, Fintype.card_fin]

/-- The input domain `A_i` of each of the `L + 2` players, ordered as
`0 ↦ player -1` (query `w`), `1 ↦ player 0` (`z_0 ∈ [m]`), and
`k + 2 ↦ player (k + 1)` (`z_{k+1} : [N_k] → [N_k]`) for `0 ≤ k < L`. -/
@[expose] def PlayerInput {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) : Type :=
  match i.val with
  | 0 => P.Query
  | 1 => Fin P.m
  | k + 2 => Fin (P.N k) → Fin (P.N k)

instance instFintypePlayerInput {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) :
    Fintype (P.PlayerInput i) := by
  unfold PlayerInput
  cases hi : i.val with
  | zero => infer_instance
  | succ j =>
    cases j with
    | zero => infer_instance
    | succ k => infer_instance

instance instDecidableEqPlayerInput {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) :
    DecidableEq (P.PlayerInput i) := by
  unfold PlayerInput
  cases hi : i.val with
  | zero => infer_instance
  | succ j =>
    cases j with
    | zero => infer_instance
    | succ k => infer_instance

instance instNonemptyPlayerInput {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) :
    Nonempty (P.PlayerInput i) := by
  unfold PlayerInput
  cases hi : i.val with
  | zero => exact ⟨fun j ↦ ⟨0, P.hnStep j⟩⟩
  | succ j =>
    cases j with
    | zero => exact ⟨⟨0, P.hm⟩⟩
    | succ k => exact ⟨fun _ ↦ ⟨0, P.N_pos k⟩⟩

/-- Full input assignment `(w, z_0, z_1, ..., z_L)` across all `L + 2` players. -/
abbrev FullInput {L : ℕ} (P : SeqCompParams L) : Type :=
  ∀ i : Fin (L + 2), P.PlayerInput i

/-- Extract the query `w = z_{-1}` from a full input assignment. -/
def getQuery {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) : P.Query :=
  x ⟨0, by omega⟩

/-- Extract `z_0 ∈ [m]` from a full input assignment. -/
def getZ0 {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) : Fin P.m :=
  x ⟨1, by omega⟩

/-- Extract `z_{k+1} : [N_k] → [N_k]` (`0 ≤ k < L`) from a full input assignment. -/
def getFn {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) (k : ℕ) (hk : k < L) :
    Fin (P.N k) → Fin (P.N k) :=
  x ⟨k + 2, by omega⟩

theorem getQuery_eq {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) :
    P.getQuery x = x ⟨0, by omega⟩ := by rfl

theorem getZ0_eq {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) :
    P.getZ0 x = x ⟨1, by omega⟩ := by rfl

theorem getFn_eq {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) (k : ℕ) (hk : k < L) :
    P.getFn x k hk = x ⟨k + 2, by omega⟩ := by rfl

/-- Partial composition value `i_ℓ(w, z_0, ..., z_ℓ) ∈ [N_{ℓ-1}]` (`0 ≤ ℓ ≤ L`) from
Definition 2.1 (`eq:function`). -/
def partialComp {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) :
    (ℓ : ℕ) → ℓ ≤ L → Fin (P.N (ℓ - 1))
  | 0, _ => P.getZ0 x
  | 1, h => P.getFn x 0 h (P.getZ0 x)
  | k + 2, h =>
    let prev : Fin (P.N k) := P.partialComp x (k + 1) (by omega)
    let wk : Fin (P.nStep ⟨k, by omega⟩) := P.getQuery x ⟨k, by omega⟩
    P.getFn x (k + 1) (by omega) (P.pairIdx k (by omega) (prev, wk))

@[simp]
theorem partialComp_zero {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) :
    P.partialComp x 0 (Nat.zero_le L) = P.getZ0 x := by
  conv_lhs => unfold partialComp

@[simp]
theorem partialComp_one {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) (h : 1 ≤ L) :
    P.partialComp x 1 h = P.getFn x 0 h (P.getZ0 x) := by
  conv_lhs => unfold partialComp

theorem partialComp_succ_succ {L : ℕ} (P : SeqCompParams L) (x : P.FullInput)
    (k : ℕ) (h : k + 2 ≤ L) :
    P.partialComp x (k + 2) h =
      P.getFn x (k + 1) (by omega)
        (P.pairIdx k (by omega) (P.partialComp x (k + 1) (by omega),
          P.getQuery x ⟨k, by omega⟩)) := by
  conv_lhs => unfold partialComp

/-- The `L`-sequential function composition output `L-FuncComp(w, z_0, ..., z_L) = i_L`
(Definition 2.1, `def:composition`). -/
def seqComp {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) : Fin (P.N (L - 1)) :=
  P.partialComp x L le_rfl

theorem seqComp_eq_partialComp {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) :
    P.seqComp x = P.partialComp x L le_rfl := by rfl

/-- Partial composition `i_ℓ` depends only on `z_0, ..., z_ℓ` and the first `ℓ - 1` query
coordinates `w_1, ..., w_{ℓ-1}`. -/
theorem partialComp_eq_of_agree {L : ℕ} (P : SeqCompParams L) (x y : P.FullInput)
    (ℓ : ℕ) (hℓ : ℓ ≤ L)
    (hz : ∀ j : Fin (L + 2), 1 ≤ j.val → j.val ≤ ℓ + 1 → x j = y j)
    (hw : ∀ r : Fin (L - 1), r.val + 1 < ℓ → P.getQuery x r = P.getQuery y r) :
    P.partialComp x ℓ hℓ = P.partialComp y ℓ hℓ := by
  induction ℓ with
  | zero =>
    exact hz ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  | succ n ih =>
    cases n with
    | zero =>
      rw [partialComp_one, partialComp_one]
      have h0 : P.getZ0 x = P.getZ0 y :=
        hz ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have h1 : P.getFn x 0 hℓ = P.getFn y 0 hℓ :=
        hz ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [h0, h1]
    | succ k =>
      rw [partialComp_succ_succ, partialComp_succ_succ]
      have hprev := ih (by omega)
        (fun j h1 h2 ↦ hz j h1 (by omega))
        (fun r hr ↦ hw r (by omega))
      have hwk : P.getQuery x ⟨k, by omega⟩ = P.getQuery y ⟨k, by omega⟩ :=
        hw ⟨k, by omega⟩ (by dsimp only; omega)
      have hfn : P.getFn x (k + 1) (by omega) = P.getFn y (k + 1) (by omega) :=
        hz ⟨k + 3, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [hprev, hwk, hfn]

/-- Number of prompt tokens `m_{(i)}` assigned to player `i ∈ {-1, 0, 1, ..., L}`
(Construction 2, §3): `1` for players `-1` and `0`, and `N_{k}` for player `k + 1`. -/
@[expose] def tokenCount {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | k + 2 => P.N k

theorem tokenCount_pos {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) :
    0 < P.tokenCount i := by
  unfold tokenCount
  cases hi : i.val with
  | zero => norm_num
  | succ j =>
    cases j with
    | zero => norm_num
    | succ k => exact P.N_pos k

theorem tokenCount_zero {L : ℕ} (P : SeqCompParams L) :
    P.tokenCount ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl

theorem tokenCount_one {L : ℕ} (P : SeqCompParams L) :
    P.tokenCount ⟨1, by omega⟩ = 1 := rfl

theorem tokenCount_add_two {L : ℕ} (P : SeqCompParams L) (k : ℕ) (hk : k + 2 < L + 2) :
    P.tokenCount ⟨k + 2, hk⟩ = P.N k := rfl

theorem tokenCount_of_val_zero {L : ℕ} (P : SeqCompParams L) {i : Fin (L + 2)} (hi : i.val = 0) :
    P.tokenCount i = 1 := by
  simp [tokenCount, hi]

theorem tokenCount_of_val_one {L : ℕ} (P : SeqCompParams L) {i : Fin (L + 2)} (hi : i.val = 1) :
    P.tokenCount i = 1 := by
  simp [tokenCount, hi]

theorem tokenCount_of_val_add_two {L : ℕ} (P : SeqCompParams L) {i : Fin (L + 2)} {k : ℕ}
    (hi : i.val = k + 2) : P.tokenCount i = P.N k := by
  simp [tokenCount, hi]

/-- Total number of prompt tokens `N_{L-1} + ⋯ + N_0 + 2` describing an instance of
`L-FuncComp`. -/
def promptLen {L : ℕ} (P : SeqCompParams L) : ℕ :=
  ∑ i : Fin (L + 2), P.tokenCount i

theorem promptLen_eq {L : ℕ} (P : SeqCompParams L) :
    P.promptLen = (∑ k : Fin L, P.N k.val) + 2 := by
  unfold promptLen
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [tokenCount, Fin.val_zero, Fin.val_succ]
  omega

/-- The canonical parameter choice from `eq:parameter1` and `eq:parameter2` for `L ≥ 1, B ≥ 1`. -/
@[expose] def canonical (L B : ℕ) (hL : 1 ≤ L) (hB : 1 ≤ B) : SeqCompParams L where
  m := paramM L B
  nStep i := paramNStep L B (i.val + 1)
  hm := paramM_pos hL hB
  hnStep i := paramNStep_pos hL hB (i.val + 1)

theorem canonical_m {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    (canonical L B hL hB).m = paramM L B := rfl

theorem canonical_nStep {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (i : Fin (L - 1)) :
    (canonical L B hL hB).nStep i = paramNStep L B (i.val + 1) := rfl

theorem canonical_N {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) {k : ℕ} (hk : k ≤ L - 1) :
    (canonical L B hL hB).N k = paramN L B k := by
  induction k with
  | zero => simp [canonical, paramN_zero]
  | succ j ih =>
    rw [N_succ _ (by omega), ih (by omega), paramN_succ]
    rfl

theorem promptLen_eq_sum_tokenCount {L : ℕ} (P : SeqCompParams L) :
    P.promptLen = ∑ i : Fin (L + 2), P.tokenCount i := by rfl

end SeqCompParams

/-! ## Autoregressive Communication Model (§3, Constructions 1–2) -/

/-- The information state type `X_i^{(ℓ)}` collected by player `i` after `ℓ` epochs of
autoregressive communication with `B` message bits per token and `tokenCount i` tokens
(Construction 1, §3). -/
@[expose] def ARState {N : ℕ} (B : ℕ) (tokenCount : Fin N → ℕ)
    (Input : Fin N → Type*) (i : Fin N) : ℕ → Type _
  | 0 => Input i
  | ℓ + 1 =>
    ARState B tokenCount Input i ℓ ×
      ((j : {j : Fin N // i < j}) → Fin (2 * B * tokenCount i) → Bool)

/-- A deterministic `L`-epoch, `B`-message-bits-per-token autoregressive communication protocol
among `N` ordered players (`0` is the output player, corresponding to player `-1` in §3;
player `j > i` sends `2 B m_{(i)}` bits to player `i` in each epoch and forgets messages
received from smaller-indexed players). -/
structure AutoregressiveProtocol (N L B : ℕ) [NeZero N]
    (tokenCount : Fin N → ℕ) (Input : Fin N → Type*) (Output : Type*) where
  /-- Message function `Π_{j,i}^{(ℓ+1)}` computed by player `j > i` from `X_i^{(ℓ)}` and
  `X_j^{(ℓ)}`. -/
  msg : (ℓ : Fin L) → (i j : Fin N) → i < j →
    ARState B tokenCount Input i ℓ.val →
    ARState B tokenCount Input j ℓ.val →
    (Fin (2 * B * tokenCount i) → Bool)
  /-- Final output produced by player `0` from `X_0^{(L)}`. -/
  output : ARState B tokenCount Input 0 L → Output

namespace AutoregressiveProtocol

variable {N L B : ℕ} [NeZero N] {tokenCount : Fin N → ℕ}
  {Input : Fin N → Type*} {Output : Type*}

/-- Information state `X_i^{(ℓ)}` of player `i` after `ℓ` epochs (`ℓ ≤ L`) on input `x`. -/
def state (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) : (ℓ : ℕ) → ℓ ≤ L → (i : Fin N) → ARState B tokenCount Input i ℓ
  | 0, _, i => x i
  | ℓ + 1, h, i =>
    (P.state x ℓ (by omega) i,
      fun ⟨j, hij⟩ ↦
        P.msg ⟨ℓ, h⟩ i j hij (P.state x ℓ (by omega) i) (P.state x ℓ (by omega) j))

/-- Transcript `Π_{j,i}^{(ℓ+1)}(x)` sent from player `j` to player `i` (`i < j`) at epoch
`ℓ + 1` (`ℓ : Fin L`). -/
def transcript (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) (ℓ : Fin L) (i j : Fin N) (hij : i < j) :
    Fin (2 * B * tokenCount i) → Bool :=
  P.msg ℓ i j hij (P.state x ℓ.val (Nat.le_of_lt ℓ.isLt) i)
    (P.state x ℓ.val (Nat.le_of_lt ℓ.isLt) j)

/-- Output of the protocol on input `x`. -/
def eval (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) : Output :=
  P.output (P.state x L le_rfl 0)

/-- The protocol solves the function `f`. -/
def Solves (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (f : (∀ i, Input i) → Output) : Prop :=
  ∀ x, P.eval x = f x

@[simp]
theorem state_zero (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) (i : Fin N) :
    P.state x 0 (Nat.zero_le L) i = x i := by
  conv_lhs => unfold state

theorem state_succ (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) (ℓ : ℕ) (h : ℓ + 1 ≤ L) (i : Fin N) :
    P.state x (ℓ + 1) h i =
      (P.state x ℓ (by omega) i, fun ⟨j, hij⟩ ↦ P.transcript x ⟨ℓ, h⟩ i j hij) := by
  conv_lhs => unfold state
  rfl

theorem transcript_eq (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) (ℓ : Fin L) (i j : Fin N) (hij : i < j) :
    P.transcript x ℓ i j hij =
      P.msg ℓ i j hij (P.state x ℓ.val (Nat.le_of_lt ℓ.isLt) i)
        (P.state x ℓ.val (Nat.le_of_lt ℓ.isLt) j) := by rfl

theorem eval_eq (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (x : ∀ i, Input i) : P.eval x = P.output (P.state x L le_rfl 0) := by rfl

theorem solves_iff (P : AutoregressiveProtocol N L B tokenCount Input Output)
    (f : (∀ i, Input i) → Output) : P.Solves f ↔ ∀ x, P.eval x = f x := by rfl

/-- **Locality / Forgetfulness**: player `i`'s state after `ℓ` epochs depends only on inputs
of players `k ≥ i` (§4.1). -/
theorem state_eq_of_eq_ge (P : AutoregressiveProtocol N L B tokenCount Input Output)
    {x y : ∀ i, Input i} (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : Fin N)
    (hxy : ∀ k : Fin N, i ≤ k → x k = y k) :
    P.state x ℓ hℓ i = P.state y ℓ hℓ i := by
  induction ℓ generalizing i with
  | zero => exact hxy i le_rfl
  | succ r ih =>
    rw [state_succ, state_succ]
    refine Prod.ext (ih (by omega) i hxy) ?_
    funext ⟨j, hij⟩
    dsimp only [transcript]
    have hi := ih (by omega) i hxy
    have hj := ih (by omega) j (fun k hk ↦ hxy k (le_trans (le_of_lt hij) hk))
    rw [hi, hj]

/-- Transcript `Π_{j,i}^{(ℓ+1)}` depends only on inputs of players `k ≥ i` (§4.1). -/
theorem transcript_eq_of_eq_ge (P : AutoregressiveProtocol N L B tokenCount Input Output)
    {x y : ∀ i, Input i} (ℓ : Fin L) (i j : Fin N) (hij : i < j)
    (hxy : ∀ k : Fin N, i ≤ k → x k = y k) :
    P.transcript x ℓ i j hij = P.transcript y ℓ i j hij := by
  unfold transcript
  rw [P.state_eq_of_eq_ge ℓ.val (Nat.le_of_lt ℓ.isLt) i hxy,
      P.state_eq_of_eq_ge ℓ.val (Nat.le_of_lt ℓ.isLt) j
        (fun k hk ↦ hxy k (le_trans (le_of_lt hij) hk))]

/-- **Indistinguishability Propagation**: if `x` and `y` agree on players `r` with `i ≤ r < c`,
and all messages from players `j ≥ c` to players `r ∈ [i, c)` during the first `ℓ` epochs agree
on `x` and `y`, then every player `r ∈ [i, c)` has the exact same information state after `ℓ`
epochs on `x` and `y`. -/
theorem state_eq_of_transcript_eq (P : AutoregressiveProtocol N L B tokenCount Input Output)
    {x y : ∀ k, Input k} (c : ℕ) (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : Fin N)
    (hxy : ∀ r : Fin N, i ≤ r → r.val < c → x r = y r)
    (htr : ∀ (ℓ' : Fin L), ℓ'.val < ℓ → ∀ (r j : Fin N) (hrj : r < j),
      i ≤ r → r.val < c → c ≤ j.val → P.transcript x ℓ' r j hrj = P.transcript y ℓ' r j hrj) :
    ∀ r : Fin N, i ≤ r → r.val < c → P.state x ℓ hℓ r = P.state y ℓ hℓ r := by
  induction ℓ with
  | zero =>
    intro r hir hrc
    exact hxy r hir hrc
  | succ s ih =>
    intro r hir hrc
    have ih' := ih (by omega) (fun ℓ' hℓ' ↦ htr ℓ' (by omega))
    rw [state_succ, state_succ]
    refine Prod.ext (ih' r hir hrc) ?_
    funext ⟨j, hrj⟩
    dsimp only
    by_cases hjc : j.val < c
    · dsimp only [transcript]
      rw [ih' r hir hrc, ih' j (le_trans hir (le_of_lt hrj)) hjc]
    · exact htr ⟨s, hℓ⟩ (by simp) r j hrj hir hrc (Nat.le_of_not_lt hjc)

end AutoregressiveProtocol

/-! ## Finite-Precision Transformer Architecture (§2.1, Appendix A–B) -/

/-- Signed `p`-bit fixed-point quantization with `f` fractional bits (`⌊x * 2^f⌋ mod 2^p`). -/
noncomputable def toFixed (p f : ℕ) (x : ℝ) : ZMod (2 ^ p) :=
  ((⌊x * (2 : ℝ) ^ f⌋ : ℤ) : ZMod (2 ^ p))

/-- Decoding a signed `p`-bit fixed-point number back to `ℝ`. -/
noncomputable def fromFixed (p f : ℕ) (z : ZMod (2 ^ p)) : ℝ :=
  (z.valMinAbs : ℝ) / (2 : ℝ) ^ f

/-- A uniform (position-independent) attention head with `H` heads and head dimension `d`
(§2.1, Eqs. `eq:attention1`–`eq:attention2`). -/
structure AttentionHead (H d : ℕ) where
  /-- Query projection `Q ∈ ℝ^{d × (Hd)}`. -/
  Q : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Key projection `K ∈ ℝ^{d × (Hd)}`. -/
  K : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Value projection `V ∈ ℝ^{d × (Hd)}`. -/
  V : Matrix (Fin d) (Fin (H * d)) ℝ

/-- A position-dependent attention head for sequence length `n` (Appendix B, §B). -/
structure NonUniformAttentionHead (n H d : ℕ) where
  /-- Position-dependent query projection `Q_r ∈ ℝ^{d × (Hd)}`. -/
  Q : Fin n → Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Position-dependent key projection `K_t ∈ ℝ^{d × (Hd)}`. -/
  K : Fin n → Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Position-dependent value projection `V_t ∈ ℝ^{d × (Hd)}`. -/
  V : Fin n → Matrix (Fin d) (Fin (H * d)) ℝ

/-- Lift a uniform attention head to a position-dependent head of sequence length `n`. -/
def AttentionHead.toNonUniform {H d : ℕ} (head : AttentionHead H d) (n : ℕ) :
    NonUniformAttentionHead n H d where
  Q _ := head.Q
  K _ := head.K
  V _ := head.V

/-- A uniform Transformer layer: `H` attention heads followed by a position-wise MLP
`g(x_prev, y_attn)` (capturing residual connections, LayerNorm, and MoE layers per §2.1). -/
structure TransformerLayer (H d : ℕ) where
  /-- The `H` attention heads. -/
  heads : Fin H → AttentionHead H d
  /-- Position-wise MLP combining previous embedding and attention output. -/
  mlp : (Fin (H * d) → ℝ) → (Fin (H * d) → ℝ) → (Fin (H * d) → ℝ)

/-- A position-dependent Transformer layer for sequence length `n` (Appendix B). -/
structure NonUniformTransformerLayer (n H d : ℕ) where
  /-- The `H` position-dependent attention heads. -/
  heads : Fin H → NonUniformAttentionHead n H d
  /-- Position-dependent MLP combining previous embedding and attention output. -/
  mlp : Fin n → (Fin (H * d) → ℝ) → (Fin (H * d) → ℝ) → (Fin (H * d) → ℝ)

/-- Lift a uniform Transformer layer to a position-dependent layer of sequence length `n`. -/
def TransformerLayer.toNonUniform {H d : ℕ} (layer : TransformerLayer H d) (n : ℕ) :
    NonUniformTransformerLayer n H d where
  heads h := (layer.heads h).toNonUniform n
  mlp _ := layer.mlp

/-- An `L`-layer uniform `p`-bit precision Transformer (`f` fractional bits) with `H` heads
and head dimension `d` (§2.1). -/
structure Transformer (L H d p f : ℕ) where
  /-- The `L` layers of the Transformer. -/
  layers : Fin L → TransformerLayer H d

/-- An `L`-layer position-dependent `p`-bit precision Transformer for sequence length `n`. -/
structure NonUniformTransformer (n L H d p f : ℕ) where
  /-- The `L` position-dependent layers. -/
  layers : Fin L → NonUniformTransformerLayer n H d

/-- Lift a uniform Transformer to a position-dependent Transformer of sequence length `n`. -/
def Transformer.toNonUniform {L H d p f : ℕ} (T : Transformer L H d p f) (n : ℕ) :
    NonUniformTransformer n L H d p f where
  layers ℓ := (T.layers ℓ).toNonUniform n

theorem AttentionHead.toNonUniform_Q {H d : ℕ} (head : AttentionHead H d) (n : ℕ) (r : Fin n) :
    (head.toNonUniform n).Q r = head.Q := by rfl

theorem AttentionHead.toNonUniform_K {H d : ℕ} (head : AttentionHead H d) (n : ℕ) (t : Fin n) :
    (head.toNonUniform n).K t = head.K := by rfl

theorem AttentionHead.toNonUniform_V {H d : ℕ} (head : AttentionHead H d) (n : ℕ) (t : Fin n) :
    (head.toNonUniform n).V t = head.V := by rfl

theorem TransformerLayer.toNonUniform_heads {H d : ℕ} (layer : TransformerLayer H d)
    (n : ℕ) (h : Fin H) :
    (layer.toNonUniform n).heads h = (layer.heads h).toNonUniform n := by rfl

theorem TransformerLayer.toNonUniform_mlp {H d : ℕ} (layer : TransformerLayer H d)
    (n : ℕ) (r : Fin n) :
    (layer.toNonUniform n).mlp r = layer.mlp := by rfl

theorem Transformer.toNonUniform_layers {L H d p f : ℕ} (T : Transformer L H d p f)
    (n : ℕ) (ℓ : Fin L) :
    (T.toNonUniform n).layers ℓ = (T.layers ℓ).toNonUniform n := by rfl

/-- Attention score `⟨Q_r x_r, K_t x_t⟩` between query position `r` and key position `t`. -/
def attnScore {n H d : ℕ} (head : NonUniformAttentionHead n H d)
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n) : ℝ :=
  ∑ c : Fin d, (head.Q r).mulVec (x r) c * (head.K t).mulVec (x t) c

/-- Unnormalized `p`-bit fixed-point attention weight `toFixed(exp(score(r, t)))`. -/
noncomputable def attnWeight {n H d : ℕ} (p f : ℕ) (head : NonUniformAttentionHead n H d)
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n) : ZMod (2 ^ p) :=
  toFixed p f (Real.exp (attnScore head x r t))

/-- Unnormalized `p`-bit fixed-point weighted value `toFixed(exp(score(r, t)) * (V_t x_t)_c)`. -/
noncomputable def attnWeightedVal {n H d : ℕ} (p f : ℕ) (head : NonUniformAttentionHead n H d)
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n) (c : Fin d) : ZMod (2 ^ p) :=
  toFixed p f (Real.exp (attnScore head x r t) * (head.V t).mulVec (x t) c)

/-- Position mask for attention: causal (`t ≤ r`) when `causal = true` (decoder), or full
(`Finset.univ`) when `causal = false` (encoder). -/
def attnMask {n : ℕ} (causal : Bool) (r : Fin n) : Finset (Fin n) :=
  if causal then Finset.univ.filter (fun t ↦ t ≤ r) else Finset.univ

/-- Evaluate one attention head at query position `r` under `p`-bit fixed-point summation. -/
noncomputable def evalHead {n H d : ℕ} (p f : ℕ) (causal : Bool)
    (head : NonUniformAttentionHead n H d) (x : Fin n → Fin (H * d) → ℝ) (r : Fin n) :
    Fin d → ℝ :=
  let den : ZMod (2 ^ p) := ∑ t ∈ attnMask causal r, attnWeight p f head x r t
  fun c ↦
    let num : ZMod (2 ^ p) := ∑ t ∈ attnMask causal r, attnWeightedVal p f head x r t c
    fromFixed p f num / fromFixed p f den

/-- Evaluate one multi-head attention sublayer (concatenating `H` heads of dimension `d`). -/
noncomputable def evalAttn {n H d : ℕ} (p f : ℕ) (causal : Bool)
    (layer : NonUniformTransformerLayer n H d) (x : Fin n → Fin (H * d) → ℝ) (r : Fin n) :
    Fin (H * d) → ℝ :=
  fun idx ↦
    let hc := finProdFinEquiv.symm idx
    evalHead p f causal (layer.heads hc.1) x r hc.2

/-- Evaluate one full Transformer layer (attention followed by position-wise MLP). -/
noncomputable def evalLayer {n H d : ℕ} (p f : ℕ) (causal : Bool)
    (layer : NonUniformTransformerLayer n H d) (x : Fin n → Fin (H * d) → ℝ) :
    Fin n → Fin (H * d) → ℝ :=
  fun r ↦ layer.mlp r (x r) (evalAttn p f causal layer x r)

/-- Intermediate sequence embedding `x^{(ℓ)}` after `ℓ` layers (`ℓ ≤ L`). -/
noncomputable def evalLayers {n L H d p f : ℕ} (causal : Bool)
    (T : NonUniformTransformer n L H d p f) (x₀ : Fin n → Fin (H * d) → ℝ) :
    (ℓ : ℕ) → ℓ ≤ L → Fin n → Fin (H * d) → ℝ
  | 0, _ => x₀
  | ℓ + 1, h => evalLayer p f causal (T.layers ⟨ℓ, h⟩) (evalLayers causal T x₀ ℓ (by omega))

/-- Output embeddings of a position-dependent decoder-only Transformer (`causal = true`). -/
noncomputable def NonUniformTransformer.evalDecoder {n L H d p f : ℕ}
    (T : NonUniformTransformer n L H d p f) (x₀ : Fin n → Fin (H * d) → ℝ) :
    Fin n → Fin (H * d) → ℝ :=
  evalLayers true T x₀ L le_rfl

/-- Output embeddings of a position-dependent encoder-only Transformer (`causal = false`). -/
noncomputable def NonUniformTransformer.evalEncoder {n L H d p f : ℕ}
    (T : NonUniformTransformer n L H d p f) (x₀ : Fin n → Fin (H * d) → ℝ) :
    Fin n → Fin (H * d) → ℝ :=
  evalLayers false T x₀ L le_rfl

/-- Output embeddings of a uniform decoder-only Transformer on sequence length `n`. -/
noncomputable def Transformer.evalDecoder {L H d p f : ℕ}
    (T : Transformer L H d p f) {n : ℕ} (x₀ : Fin n → Fin (H * d) → ℝ) :
    Fin n → Fin (H * d) → ℝ :=
  (T.toNonUniform n).evalDecoder x₀

/-- Output embeddings of a uniform encoder-only Transformer on sequence length `n`. -/
noncomputable def Transformer.evalEncoder {L H d p f : ℕ}
    (T : Transformer L H d p f) {n : ℕ} (x₀ : Fin n → Fin (H * d) → ℝ) :
    Fin n → Fin (H * d) → ℝ :=
  (T.toNonUniform n).evalEncoder x₀

/-- Run a uniform decoder-only Transformer with `steps` autoregressive Chain-of-Thought (CoT)
token-generation steps starting from a non-empty prompt `x₀ : Fin (n + 1) → Fin (H * d) → ℝ`:
at each step, run `T.evalDecoder` and append the last position's output vector as a new token. -/
noncomputable def Transformer.evalCoTSeq {L H d p f : ℕ}
    (T : Transformer L H d p f) :
    (steps : ℕ) → {n : ℕ} → (Fin (n + 1) → Fin (H * d) → ℝ) →
      (Fin (n + steps + 1) → Fin (H * d) → ℝ)
  | 0, _, x₀ => x₀
  | s + 1, n, x₀ =>
    let cur := T.evalCoTSeq s x₀
    let nextTok := T.evalDecoder cur (Fin.last (n + s))
    Fin.snoc cur nextTok

/-- Final output vector produced by a uniform decoder-only Transformer after `steps` CoT tokens
and one final forward pass. -/
noncomputable def Transformer.evalCoT {L H d p f : ℕ}
    (T : Transformer L H d p f) (steps : ℕ) {n : ℕ} (x₀ : Fin (n + 1) → Fin (H * d) → ℝ) :
    Fin (H * d) → ℝ :=
  let seq := T.evalCoTSeq steps x₀
  T.evalDecoder seq (Fin.last (n + steps))

/-! ## Block-Wise Prompt Layout for `L-FuncComp` (§2.2, §3.1) -/

/-- Starting prompt position of player `i`'s token block in the layout
`(pad, z_L, z_{L-1}, ..., z_1, z_0, w)` of total length `n ≥ P.promptLen` (§3.1).
Player `j > i` sits strictly to the left of player `i` (`blockStart j < blockStart i`). -/
def blockStart {L : ℕ} (P : SeqCompParams L) (n : ℕ) (i : Fin (L + 2)) : ℕ :=
  (n - P.promptLen) + ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j), P.tokenCount j

/-- Set of prompt positions `E_i ⊆ Fin n` belonging to player `i` (with any padding prefix
`[0, n - promptLen)` absorbed into the leftmost player `L`, who never receives messages from
any other player). -/
def playerPositions {L : ℕ} (P : SeqCompParams L) (n : ℕ) (i : Fin (L + 2)) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦
    if i.val = L + 1 then
      t.val < blockStart P n i + P.tokenCount i
    else
      blockStart P n i ≤ t.val ∧ t.val < blockStart P n i + P.tokenCount i

/-- A block-wise prompt encoding of `L-FuncComp` into `n` tokens of dimension `H * d`:
a fixed padding prefix (if `P.promptLen < n`), per-player token embeddings `emb i` producing
`P.tokenCount i` tokens from player `i`'s input alone, and a final readout from the last token. -/
structure SeqCompEncoding {L : ℕ} (P : SeqCompParams L) (n H d : ℕ) where
  /-- Input-independent padding prefix when `P.promptLen < n`. -/
  pad : Fin (n - P.promptLen) → Fin (H * d) → ℝ
  /-- Per-player token embedding map producing `P.tokenCount i` tokens from `z_i`. -/
  emb : (i : Fin (L + 2)) → P.PlayerInput i → Fin (P.tokenCount i) → Fin (H * d) → ℝ
  /-- Readout map from the last token's output embedding to `[N_{L-1}]`. -/
  readout : (Fin (H * d) → ℝ) → Fin (P.N (L - 1))

/-- Assemble the prompt sequence `x^{(0)} ∈ (ℝ^{Hd})^n` from a `SeqCompEncoding` and an input
`x : P.FullInput` in the causal order `(pad, z_L, z_{L-1}, ..., z_1, z_0, w)`. -/
noncomputable def SeqCompEncoding.buildPrompt {L : ℕ} {P : SeqCompParams L} {n H d : ℕ}
    (E : SeqCompEncoding P n H d) (x : P.FullInput) (t : Fin n) : Fin (H * d) → ℝ :=
  if hpad : t.val < n - P.promptLen then
    E.pad ⟨t.val, hpad⟩
  else
    match (Finset.univ.filter (fun i : Fin (L + 2) ↦
        blockStart P n i ≤ t.val ∧ t.val < blockStart P n i + P.tokenCount i)).toList with
    | i :: _ =>
      if hi : t.val - blockStart P n i < P.tokenCount i then
        E.emb i (x i) ⟨t.val - blockStart P n i, hi⟩
      else
        0
    | [] => 0

theorem blockStart_eq {L : ℕ} (P : SeqCompParams L) (n : ℕ) (i : Fin (L + 2)) :
    blockStart P n i =
      (n - P.promptLen) + ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j), P.tokenCount j :=
  by rfl

theorem mem_playerPositions_iff {L : ℕ} (P : SeqCompParams L) (n : ℕ)
    (i : Fin (L + 2)) (t : Fin n) :
    t ∈ playerPositions P n i ↔
      (if i.val = L + 1 then t.val < blockStart P n i + P.tokenCount i
       else blockStart P n i ≤ t.val ∧ t.val < blockStart P n i + P.tokenCount i) := by
  simp [playerPositions]

theorem toFixed_eq (p f : ℕ) (x : ℝ) :
    toFixed p f x = ((⌊x * (2 : ℝ) ^ f⌋ : ℤ) : ZMod (2 ^ p)) := by rfl

theorem fromFixed_eq (p f : ℕ) (z : ZMod (2 ^ p)) :
    fromFixed p f z = (z.valMinAbs : ℝ) / (2 : ℝ) ^ f := by rfl

theorem attnScore_eq {n H d : ℕ} (head : NonUniformAttentionHead n H d)
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n) :
    attnScore head x r t =
      ∑ c : Fin d, (head.Q r).mulVec (x r) c * (head.K t).mulVec (x t) c := by rfl

theorem attnWeight_eq {n H d : ℕ} (p f : ℕ) (head : NonUniformAttentionHead n H d)
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n) :
    attnWeight p f head x r t = toFixed p f (Real.exp (attnScore head x r t)) := by rfl

theorem attnWeightedVal_eq {n H d : ℕ} (p f : ℕ) (head : NonUniformAttentionHead n H d)
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n) (c : Fin d) :
    attnWeightedVal p f head x r t c =
      toFixed p f (Real.exp (attnScore head x r t) * (head.V t).mulVec (x t) c) := by rfl

theorem attnMask_true_eq {n : ℕ} (r : Fin n) :
    attnMask true r = Finset.univ.filter (fun t ↦ t ≤ r) := by rfl

theorem attnMask_false_eq {n : ℕ} (r : Fin n) :
    attnMask false r = Finset.univ := by rfl

theorem evalHead_apply {n H d : ℕ} (p f : ℕ) (causal : Bool)
    (head : NonUniformAttentionHead n H d) (x : Fin n → Fin (H * d) → ℝ) (r : Fin n) (c : Fin d) :
    evalHead p f causal head x r c =
      fromFixed p f (∑ t ∈ attnMask causal r, attnWeightedVal p f head x r t c) /
        fromFixed p f (∑ t ∈ attnMask causal r, attnWeight p f head x r t) := by rfl

theorem evalAttn_apply {n H d : ℕ} (p f : ℕ) (causal : Bool)
    (layer : NonUniformTransformerLayer n H d) (x : Fin n → Fin (H * d) → ℝ)
    (r : Fin n) (idx : Fin (H * d)) :
    evalAttn p f causal layer x r idx =
      evalHead p f causal (layer.heads (finProdFinEquiv.symm idx).1) x r
        (finProdFinEquiv.symm idx).2 := by rfl

theorem evalLayer_apply {n H d : ℕ} (p f : ℕ) (causal : Bool)
    (layer : NonUniformTransformerLayer n H d) (x : Fin n → Fin (H * d) → ℝ) (r : Fin n) :
    evalLayer p f causal layer x r = layer.mlp r (x r) (evalAttn p f causal layer x r) := by rfl

@[simp]
theorem evalLayers_zero {n L H d p f : ℕ} (causal : Bool)
    (T : NonUniformTransformer n L H d p f) (x₀ : Fin n → Fin (H * d) → ℝ) :
    evalLayers causal T x₀ 0 (Nat.zero_le L) = x₀ := by
  conv_lhs => unfold evalLayers

theorem evalLayers_succ {n L H d p f : ℕ} (causal : Bool)
    (T : NonUniformTransformer n L H d p f) (x₀ : Fin n → Fin (H * d) → ℝ)
    (ℓ : ℕ) (h : ℓ + 1 ≤ L) :
    evalLayers causal T x₀ (ℓ + 1) h =
      evalLayer p f causal (T.layers ⟨ℓ, h⟩) (evalLayers causal T x₀ ℓ (by omega)) := by
  conv_lhs => unfold evalLayers

theorem evalDecoder_eq {n L H d p f : ℕ} (T : NonUniformTransformer n L H d p f)
    (x₀ : Fin n → Fin (H * d) → ℝ) :
    T.evalDecoder x₀ = evalLayers true T x₀ L le_rfl := by rfl

theorem evalEncoder_eq {n L H d p f : ℕ} (T : NonUniformTransformer n L H d p f)
    (x₀ : Fin n → Fin (H * d) → ℝ) :
    T.evalEncoder x₀ = evalLayers false T x₀ L le_rfl := by rfl

theorem Transformer.evalDecoder_eq {L H d p f n : ℕ} (T : Transformer L H d p f)
    (x₀ : Fin n → Fin (H * d) → ℝ) :
    T.evalDecoder x₀ = (T.toNonUniform n).evalDecoder x₀ := by rfl

theorem Transformer.evalEncoder_eq {L H d p f n : ℕ} (T : Transformer L H d p f)
    (x₀ : Fin n → Fin (H * d) → ℝ) :
    T.evalEncoder x₀ = (T.toNonUniform n).evalEncoder x₀ := by rfl

@[simp]
theorem Transformer.evalCoTSeq_zero {L H d p f n : ℕ} (T : Transformer L H d p f)
    (x₀ : Fin (n + 1) → Fin (H * d) → ℝ) :
    T.evalCoTSeq 0 x₀ = x₀ := by
  conv_lhs => unfold Transformer.evalCoTSeq

theorem Transformer.evalCoTSeq_succ {L H d p f n : ℕ} (T : Transformer L H d p f)
    (s : ℕ) (x₀ : Fin (n + 1) → Fin (H * d) → ℝ) :
    T.evalCoTSeq (s + 1) x₀ =
      Fin.snoc (T.evalCoTSeq s x₀) (T.evalDecoder (T.evalCoTSeq s x₀) (Fin.last (n + s))) := by
  conv_lhs => unfold Transformer.evalCoTSeq

theorem Transformer.evalCoT_eq {L H d p f n : ℕ} (T : Transformer L H d p f)
    (steps : ℕ) (x₀ : Fin (n + 1) → Fin (H * d) → ℝ) :
    T.evalCoT steps x₀ = T.evalDecoder (T.evalCoTSeq steps x₀) (Fin.last (n + steps)) := by rfl

theorem buildPrompt_apply {L : ℕ} {P : SeqCompParams L} {n H d : ℕ}
    (E : SeqCompEncoding P n H d) (x : P.FullInput) (t : Fin n) :
    E.buildPrompt x t =
      if hpad : t.val < n - P.promptLen then
        E.pad ⟨t.val, hpad⟩
      else
        match (Finset.univ.filter (fun i : Fin (L + 2) ↦
            blockStart P n i ≤ t.val ∧ t.val < blockStart P n i + P.tokenCount i)).toList with
        | i :: _ =>
          if hi : t.val - blockStart P n i < P.tokenCount i then
            E.emb i (x i) ⟨t.val - blockStart P n i, hi⟩
          else
            0
        | [] => 0 := by rfl

/-- A position-dependent decoder-only Transformer `T` solves `L-FuncComp` with parameters `P`
on prompt length `n` via encoding `E`. -/
def NonUniformDecoderSolves {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : NonUniformTransformer n L_T H d p f) (E : SeqCompEncoding P n H d)
    (hn : 0 < n) : Prop :=
  ∀ x : P.FullInput, E.readout (T.evalDecoder (E.buildPrompt x) ⟨n - 1, by omega⟩) = P.seqComp x

/-- A uniform decoder-only Transformer `T` solves `L-FuncComp` with parameters `P` on prompt
length `n` via encoding `E`. -/
def DecoderSolves {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : Transformer L_T H d p f) (E : SeqCompEncoding P n H d) (hn : 0 < n) : Prop :=
  NonUniformDecoderSolves P (T.toNonUniform n) E hn

/-- A uniform encoder-only Transformer `T` solves `L-FuncComp` with parameters `P` on prompt
length `n` via encoding `E`. -/
def EncoderSolves {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : Transformer L_T H d p f) (E : SeqCompEncoding P n H d) (hn : 0 < n) : Prop :=
  ∀ x : P.FullInput, E.readout (T.evalEncoder (E.buildPrompt x) ⟨n - 1, by omega⟩) = P.seqComp x

/-- A uniform decoder-only Transformer `T` with `steps` steps of Chain-of-Thought solves
`L-FuncComp` with parameters `P` on prompt length `n + 1` via encoding `E`. -/
def CoTSolves {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : Transformer L_T H d p f) (steps : ℕ) (E : SeqCompEncoding P (n + 1) H d) : Prop :=
  ∀ x : P.FullInput, E.readout (T.evalCoT steps (E.buildPrompt x)) = P.seqComp x

theorem nonUniformDecoderSolves_iff {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : NonUniformTransformer n L_T H d p f) (E : SeqCompEncoding P n H d) (hn : 0 < n) :
    NonUniformDecoderSolves P T E hn ↔
      ∀ x : P.FullInput,
        E.readout (T.evalDecoder (E.buildPrompt x) ⟨n - 1, by omega⟩) = P.seqComp x := by rfl

theorem decoderSolves_iff {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : Transformer L_T H d p f) (E : SeqCompEncoding P n H d) (hn : 0 < n) :
    DecoderSolves P T E hn ↔ NonUniformDecoderSolves P (T.toNonUniform n) E hn := by rfl

theorem encoderSolves_iff {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : Transformer L_T H d p f) (E : SeqCompEncoding P n H d) (hn : 0 < n) :
    EncoderSolves P T E hn ↔
      ∀ x : P.FullInput,
        E.readout (T.evalEncoder (E.buildPrompt x) ⟨n - 1, by omega⟩) = P.seqComp x := by rfl

theorem cotSolves_iff {L L_T H d p f n : ℕ} (P : SeqCompParams L)
    (T : Transformer L_T H d p f) (steps : ℕ) (E : SeqCompEncoding P (n + 1) H d) :
    CoTSolves P T steps E ↔
      ∀ x : P.FullInput, E.readout (T.evalCoT steps (E.buildPrompt x)) = P.seqComp x := by rfl

end Papers.arxiv_2412_02975
end
