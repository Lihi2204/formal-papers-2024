module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2409_04476.CoilInTheBox.Gadget
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Defs
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Penalized
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.QuboBridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coil-in-the-Box and Longest Induced Cycle QUBO Formulations

Formalization in Lean 4 under standard Lean axioms of the Coil-in-the-Box (CITB) and Longest
Induced Cycle QUBO formulations, canonical `Optimization.Qubo.quboObj` matrix realizations, and
global-energy correctness and optimality theorems (Sections III-D, III-E, IV-B, and VI-D) from
Fuidio, Canale, and Sotelo, *"QUBO formulation for the Snake-in-the-box and Coil-in-the-box
problems"*, `arXiv:2409.04476v1`.

Because `hrCitb` can change by `+4` under a single coordinate flip of `p` (verified in
`CoilInTheBox.Gadget`), the Appendix VI-D claim that single-coordinate flips change `H_R` by at
most `1` is false; we instead prove `theorem_CITB` (`citbCube_minimizer_correct`) and its
general longest-induced-cycle counterpart (`citb_minimizer_isInducedCycle`) by comparing any
minimizer directly against the negative energy `-L_0 * γ ≤ -4 * γ` of an existing induced cycle
of length `4 ≤ L_0 ≤ N + 1`.

## Main declarations

- **CITB QUBO formulations**: `quboCitb`, `quboCitb_zero`, `IsCitbMin`, `quboCitbCube`,
  `quboCitbCube_zero_eq_delta`, `IsCitbCubeMin`, `card_citbCubeVars`.
- **Canonical QUBO matrix bridge**: `hrRowCoeff`, `citbPenaltyMatrix`, `citbPenaltyLinear`,
  `citbPenaltyConst`, `isSymm_citbPenaltyMatrix`, `quboObj_citbPenalty_eq`, `citbQuboMatrix`,
  `citbQuboLinear`, `citbQuboConst`, `isSymm_citbQuboMatrix`, `quboObj_packCitbVars_eq`,
  `isQUBOMinSol_packCitbVars_iff_isCitbMin`, `exists_isCitbMin`, `exists_isCitbCubeMin`.
- **Longest induced cycle and CITB correctness**: `citbCycleEmbeddingIso`,
  `quboCitb_isoInd_cycle_eq`, `citb_minimizer_isInducedCycle`, `citb_minimizer_max_induced_cycle`,
  `citb_minimizer_isoInd_of_longest_induced_cycle`, `hasInducedCycle_four_hypercubeGraph`,
  `citbCube_minimizer_correct`, `citbCube_minimizer_max_coil`,
  `citbCube_minimizer_isoInd_of_longest_induced_coil`.

## Source correspondence

- Section III-D (`\label{CITB}`–`\label{HRCITB}`, lines 222–357): `quboCitb`, `quboCitbCube`,
  `card_citbCubeVars`, `citbQuboMatrix`, `citbQuboLinear`, `citbQuboConst`.
- Section III-E (lines 358–366): `citb_minimizer_isInducedCycle`,
  `citb_minimizer_max_induced_cycle`, `citb_minimizer_isoInd_of_longest_induced_cycle`.
- Section IV-B & Appendix VI-D (`\label{theorem_CITB}`, lines 401–405 and 862–927):
  `citbCube_minimizer_correct`, `citbCube_minimizer_max_coil`,
  `citbCube_minimizer_isoInd_of_longest_induced_coil`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: Coil-in-the-Box QUBO Formulations and Variable Count -/

section Formulations

/-- QUBO objective `Q = α H_A + β H_B + γ H_O + δ H_C + ε H_R` for the Coil-in-the-Box /
Longest Induced Cycle formulation with gadget path length `N` and target graph `G₂`. -/
noncomputable def quboCitb {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂)
    (α β γ δ ε : ℝ) (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) : ℝ :=
  quboMcis (citbGadgetGraph N) G₂ α β γ x p s + δ * hcCitb p + ε * hrCitb p

lemma quboCitb_def {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂) (α β γ δ ε : ℝ)
    (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) :
    quboCitb N G₂ α β γ δ ε x p s =
      quboMcis (citbGadgetGraph N) G₂ α β γ x p s + δ * hcCitb p + ε * hrCitb p := by
  rfl

@[simp, grind =]
lemma quboCitb_apply {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂) (α β γ δ ε : ℝ)
    (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) :
    quboCitb N G₂ α β γ δ ε x p s =
      quboMcis (citbGadgetGraph N) G₂ α β γ x p s + δ * hcCitb p + ε * hrCitb p := by
  rfl

/-- Evaluating `quboCitb` at the all-zeros assignment yields `δ` (since `hcCitb 0 = 1`). -/
theorem quboCitb_zero {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂)
    (α β γ δ ε : ℝ) :
    quboCitb N G₂ α β γ δ ε 0 0 0 = δ := by
  have hha : haMcis (0 : CitbVertex N → V₂ → ℝ) 0 0 = 0 := by simp [haMcis_apply]
  have hho : hoTerm (0 : CitbVertex N → ℝ) = 0 := by simp [hoTerm_apply]
  rw [quboCitb_apply, quboMcis_apply, hha, hbTerm_zero, hho, hcCitb_zero, hrCitb_zero]
  ring

/-- Predicate asserting that `(x, p, s)` is a global binary minimizer of
`quboCitb N G₂ α β γ δ ε`. -/
def IsCitbMin {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂) (α β γ δ ε : ℝ)
    (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) : Prop :=
  UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
    UnitCommitment.IsBinaryVec s ∧
    ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
      UnitCommitment.IsBinaryVec s' →
      quboCitb N G₂ α β γ δ ε x p s ≤ quboCitb N G₂ α β γ δ ε x' p' s'

lemma isCitbMin_def {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂) (α β γ δ ε : ℝ)
    (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) :
    IsCitbMin N G₂ α β γ δ ε x p s =
      (UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
          UnitCommitment.IsBinaryVec s' →
          quboCitb N G₂ α β γ δ ε x p s ≤ quboCitb N G₂ α β γ δ ε x' p' s') := by
  rfl

@[simp, grind =]
lemma isCitbMin_iff {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂) (α β γ δ ε : ℝ)
    (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) :
    IsCitbMin N G₂ α β γ δ ε x p s ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
          UnitCommitment.IsBinaryVec s' →
          quboCitb N G₂ α β γ δ ε x p s ≤ quboCitb N G₂ α β γ δ ε x' p' s' :=
  Iff.rfl

/-- The assignment matrix `x` of a CITB minimizer is binary. -/
theorem IsCitbMin.isBinaryMatrix {V₂ : Type*} [Fintype V₂] {N : ℕ} {G₂ : SimpleGraph V₂}
    {α β γ δ ε : ℝ} {x : CitbVertex N → V₂ → ℝ} {p : CitbVertex N → ℝ} {s : V₂ → ℝ}
    (h : IsCitbMin N G₂ α β γ δ ε x p s) : UnitCommitment.IsBinaryMatrix (Matrix.of x) :=
  h.1

/-- The domain vector `p` of a CITB minimizer is binary. -/
theorem IsCitbMin.isBinaryVec_p {V₂ : Type*} [Fintype V₂] {N : ℕ} {G₂ : SimpleGraph V₂}
    {α β γ δ ε : ℝ} {x : CitbVertex N → V₂ → ℝ} {p : CitbVertex N → ℝ} {s : V₂ → ℝ}
    (h : IsCitbMin N G₂ α β γ δ ε x p s) : UnitCommitment.IsBinaryVec p :=
  h.2.1

/-- The image vector `s` of a CITB minimizer is binary. -/
theorem IsCitbMin.isBinaryVec_s {V₂ : Type*} [Fintype V₂] {N : ℕ} {G₂ : SimpleGraph V₂}
    {α β γ δ ε : ℝ} {x : CitbVertex N → V₂ → ℝ} {p : CitbVertex N → ℝ} {s : V₂ → ℝ}
    (h : IsCitbMin N G₂ α β γ δ ε x p s) : UnitCommitment.IsBinaryVec s :=
  h.2.2.1

/-- A CITB minimizer attains `quboCitb` value at most that of any binary triple `(x', p', s')`. -/
theorem IsCitbMin.le {V₂ : Type*} [Fintype V₂] {N : ℕ} {G₂ : SimpleGraph V₂}
    {α β γ δ ε : ℝ} {x x' : CitbVertex N → V₂ → ℝ} {p p' : CitbVertex N → ℝ}
    {s s' : V₂ → ℝ} (h : IsCitbMin N G₂ α β γ δ ε x p s)
    (hx' : UnitCommitment.IsBinaryMatrix (Matrix.of x')) (hp' : UnitCommitment.IsBinaryVec p')
    (hs' : UnitCommitment.IsBinaryVec s') :
    quboCitb N G₂ α β γ δ ε x p s ≤ quboCitb N G₂ α β γ δ ε x' p' s' :=
  h.2.2.2 x' p' s' hx' hp' hs'

/-- Specialization of `quboCitb` to the `n`-dimensional hypercube `SimpleGraph.hypercubeGraph n`
with gadget path length `2 ^ n - 1`. -/
noncomputable def quboCitbCube (n : ℕ) (α β γ δ ε : ℝ)
    (x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ)
    (p : CitbVertex (2 ^ n - 1) → ℝ) (s : (Fin n → Bool) → ℝ) : ℝ :=
  quboCitb (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε x p s

lemma quboCitbCube_def (n : ℕ) (α β γ δ ε : ℝ)
    (x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ)
    (p : CitbVertex (2 ^ n - 1) → ℝ) (s : (Fin n → Bool) → ℝ) :
    quboCitbCube n α β γ δ ε x p s =
      quboCitb (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε x p s := by
  rfl

@[simp, grind =]
lemma quboCitbCube_apply (n : ℕ) (α β γ δ ε : ℝ)
    (x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ)
    (p : CitbVertex (2 ^ n - 1) → ℝ) (s : (Fin n → Bool) → ℝ) :
    quboCitbCube n α β γ δ ε x p s =
      quboCitb (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε x p s := by
  rfl

/-- Evaluating `quboCitbCube` at `(0, 0, 0)` yields `δ`. -/
theorem quboCitbCube_zero_eq_delta (n : ℕ) (α β γ δ ε : ℝ) :
    quboCitbCube n α β γ δ ε 0 0 0 = δ :=
  quboCitb_zero (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε

/-- Global binary minimizer predicate for the `n`-dimensional hypercube CITB QUBO. -/
def IsCitbCubeMin (n : ℕ) (α β γ δ ε : ℝ)
    (x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ)
    (p : CitbVertex (2 ^ n - 1) → ℝ) (s : (Fin n → Bool) → ℝ) : Prop :=
  IsCitbMin (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε x p s

lemma isCitbCubeMin_def (n : ℕ) (α β γ δ ε : ℝ)
    (x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ)
    (p : CitbVertex (2 ^ n - 1) → ℝ) (s : (Fin n → Bool) → ℝ) :
    IsCitbCubeMin n α β γ δ ε x p s =
      IsCitbMin (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε x p s := by
  rfl

@[simp, grind =]
lemma isCitbCubeMin_iff (n : ℕ) (α β γ δ ε : ℝ)
    (x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ)
    (p : CitbVertex (2 ^ n - 1) → ℝ) (s : (Fin n → Bool) → ℝ) :
    IsCitbCubeMin n α β γ δ ε x p s ↔
      IsCitbMin (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε x p s :=
  Iff.rfl

/-- Total binary variable count `|V₁||V₂| + |V₁| + |V₂| = 2^(2n+1) - 2^n - 4` for the `n`-cube
CITB QUBO (`2 ≤ n`). -/
theorem card_citbCubeVars {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card ((CitbVertex (2 ^ n - 1) × (Fin n → Bool)) ⊕
        CitbVertex (2 ^ n - 1) ⊕ (Fin n → Bool)) =
      2 ^ (2 * n + 1) - 2 ^ n - 4 := by
  rw [card_mcisVars, card_citbVertex_cube hn, Fintype.card_pi]
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow4 : 4 ≤ 2 ^ n :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hn)
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  have h2 : 2 ^ (2 * n + 1) = 2 * (2 ^ n * 2 ^ n) := by
    rw [pow_succ', show 2 * n = n + n from two_mul n, pow_add]
  rw [h1, h2]
  generalize 2 ^ n = m at hpow4 ⊢
  have hm_add : m + 4 ≤ 2 * (m * m) := by nlinarith
  have hle1 : 4 ≤ 2 * m := by omega
  have hle2 : m ≤ 2 * (m * m) := by omega
  have hle3 : 4 ≤ 2 * (m * m) - m := by omega
  zify [hle1, hle2, hle3]
  ring

end Formulations

/-! ### Section 2: Canonical `Optimization.Qubo.quboObj` Matrix Realization -/

section QuboMatrixBridge

/-- Row-incidence coefficient of path vertex `u` at gadget vertex `v` in `p_u - hrOutSum p u`. -/
def hrRowCoeff (N : ℕ) (u : Fin N) (v : CitbVertex N) : ℝ :=
  if v = .path u then 1 else if (citbDirectedGadget N).Adj (.path u) v then -1 else 0

lemma hrRowCoeff_def (N : ℕ) (u : Fin N) (v : CitbVertex N) :
    hrRowCoeff N u v =
      if v = .path u then 1 else if (citbDirectedGadget N).Adj (.path u) v then -1 else 0 := by
  rfl

@[simp, grind =]
lemma hrRowCoeff_apply (N : ℕ) (u : Fin N) (v : CitbVertex N) :
    hrRowCoeff N u v =
      if v = .path u then 1 else if (citbDirectedGadget N).Adj (.path u) v then -1 else 0 := by
  rfl

private lemma sum_hrRowCoeff_mul_eq (N : ℕ) (p : CitbVertex N → ℝ) (u : Fin N) :
    (∑ v : CitbVertex N, hrRowCoeff N u v * p v) = p (.path u) - hrOutSum p u := by
  have hnot_self : ¬(citbDirectedGadget N).Adj (.path u) (.path u) := by
    rw [citbDirectedGadget_adj_path_path]
    omega
  have hterm : ∀ v : CitbVertex N,
      hrRowCoeff N u v * p v =
        (if v = .path u then p v else 0) -
          (if (citbDirectedGadget N).Adj (.path u) v then p v else 0) := by
    intro v
    rw [hrRowCoeff_apply]
    by_cases hv : v = .path u
    · subst hv
      simp [hnot_self]
    · by_cases hadj : (citbDirectedGadget N).Adj (.path u) v <;> simp [hv, hadj]
  simp_rw [hterm, Finset.sum_sub_distrib, hrOutSum_apply]
  have hself : (∑ v : CitbVertex N, if v = .path u then p v else 0) = p (.path u) := by
    rw [Finset.sum_ite_eq' Finset.univ (.path u) p]
    simp
  rw [hself]

/-- Symmetric quadratic matrix realizing the quadratic part of `δ * hcCitb p + ε * hrCitb p`. -/
noncomputable def citbPenaltyMatrix (N : ℕ) (δ ε : ℝ) :
    Matrix (CitbVertex N) (CitbVertex N) ℝ :=
  Matrix.of fun a b ↦
    δ * (match a, b with | .cycle _, .cycle _ => 1 | _, _ => 0) +
      ε * ∑ u : Fin N, hrRowCoeff N u a * hrRowCoeff N u b

lemma citbPenaltyMatrix_def (N : ℕ) (δ ε : ℝ) :
    citbPenaltyMatrix N δ ε =
      Matrix.of fun a b ↦
        δ * (match a, b with | .cycle _, .cycle _ => 1 | _, _ => 0) +
          ε * ∑ u : Fin N, hrRowCoeff N u a * hrRowCoeff N u b := by
  rfl

@[simp, grind =]
lemma citbPenaltyMatrix_apply (N : ℕ) (δ ε : ℝ) (a b : CitbVertex N) :
    citbPenaltyMatrix N δ ε a b =
      δ * (match a, b with | .cycle _, .cycle _ => 1 | _, _ => 0) +
        ε * ∑ u : Fin N, hrRowCoeff N u a * hrRowCoeff N u b := by
  rfl

/-- Linear vector realizing the linear part of `δ * hcCitb p + ε * hrCitb p`. -/
def citbPenaltyLinear (N : ℕ) (δ : ℝ) : CitbVertex N → ℝ
  | .path _ => 0
  | .cycle _ => -2 * δ

lemma citbPenaltyLinear_def (N : ℕ) (δ : ℝ) :
    citbPenaltyLinear N δ =
      fun a ↦ match a with | .path _ => 0 | .cycle _ => -2 * δ := by
  rfl

@[simp, grind =]
lemma citbPenaltyLinear_path (N : ℕ) (δ : ℝ) (i : Fin N) :
    citbPenaltyLinear N δ (.path i) = 0 := by
  rfl

@[simp, grind =]
lemma citbPenaltyLinear_cycle (N : ℕ) (δ : ℝ) (k : Fin (N - 2)) :
    citbPenaltyLinear N δ (.cycle k) = -2 * δ := by
  rfl

/-- Constant offset `δ` in the quadratic matrix realization of `δ * hcCitb p + ε * hrCitb p`. -/
def citbPenaltyConst (δ : ℝ) : ℝ := δ

lemma citbPenaltyConst_def (δ : ℝ) : citbPenaltyConst δ = δ := by rfl

/-- `citbPenaltyMatrix N δ ε` is symmetric. -/
theorem isSymm_citbPenaltyMatrix (N : ℕ) (δ ε : ℝ) : (citbPenaltyMatrix N δ ε).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, citbPenaltyMatrix_apply]
  congr 1
  · cases a <;> cases b <;> rfl
  · exact congrArg (ε * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Exact quadratic identity realizing `δ * hcCitb p + ε * hrCitb p` as `Optimization.Qubo.quboObj`
for all real vectors `p : CitbVertex N → ℝ`. -/
theorem quboObj_citbPenalty_eq (N : ℕ) (δ ε : ℝ) (p : CitbVertex N → ℝ) :
    Optimization.Qubo.quboObj (citbPenaltyMatrix N δ ε) (citbPenaltyLinear N δ)
        (citbPenaltyConst δ) p =
      δ * hcCitb p + ε * hrCitb p := by
  rw [Optimization.Qubo.quboObj_eq_sum, citbPenaltyConst_def]
  have hterm : ∀ a b : CitbVertex N,
      citbPenaltyMatrix N δ ε a b * p a * p b =
        δ * ((match a, b with | .cycle _, .cycle _ => (1 : ℝ) | _, _ => 0) * p a * p b) +
          ε * ∑ u : Fin N, (hrRowCoeff N u a * p a) * (hrRowCoeff N u b * p b) := by
    intro a b
    rw [citbPenaltyMatrix_apply, add_mul, add_mul]
    congr 1
    · cases a <;> cases b <;> ring
    · calc
        (ε * ∑ u : Fin N, hrRowCoeff N u a * hrRowCoeff N u b) * p a * p b
            = ε * ((∑ u : Fin N, hrRowCoeff N u a * hrRowCoeff N u b) * (p a * p b)) := by ring
        _ = ε * ∑ u : Fin N, (hrRowCoeff N u a * p a) * (hrRowCoeff N u b * p b) := by
            rw [Finset.sum_mul]
            exact congrArg (ε * ·) (Finset.sum_congr rfl fun u _ ↦ by ring)
  have hquad_split :
      (∑ a : CitbVertex N, ∑ b : CitbVertex N, citbPenaltyMatrix N δ ε a b * p a * p b) =
        δ * (∑ k : Fin (N - 2), p (.cycle k)) * (∑ l : Fin (N - 2), p (.cycle l)) +
          ε * ∑ u : Fin N, (p (.path u) - hrOutSum p u) ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib]
    have hδ_quad :
        (∑ a : CitbVertex N, ∑ b : CitbVertex N,
          δ * ((match a, b with | .cycle _, .cycle _ => (1 : ℝ) | _, _ => 0) * p a * p b)) =
          δ * (∑ k : Fin (N - 2), p (.cycle k)) * (∑ l : Fin (N - 2), p (.cycle l)) := by
      simp_rw [← Finset.mul_sum]
      rw [sum_citbVertex]
      have hpath0 :
          ∑ i : Fin N, ∑ b : CitbVertex N,
            (match CitbVertex.path i, b with | .cycle _, .cycle _ => (1 : ℝ) | _, _ => 0) *
              p (.path i) * p b = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        cases b <;> simp
      have hcyc :
          (∑ k : Fin (N - 2), ∑ b : CitbVertex N,
            (match CitbVertex.cycle k, b with | .cycle _, .cycle _ => (1 : ℝ) | _, _ => 0) *
              p (.cycle k) * p b) =
            ∑ k : Fin (N - 2), ∑ l : Fin (N - 2), p (.cycle k) * p (.cycle l) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_citbVertex]
        simp
      rw [hpath0, zero_add, hcyc]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hε_quad :
        (∑ a : CitbVertex N, ∑ b : CitbVertex N,
          ε * ∑ u : Fin N, (hrRowCoeff N u a * p a) * (hrRowCoeff N u b * p b)) =
          ε * ∑ u : Fin N, (p (.path u) - hrOutSum p u) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        ∑ a : CitbVertex N, ∑ b : CitbVertex N, ∑ u : Fin N,
            (hrRowCoeff N u a * p a) * (hrRowCoeff N u b * p b)
            = ∑ a : CitbVertex N, ∑ u : Fin N, ∑ b : CitbVertex N,
                (hrRowCoeff N u a * p a) * (hrRowCoeff N u b * p b) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u : Fin N, ∑ a : CitbVertex N, ∑ b : CitbVertex N,
              (hrRowCoeff N u a * p a) * (hrRowCoeff N u b * p b) :=
            Finset.sum_comm
        _ = ∑ u : Fin N, (p (.path u) - hrOutSum p u) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_hrRowCoeff_mul_eq, sq]
    rw [hδ_quad, hε_quad]
  have hlin :
      (∑ a : CitbVertex N, citbPenaltyLinear N δ a * p a) =
        -2 * δ * ∑ k : Fin (N - 2), p (.cycle k) := by
    rw [sum_citbVertex]
    simp [Finset.mul_sum]
  rw [hquad_split, hlin, hcCitb_apply, hrCitb_apply]
  ring

/-- Symmetric QUBO quadratic matrix for `quboCitb N G₂ α β γ δ ε` on
`(CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂`. -/
noncomputable def citbQuboMatrix {V₂ : Type*} (N : ℕ) (G₂ : SimpleGraph V₂)
    (α β δ ε : ℝ) :
    Matrix ((CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂)
      ((CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂) ℝ :=
  mcisPenalizedQuboMatrix (citbGadgetGraph N) G₂ α β (citbPenaltyMatrix N δ ε)

lemma citbQuboMatrix_def {V₂ : Type*} (N : ℕ) (G₂ : SimpleGraph V₂) (α β δ ε : ℝ) :
    citbQuboMatrix N G₂ α β δ ε =
      mcisPenalizedQuboMatrix (citbGadgetGraph N) G₂ α β (citbPenaltyMatrix N δ ε) := by
  rfl

/-- Linear vector for `quboCitb N G₂ α β γ δ ε` on `(CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂`. -/
def citbQuboLinear {V₂ : Type*} (N : ℕ) (γ δ : ℝ) :
    ((CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂) → ℝ :=
  mcisPenalizedQuboLinear (V₂ := V₂) γ (citbPenaltyLinear N δ)

lemma citbQuboLinear_def {V₂ : Type*} (N : ℕ) (γ δ : ℝ) :
    (citbQuboLinear (V₂ := V₂) N γ δ : ((CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂) → ℝ) =
      mcisPenalizedQuboLinear (V₂ := V₂) γ (citbPenaltyLinear N δ) := by
  rfl

/-- Constant offset `δ` for `quboCitb N G₂ α β γ δ ε`. -/
def citbQuboConst (δ : ℝ) : ℝ := citbPenaltyConst δ

lemma citbQuboConst_def (δ : ℝ) : citbQuboConst δ = citbPenaltyConst δ := by rfl

/-- `citbQuboMatrix N G₂ α β δ ε` is symmetric. -/
theorem isSymm_citbQuboMatrix {V₂ : Type*} (N : ℕ) (G₂ : SimpleGraph V₂) (α β δ ε : ℝ) :
    (citbQuboMatrix N G₂ α β δ ε).IsSymm := by
  rw [citbQuboMatrix_def]
  exact isSymm_mcisPenalizedQuboMatrix (citbGadgetGraph N) G₂ α β
    (isSymm_citbPenaltyMatrix N δ ε)

/-- Exact equality between `Optimization.Qubo.quboObj` for `(citbQuboMatrix, citbQuboLinear,
citbQuboConst)` at `packMcisVars x p s` and `quboCitb N G₂ α β γ δ ε x p s`. -/
theorem quboObj_packCitbVars_eq {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂)
    (α β γ δ ε : ℝ) (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.quboObj (citbQuboMatrix N G₂ α β δ ε) (citbQuboLinear N γ δ)
        (citbQuboConst δ) (packMcisVars x p s) =
      quboCitb N G₂ α β γ δ ε x p s := by
  rw [citbQuboMatrix_def, citbQuboLinear_def, citbQuboConst_def,
    quboObj_mcisPenalized_packMcisVars, quboObj_citbPenalty_eq, quboCitb_apply]
  ring

/-- `Optimization.Qubo.IsQUBOMinSol` for `(citbQuboMatrix, citbQuboLinear, citbQuboConst)` at
`packMcisVars x p s` is equivalent to `IsCitbMin N G₂ α β γ δ ε x p s`. -/
theorem isQUBOMinSol_packCitbVars_iff_isCitbMin {V₂ : Type*} [Fintype V₂] (N : ℕ)
    (G₂ : SimpleGraph V₂) (α β γ δ ε : ℝ) (x : CitbVertex N → V₂ → ℝ) (p : CitbVertex N → ℝ)
    (s : V₂ → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (citbQuboMatrix N G₂ α β δ ε) (citbQuboLinear N γ δ)
        (citbQuboConst δ) (packMcisVars x p s) ↔
      IsCitbMin N G₂ α β γ δ ε x p s := by
  rw [citbQuboMatrix_def, citbQuboLinear_def, citbQuboConst_def,
    isQUBOMinSol_mcisPenalized_packMcisVars_iff, isCitbMin_iff]
  simp_rw [quboObj_citbPenalty_eq, quboCitb_apply, add_assoc]

/-- Existence of a global binary minimizer `IsCitbMin` on every finite graph `G₂`. -/
theorem exists_isCitbMin {V₂ : Type*} [Fintype V₂] (N : ℕ) (G₂ : SimpleGraph V₂)
    (α β γ δ ε : ℝ) :
    ∃ x p s, IsCitbMin N G₂ α β γ δ ε x p s := by
  obtain ⟨z, hz⟩ := Optimization.Qubo.exists_isQUBOMinSol
    (citbQuboMatrix N G₂ α β δ ε) (citbQuboLinear N γ δ) (citbQuboConst δ)
  refine ⟨unpackMcisX z, unpackMcisP z, unpackMcisS z,
    (isQUBOMinSol_packCitbVars_iff_isCitbMin N G₂ α β γ δ ε _ _ _).mp ?_⟩
  simpa using hz

/-- Existence of a global binary minimizer `IsCitbCubeMin` for every hypercube dimension `n`. -/
theorem exists_isCitbCubeMin (n : ℕ) (α β γ δ ε : ℝ) :
    ∃ x p s, IsCitbCubeMin n α β γ δ ε x p s :=
  exists_isCitbMin (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β γ δ ε

end QuboMatrixBridge

/-! ### Section 3: Longest Induced Cycle Correctness and Optimality -/

section LongestInducedCycle

/-- Canonical induced-subgraph isomorphism
`(citbGadgetGraph N).induce (citbCycleSet k) ≃g G₂.induce (Set.range f)` induced by a cycle
embedding `f : SimpleGraph.cycleGraph (k.1 + 4) ↪g G₂`. -/
noncomputable def citbCycleEmbeddingIso {V₂ : Type*} {N : ℕ} {G₂ : SimpleGraph V₂}
    (k : Fin (N - 2)) (f : SimpleGraph.cycleGraph (k.1 + 4) ↪g G₂) :
    (citbGadgetGraph N).induce (citbCycleSet k) ≃g G₂.induce (Set.range f) :=
  (citbCycleIso k).symm.trans ((SimpleGraph.induceUnivIso _).symm.trans (embeddingToInduceIso f))

/-- Exact `quboCitb` value `-((k.1 + 4 : ℕ) : ℝ) * γ` achieved by the canonical indicator
triple associated with `f : SimpleGraph.cycleGraph (k.1 + 4) ↪g G₂`. -/
theorem quboCitb_isoInd_cycle_eq {V₂ : Type*} [Fintype V₂] {N : ℕ} {G₂ : SimpleGraph V₂}
    (α β γ δ ε : ℝ) (k : Fin (N - 2)) (f : SimpleGraph.cycleGraph (k.1 + 4) ↪g G₂) :
    quboCitb N G₂ α β γ δ ε
        (isoIndX (citbCycleSet k) (Set.range f) (citbCycleEmbeddingIso k f))
        (isoIndP (citbCycleSet k)) (isoIndS (Set.range f)) =
      -((k.1 + 4 : ℕ) : ℝ) * γ := by
  classical
  have hpen := isoInd_penalties_eq (citbGadgetGraph N) G₂ (citbCycleSet k) (Set.range f)
    (citbCycleEmbeddingIso k f)
  have hmem : ∀ v : CitbVertex N, isoIndP (citbCycleSet k) v = 1 ↔ v ∈ citbCycleSet k := by
    intro v
    rw [isoIndP_apply]
    split_ifs with hv <;> simp [hv]
  have hhc : hcCitb (isoIndP (citbCycleSet k)) = 0 :=
    hcCitb_eq_zero_of_iff_mem_citbCycleSet k (isBinaryVec_isoIndP _) hmem
  have hhr : hrCitb (isoIndP (citbCycleSet k)) = 0 :=
    hrCitb_eq_zero_of_iff_mem_citbCycleSet k (isBinaryVec_isoIndP _) hmem
  rw [quboCitb_apply, quboMcis_apply, hpen.1, hpen.2.1, hpen.2.2,
    ncard_citbCycleSet k, hhc, hhr]
  ring

private lemma quboCitb_eq_neg_card_mul_of_penalties {V₂ : Type*} [Fintype V₂] {N : ℕ}
    {G₂ : SimpleGraph V₂} {α β γ δ ε : ℝ} {x : CitbVertex N → V₂ → ℝ}
    {p : CitbVertex N → ℝ} {s : V₂ → ℝ} (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x))
    (hp : UnitCommitment.IsBinaryVec p) (hs : UnitCommitment.IsBinaryVec s)
    (hha : haMcis x p s = 0) (hhb : hbTerm (citbGadgetGraph N) G₂ x = 0)
    (hhc : hcCitb p = 0) (hhr : hrCitb p = 0) :
    quboCitb N G₂ α β γ δ ε x p s = -((domFinset x).card : ℝ) * γ := by
  have hchar := (haMcis_eq_zero_and_hbTerm_eq_zero_iff (citbGadgetGraph N) G₂ hx hp hs).mp
    ⟨hha, hhb⟩
  rw [quboCitb_apply, quboMcis_apply, hha, hhb, hhc, hhr,
    hoTerm_eq_neg_card_domFinset hchar.2.1]
  ring

/-- **General Longest-Induced-Cycle Correctness Theorem**: for `3 ≤ N`, `Fintype.card V₂ ≤ N + 1`,
an existing induced cycle in `G₂` of length `4 ≤ L₀ ≤ N + 1`, `0 < γ`, `N * γ < δ`, `N * γ < ε`,
and `γ + δ + ε < α, β`, every global minimizer `(x, p, s)` of `quboCitb N G₂ α β γ δ ε` zeroes all
four penalties (`H_A`, `H_B`, `H_C`, `H_R`) and yields an induced cycle in `G₂` of length
`4 ≤ (domFinset x).card ≤ N + 1`. -/
theorem citb_minimizer_isInducedCycle {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 3 ≤ N)
    (G₂ : SimpleGraph V₂) (hcard : Fintype.card V₂ ≤ N + 1)
    (hL₀ : ∃ L₀, 4 ≤ L₀ ∧ L₀ ≤ N + 1 ∧ G₂.HasInducedCycle L₀)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (N : ℝ) * γ < δ) (hε : (N : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    {x : CitbVertex N → V₂ → ℝ} {p : CitbVertex N → ℝ} {s : V₂ → ℝ}
    (hmin : IsCitbMin N G₂ α β γ δ ε x p s) :
    haMcis x p s = 0 ∧ hbTerm (citbGadgetGraph N) G₂ x = 0 ∧
      hcCitb p = 0 ∧ hrCitb p = 0 ∧
      IsInducedPartialIso (citbGadgetGraph N) G₂ x ∧
      Nonempty ((citbGadgetGraph N).induce (domSet x) ≃g G₂.induce (ranSet x)) ∧
      (∃ k : Fin (N - 2), domSet x = citbCycleSet k) ∧
      4 ≤ (domFinset x).card ∧ (domFinset x).card ≤ N + 1 ∧
      Nonempty (SimpleGraph.cycleGraph (domFinset x).card ≃g
        (citbGadgetGraph N).induce (domSet x)) ∧
      ((citbGadgetGraph N).induce (domSet x)).Connected ∧
      G₂.HasInducedCycle (domFinset x).card := by
  classical
  obtain ⟨L₀, hL₀_ge, hL₀_le, ⟨f₀⟩⟩ := hL₀
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin (N - 2), L₀ = k₀.1 + 4 :=
    ⟨⟨L₀ - 4, by omega⟩, by dsimp; omega⟩
  have href_le : quboCitb N G₂ α β γ δ ε x p s ≤ -4 * γ := by
    have hle := hmin.le (isBinaryMatrix_isoIndX (citbCycleSet k₀) (Set.range f₀)
        (citbCycleEmbeddingIso k₀ f₀))
      (isBinaryVec_isoIndP (citbCycleSet k₀)) (isBinaryVec_isoIndS (Set.range f₀))
    rw [quboCitb_isoInd_cycle_eq] at hle
    have hk₀4 : (4 : ℝ) ≤ ((k₀.1 + 4 : ℕ) : ℝ) := by exact_mod_cast hL₀_ge
    nlinarith
  have hx : UnitCommitment.IsBinaryMatrix (Matrix.of x) := hmin.isBinaryMatrix
  have hp : UnitCommitment.IsBinaryVec p := hmin.isBinaryVec_p
  have hs : UnitCommitment.IsBinaryVec s := hmin.isBinaryVec_s
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hδ_pos : 0 < δ := lt_of_le_of_lt (mul_nonneg hN0 hγ.le) hδ
  have hε_pos : 0 < ε := lt_of_le_of_lt (mul_nonneg hN0 hγ.le) hε
  have hα_lb : (2 * (N : ℝ) + 1) * γ < α := by linarith
  have hβ_lb : (2 * (N : ℝ) + 1) * γ < β := by linarith
  have hα_pos : 0 < α := lt_of_le_of_lt (mul_nonneg (by linarith) hγ.le) hα_lb
  have hβ_pos : 0 < β := lt_of_le_of_lt (mul_nonneg (by linarith) hγ.le) hβ_lb
  have hho_lb : -(2 * (N : ℝ) - 2) ≤ hoTerm p := by
    rw [hoTerm_apply]
    have hsum : ∑ v : CitbVertex N, p v ≤ (Fintype.card (CitbVertex N) : ℝ) := by
      calc
        ∑ v : CitbVertex N, p v ≤ ∑ _v : CitbVertex N, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hp.le_one v
        _ = (Fintype.card (CitbVertex N) : ℝ) := by simp
    have hcard_citb : (Fintype.card (CitbVertex N) : ℝ) = 2 * (N : ℝ) - 2 := by
      rw [card_citbVertex]
      have h2le : 2 ≤ N := by omega
      zify [h2le]
      ring
    linarith
  have hγho_lb : -(2 * (N : ℝ) - 2) * γ ≤ γ * hoTerm p := by
    linarith [mul_le_mul_of_nonneg_left hho_lb hγ.le]
  have hha_nn : 0 ≤ α * haMcis x p s := mul_nonneg hα_pos.le (haMcis_nonneg x p s)
  have hhb_nn : 0 ≤ β * hbTerm (citbGadgetGraph N) G₂ x :=
    mul_nonneg hβ_pos.le (hbTerm_nonneg (citbGadgetGraph N) G₂ hx)
  have hhc_nn : 0 ≤ δ * hcCitb p := mul_nonneg hδ_pos.le (hcCitb_nonneg p)
  have hhr_nn : 0 ≤ ε * hrCitb p := mul_nonneg hε_pos.le (hrCitb_nonneg p)
  obtain ⟨ka, hka⟩ := exists_nat_haMcis hx hp hs
  have hka0 : ka = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (ka : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hha1 : α ≤ α * haMcis x p s := by
      rw [hka]
      nlinarith
    rw [quboCitb_apply, quboMcis_apply] at href_le
    linarith
  have hha0 : haMcis x p s = 0 := by rw [hka, hka0, Nat.cast_zero]
  obtain ⟨kb, hkb⟩ := exists_nat_hbTerm (citbGadgetGraph N) G₂ hx
  have hkb0 : kb = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (kb : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hhb1 : β ≤ β * hbTerm (citbGadgetGraph N) G₂ x := by
      rw [hkb]
      nlinarith
    rw [quboCitb_apply, quboMcis_apply] at href_le
    linarith
  have hhb0 : hbTerm (citbGadgetGraph N) G₂ x = 0 := by rw [hkb, hkb0, Nat.cast_zero]
  obtain ⟨hiso, hp_ind, _⟩ :=
    (haMcis_eq_zero_and_hbTerm_eq_zero_iff (citbGadgetGraph N) G₂ hx hp hs).mp ⟨hha0, hhb0⟩
  have hdom_le : (domFinset x).card ≤ N + 1 := by
    rw [hiso.card_domFinset_eq_card_ranFinset]
    exact le_trans (Finset.card_le_univ (ranFinset x)) hcard
  have hho_eq : hoTerm p = -((domFinset x).card : ℝ) := hoTerm_eq_neg_card_domFinset hp_ind
  have hγho_tight : -((N : ℝ) + 1) * γ ≤ γ * hoTerm p := by
    have hcast : ((domFinset x).card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hdom_le
    rw [hho_eq]
    nlinarith
  obtain ⟨kc, hkc⟩ := exists_nat_hcCitb hp
  have hkc0 : kc = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (kc : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hhc1 : δ ≤ δ * hcCitb p := by
      rw [hkc]
      nlinarith
    rw [quboCitb_apply, quboMcis_apply] at href_le
    linarith
  have hhc0 : hcCitb p = 0 := by rw [hkc, hkc0, Nat.cast_zero]
  obtain ⟨kr, hkr⟩ := exists_nat_hrCitb hp
  have hkr0 : kr = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (kr : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hhr1 : ε ≤ ε * hrCitb p := by
      rw [hkr]
      nlinarith
    rw [quboCitb_apply, quboMcis_apply] at href_le
    linarith
  have hhr0 : hrCitb p = 0 := by rw [hkr, hkr0, Nat.cast_zero]
  obtain ⟨k, hk_iff⟩ := (hcCitb_eq_zero_and_hrCitb_eq_zero_iff hN hp).mp ⟨hhc0, hhr0⟩
  have hdom_eq : domSet x = citbCycleSet k := by
    ext v
    have hp1 : p v = 1 ↔ v ∈ domSet x := by
      rw [hp_ind v, ← coe_domFinset, Finset.mem_coe]
      split_ifs with hv <;> simp [hv]
    exact hp1.symm.trans (hk_iff v)
  have hcard_eq : (domFinset x).card = k.1 + 4 := by
    rw [← ncard_domSet_eq_card_domFinset, hdom_eq, ncard_citbCycleSet]
  have hcyc_iso :
      Nonempty (SimpleGraph.cycleGraph (domFinset x).card ≃g
        (citbGadgetGraph N).induce (domSet x)) := by
    rw [hcard_eq, hdom_eq]
    exact ⟨citbCycleIso k⟩
  have hconn : ((citbGadgetGraph N).induce (domSet x)).Connected := by
    rw [hdom_eq]
    exact connected_induce_citbCycleSet k
  have hcyc_G2 : G₂.HasInducedCycle (domFinset x).card := by
    obtain ⟨e⟩ := hcyc_iso
    exact ⟨(partialIsoEmbedding hiso).comp e.toEmbedding⟩
  exact ⟨hha0, hhb0, hhc0, hhr0, hiso, hiso.nonempty_iso, ⟨k, hdom_eq⟩,
    by omega, hdom_le, hcyc_iso, hconn, hcyc_G2⟩

/-- **Longest-Induced-Cycle Optimality Theorem**: under the hypotheses of
`citb_minimizer_isInducedCycle`, every induced cycle in `G₂` of length `4 ≤ L ≤ N + 1` satisfies
`L ≤ (domFinset x).card`. -/
theorem citb_minimizer_max_induced_cycle {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 3 ≤ N)
    (G₂ : SimpleGraph V₂) (hcard : Fintype.card V₂ ≤ N + 1)
    (hL₀ : ∃ L₀, 4 ≤ L₀ ∧ L₀ ≤ N + 1 ∧ G₂.HasInducedCycle L₀)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (N : ℝ) * γ < δ) (hε : (N : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    {x : CitbVertex N → V₂ → ℝ} {p : CitbVertex N → ℝ} {s : V₂ → ℝ}
    (hmin : IsCitbMin N G₂ α β γ δ ε x p s) :
    ∀ L : ℕ, 4 ≤ L → L ≤ N + 1 → G₂.HasInducedCycle L → L ≤ (domFinset x).card := by
  obtain ⟨hha0, hhb0, hhc0, hhr0, -⟩ :=
    citb_minimizer_isInducedCycle hN G₂ hcard hL₀ hγ hδ hε hα hβ hmin
  have hQx : quboCitb N G₂ α β γ δ ε x p s = -((domFinset x).card : ℝ) * γ :=
    quboCitb_eq_neg_card_mul_of_penalties hmin.isBinaryMatrix hmin.isBinaryVec_p
      hmin.isBinaryVec_s hha0 hhb0 hhc0 hhr0
  intro L hL4 hLN ⟨f⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin (N - 2), L = k.1 + 4 :=
    ⟨⟨L - 4, by omega⟩, by dsimp; omega⟩
  have hle := hmin.le
    (isBinaryMatrix_isoIndX (citbCycleSet k) (Set.range f) (citbCycleEmbeddingIso k f))
    (isBinaryVec_isoIndP (citbCycleSet k)) (isBinaryVec_isoIndS (Set.range f))
  rw [hQx, quboCitb_isoInd_cycle_eq] at hle
  have hcast : ((k.1 + 4 : ℕ) : ℝ) ≤ ((domFinset x).card : ℝ) := by nlinarith
  exact_mod_cast hcast

/-- Converse optimality for `quboCitb`: any induced cycle `f : SimpleGraph.cycleGraph (k.1 + 4) ↪g
G₂` of maximum length among `4 ≤ L ≤ N + 1` yields a global minimizer `IsCitbMin` via its
indicator triple `(isoIndX, isoIndP, isoIndS)` on `citbCycleSet k`. -/
theorem citb_minimizer_isoInd_of_longest_induced_cycle
    {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 3 ≤ N) (G₂ : SimpleGraph V₂)
    (hcard : Fintype.card V₂ ≤ N + 1)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (N : ℝ) * γ < δ) (hε : (N : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    (k : Fin (N - 2)) (f : SimpleGraph.cycleGraph (k.1 + 4) ↪g G₂)
    (hmax : ∀ L : ℕ, 4 ≤ L → L ≤ N + 1 → G₂.HasInducedCycle L → L ≤ k.1 + 4) :
    IsCitbMin N G₂ α β γ δ ε
      (isoIndX (citbCycleSet k) (Set.range f) (citbCycleEmbeddingIso k f))
      (isoIndP (citbCycleSet k)) (isoIndS (Set.range f)) := by
  refine ⟨isBinaryMatrix_isoIndX _ _ _, isBinaryVec_isoIndP _, isBinaryVec_isoIndS _, ?_⟩
  intro x' p' s' hx' hp' hs'
  obtain ⟨x₀, p₀, s₀, hmin₀⟩ := exists_isCitbMin N G₂ α β γ δ ε
  have hL₀ : ∃ L₀, 4 ≤ L₀ ∧ L₀ ≤ N + 1 ∧ G₂.HasInducedCycle L₀ :=
    ⟨k.1 + 4, by omega, by omega, ⟨f⟩⟩
  obtain ⟨hha0, hhb0, hhc0, hhr0, _, _, _, hge4, hleN, _, _, hcyc0⟩ :=
    citb_minimizer_isInducedCycle hN G₂ hcard hL₀ hγ hδ hε hα hβ hmin₀
  have hQx₀ : quboCitb N G₂ α β γ δ ε x₀ p₀ s₀ = -((domFinset x₀).card : ℝ) * γ :=
    quboCitb_eq_neg_card_mul_of_penalties hmin₀.isBinaryMatrix hmin₀.isBinaryVec_p
      hmin₀.isBinaryVec_s hha0 hhb0 hhc0 hhr0
  have hcard_le : ((domFinset x₀).card : ℝ) ≤ ((k.1 + 4 : ℕ) : ℝ) := by
    exact_mod_cast hmax (domFinset x₀).card hge4 hleN hcyc0
  have hle0 :
      quboCitb N G₂ α β γ δ ε
          (isoIndX (citbCycleSet k) (Set.range f) (citbCycleEmbeddingIso k f))
          (isoIndP (citbCycleSet k)) (isoIndS (Set.range f)) ≤
        quboCitb N G₂ α β γ δ ε x₀ p₀ s₀ := by
    rw [quboCitb_isoInd_cycle_eq, hQx₀]
    nlinarith
  exact le_trans hle0 (hmin₀.le hx' hp' hs')

end LongestInducedCycle

/-! ### Section 4: Coil-in-the-Box Specialization to Hypercubes `Q_n` -/

section HypercubeCitb

/-- Every hypercube `SimpleGraph.hypercubeGraph n` of dimension `n ≥ 2` contains an induced
`4`-cycle. -/
theorem hasInducedCycle_four_hypercubeGraph {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.hypercubeGraph n).HasInducedCycle 4 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := Fin.ext_iff.not.mpr (by dsimp [i₀, i₁]; omega)
  let v : Fin 4 → (Fin n → Bool)
    | 0 => fun _ ↦ false
    | 1 => fun j ↦ decide (j = i₀)
    | 2 => fun j ↦ decide (j = i₀ ∨ j = i₁)
    | 3 => fun j ↦ decide (j = i₁)
  have h01 : (SimpleGraph.hypercubeGraph n).Adj (v 0) (v 1) :=
    ⟨i₀, by simp [v], fun j hj ↦ by simp [v, hj]⟩
  have h12 : (SimpleGraph.hypercubeGraph n).Adj (v 1) (v 2) :=
    ⟨i₁, by simp [v, hi_ne.symm], fun j hj ↦ by simp [v, hj]⟩
  have h23 : (SimpleGraph.hypercubeGraph n).Adj (v 2) (v 3) :=
    ⟨i₀, by simp [v, hi_ne], fun j hj ↦ by simp [v, hj]⟩
  have h30 : (SimpleGraph.hypercubeGraph n).Adj (v 3) (v 0) :=
    ⟨i₁, by simp [v], fun j hj ↦ by simp [v, hj]⟩
  have hn02 : ¬(SimpleGraph.hypercubeGraph n).Adj (v 0) (v 2) := by
    rintro ⟨i, _, heq⟩
    by_cases hi : i = i₀
    · subst hi
      have h := heq i₁ hi_ne.symm
      simp [v] at h
    · have h := heq i₀ (Ne.symm hi)
      simp [v] at h
  have hn13 : ¬(SimpleGraph.hypercubeGraph n).Adj (v 1) (v 3) := by
    rintro ⟨i, _, heq⟩
    by_cases hi : i = i₀
    · subst hi
      have h := heq i₁ hi_ne.symm
      simp [v, hi_ne.symm] at h
    · have h := heq i₀ (Ne.symm hi)
      simp [v, hi_ne] at h
  have hadj : ∀ a b : Fin 4,
      (SimpleGraph.hypercubeGraph n).Adj (v a) (v b) ↔ (SimpleGraph.cycleGraph 4).Adj a b := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨fun h ↦ absurd h (SimpleGraph.irrefl _), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
    · exact ⟨fun h ↦ absurd h hn02, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h30.symm⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h01.symm⟩
    · exact ⟨fun h ↦ absurd h (SimpleGraph.irrefl _), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h12⟩
    · exact ⟨fun h ↦ absurd h hn13, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd (SimpleGraph.adj_symm _ h) hn02, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h12.symm⟩
    · exact ⟨fun h ↦ absurd h (SimpleGraph.irrefl _), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h30⟩
    · exact ⟨fun h ↦ absurd (SimpleGraph.adj_symm _ h) hn13, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h23.symm⟩
    · exact ⟨fun h ↦ absurd h (SimpleGraph.irrefl _), fun h ↦ absurd h (by decide)⟩
  have hinj : Function.Injective v := by
    intro a b hab
    have h₀ := congrFun hab i₀
    have h₁ := congrFun hab i₁
    fin_cases a <;> fin_cases b <;> simp [v, hi_ne, hi_ne.symm] at h₀ h₁ ⊢
  exact ⟨⟨⟨v, hinj⟩, hadj _ _⟩⟩

private lemma citbCube_setup {n : ℕ} (hn : 2 ≤ n) {γ δ ε : ℝ} (hγ : 0 < γ)
    (hδ : (2 ^ n : ℝ) * γ < δ) (hε : (2 ^ n : ℝ) * γ < ε) :
    3 ≤ 2 ^ n - 1 ∧
      Fintype.card (Fin n → Bool) ≤ (2 ^ n - 1) + 1 ∧
      ((2 ^ n - 1 : ℕ) : ℝ) * γ < δ ∧
      ((2 ^ n - 1 : ℕ) : ℝ) * γ < ε ∧
      (∃ L₀, 4 ≤ L₀ ∧ L₀ ≤ (2 ^ n - 1) + 1 ∧
        (SimpleGraph.hypercubeGraph n).HasInducedCycle L₀) := by
  have hpow4 : 4 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hn)
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp [Fintype.card_pi]
  have hcast_lt : ((2 ^ n - 1 : ℕ) : ℝ) < (2 ^ n : ℝ) := by
    exact_mod_cast (by omega : 2 ^ n - 1 < 2 ^ n)
  have hmul_lt : ((2 ^ n - 1 : ℕ) : ℝ) * γ < (2 ^ n : ℝ) * γ :=
    mul_lt_mul_of_pos_right hcast_lt hγ
  refine ⟨by omega, by omega, lt_trans hmul_lt hδ, lt_trans hmul_lt hε,
    4, le_rfl, by omega, hasInducedCycle_four_hypercubeGraph hn⟩

/-- **CITB QUBO Correctness Theorem**: for hypercube dimension `2 ≤ n`, `0 < γ`, `2^n γ < δ, ε`,
and `γ + δ + ε < α, β`, every global binary minimizer `(x, p, s)` of `quboCitbCube n α β γ δ ε`
encodes an induced cycle subgraph `(citbGadgetGraph (2 ^ n - 1))[A_x] ≃ Q_n[B_x]` of length
`4 ≤ |A_x| ≤ 2 ^ n`. -/
theorem citbCube_minimizer_correct {n : ℕ} (hn : 2 ≤ n)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (2 ^ n : ℝ) * γ < δ) (hε : (2 ^ n : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    {x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ}
    {p : CitbVertex (2 ^ n - 1) → ℝ} {s : (Fin n → Bool) → ℝ}
    (hmin : IsCitbCubeMin n α β γ δ ε x p s) :
    haMcis x p s = 0 ∧
      hbTerm (citbGadgetGraph (2 ^ n - 1)) (SimpleGraph.hypercubeGraph n) x = 0 ∧
      hcCitb p = 0 ∧ hrCitb p = 0 ∧
      IsInducedPartialIso (citbGadgetGraph (2 ^ n - 1)) (SimpleGraph.hypercubeGraph n) x ∧
      Nonempty ((citbGadgetGraph (2 ^ n - 1)).induce (domSet x) ≃g
        (SimpleGraph.hypercubeGraph n).induce (ranSet x)) ∧
      (∃ k : Fin (2 ^ n - 1 - 2), domSet x = citbCycleSet k) ∧
      4 ≤ (domFinset x).card ∧ (domFinset x).card ≤ 2 ^ n ∧
      Nonempty (SimpleGraph.cycleGraph (domFinset x).card ≃g
        (citbGadgetGraph (2 ^ n - 1)).induce (domSet x)) ∧
      ((citbGadgetGraph (2 ^ n - 1)).induce (domSet x)).Connected ∧
      (SimpleGraph.hypercubeGraph n).HasInducedCycle (domFinset x).card := by
  obtain ⟨hN, hcard, hδ', hε', hL₀⟩ := citbCube_setup hn hγ hδ hε
  have hres := citb_minimizer_isInducedCycle hN (SimpleGraph.hypercubeGraph n)
    hcard hL₀ hγ hδ' hε' hα hβ hmin
  have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1, by omega, hres.2.2.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Coil-in-the-Box Optimality Theorem**: for `2 ≤ n` and `0 < γ`, `2^n γ < δ, ε`,
`γ + δ + ε < α, β`, any global minimizer `(x, p, s)` of `quboCitbCube n α β γ δ ε` achieves
at least the length of every induced cycle (`3 ≤ L`) in `SimpleGraph.hypercubeGraph n`. -/
theorem citbCube_minimizer_max_coil {n : ℕ} (hn : 2 ≤ n)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (2 ^ n : ℝ) * γ < δ) (hε : (2 ^ n : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    {x : CitbVertex (2 ^ n - 1) → (Fin n → Bool) → ℝ}
    {p : CitbVertex (2 ^ n - 1) → ℝ} {s : (Fin n → Bool) → ℝ}
    (hmin : IsCitbCubeMin n α β γ δ ε x p s) :
    ∀ L : ℕ, 3 ≤ L → (SimpleGraph.hypercubeGraph n).HasInducedCycle L → L ≤ (domFinset x).card := by
  obtain ⟨hN, hcard, hδ', hε', hL₀⟩ := citbCube_setup hn hγ hδ hε
  intro L hL3 hL
  have hno3 : ¬(SimpleGraph.hypercubeGraph n).HasInducedCycle 3 :=
    (SimpleGraph.isBipartite_hypercubeGraph n).isC3C5Free.1
  have hL4 : 4 ≤ L := by
    by_contra hlt
    have heq : L = 3 := by omega
    exact hno3 (heq ▸ hL)
  have hLN : L ≤ (2 ^ n - 1) + 1 := by
    have hle_card := hL.card_le
    have hcard_eq : Fintype.card (Fin n → Bool) = 2 ^ n := by simp [Fintype.card_pi]
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  exact citb_minimizer_max_induced_cycle hN (SimpleGraph.hypercubeGraph n)
    hcard hL₀ hγ hδ' hε' hα hβ hmin L hL4 hLN hL

/-- Converse optimality for `quboCitbCube`: any induced cycle `f : SimpleGraph.cycleGraph (k.1 + 4)
↪g SimpleGraph.hypercubeGraph n` of maximum coil length yields a global minimizer
`IsCitbCubeMin n α β γ δ ε` via `(isoIndX, isoIndP, isoIndS)`. -/
theorem citbCube_minimizer_isoInd_of_longest_induced_coil {n : ℕ} (hn : 2 ≤ n)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (2 ^ n : ℝ) * γ < δ) (hε : (2 ^ n : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    (k : Fin (2 ^ n - 1 - 2))
    (f : SimpleGraph.cycleGraph (k.1 + 4) ↪g SimpleGraph.hypercubeGraph n)
    (hmax : ∀ L : ℕ, 3 ≤ L → (SimpleGraph.hypercubeGraph n).HasInducedCycle L → L ≤ k.1 + 4) :
    IsCitbCubeMin n α β γ δ ε
      (isoIndX (citbCycleSet k) (Set.range f) (citbCycleEmbeddingIso k f))
      (isoIndP (citbCycleSet k)) (isoIndS (Set.range f)) := by
  obtain ⟨hN, hcard, hδ', hε', _⟩ := citbCube_setup hn hγ hδ hε
  exact citb_minimizer_isoInd_of_longest_induced_cycle hN (SimpleGraph.hypercubeGraph n)
    hcard hγ hδ' hε' hα hβ k f fun L hL4 _ hL ↦ hmax L (by omega) hL

end HypercubeCitb

end Papers.arxiv_2409_04476
