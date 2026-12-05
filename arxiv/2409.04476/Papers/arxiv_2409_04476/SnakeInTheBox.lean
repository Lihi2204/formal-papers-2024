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

public import PaperLib.Combinatorics.Grid.InfinitePath
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Defs
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Penalized
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.QuboBridge
public import Papers.arxiv_2409_04476.SnakeInTheBox.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO Formulation and Correctness for Snake-in-the-Box and Longest Induced Path

Formalization in Lean 4 under standard Lean axioms of the Snake-in-the-Box (SITB) and general
longest-induced-path QUBO formulations, canonical `Optimization.Qubo.quboObj` matrix bridge,
correctness and optimality theorems, concrete Section V-A snakes on
`Q_3` and `Q_5`, Table I small-dimension optimality (`n = 1, 2, 3`), and joint non-vacuity witness
from Fuidio, Canale, and Sotelo, *"QUBO formulation for the Snake-in-the-box and Coil-in-the-box
problems"*, `arXiv:2409.04476v1`.

## Main declarations

- **SITB and longest-induced-path QUBO objectives**:
  `quboSitb`, `quboSitb_def`, `quboSitb_apply`, `IsSitbMin`, `isSitbMin_def`, `isSitbMin_iff`,
  `quboSitbCube`, `quboSitbCube_def`, `quboSitbCube_apply`, `IsSitbCubeMin`, `isSitbCubeMin_def`,
  `isSitbCubeMin_iff`.
- **Canonical `Optimization.Qubo.quboObj` matrix realization**:
  `sitbQuboMatrix`, `sitbQuboMatrix_def`, `sitbQuboLinear`, `sitbQuboLinear_def`,
  `sitbQuboConst`, `sitbQuboConst_def`, `isSymm_sitbQuboMatrix`, `quboObj_packSitbVars_eq`,
  `isQUBOMinSol_packSitbVars_iff_isSitbMin`, `exists_isSitbMin`, `exists_isSitbCubeMin`.
- **General longest-induced-path correctness and optimality**:
  `sitb_minimizer_isInducedPath`, `sitb_minimizer_max_induced_path`,
  `sitb_minimizer_longest_induced_path`, `sitb_minimizer_isoInd_of_longest_induced_path`.
- **Hypercube SITB correctness**:
  `sitbCube_minimizer_correct`, `hcSitb_eq_one_of_sitbCube_min`, `isQUBOMinSol_sitbCube_correct`.
- **Section V-A snakes, Table I optimality (`n = 1, 2, 3`), and non-vacuity**:
  `qpuSnake3`, `hybridSnake5`, `simulatedSnake5`, `sitbCube_opt_one`, `sitbCube_opt_two`,
  `sitbCube_opt_three`, `exists_sitbCube_joint_witness`.

## Source correspondence

- Section I Table I (lines 66–91): `sitbCube_opt_one`, `sitbCube_opt_two`, `sitbCube_opt_three`.
- Section III-C (`\label{QUBO_SITB}`–`\label{HCSITB}`, lines 190–221): `quboSitb`,
  `quboSitbCube`, `IsSitbMin`, `IsSitbCubeMin`, `sitbQuboMatrix`, `sitbQuboLinear`,
  `sitbQuboConst`, `quboObj_packSitbVars_eq`, `isQUBOMinSol_packSitbVars_iff_isSitbMin`,
  `isQUBOMinSol_sitbCube_correct`.
- Section III-E (lines 358–366): `sitb_minimizer_isInducedPath`, `sitb_minimizer_max_induced_path`,
  `sitb_minimizer_longest_induced_path`, `sitb_minimizer_isoInd_of_longest_induced_path`.
- Section IV-B & Appendix VI-C (`\label{theorem_SITB}`, lines 395–399 and 798–860):
  `sitbCube_minimizer_correct`, `hcSitb_eq_one_of_sitbCube_min`.
- Section V-A (lines 421–476): `hybridSnake5`, `simulatedSnake5`, `qpuSnake3`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: SITB and Longest Induced Path QUBO Formulations -/

section SitbFormulation

/-- QUBO objective `Q = \alpha H_A + \beta H_B + \gamma H_O + \delta H_C` for the longest
induced path (and SITB when `G₂ = Q_n`) problem of order at most `N`. -/
noncomputable def quboSitb {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) : ℝ :=
  quboMcis (SimpleGraph.pathGraph N) G₂ α β γ x p s + δ * hcSitb hN p

lemma quboSitb_def {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) :
    quboSitb hN G₂ α β γ δ x p s =
      quboMcis (SimpleGraph.pathGraph N) G₂ α β γ x p s + δ * hcSitb hN p := by rfl

@[simp, grind =] lemma quboSitb_apply {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) :
    quboSitb hN G₂ α β γ δ x p s =
      quboMcis (SimpleGraph.pathGraph N) G₂ α β γ x p s + δ * hcSitb hN p := by rfl

/-- Predicate asserting that `(x, p, s)` is a global binary minimizer of `quboSitb hN G₂`. -/
def IsSitbMin {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) : Prop :=
  UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
    UnitCommitment.IsBinaryVec s ∧
    ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
      UnitCommitment.IsBinaryVec s' →
      quboSitb hN G₂ α β γ δ x p s ≤ quboSitb hN G₂ α β γ δ x' p' s'

lemma isSitbMin_def {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) :
    IsSitbMin hN G₂ α β γ δ x p s =
      (UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
          UnitCommitment.IsBinaryVec s' →
          quboSitb hN G₂ α β γ δ x p s ≤ quboSitb hN G₂ α β γ δ x' p' s') := by rfl

@[simp, grind =] lemma isSitbMin_iff {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) :
    IsSitbMin hN G₂ α β γ δ x p s ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
          UnitCommitment.IsBinaryVec s' →
          quboSitb hN G₂ α β γ δ x p s ≤ quboSitb hN G₂ α β γ δ x' p' s' := Iff.rfl

/-- SITB QUBO objective specialized to `G₁ = P_{2^n}` and `G₂ = Q_n`. -/
noncomputable def quboSitbCube (n : ℕ) (α β γ δ : ℝ) :
    (Fin (2 ^ n) → (Fin n → Bool) → ℝ) → (Fin (2 ^ n) → ℝ) → ((Fin n → Bool) → ℝ) → ℝ :=
  quboSitb (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ

lemma quboSitbCube_def (n : ℕ) (α β γ δ : ℝ) :
    quboSitbCube n α β γ δ =
      quboSitb (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ := by rfl

@[simp] lemma quboSitbCube_apply (n : ℕ) (α β γ δ : ℝ)
    (x : Fin (2 ^ n) → (Fin n → Bool) → ℝ) (p : Fin (2 ^ n) → ℝ)
    (s : (Fin n → Bool) → ℝ) :
    quboSitbCube n α β γ δ x p s =
      quboSitb (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ x p s := by rfl

/-- Global binary minimizer predicate for `quboSitbCube n α β γ δ`. -/
def IsSitbCubeMin (n : ℕ) (α β γ δ : ℝ) :
    (Fin (2 ^ n) → (Fin n → Bool) → ℝ) → (Fin (2 ^ n) → ℝ) → ((Fin n → Bool) → ℝ) → Prop :=
  IsSitbMin (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ

lemma isSitbCubeMin_def (n : ℕ) (α β γ δ : ℝ) :
    IsSitbCubeMin n α β γ δ =
      IsSitbMin (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ := by rfl

lemma isSitbCubeMin_iff (n : ℕ) (α β γ δ : ℝ)
    (x : Fin (2 ^ n) → (Fin n → Bool) → ℝ) (p : Fin (2 ^ n) → ℝ)
    (s : (Fin n → Bool) → ℝ) :
    IsSitbCubeMin n α β γ δ x p s ↔
      IsSitbMin (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ x p s := Iff.rfl

end SitbFormulation

/-! ### Section 2: Canonical `Optimization.Qubo.quboObj` Matrix Realization -/

section SitbQuboBridge

/-- Symmetric quadratic matrix realizing `quboSitb` via `Optimization.Qubo.quboObj`. -/
noncomputable def sitbQuboMatrix {V₂ : Type*} (N : ℕ) (G₂ : SimpleGraph V₂) (α β δ : ℝ) :
    Matrix ((Fin N × V₂) ⊕ Fin N ⊕ V₂) ((Fin N × V₂) ⊕ Fin N ⊕ V₂) ℝ :=
  mcisPenalizedQuboMatrix (SimpleGraph.pathGraph N) G₂ α β (sitbPenaltyMatrix N δ)

lemma sitbQuboMatrix_def {V₂ : Type*} (N : ℕ) (G₂ : SimpleGraph V₂) (α β δ : ℝ) :
    sitbQuboMatrix N G₂ α β δ =
      mcisPenalizedQuboMatrix (SimpleGraph.pathGraph N) G₂ α β (sitbPenaltyMatrix N δ) := by
  rfl

/-- Linear vector realizing `quboSitb` via `Optimization.Qubo.quboObj`. -/
def sitbQuboLinear {V₂ : Type*} (N : ℕ) (hN : 0 < N) (γ δ : ℝ) :
    ((Fin N × V₂) ⊕ Fin N ⊕ V₂) → ℝ :=
  mcisPenalizedQuboLinear (V₂ := V₂) γ (sitbPenaltyLinear N hN δ)

lemma sitbQuboLinear_def {V₂ : Type*} (N : ℕ) (hN : 0 < N) (γ δ : ℝ) :
    (sitbQuboLinear N hN γ δ : ((Fin N × V₂) ⊕ Fin N ⊕ V₂) → ℝ) =
      mcisPenalizedQuboLinear (V₂ := V₂) γ (sitbPenaltyLinear N hN δ) := by rfl

/-- Constant offset `δ` realizing `quboSitb` via `Optimization.Qubo.quboObj`. -/
def sitbQuboConst (δ : ℝ) : ℝ := sitbPenaltyConst δ

lemma sitbQuboConst_def (δ : ℝ) : sitbQuboConst δ = sitbPenaltyConst δ := by rfl

/-- `sitbQuboMatrix N G₂ α β δ` is symmetric. -/
theorem isSymm_sitbQuboMatrix {V₂ : Type*} (N : ℕ) (G₂ : SimpleGraph V₂) (α β δ : ℝ) :
    (sitbQuboMatrix N G₂ α β δ).IsSymm := by
  rw [sitbQuboMatrix_def]
  exact isSymm_mcisPenalizedQuboMatrix (SimpleGraph.pathGraph N) G₂ α β
    (isSymm_sitbPenaltyMatrix N δ)

/-- Exact equality between `Optimization.Qubo.quboObj` and `quboSitb` on packed variables. -/
theorem quboObj_packSitbVars_eq {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.quboObj (sitbQuboMatrix N G₂ α β δ) (sitbQuboLinear N hN γ δ)
        (sitbQuboConst δ) (packMcisVars x p s) =
      quboSitb hN G₂ α β γ δ x p s := by
  rw [sitbQuboMatrix_def, sitbQuboLinear_def, sitbQuboConst_def,
    quboObj_mcisPenalized_packMcisVars, quboObj_sitbPenalty_eq, quboSitb_def]

/-- `Optimization.Qubo.IsQUBOMinSol` for `(sitbQuboMatrix, sitbQuboLinear, sitbQuboConst)` at
`packMcisVars x p s` is equivalent to `IsSitbMin hN G₂ α β γ δ x p s`. -/
theorem isQUBOMinSol_packSitbVars_iff_isSitbMin {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ)
    (x : Fin N → V₂ → ℝ) (p : Fin N → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (sitbQuboMatrix N G₂ α β δ) (sitbQuboLinear N hN γ δ)
        (sitbQuboConst δ) (packMcisVars x p s) ↔
      IsSitbMin hN G₂ α β γ δ x p s := by
  rw [sitbQuboMatrix_def, sitbQuboLinear_def, sitbQuboConst_def,
    isQUBOMinSol_mcisPenalized_packMcisVars_iff, isSitbMin_iff]
  simp only [quboObj_sitbPenalty_eq, quboSitb_def]

/-- Existence of a global binary minimizer `IsSitbMin hN G₂ α β γ δ`. -/
theorem exists_isSitbMin {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 0 < N)
    (G₂ : SimpleGraph V₂) (α β γ δ : ℝ) :
    ∃ x p s, IsSitbMin hN G₂ α β γ δ x p s := by
  obtain ⟨z, hz⟩ := Optimization.Qubo.exists_isQUBOMinSol
    (sitbQuboMatrix (V₂ := V₂) N G₂ α β δ) (sitbQuboLinear (V₂ := V₂) N hN γ δ)
    (sitbQuboConst δ)
  refine ⟨unpackMcisX z, unpackMcisP z, unpackMcisS z,
    (isQUBOMinSol_packSitbVars_iff_isSitbMin hN G₂ α β γ δ _ _ _).mp ?_⟩
  simpa using hz

/-- Existence of a global binary minimizer `IsSitbCubeMin n α β γ δ`. -/
theorem exists_isSitbCubeMin (n : ℕ) (α β γ δ : ℝ) :
    ∃ x p s, IsSitbCubeMin n α β γ δ x p s :=
  exists_isSitbMin (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ

end SitbQuboBridge

/-! ### Section 3: General Longest-Induced-Path Correctness & Optimality -/

section LongestInducedPath

private def singleVertexPathEmb {V₂ : Type*} (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    SimpleGraph.pathGraph 1 ↪g G₂ where
  toFun _ := v₂
  inj' a b _ := Subsingleton.elim a b
  map_rel_iff' {a b} := by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp

private lemma inducedPathWalk {V₂ : Type*} (G₂ : SimpleGraph V₂) {m : ℕ} (hm1 : 1 ≤ m)
    (f : SimpleGraph.pathGraph m ↪g G₂) :
    ∃ (u v : V₂) (w : G₂.Walk u v), w.IsInducedPath ∧ w.length + 1 = m := by
  by_cases hm_eq : m = 1
  · subst hm_eq
    exact ⟨f ⟨0, hm1⟩, f ⟨0, hm1⟩, SimpleGraph.Walk.nil,
      SimpleGraph.Walk.isInducedPath_nil _, rfl⟩
  · have hm2 : 2 ≤ m := by omega
    let idx : ℕ → Fin m := fun k ↦
      if hk : k < m then ⟨k, hk⟩
      else if (k - (m - 1)) % 2 = 1 then ⟨m - 2, by omega⟩
      else ⟨m - 1, by omega⟩
    have idx_lt : ∀ k (hk : k < m), idx k = ⟨k, hk⟩ := fun k hk ↦ by simp [idx, hk]
    have hadj : ∀ k : ℕ, G₂.Adj (f (idx k)) (f (idx (k + 1))) := fun k ↦ by
      refine f.map_rel_iff.mpr ?_
      rw [SimpleGraph.pathGraph_adj]
      by_cases hk1 : k + 1 < m
      · rw [idx_lt k (by omega), idx_lt (k + 1) hk1]
        exact Or.inl rfl
      · by_cases hk : k < m
        · have hkm : k = m - 1 := by omega
          subst hkm
          rw [idx_lt (m - 1) hk]
          have hge : ¬(m - 1 + 1 < m) := by omega
          have hmod : (m - 1 + 1 - (m - 1)) % 2 = 1 := by
            have : m - 1 + 1 - (m - 1) = 1 := by omega
            simp [this]
          simp only [idx, hge, ↓reduceDIte, hmod, ↓reduceIte]
          right; omega
        · have hge1 : ¬(k + 1 < m) := hk1
          have hstep : k + 1 - (m - 1) = (k - (m - 1)) + 1 := by omega
          rcases Nat.mod_two_eq_zero_or_one (k - (m - 1)) with h0 | h1
          · have hmod1 : (k + 1 - (m - 1)) % 2 = 1 := by omega
            simp only [idx, hk, hge1, ↓reduceDIte, h0, hmod1]
            norm_num
            right; omega
          · have hmod0 : (k + 1 - (m - 1)) % 2 = 0 := by omega
            simp only [idx, hk, hge1, ↓reduceDIte, h1, hmod0]
            norm_num
            left; omega
    let w := SimpleGraph.Walk.ofChain (fun k ↦ f (idx k)) hadj 0 (m - 1)
    refine ⟨f (idx 0), f (idx (0 + (m - 1))), w, ?_, ?_⟩
    · refine SimpleGraph.Walk.isInducedPath_ofChain (fun k ↦ f (idx k)) hadj 0 (m - 1) ?_ ?_
      · intro i hi j hj heq
        simp only [zero_add] at heq
        rw [idx_lt i (by omega), idx_lt j (by omega)] at heq
        exact congrArg Fin.val (f.injective heq)
      · intro i hi j hj hrel
        simp only [zero_add] at hrel
        rw [idx_lt i (by omega), idx_lt j (by omega)] at hrel
        have hpadj := f.map_rel_iff.mp hrel
        rwa [SimpleGraph.pathGraph_adj] at hpadj
    · rw [SimpleGraph.Walk.length_ofChain]
      omega

private lemma sitb_minimizer_structure {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {N : ℕ}
    (hN : 0 < N) (G₂ : SimpleGraph V₂) {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (N : ℝ) * γ < δ)
    {x : Fin N → V₂ → ℝ} {p : Fin N → ℝ} {s : V₂ → ℝ}
    (hmin : IsSitbMin hN G₂ α β γ δ x p s) :
    haMcis x p s = 0 ∧
      hbTerm (SimpleGraph.pathGraph N) G₂ x = 0 ∧
      1 ≤ (domFinset x).card ∧
      (domFinset x).card ≤ N ∧
      domSet x = pathPrefixSet N (domFinset x).card ∧
      p = isoIndP (pathPrefixSet N (domFinset x).card) := by
  classical
  obtain ⟨hx, hp, hs, hle⟩ := (isSitbMin_iff hN G₂ α β γ δ x p s).mp hmin
  have hL : 0 ≤ 2 * δ := by linarith
  have hF : ∀ q q' : Fin N → ℝ, UnitCommitment.IsBinaryVec q → UnitCommitment.IsBinaryVec q' →
      (∃ u, ∀ w, w ≠ u → q' w = q w) → δ * hcSitb hN q' ≤ δ * hcSitb hN q + 2 * δ := by
    intro q q' hq hq' hsingle
    have hstep := hcSitb_single_update_le hN hq hq' hsingle
    linarith [mul_le_mul_of_nonneg_left hstep hδ_nonneg]
  obtain ⟨hha, hhb⟩ := penalized_mcis_lipschitz_minimizer (SimpleGraph.pathGraph N) G₂
    (fun q ↦ δ * hcSitb hN q) hL hF hγ hα hβ hx hp hs fun x' p' s' hx' hp' hs' ↦ by
    simpa [quboSitb_def] using hle x' p' s' hx' hp' hs'
  obtain ⟨hiso, hpind, _⟩ :=
    (haMcis_eq_zero_and_hbTerm_eq_zero_iff (SimpleGraph.pathGraph N) G₂ hx hp hs).mp ⟨hha, hhb⟩
  have hho : hoTerm p = -((domFinset x).card : ℝ) := hoTerm_eq_neg_card_domFinset hpind
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := lt_of_le_of_lt (mul_nonneg hNpos.le hγ.le) hδ
  have hQ_zero : quboSitb hN G₂ α β γ δ 0 0 0 = δ := by
    rw [quboSitb_def, quboMcis_def, haMcis_def, hbTerm_zero, hoTerm_def, hcSitb_zero]
    simp
  have hle_zero : quboSitb hN G₂ α β γ δ x p s ≤ δ := by
    have h := hle 0 0 0 UnitCommitment.IsBinaryMatrix.zero UnitCommitment.isBinaryVec_zero
      UnitCommitment.isBinaryVec_zero
    rwa [hQ_zero] at h
  have hcard_le : (domFinset x).card ≤ N := by
    simpa using Finset.card_le_univ (domFinset x)
  have hcard_le_real : ((domFinset x).card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hcard_le
  have hQ_val : quboSitb hN G₂ α β γ δ x p s =
      -γ * ((domFinset x).card : ℝ) + δ * hcSitb hN p := by
    rw [quboSitb_def, quboMcis_def, hha, hhb, hho]
    ring
  have hhc_lt_two : hcSitb hN p < 2 := by
    have hγcard : γ * ((domFinset x).card : ℝ) ≤ (N : ℝ) * γ := by
      nlinarith [hγ.le]
    have hmul : δ * hcSitb hN p < δ * 2 := by linarith
    exact lt_of_mul_lt_mul_left hmul hδ_pos.le
  obtain ⟨k_hc, hk_hc⟩ := exists_nat_hcSitb hN hp
  have hhc_le_one : hcSitb hN p ≤ 1 := by
    have hk_lt : k_hc < 2 := by
      have : (k_hc : ℝ) < (2 : ℕ) := by simpa [hk_hc] using hhc_lt_two
      exact Nat.cast_lt.mp this
    have hk_le : k_hc ≤ 1 := by omega
    have : (k_hc : ℝ) ≤ 1 := by exact_mod_cast hk_le
    rwa [hk_hc]
  obtain ⟨v₂⟩ := ‹Nonempty V₂›
  have hne_one : ∃ u : Fin N, p u = 1 := by
    by_contra hnone
    push Not at hnone
    have hp_zero : p = 0 := funext fun u ↦
      ((UnitCommitment.isBinaryVec_iff p).mp hp u).resolve_right (hnone u)
    have hdom_empty : domFinset x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hp1 : p u = 1 := by simp [hpind u, hu]
      rw [hp_zero] at hp1
      norm_num at hp1
    have hQx0 : quboSitb hN G₂ α β γ δ x p s = δ := by
      rw [hQ_val, hdom_empty, Finset.card_empty, Nat.cast_zero, hp_zero, hcSitb_zero]
      ring
    obtain ⟨ψ₁⟩ := pathGraph_embedding_lift (le_of_lt hN |>.trans' (Nat.zero_le _) |> fun _ ↦ hN)
      (singleVertexPathEmb G₂ v₂)
    let x₁ := isoIndX (pathPrefixSet N 1) (Set.range (singleVertexPathEmb G₂ v₂)) ψ₁
    let p₁ := isoIndP (pathPrefixSet N 1)
    let s₁ := isoIndS (Set.range (singleVertexPathEmb G₂ v₂))
    obtain ⟨hha1, hhb1, hho1⟩ := isoInd_penalties_eq (SimpleGraph.pathGraph N) G₂
      (pathPrefixSet N 1) (Set.range (singleVertexPathEmb G₂ v₂)) ψ₁
    have hhc1 : hcSitb hN p₁ ≤ 1 := by
      dsimp [p₁]
      rw [hcSitb_isoIndP_pathPrefixSet hN le_rfl hN]
      split_ifs <;> norm_num
    have hle1 := hle x₁ p₁ s₁ (isBinaryMatrix_isoIndX _ _ ψ₁) (isBinaryVec_isoIndP _)
      (isBinaryVec_isoIndS _)
    have hQ1 : quboSitb hN G₂ α β γ δ x₁ p₁ s₁ = -γ * 1 + δ * hcSitb hN p₁ := by
      rw [quboSitb_def, quboMcis_def, hha1, hhb1, hho1, ncard_pathPrefixSet hN]
      ring
    rw [hQx0, hQ1] at hle1
    linarith [mul_le_mul_of_nonneg_left hhc1 hδ_nonneg]
  obtain ⟨m, hm1, hmN, hm_iff⟩ := hcSitb_le_one_of_ne_zero hN hp hhc_le_one hne_one
  have hp_mem : ∀ u : Fin N, p u = 1 ↔ u ∈ domFinset x := fun u ↦ by
    rw [hpind u]
    split_ifs with hu
    · simp [hu]
    · simp [hu]
  have hdom_eq : domSet x = pathPrefixSet N m := by
    ext u
    rw [mem_domSet, ← mem_domFinset, ← hp_mem u, hm_iff u, mem_pathPrefixSet]
  have hm_card : m = (domFinset x).card := by
    rw [← ncard_domSet_eq_card_domFinset, hdom_eq, ncard_pathPrefixSet hmN]
  subst hm_card
  exact ⟨hha, hhb, hm1, hmN, hdom_eq,
    eq_isoIndP_of_iff hp fun u ↦ (hm_iff u).trans (mem_pathPrefixSet).symm⟩

/-- **Correctness of the longest-induced-path (and SITB) QUBO formulation**: every global binary
minimizer of `quboSitb` induces a partial graph isomorphism from a nonempty prefix of `P_N` into
`G₂`, hence yields a connected induced path subgraph and an induced path walk of length
`(domFinset x).card - 1` in `G₂`. -/
theorem sitb_minimizer_isInducedPath {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {N : ℕ}
    (hN : 0 < N) (G₂ : SimpleGraph V₂) {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (N : ℝ) * γ < δ)
    {x : Fin N → V₂ → ℝ} {p : Fin N → ℝ} {s : V₂ → ℝ}
    (hmin : IsSitbMin hN G₂ α β γ δ x p s) :
    haMcis x p s = 0 ∧
      hbTerm (SimpleGraph.pathGraph N) G₂ x = 0 ∧
      IsInducedPartialIso (SimpleGraph.pathGraph N) G₂ x ∧
      1 ≤ (domFinset x).card ∧
      Nonempty (SimpleGraph.pathGraph (domFinset x).card ≃g
        (SimpleGraph.pathGraph N).induce (domSet x)) ∧
      ((SimpleGraph.pathGraph N).induce (domSet x)).Connected ∧
      Nonempty (SimpleGraph.pathGraph (domFinset x).card ↪g G₂) ∧
      ∃ (u v : V₂) (w : G₂.Walk u v), w.IsInducedPath ∧ w.length + 1 = (domFinset x).card := by
  obtain ⟨hx, hp, hs, _⟩ := (isSitbMin_iff hN G₂ α β γ δ x p s).mp hmin
  obtain ⟨hha, hhb, hm1, hmN, hdom_eq, _⟩ :=
    sitb_minimizer_structure hN G₂ hγ hδ_nonneg hα hβ hδ hmin
  have hiso : IsInducedPartialIso (SimpleGraph.pathGraph N) G₂ x :=
    ((haMcis_eq_zero_and_hbTerm_eq_zero_iff (SimpleGraph.pathGraph N) G₂ hx hp hs).mp
      ⟨hha, hhb⟩).1
  let indIso : (SimpleGraph.pathGraph N).induce (pathPrefixSet N (domFinset x).card) ≃g
      (SimpleGraph.pathGraph N).induce (domSet x) :=
    { toFun := fun u ↦ ⟨u.1, by rw [hdom_eq]; exact u.2⟩
      invFun := fun u ↦ ⟨u.1, by rw [← hdom_eq]; exact u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e : SimpleGraph.pathGraph (domFinset x).card ≃g
      (SimpleGraph.pathGraph N).induce (domSet x) :=
    (pathGraphIsoInducePrefix hmN).trans indIso
  have hconn : ((SimpleGraph.pathGraph N).induce (domSet x)).Connected := by
    rw [hdom_eq]
    exact connected_induce_pathPrefixSet hm1 hmN
  let f : SimpleGraph.pathGraph (domFinset x).card ↪g G₂ :=
    (partialIsoEmbedding hiso).comp e.toEmbedding
  exact ⟨hha, hhb, hiso, hm1, ⟨e⟩, hconn, ⟨f⟩, inducedPathWalk G₂ hm1 f⟩

/-- **Optimality of the longest-induced-path QUBO minimizer**: any induced path of order `k ≤ N`
embedding into `G₂` satisfies `k ≤ (domFinset x).card`. -/
theorem sitb_minimizer_max_induced_path {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {N : ℕ}
    (hN : 0 < N) (G₂ : SimpleGraph V₂) {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (N : ℝ) * γ < δ)
    {x : Fin N → V₂ → ℝ} {p : Fin N → ℝ} {s : V₂ → ℝ}
    (hmin : IsSitbMin hN G₂ α β γ δ x p s) :
    ∀ k ≤ N, Nonempty (SimpleGraph.pathGraph k ↪g G₂) → k ≤ (domFinset x).card := by
  intro k hkN ⟨f⟩
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨hx, hp, hs, hle⟩ := (isSitbMin_iff hN G₂ α β γ δ x p s).mp hmin
    obtain ⟨hha, hhb, hm1, hmN, _, hp_eq⟩ :=
      sitb_minimizer_structure hN G₂ hγ hδ_nonneg hα hβ hδ hmin
    have hiso_char :=
      (haMcis_eq_zero_and_hbTerm_eq_zero_iff (SimpleGraph.pathGraph N) G₂ hx hp hs).mp
        ⟨hha, hhb⟩
    have hho : hoTerm p = -((domFinset x).card : ℝ) :=
      hoTerm_eq_neg_card_domFinset hiso_char.2.1
    by_cases hm_eq : (domFinset x).card = N
    · omega
    · have hhc : hcSitb hN p = 1 := by
        rw [hp_eq, hcSitb_isoIndP_pathPrefixSet hN hm1 hmN, ite_eq_right_iff.mpr (by omega)]
      obtain ⟨ψ⟩ := pathGraph_embedding_lift hkN f
      let x' := isoIndX (pathPrefixSet N k) (Set.range f) ψ
      let p' := isoIndP (pathPrefixSet N k)
      let s' := isoIndS (Set.range f)
      obtain ⟨hha', hhb', hho'⟩ := isoInd_penalties_eq (SimpleGraph.pathGraph N) G₂
        (pathPrefixSet N k) (Set.range f) ψ
      have hhc' : hcSitb hN p' ≤ 1 := by
        dsimp [p']
        rw [hcSitb_isoIndP_pathPrefixSet hN hk1 hkN]
        split_ifs <;> norm_num
      have hcmp := hle x' p' s' (isBinaryMatrix_isoIndX _ _ ψ) (isBinaryVec_isoIndP _)
        (isBinaryVec_isoIndS _)
      have hQ : quboSitb hN G₂ α β γ δ x p s = -γ * ((domFinset x).card : ℝ) + δ := by
        rw [quboSitb_def, quboMcis_def, hha, hhb, hho, hhc]
        ring
      have hQ' : quboSitb hN G₂ α β γ δ x' p' s' =
          -γ * (k : ℝ) + δ * hcSitb hN p' := by
        rw [quboSitb_def, quboMcis_def, hha', hhb', hho', ncard_pathPrefixSet hkN]
        ring
      rw [hQ, hQ'] at hcmp
      have hmul : γ * (k : ℝ) ≤ γ * ((domFinset x).card : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hhc' hδ_nonneg]
      exact Nat.cast_le.mp (le_of_mul_le_mul_left hmul hγ)

/-- **Converse optimality for longest induced paths**: if `f : pathGraph k ↪g G₂` (`1 ≤ k ≤ N`)
achieves the maximum order among all induced paths of order `≤ N` in `G₂`, then the canonical
indicator triple `(isoIndX, isoIndP, isoIndS)` on `pathPrefixSet N k` is a global minimizer
`IsSitbMin`. -/
theorem sitb_minimizer_isoInd_of_longest_induced_path {V₂ : Type*} [Fintype V₂] {N : ℕ}
    (hN : 0 < N) (G₂ : SimpleGraph V₂) {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (N : ℝ) * γ < δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (f : SimpleGraph.pathGraph k ↪g G₂)
    (ψ : (SimpleGraph.pathGraph N).induce (pathPrefixSet N k) ≃g G₂.induce (Set.range f))
    (hmax : ∀ m ≤ N, Nonempty (SimpleGraph.pathGraph m ↪g G₂) → m ≤ k) :
    IsSitbMin hN G₂ α β γ δ
      (isoIndX (pathPrefixSet N k) (Set.range f) ψ)
      (isoIndP (pathPrefixSet N k))
      (isoIndS (Set.range f)) := by
  have : Nonempty V₂ := ⟨f ⟨0, hk1⟩⟩
  rw [isSitbMin_iff]
  refine ⟨isBinaryMatrix_isoIndX _ _ ψ, isBinaryVec_isoIndP _, isBinaryVec_isoIndS _, ?_⟩
  intro x' p' s' hx' hp' hs'
  obtain ⟨x₀, p₀, s₀, hmin₀⟩ := exists_isSitbMin hN G₂ α β γ δ
  have hQ0_le : quboSitb hN G₂ α β γ δ x₀ p₀ s₀ ≤ quboSitb hN G₂ α β γ δ x' p' s' :=
    ((isSitbMin_iff hN G₂ α β γ δ x₀ p₀ s₀).mp hmin₀).2.2.2 x' p' s' hx' hp' hs'
  obtain ⟨hha0, hhb0, _, _, _, _, hne0, _⟩ :=
    sitb_minimizer_isInducedPath hN G₂ hγ hδ_nonneg hα hβ hδ hmin₀
  obtain ⟨_, _, hm1, hmN, _, hp0_eq⟩ :=
    sitb_minimizer_structure hN G₂ hγ hδ_nonneg hα hβ hδ hmin₀
  obtain ⟨hx0, hp0, hs0, _⟩ := (isSitbMin_iff hN G₂ α β γ δ x₀ p₀ s₀).mp hmin₀
  have hchar0 :=
    (haMcis_eq_zero_and_hbTerm_eq_zero_iff (SimpleGraph.pathGraph N) G₂ hx0 hp0 hs0).mp
      ⟨hha0, hhb0⟩
  have hho0 : hoTerm p₀ = -((domFinset x₀).card : ℝ) :=
    hoTerm_eq_neg_card_domFinset hchar0.2.1
  have hm_le : (domFinset x₀).card ≤ k := hmax (domFinset x₀).card hmN hne0
  have hm_le_real : ((domFinset x₀).card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm_le
  have hhc0 : hcSitb hN p₀ = if (domFinset x₀).card = N then 0 else 1 := by
    rw [hp0_eq, hcSitb_isoIndP_pathPrefixSet hN hm1 hmN]
  have hQ0 : quboSitb hN G₂ α β γ δ x₀ p₀ s₀ =
      -γ * ((domFinset x₀).card : ℝ) + δ * hcSitb hN p₀ := by
    rw [quboSitb_def, quboMcis_def, hha0, hhb0, hho0]
    ring
  obtain ⟨hha, hhb, hho⟩ := isoInd_penalties_eq (SimpleGraph.pathGraph N) G₂
    (pathPrefixSet N k) (Set.range f) ψ
  have hhc : hcSitb hN (isoIndP (pathPrefixSet N k)) = if k = N then 0 else 1 :=
    hcSitb_isoIndP_pathPrefixSet hN hk1 hkN
  have hQ : quboSitb hN G₂ α β γ δ
      (isoIndX (pathPrefixSet N k) (Set.range f) ψ)
      (isoIndP (pathPrefixSet N k))
      (isoIndS (Set.range f)) =
      -γ * (k : ℝ) + δ * hcSitb hN (isoIndP (pathPrefixSet N k)) := by
    rw [quboSitb_def, quboMcis_def, hha, hhb, hho, ncard_pathPrefixSet hkN]
    ring
  have hQ_le_Q0 : quboSitb hN G₂ α β γ δ
      (isoIndX (pathPrefixSet N k) (Set.range f) ψ)
      (isoIndP (pathPrefixSet N k))
      (isoIndS (Set.range f)) ≤ quboSitb hN G₂ α β γ δ x₀ p₀ s₀ := by
    rw [hQ, hQ0, hhc, hhc0]
    by_cases hk_eq : k = N
    · subst hk_eq
      simp only [↓reduceIte]
      have h0_le : (0 : ℝ) ≤ if (domFinset x₀).card = k then (0 : ℝ) else 1 := by
        split_ifs <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_left h0_le hδ_nonneg]
    · have hm_ne : (domFinset x₀).card ≠ N := by omega
      simp only [hk_eq, hm_ne, ↓reduceIte]
      nlinarith
  exact le_trans hQ_le_Q0 hQ0_le

/-- **General Longest-Induced-Path QUBO Theorem**: specializing `N = Fintype.card V₂` on any
nonempty finite graph `G₂`, every global minimizer of `quboSitb` induces an optimal induced path
whose order is at least that of every induced path `SimpleGraph.pathGraph k ↪g G₂`. -/
theorem sitb_minimizer_longest_induced_path {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    (G₂ : SimpleGraph V₂) {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (Fintype.card V₂ : ℝ) * γ < δ)
    {x : Fin (Fintype.card V₂) → V₂ → ℝ} {p : Fin (Fintype.card V₂) → ℝ} {s : V₂ → ℝ}
    (hmin : IsSitbMin Fintype.card_pos G₂ α β γ δ x p s) :
    IsInducedPartialIso (SimpleGraph.pathGraph (Fintype.card V₂)) G₂ x ∧
      Nonempty (SimpleGraph.pathGraph (domFinset x).card ↪g G₂) ∧
      ∀ k : ℕ, Nonempty (SimpleGraph.pathGraph k ↪g G₂) → k ≤ (domFinset x).card := by
  obtain ⟨_, _, hiso, _, _, _, hemb, _⟩ :=
    sitb_minimizer_isInducedPath Fintype.card_pos G₂ hγ hδ_nonneg hα hβ hδ hmin
  refine ⟨hiso, hemb, fun k ⟨f⟩ ↦ ?_⟩
  have hk_le : k ≤ Fintype.card V₂ := by
    simpa using Fintype.card_le_of_injective f f.injective
  exact sitb_minimizer_max_induced_path Fintype.card_pos G₂ hγ hδ_nonneg hα hβ hδ hmin
    k hk_le ⟨f⟩

end LongestInducedPath

/-! ### Section 4: SITB Specialization to `Q_n = SimpleGraph.hypercubeGraph n` -/

section SitbHypercube

/-- **SITB QUBO Correctness Theorem**: every global binary minimizer of `quboSitbCube n α β γ δ`
(with `γ > 0`, `δ ≥ 0`, `α, β > γ + 2δ`, and `δ > 2^n γ`) defines a partial induced isomorphism
from a nonempty connected prefix of `P_{2^n}` onto a maximum-order induced path (`n`-snake) in
`Q_n`. -/
theorem sitbCube_minimizer_correct {n : ℕ} {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (2 ^ n : ℝ) * γ < δ)
    {x : Fin (2 ^ n) → (Fin n → Bool) → ℝ} {p : Fin (2 ^ n) → ℝ}
    {s : (Fin n → Bool) → ℝ}
    (hmin : IsSitbCubeMin n α β γ δ x p s) :
    IsInducedPartialIso (SimpleGraph.pathGraph (2 ^ n)) (SimpleGraph.hypercubeGraph n) x ∧
      Nonempty (SimpleGraph.pathGraph (domFinset x).card ≃g
        (SimpleGraph.pathGraph (2 ^ n)).induce (domSet x)) ∧
      ((SimpleGraph.pathGraph (2 ^ n)).induce (domSet x)).Connected ∧
      Nonempty (SimpleGraph.pathGraph (domFinset x).card ↪g SimpleGraph.hypercubeGraph n) ∧
      1 ≤ (domFinset x).card ∧
      ∀ k : ℕ, Nonempty (SimpleGraph.pathGraph k ↪g SimpleGraph.hypercubeGraph n) →
        k ≤ (domFinset x).card := by
  have hδ' : ((2 ^ n : ℕ) : ℝ) * γ < δ := by simpa using hδ
  have hmin' : IsSitbMin (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ x p s :=
    (isSitbCubeMin_iff n α β γ δ x p s).mp hmin
  obtain ⟨_, _, hiso, hm1, hiso_pref, hconn, hemb, _⟩ :=
    sitb_minimizer_isInducedPath (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n)
      hγ hδ_nonneg hα hβ hδ' hmin'
  refine ⟨hiso, hiso_pref, hconn, hemb, hm1, fun k ⟨f⟩ ↦ ?_⟩
  have hk_le : k ≤ 2 ^ n := by
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective f f.injective
  exact sitb_minimizer_max_induced_path (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n)
    hγ hδ_nonneg hα hβ hδ' hmin' k hk_le ⟨f⟩

/-- For `2 ≤ n`, every global binary minimizer of `quboSitbCube n α β γ δ` satisfies
`hcSitb (Nat.two_pow_pos n) p = 1`. -/
theorem hcSitb_eq_one_of_sitbCube_min {n : ℕ} (hn : 2 ≤ n) {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (2 ^ n : ℝ) * γ < δ)
    {x : Fin (2 ^ n) → (Fin n → Bool) → ℝ} {p : Fin (2 ^ n) → ℝ}
    {s : (Fin n → Bool) → ℝ}
    (hmin : IsSitbCubeMin n α β γ δ x p s) :
    hcSitb (Nat.two_pow_pos n) p = 1 := by
  have hδ' : ((2 ^ n : ℕ) : ℝ) * γ < δ := by simpa using hδ
  have hmin' : IsSitbMin (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n) α β γ δ x p s :=
    (isSitbCubeMin_iff n α β γ δ x p s).mp hmin
  obtain ⟨_, _, hm1, hmN, _, hp_eq⟩ :=
    sitb_minimizer_structure (Nat.two_pow_pos n) (SimpleGraph.hypercubeGraph n)
      hγ hδ_nonneg hα hβ hδ' hmin'
  obtain ⟨_, _, _, ⟨f⟩, _, _⟩ :=
    sitbCube_minimizer_correct hγ hδ_nonneg hα hβ hδ hmin
  have hne : (domFinset x).card ≠ 2 ^ n := by
    intro heq
    rw [heq] at f
    exact not_embedding_pathGraph_pow_two_hypercube hn ⟨f⟩
  rw [hp_eq, hcSitb_isoIndP_pathPrefixSet (Nat.two_pow_pos n) hm1 hmN,
    ite_eq_right_iff.mpr (by omega)]

/-- Canonical QUBO-matrix corollary for SITB: any `Optimization.Qubo.IsQUBOMinSol` for
`(sitbQuboMatrix (2 ^ n) (SimpleGraph.hypercubeGraph n) α β δ, ...)` unpacks via `unpackMcisX z`
to a maximum-order induced path (`n`-snake) in `Q_n`. -/
theorem isQUBOMinSol_sitbCube_correct {n : ℕ} {α β γ δ : ℝ}
    (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hα : γ + 2 * δ < α) (hβ : γ + 2 * δ < β)
    (hδ : (2 ^ n : ℝ) * γ < δ)
    {z : ((Fin (2 ^ n) × (Fin n → Bool)) ⊕ Fin (2 ^ n) ⊕ (Fin n → Bool)) → ℝ}
    (hmin : Optimization.Qubo.IsQUBOMinSol
      (sitbQuboMatrix (2 ^ n) (SimpleGraph.hypercubeGraph n) α β δ)
      (sitbQuboLinear (2 ^ n) (Nat.two_pow_pos n) γ δ) (sitbQuboConst δ) z) :
    IsInducedPartialIso (SimpleGraph.pathGraph (2 ^ n)) (SimpleGraph.hypercubeGraph n)
        (unpackMcisX z) ∧
      Nonempty (SimpleGraph.pathGraph (domFinset (unpackMcisX z)).card ≃g
        (SimpleGraph.pathGraph (2 ^ n)).induce (domSet (unpackMcisX z))) ∧
      ((SimpleGraph.pathGraph (2 ^ n)).induce (domSet (unpackMcisX z))).Connected ∧
      Nonempty (SimpleGraph.pathGraph (domFinset (unpackMcisX z)).card ↪g
        SimpleGraph.hypercubeGraph n) ∧
      1 ≤ (domFinset (unpackMcisX z)).card ∧
      ∀ k : ℕ, Nonempty (SimpleGraph.pathGraph k ↪g SimpleGraph.hypercubeGraph n) →
        k ≤ (domFinset (unpackMcisX z)).card := by
  rw [← packMcisVars_unpack z] at hmin
  have hmin' : IsSitbCubeMin n α β γ δ (unpackMcisX z) (unpackMcisP z) (unpackMcisS z) := by
    rw [isSitbCubeMin_iff]
    exact (isQUBOMinSol_packSitbVars_iff_isSitbMin (Nat.two_pow_pos n)
      (SimpleGraph.hypercubeGraph n) α β γ δ _ _ _).mp hmin
  exact sitbCube_minimizer_correct hγ hδ_nonneg hα hβ hδ hmin'

end SitbHypercube

/-! ### Section 5: Concrete Snakes, Small-Dimension Optimality (`n = 1, 2, 3`), and Non-Vacuity -/

section ConcreteSnakesAndOptimality

private def bool5 (a b c d e : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private def bool3 (a b c : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def bool2 (a b : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def hybridSnake5Verts : Fin 14 → (Fin 5 → Bool)
  | ⟨0, _⟩ => bool5 true false true false false
  | ⟨1, _⟩ => bool5 false false true false false
  | ⟨2, _⟩ => bool5 false false true false true
  | ⟨3, _⟩ => bool5 false true true false true
  | ⟨4, _⟩ => bool5 false true true true true
  | ⟨5, _⟩ => bool5 true true true true true
  | ⟨6, _⟩ => bool5 true false true true true
  | ⟨7, _⟩ => bool5 true false false true true
  | ⟨8, _⟩ => bool5 false false false true true
  | ⟨9, _⟩ => bool5 false false false true false
  | ⟨10, _⟩ => bool5 false true false true false
  | ⟨11, _⟩ => bool5 true true false true false
  | ⟨12, _⟩ => bool5 true true false false false
  | ⟨13, _⟩ => bool5 true true false false true

private def simulatedSnake5Verts : Fin 14 → (Fin 5 → Bool)
  | ⟨0, _⟩ => bool5 true true false false true
  | ⟨1, _⟩ => bool5 true false false false true
  | ⟨2, _⟩ => bool5 true false false false false
  | ⟨3, _⟩ => bool5 true false true false false
  | ⟨4, _⟩ => bool5 false false true false false
  | ⟨5, _⟩ => bool5 false true true false false
  | ⟨6, _⟩ => bool5 false true false false false
  | ⟨7, _⟩ => bool5 false true false true false
  | ⟨8, _⟩ => bool5 false true false true true
  | ⟨9, _⟩ => bool5 false false false true true
  | ⟨10, _⟩ => bool5 false false true true true
  | ⟨11, _⟩ => bool5 true false true true true
  | ⟨12, _⟩ => bool5 true true true true true
  | ⟨13, _⟩ => bool5 true true true true false

private def qpuSnake3Verts : Fin 5 → (Fin 3 → Bool)
  | ⟨0, _⟩ => bool3 false true false
  | ⟨1, _⟩ => bool3 false false false
  | ⟨2, _⟩ => bool3 true false false
  | ⟨3, _⟩ => bool3 true false true
  | ⟨4, _⟩ => bool3 true true true

private def snake2Verts : Fin 3 → (Fin 2 → Bool)
  | ⟨0, _⟩ => bool2 false false
  | ⟨1, _⟩ => bool2 true false
  | ⟨2, _⟩ => bool2 true true

private lemma pathGraph_adj_iff_nat {m : ℕ} {i j : Fin m} :
    (SimpleGraph.pathGraph m).Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  simp [SimpleGraph.pathGraph_adj]

private def mkHypercubePathEmb {m n : ℕ} (pts : Fin m → (Fin n → Bool))
    (hinj : ∀ i j : Fin m, pts i = pts j → i = j)
    (hmap : ∀ i j : Fin m, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔
      (SimpleGraph.hypercubeGraph n).Adj (pts i) (pts j)) :
    SimpleGraph.pathGraph m ↪g SimpleGraph.hypercubeGraph n where
  toFun := pts
  inj' := hinj
  map_rel_iff' {i j} := by
    rw [pathGraph_adj_iff_nat]
    exact (hmap i j).symm

/-- Concrete `5`-snake of length `13` (`14` vertices) in `Q_5` (hybrid-solver witness). -/
def hybridSnake5 : SimpleGraph.pathGraph 14 ↪g SimpleGraph.hypercubeGraph 5 :=
  mkHypercubePathEmb hybridSnake5Verts (by decide) (by decide)

/-- Concrete `5`-snake of length `13` (`14` vertices) in `Q_5` (simulated-annealer witness). -/
def simulatedSnake5 : SimpleGraph.pathGraph 14 ↪g SimpleGraph.hypercubeGraph 5 :=
  mkHypercubePathEmb simulatedSnake5Verts (by decide) (by decide)

/-- Concrete `3`-snake of length `4` (`5` vertices) in `Q_3` (QPU-solver witness). -/
def qpuSnake3 : SimpleGraph.pathGraph 5 ↪g SimpleGraph.hypercubeGraph 3 :=
  mkHypercubePathEmb qpuSnake3Verts (by decide) (by decide)

/-- Optimal `2`-snake of length `2` (`3` vertices) in `Q_2`. -/
def optimalSnake2 : SimpleGraph.pathGraph 3 ↪g SimpleGraph.hypercubeGraph 2 :=
  mkHypercubePathEmb snake2Verts (by decide) (by decide)

/-- Optimal `1`-snake of length `1` (`2` vertices) in `Q_1`. -/
def optimalSnake1 : SimpleGraph.pathGraph 2 ↪g SimpleGraph.hypercubeGraph 1 :=
  mkHypercubePathEmb (fun i _ ↦ decide (i.1 = 1)) (by decide) (by decide)

private lemma card_hypercubeGraph_neighbors {n : ℕ} (w : Fin n → Bool) :
    (Finset.univ.filter fun y : Fin n → Bool ↦
      (SimpleGraph.hypercubeGraph n).Adj w y).card ≤ n := by
  have hsub : (Finset.univ.filter fun y : Fin n → Bool ↦
      (SimpleGraph.hypercubeGraph n).Adj w y) ⊆
      Finset.univ.image (fun k : Fin n ↦ Function.update w k (!(w k))) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not] at hy
    obtain ⟨k, rfl⟩ := hy.2
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by simp))

private lemma not_embedding_pathGraph_six_hypercube_three :
    ¬ Nonempty (SimpleGraph.pathGraph 6 ↪g SimpleGraph.hypercubeGraph 3) := by
  rintro ⟨f⟩
  let img : Finset (Fin 3 → Bool) := Finset.univ.image f
  let off : Finset (Fin 3 → Bool) := Finset.univ \ img
  have himg_card : img.card = 6 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hoff_card : off.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, himg_card]
    norm_num
  let adjCount : Fin 6 → (Fin 3 → Bool) → ℕ := fun i w ↦
    if (SimpleGraph.hypercubeGraph 3).Adj (f i) w then 1 else 0
  have hupper : ∑ w ∈ off, ∑ i : Fin 6, adjCount i w ≤ 6 := by
    have h1 : ∀ w ∈ off, ∑ i : Fin 6, adjCount i w ≤ 3 := fun w _ ↦ by
      have hinj : (Finset.univ.filter fun i : Fin 6 ↦
          (SimpleGraph.hypercubeGraph 3).Adj (f i) w).card ≤
          (Finset.univ.filter fun y : Fin 3 → Bool ↦
            (SimpleGraph.hypercubeGraph 3).Adj w y).card := by
        refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i _ j _ h ↦ f.injective h)
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi ⊢
        exact hi.symm
      have hdeg := le_trans hinj (card_hypercubeGraph_neighbors w)
      simpa [adjCount, Finset.sum_boole] using hdeg
    calc
      ∑ w ∈ off, ∑ i : Fin 6, adjCount i w ≤ ∑ _w ∈ off, 3 := Finset.sum_le_sum h1
      _ = off.card * 3 := Finset.sum_const_nat fun _ _ ↦ rfl
      _ = 6 := by rw [hoff_card]
  have hlower_vert : ∀ i : Fin 6,
      (if i.1 = 0 ∨ i.1 = 5 then 2 else 1) ≤ ∑ w ∈ off, adjCount i w := by
    intro i
    let nb : Finset (Fin 3 → Bool) := Finset.univ.image
      (fun k : Fin 3 ↦ Function.update (f i) k (!(f i k)))
    have hnb_card : nb.card = 3 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ hk
        by_contra hne
        have h1 := congrFun hk k₁
        simp only [Function.update_self, Function.update_of_ne hne] at h1
        exact Bool.not_ne_self (f i k₁) h1
    have hnb_adj : ∀ y ∈ nb, (SimpleGraph.hypercubeGraph 3).Adj (f i) y := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨k, _, rfl⟩ := hy
      exact SimpleGraph.adj_hypercubeGraph_update (f i) k (Bool.not_ne_self _)
    have hnb_inter_card : (nb ∩ img).card ≤ if i.1 = 0 ∨ i.1 = 5 then 1 else 2 := by
      have hsub : nb ∩ img ⊆
          (Finset.univ.filter fun j : Fin 6 ↦ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).image f := by
        intro y hy
        obtain ⟨hy_nb, hy_img⟩ := Finset.mem_inter.mp hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy_img
        have hpadj : (SimpleGraph.pathGraph 6).Adj i j :=
          f.map_rel_iff.mp (hnb_adj (f j) hy_nb)
        rw [pathGraph_adj_iff_nat] at hpadj
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpadj.symm⟩, rfl⟩
      have hcard_flt :
          (Finset.univ.filter fun j : Fin 6 ↦ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).card ≤
            if i.1 = 0 ∨ i.1 = 5 then 1 else 2 := by
        fin_cases i <;> decide
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hcard_flt)
    have hnb_sdiff : 3 - (if i.1 = 0 ∨ i.1 = 5 then 1 else 2) ≤ (nb \ img).card := by
      have := Finset.card_sdiff_add_card_inter nb img
      omega
    have hsub_off :
        nb \ img ⊆ off.filter (fun w ↦ (SimpleGraph.hypercubeGraph 3).Adj (f i) w) := by
      intro w hw
      obtain ⟨hw_nb, hw_not⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩, hnb_adj w hw_nb⟩
    have hle_filter := le_trans hnb_sdiff (Finset.card_le_card hsub_off)
    have hsum_eq : ∑ w ∈ off, adjCount i w =
        (off.filter (fun w ↦ (SimpleGraph.hypercubeGraph 3).Adj (f i) w)).card := by
      simp [adjCount, Finset.sum_boole]
    rw [hsum_eq]
    split_ifs at hle_filter ⊢ <;> omega
  have hlower : 8 ≤ ∑ i : Fin 6, ∑ w ∈ off, adjCount i w := by
    have hsum_le : ∑ i : Fin 6, (if i.1 = 0 ∨ i.1 = 5 then 2 else 1) ≤
        ∑ i : Fin 6, ∑ w ∈ off, adjCount i w :=
      Finset.sum_le_sum fun i _ ↦ hlower_vert i
    have hval : ∑ i : Fin 6, (if i.1 = 0 ∨ i.1 = 5 then 2 else 1) = 8 := by decide
    linarith
  rw [Finset.sum_comm] at hlower
  linarith

/-- Small-dimension optimality (`n = 1`): maximum snake order in `Q_1` is `2` (length `1`). -/
theorem sitbCube_opt_one :
    Nonempty (SimpleGraph.pathGraph 2 ↪g SimpleGraph.hypercubeGraph 1) ∧
      ∀ k : ℕ, Nonempty (SimpleGraph.pathGraph k ↪g SimpleGraph.hypercubeGraph 1) → k ≤ 2 := by
  refine ⟨⟨optimalSnake1⟩, fun k ⟨f⟩ ↦ ?_⟩
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f f.injective

/-- Small-dimension optimality (`n = 2`): maximum snake order in `Q_2` is `3` (length `2`). -/
theorem sitbCube_opt_two :
    Nonempty (SimpleGraph.pathGraph 3 ↪g SimpleGraph.hypercubeGraph 2) ∧
      ∀ k : ℕ, Nonempty (SimpleGraph.pathGraph k ↪g SimpleGraph.hypercubeGraph 2) → k ≤ 3 := by
  refine ⟨⟨optimalSnake2⟩, fun k ⟨f⟩ ↦ ?_⟩
  have hk_le : k ≤ 4 := by
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective f f.injective
  by_contra hgt
  have hk4 : k = 4 := by omega
  subst hk4
  exact not_embedding_pathGraph_pow_two_hypercube (le_refl 2) ⟨f⟩

/-- Small-dimension optimality (`n = 3`): maximum snake order in `Q_3` is `5` (length `4`). -/
theorem sitbCube_opt_three :
    Nonempty (SimpleGraph.pathGraph 5 ↪g SimpleGraph.hypercubeGraph 3) ∧
      ∀ k : ℕ, Nonempty (SimpleGraph.pathGraph k ↪g SimpleGraph.hypercubeGraph 3) → k ≤ 5 := by
  refine ⟨⟨qpuSnake3⟩, fun k ⟨f⟩ ↦ ?_⟩
  by_contra hgt
  have hk6 : 6 ≤ k := by omega
  let inc : SimpleGraph.pathGraph 6 ↪g SimpleGraph.pathGraph k :=
    { toEmbedding := Fin.castLEEmb hk6
      map_rel_iff' := by intro a b; simp [SimpleGraph.pathGraph_adj] }
  exact not_embedding_pathGraph_six_hypercube_three ⟨f.comp inc⟩

/-- **Joint non-vacuity witness**: for `n = 3`, `(α, β, γ, δ) = (20, 20, 1, 9)` jointly satisfies
all parameter assumptions of `sitbCube_minimizer_correct` and `hcSitb_eq_one_of_sitbCube_min`, and
the canonical indicator triple induced by `qpuSnake3` is a genuine `IsSitbCubeMin` minimizer with
`(domFinset x).card = 5 < 8` and `hcSitb (Nat.two_pow_pos 3) p = 1`. -/
theorem exists_sitbCube_joint_witness :
    ∃ (x : Fin 8 → (Fin 3 → Bool) → ℝ) (p : Fin 8 → ℝ) (s : (Fin 3 → Bool) → ℝ),
      IsSitbCubeMin 3 20 20 1 9 x p s ∧
        (domFinset x).card = 5 ∧
        hcSitb (Nat.two_pow_pos 3) p = 1 := by
  have hk1 : (1 : ℕ) ≤ 5 := by norm_num
  have hkN : (5 : ℕ) ≤ 8 := by norm_num
  obtain ⟨ψ⟩ := pathGraph_embedding_lift hkN qpuSnake3
  let x := isoIndX (pathPrefixSet 8 5) (Set.range qpuSnake3) ψ
  let p := isoIndP (pathPrefixSet 8 5)
  let s := isoIndS (Set.range qpuSnake3)
  have hmin : IsSitbCubeMin 3 20 20 1 9 x p s := by
    rw [isSitbCubeMin_iff]
    exact sitb_minimizer_isoInd_of_longest_induced_path (Nat.two_pow_pos 3)
      (SimpleGraph.hypercubeGraph 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hk1 hkN qpuSnake3 ψ
      (fun m _ hm ↦ sitbCube_opt_three.2 m hm)
  have hcard : (domFinset x).card = 5 := by
    rw [← ncard_domSet_eq_card_domFinset]
    dsimp [x]
    rw [domSet_isoIndX, ncard_pathPrefixSet hkN]
  have hhc : hcSitb (Nat.two_pow_pos 3) p = 1 :=
    hcSitb_eq_one_of_sitbCube_min (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmin
  exact ⟨x, p, s, hmin, hcard, hhc⟩

end ConcreteSnakesAndOptimality

end Papers.arxiv_2409_04476
