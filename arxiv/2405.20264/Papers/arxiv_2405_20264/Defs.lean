module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.ProbabilityMassFunction.GeneratingFunction.OffspringFixedPoint
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.Positivity

/-!
# Core Model Definitions for Multi-Species Multi-Pathogen SLIR (`arXiv:2405.20264v2`)

This module defines the shared index types, parameter bundle, deterministic SLIR ODE system `(1)`,
invariant domain `Ω`, disease-free equilibrium `(3)`, next-generation matrices `G`, `W`, `W⁻¹`,
`B_v`, reproduction numbers `R_0^v`, `R_0`, `R_{0p}^v`, `R_{0p}`, continuous-time Markov chain
transition rates (Table 1), and multitype branching process approximation (MBPA) offspring laws
and generating functions (Section 2.5) for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v2`, DOI `10.1007/s11538-025-01469-3`.

All declarations live in `namespace Papers.arxiv_2405_20264`. Only tiny index/parameter types are
marked `@[expose]`; function, matrix, PMF, and vector-field definitions live in a plain
non-`@[expose]` `public section` with `_def` and `@[simp]` coordinate `_apply` lemmas.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open PaperLib

/-! ### 1. Index Types and Parameter Bundle -/

@[expose] public section

/-- Compartment index for the multi-species (`σ`) multi-pathogen (`ν`) SLIR model:
susceptible `S p`, latent `L p v`, infectious `I p v`, and recovered `R p`. -/
inductive CompIdx (σ ν : Type*) where
  | S (p : σ)
  | L (p : σ) (v : ν)
  | I (p : σ) (v : ν)
  | R (p : σ)
  deriving DecidableEq

/-- Equivalence between `CompIdx σ ν` and an explicit finite sum type. -/
def compIdxEquiv (σ ν : Type*) :
    CompIdx σ ν ≃ σ ⊕ (σ × ν) ⊕ (σ × ν) ⊕ σ where
  toFun
    | CompIdx.S p => Sum.inl p
    | CompIdx.L p v => Sum.inr (Sum.inl (p, v))
    | CompIdx.I p v => Sum.inr (Sum.inr (Sum.inl (p, v)))
    | CompIdx.R p => Sum.inr (Sum.inr (Sum.inr p))
  invFun
    | Sum.inl p => CompIdx.S p
    | Sum.inr (Sum.inl pv) => CompIdx.L pv.1 pv.2
    | Sum.inr (Sum.inr (Sum.inl pv)) => CompIdx.I pv.1 pv.2
    | Sum.inr (Sum.inr (Sum.inr p)) => CompIdx.R p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | pv | pv | p <;> rfl

instance instFintypeCompIdx (σ ν : Type*) [Fintype σ] [Fintype ν] : Fintype (CompIdx σ ν) :=
  Fintype.ofEquiv _ (compIdxEquiv σ ν).symm

instance instNonemptyCompIdx (σ ν : Type*) [Nonempty σ] : Nonempty (CompIdx σ ν) :=
  ⟨CompIdx.S (Classical.arbitrary σ)⟩

/-- Infected compartment index `(⟦L_{pv}⟧, ⟦I_{pv}⟧)` (`2PV` coordinates). -/
abbrev InfIdx (σ ν : Type*) := (σ × ν) ⊕ (σ × ν)

/-- Non-infected compartment index `(⟦S_p⟧, ⟦R_p⟧)` (`2P` coordinates). -/
abbrev NonInfIdx (σ : Type*) := σ ⊕ σ

/-- Splitting equivalence `CompIdx σ ν ≃ NonInfIdx σ ⊕ InfIdx σ ν` used in Appendix B. -/
def compSplitEquiv (σ ν : Type*) :
    CompIdx σ ν ≃ NonInfIdx σ ⊕ InfIdx σ ν where
  toFun
    | CompIdx.S p => Sum.inl (Sum.inl p)
    | CompIdx.R p => Sum.inl (Sum.inr p)
    | CompIdx.L p v => Sum.inr (Sum.inl (p, v))
    | CompIdx.I p v => Sum.inr (Sum.inr (p, v))
  invFun
    | Sum.inl (Sum.inl p) => CompIdx.S p
    | Sum.inl (Sum.inr p) => CompIdx.R p
    | Sum.inr (Sum.inl pv) => CompIdx.L pv.1 pv.2
    | Sum.inr (Sum.inr pv) => CompIdx.I pv.1 pv.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (p | p) | (pv | pv) <;> rfl

/-- Pathogen-first reindexing `ν × σ ≃ σ × ν` used for the normal-form block diagonalization. -/
def pvSwapEquiv (σ ν : Type*) : ν × σ ≃ σ × ν := Equiv.prodComm ν σ

/-- Finite discrete event type for one step of the multitype branching process approximation:
`none` = death/recovery, `some none` = incubation (`L_{pv} → I_{pv}`),
`some (some q)` = transmission (`I_{pv}` infects `S_q`, spawning `L_{qv}` and retaining
`I_{pv}`). -/
abbrev OffspringEvent (σ : Type*) := Option (Option σ)

/-- Epidemiological and demographic parameters for the `σ`-species, `ν`-pathogen SLIR model
(`Section 2.1`): `b p > 0`, `d p > 0`, `ε p v > 0`, `γ p v > 0`, and `β p q v ≥ 0`
(rate at which infectious individuals `I_{qv}` infect susceptibles `S_p` with pathogen `v`). -/
structure ModelParams (σ ν : Type*) where
  /-- Constant recruitment/birth rate `b_p > 0` of susceptibles in species `p`. -/
  b : σ → ℝ
  /-- Natural per-capita mortality rate `d_p > 0` in species `p`. -/
  d : σ → ℝ
  /-- Incubation progression rate `ε_{pv} > 0` from `L_{pv}` to `I_{pv}`. -/
  ε : σ → ν → ℝ
  /-- Recovery rate `γ_{pv} > 0` from `I_{pv}` to `R_p`. -/
  γ : σ → ν → ℝ
  /-- Transmission rate `β_{pqv} ≥ 0`: species `p` susceptible infected by `I_{qv}`. -/
  β : σ → σ → ν → ℝ
  hb : ∀ p, 0 < b p
  hd : ∀ p, 0 < d p
  hε : ∀ p v, 0 < ε p v
  hγ : ∀ p v, 0 < γ p v
  hβ : ∀ p q v, 0 ≤ β p q v

end

/-! ### 2. Deterministic SLIR Model, Invariant Domain, and Next-Generation Matrices -/

public section

section DeterministicModel

/-- Disease-free susceptible level `S_p^0 = b_p / d_p` for species `p`. -/
def S0 {σ ν : Type*} (p : ModelParams σ ν) (q : σ) : ℝ := p.b q / p.d q

lemma S0_def {σ ν : Type*} (p : ModelParams σ ν) (q : σ) :
    S0 p q = p.b q / p.d q := by
  rfl

@[simp] lemma S0_apply {σ ν : Type*} (p : ModelParams σ ν) (q : σ) :
    S0 p q = p.b q / p.d q := by
  rfl

lemma S0_pos {σ ν : Type*} (p : ModelParams σ ν) (q : σ) : 0 < S0 p q :=
  div_pos (p.hb q) (p.hd q)

/-- Deterministic ODE vector field for System `(1)` (`sys:ODE-multi-species`). -/
def slirVecField {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) : CompIdx σ ν → ℝ
  | CompIdx.S q =>
      p.b q - ((∑ r : σ, ∑ v : ν, p.β q r v * x (CompIdx.I r v)) + p.d q) * x (CompIdx.S q)
  | CompIdx.L q v =>
      (∑ r : σ, p.β q r v * x (CompIdx.I r v)) * x (CompIdx.S q) -
        (p.ε q v + p.d q) * x (CompIdx.L q v)
  | CompIdx.I q v =>
      p.ε q v * x (CompIdx.L q v) - (p.γ q v + p.d q) * x (CompIdx.I q v)
  | CompIdx.R q =>
      (∑ v : ν, p.γ q v * x (CompIdx.I q v)) - p.d q * x (CompIdx.R q)

lemma slirVecField_def {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) (c : CompIdx σ ν) :
    slirVecField p x c = match c with
      | CompIdx.S q =>
          p.b q - ((∑ r : σ, ∑ v : ν, p.β q r v * x (CompIdx.I r v)) + p.d q) * x (CompIdx.S q)
      | CompIdx.L q v =>
          (∑ r : σ, p.β q r v * x (CompIdx.I r v)) * x (CompIdx.S q) -
            (p.ε q v + p.d q) * x (CompIdx.L q v)
      | CompIdx.I q v =>
          p.ε q v * x (CompIdx.L q v) - (p.γ q v + p.d q) * x (CompIdx.I q v)
      | CompIdx.R q =>
          (∑ v : ν, p.γ q v * x (CompIdx.I q v)) - p.d q * x (CompIdx.R q) := by
  cases c <;> rfl

@[simp] lemma slirVecField_S {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) (q : σ) :
    slirVecField p x (CompIdx.S q) =
      p.b q - ((∑ r : σ, ∑ v : ν, p.β q r v * x (CompIdx.I r v)) + p.d q) * x (CompIdx.S q) := by
  rfl

@[simp] lemma slirVecField_L {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) (q : σ) (v : ν) :
    slirVecField p x (CompIdx.L q v) =
      (∑ r : σ, p.β q r v * x (CompIdx.I r v)) * x (CompIdx.S q) -
        (p.ε q v + p.d q) * x (CompIdx.L q v) := by
  rfl

@[simp] lemma slirVecField_I {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) (q : σ) (v : ν) :
    slirVecField p x (CompIdx.I q v) =
      p.ε q v * x (CompIdx.L q v) - (p.γ q v + p.d q) * x (CompIdx.I q v) := by
  rfl

@[simp] lemma slirVecField_R {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) (q : σ) :
    slirVecField p x (CompIdx.R q) =
      (∑ v : ν, p.γ q v * x (CompIdx.I q v)) - p.d q * x (CompIdx.R q) := by
  rfl

/-- Total size `N_q = S_q + ∑_v L_{qv} + ∑_v I_{qv} + R_q` of species `q` (`eq:total_pop_pop`). -/
def totalPop {σ ν : Type*} [Fintype ν] (x : CompIdx σ ν → ℝ) (q : σ) : ℝ :=
  x (CompIdx.S q) + (∑ v : ν, x (CompIdx.L q v)) +
    (∑ v : ν, x (CompIdx.I q v)) + x (CompIdx.R q)

lemma totalPop_def {σ ν : Type*} [Fintype ν] (x : CompIdx σ ν → ℝ) (q : σ) :
    totalPop x q = x (CompIdx.S q) + (∑ v : ν, x (CompIdx.L q v)) +
      (∑ v : ν, x (CompIdx.I q v)) + x (CompIdx.R q) := by
  rfl

@[simp] lemma totalPop_apply {σ ν : Type*} [Fintype ν] (x : CompIdx σ ν → ℝ) (q : σ) :
    totalPop x q = x (CompIdx.S q) + (∑ v : ν, x (CompIdx.L q v)) +
      (∑ v : ν, x (CompIdx.I q v)) + x (CompIdx.R q) := by
  rfl

/-- Biologically feasible compact invariant set `Ω` (`Theorem 2`, `main.tex:341-344,1584`):
nonnegative orthant intersected with `N_q ≤ b_q / d_q` for each species `q`. -/
def omegaSet {σ ν : Type*} [Fintype ν] (p : ModelParams σ ν) : Set (CompIdx σ ν → ℝ) :=
  {x | (∀ c, 0 ≤ x c) ∧ ∀ q, totalPop x q ≤ S0 p q}

lemma omegaSet_def {σ ν : Type*} [Fintype ν] (p : ModelParams σ ν) :
    omegaSet p = {x | (∀ c, 0 ≤ x c) ∧ ∀ q, totalPop x q ≤ S0 p q} := by
  rfl

@[simp] lemma mem_omegaSet_iff {σ ν : Type*} [Fintype ν]
    (p : ModelParams σ ν) (x : CompIdx σ ν → ℝ) :
    x ∈ omegaSet p ↔ (∀ c, 0 ≤ x c) ∧ ∀ q, totalPop x q ≤ S0 p q := by
  rfl

/-- Disease-free equilibrium `E_0` of System `(1)` (`eq:DFE`): `S_q = b_q / d_q` and
all `L_{qv}, I_{qv}, R_q = 0`. -/
def dfeState {σ ν : Type*} (p : ModelParams σ ν) : CompIdx σ ν → ℝ
  | CompIdx.S q => S0 p q
  | CompIdx.L _ _ => 0
  | CompIdx.I _ _ => 0
  | CompIdx.R _ => 0

lemma dfeState_def {σ ν : Type*} (p : ModelParams σ ν) (c : CompIdx σ ν) :
    dfeState p c = match c with
      | CompIdx.S q => S0 p q
      | CompIdx.L _ _ => 0
      | CompIdx.I _ _ => 0
      | CompIdx.R _ => 0 := by
  cases c <;> rfl

@[simp] lemma dfeState_S {σ ν : Type*} (p : ModelParams σ ν) (q : σ) :
    dfeState p (CompIdx.S q) = S0 p q := by
  rfl

@[simp] lemma dfeState_L {σ ν : Type*} (p : ModelParams σ ν) (q : σ) (v : ν) :
    dfeState p (CompIdx.L q v) = 0 := by
  rfl

@[simp] lemma dfeState_I {σ ν : Type*} (p : ModelParams σ ν) (q : σ) (v : ν) :
    dfeState p (CompIdx.I q v) = 0 := by
  rfl

@[simp] lemma dfeState_R {σ ν : Type*} (p : ModelParams σ ν) (q : σ) :
    dfeState p (CompIdx.R q) = 0 := by
  rfl

/-- Upper-right `PV × PV` block `G₁₂` of the new-infection matrix `G` (`eq:matrices_G`). -/
def G12Matrix {σ ν : Type*} [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (σ × ν) (σ × ν) ℝ :=
  fun qv rw ↦ if qv.2 = rw.2 then S0 p qv.1 * p.β qv.1 rw.1 qv.2 else 0

lemma G12Matrix_def {σ ν : Type*} [DecidableEq ν] (p : ModelParams σ ν) :
    G12Matrix p =
      fun qv rw ↦ if qv.2 = rw.2 then S0 p qv.1 * p.β qv.1 rw.1 qv.2 else 0 := by
  rfl

@[simp] lemma G12Matrix_apply {σ ν : Type*} [DecidableEq ν]
    (p : ModelParams σ ν) (qv rw : σ × ν) :
    G12Matrix p qv rw = if qv.2 = rw.2 then S0 p qv.1 * p.β qv.1 rw.1 qv.2 else 0 := by
  rfl

/-- Full `2PV × 2PV` new-infection next-generation block `G` (`eq:matrix_F`). -/
def GMatrix {σ ν : Type*} [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (InfIdx σ ν) (InfIdx σ ν) ℝ :=
  Matrix.fromBlocks 0 (G12Matrix p) 0 0

lemma GMatrix_def {σ ν : Type*} [DecidableEq ν] (p : ModelParams σ ν) :
    GMatrix p = Matrix.fromBlocks 0 (G12Matrix p) 0 0 := by
  rfl

@[simp] lemma GMatrix_inl_inl {σ ν : Type*} [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    GMatrix p (Sum.inl a) (Sum.inl b) = 0 := by
  rfl

@[simp] lemma GMatrix_inl_inr {σ ν : Type*} [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    GMatrix p (Sum.inl a) (Sum.inr b) = G12Matrix p a b := by
  rfl

@[simp] lemma GMatrix_inr_inl {σ ν : Type*} [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    GMatrix p (Sum.inr a) (Sum.inl b) = 0 := by
  rfl

@[simp] lemma GMatrix_inr_inr {σ ν : Type*} [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    GMatrix p (Sum.inr a) (Sum.inr b) = 0 := by
  rfl

/-- Diagonal `PV × PV` transition block `W₁₁ = diag(ε_{pv} + d_p)` (`eq:matrices_W`). -/
def W11Matrix {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (σ × ν) (σ × ν) ℝ :=
  Matrix.diagonal (fun pv : σ × ν ↦ p.ε pv.1 pv.2 + p.d pv.1)

lemma W11Matrix_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    W11Matrix p = Matrix.diagonal (fun pv : σ × ν ↦ p.ε pv.1 pv.2 + p.d pv.1) := by
  rfl

@[simp] lemma W11Matrix_apply {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    W11Matrix p a b = if a = b then p.ε a.1 a.2 + p.d a.1 else 0 := by
  by_cases h : a = b <;> simp [W11Matrix, h]

/-- Diagonal `PV × PV` incubation block `W₂₁ = diag(ε_{pv})` (`eq:matrices_W`). -/
def W21Matrix {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (σ × ν) (σ × ν) ℝ :=
  Matrix.diagonal (fun pv : σ × ν ↦ p.ε pv.1 pv.2)

lemma W21Matrix_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    W21Matrix p = Matrix.diagonal (fun pv : σ × ν ↦ p.ε pv.1 pv.2) := by
  rfl

@[simp] lemma W21Matrix_apply {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    W21Matrix p a b = if a = b then p.ε a.1 a.2 else 0 := by
  by_cases h : a = b <;> simp [W21Matrix, h]

/-- Diagonal `PV × PV` infectious-exit block `W₂₂ = diag(γ_{pv} + d_p)` (`eq:matrices_W`). -/
def W22Matrix {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (σ × ν) (σ × ν) ℝ :=
  Matrix.diagonal (fun pv : σ × ν ↦ p.γ pv.1 pv.2 + p.d pv.1)

lemma W22Matrix_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    W22Matrix p = Matrix.diagonal (fun pv : σ × ν ↦ p.γ pv.1 pv.2 + p.d pv.1) := by
  rfl

@[simp] lemma W22Matrix_apply {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    W22Matrix p a b = if a = b then p.γ a.1 a.2 + p.d a.1 else 0 := by
  by_cases h : a = b <;> simp [W22Matrix, h]

/-- Full `2PV × 2PV` transition matrix `W` (`eq:matrix_W`). -/
def WMatrix {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (InfIdx σ ν) (InfIdx σ ν) ℝ :=
  Matrix.fromBlocks (W11Matrix p) 0 (-W21Matrix p) (W22Matrix p)

lemma WMatrix_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    WMatrix p = Matrix.fromBlocks (W11Matrix p) 0 (-W21Matrix p) (W22Matrix p) := by
  rfl

@[simp] lemma WMatrix_inl_inl {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WMatrix p (Sum.inl a) (Sum.inl b) = W11Matrix p a b := by
  rfl

@[simp] lemma WMatrix_inl_inr {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WMatrix p (Sum.inl a) (Sum.inr b) = 0 := by
  rfl

@[simp] lemma WMatrix_inr_inl {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WMatrix p (Sum.inr a) (Sum.inl b) = -(W21Matrix p a b) := by
  rfl

@[simp] lemma WMatrix_inr_inr {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WMatrix p (Sum.inr a) (Sum.inr b) = W22Matrix p a b := by
  rfl

/-- Explicit inverse `W⁻¹` of the block lower-triangular matrix `W` (`Section 2.3`). -/
def WInvMatrix {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (InfIdx σ ν) (InfIdx σ ν) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun pv : σ × ν ↦ (p.ε pv.1 pv.2 + p.d pv.1)⁻¹))
    0
    (Matrix.diagonal (fun pv : σ × ν ↦
      p.ε pv.1 pv.2 / ((p.ε pv.1 pv.2 + p.d pv.1) * (p.γ pv.1 pv.2 + p.d pv.1))))
    (Matrix.diagonal (fun pv : σ × ν ↦ (p.γ pv.1 pv.2 + p.d pv.1)⁻¹))

lemma WInvMatrix_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    WInvMatrix p = Matrix.fromBlocks
      (Matrix.diagonal (fun pv : σ × ν ↦ (p.ε pv.1 pv.2 + p.d pv.1)⁻¹))
      0
      (Matrix.diagonal (fun pv : σ × ν ↦
        p.ε pv.1 pv.2 / ((p.ε pv.1 pv.2 + p.d pv.1) * (p.γ pv.1 pv.2 + p.d pv.1))))
      (Matrix.diagonal (fun pv : σ × ν ↦ (p.γ pv.1 pv.2 + p.d pv.1)⁻¹)) := by
  rfl

@[simp] lemma WInvMatrix_inl_inl {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WInvMatrix p (Sum.inl a) (Sum.inl b) =
      if a = b then (p.ε a.1 a.2 + p.d a.1)⁻¹ else 0 := by
  by_cases h : a = b <;> simp [WInvMatrix, h]

@[simp] lemma WInvMatrix_inl_inr {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WInvMatrix p (Sum.inl a) (Sum.inr b) = 0 := by
  rfl

@[simp] lemma WInvMatrix_inr_inl {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WInvMatrix p (Sum.inr a) (Sum.inl b) =
      if a = b then p.ε a.1 a.2 / ((p.ε a.1 a.2 + p.d a.1) * (p.γ a.1 a.2 + p.d a.1)) else 0 := by
  by_cases h : a = b <;> simp [WInvMatrix, h]

@[simp] lemma WInvMatrix_inr_inr {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (a b : σ × ν) :
    WInvMatrix p (Sum.inr a) (Sum.inr b) =
      if a = b then (p.γ a.1 a.2 + p.d a.1)⁻¹ else 0 := by
  by_cases h : a = b <;> simp [WInvMatrix, h]

/-- Next-generation `P × P` matrix `B_v` for pathogen `v` across all species (`eq:matrix_Bv`). -/
def BvMatrix {σ ν : Type*} (p : ModelParams σ ν) (v : ν) : Matrix σ σ ℝ :=
  fun q r ↦ p.β q r v * p.ε r v * S0 p q / ((p.ε r v + p.d r) * (p.γ r v + p.d r))

lemma BvMatrix_def {σ ν : Type*} (p : ModelParams σ ν) (v : ν) :
    BvMatrix p v =
      fun q r ↦ p.β q r v * p.ε r v * S0 p q / ((p.ε r v + p.d r) * (p.γ r v + p.d r)) := by
  rfl

@[simp] lemma BvMatrix_apply {σ ν : Type*} (p : ModelParams σ ν) (v : ν) (q r : σ) :
    BvMatrix p v q r =
      p.β q r v * p.ε r v * S0 p q / ((p.ε r v + p.d r) * (p.γ r v + p.d r)) := by
  rfl

/-- Basic reproduction number `R_0^v = ρ(B_v)` of pathogen `v` across all species. -/
def R0v {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (v : ν) : ℝ :=
  Matrix.perronRoot (BvMatrix p v)

lemma R0v_def {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (v : ν) :
    R0v p v = Matrix.perronRoot (BvMatrix p v) := by
  rfl

/-- Full next-generation basic reproduction number `R_0 = ρ(G W⁻¹)` of System `(1)`. -/
def R0 {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) : ℝ :=
  Matrix.perronRoot (GMatrix p * WInvMatrix p)

lemma R0_def {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) :
    R0 p = Matrix.perronRoot (GMatrix p * WInvMatrix p) := by
  rfl

/-- Single-species single-pathogen basic reproduction number `R_{0p}^v` (`eq:single_R0p`). -/
def R0pv {σ ν : Type*} (p : ModelParams σ ν) (q : σ) (v : ν) : ℝ :=
  p.β q q v * p.ε q v * S0 p q / ((p.ε q v + p.d q) * (p.γ q v + p.d q))

lemma R0pv_def {σ ν : Type*} (p : ModelParams σ ν) (q : σ) (v : ν) :
    R0pv p q v = p.β q q v * p.ε q v * S0 p q / ((p.ε q v + p.d q) * (p.γ q v + p.d q)) := by
  rfl

@[simp] lemma R0pv_apply {σ ν : Type*} (p : ModelParams σ ν) (q : σ) (v : ν) :
    R0pv p q v = BvMatrix p v q q := by
  rfl

/-- Isolated single-species multi-pathogen reproduction number `R_{0p} = max_v R_{0p}^v`
(`eq:single_R0p`). -/
def R0p {σ ν : Type*} [Fintype ν] [Nonempty ν] (p : ModelParams σ ν) (q : σ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v ↦ R0pv p q v)

lemma R0p_def {σ ν : Type*} [Fintype ν] [Nonempty ν] (p : ModelParams σ ν) (q : σ) :
    R0p p q = Finset.univ.sup' Finset.univ_nonempty (fun v ↦ R0pv p q v) := by
  rfl

end DeterministicModel

/-! ### 3. CTMC Transition Rates (Table 1) and Multitype Branching Process Approximation -/

section StochasticModels

/-- Repaired CTMC transition rate `σ(k, j)` from Table 1 (`tab:prob-multi-species`):
corrects the recovery transition typo in `main.tex:390` from `I_{pv} → I_{pv} + 1` to
`I_{pv} → I_{pv} - 1, R_p → R_p + 1`. -/
def ctmcRate {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (k j : CompIdx σ ν → ℕ) : ℝ :=
  (∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
  (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧ j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
    then p.d q * k (CompIdx.S q) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.L q v) ∧ j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
    then p.d q * k (CompIdx.L q v) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.I q v) ∧ j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
    then p.d q * k (CompIdx.I q v) else 0) +
  (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧ j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
    then p.d q * k (CompIdx.R q) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.S q) ∧
        j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
          (CompIdx.L q v) (k (CompIdx.L q v) + 1)
    then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.L q v) ∧
        j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
          (CompIdx.I q v) (k (CompIdx.I q v) + 1)
    then p.ε q v * k (CompIdx.L q v) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.I q v) ∧
        j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1))
          (CompIdx.R q) (k (CompIdx.R q) + 1)
    then p.γ q v * k (CompIdx.I q v) else 0)

lemma ctmcRate_def {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (k j : CompIdx σ ν → ℕ) :
    ctmcRate p k j =
      (∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
      (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧ j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
        then p.d q * k (CompIdx.S q) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.L q v) ∧ j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
        then p.d q * k (CompIdx.L q v) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.I q v) ∧ j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
        then p.d q * k (CompIdx.I q v) else 0) +
      (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧ j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
        then p.d q * k (CompIdx.R q) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.S q) ∧
            j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
              (CompIdx.L q v) (k (CompIdx.L q v) + 1)
        then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.L q v) ∧
            j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
              (CompIdx.I q v) (k (CompIdx.I q v) + 1)
        then p.ε q v * k (CompIdx.L q v) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.I q v) ∧
            j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1))
              (CompIdx.R q) (k (CompIdx.R q) + 1)
        then p.γ q v * k (CompIdx.I q v) else 0) := by
  rfl

/-- Literal (erroneous) CTMC transition rate from `main.tex:390` where recovery shifts
`I_{pv} → I_{pv} + 1, R_p → R_p + 1` instead of `I_{pv} → I_{pv} - 1, R_p → R_p + 1`. -/
def literalTable1Rate {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (k j : CompIdx σ ν → ℕ) : ℝ :=
  (∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
  (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧ j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
    then p.d q * k (CompIdx.S q) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.L q v) ∧ j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
    then p.d q * k (CompIdx.L q v) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.I q v) ∧ j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
    then p.d q * k (CompIdx.I q v) else 0) +
  (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧ j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
    then p.d q * k (CompIdx.R q) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.S q) ∧
        j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
          (CompIdx.L q v) (k (CompIdx.L q v) + 1)
    then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.L q v) ∧
        j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
          (CompIdx.I q v) (k (CompIdx.I q v) + 1)
    then p.ε q v * k (CompIdx.L q v) else 0) +
  (∑ q : σ, ∑ v : ν,
    if 1 ≤ k (CompIdx.I q v) ∧
        j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) + 1))
          (CompIdx.R q) (k (CompIdx.R q) + 1)
    then p.γ q v * k (CompIdx.I q v) else 0)

lemma literalTable1Rate_def {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (k j : CompIdx σ ν → ℕ) :
    literalTable1Rate p k j =
      (∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
      (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧ j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
        then p.d q * k (CompIdx.S q) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.L q v) ∧ j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
        then p.d q * k (CompIdx.L q v) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.I q v) ∧ j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
        then p.d q * k (CompIdx.I q v) else 0) +
      (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧ j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
        then p.d q * k (CompIdx.R q) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.S q) ∧
            j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
              (CompIdx.L q v) (k (CompIdx.L q v) + 1)
        then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.L q v) ∧
            j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
              (CompIdx.I q v) (k (CompIdx.I q v) + 1)
        then p.ε q v * k (CompIdx.L q v) else 0) +
      (∑ q : σ, ∑ v : ν,
        if 1 ≤ k (CompIdx.I q v) ∧
            j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) + 1))
              (CompIdx.R q) (k (CompIdx.R q) + 1)
        then p.γ q v * k (CompIdx.I q v) else 0) := by
  rfl

/-- Repaired total event rate `Λ_{pv}^{\mathrm{true}} = ∑_r β_{rpv} S_r^0 + γ_{pv} + d_p`
of an infectious individual `I_{pv}` near the DFE (correcting the `β_{pqv}` swap at
`main.tex:467`). -/
def trueLambda {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (q : σ) (v : ν) : ℝ :=
  (∑ r : σ, p.β r q v * S0 p r) + p.γ q v + p.d q

lemma trueLambda_def {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (q : σ) (v : ν) :
    trueLambda p q v = (∑ r : σ, p.β r q v * S0 p r) + p.γ q v + p.d q := by
  rfl

@[simp] lemma trueLambda_apply {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q : σ) (v : ν) :
    trueLambda p q v = (∑ r : σ, p.β r q v * S0 p r) + p.γ q v + p.d q := by
  rfl

lemma trueLambda_pos {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (q : σ) (v : ν) :
    0 < trueLambda p q v := by
  have hsum : 0 ≤ ∑ r : σ, p.β r q v * S0 p r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (p.hβ r q v) (S0_pos p r).le
  rw [trueLambda_apply]
  linarith [p.hγ q v, p.hd q]

/-- Literal `Λ_{pv}` from `main.tex:467` (`∑_r β_{prv} S_r^0 + γ_{pv} + d_p`). -/
def literalLambda {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (q : σ) (v : ν) : ℝ :=
  (∑ r : σ, p.β q r v * S0 p r) + p.γ q v + p.d q

lemma literalLambda_def {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν) (q : σ) (v : ν) :
    literalLambda p q v = (∑ r : σ, p.β q r v * S0 p r) + p.γ q v + p.d q := by
  rfl

private def bpaEventWeight {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (idx : InfIdx σ ν) (ev : OffspringEvent σ) : ENNReal :=
  match idx with
  | Sum.inl (q, v) =>
      let den := p.ε q v + p.d q
      match ev with
      | none => ENNReal.ofReal (p.d q / den)
      | some none => ENNReal.ofReal (p.ε q v / den)
      | some (some _) => 0
  | Sum.inr (q, v) =>
      let den := trueLambda p q v
      match ev with
      | none => ENNReal.ofReal ((p.γ q v + p.d q) / den)
      | some none => 0
      | some (some r) => ENNReal.ofReal (p.β r q v * S0 p r / den)

private lemma bpaEventWeight_sum_one {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (idx : InfIdx σ ν) :
    ∑ ev : OffspringEvent σ, bpaEventWeight p idx ev = 1 := by
  cases idx with
  | inl qv =>
      rcases qv with ⟨q, v⟩
      have hden_pos : 0 < p.ε q v + p.d q := add_pos (p.hε q v) (p.hd q)
      have h1 : 0 ≤ p.d q / (p.ε q v + p.d q) := div_nonneg (p.hd q).le hden_pos.le
      simp only [Fintype.sum_option, bpaEventWeight, Finset.sum_const_zero, add_zero]
      rw [← ENNReal.ofReal_add h1 (div_nonneg (p.hε q v).le hden_pos.le)]
      have hsum : p.d q / (p.ε q v + p.d q) + p.ε q v / (p.ε q v + p.d q) = 1 := by
        field_simp [hden_pos.ne']
        ring
      rw [hsum, ENNReal.ofReal_one]
  | inr qv =>
      rcases qv with ⟨q, v⟩
      have hden_pos : 0 < trueLambda p q v := trueLambda_pos p q v
      have h1 : 0 ≤ (p.γ q v + p.d q) / trueLambda p q v :=
        div_nonneg (add_pos (p.hγ q v) (p.hd q)).le hden_pos.le
      have h2 : ∀ r ∈ (Finset.univ : Finset σ),
          0 ≤ p.β r q v * S0 p r / trueLambda p q v := fun r _ ↦
        div_nonneg (mul_nonneg (p.hβ r q v) (S0_pos p r).le) hden_pos.le
      simp only [Fintype.sum_option, bpaEventWeight, zero_add]
      rw [← ENNReal.ofReal_sum_of_nonneg h2, ← ENNReal.ofReal_add h1 (Finset.sum_nonneg h2)]
      have hsum : (p.γ q v + p.d q) / trueLambda p q v +
          ∑ r : σ, p.β r q v * S0 p r / trueLambda p q v = 1 := by
        rw [← Finset.sum_div, ← add_div, add_comm (p.γ q v + p.d q), ← add_assoc,
          ← trueLambda_def]
        exact div_self hden_pos.ne'
      rw [hsum, ENNReal.ofReal_one]

/-- Offspring event probability mass function for infectious type `idx : InfIdx σ ν`
near the DFE (`Section 2.5`). -/
def bpaEventPMF {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (idx : InfIdx σ ν) : PMF (OffspringEvent σ) :=
  PMF.ofFintype (bpaEventWeight p idx) (bpaEventWeight_sum_one p idx)

@[simp] lemma bpaEventPMF_inl_none {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q : σ) (v : ν) :
    (bpaEventPMF p (Sum.inl (q, v)) none).toReal = p.d q / (p.ε q v + p.d q) := by
  have h : 0 ≤ p.d q / (p.ε q v + p.d q) :=
    div_nonneg (p.hd q).le (add_pos (p.hε q v) (p.hd q)).le
  simp [bpaEventPMF, bpaEventWeight, ENNReal.toReal_ofReal h]

@[simp] lemma bpaEventPMF_inl_some_none {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q : σ) (v : ν) :
    (bpaEventPMF p (Sum.inl (q, v)) (some none)).toReal = p.ε q v / (p.ε q v + p.d q) := by
  have h : 0 ≤ p.ε q v / (p.ε q v + p.d q) :=
    div_nonneg (p.hε q v).le (add_pos (p.hε q v) (p.hd q)).le
  simp [bpaEventPMF, bpaEventWeight, ENNReal.toReal_ofReal h]

@[simp] lemma bpaEventPMF_inl_some_some {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q r : σ) (v : ν) :
    (bpaEventPMF p (Sum.inl (q, v)) (some (some r))).toReal = 0 := by
  simp [bpaEventPMF, bpaEventWeight]

@[simp] lemma bpaEventPMF_inr_none {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q : σ) (v : ν) :
    (bpaEventPMF p (Sum.inr (q, v)) none).toReal = (p.γ q v + p.d q) / trueLambda p q v := by
  have h : 0 ≤ (p.γ q v + p.d q) / trueLambda p q v :=
    div_nonneg (add_pos (p.hγ q v) (p.hd q)).le (trueLambda_pos p q v).le
  simp only [bpaEventPMF, PMF.ofFintype_apply, bpaEventWeight]
  rw [ENNReal.toReal_ofReal h]

@[simp] lemma bpaEventPMF_inr_some_none {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q : σ) (v : ν) :
    (bpaEventPMF p (Sum.inr (q, v)) (some none)).toReal = 0 := by
  simp [bpaEventPMF, bpaEventWeight]

@[simp] lemma bpaEventPMF_inr_some_some {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (q r : σ) (v : ν) :
    (bpaEventPMF p (Sum.inr (q, v)) (some (some r))).toReal =
      p.β r q v * S0 p r / trueLambda p q v := by
  have h : 0 ≤ p.β r q v * S0 p r / trueLambda p q v :=
    div_nonneg (mul_nonneg (p.hβ r q v) (S0_pos p r).le) (trueLambda_pos p q v).le
  simp only [bpaEventPMF, PMF.ofFintype_apply, bpaEventWeight]
  rw [ENNReal.toReal_ofReal h]

/-- Offspring count vector in `InfIdx σ ν → ℕ` produced by event `ev` on type `idx`. -/
def bpaOffspring {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (idx : InfIdx σ ν) (ev : OffspringEvent σ) :
    InfIdx σ ν → ℕ :=
  fun x ↦
    match idx with
    | Sum.inl (q, v) =>
        match ev with
        | none => 0
        | some none => if x = Sum.inr (q, v) then 1 else 0
        | some (some _) => 0
    | Sum.inr (q, v) =>
        match ev with
        | none => 0
        | some none => 0
        | some (some r) =>
            (if x = Sum.inl (r, v) then 1 else 0) +
              (if x = Sum.inr (q, v) then 1 else 0)

lemma bpaOffspring_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (idx : InfIdx σ ν) (ev : OffspringEvent σ) :
    bpaOffspring idx ev =
      fun x ↦
        match idx with
        | Sum.inl (q, v) =>
            match ev with
            | none => 0
            | some none => if x = Sum.inr (q, v) then 1 else 0
            | some (some _) => 0
        | Sum.inr (q, v) =>
            match ev with
            | none => 0
            | some none => 0
            | some (some r) =>
                (if x = Sum.inl (r, v) then 1 else 0) +
                  (if x = Sum.inr (q, v) then 1 else 0) := by
  rfl

@[simp] lemma bpaOffspring_inl_none {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (q : σ) (v : ν) :
    bpaOffspring (Sum.inl (q, v)) (none : OffspringEvent σ) = 0 := by
  rfl

@[simp] lemma bpaOffspring_inl_some_none {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (q : σ) (v : ν) :
    bpaOffspring (Sum.inl (q, v)) (some none : OffspringEvent σ) =
      Pi.single (Sum.inr (q, v) : InfIdx σ ν) (1 : ℕ) := by
  ext x
  simp [bpaOffspring, Pi.single_apply]

@[simp] lemma bpaOffspring_inr_none {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (q : σ) (v : ν) :
    bpaOffspring (Sum.inr (q, v)) (none : OffspringEvent σ) = 0 := by
  rfl

@[simp] lemma bpaOffspring_inr_some_some {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (q r : σ) (v : ν) :
    bpaOffspring (Sum.inr (q, v)) (some (some r) : OffspringEvent σ) =
      Pi.single (Sum.inl (r, v) : InfIdx σ ν) (1 : ℕ) +
        Pi.single (Sum.inr (q, v) : InfIdx σ ν) (1 : ℕ) := by
  ext x
  simp [bpaOffspring, Pi.add_apply, Pi.single_apply]

/-- Multitype offspring PMF `InfIdx σ ν → PMF (InfIdx σ ν → ℕ)` for the MBPA (`Section 2.5`). -/
def bpaOffspringLaw {σ ν : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (idx : InfIdx σ ν) : PMF (InfIdx σ ν → ℕ) :=
  (bpaEventPMF p idx).map (bpaOffspring idx)

lemma bpaOffspringLaw_def {σ ν : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (idx : InfIdx σ ν) :
    bpaOffspringLaw p idx = (bpaEventPMF p idx).map (bpaOffspring idx) := by
  rfl

/-- Canonical multivariate offspring p.g.f. map `F(u)` for the MBPA (`sys:pgf-multi-species`). -/
def bpaPGF {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) : InfIdx σ ν → ℝ :=
  ProbabilityTheory.offspringPGFMap (bpaOffspringLaw p) u

lemma bpaPGF_def {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) :
    bpaPGF p u = ProbabilityTheory.offspringPGFMap (bpaOffspringLaw p) u := by
  rfl

private lemma prod_pow_piSingle {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (j₀ : InfIdx σ ν) (u : InfIdx σ ν → ℝ) :
    (∏ j : InfIdx σ ν, u j ^ (Pi.single j₀ (1 : ℕ) j)) = u j₀ := by
  have hfun : (fun j : InfIdx σ ν ↦ u j ^ (Pi.single j₀ (1 : ℕ) j)) =
      fun j ↦ if j = j₀ then u j else 1 := by
    funext j
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]
  simp [hfun]

private lemma prod_pow_piSingle_add {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (a b : InfIdx σ ν) (u : InfIdx σ ν → ℝ) :
    (∏ j : InfIdx σ ν,
      u j ^ ((Pi.single a (1 : ℕ) + Pi.single b (1 : ℕ) : InfIdx σ ν → ℕ) j)) =
      u a * u b := by
  calc
    ∏ j : InfIdx σ ν,
        u j ^ ((Pi.single a (1 : ℕ) + Pi.single b (1 : ℕ) : InfIdx σ ν → ℕ) j)
        = ∏ j : InfIdx σ ν,
            (u j ^ (Pi.single a (1 : ℕ) j) * u j ^ (Pi.single b (1 : ℕ) j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [Pi.add_apply, pow_add]
    _ = (∏ j : InfIdx σ ν, u j ^ (Pi.single a (1 : ℕ) j)) *
          (∏ j : InfIdx σ ν, u j ^ (Pi.single b (1 : ℕ) j)) := Finset.prod_mul_distrib
    _ = u a * u b := by rw [prod_pow_piSingle, prod_pow_piSingle]

private lemma multivariatePGF_map_of_fintype {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : PMF α) (f : α → ι → ℕ) (u : ι → ℝ) :
    ProbabilityTheory.multivariatePGF (μ.map f) u =
      ∑ a : α, (μ a).toReal * ∏ i : ι, u i ^ f a i := by
  classical
  rw [ProbabilityTheory.multivariatePGF_apply]
  let S : Finset (ι → ℕ) := Finset.univ.image f
  have hzero : ∀ k : ι → ℕ, k ∉ S →
      ((μ.map f) k).toReal * ∏ i : ι, u i ^ k i = 0 := by
    intro k hk
    have hfk : ∀ a : α, k ≠ f a := by
      intro a heq
      exact hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq.symm⟩)
    simp [PMF.map_apply, hfk]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ k ∈ S, ((μ.map f) k).toReal * ∏ i : ι, u i ^ k i =
      ∑ a : α, (if k = f a then (μ a).toReal * ∏ i : ι, u i ^ f a i else 0) := by
    intro k _
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : k = f a
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hfa
    exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ a)) hfa

@[simp] lemma bpaPGF_apply_inl {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) (q : σ) (v : ν) :
    bpaPGF p u (Sum.inl (q, v)) =
      (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q) := by
  classical
  rw [bpaPGF_def, ProbabilityTheory.offspringPGFMap_apply, bpaOffspringLaw_def,
    multivariatePGF_map_of_fintype]
  have hden : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
  simp only [Fintype.sum_option, bpaEventPMF_inl_none, bpaOffspring_inl_none, Pi.zero_apply,
    pow_zero, Finset.prod_const_one, mul_one, bpaEventPMF_inl_some_none,
    bpaOffspring_inl_some_none, bpaEventPMF_inl_some_some, zero_mul, Finset.sum_const_zero,
    add_zero, prod_pow_piSingle]
  field_simp [hden]
  ring

@[simp] lemma bpaPGF_apply_inr {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) (q : σ) (v : ν) :
    bpaPGF p u (Sum.inr (q, v)) =
      ((∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q)) / trueLambda p q v := by
  classical
  rw [bpaPGF_def, ProbabilityTheory.offspringPGFMap_apply, bpaOffspringLaw_def,
    multivariatePGF_map_of_fintype]
  have hsum :
      (∑ r : σ, p.β r q v * S0 p r / trueLambda p q v *
          (u (Sum.inl (r, v)) * u (Sum.inr (q, v)))) =
        (∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) /
          trueLambda p q v := by
    calc
      ∑ r : σ, p.β r q v * S0 p r / trueLambda p q v *
          (u (Sum.inl (r, v)) * u (Sum.inr (q, v)))
          = ∑ r : σ, (p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) /
              trueLambda p q v := by
            refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (∑ r : σ, (p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v))) /
            trueLambda p q v := (Finset.sum_div _ _ _).symm
      _ = (∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) /
            trueLambda p q v := by rw [Finset.sum_mul]
  simp only [Fintype.sum_option, bpaEventPMF_inr_none, bpaOffspring_inr_none, Pi.zero_apply,
    pow_zero, Finset.prod_const_one, mul_one, bpaEventPMF_inr_some_none, zero_mul, zero_add,
    bpaEventPMF_inr_some_some, bpaOffspring_inr_some_some, prod_pow_piSingle_add]
  rw [hsum]
  ring

/-- Literal generating-function formula using the erroneous `Λ_{pv}` from `main.tex:467`. -/
def literalBpaPGF {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) : InfIdx σ ν → ℝ
  | Sum.inl (q, v) => (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q)
  | Sum.inr (q, v) =>
      ((∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q)) / literalLambda p q v

lemma literalBpaPGF_def {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) (idx : InfIdx σ ν) :
    literalBpaPGF p u idx = match idx with
      | Sum.inl (q, v) => (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q)
      | Sum.inr (q, v) =>
          ((∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) +
            (p.γ q v + p.d q)) / literalLambda p q v := by
  cases idx <;> rfl

end StochasticModels

end

end Papers.arxiv_2405_20264
