module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Koto Omiloli, Satish
   Vedula, Olugbenga Anubi, "Decentralized Droop-based Finite-Control-Set Model Predictive
   Control of Inverter-based Resources in Islanded AC Microgrid", arXiv:2407.07281,
   https://arxiv.org/abs/2407.07281. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_07281.Prelims

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Decentralized Islanded AC Microgrid Topology, Circuit Parameters, and State-Space Model

This module formalizes the communicationless islanded AC microgrid graph, RLC circuit parameters,
stacked `dq0` state-space coordinates, coupled continuous-time differential equations, and
state-space equivalence from Sections II-B and III of `arXiv:2407.07281`.

## Main declarations

* `MicrogridGraph`, `MicrogridGraph.incidenceMat`, `MicrogridGraph.incidenceMat_mem`,
  `MicrogridGraph.sum_col_incidenceMat`, `MicrogridGraph.dotProduct_ones_incidenceMat`:
  communicationless microgrid topology and oriented incidence matrix.
* `MicrogridCircuit`, `MicrogridCircuit.filterResMat`, `MicrogridCircuit.filterIndMat`,
  `MicrogridCircuit.filterCapMat`, `MicrogridCircuit.lineResMat`, `MicrogridCircuit.lineIndMat`,
  `MicrogridCircuit.filterIndInvMat`, `MicrogridCircuit.filterCapInvMat`,
  `MicrogridCircuit.lineIndInvMat`: physical RLC parameter matrices and their inverses.
* `MicrogridIdx`, `microgridIdxEquiv`, `microgridStateEquiv`, `packState`, `stateV`, `stateI`,
  `stateIt`, `hasDerivAt_packState_iff`: stacked coordinates `(v_dq, i_dq, i_tdq)` and isometric
  equivalence with `EuclideanSpace ℝ (Fin (4 * n + 2 * m))`.
* `IsDqTrajectory`, `MicrogridCircuit.stateMat`, `MicrogridCircuit.inputMat`,
  `MicrogridCircuit.disturbMat`, `MicrogridCircuit.outputMat`, `isDqTrajectory_iff_stateSpace`:
  coupled `dq0` ODEs and state-space matrix representation.

## Source correspondence

Corresponds to `main.tex`:
* Section II-B: `MicrogridGraph`, `MicrogridGraph.incidenceMat`.
* Section III (`\eqref{dq0_eqn}`, `\eqref{ss_cont}`, lines 198–218): `MicrogridCircuit`,
  `IsDqTrajectory`, `MicrogridCircuit.stateMat`, `MicrogridCircuit.inputMat`,
  `MicrogridCircuit.disturbMat`, `MicrogridCircuit.outputMat`, `isDqTrajectory_iff_stateSpace`.
  `L, R, C_s, \mathcal{B}_{ik}, L_t, R_t` act via `I_2 ⊗ ·` (`blk2`); in eq. (5) (line 202),
  `R I_m` reads as `R_t` (`lineResMat`, line 208); and `y_{dq} = [v_{dq}; i_{dq}]`
  (lines 204, 307) has `4n` rows (`outputMat` is `4n × (4n + 2m)`).
-/

@[expose] public section

namespace Papers.arxiv_2407_07281

open scoped Matrix

/-! ### 1. Communicationless graph and incidence matrix -/

/-- Directed communicationless microgrid topology with `n` IBRs and `m` transmission lines. -/
@[ext]
structure MicrogridGraph (n m : ℕ) where
  /-- Source IBR bus of each transmission line. -/
  src : Fin m → Fin n
  /-- Target IBR bus of each transmission line. -/
  tgt : Fin m → Fin n
  /-- No transmission line forms a self-loop on a single IBR bus. -/
  src_ne_tgt : ∀ e, src e ≠ tgt e

namespace MicrogridGraph

variable {n m : ℕ} (G : MicrogridGraph n m)

/-- Oriented vertex-edge incidence matrix `B ∈ ℝ^{n × m}` (`+1` at `src`, `-1` at `tgt`). -/
def incidenceMat : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i e ↦ if i = G.src e then 1 else if i = G.tgt e then -1 else 0

/-- Definitional characterization of `MicrogridGraph.incidenceMat`. -/
theorem incidenceMat_def :
    G.incidenceMat =
      Matrix.of fun i e ↦ if i = G.src e then 1 else if i = G.tgt e then -1 else 0 := rfl

/-- Entrywise evaluation of `MicrogridGraph.incidenceMat`. -/
@[simp, grind =] theorem incidenceMat_apply (i : Fin n) (e : Fin m) :
    G.incidenceMat i e = if i = G.src e then 1 else if i = G.tgt e then -1 else 0 := rfl

/-- Every entry of `MicrogridGraph.incidenceMat` belongs to `{-1, 0, 1}`. -/
theorem incidenceMat_mem (i : Fin n) (e : Fin m) :
    G.incidenceMat i e ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [incidenceMat_apply]; split_ifs <;> simp

/-- Every column of `MicrogridGraph.incidenceMat` sums to zero. -/
theorem sum_col_incidenceMat (e : Fin m) : ∑ i : Fin n, G.incidenceMat i e = 0 := by
  have hne := G.src_ne_tgt e
  simp only [incidenceMat_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (G.src e))]
  simp only [↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase (G.src e)).erase (G.tgt e),
      (if i = G.src e then (1 : ℝ) else if i = G.tgt e then -1 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi; simp [hi.2.1, hi.1]
  simp [hne.symm, hrest]

/-- Left multiplication of `MicrogridGraph.incidenceMat` by the all-ones row vector is zero. -/
theorem vecMul_ones_incidenceMat : (fun _ : Fin n ↦ (1 : ℝ)) ᵥ* G.incidenceMat = 0 := by
  ext e; simpa [Matrix.vecMul, dotProduct] using G.sum_col_incidenceMat e

/-- Multiplying `G.incidenceMatᵀ` by the all-ones column vector yields zero. -/
theorem incidenceMat_transpose_mulVec_ones :
    G.incidenceMatᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
  ext e; simpa [Matrix.mulVec, dotProduct] using G.sum_col_incidenceMat e

/-- Dot product of the all-ones vector with `G.incidenceMat *ᵥ x` is identically zero. -/
theorem dotProduct_ones_incidenceMat (x : Fin m → ℝ) :
    (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (G.incidenceMat *ᵥ x) = 0 := by
  rw [Matrix.dotProduct_mulVec, G.vecMul_ones_incidenceMat, zero_dotProduct]

end MicrogridGraph

/-! ### 2. Circuit parameters and positive-definite diagonal matrices -/

/-- Physical RLC parameters and nominal angular frequency of a communicationless islanded AC
microgrid with `n` IBRs and `m` transmission lines. -/
@[ext]
structure MicrogridCircuit (n m : ℕ) where
  /-- Underlying directed transmission-line topology. -/
  graph : MicrogridGraph n m
  /-- Per-IBR LC filter resistances `r₁, ..., rₙ > 0`. -/
  r : Fin n → ℝ
  /-- Per-IBR LC filter inductances `l₁, ..., lₙ > 0`. -/
  l : Fin n → ℝ
  /-- Per-IBR LC filter capacitances `c₁, ..., cₙ > 0`. -/
  c : Fin n → ℝ
  /-- Per-line resistances `r_{t1}, ..., r_{tm} > 0`. -/
  rt : Fin m → ℝ
  /-- Per-line inductances `l_{t1}, ..., l_{tm} > 0`. -/
  lt : Fin m → ℝ
  /-- Nominal grid angular frequency `ω_g`. -/
  ωg : ℝ
  /-- Strict positivity of filter resistances. -/
  hr : ∀ i, 0 < r i
  /-- Strict positivity of filter inductances. -/
  hl : ∀ i, 0 < l i
  /-- Strict positivity of filter capacitances. -/
  hc : ∀ i, 0 < c i
  /-- Strict positivity of transmission-line resistances. -/
  hrt : ∀ e, 0 < rt e
  /-- Strict positivity of transmission-line inductances. -/
  hlt : ∀ e, 0 < lt e

private lemma diagonal_inv_mul_self {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hd i)]
  · simp [hij]

private lemma diagonal_mul_inv_self {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

namespace MicrogridCircuit

variable {n m : ℕ} (cfg : MicrogridCircuit n m)

/-- Filter resistance diagonal matrix `R = diag(r₁, ..., rₙ)`. -/
def filterResMat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal cfg.r
/-- Filter inductance diagonal matrix `L = diag(l₁, ..., lₙ)`. -/
def filterIndMat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal cfg.l
/-- Filter capacitance diagonal matrix `C_s = diag(c₁, ..., cₙ)`. -/
def filterCapMat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal cfg.c
/-- Transmission-line resistance diagonal matrix `R_t = diag(r_{t1}, ..., r_{tm})`. -/
def lineResMat : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal cfg.rt
/-- Transmission-line inductance diagonal matrix `L_t = diag(l_{t1}, ..., l_{tm})`. -/
def lineIndMat : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal cfg.lt
/-- Inverse filter inductance diagonal matrix `L⁻¹ = diag(l₁⁻¹, ..., lₙ⁻¹)`. -/
noncomputable def filterIndInvMat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (cfg.l i)⁻¹
/-- Inverse filter capacitance diagonal matrix `C_s⁻¹ = diag(c₁⁻¹, ..., cₙ⁻¹)`. -/
noncomputable def filterCapInvMat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (cfg.c i)⁻¹
/-- Inverse transmission-line inductance diagonal matrix `L_t⁻¹ = diag(l_{t1}⁻¹, ..., l_{tm}⁻¹)`. -/
noncomputable def lineIndInvMat : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun e ↦ (cfg.lt e)⁻¹

/-- Definitional characterization of `MicrogridCircuit.filterResMat`. -/
theorem filterResMat_def : cfg.filterResMat = Matrix.diagonal cfg.r := rfl
/-- Definitional characterization of `MicrogridCircuit.filterIndMat`. -/
theorem filterIndMat_def : cfg.filterIndMat = Matrix.diagonal cfg.l := rfl
/-- Definitional characterization of `MicrogridCircuit.filterCapMat`. -/
theorem filterCapMat_def : cfg.filterCapMat = Matrix.diagonal cfg.c := rfl
/-- Definitional characterization of `MicrogridCircuit.lineResMat`. -/
theorem lineResMat_def : cfg.lineResMat = Matrix.diagonal cfg.rt := rfl
/-- Definitional characterization of `MicrogridCircuit.lineIndMat`. -/
theorem lineIndMat_def : cfg.lineIndMat = Matrix.diagonal cfg.lt := rfl
/-- Definitional characterization of `MicrogridCircuit.filterIndInvMat`. -/
theorem filterIndInvMat_def : cfg.filterIndInvMat = Matrix.diagonal fun i ↦ (cfg.l i)⁻¹ := rfl
/-- Definitional characterization of `MicrogridCircuit.filterCapInvMat`. -/
theorem filterCapInvMat_def : cfg.filterCapInvMat = Matrix.diagonal fun i ↦ (cfg.c i)⁻¹ := rfl
/-- Definitional characterization of `MicrogridCircuit.lineIndInvMat`. -/
theorem lineIndInvMat_def : cfg.lineIndInvMat = Matrix.diagonal fun e ↦ (cfg.lt e)⁻¹ := rfl

private lemma diag_apply {k : ℕ} (d : Fin k → ℝ) (i j : Fin k) :
    Matrix.diagonal d i j = if i = j then d i else 0 := Matrix.diagonal_apply d i j

/-- Entrywise evaluation of `MicrogridCircuit.filterResMat`. -/
@[simp, grind =] theorem filterResMat_apply (i j : Fin n) :
    cfg.filterResMat i j = if i = j then cfg.r i else 0 := diag_apply cfg.r i j
/-- Entrywise evaluation of `MicrogridCircuit.filterIndMat`. -/
@[simp, grind =] theorem filterIndMat_apply (i j : Fin n) :
    cfg.filterIndMat i j = if i = j then cfg.l i else 0 := diag_apply cfg.l i j
/-- Entrywise evaluation of `MicrogridCircuit.filterCapMat`. -/
@[simp, grind =] theorem filterCapMat_apply (i j : Fin n) :
    cfg.filterCapMat i j = if i = j then cfg.c i else 0 := diag_apply cfg.c i j
/-- Entrywise evaluation of `MicrogridCircuit.lineResMat`. -/
@[simp, grind =] theorem lineResMat_apply (e₁ e₂ : Fin m) :
    cfg.lineResMat e₁ e₂ = if e₁ = e₂ then cfg.rt e₁ else 0 := diag_apply cfg.rt e₁ e₂
/-- Entrywise evaluation of `MicrogridCircuit.lineIndMat`. -/
@[simp, grind =] theorem lineIndMat_apply (e₁ e₂ : Fin m) :
    cfg.lineIndMat e₁ e₂ = if e₁ = e₂ then cfg.lt e₁ else 0 := diag_apply cfg.lt e₁ e₂
/-- Entrywise evaluation of `MicrogridCircuit.filterIndInvMat`. -/
@[simp, grind =] theorem filterIndInvMat_apply (i j : Fin n) :
    cfg.filterIndInvMat i j = if i = j then (cfg.l i)⁻¹ else 0 := diag_apply _ i j
/-- Entrywise evaluation of `MicrogridCircuit.filterCapInvMat`. -/
@[simp, grind =] theorem filterCapInvMat_apply (i j : Fin n) :
    cfg.filterCapInvMat i j = if i = j then (cfg.c i)⁻¹ else 0 := diag_apply _ i j
/-- Entrywise evaluation of `MicrogridCircuit.lineIndInvMat`. -/
@[simp, grind =] theorem lineIndInvMat_apply (e₁ e₂ : Fin m) :
    cfg.lineIndInvMat e₁ e₂ = if e₁ = e₂ then (cfg.lt e₁)⁻¹ else 0 := diag_apply _ e₁ e₂

/-- Symmetry of `MicrogridCircuit.filterResMat`. -/
theorem isSymm_filterResMat : cfg.filterResMat.IsSymm := Matrix.isSymm_diagonal cfg.r
/-- Symmetry of `MicrogridCircuit.filterIndMat`. -/
theorem isSymm_filterIndMat : cfg.filterIndMat.IsSymm := Matrix.isSymm_diagonal cfg.l
/-- Symmetry of `MicrogridCircuit.filterCapMat`. -/
theorem isSymm_filterCapMat : cfg.filterCapMat.IsSymm := Matrix.isSymm_diagonal cfg.c
/-- Symmetry of `MicrogridCircuit.lineResMat`. -/
theorem isSymm_lineResMat : cfg.lineResMat.IsSymm := Matrix.isSymm_diagonal cfg.rt
/-- Symmetry of `MicrogridCircuit.lineIndMat`. -/
theorem isSymm_lineIndMat : cfg.lineIndMat.IsSymm := Matrix.isSymm_diagonal cfg.lt

/-- `MicrogridCircuit.filterResMat` is positive definite. -/
theorem posDef_filterResMat : cfg.filterResMat.PosDef := posDef_diagonal_of_pos cfg.hr
/-- `MicrogridCircuit.filterIndMat` is positive definite. -/
theorem posDef_filterIndMat : cfg.filterIndMat.PosDef := posDef_diagonal_of_pos cfg.hl
/-- `MicrogridCircuit.filterCapMat` is positive definite. -/
theorem posDef_filterCapMat : cfg.filterCapMat.PosDef := posDef_diagonal_of_pos cfg.hc
/-- `MicrogridCircuit.lineResMat` is positive definite. -/
theorem posDef_lineResMat : cfg.lineResMat.PosDef := posDef_diagonal_of_pos cfg.hrt
/-- `MicrogridCircuit.lineIndMat` is positive definite. -/
theorem posDef_lineIndMat : cfg.lineIndMat.PosDef := posDef_diagonal_of_pos cfg.hlt
/-- `MicrogridCircuit.filterIndInvMat` is positive definite. -/
theorem posDef_filterIndInvMat : cfg.filterIndInvMat.PosDef :=
  posDef_diagonal_of_pos fun i ↦ inv_pos.mpr (cfg.hl i)
/-- `MicrogridCircuit.filterCapInvMat` is positive definite. -/
theorem posDef_filterCapInvMat : cfg.filterCapInvMat.PosDef :=
  posDef_diagonal_of_pos fun i ↦ inv_pos.mpr (cfg.hc i)
/-- `MicrogridCircuit.lineIndInvMat` is positive definite. -/
theorem posDef_lineIndInvMat : cfg.lineIndInvMat.PosDef :=
  posDef_diagonal_of_pos fun e ↦ inv_pos.mpr (cfg.hlt e)

/-- Left inverse product `L⁻¹ * L = 1`. -/
@[simp, grind =] theorem filterIndInvMat_mul_filterIndMat :
    cfg.filterIndInvMat * cfg.filterIndMat = 1 := diagonal_inv_mul_self fun i ↦ (cfg.hl i).ne'
/-- Right inverse product `L * L⁻¹ = 1`. -/
@[simp, grind =] theorem filterIndMat_mul_filterIndInvMat :
    cfg.filterIndMat * cfg.filterIndInvMat = 1 := diagonal_mul_inv_self fun i ↦ (cfg.hl i).ne'
/-- Left inverse product `C_s⁻¹ * C_s = 1`. -/
@[simp, grind =] theorem filterCapInvMat_mul_filterCapMat :
    cfg.filterCapInvMat * cfg.filterCapMat = 1 := diagonal_inv_mul_self fun i ↦ (cfg.hc i).ne'
/-- Right inverse product `C_s * C_s⁻¹ = 1`. -/
@[simp, grind =] theorem filterCapMat_mul_filterCapInvMat :
    cfg.filterCapMat * cfg.filterCapInvMat = 1 := diagonal_mul_inv_self fun i ↦ (cfg.hc i).ne'
/-- Left inverse product `L_t⁻¹ * L_t = 1`. -/
@[simp, grind =] theorem lineIndInvMat_mul_lineIndMat :
    cfg.lineIndInvMat * cfg.lineIndMat = 1 := diagonal_inv_mul_self fun e ↦ (cfg.hlt e).ne'
/-- Right inverse product `L_t * L_t⁻¹ = 1`. -/
@[simp, grind =] theorem lineIndMat_mul_lineIndInvMat :
    cfg.lineIndMat * cfg.lineIndInvMat = 1 := diagonal_mul_inv_self fun e ↦ (cfg.hlt e).ne'

end MicrogridCircuit

/-! ### 3. Stacked state-space coordinates and continuous-time dynamics -/

/-- Block index type `(v_dq, i_dq, i_tdq)` of size `4 * n + 2 * m` for a microgrid with `n` IBRs
and `m` transmission lines. -/
abbrev MicrogridIdx (n m : ℕ) : Type :=
  (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin m)

/-- Definitional characterization of `MicrogridIdx`. -/
theorem microgridIdx_def (n m : ℕ) :
    MicrogridIdx n m = ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin m)) := rfl

/-- Canonical index equivalence identifying `MicrogridIdx n m` with
`Fin (4 * n + 2 * m)` in block order `[v_d; v_q; i_d; i_q; i_{td}; i_{tq}]`. -/
def microgridIdxEquiv (n m : ℕ) : MicrogridIdx n m ≃ Fin (4 * n + 2 * m) :=
  ((Equiv.sumCongr (finProdFinEquiv (m := 2) (n := n))
      (Equiv.sumCongr (finProdFinEquiv (m := 2) (n := n))
        (finProdFinEquiv (m := 2) (n := m)))).trans
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * n))) finSumFinEquiv).trans
      finSumFinEquiv)).trans (finCongr (by ring))

/-- Definitional characterization of `microgridIdxEquiv`. -/
theorem microgridIdxEquiv_def (n m : ℕ) : microgridIdxEquiv n m =
    ((Equiv.sumCongr (finProdFinEquiv (m := 2) (n := n))
        (Equiv.sumCongr (finProdFinEquiv (m := 2) (n := n))
          (finProdFinEquiv (m := 2) (n := m)))).trans
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * n))) finSumFinEquiv).trans
        finSumFinEquiv)).trans (finCongr (by ring)) := rfl

/-- Linear isometric equivalence between `EuclideanSpace ℝ (MicrogridIdx n m)` and
`EuclideanSpace ℝ (Fin (4 * n + 2 * m))`. -/
noncomputable def microgridStateEquiv (n m : ℕ) :
    EuclideanSpace ℝ (MicrogridIdx n m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 * n + 2 * m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (microgridIdxEquiv n m)

/-- Definitional characterization of `microgridStateEquiv`. -/
theorem microgridStateEquiv_def (n m : ℕ) : microgridStateEquiv n m =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (microgridIdxEquiv n m) := rfl

/-- Coordinate evaluation of `(Microgrid.microgridStateEquiv n m).symm`. -/
@[simp, grind =] theorem microgridStateEquiv_symm_apply (n m : ℕ)
    (w : EuclideanSpace ℝ (Fin (4 * n + 2 * m))) (p : MicrogridIdx n m) :
    (microgridStateEquiv n m).symm w p = w (microgridIdxEquiv n m p) := by
  simp [microgridStateEquiv_def]

/-- Coordinate evaluation of `microgridStateEquiv n m` at `microgridIdxEquiv n m p`. -/
@[simp, grind =] theorem microgridStateEquiv_apply_equiv (n m : ℕ)
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) (p : MicrogridIdx n m) :
    microgridStateEquiv n m x (microgridIdxEquiv n m p) = x p := by
  simp [microgridStateEquiv_def]

/-- `microgridStateEquiv` preserves `dotProduct`. -/
@[simp, grind =] theorem dotProduct_microgridStateEquiv (n m : ℕ)
    (x y : EuclideanSpace ℝ (MicrogridIdx n m)) :
    (microgridStateEquiv n m x).ofLp ⬝ᵥ (microgridStateEquiv n m y).ofLp = x.ofLp ⬝ᵥ y.ofLp := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
    (microgridStateEquiv n m).inner_map_map x y

/-- Packs filter capacitor voltage `v`, filter inductor current `i`, and tie-line current `it`
into a single state vector in `EuclideanSpace ℝ (MicrogridIdx n m)`. -/
noncomputable def packState {n m : ℕ}
    (v i : EuclideanSpace ℝ (Fin 2 × Fin n)) (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    EuclideanSpace ℝ (MicrogridIdx n m) :=
  WithLp.toLp 2 (Sum.elim v.ofLp (Sum.elim i.ofLp it.ofLp))

/-- Extracts the filter capacitor voltage block `v_dq` from a microgrid state vector. -/
noncomputable def stateV {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    EuclideanSpace ℝ (Fin 2 × Fin n) := WithLp.toLp 2 (fun k ↦ x (Sum.inl k))

/-- Extracts the filter inductor current block `i_dq` from a microgrid state vector. -/
noncomputable def stateI {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    EuclideanSpace ℝ (Fin 2 × Fin n) := WithLp.toLp 2 (fun k ↦ x (Sum.inr (Sum.inl k)))

/-- Extracts the transmission-line current block `i_tdq` from a microgrid state vector. -/
noncomputable def stateIt {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    EuclideanSpace ℝ (Fin 2 × Fin m) := WithLp.toLp 2 (fun k ↦ x (Sum.inr (Sum.inr k)))

/-- Definitional characterization of `packState`. -/
theorem packState_def {n m : ℕ}
    (v i : EuclideanSpace ℝ (Fin 2 × Fin n)) (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    packState v i it = WithLp.toLp 2 (Sum.elim v.ofLp (Sum.elim i.ofLp it.ofLp)) := rfl
/-- Definitional characterization of `stateV`. -/
theorem stateV_def {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateV x = WithLp.toLp 2 (fun k ↦ x (Sum.inl k)) := rfl
/-- Definitional characterization of `stateI`. -/
theorem stateI_def {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateI x = WithLp.toLp 2 (fun k ↦ x (Sum.inr (Sum.inl k))) := rfl
/-- Definitional characterization of `stateIt`. -/
theorem stateIt_def {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateIt x = WithLp.toLp 2 (fun k ↦ x (Sum.inr (Sum.inr k))) := rfl

/-- Evaluation of `packState` on the `v_dq` block. -/
@[simp, grind =] theorem packState_inl {n m : ℕ} (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) (k : Fin 2 × Fin n) :
    packState v i it (Sum.inl k) = v k := rfl
/-- Evaluation of `packState` on the `i_dq` block. -/
@[simp, grind =] theorem packState_inr_inl {n m : ℕ} (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) (k : Fin 2 × Fin n) :
    packState v i it (Sum.inr (Sum.inl k)) = i k := rfl
/-- Evaluation of `packState` on the `i_tdq` block. -/
@[simp, grind =] theorem packState_inr_inr {n m : ℕ} (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) (k : Fin 2 × Fin m) :
    packState v i it (Sum.inr (Sum.inr k)) = it k := rfl
/-- Coordinate evaluation of `stateV`. -/
@[simp, grind =] theorem stateV_apply {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m))
    (k : Fin 2 × Fin n) : stateV x k = x (Sum.inl k) := rfl
/-- Coordinate evaluation of `stateI`. -/
@[simp, grind =] theorem stateI_apply {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m))
    (k : Fin 2 × Fin n) : stateI x k = x (Sum.inr (Sum.inl k)) := rfl
/-- Coordinate evaluation of `stateIt`. -/
@[simp, grind =] theorem stateIt_apply {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m))
    (k : Fin 2 × Fin m) : stateIt x k = x (Sum.inr (Sum.inr k)) := rfl
/-- Extracting `stateV` from `packState v i it` returns `v`. -/
@[simp, grind =] theorem stateV_packState {n m : ℕ} (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) : stateV (packState v i it) = v := by ext k; rfl
/-- Extracting `stateI` from `packState v i it` returns `i`. -/
@[simp, grind =] theorem stateI_packState {n m : ℕ} (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) : stateI (packState v i it) = i := by ext k; rfl
/-- Extracting `stateIt` from `packState v i it` returns `it`. -/
@[simp, grind =] theorem stateIt_packState {n m : ℕ} (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) : stateIt (packState v i it) = it := by ext k; rfl
/-- Re-packing `stateV x`, `stateI x`, `stateIt x` recovers `x`. -/
@[simp, grind =] theorem packState_stateV_stateI_stateIt {n m : ℕ}
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    packState (stateV x) (stateI x) (stateIt x) = x := by
  ext p; rcases p with k | k | k <;> rfl

/-- `stateV` preserves zero. -/
@[simp] theorem stateV_zero {n m : ℕ} :
    stateV (0 : EuclideanSpace ℝ (MicrogridIdx n m)) = 0 := by ext k; rfl
/-- `stateI` preserves zero. -/
@[simp] theorem stateI_zero {n m : ℕ} :
    stateI (0 : EuclideanSpace ℝ (MicrogridIdx n m)) = 0 := by ext k; rfl
/-- `stateIt` preserves zero. -/
@[simp] theorem stateIt_zero {n m : ℕ} :
    stateIt (0 : EuclideanSpace ℝ (MicrogridIdx n m)) = 0 := by ext k; rfl
/-- `stateV` is additive. -/
@[simp] theorem stateV_add {n m : ℕ} (x y : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateV (x + y) = stateV x + stateV y := by ext k; rfl
/-- `stateI` is additive. -/
@[simp] theorem stateI_add {n m : ℕ} (x y : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateI (x + y) = stateI x + stateI y := by ext k; rfl
/-- `stateIt` is additive. -/
@[simp] theorem stateIt_add {n m : ℕ} (x y : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateIt (x + y) = stateIt x + stateIt y := by ext k; rfl
/-- `stateV` commutes with scalar multiplication. -/
@[simp] theorem stateV_smul {n m : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateV (a • x) = a • stateV x := by ext k; rfl
/-- `stateI` commutes with scalar multiplication. -/
@[simp] theorem stateI_smul {n m : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateI (a • x) = a • stateI x := by ext k; rfl
/-- `stateIt` commutes with scalar multiplication. -/
@[simp] theorem stateIt_smul {n m : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    stateIt (a • x) = a • stateIt x := by ext k; rfl
/-- `packState` preserves zero. -/
@[simp] theorem packState_zero {n m : ℕ} :
    packState (0 : EuclideanSpace ℝ (Fin 2 × Fin n)) 0
      (0 : EuclideanSpace ℝ (Fin 2 × Fin m)) = 0 := by
  ext p; rcases p with k | k | k <;> rfl
/-- `packState` is additive across all three state blocks. -/
@[simp] theorem packState_add {n m : ℕ} (v₁ v₂ i₁ i₂ : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it₁ it₂ : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    packState (v₁ + v₂) (i₁ + i₂) (it₁ + it₂) = packState v₁ i₁ it₁ + packState v₂ i₂ it₂ := by
  ext p; rcases p with k | k | k <;> rfl
/-- `packState` commutes with scalar multiplication across all three state blocks. -/
@[simp] theorem packState_smul {n m : ℕ} (a : ℝ) (v i : EuclideanSpace ℝ (Fin 2 × Fin n))
    (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    packState (a • v) (a • i) (a • it) = a • packState v i it := by
  ext p; rcases p with k | k | k <;> rfl

/-- Blockwise `dotProduct` decomposition for `EuclideanSpace ℝ (MicrogridIdx n m)`. -/
theorem dotProduct_eq_sum_state_blocks {n m : ℕ} (x y : EuclideanSpace ℝ (MicrogridIdx n m)) :
    x.ofLp ⬝ᵥ y.ofLp =
      (stateV x).ofLp ⬝ᵥ (stateV y).ofLp + (stateI x).ofLp ⬝ᵥ (stateI y).ofLp +
        (stateIt x).ofLp ⬝ᵥ (stateIt y).ofLp := by
  simp only [dotProduct, Fintype.sum_sum_type]; exact (add_assoc _ _ _).symm

/-- Pythagorean decomposition of `‖x‖ ^ 2` into the three state blocks `v_dq`, `i_dq`, `i_tdq`. -/
theorem norm_sq_eq_sum_state_blocks {n m : ℕ} (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    ‖x‖ ^ 2 = ‖stateV x‖ ^ 2 + ‖stateI x‖ ^ 2 + ‖stateIt x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, stateV_apply, stateI_apply,
    stateIt_apply]; ring

/-- Squared norm of `packState v i it` decomposes orthogonally over its three blocks. -/
theorem norm_sq_packState {n m : ℕ}
    (v i : EuclideanSpace ℝ (Fin 2 × Fin n)) (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    ‖packState v i it‖ ^ 2 = ‖v‖ ^ 2 + ‖i‖ ^ 2 + ‖it‖ ^ 2 := by
  rw [norm_sq_eq_sum_state_blocks, stateV_packState, stateI_packState, stateIt_packState]

/-- Differentiation of `packState (v s) (i s) (it s)` is equivalent to blockwise differentiation
of `v`, `i`, and `it`. -/
theorem hasDerivAt_packState_iff {n m : ℕ}
    {v i : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)} {it : ℝ → EuclideanSpace ℝ (Fin 2 × Fin m)}
    {dv di : EuclideanSpace ℝ (Fin 2 × Fin n)} {dit : EuclideanSpace ℝ (Fin 2 × Fin m)} {t : ℝ} :
    HasDerivAt (fun s ↦ packState (v s) (i s) (it s)) (packState dv di dit) t ↔
      HasDerivAt v dv t ∧ HasDerivAt i di t ∧ HasDerivAt it dit t := by
  constructor
  · intro h
    let lv := LinearMap.toContinuousLinearMap
      { toFun := @stateV n m, map_add' := stateV_add, map_smul' := stateV_smul }
    let li := LinearMap.toContinuousLinearMap
      { toFun := @stateI n m, map_add' := stateI_add, map_smul' := stateI_smul }
    let lit := LinearMap.toContinuousLinearMap
      { toFun := @stateIt n m, map_add' := stateIt_add, map_smul' := stateIt_smul }
    exact ⟨by simpa [lv, Function.comp_def] using lv.hasFDerivAt.comp_hasDerivAt t h,
      by simpa [li, Function.comp_def] using li.hasFDerivAt.comp_hasDerivAt t h,
      by simpa [lit, Function.comp_def] using lit.hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨hv, hi, hit⟩
    let pv : EuclideanSpace ℝ (Fin 2 × Fin n) →L[ℝ] EuclideanSpace ℝ (MicrogridIdx n m) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ packState x 0 (0 : EuclideanSpace ℝ (Fin 2 × Fin m))
          map_add' := fun _ _ ↦ by ext p; rcases p with k | k | k <;> simp
          map_smul' := fun _ _ ↦ by ext p; rcases p with k | k | k <;> simp }
    let pi : EuclideanSpace ℝ (Fin 2 × Fin n) →L[ℝ] EuclideanSpace ℝ (MicrogridIdx n m) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ packState 0 x (0 : EuclideanSpace ℝ (Fin 2 × Fin m))
          map_add' := fun _ _ ↦ by ext p; rcases p with k | k | k <;> simp
          map_smul' := fun _ _ ↦ by ext p; rcases p with k | k | k <;> simp }
    let pit : EuclideanSpace ℝ (Fin 2 × Fin m) →L[ℝ] EuclideanSpace ℝ (MicrogridIdx n m) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ packState (0 : EuclideanSpace ℝ (Fin 2 × Fin n)) 0 x
          map_add' := fun _ _ ↦ by ext p; rcases p with k | k | k <;> simp
          map_smul' := fun _ _ ↦ by ext p; rcases p with k | k | k <;> simp }
    have hsum : ∀ (a b : EuclideanSpace ℝ (Fin 2 × Fin n)) (c : EuclideanSpace ℝ (Fin 2 × Fin m)),
        packState a b c = packState a 0 0 + packState 0 b 0 + packState 0 0 c := by
      intro a b c; ext p; rcases p with k | k | k <;> simp
    rw [show (fun s ↦ packState (v s) (i s) (it s)) =
        fun s ↦ pv (v s) + pi (i s) + pit (it s) from funext fun s ↦ hsum (v s) (i s) (it s),
      hsum dv di dit]
    exact ((pv.hasFDerivAt.comp_hasDerivAt t hv).add
      (pi.hasFDerivAt.comp_hasDerivAt t hi)).add (pit.hasFDerivAt.comp_hasDerivAt t hit)

/-- Coupled `dq0` continuous-time microgrid differential equations (`\eqref{dq0_eqn}`). -/
def IsDqTrajectory {n m : ℕ} (cfg : MicrogridCircuit n m)
    (v i : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) (it : ℝ → EuclideanSpace ℝ (Fin 2 × Fin m))
    (u iL : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) : Prop :=
  ∀ t : ℝ, ∃ (dv di : EuclideanSpace ℝ (Fin 2 × Fin n)) (dit : EuclideanSpace ℝ (Fin 2 × Fin m)),
    HasDerivAt v dv t ∧ HasDerivAt i di t ∧ HasDerivAt it dit t ∧
    blk2 cfg.filterIndMat *ᵥ di.ofLp =
      -(v t).ofLp - (cfg.ωg • jKron cfg.filterIndMat + blk2 cfg.filterResMat) *ᵥ (i t).ofLp +
        (u t).ofLp ∧
    blk2 cfg.filterCapMat *ᵥ dv.ofLp =
      -(cfg.ωg • jKron cfg.filterCapMat) *ᵥ (v t).ofLp + (i t).ofLp +
        blk2 cfg.graph.incidenceMat *ᵥ (it t).ofLp - (iL t).ofLp ∧
    blk2 cfg.lineIndMat *ᵥ dit.ofLp =
      -(blk2 cfg.graph.incidenceMatᵀ) *ᵥ (v t).ofLp -
        (cfg.ωg • jKron cfg.lineIndMat + blk2 cfg.lineResMat) *ᵥ (it t).ofLp

/-- Definitional unfolding equivalence for `IsDqTrajectory`. -/
theorem isDqTrajectory_def {n m : ℕ} (cfg : MicrogridCircuit n m)
    (v i : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) (it : ℝ → EuclideanSpace ℝ (Fin 2 × Fin m))
    (u iL : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) : IsDqTrajectory cfg v i it u iL ↔
      ∀ t : ℝ, ∃ (dv di : EuclideanSpace ℝ (Fin 2 × Fin n))
        (dit : EuclideanSpace ℝ (Fin 2 × Fin m)),
        HasDerivAt v dv t ∧ HasDerivAt i di t ∧ HasDerivAt it dit t ∧
        blk2 cfg.filterIndMat *ᵥ di.ofLp = -(v t).ofLp -
          (cfg.ωg • jKron cfg.filterIndMat + blk2 cfg.filterResMat) *ᵥ (i t).ofLp + (u t).ofLp ∧
        blk2 cfg.filterCapMat *ᵥ dv.ofLp = -(cfg.ωg • jKron cfg.filterCapMat) *ᵥ (v t).ofLp +
          (i t).ofLp + blk2 cfg.graph.incidenceMat *ᵥ (it t).ofLp - (iL t).ofLp ∧
        blk2 cfg.lineIndMat *ᵥ dit.ofLp = -(blk2 cfg.graph.incidenceMatᵀ) *ᵥ (v t).ofLp -
          (cfg.ωg • jKron cfg.lineIndMat + blk2 cfg.lineResMat) *ᵥ (it t).ofLp := Iff.rfl

namespace MicrogridCircuit

variable {n m : ℕ} (cfg : MicrogridCircuit n m)

/-- Continuous-time state matrix `A` on `MicrogridIdx n m` in block order `(v_dq, i_dq, i_tdq)`. -/
noncomputable def stateMat : Matrix (MicrogridIdx n m) (MicrogridIdx n m) ℝ :=
  Matrix.fromBlocks (-cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.of fun p ↦ Sum.elim (blk2 cfg.filterCapInvMat p)
      (blk2 (cfg.filterCapInvMat * cfg.graph.incidenceMat) p))
    (Matrix.of (Sum.elim (-blk2 cfg.filterIndInvMat)
      (-blk2 (cfg.lineIndInvMat * cfg.graph.incidenceMatᵀ))))
    (Matrix.fromBlocks (-(cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ) +
      blk2 (cfg.filterIndInvMat * cfg.filterResMat))) 0 0
      (-(cfg.ωg • jKron (1 : Matrix (Fin m) (Fin m) ℝ) +
        blk2 (cfg.lineIndInvMat * cfg.lineResMat))))

/-- Continuous-time control input matrix `B` mapping `u_dq` to `MicrogridIdx n m`. -/
noncomputable def inputMat : Matrix (MicrogridIdx n m) (Fin 2 × Fin n) ℝ :=
  Matrix.of (Sum.elim (0 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (Sum.elim (blk2 cfg.filterIndInvMat) (0 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin n) ℝ)))

/-- Continuous-time load disturbance matrix `E` mapping `i_{Ldq}` to `MicrogridIdx n m`. -/
noncomputable def disturbMat : Matrix (MicrogridIdx n m) (Fin 2 × Fin n) ℝ :=
  Matrix.of (Sum.elim (-blk2 cfg.filterCapInvMat)
    (Sum.elim (0 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
      (0 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin n) ℝ)))

/-- Output matrix `C` extracting `(v_dq, i_dq)` of size `4n` from the `(4n + 2m)`-dim state. -/
def outputMat (_cfg : MicrogridCircuit n m) :
    Matrix ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)) (MicrogridIdx n m) ℝ :=
  Matrix.fromBlocks 1 0 0
    (Matrix.of fun p ↦ Sum.elim ((1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) p) 0)

/-- Definitional characterization of `MicrogridCircuit.stateMat`. -/
theorem stateMat_def :
    cfg.stateMat = Matrix.fromBlocks (-cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ))
      (Matrix.of fun p ↦ Sum.elim (blk2 cfg.filterCapInvMat p)
        (blk2 (cfg.filterCapInvMat * cfg.graph.incidenceMat) p))
      (Matrix.of (Sum.elim (-blk2 cfg.filterIndInvMat)
        (-blk2 (cfg.lineIndInvMat * cfg.graph.incidenceMatᵀ))))
      (Matrix.fromBlocks (-(cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ) +
        blk2 (cfg.filterIndInvMat * cfg.filterResMat))) 0 0
        (-(cfg.ωg • jKron (1 : Matrix (Fin m) (Fin m) ℝ) +
          blk2 (cfg.lineIndInvMat * cfg.lineResMat)))) := rfl

/-- Definitional characterization of `MicrogridCircuit.inputMat`. -/
theorem inputMat_def : cfg.inputMat = Matrix.of (Sum.elim
    (0 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (Sum.elim (blk2 cfg.filterIndInvMat) (0 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin n) ℝ))) := rfl

/-- Definitional characterization of `MicrogridCircuit.disturbMat`. -/
theorem disturbMat_def : cfg.disturbMat = Matrix.of (Sum.elim (-blk2 cfg.filterCapInvMat)
    (Sum.elim (0 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
      (0 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin n) ℝ))) := rfl

/-- Definitional characterization of `MicrogridCircuit.outputMat`. -/
theorem outputMat_def : cfg.outputMat = Matrix.fromBlocks 1 0 0
    (Matrix.of fun p ↦ Sum.elim ((1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) p) 0) := rfl

/-- Blockwise evaluation of `cfg.stateMat *ᵥ (packState v i it).ofLp`. -/
theorem stateMat_mulVec_packState
    (v i : EuclideanSpace ℝ (Fin 2 × Fin n)) (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    cfg.stateMat *ᵥ (packState v i it).ofLp =
      Sum.elim
        ((-cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp +
          blk2 cfg.filterCapInvMat *ᵥ i.ofLp +
          blk2 (cfg.filterCapInvMat * cfg.graph.incidenceMat) *ᵥ it.ofLp)
        (Sum.elim
          (-blk2 cfg.filterIndInvMat *ᵥ v.ofLp -
            (cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ) +
              blk2 (cfg.filterIndInvMat * cfg.filterResMat)) *ᵥ i.ofLp)
          (-blk2 (cfg.lineIndInvMat * cfg.graph.incidenceMatᵀ) *ᵥ v.ofLp -
            (cfg.ωg • jKron (1 : Matrix (Fin m) (Fin m) ℝ) +
              blk2 (cfg.lineIndInvMat * cfg.lineResMat)) *ᵥ it.ofLp)) := by
  ext p; rcases p with k | k | k
  · simp only [stateMat_def, packState_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    dsimp only [Sum.elim]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]; ring
  · simp only [stateMat_def, packState_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    dsimp only [Sum.elim]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.neg_apply,
      neg_mul, Finset.sum_neg_distrib, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, Matrix.add_mulVec,
      Matrix.mulVec, dotProduct]
  · simp only [stateMat_def, packState_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    dsimp only [Sum.elim]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.neg_apply,
      neg_mul, Finset.sum_neg_distrib, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, Matrix.add_mulVec,
      Matrix.mulVec, dotProduct]

/-- Blockwise evaluation of `cfg.inputMat *ᵥ u`. -/
theorem inputMat_mulVec (u : Fin 2 × Fin n → ℝ) :
    cfg.inputMat *ᵥ u = Sum.elim (0 : Fin 2 × Fin n → ℝ)
      (Sum.elim (blk2 cfg.filterIndInvMat *ᵥ u) (0 : Fin 2 × Fin m → ℝ)) := by
  ext p; rcases p with k | k | k
  · simp only [inputMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply]; dsimp only [Sum.elim]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  · simp only [inputMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply]; rfl
  · simp only [inputMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply]; dsimp only [Sum.elim]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

/-- Blockwise evaluation of `cfg.disturbMat *ᵥ iL`. -/
theorem disturbMat_mulVec (iL : Fin 2 × Fin n → ℝ) :
    cfg.disturbMat *ᵥ iL = Sum.elim (-blk2 cfg.filterCapInvMat *ᵥ iL)
      (Sum.elim (0 : Fin 2 × Fin n → ℝ) (0 : Fin 2 × Fin m → ℝ)) := by
  ext p; rcases p with k | k | k
  · simp only [disturbMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply]; dsimp only [Sum.elim]
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
  · simp only [disturbMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply]; dsimp only [Sum.elim]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  · simp only [disturbMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply]; dsimp only [Sum.elim]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

/-- Blockwise evaluation of `cfg.outputMat *ᵥ x.ofLp`. -/
theorem outputMat_mulVec (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    cfg.outputMat *ᵥ x.ofLp = Sum.elim (stateV x).ofLp (stateI x).ofLp := by
  ext p; simp only [outputMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rcases p with k | k <;> simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- Blockwise evaluation of `cfg.outputMat *ᵥ (packState v i it).ofLp`. -/
@[simp, grind =] theorem outputMat_mulVec_packState
    (v i : EuclideanSpace ℝ (Fin 2 × Fin n)) (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    cfg.outputMat *ᵥ (packState v i it).ofLp = Sum.elim v.ofLp i.ofLp := by
  rw [outputMat_mulVec, stateV_packState, stateI_packState]

end MicrogridCircuit

private lemma blk2_inv_mulVec {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (h : A * B = 1)
    (v : Fin 2 × Fin k → ℝ) : blk2 A *ᵥ (blk2 B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_blk2, h, blk2_one, Matrix.one_mulVec]

private lemma blk2_inv_mulVec_jKron {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (h : A * B = 1)
    (v : Fin 2 × Fin k → ℝ) : blk2 A *ᵥ (jKron B *ᵥ v) = jKron 1 *ᵥ v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_jKron, h]

private lemma blk2_mulVec_jKron_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin 2 × Fin k → ℝ) :
    blk2 A *ᵥ (jKron (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v) = jKron A *ᵥ v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_jKron, Matrix.mul_one]

private lemma blk2_inv_mulVec_blk2 {k l : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (C : Matrix (Fin k) (Fin l) ℝ) (h : A * B = 1) (v : Fin 2 × Fin l → ℝ) :
    blk2 A *ᵥ (blk2 (B * C) *ᵥ v) = blk2 C *ᵥ v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_blk2, ← Matrix.mul_assoc, h, Matrix.one_mul]

private lemma blk2_inv_eq {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (h : A * B = 1)
    {u v : Fin 2 × Fin k → ℝ} (heq : blk2 B *ᵥ u = v) : u = blk2 A *ᵥ v := by
  rw [← heq, blk2_inv_mulVec h]

/-- Equivalence between the coupled `dq0` differential equations `IsDqTrajectory`
(`\eqref{dq0_eqn}`) and the continuous-time state-space system `\eqref{ss_cont}`. -/
theorem isDqTrajectory_iff_stateSpace {n m : ℕ} (cfg : MicrogridCircuit n m)
    (v i : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) (it : ℝ → EuclideanSpace ℝ (Fin 2 × Fin m))
    (u iL : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) :
    IsDqTrajectory cfg v i it u iL ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ packState (v s) (i s) (it s))
        ((WithLp.equiv 2 (MicrogridIdx n m → ℝ)).symm (cfg.stateMat *ᵥ
          (packState (v t) (i t) (it t)).ofLp + cfg.inputMat *ᵥ (u t).ofLp +
          cfg.disturbMat *ᵥ (iL t).ofLp)) t := by
  rw [isDqTrajectory_def]; constructor
  · intro h t; obtain ⟨dv, di, dit, hdv, hdi, hdit, eq_i, eq_v, eq_it⟩ := h t
    have hdv_eq : dv.ofLp = (-cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (v t).ofLp +
        blk2 cfg.filterCapInvMat *ᵥ (i t).ofLp +
        blk2 (cfg.filterCapInvMat * cfg.graph.incidenceMat) *ᵥ (it t).ofLp -
        blk2 cfg.filterCapInvMat *ᵥ (iL t).ofLp := by
      rw [blk2_inv_eq cfg.filterCapInvMat_mul_filterCapMat eq_v]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec_jKron
        cfg.filterCapInvMat_mul_filterCapMat, Matrix.mulVec_mulVec, blk2_mul_blk2, neg_smul]
    have hdi_eq : di.ofLp = -blk2 cfg.filterIndInvMat *ᵥ (v t).ofLp -
        (cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ) +
          blk2 (cfg.filterIndInvMat * cfg.filterResMat)) *ᵥ (i t).ofLp +
        blk2 cfg.filterIndInvMat *ᵥ (u t).ofLp := by
      rw [blk2_inv_eq cfg.filterIndInvMat_mul_filterIndMat eq_i]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec_jKron
        cfg.filterIndInvMat_mul_filterIndMat, Matrix.mulVec_mulVec, blk2_mul_blk2]
    have hdit_eq : dit.ofLp = -blk2 (cfg.lineIndInvMat * cfg.graph.incidenceMatᵀ) *ᵥ (v t).ofLp -
        (cfg.ωg • jKron (1 : Matrix (Fin m) (Fin m) ℝ) +
          blk2 (cfg.lineIndInvMat * cfg.lineResMat)) *ᵥ (it t).ofLp := by
      rw [blk2_inv_eq cfg.lineIndInvMat_mul_lineIndMat eq_it]
      simp only [Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec_jKron
        cfg.lineIndInvMat_mul_lineIndMat, Matrix.mulVec_mulVec, blk2_mul_blk2]
    rw [← show packState dv di dit = (WithLp.equiv 2 (MicrogridIdx n m → ℝ)).symm
        (cfg.stateMat *ᵥ (packState (v t) (i t) (it t)).ofLp +
          cfg.inputMat *ᵥ (u t).ofLp + cfg.disturbMat *ᵥ (iL t).ofLp) from by
      ext p; rw [cfg.stateMat_mulVec_packState, cfg.inputMat_mulVec, cfg.disturbMat_mulVec]
      rcases p with k | k | k
      · simp [hdv_eq, Matrix.neg_mulVec, sub_eq_add_neg, add_assoc]
      · simp [hdi_eq, add_assoc]
      · simp [hdit_eq]]
    exact hasDerivAt_packState_iff.mpr ⟨hdv, hdi, hdit⟩
  · intro h t
    let rhs : EuclideanSpace ℝ (MicrogridIdx n m) := (WithLp.equiv 2 (MicrogridIdx n m → ℝ)).symm
      (cfg.stateMat *ᵥ (packState (v t) (i t) (it t)).ofLp +
        cfg.inputMat *ᵥ (u t).ofLp + cfg.disturbMat *ᵥ (iL t).ofLp)
    have hpack : rhs = packState (stateV rhs) (stateI rhs) (stateIt rhs) :=
      (packState_stateV_stateI_stateIt rhs).symm
    obtain ⟨hdv, hdi, hdit⟩ := hasDerivAt_packState_iff.mp (by rw [← hpack]; exact h t)
    refine ⟨stateV rhs, stateI rhs, stateIt rhs, hdv, hdi, hdit, ?_, ?_, ?_⟩
    · rw [show (stateI rhs).ofLp = -blk2 cfg.filterIndInvMat *ᵥ (v t).ofLp -
          (cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ) + blk2 (cfg.filterIndInvMat *
            cfg.filterResMat)) *ᵥ (i t).ofLp + blk2 cfg.filterIndInvMat *ᵥ (u t).ofLp from by
        ext k; simp [rhs, cfg.stateMat_mulVec_packState, cfg.inputMat_mulVec,
          cfg.disturbMat_mulVec, add_assoc]]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec
        cfg.filterIndMat_mul_filterIndInvMat, blk2_mulVec_jKron_one cfg.filterIndMat,
        blk2_inv_mulVec_blk2 _ cfg.filterIndMat_mul_filterIndInvMat]
    · rw [show (stateV rhs).ofLp = (-cfg.ωg • jKron (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (v t).ofLp + blk2 cfg.filterCapInvMat *ᵥ (i t).ofLp +
          blk2 (cfg.filterCapInvMat * cfg.graph.incidenceMat) *ᵥ (it t).ofLp -
          blk2 cfg.filterCapInvMat *ᵥ (iL t).ofLp from by
        ext k; simp [rhs, cfg.stateMat_mulVec_packState, cfg.inputMat_mulVec,
          cfg.disturbMat_mulVec, Matrix.neg_mulVec, sub_eq_add_neg, add_assoc]]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_mulVec_jKron_one cfg.filterCapMat,
        blk2_inv_mulVec cfg.filterCapMat_mul_filterCapInvMat,
        blk2_inv_mulVec_blk2 _ cfg.filterCapMat_mul_filterCapInvMat, neg_smul]
    · rw [show (stateIt rhs).ofLp = -blk2 (cfg.lineIndInvMat * cfg.graph.incidenceMatᵀ) *ᵥ
          (v t).ofLp - (cfg.ωg • jKron (1 : Matrix (Fin m) (Fin m) ℝ) +
            blk2 (cfg.lineIndInvMat * cfg.lineResMat)) *ᵥ (it t).ofLp from by
        ext k
        simp [rhs, cfg.stateMat_mulVec_packState, cfg.inputMat_mulVec, cfg.disturbMat_mulVec]]
      simp only [Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec_blk2 _
        cfg.lineIndMat_mul_lineIndInvMat, blk2_mulVec_jKron_one cfg.lineIndMat]


end Papers.arxiv_2407_07281
