module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.TwoSpeciesOnePathogen
public import Papers.arxiv_2405_20264.BranchingThreshold
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Two Species and Two Pathogens (`arXiv:2405.20264v1`, Sections 4.1–4.2)

This module formalizes the pathogen restriction reduction, Section 4.1 (`sys:ode-2p2v`, DFE,
next-generation matrix blocks, `B₁`, `B₂`, `R₀`), Section 4.2 (`sys:pgf-2p2v`, Jacobian `DF(u)`,
extinction and outbreak probabilities `eq:proba-outbreak-2p2v`), and concrete counterexamples for
the literal source typos in `main.tex:1331-1380` for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v1`, DOI `10.1007/s11538-025-01469-3`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open PaperLib
open scoped Matrix

public section

/-! ### 1. Pathogen Restriction Map -/

section PathogenRestriction

/-- Restricts a multi-pathogen parameter bundle to a single pathogen `v : ν`. -/
def restrictPathogen {σ ν : Type*} (p : ModelParams σ ν) (v : ν) :
    ModelParams σ (Fin 1) where
  b := p.b
  d := p.d
  ε q _ := p.ε q v
  γ q _ := p.γ q v
  β q r _ := p.β q r v
  hb := p.hb
  hd := p.hd
  hε q _ := p.hε q v
  hγ q _ := p.hγ q v
  hβ q r _ := p.hβ q r v

lemma restrictPathogen_def {σ ν : Type*} (p : ModelParams σ ν) (v : ν) :
    restrictPathogen p v =
      { b := p.b, d := p.d, ε := fun q _ ↦ p.ε q v, γ := fun q _ ↦ p.γ q v,
        β := fun q r _ ↦ p.β q r v, hb := p.hb, hd := p.hd,
        hε := fun q _ ↦ p.hε q v, hγ := fun q _ ↦ p.hγ q v,
        hβ := fun q r _ ↦ p.hβ q r v } := by rfl

@[simp] lemma restrictPathogen_b {σ ν : Type*} (p : ModelParams σ ν) (v : ν) (q : σ) :
    (restrictPathogen p v).b q = p.b q := by rfl

@[simp] lemma restrictPathogen_d {σ ν : Type*} (p : ModelParams σ ν) (v : ν) (q : σ) :
    (restrictPathogen p v).d q = p.d q := by rfl

@[simp] lemma restrictPathogen_ε {σ ν : Type*} (p : ModelParams σ ν) (v : ν)
    (q : σ) (w : Fin 1) :
    (restrictPathogen p v).ε q w = p.ε q v := by rfl

@[simp] lemma restrictPathogen_γ {σ ν : Type*} (p : ModelParams σ ν) (v : ν)
    (q : σ) (w : Fin 1) :
    (restrictPathogen p v).γ q w = p.γ q v := by rfl

@[simp] lemma restrictPathogen_β {σ ν : Type*} (p : ModelParams σ ν) (v : ν)
    (q r : σ) (w : Fin 1) :
    (restrictPathogen p v).β q r w = p.β q r v := by rfl

lemma S0_restrictPathogen {σ ν : Type*} (p : ModelParams σ ν) (v : ν) (q : σ) :
    S0 (restrictPathogen p v) q = S0 p q := by
  simp only [S0_apply, restrictPathogen_b, restrictPathogen_d]

@[simp] lemma BvMatrix_restrictPathogen {σ ν : Type*} (p : ModelParams σ ν) (v : ν)
    (w : Fin 1) :
    BvMatrix (restrictPathogen p v) w = BvMatrix p v := by
  ext q r; simp [BvMatrix_apply]

/-- Pathogen `v`'s reproduction number agrees with that of `restrictPathogen p v`. -/
theorem R0v_eq_R0v_restrictPathogen {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (v : ν) :
    R0v p v = R0v (restrictPathogen p v) 0 := by
  rw [R0v_def, R0v_def, BvMatrix_restrictPathogen]

/-- Full basic reproduction number of `restrictPathogen p v` equals `R0v p v`. -/
theorem R0_restrictPathogen {σ ν : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (p : ModelParams σ ν) (v : ν) :
    R0 (restrictPathogen p v) = R0v p v := by
  rw [R0_eq_sup_R0v]
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) ?_
  · obtain rfl : w = 0 := Subsingleton.elim _ _
    rw [R0v_eq_R0v_restrictPathogen p v]
  · rw [R0v_eq_R0v_restrictPathogen p v]
    exact Finset.le_sup' (R0v (restrictPathogen p v)) (Finset.mem_univ 0)

end PathogenRestriction

/-! ### 2. Deterministic Model, Blocks, and Reproduction Numbers -/

section Deterministic2P2V

/-- Susceptible coordinate expansion of the two-species two-pathogen SLIR vector field. -/
lemma slirVecField_2p2v_S (p : ModelParams (Fin 2) (Fin 2))
    (x : CompIdx (Fin 2) (Fin 2) → ℝ) (q : Fin 2) :
    slirVecField p x (CompIdx.S q) =
      p.b q - (p.β q 0 0 * x (CompIdx.I 0 0) + p.β q 0 1 * x (CompIdx.I 0 1) +
        p.β q 1 0 * x (CompIdx.I 1 0) + p.β q 1 1 * x (CompIdx.I 1 1) + p.d q) *
        x (CompIdx.S q) := by
  rw [slirVecField_S, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Latent coordinate expansion of the two-species two-pathogen SLIR vector field. -/
lemma slirVecField_2p2v_L (p : ModelParams (Fin 2) (Fin 2))
    (x : CompIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) :
    slirVecField p x (CompIdx.L q v) =
      (p.β q 0 v * x (CompIdx.I 0 v) + p.β q 1 v * x (CompIdx.I 1 v)) * x (CompIdx.S q) -
        (p.ε q v + p.d q) * x (CompIdx.L q v) := by
  rw [slirVecField_L, Fin.sum_univ_two]

/-- Infectious coordinate expansion of the two-species two-pathogen SLIR vector field. -/
lemma slirVecField_2p2v_I (p : ModelParams (Fin 2) (Fin 2))
    (x : CompIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) :
    slirVecField p x (CompIdx.I q v) =
      p.ε q v * x (CompIdx.L q v) - (p.γ q v + p.d q) * x (CompIdx.I q v) := by
  rw [slirVecField_I]

/-- Recovered coordinate expansion of the two-species two-pathogen SLIR vector field. -/
lemma slirVecField_2p2v_R (p : ModelParams (Fin 2) (Fin 2))
    (x : CompIdx (Fin 2) (Fin 2) → ℝ) (q : Fin 2) :
    slirVecField p x (CompIdx.R q) =
      p.γ q 0 * x (CompIdx.I q 0) + p.γ q 1 * x (CompIdx.I q 1) -
        p.d q * x (CompIdx.R q) := by
  rw [slirVecField_R, Fin.sum_univ_two]

/-- The disease-free state `dfeState p` is an equilibrium of `slirVecField p` for `P = V = 2`. -/
theorem slirVecField_dfeState_2p2v (p : ModelParams (Fin 2) (Fin 2)) :
    slirVecField p (dfeState p) = 0 := by
  ext c
  cases c with
  | S q =>
      simp only [slirVecField_S, dfeState_I, mul_zero, Finset.sum_const_zero, zero_add,
        dfeState_S, S0_apply, Pi.zero_apply]
      have hd : p.d q ≠ 0 := (p.hd q).ne'
      field_simp [hd]
      ring
  | L q v => simp [slirVecField_L]
  | I q v => simp [slirVecField_I]
  | R q => simp [slirVecField_R]

/-- Block decomposition of `G12Matrix p` in species-major order into
`S_q^0 diag(β_{qr0}, β_{qr1})`. -/
theorem G12Matrix_2p2v_eq (p : ModelParams (Fin 2) (Fin 2)) :
    (G12Matrix p).submatrix
        (Sum.elim (fun v : Fin 2 ↦ ((0 : Fin 2), v)) (fun v : Fin 2 ↦ ((1 : Fin 2), v)))
        (Sum.elim (fun v : Fin 2 ↦ ((0 : Fin 2), v)) (fun v : Fin 2 ↦ ((1 : Fin 2), v))) =
      Matrix.fromBlocks
        (S0 p 0 • Matrix.diagonal ![p.β 0 0 0, p.β 0 0 1])
        (S0 p 0 • Matrix.diagonal ![p.β 0 1 0, p.β 0 1 1])
        (S0 p 1 • Matrix.diagonal ![p.β 1 0 0, p.β 1 0 1])
        (S0 p 1 • Matrix.diagonal ![p.β 1 1 0, p.β 1 1 1]) := by
  ext a b
  rcases a with v | v <;> rcases b with w | w <;>
    fin_cases v <;> fin_cases w <;> simp [G12Matrix_apply]

/-- Explicit diagonal form of `W11Matrix p` for two species and two pathogens. -/
theorem W11Matrix_2p2v_eq (p : ModelParams (Fin 2) (Fin 2)) :
    (W11Matrix p).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      Matrix.diagonal ![p.d 0 + p.ε 0 0, p.d 0 + p.ε 0 1,
        p.d 1 + p.ε 1 0, p.d 1 + p.ε 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W11Matrix_apply, add_comm] <;> rfl

/-- Explicit diagonal form of `W21Matrix p` for two species and two pathogens. -/
theorem W21Matrix_2p2v_eq (p : ModelParams (Fin 2) (Fin 2)) :
    (W21Matrix p).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      Matrix.diagonal ![p.ε 0 0, p.ε 0 1, p.ε 1 0, p.ε 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W21Matrix_apply] <;> rfl

/-- Explicit diagonal form of `W22Matrix p` for two species and two pathogens. -/
theorem W22Matrix_2p2v_eq (p : ModelParams (Fin 2) (Fin 2)) :
    (W22Matrix p).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      Matrix.diagonal ![p.d 0 + p.γ 0 0, p.d 0 + p.γ 0 1,
        p.d 1 + p.γ 1 0, p.d 1 + p.γ 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W22Matrix_apply, add_comm] <;> rfl

/-- Explicit `2 × 2` next-generation matrix `B₀` for the first pathogen. -/
theorem BvMatrix_2p2v_zero (p : ModelParams (Fin 2) (Fin 2)) :
    BvMatrix p 0 =
      !![p.β 0 0 0 * p.ε 0 0 * S0 p 0 / ((p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0)),
         p.β 0 1 0 * p.ε 1 0 * S0 p 0 / ((p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1));
         p.β 1 0 0 * p.ε 0 0 * S0 p 1 / ((p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0)),
         p.β 1 1 0 * p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1))] := by
  ext q r
  fin_cases q <;> fin_cases r <;> simp [BvMatrix_apply]

/-- Explicit `2 × 2` next-generation matrix `B₁` for the second pathogen. -/
theorem BvMatrix_2p2v_one (p : ModelParams (Fin 2) (Fin 2)) :
    BvMatrix p 1 =
      !![p.β 0 0 1 * p.ε 0 1 * S0 p 0 / ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0)),
         p.β 0 1 1 * p.ε 1 1 * S0 p 0 / ((p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1));
         p.β 1 0 1 * p.ε 0 1 * S0 p 1 / ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0)),
         p.β 1 1 1 * p.ε 1 1 * S0 p 1 / ((p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1))] := by
  ext q r
  fin_cases q <;> fin_cases r <;> simp [BvMatrix_apply]

/-- Closed-form Perron root formula for `R0v p v` when `P = 2` and `V = 2`. -/
theorem R0v_twoSpeciesTwoPathogens_eq (p : ModelParams (Fin 2) (Fin 2)) (v : Fin 2) :
    R0v p v = twoByTwoPerronFormula (BvMatrix p v) := by
  rw [R0v_eq_R0v_restrictPathogen p v, R0v_twoSpeciesOnePathogen_eq, B21_def,
    BvMatrix_restrictPathogen, twoByTwoPerronFormula_apply]

/-- Basic reproduction number `R0 p = max (R0v p 0) (R0v p 1)` for `P = V = 2`. -/
theorem R0_twoSpeciesTwoPathogens_eq (p : ModelParams (Fin 2) (Fin 2)) :
    R0 p = max (R0v p 0) (R0v p 1) := by
  rw [R0_eq_sup_R0v]
  refine le_antisymm ?_ (max_le (Finset.le_sup' (R0v p) (Finset.mem_univ 0))
    (Finset.le_sup' (R0v p) (Finset.mem_univ 1)))
  refine Finset.sup'_le _ _ fun v _ ↦ ?_
  fin_cases v
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Expanded form of `R0 p` in terms of `twoByTwoPerronFormula` on `BvMatrix p 0` and `1`. -/
theorem R0_twoSpeciesTwoPathogens_expanded (p : ModelParams (Fin 2) (Fin 2)) :
    R0 p = max (twoByTwoPerronFormula (BvMatrix p 0))
      (twoByTwoPerronFormula (BvMatrix p 1)) := by
  rw [R0_twoSpeciesTwoPathogens_eq, R0v_twoSpeciesTwoPathogens_eq,
    R0v_twoSpeciesTwoPathogens_eq]

end Deterministic2P2V

/-! ### 3. Branching Process Generating Function, Jacobian, and Thresholds -/

section Branching2P2V

/-- Latent coordinate formula for `bpaPGF p u` when `P = V = 2`. -/
lemma bpaPGF_2p2v_inl (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) :
    bpaPGF p u (Sum.inl (q, v)) =
      (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q) :=
  bpaPGF_apply_inl p u q v

/-- Repaired infectious coordinate formula for `bpaPGF p u` when `P = V = 2`, summing over
`u (Sum.inl (r, v))` and normalizing by `trueLambda p q v`. -/
lemma bpaPGF_2p2v_inr (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) :
    bpaPGF p u (Sum.inr (q, v)) =
      ((p.β 0 q v * S0 p 0 * u (Sum.inl (0, v)) +
        p.β 1 q v * S0 p 1 * u (Sum.inl (1, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q)) / trueLambda p q v := by
  rw [bpaPGF_apply_inr, Fin.sum_univ_two]

/-- Upper-right `4 × 4` diagonal block `M12` of the repaired Jacobian `trueDF2P2V p u`. -/
def true2p2vM12 (p : ModelParams (Fin 2) (Fin 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal (fun pv ↦ p.ε pv.1 pv.2 / (p.ε pv.1 pv.2 + p.d pv.1))

lemma true2p2vM12_def (p : ModelParams (Fin 2) (Fin 2)) :
    true2p2vM12 p =
      Matrix.diagonal (fun pv ↦ p.ε pv.1 pv.2 / (p.ε pv.1 pv.2 + p.d pv.1)) := by rfl

@[simp] lemma true2p2vM12_apply (p : ModelParams (Fin 2) (Fin 2)) (a b : Fin 2 × Fin 2) :
    true2p2vM12 p a b =
      if a = b then p.ε a.1 a.2 / (p.ε a.1 a.2 + p.d a.1) else 0 := by
  by_cases h : a = b <;> simp [true2p2vM12, h]

/-- Lower-left `4 × 4` block `M21` of the repaired Jacobian `trueDF2P2V p u`. -/
def true2p2vM21 (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun pv rw ↦
    if pv.2 = rw.2 then
      p.β rw.1 pv.1 pv.2 * S0 p rw.1 * u (Sum.inr pv) / trueLambda p pv.1 pv.2
    else 0

lemma true2p2vM21_def (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    true2p2vM21 p u = fun pv rw ↦
      if pv.2 = rw.2 then
        p.β rw.1 pv.1 pv.2 * S0 p rw.1 * u (Sum.inr pv) / trueLambda p pv.1 pv.2
      else 0 := by rfl

@[simp] lemma true2p2vM21_apply (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (pv rw : Fin 2 × Fin 2) :
    true2p2vM21 p u pv rw =
      if pv.2 = rw.2 then
        p.β rw.1 pv.1 pv.2 * S0 p rw.1 * u (Sum.inr pv) / trueLambda p pv.1 pv.2
      else 0 := by rfl

/-- Lower-right `4 × 4` diagonal block `M22` of the repaired Jacobian `trueDF2P2V p u`. -/
def true2p2vM22 (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal fun pv ↦
    (p.β 0 pv.1 pv.2 * S0 p 0 * u (Sum.inl (0, pv.2)) +
      p.β 1 pv.1 pv.2 * S0 p 1 * u (Sum.inl (1, pv.2))) / trueLambda p pv.1 pv.2

lemma true2p2vM22_def (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    true2p2vM22 p u = Matrix.diagonal fun pv ↦
      (p.β 0 pv.1 pv.2 * S0 p 0 * u (Sum.inl (0, pv.2)) +
        p.β 1 pv.1 pv.2 * S0 p 1 * u (Sum.inl (1, pv.2))) / trueLambda p pv.1 pv.2 := by rfl

@[simp] lemma true2p2vM22_apply (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (a b : Fin 2 × Fin 2) :
    true2p2vM22 p u a b =
      if a = b then
        (p.β 0 a.1 a.2 * S0 p 0 * u (Sum.inl (0, a.2)) +
          p.β 1 a.1 a.2 * S0 p 1 * u (Sum.inl (1, a.2))) / trueLambda p a.1 a.2
      else 0 := by
  by_cases h : a = b <;> simp [true2p2vM22, h]

/-- Repaired `8 × 8` Jacobian matrix `DF(u)` of `bpaPGF p` for two species and two pathogens. -/
def trueDF2P2V (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    Matrix (InfIdx (Fin 2) (Fin 2)) (InfIdx (Fin 2) (Fin 2)) ℝ :=
  Matrix.fromBlocks 0 (true2p2vM12 p) (true2p2vM21 p u) (true2p2vM22 p u)

lemma trueDF2P2V_def (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    trueDF2P2V p u =
      Matrix.fromBlocks 0 (true2p2vM12 p) (true2p2vM21 p u) (true2p2vM22 p u) := by rfl

@[simp] lemma trueDF2P2V_inl_inl (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (a b : Fin 2 × Fin 2) :
    trueDF2P2V p u (Sum.inl a) (Sum.inl b) = 0 := by rfl

@[simp] lemma trueDF2P2V_inl_inr (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (a b : Fin 2 × Fin 2) :
    trueDF2P2V p u (Sum.inl a) (Sum.inr b) = true2p2vM12 p a b := by rfl

@[simp] lemma trueDF2P2V_inr_inl (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (a b : Fin 2 × Fin 2) :
    trueDF2P2V p u (Sum.inr a) (Sum.inl b) = true2p2vM21 p u a b := by rfl

@[simp] lemma trueDF2P2V_inr_inr (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (a b : Fin 2 × Fin 2) :
    trueDF2P2V p u (Sum.inr a) (Sum.inr b) = true2p2vM22 p u a b := by rfl

/-- Exact Fréchet derivative of `bpaPGF p` at `u` for `P = 2` species and `V = 2` pathogens. -/
theorem hasFDerivAt_bpaPGF_2p2v (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    HasFDerivAt (bpaPGF p)
      ((Matrix.toLin' (trueDF2P2V p u)).toContinuousLinearMap) u := by
  let pr : InfIdx (Fin 2) (Fin 2) → (InfIdx (Fin 2) (Fin 2) → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InfIdx (Fin 2) (Fin 2) ↦ ℝ) j
  have hL_eq : (Matrix.toLin' (trueDF2P2V p u)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun idx ↦
        (pr idx).comp (Matrix.toLin' (trueDF2P2V p u)).toContinuousLinearMap := by
    ext h idx; rfl
  rw [hL_eq, hasFDerivAt_pi]
  intro idx
  have hpr : ∀ j, HasFDerivAt (fun x : InfIdx (Fin 2) (Fin 2) → ℝ ↦ x j) (pr j) u :=
    fun j ↦ (pr j).hasFDerivAt
  rcases idx with ⟨q, v⟩ | ⟨q, v⟩
  · have hfn : (fun x : InfIdx (Fin 2) (Fin 2) → ℝ ↦ bpaPGF p x (Sum.inl (q, v))) =
        fun x ↦ (p.ε q v * x (Sum.inr (q, v)) + p.d q) * (p.ε q v + p.d q)⁻¹ := by
      funext x
      rw [bpaPGF_2p2v_inl, div_eq_mul_inv]
    rw [hfn]
    have hd := (((hpr (Sum.inr (q, v))).const_mul (p.ε q v)).add_const
      (p.d q)).mul_const (p.ε q v + p.d q)⁻¹
    convert hd using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      smul_apply, smul_eq_mul, pr]
    rw [sum_infIdx]
    simp only [trueDF2P2V_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      trueDF2P2V_inl_inr, true2p2vM12_apply, Prod.mk.injEq, ite_mul]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single v]
      · simp [div_eq_mul_inv]; ring
      · intro w _ hvw; simp [Ne.symm hvw]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · intro r _ hqr; exact Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · have hfn : (fun x : InfIdx (Fin 2) (Fin 2) → ℝ ↦ bpaPGF p x (Sum.inr (q, v))) =
        fun x ↦ ((p.β 0 q v * S0 p 0 * x (Sum.inl (0, v)) +
          p.β 1 q v * S0 p 1 * x (Sum.inl (1, v))) * x (Sum.inr (q, v)) +
          (p.γ q v + p.d q)) * (trueLambda p q v)⁻¹ := by
      funext x
      rw [bpaPGF_2p2v_inr, div_eq_mul_inv]
    rw [hfn]
    have hS : HasFDerivAt (fun x : InfIdx (Fin 2) (Fin 2) → ℝ ↦
        p.β 0 q v * S0 p 0 * x (Sum.inl (0, v)) + p.β 1 q v * S0 p 1 * x (Sum.inl (1, v)))
        ((p.β 0 q v * S0 p 0) • pr (Sum.inl (0, v)) +
          (p.β 1 q v * S0 p 1) • pr (Sum.inl (1, v))) u :=
      ((hpr (Sum.inl (0, v))).const_mul (p.β 0 q v * S0 p 0)).add
        ((hpr (Sum.inl (1, v))).const_mul (p.β 1 q v * S0 p 1))
    have hd := ((hS.mul (hpr (Sum.inr (q, v)))).add_const (p.γ q v + p.d q)).mul_const
      (trueLambda p q v)⁻¹
    convert hd using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      smul_apply, add_apply, smul_eq_mul, pr]
    rw [sum_infIdx]
    simp only [trueDF2P2V_inr_inl, true2p2vM21_apply, trueDF2P2V_inr_inr, true2p2vM22_apply,
      Prod.mk.injEq, ite_mul, zero_mul]
    have hL : (∑ r : Fin 2, ∑ w : Fin 2,
        if v = w then
          p.β r q v * S0 p r * u (Sum.inr (q, v)) / trueLambda p q v * h (Sum.inl (r, w))
        else 0) =
        (p.β 0 q v * S0 p 0 * h (Sum.inl (0, v)) +
          p.β 1 q v * S0 p 1 * h (Sum.inl (1, v))) *
          u (Sum.inr (q, v)) * (trueLambda p q v)⁻¹ := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases v <;> simp [div_eq_mul_inv] <;> ring
    have hI : (∑ r : Fin 2, ∑ w : Fin 2,
        if q = r ∧ v = w then
          (p.β 0 q v * S0 p 0 * u (Sum.inl (0, v)) +
            p.β 1 q v * S0 p 1 * u (Sum.inl (1, v))) / trueLambda p q v * h (Sum.inr (r, w))
        else 0) =
        (p.β 0 q v * S0 p 0 * u (Sum.inl (0, v)) +
          p.β 1 q v * S0 p 1 * u (Sum.inl (1, v))) *
          h (Sum.inr (q, v)) * (trueLambda p q v)⁻¹ := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases q <;> fin_cases v <;> simp [div_eq_mul_inv] <;> ring
    rw [hL, hI]
    ring

/-- Extinction and outbreak probability threshold theorem for the two-species two-pathogen MBPA,
covering both `max (R0v p 0) (R0v p 1) ≤ 1` (`R0 p ≤ 1`) and `1 < max (R0v p 0) (R0v p 1)`. -/
theorem bpa_2p2v_extinction_outbreak (p : ModelParams (Fin 2) (Fin 2))
    (α₀ : InfIdx (Fin 2) (Fin 2) → ℕ) :
    let _ : MeasurableSpace (OffspringEvent (Fin 2)) := ⊤
    let q := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    let P_ext := (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
      {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0}
    (P_ext = ∏ r : Fin 2, ∏ v : Fin 2,
        q (Sum.inl (r, v)) ^ α₀ (Sum.inl (r, v)) *
          q (Sum.inr (r, v)) ^ α₀ (Sum.inr (r, v)) ∧
      P_ext = q (Sum.inl (0, 0)) ^ α₀ (Sum.inl (0, 0)) *
        q (Sum.inl (0, 1)) ^ α₀ (Sum.inl (0, 1)) *
        q (Sum.inl (1, 0)) ^ α₀ (Sum.inl (1, 0)) *
        q (Sum.inl (1, 1)) ^ α₀ (Sum.inl (1, 1)) *
        q (Sum.inr (0, 0)) ^ α₀ (Sum.inr (0, 0)) *
        q (Sum.inr (0, 1)) ^ α₀ (Sum.inr (0, 1)) *
        q (Sum.inr (1, 0)) ^ α₀ (Sum.inr (1, 0)) *
        q (Sum.inr (1, 1)) ^ α₀ (Sum.inr (1, 1)) ∧
      1 - P_ext = 1 - ∏ r : Fin 2, ∏ v : Fin 2,
        q (Sum.inl (r, v)) ^ α₀ (Sum.inl (r, v)) *
          q (Sum.inr (r, v)) ^ α₀ (Sum.inr (r, v))) ∧
    (max (R0v p 0) (R0v p 1) ≤ 1 → P_ext = 1 ∧ 1 - P_ext = 0) ∧
    (1 < max (R0v p 0) (R0v p 1) →
      q ≠ 1 ∧
      (∀ v : Fin 2, 1 < R0v p v →
        ∃ r : Fin 2, q (Sum.inl (r, v)) < 1 ∧ q (Sum.inr (r, v)) < 1) ∧
      ((∀ idx, 0 < α₀ idx) → P_ext < 1 ∧ 0 < 1 - P_ext)) := by
  intro m q P_ext
  have hm : @MeasurableSingletonClass (OffspringEvent (Fin 2)) m :=
    ⟨fun _ ↦ trivial⟩
  have hfix : bpaPGF p q = q := by
    dsimp only [q]
    rw [bpaPGF_def]
    exact ProbabilityTheory.extinctionFixedPt_fixed (bpaOffspringLaw p)
  have hinl (r v : Fin 2) :
      (p.ε r v * q (Sum.inr (r, v)) + p.d r) / (p.ε r v + p.d r) = q (Sum.inl (r, v)) := by
    rw [← bpaPGF_apply_inl p q r v, hfix]
  have hprod : P_ext = ∏ r : Fin 2, ∏ v : Fin 2,
      q (Sum.inl (r, v)) ^ α₀ (Sum.inl (r, v)) *
        q (Sum.inr (r, v)) ^ α₀ (Sum.inr (r, v)) := by
    dsimp only [P_ext, q]
    rw [bpa_extinction_prob_eq p α₀, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
    rw [hinl r v]
  have h8 : P_ext = q (Sum.inl (0, 0)) ^ α₀ (Sum.inl (0, 0)) *
      q (Sum.inl (0, 1)) ^ α₀ (Sum.inl (0, 1)) *
      q (Sum.inl (1, 0)) ^ α₀ (Sum.inl (1, 0)) *
      q (Sum.inl (1, 1)) ^ α₀ (Sum.inl (1, 1)) *
      q (Sum.inr (0, 0)) ^ α₀ (Sum.inr (0, 0)) *
      q (Sum.inr (0, 1)) ^ α₀ (Sum.inr (0, 1)) *
      q (Sum.inr (1, 0)) ^ α₀ (Sum.inr (1, 0)) *
      q (Sum.inr (1, 1)) ^ α₀ (Sum.inr (1, 1)) := by
    rw [hprod, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  refine ⟨⟨hprod, h8, congrArg (1 - ·) hprod⟩, ?_, ?_⟩
  · intro hle
    have hR0 : R0 p ≤ 1 := by rwa [R0_twoSpeciesTwoPathogens_eq]
    have h1 : P_ext = 1 := (bpa_extinction_eq_one_of_R0_le_one p hR0).2.2 α₀
    exact ⟨h1, by rw [h1, sub_self]⟩
  · intro hgt
    have hR0 : 1 < R0 p := by rwa [R0_twoSpeciesTwoPathogens_eq]
    obtain ⟨_, _, hne, _, _, hblock⟩ := bpa_extinction_lt_one_of_one_lt_R0 p hR0
    refine ⟨hne, hblock, fun hα ↦ ?_⟩
    have hlt := bpa_extinction_prob_lt_one_of_pos_init p hR0 hα
    exact ⟨hlt, sub_pos.mpr hlt⟩

end Branching2P2V

/-! ### 4. Literal Section 4.2 Source Discrepancy Witnesses -/

section Errata2P2V

/-- Literal 8-tuple index listing from Section 4.2, which repeats `Sum.inr (1, 0)` (`u₂₁ⁱ`, `f₂₁ⁱ`)
at positions `5` and `6` and omits `Sum.inr (0, 1)` (`u₁₂ⁱ`, `f₁₂ⁱ`). -/
def literal2p2vTupleIdx : Fin 8 → InfIdx (Fin 2) (Fin 2)
  | 0 => Sum.inl (0, 0)
  | 1 => Sum.inl (0, 1)
  | 2 => Sum.inl (1, 0)
  | 3 => Sum.inl (1, 1)
  | 4 => Sum.inr (0, 0)
  | 5 => Sum.inr (1, 0)
  | 6 => Sum.inr (1, 0)
  | 7 => Sum.inr (1, 1)

lemma literal2p2vTupleIdx_def (k : Fin 8) :
    literal2p2vTupleIdx k = match k with
      | 0 => Sum.inl (0, 0)
      | 1 => Sum.inl (0, 1)
      | 2 => Sum.inl (1, 0)
      | 3 => Sum.inl (1, 1)
      | 4 => Sum.inr (0, 0)
      | 5 => Sum.inr (1, 0)
      | 6 => Sum.inr (1, 0)
      | 7 => Sum.inr (1, 1) := by
  fin_cases k <;> rfl

/-- Literal infectious generating-function component `f_{pv}^i(u)` using `u_{pv}^ℓ` inside the
sum and dividing by `literalLambda p q v`. -/
def literal2p2vF_inr (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) : ℝ :=
  ((∑ r : Fin 2, p.β r q v * S0 p r * u (Sum.inl (q, v))) * u (Sum.inr (q, v)) +
    (p.γ q v + p.d q)) / literalLambda p q v

lemma literal2p2vF_inr_def (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) :
    literal2p2vF_inr p u q v =
      ((∑ r : Fin 2, p.β r q v * S0 p r * u (Sum.inl (q, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q)) / literalLambda p q v := by rfl

@[simp] lemma literal2p2vF_inr_apply (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (q v : Fin 2) :
    literal2p2vF_inr p u q v =
      ((∑ r : Fin 2, p.β r q v * S0 p r * u (Sum.inl (q, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q)) / literalLambda p q v := by rfl

/-- Literal `4 × 4` block `M21` written in Section 4.2, swapping off-diagonal `β` indices
`β_{pv,qv}` vs `β_{qv,pv}` and dividing by `literalLambda`. -/
def literal2p2vM21 (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun pv rw ↦
    if pv.2 = rw.2 then
      p.β pv.1 rw.1 pv.2 * S0 p rw.1 * u (Sum.inr pv) / literalLambda p pv.1 pv.2
    else 0

lemma literal2p2vM21_def (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    literal2p2vM21 p u = fun pv rw ↦
      if pv.2 = rw.2 then
        p.β pv.1 rw.1 pv.2 * S0 p rw.1 * u (Sum.inr pv) / literalLambda p pv.1 pv.2
      else 0 := by rfl

@[simp] lemma literal2p2vM21_apply (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (pv rw : Fin 2 × Fin 2) :
    literal2p2vM21 p u pv rw =
      if pv.2 = rw.2 then
        p.β pv.1 rw.1 pv.2 * S0 p rw.1 * u (Sum.inr pv) / literalLambda p pv.1 pv.2
      else 0 := by rfl

/-- Literal `4 × 4` diagonal block `M22` written in Section 4.2, swapping off-diagonal `β` indices
and dividing by `literalLambda`. -/
def literal2p2vM22 (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal fun pv ↦
    (p.β pv.1 0 pv.2 * S0 p 0 * u (Sum.inl (0, pv.2)) +
      p.β pv.1 1 pv.2 * S0 p 1 * u (Sum.inl (1, pv.2))) / literalLambda p pv.1 pv.2

lemma literal2p2vM22_def (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ) :
    literal2p2vM22 p u = Matrix.diagonal fun pv ↦
      (p.β pv.1 0 pv.2 * S0 p 0 * u (Sum.inl (0, pv.2)) +
        p.β pv.1 1 pv.2 * S0 p 1 * u (Sum.inl (1, pv.2))) / literalLambda p pv.1 pv.2 := by rfl

@[simp] lemma literal2p2vM22_apply (p : ModelParams (Fin 2) (Fin 2))
    (u : InfIdx (Fin 2) (Fin 2) → ℝ) (a b : Fin 2 × Fin 2) :
    literal2p2vM22 p u a b =
      if a = b then
        (p.β a.1 0 a.2 * S0 p 0 * u (Sum.inl (0, a.2)) +
          p.β a.1 1 a.2 * S0 p 1 * u (Sum.inl (1, a.2))) / literalLambda p a.1 a.2
      else 0 := by
  by_cases h : a = b <;> simp [literal2p2vM22, h]

private lemma matrix_eq_of_toContinuousLinearMap_toLin'_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ}
    (h : (Matrix.toLin' A).toContinuousLinearMap = (Matrix.toLin' B).toContinuousLinearMap) :
    A = B := by
  ext i j
  have hfun := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ L (Pi.single j 1) i) h
  simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using hfun

private def erratumWitnessParams2P2V : ModelParams (Fin 2) (Fin 2) where
  b := fun _ ↦ 1
  d := fun _ ↦ 1
  ε := fun _ _ ↦ 1
  γ := fun _ _ ↦ 1
  β := fun q r _ ↦ if q = 0 ∧ r = 1 then 2 else 0
  hb := fun _ ↦ zero_lt_one
  hd := fun _ ↦ zero_lt_one
  hε := fun _ _ ↦ zero_lt_one
  hγ := fun _ _ ↦ zero_lt_one
  hβ := fun _ _ _ ↦ by split_ifs <;> norm_num

/-- Concrete witness refuting the literal 8-tuple index listing in Section 4.2:
`literal2p2vTupleIdx` is neither surjective (omitting `Sum.inr (0, 1)`) nor injective
(repeating `Sum.inr (1, 0)`). -/
theorem literal2p2vTupleIdx_erratum_witness :
    ¬ Function.Surjective literal2p2vTupleIdx ∧
    ¬ Function.Injective literal2p2vTupleIdx ∧
    (literal2p2vTupleIdx 5 = literal2p2vTupleIdx 6) ∧
    (∀ k : Fin 8, literal2p2vTupleIdx k ≠ Sum.inr (0, 1)) := by
  have hmiss : ∀ k : Fin 8, literal2p2vTupleIdx k ≠ Sum.inr (0, 1) := by
    intro k; fin_cases k <;> simp [literal2p2vTupleIdx_def]
  have h56 : literal2p2vTupleIdx 5 = literal2p2vTupleIdx 6 := rfl
  refine ⟨fun hsur ↦ ?_, fun hinj ↦ ?_, h56, hmiss⟩
  · obtain ⟨k, hk⟩ := hsur (Sum.inr (0, 1)); exact hmiss k hk
  · have := hinj h56; contradiction

/-- Concrete witness refuting the literal generating-function component `literal2p2vF_inr`: it fails
normalization at `u = 1` under asymmetric transmission and disagrees with `bpaPGF` even when `β`
is symmetric because `u_{pv}^ℓ` replaces `u_{qv}^ℓ`. -/
theorem literal2p2vF_inr_erratum_witness :
    (∃ p : ModelParams (Fin 2) (Fin 2),
      literal2p2vF_inr p 1 0 0 ≠ 1 ∧
      literal2p2vF_inr p 1 0 0 ≠ bpaPGF p 1 (Sum.inr (0, 0))) ∧
    (∃ (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ),
      (∀ q v, literalLambda p q v = trueLambda p q v) ∧
      literal2p2vF_inr p u 0 0 ≠ bpaPGF p u (Sum.inr (0, 0))) := by
  refine ⟨⟨erratumWitnessParams2P2V, ?_, ?_⟩, ?_⟩
  · simp [literal2p2vF_inr_apply, literalLambda_def, S0_apply, erratumWitnessParams2P2V]
    norm_num
  · simp [literal2p2vF_inr_apply, literalLambda_def, trueLambda_apply,
      S0_apply, erratumWitnessParams2P2V]
    norm_num
  · let p : ModelParams (Fin 2) (Fin 2) :=
      { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1,
        β := fun _ _ _ ↦ 1, hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one,
        hε := fun _ _ ↦ zero_lt_one, hγ := fun _ _ ↦ zero_lt_one,
        hβ := fun _ _ _ ↦ zero_le_one }
    let u : InfIdx (Fin 2) (Fin 2) → ℝ
      | Sum.inl (0, _) => 0
      | _ => 1
    refine ⟨p, u, fun q v ↦ by simp [literalLambda_def, trueLambda_apply, S0_apply, p], ?_⟩
    simp [literal2p2vF_inr_apply, literalLambda_def, trueLambda_apply, S0_apply, p, u]
    norm_num

/-- Concrete witness refuting the literal Jacobian block `literal2p2vM21`: it disagrees with
`true2p2vM21` on all four off-diagonal `β`-swapped entries and fails `HasFDerivAt`. -/
theorem literal2p2vM21_erratum_witness :
    ∃ (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ),
      literal2p2vM21 p u (0, 0) (1, 0) ≠ true2p2vM21 p u (0, 0) (1, 0) ∧
      literal2p2vM21 p u (0, 1) (1, 1) ≠ true2p2vM21 p u (0, 1) (1, 1) ∧
      literal2p2vM21 p u (1, 0) (0, 0) ≠ true2p2vM21 p u (1, 0) (0, 0) ∧
      literal2p2vM21 p u (1, 1) (0, 1) ≠ true2p2vM21 p u (1, 1) (0, 1) ∧
      Matrix.fromBlocks 0 (true2p2vM12 p) (literal2p2vM21 p u) (true2p2vM22 p u) ≠
        trueDF2P2V p u ∧
      ¬ HasFDerivAt (bpaPGF p)
          ((Matrix.toLin' (Matrix.fromBlocks 0 (true2p2vM12 p)
            (literal2p2vM21 p u) (true2p2vM22 p u))).toContinuousLinearMap) u := by
  let p := erratumWitnessParams2P2V
  let u : InfIdx (Fin 2) (Fin 2) → ℝ := 1
  have hne (a b : Fin 2 × Fin 2)
      (h : a = (0, 0) ∧ b = (1, 0) ∨ a = (0, 1) ∧ b = (1, 1) ∨
        a = (1, 0) ∧ b = (0, 0) ∨ a = (1, 1) ∧ b = (0, 1)) :
      literal2p2vM21 p u a b ≠ true2p2vM21 p u a b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [literal2p2vM21_apply, true2p2vM21_apply, literalLambda_def, trueLambda_apply,
          S0_apply, p, erratumWitnessParams2P2V, u]
        norm_num
  have hmat : Matrix.fromBlocks 0 (true2p2vM12 p) (literal2p2vM21 p u) (true2p2vM22 p u) ≠
      trueDF2P2V p u := fun heq ↦
    hne _ _ (Or.inl ⟨rfl, rfl⟩) (congrArg (fun M ↦ M (Sum.inr (0, 0)) (Sum.inl (1, 0))) heq)
  refine ⟨p, u, hne _ _ (Or.inl ⟨rfl, rfl⟩), hne _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    hne _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    hne _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hmat, fun hf ↦ ?_⟩
  exact hmat (matrix_eq_of_toContinuousLinearMap_toLin'_eq
    ((hasFDerivAt_bpaPGF_2p2v p u).unique hf)).symm

/-- Concrete witness refuting the literal Jacobian block `literal2p2vM22`: it disagrees with
`true2p2vM22` on all four diagonal entries and fails `HasFDerivAt`. -/
theorem literal2p2vM22_erratum_witness :
    ∃ (p : ModelParams (Fin 2) (Fin 2)) (u : InfIdx (Fin 2) (Fin 2) → ℝ),
      literal2p2vM22 p u (0, 0) (0, 0) ≠ true2p2vM22 p u (0, 0) (0, 0) ∧
      literal2p2vM22 p u (0, 1) (0, 1) ≠ true2p2vM22 p u (0, 1) (0, 1) ∧
      literal2p2vM22 p u (1, 0) (1, 0) ≠ true2p2vM22 p u (1, 0) (1, 0) ∧
      literal2p2vM22 p u (1, 1) (1, 1) ≠ true2p2vM22 p u (1, 1) (1, 1) ∧
      Matrix.fromBlocks 0 (true2p2vM12 p) (true2p2vM21 p u) (literal2p2vM22 p u) ≠
        trueDF2P2V p u ∧
      ¬ HasFDerivAt (bpaPGF p)
          ((Matrix.toLin' (Matrix.fromBlocks 0 (true2p2vM12 p)
            (true2p2vM21 p u) (literal2p2vM22 p u))).toContinuousLinearMap) u := by
  let p := erratumWitnessParams2P2V
  let u : InfIdx (Fin 2) (Fin 2) → ℝ := 1
  have hne (a : Fin 2 × Fin 2) : literal2p2vM22 p u a a ≠ true2p2vM22 p u a a := by
    rcases a with ⟨q, v⟩
    fin_cases q <;> fin_cases v <;>
      · simp [literal2p2vM22_apply, true2p2vM22_apply, literalLambda_def, trueLambda_apply,
          S0_apply, p, erratumWitnessParams2P2V, u]
        norm_num
  have hmat : Matrix.fromBlocks 0 (true2p2vM12 p) (true2p2vM21 p u) (literal2p2vM22 p u) ≠
      trueDF2P2V p u := fun heq ↦
    hne (0, 0) (congrArg (fun M ↦ M (Sum.inr (0, 0)) (Sum.inr (0, 0))) heq)
  refine ⟨p, u, hne (0, 0), hne (0, 1), hne (1, 0), hne (1, 1), hmat, fun hf ↦ ?_⟩
  exact hmat (matrix_eq_of_toContinuousLinearMap_toLin'_eq
    ((hasFDerivAt_bpaPGF_2p2v p u).unique hf)).symm

end Errata2P2V

end

end Papers.arxiv_2405_20264
