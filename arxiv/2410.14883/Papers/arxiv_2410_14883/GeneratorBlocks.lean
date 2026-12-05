module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jesús Lopez-Herrero, Diana Taipe,
   "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", arXiv:2410.14883 (v1),
   https://arxiv.org/abs/2410.14883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14883.Model
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Logic.Relation

import PaperLib.LinearAlgebra.Matrix.HMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Tridiagonal Generator Structure, Schur Complements, and Taussky Invertibility

Formalization of the level and sub-level block decomposition of `svirsGenerator N rates`, the
explicit matrix-vector action of each tridiagonal level block, strict diagonal dominance and
M-matrix inverse nonnegativity of `-A_{i,i}` and of the repaired Schur complement blocks
`B_{i,i}`, and complex/real Taussky invertibility of the coupled infectious-level linear
operator on `⋃_{i=1}^N S(i)` for `‖z‖ ≤ 1`, following María Jesús Lopez-Herrero and Diana Taipe,
*Disease Incidence in a Stochastic SVIRS Model with Waning Immunity* (`arXiv:2410.14883v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.14883».levelToState`, `Papers.«arxiv-2410.14883».subLevelToLevel`:
  canonical embeddings of `SVIRSLevel N i` into `SVIRSState N` and of `SVIRSSubLevel N i s` into
  `SVIRSLevel N i`, with `@[simp]` coordinate lemmas and injectivity.
* `Papers.«arxiv-2410.14883».levelBlock`,
  `Papers.«arxiv-2410.14883».levelBlock_eq_zero_of_succ_lt`,
  `Papers.«arxiv-2410.14883».levelBlock_eq_zero_of_lt_succ`,
  `Papers.«arxiv-2410.14883».levelBlock_zero_eq_zero_of_ne`,
  `Papers.«arxiv-2410.14883».levelBlock_N_N_eq`: level blocks `A_{i,j}`, block-tridiagonal
  vanishing, disease-free row vanishing, and top-level singleton evaluation `-γ N`.
* `Papers.«arxiv-2410.14883».subLevelBlockLower`, `Papers.«arxiv-2410.14883».subLevelBlockDiagSub`,
  `Papers.«arxiv-2410.14883».subLevelBlockDiag`, `Papers.«arxiv-2410.14883».subLevelBlockDiagAdd`,
  `Papers.«arxiv-2410.14883».subLevelBlockUpperSub`,
  `Papers.«arxiv-2410.14883».subLevelBlockUpperSame`: exact sub-level blocks `B_{i,i'}(s,s')`
  matching `levelBlock N rates i j` across all active and off-diagonal sub-level pairs.
* `Papers.«arxiv-2410.14883».levelBlock_lower_mulVec_apply`,
  `Papers.«arxiv-2410.14883».levelBlock_diag_mulVec_apply`,
  `Papers.«arxiv-2410.14883».levelBlock_upper_mulVec_apply`: coordinate formulas for
  `(levelBlock N rates i j) *ᵥ w`.
* `Papers.«arxiv-2410.14883».isStrictlyRowDiagDominant_neg_levelBlock`,
  `Papers.«arxiv-2410.14883».isUnit_neg_levelBlock`, `Papers.«arxiv-2410.14883».isUnit_levelBlock`,
  `Papers.«arxiv-2410.14883».isEntrywiseNonneg_inv_neg_levelBlock`: strict row diagonal dominance
  (margin `γ i`), invertibility, and entrywise inverse nonnegativity of `-A_{i,i}` for `0 < i`.
* `Papers.«arxiv-2410.14883».schurDiagBlock`,
  `Papers.«arxiv-2410.14883».neg_schurDiagBlock_zMatrix_and_rowSum`,
  `Papers.«arxiv-2410.14883».isStrictlyRowDiagDominant_neg_schurDiagBlock`,
  `Papers.«arxiv-2410.14883».isUnit_neg_schurDiagBlock`,
  `Papers.«arxiv-2410.14883».isUnit_schurDiagBlock`,
  `Papers.«arxiv-2410.14883».isEntrywiseNonneg_inv_neg_schurDiagBlock`: recursive Schur
  complement blocks `B_{1,1} = A_{1,1}` and
  `B_{i+1,i+1} = A_{i+1,i+1} - A_{i+1,i} * B_{i,i}⁻¹ * A_{i,i+1}`, Z-matrix and positive
  row-sum invariants, strict row dominance, invertibility, and inverse nonnegativity of `-B_{i,i}`.
* `Papers.«arxiv-2410.14883».infectiousSystemMatrix`,
  `Papers.«arxiv-2410.14883».isRowDiagDominant_infectiousSystemMatrix`,
  `Papers.«arxiv-2410.14883».isUnit_infectiousSystemMatrix`,
  `Papers.«arxiv-2410.14883».not_isStrictlyRowDiagDominant_infectiousSystemMatrix_fin_two`:
  coupled infectious-level operator for `‖z‖ ≤ 1`, weak row diagonal dominance with strict
  dominance at `i = 1` (margin `γ`) and `a₃`-reachability, Taussky invertibility, and a concrete
  `N = 2` boundary witness at `z = 1`.

## Source correspondence

* `Eurocast24LH_DT.tex` (`arXiv:2410.14883v1`):
  - Section 3 (`\label{eq:genQ}`, Theorem `\label{Teor1}`, eqs. `(\ref{pri})`–`(\ref{pr3})`):
    level partition `S = ⋃_{i=0}^N S(i)` (`levelToState`), block-tridiagonal generator blocks
    `A_{i,j}` (`levelBlock`), and matrix-vector action formulas.
  - Section 3 (Theorem `\label{Tmo}`, eqs. `(\ref{mik})`–`(\ref{momat})`): repaired Schur
    complement recurrence `schurDiagBlock` and M-matrix invertibility.
  - Section 3 (eq. `(\ref{eqphi})` and surrounding discussion): coupled infectious-level system
    `infectiousSystemMatrix` for `|z| ≤ 1`, Taussky invertibility, and failure of strict row
    dominance on `i ≥ 2` at `|z| = 1`.
  - Appendix (`\label{eq:genQ1}`): sub-level partition `S(i) = ⋃_{s=0}^{N-i} l(i, s)`
    (`subLevelToLevel`) and sub-level blocks `B_{i,i-1}(s, s)`, `B_{i,i}(s, s-1)`,
    `B_{i,i}(s, s)`, `B_{i,i}(s, s+1)`, `B_{i,i+1}(s, s-1)`, `B_{i,i+1}(s, s)`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2410_14883

/-! ### 1. Level and Sub-Level Embeddings -/

/-- Canonical embedding of an infectious-level state `y : SVIRSLevel N i` into `SVIRSState N`. -/
def levelToState {N : ℕ} (i : Fin (N + 1)) (y : SVIRSLevel N i) : SVIRSState N :=
  (stateSigmaLevelEquiv N).symm ⟨i, y⟩

/-- Definitional expansion of `levelToState`. -/
theorem levelToState_def {N : ℕ} (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    levelToState i y = (stateSigmaLevelEquiv N).symm ⟨i, y⟩ := rfl

/-- Infectious compartment coordinate `i` of `levelToState i y`. -/
@[simp]
theorem levelToState_i {N : ℕ} (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    (levelToState i y).i = i.1 := rfl

/-- Susceptible compartment coordinate `s` of `levelToState i y`. -/
@[simp]
theorem levelToState_s {N : ℕ} (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    (levelToState i y).s = y.s := rfl

/-- Vaccine-protected compartment coordinate `v` of `levelToState i y`. -/
@[simp]
theorem levelToState_v {N : ℕ} (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    (levelToState i y).v = y.v := rfl

/-- Recovered compartment coordinate `r` of `levelToState i y`. -/
@[simp]
theorem levelToState_r {N : ℕ} (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    (levelToState i y).r = N - i.1 - y.s - y.v := by
  rw [SVIRSState.r_def, levelToState_i, levelToState_s, levelToState_v]; omega

/-- Injectivity of `levelToState i`. -/
theorem levelToState_injective {N : ℕ} (i : Fin (N + 1)) :
    Function.Injective (levelToState i) :=
  fun _ _ h ↦ SVIRSLevel.ext (congrArg SVIRSState.s h) (congrArg SVIRSState.v h)

/-- Equality characterization for `levelToState i`. -/
@[simp]
theorem levelToState_inj {N : ℕ} (i : Fin (N + 1)) {y z : SVIRSLevel N i} :
    levelToState i y = levelToState i z ↔ y = z :=
  (levelToState_injective i).eq_iff

/-- States embedded from distinct infectious levels `i ≠ j` are distinct. -/
theorem levelToState_ne_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j)
    (y : SVIRSLevel N i) (z : SVIRSLevel N j) :
    levelToState i y ≠ levelToState j z :=
  fun h ↦ hij (Fin.ext (congrArg SVIRSState.i h))

/-- Canonical embedding of a sub-level element `v : SVIRSSubLevel N i s` into `SVIRSLevel N i`. -/
def subLevelToLevel {N : ℕ} (i : Fin (N + 1)) (s : Fin (N - i.1 + 1))
    (v : SVIRSSubLevel N i s) : SVIRSLevel N i :=
  (levelSigmaSubLevelEquiv N i).symm ⟨s, v⟩

/-- Definitional expansion of `subLevelToLevel`. -/
theorem subLevelToLevel_def {N : ℕ} (i : Fin (N + 1)) (s : Fin (N - i.1 + 1))
    (v : SVIRSSubLevel N i s) :
    subLevelToLevel i s v = (levelSigmaSubLevelEquiv N i).symm ⟨s, v⟩ := rfl

/-- Susceptible coordinate `s` of `subLevelToLevel i s v`. -/
@[simp]
theorem subLevelToLevel_s {N : ℕ} (i : Fin (N + 1)) (s : Fin (N - i.1 + 1))
    (v : SVIRSSubLevel N i s) :
    (subLevelToLevel i s v).s = s.1 := rfl

/-- Vaccine-protected coordinate `v` of `subLevelToLevel i s v`. -/
@[simp]
theorem subLevelToLevel_v {N : ℕ} (i : Fin (N + 1)) (s : Fin (N - i.1 + 1))
    (v : SVIRSSubLevel N i s) :
    (subLevelToLevel i s v).v = v.1 := rfl

/-- Injectivity of `subLevelToLevel i s`. -/
theorem subLevelToLevel_injective {N : ℕ} (i : Fin (N + 1)) (s : Fin (N - i.1 + 1)) :
    Function.Injective (subLevelToLevel i s) :=
  fun _ _ h ↦ Fin.ext (congrArg SVIRSLevel.v h)

/-- Equality characterization for `subLevelToLevel i s`. -/
@[simp]
theorem subLevelToLevel_inj {N : ℕ} (i : Fin (N + 1)) (s : Fin (N - i.1 + 1))
    {v₁ v₂ : SVIRSSubLevel N i s} :
    subLevelToLevel i s v₁ = subLevelToLevel i s v₂ ↔ v₁ = v₂ :=
  (subLevelToLevel_injective i s).eq_iff

/-- Elements embedded from distinct sub-levels `s ≠ s'` within level `i` are distinct. -/
theorem subLevelToLevel_ne_of_ne {N : ℕ} (i : Fin (N + 1)) {s s' : Fin (N - i.1 + 1)}
    (hss' : s ≠ s') (v : SVIRSSubLevel N i s) (v' : SVIRSSubLevel N i s') :
    subLevelToLevel i s v ≠ subLevelToLevel i s' v' :=
  fun h ↦ hss' (Fin.ext (congrArg SVIRSLevel.s h))

/-! ### 2. Level Block Matrices, Block-Tridiagonality, and Appendix Sub-Level Blocks -/

/-- Transition-rate matrix block `A_{i,j}` of `svirsGenerator N rates` from infectious level `i` to
infectious level `j`. -/
noncomputable def levelBlock (N : ℕ) (rates : SVIRSRates) (i j : Fin (N + 1)) :
    Matrix (SVIRSLevel N i) (SVIRSLevel N j) ℝ :=
  Matrix.of fun y z ↦ svirsRate rates (levelToState i y) (levelToState j z)

/-- Definitional expansion of `levelBlock`. -/
theorem levelBlock_def (N : ℕ) (rates : SVIRSRates) (i j : Fin (N + 1)) :
    levelBlock N rates i j =
      Matrix.of fun y z ↦ svirsRate rates (levelToState i y) (levelToState j z) := rfl

/-- Entrywise evaluation of `levelBlock`. -/
@[simp, grind =]
theorem levelBlock_apply (N : ℕ) (rates : SVIRSRates) (i j : Fin (N + 1))
    (y : SVIRSLevel N i) (z : SVIRSLevel N j) :
    levelBlock N rates i j y z = svirsRate rates (levelToState i y) (levelToState j z) := rfl

/-- Upper block-tridiagonal vanishing: `levelBlock N rates i j = 0` whenever `i + 1 < j`. -/
theorem levelBlock_eq_zero_of_succ_lt {N : ℕ} (rates : SVIRSRates) {i j : Fin (N + 1)}
    (h : i.1 + 1 < j.1) : levelBlock N rates i j = 0 := by
  ext y z; exact svirsRate_eq_zero_of_succ_lt_i rates h

/-- Lower block-tridiagonal vanishing: `levelBlock N rates i j = 0` whenever `j + 1 < i`. -/
theorem levelBlock_eq_zero_of_lt_succ {N : ℕ} (rates : SVIRSRates) {i j : Fin (N + 1)}
    (h : j.1 + 1 < i.1) : levelBlock N rates i j = 0 := by
  ext y z; exact svirsRate_eq_zero_of_i_lt_succ rates h

/-- Disease-free level `0` has zero transition block to any nonzero infectious level `j ≠ 0`. -/
theorem levelBlock_zero_eq_zero_of_ne {N : ℕ} (rates : SVIRSRates) {j : Fin (N + 1)}
    (hj : j.1 ≠ 0) : levelBlock N rates ⟨0, Nat.zero_lt_succ N⟩ j = 0 := by
  ext y z; exact svirsRate_eq_zero_of_i_eq_zero rates rfl hj

/-- The top infectious level `i = N` has at most one state `(0, 0)`. -/
instance (N : ℕ) : Subsingleton (SVIRSLevel N ⟨N, Nat.lt_succ_self N⟩) where
  allEq x y := by
    have hx := x.sum_le; have hy := y.sum_le
    dsimp only at hx hy; ext <;> omega

/-- Every element of the top infectious level `i = N` equals `⟨0, 0, _⟩`. -/
theorem svirsLevel_top_eq_zero {N : ℕ} (y : SVIRSLevel N ⟨N, Nat.lt_succ_self N⟩) :
    y = ⟨0, 0, by omega⟩ :=
  Subsingleton.elim y _

/-- At the top infectious level `i = N`, the diagonal block `A_{N,N}` is the `1 × 1` matrix with
sole entry `-γ * N`. -/
theorem levelBlock_N_N_eq (N : ℕ) (rates : SVIRSRates)
    (x y : SVIRSLevel N ⟨N, Nat.lt_succ_self N⟩) :
    levelBlock N rates ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩ x y =
      -rates.γ * (N : ℝ) := by
  obtain rfl : x = y := Subsingleton.elim x y
  have hx0 : x = ⟨0, 0, by omega⟩ := svirsLevel_top_eq_zero x
  subst hx0
  rw [levelBlock_apply, svirsRate_diag, sojournRate_def]
  simp [SVIRSState.r_def]

/-- Lower-diagonal sub-level block `B_{i,i-1}(s, s) = (γ i I_{N-i-s+1} | 0_{N-i-s+1})` from
sub-level `(i, s)` to `(i - 1, s)` for `0 < i`. -/
noncomputable def subLevelBlockLower (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : 0 < i.1) (s : Fin (N - i.1 + 1)) :
    Matrix (SVIRSSubLevel N i s)
      (SVIRSSubLevel N ⟨i.1 - 1, by omega⟩ ⟨s.1, by have := s.2; dsimp only; omega⟩) ℝ :=
  Matrix.of fun v v' ↦ if v.1 = v'.1 then rates.γ * i.1 else 0

/-- Definitional expansion of `subLevelBlockLower`. -/
theorem subLevelBlockLower_def (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : 0 < i.1) (s : Fin (N - i.1 + 1)) : subLevelBlockLower N rates i hi s =
    Matrix.of fun v v' ↦ if v.1 = v'.1 then rates.γ * i.1 else 0 := rfl

/-- Entrywise evaluation of `subLevelBlockLower`. -/
@[simp, grind =]
theorem subLevelBlockLower_apply (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : 0 < i.1) (s : Fin (N - i.1 + 1)) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N ⟨i.1 - 1, by omega⟩ ⟨s.1, by have := s.2; dsimp only; omega⟩) :
    subLevelBlockLower N rates i hi s v v' = if v.1 = v'.1 then rates.γ * i.1 else 0 := rfl

/-- Sub-diagonal intra-level block `B_{i,i}(s, s-1) = (0_{N-i-s+1} | ρ s I_{N-i-s+1})` from
sub-level `(i, s)` to `(i, s - 1)` for `0 < s`. -/
noncomputable def subLevelBlockDiagSub (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) :
    Matrix (SVIRSSubLevel N i s) (SVIRSSubLevel N i ⟨s.1 - 1, by omega⟩) ℝ :=
  Matrix.of fun v v' ↦ if v'.1 = v.1 + 1 then rates.ρ * s.1 else 0

/-- Definitional expansion of `subLevelBlockDiagSub`. -/
theorem subLevelBlockDiagSub_def (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) : subLevelBlockDiagSub N rates i s hs =
    Matrix.of fun v v' ↦ if v'.1 = v.1 + 1 then rates.ρ * s.1 else 0 := rfl

/-- Entrywise evaluation of `subLevelBlockDiagSub`. -/
@[simp, grind =]
theorem subLevelBlockDiagSub_apply (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N i ⟨s.1 - 1, by omega⟩) :
    subLevelBlockDiagSub N rates i s hs v v' = if v'.1 = v.1 + 1 then rates.ρ * s.1 else 0 := rfl

/-- Diagonal intra-level block `B_{i,i}(s, s) = \mathrm{diag}(-q_{(i,s,v)})` on sub-level
`(i, s)`. -/
noncomputable def subLevelBlockDiag (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) : Matrix (SVIRSSubLevel N i s) (SVIRSSubLevel N i s) ℝ :=
  Matrix.of fun v v' ↦
    if v = v' then -sojournRate rates (levelToState i (subLevelToLevel i s v)) else 0

/-- Definitional expansion of `subLevelBlockDiag`. -/
theorem subLevelBlockDiag_def (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) : subLevelBlockDiag N rates i s = Matrix.of fun v v' ↦
    if v = v' then -sojournRate rates (levelToState i (subLevelToLevel i s v)) else 0 := rfl

/-- Entrywise evaluation of `subLevelBlockDiag`. -/
@[simp, grind =]
theorem subLevelBlockDiag_apply (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (v v' : SVIRSSubLevel N i s) : subLevelBlockDiag N rates i s v v' =
    if v = v' then -sojournRate rates (levelToState i (subLevelToLevel i s v)) else 0 := rfl

/-- Super-diagonal intra-level block `B_{i,i}(s, s+1)` from sub-level `(i, s)` to `(i, s + 1)`
for `s < N - i`, encoding recovery-waning (`ε r`) on the main diagonal and vaccine-waning
(`θ v`) on the first sub-diagonal. -/
noncomputable def subLevelBlockDiagAdd (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) :
    Matrix (SVIRSSubLevel N i s) (SVIRSSubLevel N i ⟨s.1 + 1, by omega⟩) ℝ :=
  Matrix.of fun v v' ↦
    if v'.1 = v.1 then rates.ε * ((N - i.1 - s.1 - v.1 : ℕ) : ℝ)
    else if v.1 = v'.1 + 1 then rates.θ * v.1 else 0

/-- Definitional expansion of `subLevelBlockDiagAdd`. -/
theorem subLevelBlockDiagAdd_def (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) : subLevelBlockDiagAdd N rates i s hs =
    Matrix.of fun v v' ↦ if v'.1 = v.1 then rates.ε * ((N - i.1 - s.1 - v.1 : ℕ) : ℝ)
      else if v.1 = v'.1 + 1 then rates.θ * v.1 else 0 := rfl

/-- Entrywise evaluation of `subLevelBlockDiagAdd`. -/
@[simp, grind =]
theorem subLevelBlockDiagAdd_apply (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N i ⟨s.1 + 1, by omega⟩) : subLevelBlockDiagAdd N rates i s hs v v' =
    if v'.1 = v.1 then rates.ε * ((N - i.1 - s.1 - v.1 : ℕ) : ℝ)
    else if v.1 = v'.1 + 1 then rates.θ * v.1 else 0 := rfl

/-- Sub-diagonal upper-level block `B_{i,i+1}(s, s-1) = β i s I_{N-i-s+1}` from sub-level
`(i, s)` to `(i + 1, s - 1)` for `i < N` and `0 < s`. -/
noncomputable def subLevelBlockUpperSub (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) :
    Matrix (SVIRSSubLevel N i s)
      (SVIRSSubLevel N ⟨i.1 + 1, by omega⟩ ⟨s.1 - 1, by have := s.2; dsimp only; omega⟩) ℝ :=
  Matrix.of fun v v' ↦ if v.1 = v'.1 then rates.β * i.1 * s.1 else 0

/-- Definitional expansion of `subLevelBlockUpperSub`. -/
theorem subLevelBlockUpperSub_def (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) :
    subLevelBlockUpperSub N rates i hi s hs =
      Matrix.of fun v v' ↦ if v.1 = v'.1 then rates.β * i.1 * s.1 else 0 := rfl

/-- Entrywise evaluation of `subLevelBlockUpperSub`. -/
@[simp, grind =]
theorem subLevelBlockUpperSub_apply (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N ⟨i.1 + 1, by omega⟩ ⟨s.1 - 1, by have := s.2; dsimp only; omega⟩) :
    subLevelBlockUpperSub N rates i hi s hs v v' =
      if v.1 = v'.1 then rates.β * i.1 * s.1 else 0 := rfl

/-- Same-susceptible upper-level block `B_{i,i+1}(s, s)` from sub-level `(i, s)` to `(i + 1, s)`
for `i < N` and `s < N - i`, encoding breakthrough infection `h β i v`. -/
noncomputable def subLevelBlockUpperSame (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) :
    Matrix (SVIRSSubLevel N i s)
      (SVIRSSubLevel N ⟨i.1 + 1, by omega⟩ ⟨s.1, by dsimp only; omega⟩) ℝ :=
  Matrix.of fun v v' ↦ if v.1 = v'.1 + 1 then rates.h * rates.β * i.1 * v.1 else 0

/-- Definitional expansion of `subLevelBlockUpperSame`. -/
theorem subLevelBlockUpperSame_def (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) :
    subLevelBlockUpperSame N rates i hi s hs =
      Matrix.of fun v v' ↦ if v.1 = v'.1 + 1 then rates.h * rates.β * i.1 * v.1 else 0 := rfl

/-- Entrywise evaluation of `subLevelBlockUpperSame`. -/
@[simp, grind =]
theorem subLevelBlockUpperSame_apply (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N ⟨i.1 + 1, by omega⟩ ⟨s.1, by dsimp only; omega⟩) :
    subLevelBlockUpperSame N rates i hi s hs v v' =
      if v.1 = v'.1 + 1 then rates.h * rates.β * i.1 * v.1 else 0 := rfl

private lemma eventTarget_subLevel_bounds {N : ℕ} {e : SVIRSEvent}
    {i j : Fin (N + 1)} {s : Fin (N - i.1 + 1)} {s' : Fin (N - j.1 + 1)}
    {v : SVIRSSubLevel N i s} {v' : SVIRSSubLevel N j s'}
    (he : eventTarget e (levelToState i (subLevelToLevel i s v)) =
      some (levelToState j (subLevelToLevel j s' v'))) :
    (j.1 = i.1 + 1 ∧ s'.1 + 1 = s.1 ∧ v'.1 = v.1) ∨
      (j.1 = i.1 + 1 ∧ s'.1 = s.1 ∧ v'.1 + 1 = v.1) ∨
      (j.1 + 1 = i.1 ∧ s'.1 = s.1 ∧ v'.1 = v.1) ∨
      (j.1 = i.1 ∧ s'.1 + 1 = s.1 ∧ v'.1 = v.1 + 1) ∨
      (j.1 = i.1 ∧ s'.1 = s.1 + 1 ∧ v'.1 + 1 = v.1) ∨
      (j.1 = i.1 ∧ s'.1 = s.1 + 1 ∧ v'.1 = v.1) := by
  cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
    eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff, eventTarget_a5_eq_some_iff,
    eventTarget_a6_eq_some_iff, levelToState_i, levelToState_s, levelToState_v,
    subLevelToLevel_s, subLevelToLevel_v] at he <;> omega

/-- Sub-level matching on `A_{i,i-1}`: `(i, s, v) → (i - 1, s, v')` equals
`subLevelBlockLower`. -/
theorem levelBlock_subLevelToLevel_lower (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : 0 < i.1) (s : Fin (N - i.1 + 1)) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N ⟨i.1 - 1, by omega⟩ ⟨s.1, by have := s.2; dsimp only; omega⟩) :
    levelBlock N rates i ⟨i.1 - 1, by omega⟩ (subLevelToLevel i s v)
      (subLevelToLevel ⟨i.1 - 1, by omega⟩ ⟨s.1, by have := s.2; dsimp only; omega⟩ v') =
      subLevelBlockLower N rates i hi s v v' := by
  rw [levelBlock_apply, subLevelBlockLower_apply]
  split_ifs with hvv'
  · exact svirsRate_a3 rates (by simp; omega) (by simp) (by simp [hvv'])
  · refine svirsRate_eq_zero_of_forall_eventTarget_ne rates
      (levelToState_ne_of_ne (Fin.ne_of_val_ne (by simp; omega)) _ _) fun _ he ↦ ?_
    have hb := eventTarget_subLevel_bounds he; dsimp only at hb; omega

/-- Sub-level matching on `A_{i,i}` lower sub-diagonal: `(i, s, v) → (i, s - 1, v')` equals
`subLevelBlockDiagSub`. -/
theorem levelBlock_subLevelToLevel_diagSub (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N i ⟨s.1 - 1, by omega⟩) : levelBlock N rates i i (subLevelToLevel i s v)
      (subLevelToLevel i ⟨s.1 - 1, by omega⟩ v') = subLevelBlockDiagSub N rates i s hs v v' := by
  rw [levelBlock_apply, subLevelBlockDiagSub_apply]
  split_ifs with hvv'
  · exact svirsRate_a4 rates (by simp) (by simp; omega) (by simp [hvv'])
  · refine svirsRate_eq_zero_of_forall_eventTarget_ne rates
      (fun h ↦ by have := congrArg SVIRSState.s h; simp at this; omega) fun _ he ↦ ?_
    have hb := eventTarget_subLevel_bounds he; dsimp only at hb; omega

/-- Sub-level matching on `A_{i,i}` diagonal: `(i, s, v) → (i, s, v')` equals
`subLevelBlockDiag`. -/
theorem levelBlock_subLevelToLevel_diag (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (v v' : SVIRSSubLevel N i s) :
    levelBlock N rates i i (subLevelToLevel i s v) (subLevelToLevel i s v') =
      subLevelBlockDiag N rates i s v v' := by
  rw [levelBlock_apply, subLevelBlockDiag_apply]
  split_ifs with hvv'
  · subst hvv'; exact svirsRate_diag rates _
  · refine svirsRate_eq_zero_of_forall_eventTarget_ne rates
      (fun h ↦ hvv' (subLevelToLevel_injective i s ((levelToState_injective i) h))) fun _ he ↦ ?_
    have hb := eventTarget_subLevel_bounds he; omega

/-- Sub-level matching on `A_{i,i}` upper sub-diagonal: `(i, s, v) → (i, s + 1, v')` equals
`subLevelBlockDiagAdd`. -/
theorem levelBlock_subLevelToLevel_diagAdd (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N i ⟨s.1 + 1, by omega⟩) : levelBlock N rates i i (subLevelToLevel i s v)
      (subLevelToLevel i ⟨s.1 + 1, by omega⟩ v') = subLevelBlockDiagAdd N rates i s hs v v' := by
  rw [levelBlock_apply, subLevelBlockDiagAdd_apply]
  split_ifs with h1 h2
  · rw [svirsRate_a6 rates (by simp) (by simp) (by simp [h1]), levelToState_r]; simp
  · exact svirsRate_a5 rates (by simp) (by simp) (by simp [h2])
  · refine svirsRate_eq_zero_of_forall_eventTarget_ne rates
      (fun h ↦ by have := congrArg SVIRSState.s h; simp at this) fun _ he ↦ ?_
    have hb := eventTarget_subLevel_bounds he; dsimp only at hb; omega

/-- Sub-level matching on `A_{i,i+1}` sub-diagonal: `(i, s, v) → (i + 1, s - 1, v')` equals
`subLevelBlockUpperSub`. -/
theorem levelBlock_subLevelToLevel_upperSub (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : 0 < s.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N ⟨i.1 + 1, by omega⟩ ⟨s.1 - 1, by have := s.2; dsimp only; omega⟩) :
    levelBlock N rates i ⟨i.1 + 1, by omega⟩ (subLevelToLevel i s v)
      (subLevelToLevel ⟨i.1 + 1, by omega⟩ ⟨s.1 - 1, by have := s.2; dsimp only; omega⟩ v') =
      subLevelBlockUpperSub N rates i hi s hs v v' := by
  rw [levelBlock_apply, subLevelBlockUpperSub_apply]
  split_ifs with hvv'
  · exact svirsRate_a1 rates (by simp) (by simp; omega) (by simp [hvv'])
  · refine svirsRate_eq_zero_of_forall_eventTarget_ne rates
      (levelToState_ne_of_ne (Fin.ne_of_val_ne (by simp)) _ _) fun _ he ↦ ?_
    have hb := eventTarget_subLevel_bounds he; dsimp only at hb; omega

/-- Sub-level matching on `A_{i,i+1}` same-susceptible block: `(i, s, v) → (i + 1, s, v')` equals
`subLevelBlockUpperSame`. -/
theorem levelBlock_subLevelToLevel_upperSame (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (s : Fin (N - i.1 + 1)) (hs : s.1 < N - i.1) (v : SVIRSSubLevel N i s)
    (v' : SVIRSSubLevel N ⟨i.1 + 1, by omega⟩ ⟨s.1, by dsimp only; omega⟩) :
    levelBlock N rates i ⟨i.1 + 1, by omega⟩ (subLevelToLevel i s v)
      (subLevelToLevel ⟨i.1 + 1, by omega⟩ ⟨s.1, by dsimp only; omega⟩ v') =
      subLevelBlockUpperSame N rates i hi s hs v v' := by
  rw [levelBlock_apply, subLevelBlockUpperSame_apply]
  split_ifs with hvv'
  · exact svirsRate_a2 rates (by simp) (by simp) (by simp [hvv'])
  · refine svirsRate_eq_zero_of_forall_eventTarget_ne rates
      (levelToState_ne_of_ne (Fin.ne_of_val_ne (by simp)) _ _) fun _ he ↦ ?_
    have hb := eventTarget_subLevel_bounds he; dsimp only at hb; omega

/-- Off-diagonal sub-level vanishing on `A_{i,i-1}` whenever `s' ≠ s`. -/
theorem levelBlock_subLevelToLevel_lower_eq_zero_of_ne {N : ℕ} (rates : SVIRSRates)
    {i j : Fin (N + 1)} (hij : j.1 + 1 = i.1) {s : Fin (N - i.1 + 1)} {s' : Fin (N - j.1 + 1)}
    (hss' : s'.1 ≠ s.1) (v : SVIRSSubLevel N i s) (v' : SVIRSSubLevel N j s') :
    levelBlock N rates i j (subLevelToLevel i s v) (subLevelToLevel j s' v') = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates
    (levelToState_ne_of_ne (Fin.ne_of_val_ne (by omega)) _ _)
    fun _ he ↦ by have := eventTarget_subLevel_bounds he; omega

/-- Off-diagonal sub-level vanishing on `A_{i,i}` whenever `s + 1 < s'`. -/
theorem levelBlock_subLevelToLevel_diag_eq_zero_of_succ_lt {N : ℕ} (rates : SVIRSRates)
    (i : Fin (N + 1)) {s s' : Fin (N - i.1 + 1)} (hss' : s.1 + 1 < s'.1)
    (v : SVIRSSubLevel N i s) (v' : SVIRSSubLevel N i s') :
    levelBlock N rates i i (subLevelToLevel i s v) (subLevelToLevel i s' v') = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates
    (fun h ↦ by have := congrArg SVIRSState.s h; simp at this; omega)
    fun _ he ↦ by have := eventTarget_subLevel_bounds he; omega

/-- Off-diagonal sub-level vanishing on `A_{i,i}` whenever `s' + 1 < s`. -/
theorem levelBlock_subLevelToLevel_diag_eq_zero_of_lt_succ {N : ℕ} (rates : SVIRSRates)
    (i : Fin (N + 1)) {s s' : Fin (N - i.1 + 1)} (hss' : s'.1 + 1 < s.1)
    (v : SVIRSSubLevel N i s) (v' : SVIRSSubLevel N i s') :
    levelBlock N rates i i (subLevelToLevel i s v) (subLevelToLevel i s' v') = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates
    (fun h ↦ by have := congrArg SVIRSState.s h; simp at this; omega)
    fun _ he ↦ by have := eventTarget_subLevel_bounds he; omega

/-- Off-diagonal sub-level vanishing on `A_{i,i+1}` whenever `s < s'`. -/
theorem levelBlock_subLevelToLevel_upper_eq_zero_of_lt {N : ℕ} (rates : SVIRSRates)
    {i j : Fin (N + 1)} (hij : j.1 = i.1 + 1) {s : Fin (N - i.1 + 1)} {s' : Fin (N - j.1 + 1)}
    (hss' : s.1 < s'.1) (v : SVIRSSubLevel N i s) (v' : SVIRSSubLevel N j s') :
    levelBlock N rates i j (subLevelToLevel i s v) (subLevelToLevel j s' v') = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates
    (levelToState_ne_of_ne (Fin.ne_of_val_ne (by omega)) _ _)
    fun _ he ↦ by have := eventTarget_subLevel_bounds he; omega

/-- Off-diagonal sub-level vanishing on `A_{i,i+1}` whenever `s' + 1 < s`. -/
theorem levelBlock_subLevelToLevel_upper_eq_zero_of_lt_pred {N : ℕ} (rates : SVIRSRates)
    {i j : Fin (N + 1)} (hij : j.1 = i.1 + 1) {s : Fin (N - i.1 + 1)} {s' : Fin (N - j.1 + 1)}
    (hss' : s'.1 + 1 < s.1) (v : SVIRSSubLevel N i s) (v' : SVIRSSubLevel N j s') :
    levelBlock N rates i j (subLevelToLevel i s v) (subLevelToLevel j s' v') = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates
    (levelToState_ne_of_ne (Fin.ne_of_val_ne (by omega)) _ _)
    fun _ he ↦ by have := eventTarget_subLevel_bounds he; omega

/-! ### 3. Explicit Matrix-Vector Action of Level Blocks -/

private lemma sum_levelBlock_event_term {N : ℕ} (rates : SVIRSRates)
    (j : Fin (N + 1)) (x : SVIRSState N) (w : SVIRSLevel N j → ℝ) (e : SVIRSEvent) :
    (∑ z : SVIRSLevel N j,
      if eventTarget e x = some (levelToState j z) then eventRate rates e x * w z else 0) =
      match eventTarget e x with
      | none => 0
      | some x' => if hx' : x'.i = j.1 then
          eventRate rates e x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0 := by
  cases h : eventTarget e x with
  | none => simp
  | some x' =>
    dsimp only; split_ifs with hx'
    · let z₀ : SVIRSLevel N j := ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩
      have hz₀ : levelToState j z₀ = x' := SVIRSState.ext hx'.symm rfl rfl
      refine (Finset.sum_eq_single z₀ (fun z _ hzne ↦ ?_) (by simp)).trans ?_
      · have hne : some x' ≠ some (levelToState j z) := fun hsome ↦ hzne <|
          (levelToState_injective j) ((Option.some.inj hsome).symm.trans hz₀.symm)
        simp [hne]
      · simp only [hz₀, ↓reduceIte]; rfl
    · refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hne : some x' ≠ some (levelToState j z) := fun hsome ↦ hx' <|
        (congrArg SVIRSState.i (Option.some.inj hsome)).trans (levelToState_i j z)
      simp [hne]

private lemma levelBlock_mulVec_apply_general {N : ℕ} (rates : SVIRSRates)
    (i j : Fin (N + 1)) (w : SVIRSLevel N j → ℝ) (y : SVIRSLevel N i) :
    (levelBlock N rates i j *ᵥ w) y =
      (if hij : i = j then -sojournRate rates (levelToState i y) * w (hij ▸ y) else 0) +
        (if h : 0 < y.s ∧ i.1 + 1 = j.1 then
          (rates.β * i.1 * y.s) * w ⟨y.s - 1, y.v, by have := h.1; have := y.sum_le; omega⟩
        else 0) +
        (if h : 0 < y.v ∧ i.1 + 1 = j.1 then (rates.h * rates.β * i.1 * y.v) *
          w ⟨y.s, y.v - 1, by have := h.1; have := y.sum_le; omega⟩ else 0) +
        (if h : 0 < i.1 ∧ i.1 - 1 = j.1 then
          (rates.γ * i.1) * w ⟨y.s, y.v, by have := h.1; have := y.sum_le; omega⟩ else 0) +
        (if h : 0 < y.s ∧ i = j then
          (rates.ρ * y.s) * w ⟨y.s - 1, y.v + 1, by have := h.1; have := y.sum_le; omega⟩
        else 0) +
        (if h : 0 < y.v ∧ i = j then
          (rates.θ * y.v) * w ⟨y.s + 1, y.v - 1, by have := h.1; have := y.sum_le; omega⟩
        else 0) +
        (if h : y.s + y.v < N - i.1 ∧ i = j then
          (rates.ε * (levelToState i y).r) * w ⟨y.s + 1, y.v, by have := h.1; omega⟩ else 0) := by
  let x := levelToState i y
  have hsplit : ∀ z : SVIRSLevel N j, levelBlock N rates i j y z * w z =
      (if levelToState j z = x then -sojournRate rates x * w z else 0) +
        ∑ e : SVIRSEvent,
          if eventTarget e x = some (levelToState j z) then eventRate rates e x * w z else 0 := by
    intro z; rw [levelBlock_apply]
    by_cases hzx : levelToState j z = x
    · simp only [hzx, ↓reduceIte]; rw [svirsRate_diag]
      have hzero : (∑ e : SVIRSEvent,
          if eventTarget e x = some x then eventRate rates e x * w z else 0) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          have hne : eventTarget e x ≠ some x := fun h ↦ ne_of_eventTarget_eq_some h rfl
          simp [hne]
      rw [hzero, add_zero]
    · simp only [hzx, ↓reduceIte, zero_add]
      rw [svirsRate_of_ne rates (Ne.symm hzx), Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  simp_rw [Matrix.mulVec, dotProduct, hsplit, Finset.sum_add_distrib]
  have hdiag_sum : (∑ z : SVIRSLevel N j,
      if levelToState j z = x then -sojournRate rates x * w z else 0) =
      if hij : i = j then -sojournRate rates x * w (hij ▸ y) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte]
      refine (Finset.sum_eq_single y (fun z _ hzy ↦ ?_) (by simp)).trans (by simp [x])
      simp [x, hzy]
    · simp only [hij, ↓reduceDIte]
      exact Finset.sum_eq_zero fun z _ ↦ by simp [x, levelToState_ne_of_ne (Ne.symm hij) z y]
  rw [hdiag_sum, Finset.sum_comm]; simp_rw [sum_levelBlock_event_term]; rw [sum_svirsEvent]
  have ha1 : (match eventTarget .a1 x with
      | none => (0 : ℝ) | some x' => if hx' : x'.i = j.1 then
          eventRate rates .a1 x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0) =
      if h : 0 < y.s ∧ i.1 + 1 = j.1 then (rates.β * i.1 * y.s) *
        w ⟨y.s - 1, y.v, by have := h.1; have := y.sum_le; omega⟩ else 0 := by
    by_cases hs : 0 < y.s <;> by_cases hij : i.1 + 1 = j.1 <;>
      simp [x, eventTarget_a1, hs, hij]
  have ha2 : (match eventTarget .a2 x with
      | none => (0 : ℝ) | some x' => if hx' : x'.i = j.1 then
          eventRate rates .a2 x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0) =
      if h : 0 < y.v ∧ i.1 + 1 = j.1 then (rates.h * rates.β * i.1 * y.v) *
        w ⟨y.s, y.v - 1, by have := h.1; have := y.sum_le; omega⟩ else 0 := by
    by_cases hv : 0 < y.v <;> by_cases hij : i.1 + 1 = j.1 <;>
      simp [x, eventTarget_a2, hv, hij]
  have ha3 : (match eventTarget .a3 x with
      | none => (0 : ℝ) | some x' => if hx' : x'.i = j.1 then
          eventRate rates .a3 x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0) =
      if h : 0 < i.1 ∧ i.1 - 1 = j.1 then
        (rates.γ * i.1) * w ⟨y.s, y.v, by have := h.1; have := y.sum_le; omega⟩ else 0 := by
    by_cases hi : 0 < i.1 <;> by_cases hij : i.1 - 1 = j.1 <;>
      simp [x, eventTarget_a3, hi, hij]
  have ha4 : (match eventTarget .a4 x with
      | none => (0 : ℝ) | some x' => if hx' : x'.i = j.1 then
          eventRate rates .a4 x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0) =
      if h : 0 < y.s ∧ i = j then (rates.ρ * y.s) *
        w ⟨y.s - 1, y.v + 1, by have := h.1; have := y.sum_le; omega⟩ else 0 := by
    by_cases hs : 0 < y.s <;> by_cases hij : i = j
    · subst hij; simp [x, eventTarget_a4, hs]
    · simp [x, eventTarget_a4, hs, hij, Fin.val_ne_of_ne hij]
    · subst hij; simp [x, eventTarget_a4, hs]
    · simp [x, eventTarget_a4, hs, hij]
  have ha5 : (match eventTarget .a5 x with
      | none => (0 : ℝ) | some x' => if hx' : x'.i = j.1 then
          eventRate rates .a5 x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0) =
      if h : 0 < y.v ∧ i = j then (rates.θ * y.v) *
        w ⟨y.s + 1, y.v - 1, by have := h.1; have := y.sum_le; omega⟩ else 0 := by
    by_cases hv : 0 < y.v <;> by_cases hij : i = j
    · subst hij; simp [x, eventTarget_a5, hv]
    · simp [x, eventTarget_a5, hv, hij, Fin.val_ne_of_ne hij]
    · subst hij; simp [x, eventTarget_a5, hv]
    · simp [x, eventTarget_a5, hv, hij]
  have ha6 : (match eventTarget .a6 x with
      | none => (0 : ℝ) | some x' => if hx' : x'.i = j.1 then
          eventRate rates .a6 x * w ⟨x'.s, x'.v, by have := x'.sum_le; omega⟩ else 0) =
      if h : y.s + y.v < N - i.1 ∧ i = j then (rates.ε * (levelToState i y).r) *
        w ⟨y.s + 1, y.v, by have := h.1; omega⟩ else 0 := by
    have hiN := i.2
    by_cases hr : y.s + y.v < N - i.1 <;> by_cases hij : i = j
    · subst hij; have hr' : i.1 + y.s + y.v < N := by omega
      simp [x, eventTarget_a6, hr, hr', eventRate_a6]
    · have hr' : i.1 + y.s + y.v < N := by omega
      simp [x, eventTarget_a6, hr', hij, Fin.val_ne_of_ne hij]
    · subst hij; have hr' : ¬ (i.1 + y.s + y.v < N) := by omega
      simp [x, eventTarget_a6, hr, hr']
    · have hr' : ¬ (i.1 + y.s + y.v < N) := by omega
      simp [x, eventTarget_a6, hr', hij]
  rw [ha1, ha2, ha3, ha4, ha5, ha6]; ring

/-- Explicit coordinate action of the lower sub-diagonal block `A_{i,i-1}`:
`(A_{i,i-1} *ᵥ w) (s, v) = (γ * i) * w (s, v)` for `0 < i`. -/
theorem levelBlock_lower_mulVec_apply {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : 0 < i.1) (w : SVIRSLevel N ⟨i.1 - 1, by omega⟩ → ℝ) (y : SVIRSLevel N i) :
    (levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ w) y =
      (rates.γ * i.1) * w ⟨y.s, y.v, by have := y.sum_le; dsimp only; omega⟩ := by
  rw [levelBlock_mulVec_apply_general]
  have hne : i ≠ ⟨i.1 - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
  have hnot1 : ¬ (0 < y.s ∧ i.1 + 1 = (⟨i.1 - 1, by omega⟩ : Fin (N + 1)).1) := by simp; omega
  have hnot2 : ¬ (0 < y.v ∧ i.1 + 1 = (⟨i.1 - 1, by omega⟩ : Fin (N + 1)).1) := by simp; omega
  simp only [hne, ↓reduceDIte, hnot1, hnot2, and_false, eq_self, and_true, hi]
  ring

/-- Explicit coordinate action of the diagonal block `A_{i,i}` on a level vector `w`. -/
theorem levelBlock_diag_mulVec_apply {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1))
    (w : SVIRSLevel N i → ℝ) (y : SVIRSLevel N i) :
    (levelBlock N rates i i *ᵥ w) y =
      -sojournRate rates (levelToState i y) * w y +
        (if hs : 0 < y.s then
          (rates.ρ * y.s) * w ⟨y.s - 1, y.v + 1, by have := y.sum_le; omega⟩ else 0) +
        (if hv : 0 < y.v then
          (rates.θ * y.v) * w ⟨y.s + 1, y.v - 1, by have := y.sum_le; omega⟩ else 0) +
        (if hr : y.s + y.v < N - i.1 then
          (rates.ε * (levelToState i y).r) * w ⟨y.s + 1, y.v, by omega⟩ else 0) := by
  rw [levelBlock_mulVec_apply_general]
  have hnot1 : ¬ (0 < y.s ∧ i.1 + 1 = i.1) := by omega
  have hnot2 : ¬ (0 < y.v ∧ i.1 + 1 = i.1) := by omega
  have hnot3 : ¬ (0 < i.1 ∧ i.1 - 1 = i.1) := by omega
  simp only [↓reduceDIte, hnot1, hnot2, hnot3, and_true]
  ring

/-- Explicit coordinate action of the upper super-diagonal block `A_{i,i+1}`:
`(A_{i,i+1} *ᵥ w) (s, v) = β i s w (s - 1, v) + h β i v w (s, v - 1)` for `i < N`. -/
theorem levelBlock_upper_mulVec_apply {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (w : SVIRSLevel N ⟨i.1 + 1, by omega⟩ → ℝ) (y : SVIRSLevel N i) :
    (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ w) y =
      (if hs : 0 < y.s then (rates.β * i.1 * y.s) *
        w ⟨y.s - 1, y.v, by have := y.sum_le; dsimp only; omega⟩ else 0) +
        (if hv : 0 < y.v then (rates.h * rates.β * i.1 * y.v) *
          w ⟨y.s, y.v - 1, by have := y.sum_le; dsimp only; omega⟩ else 0) := by
  rw [levelBlock_mulVec_apply_general]
  have hne : i ≠ ⟨i.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hnot3 : ¬ (0 < i.1 ∧ i.1 - 1 = (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1) := by
    dsimp only; omega
  simp only [hne, ↓reduceDIte, hnot3, and_false, eq_self, and_true]
  ring

private lemma levelBlock_lower_mulVec_one {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : 0 < i.1) (y : SVIRSLevel N i) :
    (levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ fun _ ↦ (1 : ℝ)) y = rates.γ * i.1 := by
  rw [levelBlock_lower_mulVec_apply rates i hi, mul_one]

private lemma levelBlock_upper_mulVec_one {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1))
    (hi : i.1 < N) (y : SVIRSLevel N i) :
    (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ fun _ ↦ (1 : ℝ)) y =
      rates.β * i.1 * y.s + rates.h * rates.β * i.1 * y.v := by
  rw [levelBlock_upper_mulVec_apply rates i hi]
  split_ifs with hs hv
  · ring
  · have hyv : y.v = 0 := by omega
    rw [hyv]; simp
  · have hys : y.s = 0 := by omega
    rw [hys]; simp
  · have hys : y.s = 0 := by omega
    have hyv : y.v = 0 := by omega
    rw [hys, hyv]; simp

private lemma neg_levelBlock_diag_mulVec_one {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1))
    (y : SVIRSLevel N i) :
    ((-levelBlock N rates i i) *ᵥ fun _ ↦ (1 : ℝ)) y =
      rates.γ * i.1 + rates.β * i.1 * y.s + rates.h * rates.β * i.1 * y.v := by
  rw [Matrix.neg_mulVec, Pi.neg_apply, levelBlock_diag_mulVec_apply]
  have hs : (if hs : 0 < y.s then (rates.ρ * y.s) * (1 : ℝ) else 0) = rates.ρ * y.s := by
    split_ifs with h
    · exact mul_one _
    · have hy0 : y.s = 0 := by omega
      rw [hy0]; simp
  have hv : (if hv : 0 < y.v then (rates.θ * y.v) * (1 : ℝ) else 0) = rates.θ * y.v := by
    split_ifs with h
    · exact mul_one _
    · have hy0 : y.v = 0 := by omega
      rw [hy0]; simp
  have hr : (if hr : y.s + y.v < N - i.1 then
      (rates.ε * (levelToState i y).r) * (1 : ℝ) else 0) =
      rates.ε * (levelToState i y).r := by
    split_ifs with h
    · exact mul_one _
    · have hle := y.sum_le
      have hr0 : (levelToState i y).r = 0 := by rw [levelToState_r]; omega
      rw [hr0]; simp
  rw [hs, hv, hr, sojournRate_def]
  simp only [levelToState_i, levelToState_s, levelToState_v]; ring

/-! ### 4. Strict Diagonal Dominance, Invertibility, and M-Matrix Positivity of `-A_{i,i}` -/

/-- Every off-diagonal level block `A_{i,j}` (`i ≠ j`) is entrywise nonnegative. -/
theorem isEntrywiseNonneg_levelBlock_of_ne {N : ℕ} (rates : SVIRSRates) {i j : Fin (N + 1)}
    (hij : i ≠ j) : (levelBlock N rates i j).IsEntrywiseNonneg := by
  intro y z; rw [levelBlock_apply]
  exact svirsRate_nonneg_of_ne rates (levelToState_ne_of_ne hij y z)

private lemma mulVec_one_eq_diag_sub_offDiagRowSum_of_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hZ : ∀ a b, a ≠ b → M a b ≤ 0) (a : ι) :
    (M *ᵥ fun _ ↦ (1 : ℝ)) a = M a a - M.offDiagRowSum a := by
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun b ↦ M a b * 1) (Finset.mem_univ a),
    Matrix.offDiagRowSum_def, mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [mul_one, Real.norm_of_nonpos (hZ a b (Finset.mem_erase.mp hb).1.symm), neg_neg]

private lemma isStrictlyRowDiagDominant_and_inv_nonneg_of_zMatrix_of_pos_mulVec_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hZ : ∀ a b, a ≠ b → M a b ≤ 0) (hpos : ∀ a, 0 < (M *ᵥ fun _ ↦ (1 : ℝ)) a) :
    M.IsStrictlyRowDiagDominant ∧ IsUnit M ∧ M⁻¹.IsEntrywiseNonneg := by
  have hdiag : ∀ a, 0 ≤ M a a := fun a ↦ by
    have hrow := mulVec_one_eq_diag_sub_offDiagRowSum_of_nonpos hZ a
    linarith [M.offDiagRowSum_nonneg a, hpos a]
  have hdom : M.IsStrictlyRowDiagDominant := fun a ↦ by
    have hrow := mulVec_one_eq_diag_sub_offDiagRowSum_of_nonpos hZ a
    rw [Real.norm_of_nonneg (hdiag a)]; linarith [hpos a]
  have htfae := ((Matrix.isHMatrix_tfae M).out 1 4).mp hdom.isHMatrix
  rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix (Matrix.isZMatrix_iff.mpr hZ) hdiag] at htfae
  exact ⟨hdom, hdom.isUnit, htfae.2⟩

/-- Explicit row diagonal-dominance margin for `-A_{i,i}`:
`(-A_{i,i}).offDiagRowSum y + γ i ≤ (-A_{i,i}) y y`. -/
theorem offDiagRowSum_neg_levelBlock_add_le {N : ℕ} (rates : SVIRSRates)
    (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    (-levelBlock N rates i i).offDiagRowSum y + rates.γ * i.1 ≤
      (-levelBlock N rates i i) y y := by
  have hZ : ∀ a b : SVIRSLevel N i, a ≠ b → (-levelBlock N rates i i) a b ≤ 0 := fun a b hab ↦ by
    rw [Matrix.neg_apply, levelBlock_apply, neg_nonpos]
    exact svirsRate_nonneg_of_ne rates ((levelToState_injective i).ne hab)
  have hrow := mulVec_one_eq_diag_sub_offDiagRowSum_of_nonpos hZ y
  rw [neg_levelBlock_diag_mulVec_one] at hrow
  have h1 : 0 ≤ rates.β * i.1 * y.s :=
    mul_nonneg (mul_nonneg rates.β_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h2 : 0 ≤ rates.h * rates.β * i.1 * y.v :=
    mul_nonneg (mul_nonneg (mul_nonneg rates.h_nonneg rates.β_nonneg) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  linarith

/-- Strict row diagonal dominance of `-A_{i,i}` for every infectious level `i` with `0 < i`. -/
theorem isStrictlyRowDiagDominant_neg_levelBlock {N : ℕ} (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    (-levelBlock N rates i i).IsStrictlyRowDiagDominant := by
  intro y
  have hm := offDiagRowSum_neg_levelBlock_add_le rates i y
  have hpos : 0 < rates.γ * i.1 := mul_pos rates.γ_pos (Nat.cast_pos.mpr hi)
  have hdiag : 0 ≤ (-levelBlock N rates i i) y y := by
    linarith [(-levelBlock N rates i i).offDiagRowSum_nonneg y]
  rw [Real.norm_of_nonneg hdiag]; linarith

/-- Matrix unit invertibility of `-A_{i,i}` for every infectious level `i` with `0 < i`. -/
theorem isUnit_neg_levelBlock {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1)) (hi : 0 < i.1) :
    IsUnit (-levelBlock N rates i i) :=
  (isStrictlyRowDiagDominant_neg_levelBlock rates i hi).isUnit

/-- Matrix unit invertibility of `A_{i,i}` for every infectious level `i` with `0 < i`. -/
theorem isUnit_levelBlock {N : ℕ} (rates : SVIRSRates) (i : Fin (N + 1)) (hi : 0 < i.1) :
    IsUnit (levelBlock N rates i i) := by
  simpa using (isUnit_neg_levelBlock rates i hi).neg

/-- Entrywise nonnegativity of `(-A_{i,i})⁻¹` for every infectious level `i` with `0 < i`. -/
theorem isEntrywiseNonneg_inv_neg_levelBlock {N : ℕ} (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    (-(levelBlock N rates i i))⁻¹.IsEntrywiseNonneg := by
  have hZ : ∀ a b : SVIRSLevel N i, a ≠ b → (-levelBlock N rates i i) a b ≤ 0 := fun a b hab ↦ by
    rw [Matrix.neg_apply, levelBlock_apply, neg_nonpos]
    exact svirsRate_nonneg_of_ne rates ((levelToState_injective i).ne hab)
  refine (isStrictlyRowDiagDominant_and_inv_nonneg_of_zMatrix_of_pos_mulVec_one hZ fun a ↦ ?_).2.2
  rw [neg_levelBlock_diag_mulVec_one]
  have hγ : 0 < rates.γ * i.1 := mul_pos rates.γ_pos (Nat.cast_pos.mpr hi)
  have h1 : 0 ≤ rates.β * i.1 * a.s :=
    mul_nonneg (mul_nonneg rates.β_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h2 : 0 ≤ rates.h * rates.β * i.1 * a.v :=
    mul_nonneg (mul_nonneg (mul_nonneg rates.h_nonneg rates.β_nonneg) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  linarith

/-! ### 5. Repaired Schur Complement Blocks `B_{i,i}` and M-Matrix Invertibility -/

/-- Structural recursion helper for `schurDiagBlock`. -/
noncomputable def schurDiagBlockAux (N : ℕ) (rates : SVIRSRates) :
    ∀ k : ℕ, ∀ hk : k < N + 1,
      Matrix (SVIRSLevel N ⟨k, hk⟩) (SVIRSLevel N ⟨k, hk⟩) ℝ
  | 0, hk => levelBlock N rates ⟨0, hk⟩ ⟨0, hk⟩
  | 1, hk => levelBlock N rates ⟨1, hk⟩ ⟨1, hk⟩
  | k + 2, hk =>
      levelBlock N rates ⟨k + 2, hk⟩ ⟨k + 2, hk⟩ -
        levelBlock N rates ⟨k + 2, hk⟩ ⟨k + 1, Nat.lt_of_succ_lt hk⟩ *
          (schurDiagBlockAux N rates (k + 1) (Nat.lt_of_succ_lt hk))⁻¹ *
          levelBlock N rates ⟨k + 1, Nat.lt_of_succ_lt hk⟩ ⟨k + 2, hk⟩

/-- Repaired forward-elimination Schur complement block `B_{i,i}`: equals `A_{1,1}` for `i = 1`
and `A_{i,i} - A_{i,i-1} * B_{i-1,i-1}⁻¹ * A_{i-1,i}` for `i ≥ 2`. -/
noncomputable def schurDiagBlock (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1)) :
    Matrix (SVIRSLevel N i) (SVIRSLevel N i) ℝ :=
  schurDiagBlockAux N rates i.1 i.2

/-- Unfolding of `schurDiagBlock` at level `0`. -/
theorem schurDiagBlock_zero (N : ℕ) (rates : SVIRSRates) (hi : 0 < N + 1) :
    schurDiagBlock N rates ⟨0, hi⟩ = levelBlock N rates ⟨0, hi⟩ ⟨0, hi⟩ := rfl

/-- Unfolding of `schurDiagBlock` at level `1`: `B_{1,1} = A_{1,1}`. -/
@[simp]
theorem schurDiagBlock_one (N : ℕ) (rates : SVIRSRates) (hi : 1 < N + 1) :
    schurDiagBlock N rates ⟨1, hi⟩ = levelBlock N rates ⟨1, hi⟩ ⟨1, hi⟩ := rfl

/-- Unfolding of `schurDiagBlock` at level `k + 2`:
`B_{k+2,k+2} = A_{k+2,k+2} - A_{k+2,k+1} * B_{k+1,k+1}⁻¹ * A_{k+1,k+2}`. -/
@[simp]
theorem schurDiagBlock_add_two (N : ℕ) (rates : SVIRSRates) (k : ℕ) (hi : k + 2 < N + 1) :
    schurDiagBlock N rates ⟨k + 2, hi⟩ =
      levelBlock N rates ⟨k + 2, hi⟩ ⟨k + 2, hi⟩ -
        levelBlock N rates ⟨k + 2, hi⟩ ⟨k + 1, by omega⟩ *
          (schurDiagBlock N rates ⟨k + 1, by omega⟩)⁻¹ *
          levelBlock N rates ⟨k + 1, by omega⟩ ⟨k + 2, hi⟩ := rfl

/-- Unfolding of `schurDiagBlock` at successor level `k + 1` for `0 < k`. -/
theorem schurDiagBlock_succ (N : ℕ) (rates : SVIRSRates) (k : ℕ) (hk : 0 < k)
    (hi : k + 1 < N + 1) :
    schurDiagBlock N rates ⟨k + 1, hi⟩ =
      levelBlock N rates ⟨k + 1, hi⟩ ⟨k + 1, hi⟩ -
        levelBlock N rates ⟨k + 1, hi⟩ ⟨k, by omega⟩ *
          (schurDiagBlock N rates ⟨k, by omega⟩)⁻¹ *
          levelBlock N rates ⟨k, by omega⟩ ⟨k + 1, hi⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rfl

private lemma mulVec_le_mulVec_of_isEntrywiseNonneg {m n : Type*} [Fintype n]
    {P : Matrix m n ℝ} (hP : P.IsEntrywiseNonneg) {u v : n → ℝ} (huv : ∀ j, u j ≤ v j)
    (a : m) : (P *ᵥ u) a ≤ (P *ᵥ v) a :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hP a j)

private lemma inv_mulVec_one_ge_of_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hZ : ∀ a b, a ≠ b → M a b ≤ 0)
    (hunit : IsUnit M) (hinv : M⁻¹.IsEntrywiseNonneg)
    {U : ℝ} (hU_pos : 0 < U) (hdiag_le : ∀ a, M a a ≤ U) (a : ι) :
    U⁻¹ ≤ (M⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a := by
  have hrow_le : ∀ b, (M *ᵥ fun _ ↦ (1 : ℝ)) b ≤ U := fun b ↦ by
    rw [mulVec_one_eq_diag_sub_offDiagRowSum_of_nonpos hZ b]
    linarith [M.offDiagRowSum_nonneg b, hdiag_le b]
  have hmult := mulVec_le_mulVec_of_isEntrywiseNonneg hinv hrow_le a
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hlhs : (M⁻¹ *ᵥ (M *ᵥ fun _ ↦ (1 : ℝ))) a = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hrhs : (M⁻¹ *ᵥ fun _ ↦ U) a = U * (M⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hlhs, hrhs] at hmult
  exact (inv_le_iff_one_le_mul₀' hU_pos).mpr hmult

private lemma neg_schurDiagBlock_induction (N : ℕ) (rates : SVIRSRates) :
    let U : ℝ := 1 + ∑ x : SVIRSState N, sojournRate rates x
    ∀ k : ℕ, ∀ hk : k < N + 1, 0 < k →
      let i : Fin (N + 1) := ⟨k, hk⟩
      let M := -schurDiagBlock N rates i
      (∀ y z : SVIRSLevel N i, y ≠ z → M y z ≤ 0) ∧
        (∀ y : SVIRSLevel N i, M y y ≤ U) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ y : SVIRSLevel N i,
          rates.β * i.1 * y.s + rates.h * rates.β * i.1 * y.v + c ≤ (M *ᵥ fun _ ↦ 1) y := by
  intro U k
  have hsum : 0 ≤ ∑ x : SVIRSState N, sojournRate rates x :=
    Finset.sum_nonneg fun x _ ↦ sojournRate_nonneg rates x
  have hU_pos : 0 < U := by linarith
  have hsoj_le : ∀ x : SVIRSState N, sojournRate rates x ≤ U := fun x ↦ by
    linarith [Finset.single_le_sum (fun x' _ ↦ sojournRate_nonneg rates x') (Finset.mem_univ x)]
  induction k with
  | zero => intro _ hk0; omega
  | succ k ih =>
    rcases k with _ | m
    · intro hk _
      refine ⟨fun y z hyz ↦ ?_, fun y ↦ ?_, ⟨rates.γ, rates.γ_pos, fun y ↦ ?_⟩⟩
      · rw [Matrix.neg_apply, schurDiagBlock_one, levelBlock_apply, neg_nonpos]
        exact svirsRate_nonneg_of_ne rates ((levelToState_injective ⟨1, hk⟩).ne hyz)
      · rw [Matrix.neg_apply, schurDiagBlock_one, levelBlock_apply, svirsRate_diag, neg_neg]
        exact hsoj_le (levelToState ⟨1, hk⟩ y)
      · dsimp only; rw [schurDiagBlock_one, neg_levelBlock_diag_mulVec_one]; simp; linarith
    · intro hk _
      obtain ⟨hZPrev, hdiagPrev, ⟨cPrev, hcPrev_pos, hrowPrev⟩⟩ := ih (by omega) (by omega)
      let iCurr : Fin (N + 1) := ⟨m + 2, hk⟩
      let iPrev : Fin (N + 1) := ⟨m + 1, by omega⟩
      let MPrev := -schurDiagBlock N rates iPrev
      have hposPrev : ∀ u : SVIRSLevel N iPrev, 0 < (MPrev *ᵥ fun _ ↦ (1 : ℝ)) u := fun u ↦ by
        have h1 : 0 ≤ rates.β * iPrev.1 * u.s :=
          mul_nonneg (mul_nonneg rates.β_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        have h2 : 0 ≤ rates.h * rates.β * iPrev.1 * u.v :=
          mul_nonneg (mul_nonneg (mul_nonneg rates.h_nonneg rates.β_nonneg) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
        have hru := hrowPrev u; dsimp only [MPrev, iPrev] at hru ⊢; linarith
      obtain ⟨_, hunitPrev, hinvPrev⟩ :=
        isStrictlyRowDiagDominant_and_inv_nonneg_of_zMatrix_of_pos_mulVec_one hZPrev hposPrev
      have hdetPrev : IsUnit MPrev.det := (Matrix.isUnit_iff_isUnit_det MPrev).mp hunitPrev
      have hinv_neg : (-MPrev)⁻¹ = -MPrev⁻¹ :=
        Matrix.inv_eq_right_inv (by rw [neg_mul_neg]; exact Matrix.mul_nonsing_inv MPrev hdetPrev)
      let P : Matrix (SVIRSLevel N iCurr) (SVIRSLevel N iPrev) ℝ :=
        levelBlock N rates iCurr iPrev * MPrev⁻¹
      have hP_nn : P.IsEntrywiseNonneg :=
        (isEntrywiseNonneg_levelBlock_of_ne rates (Fin.ne_of_val_ne (by simp [iCurr, iPrev]))).mul
          hinvPrev
      let E : Matrix (SVIRSLevel N iCurr) (SVIRSLevel N iCurr) ℝ :=
        P * levelBlock N rates iPrev iCurr
      have hE_nn : E.IsEntrywiseNonneg :=
        hP_nn.mul
          (isEntrywiseNonneg_levelBlock_of_ne rates (Fin.ne_of_val_ne (by simp [iCurr, iPrev])))
      have hMCurr_eq : (-schurDiagBlock N rates iCurr) =
          (-levelBlock N rates iCurr iCurr) - E := by
        dsimp only [iCurr]; rw [schurDiagBlock_add_two]
        have hBPrev : schurDiagBlock N rates ⟨m + 1, by omega⟩ = -MPrev := by simp [MPrev, iPrev]
        rw [hBPrev, hinv_neg]; ext a b; simp [E, P, iCurr, iPrev, Matrix.mul_apply]; ring
      refine ⟨fun y z hyz ↦ ?_, fun y ↦ ?_, ?_⟩
      · change (-schurDiagBlock N rates iCurr) y z ≤ 0
        rw [hMCurr_eq, Matrix.sub_apply, Matrix.neg_apply, levelBlock_apply]
        linarith [svirsRate_nonneg_of_ne rates ((levelToState_injective iCurr).ne hyz), hE_nn y z]
      · change (-schurDiagBlock N rates iCurr) y y ≤ U
        rw [hMCurr_eq, Matrix.sub_apply, Matrix.neg_apply, levelBlock_apply, svirsRate_diag,
          neg_neg]
        linarith [hsoj_le (levelToState iCurr y), hE_nn y y]
      · let cCurr : ℝ := cPrev * rates.γ * (iCurr.1 : ℝ) * U⁻¹
        have hcCurr_pos : 0 < cCurr :=
          mul_pos (mul_pos (mul_pos hcPrev_pos rates.γ_pos) (Nat.cast_pos.mpr (by simp [iCurr])))
            (inv_pos.mpr hU_pos)
        refine ⟨cCurr, hcCurr_pos, fun y ↦ ?_⟩
        have hupper_le : ∀ u : SVIRSLevel N iPrev,
            (levelBlock N rates iPrev iCurr *ᵥ fun _ ↦ (1 : ℝ)) u ≤
              (MPrev *ᵥ fun _ ↦ (1 : ℝ)) u - cPrev := fun u ↦ by
          have hiPrev_lt : iPrev.1 < N := by simp [iPrev]; omega
          have hnext : (⟨iPrev.1 + 1, by omega⟩ : Fin (N + 1)) = iCurr :=
            Fin.ext (by simp [iPrev, iCurr])
          have hup : (levelBlock N rates iPrev iCurr *ᵥ fun _ ↦ (1 : ℝ)) u =
              rates.β * iPrev.1 * u.s + rates.h * rates.β * iPrev.1 * u.v := by
            rw [← hnext]; exact levelBlock_upper_mulVec_one rates iPrev hiPrev_lt u
          have hru := hrowPrev u; dsimp only [MPrev, iPrev] at hru ⊢; linarith
        have hE_mul : (E *ᵥ fun _ ↦ (1 : ℝ)) y =
            (P *ᵥ (levelBlock N rates iPrev iCurr *ᵥ fun _ ↦ (1 : ℝ))) y := by
          simp only [E, Matrix.mulVec_mulVec]
        have hP_bound := mulVec_le_mulVec_of_isEntrywiseNonneg hP_nn hupper_le y
        have hP_sub : (P *ᵥ fun u ↦ (MPrev *ᵥ fun _ ↦ (1 : ℝ)) u - cPrev) y =
            (P *ᵥ (MPrev *ᵥ fun _ ↦ (1 : ℝ))) y - (P *ᵥ fun _ ↦ cPrev) y := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        have hPM : (P *ᵥ (MPrev *ᵥ fun _ ↦ (1 : ℝ))) y = rates.γ * iCurr.1 := by
          rw [Matrix.mulVec_mulVec]
          have hPM_eq : P * MPrev = levelBlock N rates iCurr iPrev := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul MPrev hdetPrev, Matrix.mul_one]
          have hprev_eq : (⟨iCurr.1 - 1, by simp [iCurr]; omega⟩ : Fin (N + 1)) = iPrev :=
            Fin.ext (by simp [iCurr, iPrev])
          rw [hPM_eq, ← hprev_eq]; exact levelBlock_lower_mulVec_one rates iCurr (by simp [iCurr]) y
        have hPc : cCurr ≤ (P *ᵥ fun _ ↦ cPrev) y := by
          have h1 : (P *ᵥ fun _ ↦ cPrev) y =
              cPrev * (levelBlock N rates iCurr iPrev *ᵥ (MPrev⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) y := by
            simp only [P, Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          have hprev_eq : (⟨iCurr.1 - 1, by simp [iCurr]; omega⟩ : Fin (N + 1)) = iPrev :=
            Fin.ext (by simp [iCurr, iPrev])
          have hy := y.sum_le
          have hlow : (levelBlock N rates iCurr iPrev *ᵥ (MPrev⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) y =
              (rates.γ * iCurr.1) * (MPrev⁻¹ *ᵥ fun _ ↦ (1 : ℝ))
                ⟨y.s, y.v, by dsimp only [iPrev] at hy ⊢; omega⟩ := by
            have h0 := levelBlock_lower_mulVec_apply rates iCurr (by simp [iCurr])
              (hprev_eq ▸ (MPrev⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) y
            cases hprev_eq; exact h0
          have hinv_ge := inv_mulVec_one_ge_of_diag_le hZPrev hunitPrev hinvPrev hU_pos hdiagPrev
            ⟨y.s, y.v, by dsimp only [iPrev] at hy ⊢; omega⟩
          dsimp only [MPrev, iPrev] at hlow ⊢; rw [h1, hlow]
          have hnn : 0 ≤ cPrev * (rates.γ * (iCurr.1 : ℝ)) :=
            mul_nonneg hcPrev_pos.le (mul_nonneg rates.γ_pos.le (Nat.cast_nonneg _))
          have hmul := mul_le_mul_of_nonneg_left hinv_ge hnn
          linarith
        have hE_le : (E *ᵥ fun _ ↦ (1 : ℝ)) y ≤ rates.γ * iCurr.1 - cCurr := by linarith
        change _ ≤ ((-schurDiagBlock N rates iCurr) *ᵥ fun _ ↦ (1 : ℝ)) y
        have hMCurr_row : ((-schurDiagBlock N rates iCurr) *ᵥ fun _ ↦ (1 : ℝ)) y =
            ((-levelBlock N rates iCurr iCurr) *ᵥ fun _ ↦ (1 : ℝ)) y -
              (E *ᵥ fun _ ↦ (1 : ℝ)) y := by rw [hMCurr_eq, Matrix.sub_mulVec, Pi.sub_apply]
        rw [neg_levelBlock_diag_mulVec_one] at hMCurr_row; linarith

/-- Induction theorem for the Schur complement blocks `B_{i,i}` (`0 < i`): `-B_{i,i}` has
nonpositive off-diagonal entries and strictly positive row sums bounded below by
`β i s + h β i v + c_i` for some `c_i > 0`. -/
theorem neg_schurDiagBlock_zMatrix_and_rowSum (N : ℕ) (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    (∀ y z : SVIRSLevel N i, y ≠ z → (-schurDiagBlock N rates i) y z ≤ 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ y : SVIRSLevel N i,
        rates.β * i.1 * y.s + rates.h * rates.β * i.1 * y.v + c ≤
          ((-schurDiagBlock N rates i) *ᵥ fun _ ↦ 1) y := by
  obtain ⟨hZ, _, hc⟩ := neg_schurDiagBlock_induction N rates i.1 i.2 hi
  exact ⟨hZ, hc⟩

private lemma neg_schurDiagBlock_props (N : ℕ) (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    (-schurDiagBlock N rates i).IsStrictlyRowDiagDominant ∧
      IsUnit (-schurDiagBlock N rates i) ∧
      (-(schurDiagBlock N rates i))⁻¹.IsEntrywiseNonneg := by
  obtain ⟨hZ, c, hc, hrow⟩ := neg_schurDiagBlock_zMatrix_and_rowSum N rates i hi
  refine isStrictlyRowDiagDominant_and_inv_nonneg_of_zMatrix_of_pos_mulVec_one hZ fun y ↦ ?_
  have h1 : 0 ≤ rates.β * i.1 * y.s :=
    mul_nonneg (mul_nonneg rates.β_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h2 : 0 ≤ rates.h * rates.β * i.1 * y.v :=
    mul_nonneg (mul_nonneg (mul_nonneg rates.h_nonneg rates.β_nonneg) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  linarith [hrow y]

/-- Strict row diagonal dominance of `-B_{i,i}` for every infectious level `i` with `0 < i`. -/
theorem isStrictlyRowDiagDominant_neg_schurDiagBlock (N : ℕ) (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    (-schurDiagBlock N rates i).IsStrictlyRowDiagDominant :=
  (neg_schurDiagBlock_props N rates i hi).1

/-- Matrix unit invertibility of `-B_{i,i}` for every infectious level `i` with `0 < i`. -/
theorem isUnit_neg_schurDiagBlock (N : ℕ) (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) : IsUnit (-schurDiagBlock N rates i) :=
  (neg_schurDiagBlock_props N rates i hi).2.1

/-- Matrix unit invertibility of `B_{i,i}` for every infectious level `i` with `0 < i`. -/
theorem isUnit_schurDiagBlock (N : ℕ) (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) : IsUnit (schurDiagBlock N rates i) := by
  simpa using (isUnit_neg_schurDiagBlock N rates i hi).neg

/-- Entrywise nonnegativity of `(-B_{i,i})⁻¹` for every infectious level `i` with `0 < i`. -/
theorem isEntrywiseNonneg_inv_neg_schurDiagBlock (N : ℕ) (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    (-(schurDiagBlock N rates i))⁻¹.IsEntrywiseNonneg :=
  (neg_schurDiagBlock_props N rates i hi).2.2

/-! ### 6. Taussky Irreducible Diagonal Dominance for the Coupled Infectious System -/

/-- Coupled linear operator on the infectious state space `{x : SVIRSState N // 0 < x.i}`
representing the left-hand side of the generating-function equations at parameter `z : K` (and of
the tail-probability and factorial-moment systems at `z = 1`). -/
noncomputable def infectiousSystemMatrix {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K) :
    Matrix {x : SVIRSState N // 0 < x.i} {x : SVIRSState N // 0 < x.i} K :=
  Matrix.of fun x y ↦
    if y.1.i = x.1.i + 1 then -z * (svirsRate rates x.1 y.1 : K)
    else -(svirsRate rates x.1 y.1 : K)

/-- Definitional expansion of `infectiousSystemMatrix`. -/
theorem infectiousSystemMatrix_def {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K) : infectiousSystemMatrix N rates z = Matrix.of fun x y ↦
    if y.1.i = x.1.i + 1 then -z * (svirsRate rates x.1 y.1 : K)
    else -(svirsRate rates x.1 y.1 : K) := rfl

/-- Entrywise evaluation of `infectiousSystemMatrix`. -/
@[simp, grind =]
theorem infectiousSystemMatrix_apply {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K) (x y : {x : SVIRSState N // 0 < x.i}) :
    infectiousSystemMatrix N rates z x y =
      if y.1.i = x.1.i + 1 then -z * (svirsRate rates x.1 y.1 : K)
      else -(svirsRate rates x.1 y.1 : K) := rfl

/-- Diagonal entry of `infectiousSystemMatrix N rates z` at `x`: equals `sojournRate rates x.1`. -/
theorem infectiousSystemMatrix_diag {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K) (x : {x : SVIRSState N // 0 < x.i}) :
    infectiousSystemMatrix N rates z x x = (sojournRate rates x.1 : K) := by
  have hne : x.1.i ≠ x.1.i + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  rw [infectiousSystemMatrix_apply, ite_eq_right (fun h ↦ absurd h hne), svirsRate_diag]
  push_cast; ring

/-- At `z = 1`, `infectiousSystemMatrix N rates 1` equals the negated principal submatrix of
`svirsGenerator N rates` on `{x : SVIRSState N // 0 < x.i}`. -/
theorem infectiousSystemMatrix_one {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (x y : {x : SVIRSState N // 0 < x.i}) :
    infectiousSystemMatrix N rates (1 : K) x y = -(svirsRate rates x.1 y.1 : K) := by
  rw [infectiousSystemMatrix_apply]; split_ifs <;> ring

private lemma norm_infectiousSystemMatrix_diag {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K) (x : {x : SVIRSState N // 0 < x.i}) :
    ‖infectiousSystemMatrix N rates z x x‖ = sojournRate rates x.1 := by
  rw [infectiousSystemMatrix_diag]; exact RCLike.norm_of_nonneg (sojournRate_nonneg rates x.1)

private lemma norm_infectiousSystemMatrix_offDiag_le {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1)
    {x y : {x : SVIRSState N // 0 < x.i}} (hyx : y ≠ x) :
    ‖infectiousSystemMatrix N rates z x y‖ ≤ svirsRate rates x.1 y.1 := by
  have hne : x.1 ≠ y.1 := fun h ↦ hyx (Subtype.ext h.symm)
  have hrate : 0 ≤ svirsRate rates x.1 y.1 := svirsRate_nonneg_of_ne rates hne
  rw [infectiousSystemMatrix_apply]
  split_ifs
  · rw [norm_mul, norm_neg, RCLike.norm_of_nonneg hrate]; exact mul_le_of_le_one_left hrate hz
  · rw [norm_neg, RCLike.norm_of_nonneg hrate]

private lemma offDiagRowSum_infectiousSystemMatrix_add_filter_le {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1)
    (x : {x : SVIRSState N // 0 < x.i}) :
    (infectiousSystemMatrix N rates z).offDiagRowSum x +
      (∑ s ∈ Finset.univ.filter (fun s : SVIRSState N ↦ ¬ 0 < s.i),
        if s = x.1 then (0 : ℝ) else svirsRate rates x.1 s) ≤
      ‖infectiousSystemMatrix N rates z x x‖ := by
  let g : SVIRSState N → ℝ := fun s ↦ if s = x.1 then 0 else svirsRate rates x.1 s
  have hoff_le : (infectiousSystemMatrix N rates z).offDiagRowSum x ≤
      ∑ y : {y : SVIRSState N // 0 < y.i}, g y.1 := by
    rw [Matrix.offDiagRowSum_def,
      ← Finset.add_sum_erase Finset.univ (fun y : {y : SVIRSState N // 0 < y.i} ↦ g y.1)
        (Finset.mem_univ x)]
    have hgx : g x.1 = 0 := by simp [g]
    rw [hgx, zero_add]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyx' : y.1 ≠ x.1 := fun h ↦ hyx (Subtype.ext h)
    calc ‖infectiousSystemMatrix N rates z x y‖
        ≤ svirsRate rates x.1 y.1 := norm_infectiousSystemMatrix_offDiag_le N rates hz hyx
      _ = g y.1 := by simp [g, hyx']
  have hsub_eq : (∑ y : {y : SVIRSState N // 0 < y.i}, g y.1) =
      ∑ s ∈ Finset.univ.filter (fun s : SVIRSState N ↦ 0 < s.i), g s := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun s : SVIRSState N ↦ 0 < s.i))
      (fun s ↦ by simp) g]
  have htotal : (∑ s : SVIRSState N, g s) = sojournRate rates x.1 := by
    have hrow := sum_svirsRate_row rates x.1
    rw [← Finset.add_sum_erase Finset.univ (fun s ↦ svirsRate rates x.1 s) (Finset.mem_univ x.1),
      svirsRate_diag] at hrow
    have herase : (∑ s : SVIRSState N, g s) =
        ∑ s ∈ Finset.univ.erase x.1, svirsRate rates x.1 s := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ x.1)]
      have hgx : g x.1 = 0 := by simp [g]
      rw [hgx, zero_add]
      exact Finset.sum_congr rfl fun s hs ↦ by simp [g, (Finset.mem_erase.mp hs).1]
    linarith
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : SVIRSState N ↦ 0 < s.i) g
  rw [norm_infectiousSystemMatrix_diag]; linarith

/-- Weak row diagonal dominance of `infectiousSystemMatrix N rates z` whenever `‖z‖ ≤ 1`. -/
theorem isRowDiagDominant_infectiousSystemMatrix {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1) :
    (infectiousSystemMatrix N rates z).IsRowDiagDominant := by
  intro x
  have hbound := offDiagRowSum_infectiousSystemMatrix_add_filter_le N rates hz x
  have hnonneg : 0 ≤ ∑ s ∈ Finset.univ.filter (fun s : SVIRSState N ↦ ¬ 0 < s.i),
      if s = x.1 then (0 : ℝ) else svirsRate rates x.1 s :=
    Finset.sum_nonneg fun s _ ↦ by
      split_ifs with hs
      · exact le_rfl
      · exact svirsRate_nonneg_of_ne rates (Ne.symm hs)
  linarith

/-- Quantitative strict row diagonal-dominance margin `γ > 0` at every state with `x.1.i = 1`
whenever `‖z‖ ≤ 1`. -/
theorem offDiagRowSum_infectiousSystemMatrix_add_le_of_i_eq_one {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1)
    {x : {x : SVIRSState N // 0 < x.i}} (hx1 : x.1.i = 1) :
    (infectiousSystemMatrix N rates z).offDiagRowSum x + rates.γ ≤
      ‖infectiousSystemMatrix N rates z x x‖ := by
  have hbound := offDiagRowSum_infectiousSystemMatrix_add_filter_le N rates hz x
  let s₀ : SVIRSState N := ⟨0, x.1.s, x.1.v, by have := x.1.sum_le; omega⟩
  have hs₀_mem : s₀ ∈ Finset.univ.filter (fun s : SVIRSState N ↦ ¬ 0 < s.i) := by simp [s₀]
  have hs₀_ne : s₀ ≠ x.1 := fun h ↦ by
    have := congrArg SVIRSState.i h; simp [s₀, hx1] at this
  have hs₀_rate : (if s₀ = x.1 then (0 : ℝ) else svirsRate rates x.1 s₀) = rates.γ := by
    have ha3 : svirsRate rates x.1 s₀ = rates.γ * x.1.i :=
      svirsRate_a3 rates (by simp [s₀, hx1]) rfl rfl
    simp [hs₀_ne, ha3, hx1]
  have hsingle : (if s₀ = x.1 then (0 : ℝ) else svirsRate rates x.1 s₀) ≤
      ∑ s ∈ Finset.univ.filter (fun s : SVIRSState N ↦ ¬ 0 < s.i),
        if s = x.1 then (0 : ℝ) else svirsRate rates x.1 s :=
    Finset.single_le_sum
      (f := fun s : SVIRSState N ↦ if s = x.1 then (0 : ℝ) else svirsRate rates x.1 s)
      (fun s _ ↦ by
        split_ifs with hs
        · exact le_rfl
        · exact svirsRate_nonneg_of_ne rates (Ne.symm hs))
      hs₀_mem
  linarith

/-- Strict row diagonal dominance of `infectiousSystemMatrix N rates z` at every state with
`x.1.i = 1` whenever `‖z‖ ≤ 1`. -/
theorem offDiagRowSum_infectiousSystemMatrix_lt_of_i_eq_one {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1)
    {x : {x : SVIRSState N // 0 < x.i}} (hx1 : x.1.i = 1) :
    (infectiousSystemMatrix N rates z).offDiagRowSum x <
      ‖infectiousSystemMatrix N rates z x x‖ :=
  lt_of_lt_of_le (lt_add_of_pos_right _ rates.γ_pos)
    (offDiagRowSum_infectiousSystemMatrix_add_le_of_i_eq_one N rates hz hx1)

/-- Directed off-diagonal support step along recovery event `a₃` from `(i, s, v)` to
`(i - 1, s, v)` whenever `1 < i`. -/
theorem offDiagAdj_infectiousSystemMatrix_pred {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K)
    {x : {x : SVIRSState N // 0 < x.i}} (hx : 1 < x.1.i) :
    (infectiousSystemMatrix N rates z).OffDiagAdj x
      ⟨⟨x.1.i - 1, x.1.s, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩ := by
  let y : {x : SVIRSState N // 0 < x.i} :=
    ⟨⟨x.1.i - 1, x.1.s, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
  rw [Matrix.offDiagAdj_iff]
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · have := congrArg (fun u : {x : SVIRSState N // 0 < x.i} ↦ u.1.i) hxy
    dsimp only [y] at this; omega
  · have hne : y.1.i ≠ x.1.i + 1 := by dsimp only [y]; omega
    have ha3 : svirsRate rates x.1 y.1 = rates.γ * x.1.i :=
      svirsRate_a3 rates (by dsimp only [y]; omega) (by simp [y]) (by simp [y])
    change (if y.1.i = x.1.i + 1 then -z * (svirsRate rates x.1 y.1 : K)
      else -(svirsRate rates x.1 y.1 : K)) ≠ 0
    simp only [hne, ↓reduceIte, ha3, neg_ne_zero, RCLike.ofReal_ne_zero]
    exact (mul_pos rates.γ_pos (Nat.cast_pos.mpr x.2)).ne'

/-- Every infectious state `x` reaches a strictly diagonally dominant boundary state in level `1`
along directed `OffDiagAdj` recovery steps. -/
theorem reachable_infectiousSystemMatrix {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K) (x : {x : SVIRSState N // 0 < x.i}) :
    ∃ k : {x : SVIRSState N // 0 < x.i},
      Relation.ReflTransGen (infectiousSystemMatrix N rates z).OffDiagAdj x k ∧ k.1.i = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x.1.i = m + 1 := ⟨x.1.i - 1, by have hxi := x.2; omega⟩
  induction m generalizing x with
  | zero => exact ⟨x, Relation.ReflTransGen.refl, hm⟩
  | succ m ih =>
    have hx : 1 < x.1.i := by omega
    let y : {x : SVIRSState N // 0 < x.i} :=
      ⟨⟨x.1.i - 1, x.1.s, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
    obtain ⟨k, hpath, hk1⟩ := ih y (by dsimp only [y]; omega)
    exact ⟨k, Relation.ReflTransGen.head
      (offDiagAdj_infectiousSystemMatrix_pred N rates z hx) hpath, hk1⟩

/-- Invertibility of the coupled infectious-level operator `infectiousSystemMatrix N rates z`
for all `z : K` with `‖z‖ ≤ 1` via Taussky's irreducible diagonal dominance theorem. -/
theorem isUnit_infectiousSystemMatrix {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1) :
    IsUnit (infectiousSystemMatrix N rates z) :=
  Matrix.isUnit_of_isRowDiagDominant_of_reachable
    (isRowDiagDominant_infectiousSystemMatrix N rates hz)
    fun x ↦ by
      obtain ⟨k, hpath, hk1⟩ := reachable_infectiousSystemMatrix N rates z x
      exact ⟨k, hpath, offDiagRowSum_infectiousSystemMatrix_lt_of_i_eq_one N rates hz hk1⟩

/-- Determinant nonvanishing of `infectiousSystemMatrix N rates z` for all `z : K` with
`‖z‖ ≤ 1`. -/
theorem det_ne_zero_infectiousSystemMatrix {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) {z : K} (hz : ‖z‖ ≤ 1) :
    (infectiousSystemMatrix N rates z).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_infectiousSystemMatrix N rates hz)).ne_zero

private lemma sum_eventTarget_mul_phi {K : Type*} [RCLike K] {N : ℕ}
    (rates : SVIRSRates) (z : K) (e : SVIRSEvent) (x : SVIRSState N)
    (φ' : SVIRSState N → K) :
    (∑ s : SVIRSState N, if eventTarget e x = some s then
      (if s.i = x.i + 1 then z else 1) * (eventRate rates e x : K) * φ' s else 0) =
      match eventTarget e x with
      | none => 0
      | some s => (if s.i = x.i + 1 then z else 1) * (eventRate rates e x : K) * φ' s := by
  cases h : eventTarget e x <;> simp

/-- Explicit coordinate action of `infectiousSystemMatrix N rates z` on a vector `φ`, matching
the linear generating-function system on `⋃_{i=1}^N S(i)`. -/
theorem infectiousSystemMatrix_mulVec_apply {K : Type*} [RCLike K]
    (N : ℕ) (rates : SVIRSRates) (z : K)
    (φ : {x : SVIRSState N // 0 < x.i} → K) (x : {x : SVIRSState N // 0 < x.i}) :
    (infectiousSystemMatrix N rates z *ᵥ φ) x =
      (sojournRate rates x.1 : K) * φ x -
        (if hx3 : 1 < x.1.i then (rates.γ * x.1.i : K) *
          φ ⟨⟨x.1.i - 1, x.1.s, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
        else 0) -
        (if hs : 0 < x.1.s then (rates.ρ * x.1.s : K) *
          φ ⟨⟨x.1.i, x.1.s - 1, x.1.v + 1, by have := x.1.sum_le; omega⟩, x.2⟩ else 0) -
        (if hv : 0 < x.1.v then (rates.θ * x.1.v : K) *
          φ ⟨⟨x.1.i, x.1.s + 1, x.1.v - 1, by have := x.1.sum_le; omega⟩, x.2⟩ else 0) -
        (if hr : x.1.i + x.1.s + x.1.v < N then (rates.ε * x.1.r : K) *
          φ ⟨⟨x.1.i, x.1.s + 1, x.1.v, by omega⟩, x.2⟩ else 0) -
        (if hs : 0 < x.1.s then z * (rates.β * x.1.i * x.1.s : K) *
          φ ⟨⟨x.1.i + 1, x.1.s - 1, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
        else 0) -
        (if hv : 0 < x.1.v then z * (rates.h * rates.β * x.1.i * x.1.v : K) *
          φ ⟨⟨x.1.i + 1, x.1.s, x.1.v - 1, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
        else 0) := by
  let φ' : SVIRSState N → K := fun s ↦ if hs : 0 < s.i then φ ⟨s, hs⟩ else 0
  have hφ' : ∀ y : {y : SVIRSState N // 0 < y.i}, φ' y.1 = φ y := fun y ↦ by simp [φ', y.2]
  have hterm : ∀ y : {y : SVIRSState N // 0 < y.i}, infectiousSystemMatrix N rates z x y * φ y =
      (if y = x then (sojournRate rates x.1 : K) * φ x else 0) - ∑ e : SVIRSEvent,
        if eventTarget e x.1 = some y.1 then
          (if y.1.i = x.1.i + 1 then z else 1) * (eventRate rates e x.1 : K) * φ' y.1 else 0 := by
    intro y; rw [infectiousSystemMatrix_apply]
    by_cases hyx : y = x
    · subst y
      have hsum0 : (∑ e : SVIRSEvent, if eventTarget e x.1 = some x.1 then
          (if x.1.i = x.1.i + 1 then z else 1) * (eventRate rates e x.1 : K) * φ' x.1
          else 0) = 0 := Finset.sum_eq_zero fun e _ ↦ by
        have hnot : eventTarget e x.1 ≠ some x.1 := fun h ↦ ne_of_eventTarget_eq_some h rfl
        simp [hnot]
      have hne : x.1.i ≠ x.1.i + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      rw [hsum0, sub_zero]
      simp only [hne, ↓reduceIte, svirsRate_diag]
      push_cast; ring
    · have hne : x.1 ≠ y.1 := fun h ↦ hyx (Subtype.ext h.symm)
      simp only [hyx, ↓reduceIte, zero_sub, svirsRate_of_ne rates hne, RCLike.ofReal_sum]
      by_cases hi : y.1.i = x.1.i + 1
      · simp only [hi, ↓reduceIte, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [hφ' y]
      · simp only [hi, ↓reduceIte, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [hφ' y]
  have hsum_all : ∀ e : SVIRSEvent, (∑ y : {y : SVIRSState N // 0 < y.i},
      if eventTarget e x.1 = some y.1 then
        (if y.1.i = x.1.i + 1 then z else 1) * (eventRate rates e x.1 : K) * φ' y.1 else 0) =
      ∑ s : SVIRSState N, if eventTarget e x.1 = some s then
        (if s.i = x.1.i + 1 then z else 1) * (eventRate rates e x.1 : K) * φ' s else 0 := by
    intro e
    let F : SVIRSState N → K := fun s ↦ if eventTarget e x.1 = some s then
      (if s.i = x.1.i + 1 then z else 1) * (eventRate rates e x.1 : K) * φ' s else 0
    change (∑ y : {y : SVIRSState N // 0 < y.i}, F y.1) = ∑ s : SVIRSState N, F s
    rw [← Finset.sum_subtype (Finset.univ.filter (fun s : SVIRSState N ↦ 0 < s.i))
      (fun s ↦ by simp) F]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs_not ↦ ?_
    have hs0 : ¬ 0 < s.i := by simpa using hs_not
    have hφ0 : φ' s = 0 := by simp [φ', hs0]
    simp [F, hφ0]
  simp_rw [Matrix.mulVec, dotProduct, hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ x (fun _ ↦ (sojournRate rates x.1 : K) * φ x)]
  simp only [Finset.mem_univ, ↓reduceIte]; rw [Finset.sum_comm]
  simp_rw [hsum_all, sum_eventTarget_mul_phi]; rw [sum_svirsEvent]
  have ha1 : (match eventTarget .a1 x.1 with
      | none => (0 : K)
      | some s => (if s.i = x.1.i + 1 then z else 1) * (eventRate rates .a1 x.1 : K) * φ' s) =
      if hs : 0 < x.1.s then z * (rates.β * x.1.i * x.1.s : K) *
        φ ⟨⟨x.1.i + 1, x.1.s - 1, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
      else 0 := by by_cases hs : 0 < x.1.s <;> simp [eventTarget_a1, hs, φ']
  have ha2 : (match eventTarget .a2 x.1 with
      | none => (0 : K)
      | some s => (if s.i = x.1.i + 1 then z else 1) * (eventRate rates .a2 x.1 : K) * φ' s) =
      if hv : 0 < x.1.v then z * (rates.h * rates.β * x.1.i * x.1.v : K) *
        φ ⟨⟨x.1.i + 1, x.1.s, x.1.v - 1, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
      else 0 := by by_cases hv : 0 < x.1.v <;> simp [eventTarget_a2, hv, φ']
  have ha3 : (match eventTarget .a3 x.1 with
      | none => (0 : K)
      | some s => (if s.i = x.1.i + 1 then z else 1) * (eventRate rates .a3 x.1 : K) * φ' s) =
      if hx3 : 1 < x.1.i then (rates.γ * x.1.i : K) *
        φ ⟨⟨x.1.i - 1, x.1.s, x.1.v, by have := x.1.sum_le; omega⟩, by dsimp only; omega⟩
      else 0 := by
    have hxi : 0 < x.1.i := x.2
    by_cases hx3 : 1 < x.1.i
    · have hpos : 0 < x.1.i - 1 := by omega
      have hne : x.1.i - 1 ≠ x.1.i + 1 := by omega
      simp [eventTarget_a3, hxi, hx3, hpos, hne, φ']
    · have hzero : ¬ 0 < x.1.i - 1 := by omega
      simp [eventTarget_a3, hxi, hx3, hzero, φ']
  have ha4 : (match eventTarget .a4 x.1 with
      | none => (0 : K)
      | some s => (if s.i = x.1.i + 1 then z else 1) * (eventRate rates .a4 x.1 : K) * φ' s) =
      if hs : 0 < x.1.s then (rates.ρ * x.1.s : K) *
        φ ⟨⟨x.1.i, x.1.s - 1, x.1.v + 1, by have := x.1.sum_le; omega⟩, x.2⟩ else 0 := by
    by_cases hs : 0 < x.1.s <;> simp [eventTarget_a4, hs, φ', x.2]
  have ha5 : (match eventTarget .a5 x.1 with
      | none => (0 : K)
      | some s => (if s.i = x.1.i + 1 then z else 1) * (eventRate rates .a5 x.1 : K) * φ' s) =
      if hv : 0 < x.1.v then (rates.θ * x.1.v : K) *
        φ ⟨⟨x.1.i, x.1.s + 1, x.1.v - 1, by have := x.1.sum_le; omega⟩, x.2⟩ else 0 := by
    by_cases hv : 0 < x.1.v <;> simp [eventTarget_a5, hv, φ', x.2]
  have ha6 : (match eventTarget .a6 x.1 with
      | none => (0 : K)
      | some s => (if s.i = x.1.i + 1 then z else 1) * (eventRate rates .a6 x.1 : K) * φ' s) =
      if hr : x.1.i + x.1.s + x.1.v < N then (rates.ε * x.1.r : K) *
        φ ⟨⟨x.1.i, x.1.s + 1, x.1.v, by omega⟩, x.2⟩ else 0 := by
    by_cases hr : x.1.i + x.1.s + x.1.v < N <;> simp [eventTarget_a6, hr, φ', x.2]
  rw [ha1, ha2, ha3, ha4, ha5, ha6]; ring

/-- Failure of strict row diagonal dominance on infectious levels `i ≥ 2`: for any population size
`N ≥ 2` and parameter `z : K`, row `(2, 0, 0)` has `offDiagRowSum = ‖diag‖`. -/
theorem not_isStrictlyRowDiagDominant_infectiousSystemMatrix_of_two_le {K : Type*} [RCLike K]
    {N : ℕ} (hN : 2 ≤ N) (rates : SVIRSRates) (z : K) :
    ¬ (infectiousSystemMatrix N rates z).IsStrictlyRowDiagDominant := by
  intro hstrict
  let x : {x : SVIRSState N // 0 < x.i} := ⟨⟨2, 0, 0, by omega⟩, Nat.zero_lt_succ 1⟩
  have hx := hstrict x
  have hdiag : ‖infectiousSystemMatrix N rates z x x‖ =
      2 * rates.γ + rates.ε * ((N - 2 : ℕ) : ℝ) := by
    rw [norm_infectiousSystemMatrix_diag, sojournRate_def]; simp [x, SVIRSState.r_def]; ring
  have hoff_ge : 2 * rates.γ + rates.ε * ((N - 2 : ℕ) : ℝ) ≤
      (infectiousSystemMatrix N rates z).offDiagRowSum x := by
    let y₁ : {y : SVIRSState N // 0 < y.i} := ⟨⟨1, 0, 0, by omega⟩, Nat.zero_lt_succ 0⟩
    have hy₁_mem : y₁ ∈ Finset.univ.erase x := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg (fun u ↦ u.1.i) h; simp [x, y₁] at this, Finset.mem_univ y₁⟩
    have hy₁_norm : ‖infectiousSystemMatrix N rates z x y₁‖ = 2 * rates.γ := by
      have hne : y₁.1.i ≠ x.1.i + 1 := by simp [x, y₁]
      have ha3 : svirsRate rates x.1 y₁.1 = rates.γ * x.1.i :=
        svirsRate_a3 rates (by simp [x, y₁]) rfl rfl
      have hrate : svirsRate rates x.1 y₁.1 = 2 * rates.γ := by rw [ha3]; simp [x]; ring
      have hnn : 0 ≤ (2 * rates.γ : ℝ) := mul_nonneg (by norm_num) rates.γ_nonneg
      simp only [infectiousSystemMatrix_apply, hne, ↓reduceIte, hrate, norm_neg,
        RCLike.norm_of_nonneg hnn]
    by_cases hN2 : N = 2
    · subst hN2
      have h1 : 2 * rates.γ ≤ (infectiousSystemMatrix 2 rates z).offDiagRowSum x := by
        rw [Matrix.offDiagRowSum_def, ← hy₁_norm]
        exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hy₁_mem
      simpa using h1
    · have hN3 : 3 ≤ N := by omega
      let y₂ : {y : SVIRSState N // 0 < y.i} := ⟨⟨2, 1, 0, by omega⟩, Nat.zero_lt_succ 1⟩
      have hy₂_mem : y₂ ∈ Finset.univ.erase x := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg (fun u ↦ u.1.s) h; simp [x, y₂] at this, Finset.mem_univ y₂⟩
      have hy₁₂ : y₁ ≠ y₂ := fun h ↦ by
        have := congrArg (fun u ↦ u.1.i) h; simp [y₁, y₂] at this
      have hy₂_norm : ‖infectiousSystemMatrix N rates z x y₂‖ =
          rates.ε * ((N - 2 : ℕ) : ℝ) := by
        have hne : y₂.1.i ≠ x.1.i + 1 := by simp [x, y₂]
        have ha6 : svirsRate rates x.1 y₂.1 = rates.ε * x.1.r :=
          svirsRate_a6 rates (by simp [x, y₂]) rfl rfl
        have hrate : svirsRate rates x.1 y₂.1 = rates.ε * ((N - 2 : ℕ) : ℝ) := by
          rw [ha6]; simp [x, SVIRSState.r_def]
        have hnn : 0 ≤ rates.ε * ((N - 2 : ℕ) : ℝ) :=
          mul_nonneg rates.ε_nonneg (Nat.cast_nonneg _)
        simp only [infectiousSystemMatrix_apply, hne, ↓reduceIte, hrate, norm_neg,
          RCLike.norm_of_nonneg hnn]
      have hpair : ‖infectiousSystemMatrix N rates z x y₁‖ +
          ‖infectiousSystemMatrix N rates z x y₂‖ ≤
          (infectiousSystemMatrix N rates z).offDiagRowSum x := by
        rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase _ _ hy₁_mem]
        have hmem2 : y₂ ∈ (Finset.univ.erase x).erase y₁ :=
          Finset.mem_erase.mpr ⟨hy₁₂.symm, hy₂_mem⟩
        linarith [Finset.single_le_sum
          (f := fun y ↦ ‖infectiousSystemMatrix N rates z x y‖)
          (fun _ _ ↦ norm_nonneg _) hmem2]
      linarith
  linarith

/-- Concrete `N = 2` boundary witness at `z = 1`: `infectiousSystemMatrix 2 rates 1` is invertible
by Taussky's theorem yet fails strict row diagonal dominance because row `(2, 0, 0)` has
`offDiagRowSum = 2 * γ = ‖diag‖`. -/
theorem not_isStrictlyRowDiagDominant_infectiousSystemMatrix_fin_two (rates : SVIRSRates) :
    ¬ (infectiousSystemMatrix 2 rates (1 : ℝ)).IsStrictlyRowDiagDominant :=
  not_isStrictlyRowDiagDominant_infectiousSystemMatrix_of_two_le (by omega) rates 1

end Papers.arxiv_2410_14883
