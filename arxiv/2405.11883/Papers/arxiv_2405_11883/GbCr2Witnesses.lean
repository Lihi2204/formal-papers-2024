module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.GbCr2Algorithm

import Mathlib.Tactic.FinCases

/-!
# GB-CR² Concrete Collision Graph and SIC Witnesses

Formalization of the concrete collision-graph and successive interference cancellation witnesses
from Section 3.3 of Tianya Li et al., "Asynchronous MIMO-OFDM Massive Unsourced Random Access with
Codeword Collisions" (`arXiv:2405.11883v1`), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`, `ll. 306–411`)

* `\label{pic-3}` (`figure/node_graph.pdf`, `ll. 306–317`): `pic3Nt`, `pic3NodeChannel`,
  `pic3Codeword`, `pic3Paths`, `pic3Graph`, `pic3_witness`.
* `\label{pic-5}` (`figure/SIC_3.pdf`, `ll. 376–411`): `sic3Chan`, `sic3Nt`, `sic3P₁`–`sic3P₅`,
  `sic3H₁`–`sic3H₈`, `sic3NodeChannelAt`, `sic3PathsAt`, `sic3Codeword`, `sic3Graph`,
  `sic3_p5_invalid`, `sic3_gbCr2FsfRun_eq`, `sic3_gbCr2FsfRunPrune_eq`.
-/

public section

namespace Papers.arxiv_2405_11883

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-- Helper constructing a 4-stage path `∀ t : Fin 4, Fin (Nt t)` from natural node indices. -/
def path4Nat {Nt : Fin 4 → ℕ} (a b c d : ℕ)
    (ha : a < Nt 0) (hb : b < Nt 1) (hc : c < Nt 2) (hd : d < Nt 3) :
    ∀ t : Fin 4, Fin (Nt t)
  | ⟨0, _⟩ => ⟨a, ha⟩
  | ⟨1, _⟩ => ⟨b, hb⟩
  | ⟨2, _⟩ => ⟨c, hc⟩
  | ⟨3, _⟩ => ⟨d, hd⟩

private lemma path4_ne_of_val_ne {Nt : Fin 4 → ℕ} {p q : ∀ t : Fin 4, Fin (Nt t)}
    (t : Fin 4) (h : (p t : ℕ) ≠ (q t : ℕ)) : p ≠ q :=
  fun hpq ↦ h (congrArg (fun f ↦ (f t : ℕ)) hpq)

private def basisVecMat (c : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 1) ℂ :=
  Matrix.of fun s _ ↦ (c s : ℂ)

private lemma frobenius_norm_sq_basisVecMat (c : Fin 8 → ℝ) :
    ‖basisVecMat c‖ ^ 2 = ∑ s : Fin 8, (c s) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type_right]
  simp [basisVecMat, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private def unitBasis (k : Fin 8) (α : ℝ) : Fin 8 → ℝ := fun s ↦ if s = k then α else 0

/-- Orthogonal `8 × 1` channel matrices `H₁, ..., H₈` realizing `SIC_3.pdf` (`pic-5`) with
strict separation between all steps (`‖H₁‖²=1, ‖H₂‖²=9, ‖H₃‖²=4, ‖H₄‖²=1, ‖H₅..H₈‖²=16`). -/
def sic3Chan (k : Fin 8) (α : ℝ) : Matrix (Fin 8) (Fin 1) ℂ :=
  basisVecMat (unitBasis k α)

private lemma sic3Chan_ne_zero {k : Fin 8} {α : ℝ} (hα : α ≠ 0) : sic3Chan k α ≠ 0 := by
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 8) (Fin 1) ℂ ↦ M k 0) h
  simp [sic3Chan, basisVecMat, unitBasis, hα] at h0

private lemma basisVecMat_norm_sq_sum (c : Fin 8 → ℝ) (k₁ k₂ : Fin 8) (_hk : k₁ ≠ k₂)
    (α₁ α₂ : ℝ)
    (hc : ∀ s, (c s) ^ 2 = (if s = k₁ then α₁ ^ 2 else 0) + (if s = k₂ then α₂ ^ 2 else 0)) :
    ‖basisVecMat c‖ ^ 2 = α₁ ^ 2 + α₂ ^ 2 := by
  rw [frobenius_norm_sq_basisVecMat]
  simp_rw [hc, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma sic3_norm_sq_eq (k : Fin 8) (α : ℝ) : ‖sic3Chan k α‖ ^ 2 = α ^ 2 := by
  rw [sic3Chan, frobenius_norm_sq_basisVecMat]
  simp [unitBasis]

private lemma sic3_norm_sq_add {k₁ k₂ : Fin 8} (hk : k₁ ≠ k₂) (α₁ α₂ : ℝ) :
    ‖sic3Chan k₁ α₁ + sic3Chan k₂ α₂‖ ^ 2 = α₁ ^ 2 + α₂ ^ 2 := by
  have heq : sic3Chan k₁ α₁ + sic3Chan k₂ α₂ =
      basisVecMat (fun s ↦ unitBasis k₁ α₁ s + unitBasis k₂ α₂ s) := by
    ext s j; simp [sic3Chan, basisVecMat]
  rw [heq]
  exact basisVecMat_norm_sq_sum _ k₁ k₂ hk α₁ α₂ fun s ↦ by
    by_cases h1 : s = k₁ <;> by_cases h2 : s = k₂ <;> simp_all [unitBasis]

private lemma sic3_norm_sq_sub {k₁ k₂ : Fin 8} (hk : k₁ ≠ k₂) (α₁ α₂ : ℝ) :
    ‖sic3Chan k₁ α₁ - sic3Chan k₂ α₂‖ ^ 2 = α₁ ^ 2 + α₂ ^ 2 := by
  have heq : sic3Chan k₁ α₁ - sic3Chan k₂ α₂ =
      basisVecMat (fun s ↦ unitBasis k₁ α₁ s - unitBasis k₂ α₂ s) := by
    ext s j; simp [sic3Chan, basisVecMat]
  rw [heq]
  exact basisVecMat_norm_sq_sum _ k₁ k₂ hk α₁ α₂ fun s ↦ by
    by_cases h1 : s = k₁ <;> by_cases h2 : s = k₂ <;> simp_all [unitBasis]

private lemma sic3_norm_sq_add_sub_cancel {k₁ k₂ k₃ : Fin 8} (h13 : k₁ ≠ k₃)
    (α₁ α₂ α₃ : ℝ) :
    ‖(sic3Chan k₁ α₁ + sic3Chan k₂ α₂) - (sic3Chan k₂ α₂ + sic3Chan k₃ α₃)‖ ^ 2 =
      α₁ ^ 2 + α₃ ^ 2 := by
  rw [show (sic3Chan k₁ α₁ + sic3Chan k₂ α₂) - (sic3Chan k₂ α₂ + sic3Chan k₃ α₃) =
      sic3Chan k₁ α₁ - sic3Chan k₃ α₃ by abel, sic3_norm_sq_sub h13]

private lemma sic3_norm_sq_add_sub_one {k₁ k₂ k₃ : Fin 8}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (α₁ α₂ α₃ : ℝ) :
    ‖(sic3Chan k₁ α₁ + sic3Chan k₂ α₂) - sic3Chan k₃ α₃‖ ^ 2 = α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 := by
  have heq : (sic3Chan k₁ α₁ + sic3Chan k₂ α₂) - sic3Chan k₃ α₃ =
      basisVecMat (fun s ↦ unitBasis k₁ α₁ s + unitBasis k₂ α₂ s - unitBasis k₃ α₃ s) := by
    ext s j; simp [sic3Chan, basisVecMat]
  rw [heq, frobenius_norm_sq_basisVecMat]
  have hsq : ∀ s : Fin 8, (unitBasis k₁ α₁ s + unitBasis k₂ α₂ s - unitBasis k₃ α₃ s) ^ 2 =
      (if s = k₁ then α₁ ^ 2 else 0) + (if s = k₂ then α₂ ^ 2 else 0) +
        (if s = k₃ then α₃ ^ 2 else 0) := fun s ↦ by
    by_cases h1 : s = k₁ <;> by_cases h2 : s = k₂ <;> by_cases h3 : s = k₃ <;>
      simp_all [unitBasis]
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-! ### Part 1: `SIC_3.pdf` (`pic-5`) Multi-Step FSF and Pruning Witness -/

/-- Node count profile `[4, 4, 5, 4]` for `figure/SIC_3.pdf` (`pic-5`). -/
@[expose] def sic3Nt : Fin 4 → ℕ := ![4, 4, 5, 4]

/-- First path `p₁` in `figure/SIC_3.pdf` (`pic-5`). -/
def sic3P₁ : ∀ t : Fin 4, Fin (sic3Nt t) :=
  path4Nat 0 0 0 0 (by decide) (by decide) (by decide) (by decide)

/-- Second path `p₂` in `figure/SIC_3.pdf` (`pic-5`). -/
def sic3P₂ : ∀ t : Fin 4, Fin (sic3Nt t) :=
  path4Nat 1 1 1 1 (by decide) (by decide) (by decide) (by decide)

/-- Third path `p₃` in `figure/SIC_3.pdf` (`pic-5`). -/
def sic3P₃ : ∀ t : Fin 4, Fin (sic3Nt t) :=
  path4Nat 1 2 2 2 (by decide) (by decide) (by decide) (by decide)

/-- Fourth path `p₄` in `figure/SIC_3.pdf` (`pic-5`). -/
def sic3P₄ : ∀ t : Fin 4, Fin (sic3Nt t) :=
  path4Nat 2 2 3 2 (by decide) (by decide) (by decide) (by decide)

/-- Fifth (invalid) path `p₅` in `figure/SIC_3.pdf` (`pic-5`). -/
def sic3P₅ : ∀ t : Fin 4, Fin (sic3Nt t) :=
  path4Nat 3 3 4 3 (by decide) (by decide) (by decide) (by decide)

/-- Channel matrix `H₁` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₁ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 0 1

/-- Channel matrix `H₂` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₂ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 1 3

/-- Channel matrix `H₃` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₃ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 2 2

/-- Channel matrix `H₄` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₄ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 3 1

/-- Channel matrix `H₅` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₅ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 4 4

/-- Channel matrix `H₆` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₆ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 5 4

/-- Channel matrix `H₇` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₇ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 6 4

/-- Channel matrix `H₈` for `figure/SIC_3.pdf` (`pic-5`). -/
def sic3H₈ : Matrix (Fin 8) (Fin 1) ℂ := sic3Chan 7 4

/-- Stagewise node channel map at step `step` of `SIC_3.pdf`. -/
def sic3NodeChannelAt (step : ℕ) : ∀ t : Fin 4, Fin (sic3Nt t) → Matrix (Fin 8) (Fin 1) ℂ
  | ⟨0, _⟩, v => match (v : ℕ) with
    | 0 => sic3H₁
    | 1 => if step ≤ 1 then sic3H₂ + sic3H₃ else sic3H₃
    | 2 => sic3H₄
    | _ => sic3H₅
  | ⟨1, _⟩, v => match (v : ℕ) with
    | 0 => sic3H₁
    | 1 => sic3H₂
    | 2 => if step ≤ 2 then sic3H₃ + sic3H₄ else sic3H₄
    | _ => sic3H₆
  | ⟨2, _⟩, v => match (v : ℕ) with
    | 0 => sic3H₁
    | 1 => sic3H₂
    | 2 => sic3H₃
    | 3 => sic3H₄
    | _ => sic3H₇
  | ⟨3, _⟩, v => match (v : ℕ) with
    | 0 => sic3H₁
    | 1 => sic3H₂
    | 2 => if step ≤ 2 then sic3H₃ + sic3H₄ else sic3H₄
    | _ => sic3H₈

/-- Candidate path set at step `step` of `SIC_3.pdf`. -/
def sic3PathsAt : ℕ → Finset (∀ t : Fin 4, Fin (sic3Nt t))
  | 0 => {sic3P₁, sic3P₂, sic3P₃, sic3P₄, sic3P₅}
  | 1 => {sic3P₂, sic3P₃, sic3P₄, sic3P₅}
  | 2 => {sic3P₃, sic3P₄, sic3P₅}
  | 3 => {sic3P₄, sic3P₅}
  | 4 => {sic3P₅}
  | _ => ∅

/-- Node codeword map for `SIC_3.pdf`. -/
def sic3Codeword (t : Fin 4) (v : Fin (sic3Nt t)) : Fin 128 :=
  ⟨(v : ℕ), by fin_cases t <;> exact lt_trans v.isLt (by decide)⟩

/-- Collision graph at step `step` of `figure/SIC_3.pdf` (`pic-5`). -/
@[reducible, expose] def sic3GraphAt (step : ℕ) : CollisionGraph 8 1 4 128 where
  Nt := sic3Nt
  nodeCodeword := sic3Codeword
  nodeChannel := sic3NodeChannelAt step
  paths := sic3PathsAt step

/-- Initial 4-stage, 5-path collision graph from `figure/SIC_3.pdf` (`pic-5`). -/
@[reducible, expose] def sic3Graph : CollisionGraph 8 1 4 128 where
  Nt := sic3Nt
  nodeCodeword := sic3Codeword
  nodeChannel := sic3NodeChannelAt 0
  paths := sic3PathsAt 0

private lemma sic3P_vals :
    ((sic3P₁ 0 : ℕ) = 0 ∧ (sic3P₁ 1 : ℕ) = 0 ∧ (sic3P₁ 2 : ℕ) = 0 ∧ (sic3P₁ 3 : ℕ) = 0) ∧
    ((sic3P₂ 0 : ℕ) = 1 ∧ (sic3P₂ 1 : ℕ) = 1 ∧ (sic3P₂ 2 : ℕ) = 1 ∧ (sic3P₂ 3 : ℕ) = 1) ∧
    ((sic3P₃ 0 : ℕ) = 1 ∧ (sic3P₃ 1 : ℕ) = 2 ∧ (sic3P₃ 2 : ℕ) = 2 ∧ (sic3P₃ 3 : ℕ) = 2) ∧
    ((sic3P₄ 0 : ℕ) = 2 ∧ (sic3P₄ 1 : ℕ) = 2 ∧ (sic3P₄ 2 : ℕ) = 3 ∧ (sic3P₄ 3 : ℕ) = 2) ∧
    ((sic3P₅ 0 : ℕ) = 3 ∧ (sic3P₅ 1 : ℕ) = 3 ∧ (sic3P₅ 2 : ℕ) = 4 ∧ (sic3P₅ 3 : ℕ) = 3) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma sic3_pairwise_distinct :
    sic3P₁ ≠ sic3P₂ ∧ sic3P₁ ≠ sic3P₃ ∧ sic3P₁ ≠ sic3P₄ ∧ sic3P₁ ≠ sic3P₅ ∧
    sic3P₂ ≠ sic3P₃ ∧ sic3P₂ ≠ sic3P₄ ∧ sic3P₂ ≠ sic3P₅ ∧
    sic3P₃ ≠ sic3P₄ ∧ sic3P₃ ≠ sic3P₅ ∧ sic3P₄ ≠ sic3P₅ := by
  have h := sic3P_vals
  exact ⟨path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega),
    path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega),
    path4_ne_of_val_ne 1 (by omega), path4_ne_of_val_ne 0 (by omega),
    path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega),
    path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega)⟩

private lemma path_weight_four_stages {S M N : ℕ} (g : CollisionGraph S M 4 N) (Nc L : ℕ)
    (p : ∀ t : Fin 4, Fin (g.Nt t)) (ε : ℝ) :
    gbcPathWeight g Nc L p ε =
      gbcEdgeWeight g Nc L p ε 0 1 + gbcEdgeWeight g Nc L p ε 0 2 +
      gbcEdgeWeight g Nc L p ε 0 3 + gbcEdgeWeight g Nc L p ε 1 2 +
      gbcEdgeWeight g Nc L p ε 1 3 + gbcEdgeWeight g Nc L p ε 2 3 := by
  rw [gbcPathWeight_def]
  have hpairs : (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij ↦ ij.1 < ij.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hpairs]
  simp [Finset.sum_insert, add_assoc]

private lemma sic3NodeChannelAt_eval (step : ℕ) :
    (sic3NodeChannelAt step 0 (sic3P₁ 0) = sic3H₁ ∧
     sic3NodeChannelAt step 1 (sic3P₁ 1) = sic3H₁ ∧
     sic3NodeChannelAt step 2 (sic3P₁ 2) = sic3H₁ ∧
     sic3NodeChannelAt step 3 (sic3P₁ 3) = sic3H₁) ∧
    (sic3NodeChannelAt step 0 (sic3P₂ 0) = (if step ≤ 1 then sic3H₂ + sic3H₃ else sic3H₃) ∧
     sic3NodeChannelAt step 1 (sic3P₂ 1) = sic3H₂ ∧
     sic3NodeChannelAt step 2 (sic3P₂ 2) = sic3H₂ ∧
     sic3NodeChannelAt step 3 (sic3P₂ 3) = sic3H₂) ∧
    (sic3NodeChannelAt step 0 (sic3P₃ 0) = (if step ≤ 1 then sic3H₂ + sic3H₃ else sic3H₃) ∧
     sic3NodeChannelAt step 1 (sic3P₃ 1) = (if step ≤ 2 then sic3H₃ + sic3H₄ else sic3H₄) ∧
     sic3NodeChannelAt step 2 (sic3P₃ 2) = sic3H₃ ∧
     sic3NodeChannelAt step 3 (sic3P₃ 3) = (if step ≤ 2 then sic3H₃ + sic3H₄ else sic3H₄)) ∧
    (sic3NodeChannelAt step 0 (sic3P₄ 0) = sic3H₄ ∧
     sic3NodeChannelAt step 1 (sic3P₄ 1) = (if step ≤ 2 then sic3H₃ + sic3H₄ else sic3H₄) ∧
     sic3NodeChannelAt step 2 (sic3P₄ 2) = sic3H₄ ∧
     sic3NodeChannelAt step 3 (sic3P₄ 3) = (if step ≤ 2 then sic3H₃ + sic3H₄ else sic3H₄)) ∧
    (sic3NodeChannelAt step 0 (sic3P₅ 0) = sic3H₅ ∧
     sic3NodeChannelAt step 1 (sic3P₅ 1) = sic3H₆ ∧
     sic3NodeChannelAt step 2 (sic3P₅ 2) = sic3H₇ ∧
     sic3NodeChannelAt step 3 (sic3P₅ 3) = sic3H₈) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma sic3_weight_P1 (Nc L : ℕ) :
    gbcPathWeight (sic3GraphAt 0) Nc L sic3P₁ 0 = 0 := by
  rw [path_weight_four_stages]; simp [gbcEdgeWeight_def, sic3NodeChannelAt_eval]

private lemma sic3_weight_P2 (step Nc L : ℕ) (hs : step ≤ 1) :
    gbcPathWeight (sic3GraphAt step) Nc L sic3P₂ 0 = 12 := by
  rw [path_weight_four_stages]
  simp only [gbcEdgeWeight_def, gbcCompensatedChannel_zero_cfo, sic3NodeChannelAt_eval,
    ite_eq_left hs, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  rw [show (sic3H₂ + sic3H₃) - sic3H₂ = sic3H₃ by abel, sic3H₃, sic3_norm_sq_eq]; norm_num

private lemma sic3_weight_P3_at01 (step Nc L : ℕ) (hs1 : step ≤ 1) (hs2 : step ≤ 2) :
    gbcPathWeight (sic3GraphAt step) Nc L sic3P₃ 0 = 31 := by
  rw [path_weight_four_stages]
  simp only [gbcEdgeWeight_def, gbcCompensatedChannel_zero_cfo, sic3NodeChannelAt_eval,
    ite_eq_left hs1, ite_eq_left hs2, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [show (sic3H₃ + sic3H₄) - sic3H₃ = sic3H₄ by abel,
    show sic3H₃ - (sic3H₃ + sic3H₄) = -sic3H₄ by abel, norm_neg,
    sic3H₂, sic3H₃, sic3H₄, sic3_norm_sq_add_sub_cancel (by decide), sic3_norm_sq_eq,
    show (sic3Chan 1 3 + sic3Chan 2 2) - sic3Chan 2 2 = sic3Chan 1 3 by abel, sic3_norm_sq_eq]
  norm_num

private lemma sic3_weight_P3_at2 (Nc L : ℕ) :
    gbcPathWeight (sic3GraphAt 2) Nc L sic3P₃ 0 = 4 := by
  rw [path_weight_four_stages]
  simp only [gbcEdgeWeight_def, gbcCompensatedChannel_zero_cfo, sic3NodeChannelAt_eval,
    ite_eq_right (show ¬ (2 ≤ 1) by decide), ite_eq_left (show (2 ≤ 2) by decide),
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [show sic3H₃ - (sic3H₃ + sic3H₄) = -sic3H₄ by abel,
    show (sic3H₃ + sic3H₄) - sic3H₃ = sic3H₄ by abel, norm_neg, sic3H₄, sic3_norm_sq_eq]
  norm_num

private lemma sic3_weight_P4_le2 (step Nc L : ℕ) (hs2 : step ≤ 2) :
    gbcPathWeight (sic3GraphAt step) Nc L sic3P₄ 0 = 16 := by
  rw [path_weight_four_stages]
  simp only [gbcEdgeWeight_def, gbcCompensatedChannel_zero_cfo, sic3NodeChannelAt_eval,
    ite_eq_left hs2, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  rw [show sic3H₄ - (sic3H₃ + sic3H₄) = -sic3H₃ by abel,
    show (sic3H₃ + sic3H₄) - sic3H₄ = sic3H₃ by abel, norm_neg, sic3H₃, sic3_norm_sq_eq]
  norm_num

private lemma sic3_weight_P4_at3 (Nc L : ℕ) :
    gbcPathWeight (sic3GraphAt 3) Nc L sic3P₄ 0 = 0 := by
  rw [path_weight_four_stages]
  simp [gbcEdgeWeight_def, sic3NodeChannelAt_eval, show ¬ (3 ≤ 2) by decide]

private lemma sic3_weight_P5 (step Nc L : ℕ) :
    gbcPathWeight (sic3GraphAt step) Nc L sic3P₅ 0 = 192 := by
  rw [path_weight_four_stages]
  simp only [gbcEdgeWeight_def, gbcCompensatedChannel_zero_cfo, sic3NodeChannelAt_eval,
    sic3H₅, sic3H₆, sic3H₇, sic3H₈]
  rw [sic3_norm_sq_sub (by decide), sic3_norm_sq_sub (by decide), sic3_norm_sq_sub (by decide),
    sic3_norm_sq_sub (by decide), sic3_norm_sq_sub (by decide), sic3_norm_sq_sub (by decide)]
  norm_num

private lemma mwp_singleton_zero_of_lt {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p₀ : ∀ t : Fin Tp, Fin (g.Nt t)) (hp₀ : p₀ ∈ g.paths)
    (hq : ({0} : Finset ℝ).Nonempty)
    (hstrict : ∀ p ∈ g.paths, p ≠ p₀ → gbcPathWeight g Nc L p₀ 0 < gbcPathWeight g Nc L p 0) :
    gbcFindMinWeightPath g Nc L g.paths ⟨p₀, hp₀⟩ ({0} : Finset ℝ) hq = (p₀, 0) := by
  have hsp := gbcFindMinWeightPath_spec g Nc L g.paths ⟨p₀, hp₀⟩ ({0} : Finset ℝ) hq
  have hε : (gbcFindMinWeightPath g Nc L g.paths ⟨p₀, hp₀⟩ ({0} : Finset ℝ) hq).2 = 0 :=
    Finset.mem_singleton.mp hsp.2.1
  have hle := hsp.2.2 p₀ hp₀ 0 (Finset.mem_singleton_self 0)
  rw [hε] at hle
  by_contra hne
  have hpne : (gbcFindMinWeightPath g Nc L g.paths ⟨p₀, hp₀⟩ ({0} : Finset ℝ) hq).1 ≠ p₀ :=
    fun hp ↦ hne (Prod.ext hp hε)
  exact absurd hle (not_le.mpr (hstrict _ hsp.1 hpne))

/-- Path `p₅ = (H₅, H₆, H₇, H₈)` in `SIC_3.pdf` violates the validity criterion `equ-34`. -/
theorem sic3_p5_invalid (Nc L : ℕ) : ¬ gbcValidPath sic3Graph Nc L sic3P₅ 0 := by
  intro hv
  rw [gbcValidPath_def] at hv
  have h01 := hv 0 1 (by decide)
  simp only [gbcCompensatedChannel_zero_cfo, sic3Graph, sic3NodeChannelAt_eval,
    sic3H₅, sic3H₆] at h01
  rw [sic3_norm_sq_sub (by decide), sic3_norm_sq_eq, sic3_norm_sq_eq] at h01
  norm_num at h01

private noncomputable def sic3Step (prune : Bool) (g : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    Option (GbCr2RecoveredPath 8 1 4 g.Nt) × CollisionGraph 8 1 4 128 :=
  if prune then gbCr2FsfStepPrune g (by decide) Nc L q hq γc
  else gbCr2FsfStep g (by decide) Nc L q hq γc

private noncomputable def sic3Run (prune : Bool) (g : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    List (GbCr2RecoveredPath 8 1 4 g.Nt) :=
  if prune then gbCr2FsfRunPrune g (by decide) Nc L q hq γc
  else gbCr2FsfRun g (by decide) Nc L q hq γc

private lemma sic3Step_eq_some_of_valid (prune : Bool) (g : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    {p₀ : ∀ t : Fin 4, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hv : gbcValidPath g Nc L p₀ ε₀) {Hhat : Matrix (Fin 8) (Fin 1) ℂ}
    (hH : gbcAvgChannel g (by decide) Nc L p₀ ε₀ γc = Hhat)
    {nextChan : ∀ t : Fin 4, Fin (g.Nt t) → Matrix (Fin 8) (Fin 1) ℂ}
    (hChan : (gbcSicUpdate g (by decide) Nc L p₀ ε₀ γc Hhat).nodeChannel = nextChan)
    {nextPaths : Finset (∀ t : Fin 4, Fin (g.Nt t))}
    (hP0 : prune = false → ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀)
    (hP1 : prune = true → ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀ ∧
      ∀ t ∈ gbcNonCollidedSlots g (by decide) Nc L p₀ ε₀ γc, p t ≠ p₀ t) :
    sic3Step prune g Nc L q hq γc =
      (some ⟨p₀, Hhat, ε₀⟩, ⟨g.Nt, g.nodeCodeword, nextChan, nextPaths⟩) := by
  cases prune
  · exact gbCr2FsfStep_eq_some_of_valid g (by decide) Nc L q hq γc hP hm hv hH hChan (hP0 rfl)
  · exact gbCr2FsfStepPrune_eq_some_of_valid g (by decide) Nc L q hq γc hP hm hv hH hChan
      (hP1 rfl)

private lemma sic3Step_eq_none_of_invalid (prune : Bool) (g : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    {p₀ : ∀ t : Fin 4, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hinv : ¬ gbcValidPath g Nc L p₀ ε₀)
    {nextPaths : Finset (∀ t : Fin 4, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    sic3Step prune g Nc L q hq γc =
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, nextPaths⟩) := by
  cases prune
  · exact gbCr2FsfStep_eq_none_of_invalid g (by decide) Nc L q hq γc hP hm hinv hPaths
  · exact gbCr2FsfStepPrune_eq_none_of_invalid g (by decide) Nc L q hq γc hP hm hinv hPaths

private lemma sic3Run_of_not_nonempty (prune : Bool) (g : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : ¬ g.paths.Nonempty) :
    sic3Run prune g Nc L q hq γc = [] := by
  cases prune
  · exact gbCr2FsfRun_of_not_nonempty g (by decide) Nc L q hq γc hP
  · exact gbCr2FsfRunPrune_of_not_nonempty g (by decide) Nc L q hq γc hP

private lemma sic3Run_eq_cons_of_step (prune : Bool) (g g' : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    (r : GbCr2RecoveredPath 8 1 4 g.Nt) (hNt : g'.Nt = g.Nt)
    (hstep : sic3Step prune g Nc L q hq γc = (some r, g')) :
    sic3Run prune g Nc L q hq γc = r :: (hNt ▸ sic3Run prune g' Nc L q hq γc) := by
  cases prune
  · exact gbCr2FsfRun_eq_cons_of_step g g' (by decide) Nc L q hq γc hP r hNt hstep
  · exact gbCr2FsfRunPrune_eq_cons_of_step g g' (by decide) Nc L q hq γc hP r hNt hstep

private lemma sic3Run_eq_of_step_none (prune : Bool) (g g' : CollisionGraph 8 1 4 128)
    (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    (hNt : g'.Nt = g.Nt)
    (hstep : sic3Step prune g Nc L q hq γc = (none, g')) :
    sic3Run prune g Nc L q hq γc = hNt ▸ sic3Run prune g' Nc L q hq γc := by
  cases prune
  · exact gbCr2FsfRun_eq_of_step_none g g' (by decide) Nc L q hq γc hP hNt hstep
  · exact gbCr2FsfRunPrune_eq_of_step_none g g' (by decide) Nc L q hq γc hP hNt hstep

private lemma sic3_steps (prune : Bool) (Nc L : ℕ) :
    let q : Finset ℝ := {0}
    let hq : q.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    sic3Step prune (sic3GraphAt 0) Nc L q hq (1 / 2) =
      (some ⟨sic3P₁, sic3H₁, 0⟩, sic3GraphAt 1) ∧
    sic3Step prune (sic3GraphAt 1) Nc L q hq (1 / 2) =
      (some ⟨sic3P₂, sic3H₂, 0⟩, sic3GraphAt 2) ∧
    sic3Step prune (sic3GraphAt 2) Nc L q hq (1 / 2) =
      (some ⟨sic3P₃, sic3H₃, 0⟩, sic3GraphAt 3) ∧
    sic3Step prune (sic3GraphAt 3) Nc L q hq (1 / 2) =
      (some ⟨sic3P₄, sic3H₄, 0⟩, sic3GraphAt 4) ∧
    sic3Step prune (sic3GraphAt 4) Nc L q hq (1 / 2) =
      (none, sic3GraphAt 5) := by
  intro q hq
  have hd := sic3_pairwise_distinct
  have hm0 : gbcFindMinWeightPath (sic3GraphAt 0) Nc L (sic3GraphAt 0).paths
      ⟨sic3P₁, by simp [sic3PathsAt]⟩ q hq = (sic3P₁, 0) :=
    mwp_singleton_zero_of_lt (sic3GraphAt 0) Nc L sic3P₁ (by simp [sic3PathsAt]) hq
        fun p hp hne ↦ by
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · linarith [sic3_weight_P1 Nc L, sic3_weight_P2 0 Nc L (by decide)]
      · linarith [sic3_weight_P1 Nc L, sic3_weight_P3_at01 0 Nc L (by decide) (by decide)]
      · linarith [sic3_weight_P1 Nc L, sic3_weight_P4_le2 0 Nc L (by decide)]
      · linarith [sic3_weight_P1 Nc L, sic3_weight_P5 0 Nc L]
  have hm1 : gbcFindMinWeightPath (sic3GraphAt 1) Nc L (sic3GraphAt 1).paths
      ⟨sic3P₂, by simp [sic3PathsAt]⟩ q hq = (sic3P₂, 0) :=
    mwp_singleton_zero_of_lt (sic3GraphAt 1) Nc L sic3P₂ (by simp [sic3PathsAt]) hq
        fun p hp hne ↦ by
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · linarith [sic3_weight_P2 1 Nc L (by decide),
          sic3_weight_P3_at01 1 Nc L (by decide) (by decide)]
      · linarith [sic3_weight_P2 1 Nc L (by decide), sic3_weight_P4_le2 1 Nc L (by decide)]
      · linarith [sic3_weight_P2 1 Nc L (by decide), sic3_weight_P5 1 Nc L]
  have hm2 : gbcFindMinWeightPath (sic3GraphAt 2) Nc L (sic3GraphAt 2).paths
      ⟨sic3P₃, by simp [sic3PathsAt]⟩ q hq = (sic3P₃, 0) :=
    mwp_singleton_zero_of_lt (sic3GraphAt 2) Nc L sic3P₃ (by simp [sic3PathsAt]) hq
        fun p hp hne ↦ by
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact absurd rfl hne
      · linarith [sic3_weight_P3_at2 Nc L, sic3_weight_P4_le2 2 Nc L (by decide)]
      · linarith [sic3_weight_P3_at2 Nc L, sic3_weight_P5 2 Nc L]
  have hm3 : gbcFindMinWeightPath (sic3GraphAt 3) Nc L (sic3GraphAt 3).paths
      ⟨sic3P₄, by simp [sic3PathsAt]⟩ q hq = (sic3P₄, 0) :=
    mwp_singleton_zero_of_lt (sic3GraphAt 3) Nc L sic3P₄ (by simp [sic3PathsAt]) hq
        fun p hp hne ↦ by
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact absurd rfl hne
      · linarith [sic3_weight_P4_at3 Nc L, sic3_weight_P5 3 Nc L]
  have hm4 : gbcFindMinWeightPath (sic3GraphAt 4) Nc L (sic3GraphAt 4).paths
      ⟨sic3P₅, by simp [sic3PathsAt]⟩ q hq = (sic3P₅, 0) := by
    have hsp := gbcFindMinWeightPath_spec (sic3GraphAt 4) Nc L (sic3GraphAt 4).paths
      ⟨sic3P₅, by simp [sic3PathsAt]⟩ q hq
    exact Prod.ext (by simpa [sic3GraphAt, sic3PathsAt] using hsp.1)
      (Finset.mem_singleton.mp hsp.2.1)
  have hstep0 : sic3Step prune (sic3GraphAt 0) Nc L q hq (1 / 2) =
      (some ⟨sic3P₁, sic3H₁, 0⟩, sic3GraphAt 1) := by
    have hrec := gbcExactRecovery_of_collisionFree (sic3GraphAt 0) (by decide) Nc L sic3P₁ 0
      (1 / 2) (by norm_num) sic3H₁ (sic3Chan_ne_zero one_ne_zero) (fun t ↦ by
        fin_cases t <;> simp [sic3NodeChannelAt_eval])
    have hchan : (gbcSicUpdate (sic3GraphAt 0) (by decide) Nc L sic3P₁ 0
        (1 / 2) sic3H₁).nodeChannel = sic3NodeChannelAt 1 := by
      refine funext fun t ↦ funext fun (v : Fin ((sic3GraphAt 0).Nt t)) ↦ ?_
      rw [gbcSicUpdate_nodeChannel_apply, hrec.2.2.2.1]
      fin_cases t <;> dsimp only [sic3GraphAt, sic3Nt] at v <;> fin_cases v <;> rfl
    refine sic3Step_eq_some_of_valid prune (sic3GraphAt 0) Nc L q hq (1 / 2)
      ⟨sic3P₁, by simp [sic3PathsAt]⟩ hm0 hrec.2.2.1 hrec.2.2.2.2 hchan
      (fun _ p ↦ ?_) (fun _ p ↦ ?_)
    · simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hp ↦ ⟨Or.inr hp, by rcases hp with rfl | rfl | rfl | rfl <;>
        [exact hd.1.symm; exact hd.2.1.symm; exact hd.2.2.1.symm; exact hd.2.2.2.1.symm]⟩,
        fun ⟨hp, hne⟩ ↦ hp.resolve_left hne⟩
    · rw [hrec.2.2.2.1]
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_univ, forall_true_left]
      refine ⟨fun hp ↦ ?_, fun ⟨hp, hne, _⟩ ↦ ?_⟩
      · rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), hd.1.symm, fun t he ↦ by
            have hv := congrArg Fin.val he; fin_cases t <;> simp [sic3P_vals] at hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hd.2.1.symm, fun t he ↦ by
            have hv := congrArg Fin.val he; fin_cases t <;> simp [sic3P_vals] at hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hd.2.2.1.symm, fun t he ↦ by
            have hv := congrArg Fin.val he; fin_cases t <;> simp [sic3P_vals] at hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hd.2.2.2.1.symm, fun t he ↦ by
            have hv := congrArg Fin.val he; fin_cases t <;> simp [sic3P_vals] at hv⟩
      · rcases hp with rfl | hp
        · exact absurd rfl hne
        · exact hp
  have hstep1 : sic3Step prune (sic3GraphAt 1) Nc L q hq (1 / 2) =
      (some ⟨sic3P₂, sic3H₂, 0⟩, sic3GraphAt 2) := by
    have hv2 : gbcValidPath (sic3GraphAt 1) Nc L sic3P₂ 0 := by
      rw [gbcValidPath_def]; intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals
        simp only [gbcCompensatedChannel_zero_cfo, sic3GraphAt, sic3NodeChannelAt, sic3P₂,
          path4Nat, ite_eq_left (show (1 ≤ 1) by decide)]
        norm_num [show (sic3H₂ + sic3H₃) - sic3H₂ = sic3H₃ by abel,
          show sic3H₂ - (sic3H₂ + sic3H₃) = -sic3H₃ by abel, norm_neg,
          sic3H₂, sic3H₃, sic3_norm_sq_eq, sic3_norm_sq_add]
    have hrec := gbcSicRecovery_of_partiallyCollided (sic3GraphAt 1) (by decide) Nc L sic3P₂ 0
      (1 / 2) (by norm_num) {1, 2, 3} ⟨1, by simp⟩ sic3H₂ (fun _ ↦ sic3H₃)
      (fun t ht ↦ by fin_cases t <;> simp_all [sic3NodeChannelAt_eval])
      (fun t ht ↦ by fin_cases t <;> simp_all [sic3NodeChannelAt_eval])
      (fun t _ ↦ by rw [sic3H₂, sic3H₃, sic3_norm_sq_eq, sic3_norm_sq_add (by decide)]; norm_num)
      (fun t _ ↦ by rw [sic3H₃, sic3_norm_sq_eq]; norm_num)
    have hchan : (gbcSicUpdate (sic3GraphAt 1) (by decide) Nc L sic3P₂ 0
        (1 / 2) sic3H₂).nodeChannel = sic3NodeChannelAt 2 := by
      refine funext fun t ↦ funext fun (v : Fin ((sic3GraphAt 1).Nt t)) ↦ ?_
      by_cases hv : v = sic3P₂ t
      · subst hv; fin_cases t
        · exact (hrec.2.2.1 0 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₂, path4Nat])
        · exact (hrec.2.2.2.1 1 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₂, path4Nat])
        · exact (hrec.2.2.2.1 2 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₂, path4Nat])
        · exact (hrec.2.2.2.1 3 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₂, path4Nat])
      · refine (hrec.2.2.2.2 t v hv).trans ?_
        fin_cases t <;> dsimp only [sic3GraphAt, sic3Nt] at v <;> fin_cases v
        all_goals first | exact absurd rfl hv | simp [sic3NodeChannelAt]
    refine sic3Step_eq_some_of_valid prune (sic3GraphAt 1) Nc L q hq (1 / 2)
      ⟨sic3P₂, by simp [sic3PathsAt]⟩ hm1 hv2 hrec.2.1 hchan (fun _ p ↦ ?_) (fun _ p ↦ ?_)
    · simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hp ↦ ⟨Or.inr hp, by rcases hp with rfl | rfl | rfl <;>
        [exact hd.2.2.2.2.1.symm; exact hd.2.2.2.2.2.1.symm; exact hd.2.2.2.2.2.2.1.symm]⟩,
        fun ⟨hp, hne⟩ ↦ hp.resolve_left hne⟩
    · rw [hrec.1]
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hp ↦ ?_, fun ⟨hp, hne, _⟩ ↦ ?_⟩
      · rcases hp with rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), hd.2.2.2.2.1.symm, fun t ht he ↦ by
            have hv := congrArg Fin.val he
            fin_cases t <;> simp [sic3P₂, sic3P₃, path4Nat] at ht hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hd.2.2.2.2.2.1.symm, fun t ht he ↦ by
            have hv := congrArg Fin.val he
            fin_cases t <;> simp [sic3P₂, sic3P₄, path4Nat] at ht hv⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hd.2.2.2.2.2.2.1.symm, fun t ht he ↦ by
            have hv := congrArg Fin.val he
            fin_cases t <;> simp [sic3P₂, sic3P₅, path4Nat] at ht hv⟩
      · rcases hp with rfl | hp
        · exact absurd rfl hne
        · exact hp
  have hstep2 : sic3Step prune (sic3GraphAt 2) Nc L q hq (1 / 2) =
      (some ⟨sic3P₃, sic3H₃, 0⟩, sic3GraphAt 3) := by
    have hv3 : gbcValidPath (sic3GraphAt 2) Nc L sic3P₃ 0 := by
      rw [gbcValidPath_def]; intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals
        simp only [gbcCompensatedChannel_zero_cfo, sic3GraphAt, sic3NodeChannelAt, sic3P₃,
          path4Nat, ite_eq_right (show ¬ (2 ≤ 1) by decide),
          ite_eq_left (show (2 ≤ 2) by decide)]
        norm_num [show (sic3H₃ + sic3H₄) - sic3H₃ = sic3H₄ by abel,
          show sic3H₃ - (sic3H₃ + sic3H₄) = -sic3H₄ by abel, norm_neg,
          sic3H₃, sic3H₄, sic3_norm_sq_eq, sic3_norm_sq_add]
    have hrec := gbcSicRecovery_of_partiallyCollided (sic3GraphAt 2) (by decide) Nc L sic3P₃ 0
      (1 / 2) (by norm_num) {0, 2} ⟨0, by simp⟩ sic3H₃ (fun _ ↦ sic3H₄)
      (fun t ht ↦ by fin_cases t <;> simp_all [sic3NodeChannelAt_eval])
      (fun t ht ↦ by fin_cases t <;> simp_all [sic3NodeChannelAt_eval])
      (fun t _ ↦ by rw [sic3H₃, sic3H₄, sic3_norm_sq_eq, sic3_norm_sq_add (by decide)]; norm_num)
      (fun t _ ↦ by rw [sic3H₄, sic3_norm_sq_eq]; norm_num)
    have hchan : (gbcSicUpdate (sic3GraphAt 2) (by decide) Nc L sic3P₃ 0
        (1 / 2) sic3H₃).nodeChannel = sic3NodeChannelAt 3 := by
      refine funext fun t ↦ funext fun (v : Fin ((sic3GraphAt 2).Nt t)) ↦ ?_
      by_cases hv : v = sic3P₃ t
      · subst hv; fin_cases t
        · exact (hrec.2.2.2.1 0 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₃, path4Nat])
        · exact (hrec.2.2.1 1 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₃, path4Nat])
        · exact (hrec.2.2.2.1 2 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₃, path4Nat])
        · exact (hrec.2.2.1 3 (by simp)).trans (by simp [sic3NodeChannelAt, sic3P₃, path4Nat])
      · refine (hrec.2.2.2.2 t v hv).trans ?_
        fin_cases t <;> dsimp only [sic3GraphAt, sic3Nt] at v <;> fin_cases v
        all_goals first | exact absurd rfl hv | simp [sic3NodeChannelAt]
    refine sic3Step_eq_some_of_valid prune (sic3GraphAt 2) Nc L q hq (1 / 2)
      ⟨sic3P₃, by simp [sic3PathsAt]⟩ hm2 hv3 hrec.2.1 hchan (fun _ p ↦ ?_) (fun _ p ↦ ?_)
    · simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hp ↦ ⟨Or.inr hp, by rcases hp with rfl | rfl <;>
        [exact hd.2.2.2.2.2.2.2.1.symm; exact hd.2.2.2.2.2.2.2.2.1.symm]⟩,
        fun ⟨hp, hne⟩ ↦ hp.resolve_left hne⟩
    · rw [hrec.1]
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hp ↦ ?_, fun ⟨hp, hne, _⟩ ↦ ?_⟩
      · rcases hp with rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), hd.2.2.2.2.2.2.2.1.symm, fun t ht he ↦ by
            have hv := congrArg Fin.val he
            fin_cases t <;> simp [sic3P₃, sic3P₄, path4Nat] at ht hv⟩
        · exact ⟨Or.inr (Or.inr rfl), hd.2.2.2.2.2.2.2.2.1.symm, fun t ht he ↦ by
            have hv := congrArg Fin.val he
            fin_cases t <;> simp [sic3P₃, sic3P₅, path4Nat] at ht hv⟩
      · rcases hp with rfl | hp
        · exact absurd rfl hne
        · exact hp
  have hstep3 : sic3Step prune (sic3GraphAt 3) Nc L q hq (1 / 2) =
      (some ⟨sic3P₄, sic3H₄, 0⟩, sic3GraphAt 4) := by
    have hrec := gbcExactRecovery_of_collisionFree (sic3GraphAt 3) (by decide) Nc L sic3P₄ 0
      (1 / 2) (by norm_num) sic3H₄ (sic3Chan_ne_zero one_ne_zero) (fun t ↦ by
        fin_cases t <;> simp [sic3NodeChannelAt_eval])
    have hchan : (gbcSicUpdate (sic3GraphAt 3) (by decide) Nc L sic3P₄ 0
        (1 / 2) sic3H₄).nodeChannel = sic3NodeChannelAt 4 := by
      refine funext fun t ↦ funext fun (v : Fin ((sic3GraphAt 3).Nt t)) ↦ ?_
      rw [gbcSicUpdate_nodeChannel_apply, hrec.2.2.2.1]
      fin_cases t <;> dsimp only [sic3GraphAt, sic3Nt] at v <;> fin_cases v <;> rfl
    refine sic3Step_eq_some_of_valid prune (sic3GraphAt 3) Nc L q hq (1 / 2)
      ⟨sic3P₄, by simp [sic3PathsAt]⟩ hm3 hrec.2.2.1 hrec.2.2.2.2 hchan
      (fun _ p ↦ ?_) (fun _ p ↦ ?_)
    · simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hp ↦ ⟨Or.inr hp, by subst hp; exact hd.2.2.2.2.2.2.2.2.2.symm⟩,
        fun ⟨hp, hne⟩ ↦ hp.resolve_left hne⟩
    · rw [hrec.2.2.2.1]
      simp only [sic3GraphAt, sic3PathsAt, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_univ, forall_true_left]
      refine ⟨fun hp ↦ ?_, fun ⟨hp, hne, _⟩ ↦ ?_⟩
      · subst hp
        exact ⟨Or.inr rfl, hd.2.2.2.2.2.2.2.2.2.symm, fun t he ↦ by
          have hv := congrArg Fin.val he; fin_cases t <;> simp [sic3P_vals] at hv⟩
      · rcases hp with rfl | hp
        · exact absurd rfl hne
        · exact hp
  have hstep4 : sic3Step prune (sic3GraphAt 4) Nc L q hq (1 / 2) =
      (none, sic3GraphAt 5) := by
    have hinv5 : ¬ gbcValidPath (sic3GraphAt 4) Nc L sic3P₅ 0 := by
      intro hv; rw [gbcValidPath_def] at hv; have h01 := hv 0 1 (by decide)
      simp only [gbcCompensatedChannel_zero_cfo, sic3GraphAt, sic3NodeChannelAt_eval,
        sic3H₅, sic3H₆] at h01
      rw [sic3_norm_sq_sub (by decide), sic3_norm_sq_eq, sic3_norm_sq_eq] at h01
      norm_num at h01
    refine sic3Step_eq_none_of_invalid prune (sic3GraphAt 4) Nc L q hq (1 / 2)
      ⟨sic3P₅, by simp [sic3PathsAt]⟩ hm4 hinv5 fun p ↦ ?_
    simp [sic3GraphAt, sic3PathsAt]
  exact ⟨hstep0, hstep1, hstep2, hstep3, hstep4⟩

private lemma sic3_run_aux (prune : Bool) (Nc L : ℕ) :
    sic3Run prune (sic3GraphAt 0) Nc L ({0} : Finset ℝ)
        ⟨0, Finset.mem_singleton_self 0⟩ (1 / 2 : ℝ) =
      [⟨sic3P₁, sic3H₁, 0⟩, ⟨sic3P₂, sic3H₂, 0⟩, ⟨sic3P₃, sic3H₃, 0⟩, ⟨sic3P₄, sic3H₄, 0⟩] := by
  have hs := sic3_steps prune Nc L
  rw [sic3Run_eq_cons_of_step prune (sic3GraphAt 0) (sic3GraphAt 1) Nc L _ _ (1 / 2)
    ⟨sic3P₁, by simp [sic3PathsAt]⟩ _ rfl hs.1]
  rw [sic3Run_eq_cons_of_step prune (sic3GraphAt 1) (sic3GraphAt 2) Nc L _ _ (1 / 2)
    ⟨sic3P₂, by simp [sic3PathsAt]⟩ _ rfl hs.2.1]
  rw [sic3Run_eq_cons_of_step prune (sic3GraphAt 2) (sic3GraphAt 3) Nc L _ _ (1 / 2)
    ⟨sic3P₃, by simp [sic3PathsAt]⟩ _ rfl hs.2.2.1]
  rw [sic3Run_eq_cons_of_step prune (sic3GraphAt 3) (sic3GraphAt 4) Nc L _ _ (1 / 2)
    ⟨sic3P₄, by simp [sic3PathsAt]⟩ _ rfl hs.2.2.2.1]
  rw [sic3Run_eq_of_step_none prune (sic3GraphAt 4) (sic3GraphAt 5) Nc L _ _ (1 / 2)
    ⟨sic3P₅, by simp [sic3PathsAt]⟩ rfl hs.2.2.2.2]
  rw [sic3Run_of_not_nonempty prune (sic3GraphAt 5) Nc L ({0} : Finset ℝ)
    ⟨0, Finset.mem_singleton_self 0⟩ (1 / 2) (by simp [sic3GraphAt, sic3PathsAt])]

/-- Exact 4-stage execution theorem for `figure/SIC_3.pdf` (`pic-5`): `gbCr2FsfRun` on
`sic3Graph` recovers `[p₁, p₂, p₃, p₄]` with channels `[H₁, H₂, H₃, H₄]` and discards `p₅`. -/
theorem sic3_gbCr2FsfRun_eq (Nc L : ℕ) :
    gbCr2FsfRun sic3Graph (by decide) Nc L ({0} : Finset ℝ)
        ⟨0, Finset.mem_singleton_self 0⟩ (1 / 2 : ℝ) =
      [⟨sic3P₁, sic3H₁, 0⟩, ⟨sic3P₂, sic3H₂, 0⟩, ⟨sic3P₃, sic3H₃, 0⟩, ⟨sic3P₄, sic3H₄, 0⟩] :=
  sic3_run_aux false Nc L

/-- Exact 4-stage execution theorem for the pruning variant `gbCr2FsfRunPrune` (`main.tex:369`)
on `figure/SIC_3.pdf` (`pic-5`): yields the identical `[p₁, p₂, p₃, p₄]` recovery sequence. -/
theorem sic3_gbCr2FsfRunPrune_eq (Nc L : ℕ) :
    gbCr2FsfRunPrune sic3Graph (by decide) Nc L ({0} : Finset ℝ)
        ⟨0, Finset.mem_singleton_self 0⟩ (1 / 2 : ℝ) =
      [⟨sic3P₁, sic3H₁, 0⟩, ⟨sic3P₂, sic3H₂, 0⟩, ⟨sic3P₃, sic3H₃, 0⟩, ⟨sic3P₄, sic3H₄, 0⟩] :=
  sic3_run_aux true Nc L

/-! ### Part 2: `node_graph.pdf` (`pic-3`) Non-Vacuity Witness -/

/-- Node counts `[3, 5, 5, 5]` for the 4-stage, `K_a = 6` graph in `figure/node_graph.pdf`
(`pic-3`). -/
@[expose] def pic3Nt : Fin 4 → ℕ := ![3, 5, 5, 5]

/-- Valid path 0 in `figure/node_graph.pdf` (`pic-3`). -/
def pic3P0 : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 0 1 1 0 (by decide) (by decide) (by decide) (by decide)

/-- Valid path 1 in `figure/node_graph.pdf` (`pic-3`). -/
def pic3P1 : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 0 3 3 2 (by decide) (by decide) (by decide) (by decide)

/-- Valid path 2 in `figure/node_graph.pdf` (`pic-3`). -/
def pic3P2 : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 1 0 0 1 (by decide) (by decide) (by decide) (by decide)

/-- Valid path 3 in `figure/node_graph.pdf` (`pic-3`). -/
def pic3P3 : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 1 2 2 0 (by decide) (by decide) (by decide) (by decide)

/-- Valid path 4 in `figure/node_graph.pdf` (`pic-3`). -/
def pic3P4 : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 1 4 1 3 (by decide) (by decide) (by decide) (by decide)

/-- Valid path 5 in `figure/node_graph.pdf` (`pic-3`). -/
def pic3P5 : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 2 2 4 4 (by decide) (by decide) (by decide) (by decide)

/-- Invalid spliced candidate path in `figure/node_graph.pdf` (`pic-3`) with nonzero weight. -/
def pic3InvalidP : ∀ t : Fin 4, Fin (pic3Nt t) :=
  path4Nat 0 2 1 2 (by decide) (by decide) (by decide) (by decide)

/-- Node channel table for `figure/node_graph.pdf` (`pic-3`). -/
def pic3NodeChannel (t : Fin 4) (v : Fin (pic3Nt t)) : Matrix (Fin 8) (Fin 1) ℂ :=
  match (t : ℕ), (v : ℕ) with
  | 0, 0 => sic3Chan 0 2 + sic3Chan 1 1
  | 0, 1 => sic3Chan 2 1 + sic3Chan 3 1 + sic3Chan 4 1
  | 0, 2 => sic3Chan 5 1
  | 1, 0 => sic3Chan 2 1
  | 1, 1 => sic3Chan 0 2
  | 1, 2 => sic3Chan 3 1 + sic3Chan 5 1
  | 1, 3 => sic3Chan 1 1
  | 1, 4 => sic3Chan 4 1
  | 2, 0 => sic3Chan 2 1
  | 2, 1 => sic3Chan 0 2 + sic3Chan 4 1
  | 2, 2 => sic3Chan 3 1
  | 2, 3 => sic3Chan 1 1
  | 2, 4 => sic3Chan 5 1
  | 3, 0 => sic3Chan 0 2 + sic3Chan 3 1
  | 3, 1 => sic3Chan 2 1
  | 3, 2 => sic3Chan 1 1
  | 3, 3 => sic3Chan 4 1
  | _, _ => sic3Chan 5 1

/-- Node codeword map for `figure/node_graph.pdf` (`pic-3`). -/
def pic3Codeword (t : Fin 4) (v : Fin (pic3Nt t)) : Fin 128 :=
  ⟨(v : ℕ), by fin_cases t <;> exact lt_trans v.isLt (by decide)⟩

/-- Candidate valid path set (`K_a = 6`) for `figure/node_graph.pdf` (`pic-3`). -/
def pic3Paths : Finset (∀ t : Fin 4, Fin (pic3Nt t)) :=
  {pic3P0, pic3P1, pic3P2, pic3P3, pic3P4, pic3P5}

/-- Concrete 4-stage `K_a = 6` graph witness instantiating `figure/node_graph.pdf` (`pic-3`)
with 6 valid paths (`(4).choose 2 = 6` edges per path) and collided nodes `v_{1,1}`, `v_{1,2}`,
`v_{2,3}`, `v_{3,2}`, `v_{4,1}`. -/
@[reducible, expose] def pic3Graph : CollisionGraph 8 1 4 128 where
  Nt := pic3Nt
  nodeCodeword := pic3Codeword
  nodeChannel := pic3NodeChannel
  paths := pic3Paths

/-- Non-vacuity witness for `figure/node_graph.pdf` (`pic-3`): `K_a = 6` paths, `Tp = 4` stages,
`C_4^2 = 6` edges per path, `{v_{1,1}, v_{2,2}, v_{3,2}, v_{4,1}} ∈ \mathcal{P}`, and
`{v_{1,1}, v_{2,1}, v_{3,1}, v_{4,1}} ∉ \mathcal{P}` (`main.tex:312`). -/
theorem pic3_witness :
    pic3Graph.paths.card = 6 ∧
      ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij ↦ ij.1 < ij.2)).card = 6 ∧
      (path4Nat 0 1 1 0 (by decide) (by decide) (by decide) (by decide) :
        ∀ t : Fin 4, Fin (pic3Graph.Nt t)) ∈ pic3Graph.paths ∧
      (path4Nat 0 0 0 0 (by decide) (by decide) (by decide) (by decide) :
        ∀ t : Fin 4, Fin (pic3Graph.Nt t)) ∉ pic3Graph.paths ∧
      gbcValidPath pic3Graph 2048 72 pic3P0 0 ∧
      0 < gbcPathWeight pic3Graph 2048 72 pic3InvalidP 0 := by
  have hv0 : (pic3P0 0 : ℕ) = 0 ∧ (pic3P0 1 : ℕ) = 1 ∧
      (pic3P0 2 : ℕ) = 1 ∧ (pic3P0 3 : ℕ) = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hv1 : (pic3P1 0 : ℕ) = 0 ∧ (pic3P1 1 : ℕ) = 3 ∧
      (pic3P1 2 : ℕ) = 3 ∧ (pic3P1 3 : ℕ) = 2 := ⟨rfl, rfl, rfl, rfl⟩
  have hv2 : (pic3P2 0 : ℕ) = 1 ∧ (pic3P2 1 : ℕ) = 0 ∧
      (pic3P2 2 : ℕ) = 0 ∧ (pic3P2 3 : ℕ) = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hv3 : (pic3P3 0 : ℕ) = 1 ∧ (pic3P3 1 : ℕ) = 2 ∧
      (pic3P3 2 : ℕ) = 2 ∧ (pic3P3 3 : ℕ) = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hv4 : (pic3P4 0 : ℕ) = 1 ∧ (pic3P4 1 : ℕ) = 4 ∧
      (pic3P4 2 : ℕ) = 1 ∧ (pic3P4 3 : ℕ) = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hv5 : (pic3P5 0 : ℕ) = 2 ∧ (pic3P5 1 : ℕ) = 2 ∧
      (pic3P5 2 : ℕ) = 4 ∧ (pic3P5 3 : ℕ) = 4 := ⟨rfl, rfl, rfl, rfl⟩
  have hcard : pic3Graph.paths.card = 6 := by
    change ({pic3P0, pic3P1, pic3P2, pic3P3, pic3P4, pic3P5} :
        Finset (∀ t : Fin 4, Fin (pic3Nt t))).card = 6
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨path4_ne_of_val_ne 1 (by omega), path4_ne_of_val_ne 0 (by omega),
        path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega),
        path4_ne_of_val_ne 0 (by omega)⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega),
        path4_ne_of_val_ne 0 (by omega), path4_ne_of_val_ne 0 (by omega)⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨path4_ne_of_val_ne 1 (by omega), path4_ne_of_val_ne 1 (by omega),
        path4_ne_of_val_ne 0 (by omega)⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨path4_ne_of_val_ne 1 (by omega), path4_ne_of_val_ne 0 (by omega)⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact path4_ne_of_val_ne 0 (by omega))]
    rw [Finset.card_singleton]
  have hedges : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij ↦ ij.1 < ij.2)).card = 6 :=
    (card_strictPairs_eq_choose 4).trans (by decide)
  have hmem : (path4Nat 0 1 1 0 (by decide) (by decide) (by decide) (by decide) :
      ∀ t : Fin 4, Fin (pic3Graph.Nt t)) ∈ pic3Graph.paths := by
    change pic3P0 ∈ pic3Paths; simp [pic3Paths]
  have hnmem : (path4Nat 0 0 0 0 (by decide) (by decide) (by decide) (by decide) :
      ∀ t : Fin 4, Fin (pic3Graph.Nt t)) ∉ pic3Graph.paths := by
    change path4Nat 0 0 0 0 (by decide) (by decide) (by decide) (by decide) ∉ pic3Paths
    simp only [pic3Paths, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨path4_ne_of_val_ne 1 (by simp [path4Nat, hv0]),
      path4_ne_of_val_ne 1 (by simp [path4Nat, hv1]),
      path4_ne_of_val_ne 0 (by simp [path4Nat, hv2]),
      path4_ne_of_val_ne 0 (by simp [path4Nat, hv3]),
      path4_ne_of_val_ne 0 (by simp [path4Nat, hv4]),
      path4_ne_of_val_ne 0 (by simp [path4Nat, hv5])⟩
  have hv0_valid : gbcValidPath pic3Graph 2048 72 pic3P0 0 := by
    have hsub (a b c : Matrix (Fin 8) (Fin 1) ℂ) : (a + b) - (a + c) = b - c := by abel
    have hsubl (a b : Matrix (Fin 8) (Fin 1) ℂ) : a - (a + b) = -b := by abel
    have hsubr (a b : Matrix (Fin 8) (Fin 1) ℂ) : (a + b) - a = b := by abel
    rw [gbcValidPath_def]; intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp only [gbcCompensatedChannel_zero_cfo, pic3Graph, pic3NodeChannel, pic3P0, path4Nat,
        hsub, hsubl, hsubr, norm_neg]
      norm_num [sic3_norm_sq_eq, sic3_norm_sq_add, sic3_norm_sq_sub]
  have hinv_pos : 0 < gbcPathWeight pic3Graph 2048 72 pic3InvalidP 0 := by
    rw [path_weight_four_stages]
    have hge0 := gbcEdgeWeight_nonneg pic3Graph 2048 72 pic3InvalidP 0 0 1
    have hge1 := gbcEdgeWeight_nonneg pic3Graph 2048 72 pic3InvalidP 0 0 2
    have hge2 := gbcEdgeWeight_nonneg pic3Graph 2048 72 pic3InvalidP 0 0 3
    have hge3 := gbcEdgeWeight_nonneg pic3Graph 2048 72 pic3InvalidP 0 1 2
    have hge4 := gbcEdgeWeight_nonneg pic3Graph 2048 72 pic3InvalidP 0 1 3
    have hgt5 : 0 < gbcEdgeWeight pic3Graph 2048 72 pic3InvalidP 0 2 3 := by
      rw [gbcEdgeWeight_def, gbcCompensatedChannel_zero_cfo, gbcCompensatedChannel_zero_cfo]
      have hc2 : pic3Graph.nodeChannel 2 (pic3InvalidP 2) = sic3Chan 0 2 + sic3Chan 4 1 := rfl
      have hc3 : pic3Graph.nodeChannel 3 (pic3InvalidP 3) = sic3Chan 1 1 := rfl
      rw [hc2, hc3, sic3_norm_sq_add_sub_one (by decide) (by decide) (by decide)]
      norm_num
    linarith
  exact ⟨hcard, hedges, hmem, hnmem, hv0_valid, hinv_pos⟩

end Papers.arxiv_2405_11883
