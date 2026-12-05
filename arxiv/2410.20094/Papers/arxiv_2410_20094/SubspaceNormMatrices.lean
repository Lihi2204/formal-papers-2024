module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.LinearAlgebra
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.SubspaceMatrices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Subspace Matrices

Formalization of Section 5.5 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.subspaceMatL1Val`: the closed-form `ℓ₁` norm `‖J_r^{n, m, ℓ}‖₁`.
* `Papers.arxiv_2410_20094.normSubspaceMat`, `normSubspaceLinMat` (`def:J-bar`): normalized
  subspace matrices `J̄_r^{n, m, ℓ}` and `J̄_φ^{n, m, ℓ}`.
* `Papers.arxiv_2410_20094.normSubspaceLambda`, `normSubspaceLambdaPhi` (`def:Lambda-bar`):
  normalized spectral functions `Λ̄_r^{n, m, ℓ}(k)` and `Λ̄_φ^{n, m, ℓ}(k)`.

## Main results

* `lem:J-bar-metric` (`sum_normSubspaceLinMat_of_inter_dim`,
  `sum_abs_normSubspaceLinMat_of_inter_dim`, `l1Norm_normSubspaceLinMat`).
* `thm:J-bar-singular-values` (`normSubspaceLinMat_singularValues_eq`,
  `specNorm_normSubspaceLinMat_le`).
* `lem:Lambda-r-bar` (`normSubspaceLambda_poly`, `abs_normSubspaceLambda_le`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 5.5: Normalized subspace matrices -/

section NormalizedSubspaceMatrices

/-- Closed-form `ℓ₁` norm value
`q^{(m - r)(ℓ - r)} \binom{n - m}{ℓ - r}_q \binom{m}{r}_q \binom{n}{m}_q`
of `J_r^{n, m, ℓ}`. -/
noncomputable def subspaceMatL1Val (q : ℝ) (n m ℓ r : ℕ) : ℝ :=
  q ^ ((m - r) * (ℓ - r)) * qBinom q ((n : ℤ) - m) ((ℓ : ℤ) - r) *
    qBinom q m r * qBinom q n m

/-- `l1Norm (subspaceMat F n m ℓ r) = subspaceMatL1Val (Fintype.card F) n m ℓ r`. -/
theorem l1Norm_subspaceMat_eq_val (F : Type*) [Field F] [Fintype F] {n m ℓ r : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)] :
    l1Norm (subspaceMat F n m ℓ r) = subspaceMatL1Val (Fintype.card F) n m ℓ r :=
  l1Norm_subspaceMat F

/-- Positivity of `subspaceMatL1Val q n m ℓ r` for `q > 1`, `m + ℓ ≤ n`, and `r ≤ min m ℓ`. -/
theorem subspaceMatL1Val_pos {q : ℝ} (hq : 1 < q) {n m ℓ r : ℕ}
    (hmn : m + ℓ ≤ n) (hr : r ≤ min m ℓ) :
    0 < subspaceMatL1Val q n m ℓ r := by
  have hq0 : 0 < q := by linarith
  unfold subspaceMatL1Val
  exact mul_pos (mul_pos (mul_pos (pow_pos hq0 _) (qBinom_pos hq (by omega) (by omega)))
    (qBinom_pos hq (by omega) (by omega))) (qBinom_pos hq (by omega) (by omega))

/-- Symmetry of `subspaceMatL1Val` in `(m, ℓ)` over any finite field `F`
(from `‖J_rᵀ‖₁ = ‖J_r‖₁`). -/
theorem subspaceMatL1Val_symm (F : Type*) [Field F] [Fintype F] (n m ℓ r : ℕ) :
    subspaceMatL1Val (Fintype.card F) n m ℓ r = subspaceMatL1Val (Fintype.card F) n ℓ m r := by
  let := subspaceFintype F n m
  let := subspaceFintype F n ℓ
  rw [← l1Norm_subspaceMat_eq_val F, ← l1Norm_subspaceMat_eq_val F, ← subspaceMat_transpose]
  simp only [l1Norm_eq_sum, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- **Normalized subspace indicator matrix** `J̄_r^{F, n, m, ℓ} = ‖J_r‖₁⁻¹ J_r`
(`def:J-bar`, `eq:Jr-bar`, `ff-rank.tex:4867`). -/
noncomputable def normSubspaceMat (F : Type*) [Field F] [Fintype F] (n m ℓ r : ℕ) :
    Matrix (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) ℝ :=
  (subspaceMatL1Val (Fintype.card F) n m ℓ r)⁻¹ • subspaceMat F n m ℓ r

/-- **Normalized subspace matrix** `J̄_φ^{F, n, m, ℓ} = ∑_{r=0}^{min(m, ℓ)} φ(r) J̄_r`
(`def:J-bar`, `eq:J-phi-bar`, `ff-rank.tex:4871`). -/
noncomputable def normSubspaceLinMat (F : Type*) [Field F] [Fintype F] (n m ℓ : ℕ)
    (φ : ℤ → ℝ) : Matrix (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) ℝ :=
  ∑ r ∈ Finset.range (min m ℓ + 1), φ r • normSubspaceMat F n m ℓ r

/-- `J̄_φ^{n, m, ℓ}` equals `J_{φ'}^{n, m, ℓ}` where `φ'(r) = φ(r) / ‖J_r‖₁`
for `0 ≤ r ≤ min m ℓ`. -/
theorem normSubspaceLinMat_eq_subspaceLinMat (F : Type*) [Field F] [Fintype F]
    (n m ℓ : ℕ) (φ : ℤ → ℝ) :
    normSubspaceLinMat F n m ℓ φ =
      subspaceLinMat F n m ℓ (fun r ↦
        if 0 ≤ r ∧ r ≤ min m ℓ then
          φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r.toNat
        else 0) := by
  ext S T
  rw [subspaceLinMat_apply]
  set d := finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))
  have hd : d ≤ min m ℓ := by
    have h1 : d ≤ m := (Submodule.finrank_mono inf_le_left).trans_eq S.2
    have h2 : d ≤ ℓ := (Submodule.finrank_mono inf_le_right).trans_eq T.2
    omega
  have hcond : (0 : ℤ) ≤ (d : ℤ) ∧ (d : ℤ) ≤ ((min m ℓ : ℕ) : ℤ) := by omega
  simp only [normSubspaceLinMat, normSubspaceMat, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, subspaceMat_apply, hcond, and_self, ↓reduceIte, Int.toNat_natCast]
  rw [Finset.sum_eq_single d]
  · simp [d, div_eq_mul_inv]
  · intro r _ hrd; simp [d, Ne.symm hrd]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Entry formula for `normSubspaceLinMat`. -/
theorem normSubspaceLinMat_apply (F : Type*) [Field F] [Fintype F] (n m ℓ : ℕ) (φ : ℤ → ℝ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    normSubspaceLinMat F n m ℓ φ S T =
      φ (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))) /
        subspaceMatL1Val (Fintype.card F) n m ℓ
          (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))) := by
  rw [normSubspaceLinMat_eq_subspaceLinMat, subspaceLinMat_apply]
  set d := finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))
  have hd : d ≤ min m ℓ := by
    have h1 : d ≤ m := by rw [← S.2]; exact Submodule.finrank_mono inf_le_left
    have h2 : d ≤ ℓ := by rw [← T.2]; exact Submodule.finrank_mono inf_le_right
    omega
  have hcond : (0 : ℤ) ≤ (d : ℤ) ∧ (d : ℤ) ≤ (min m ℓ : ℤ) := by omega
  simp [hcond]

/-- **Metric property (sum on fiber)** (`lem:J-bar-metric`, `eq:J-bar-sum-dim-r`,
`ff-rank.tex:4895`): for `m + ℓ ≤ n` and `r ≤ min m ℓ`,
`∑_{dim(S ∩ T) = r} (J̄_φ^{n, m, ℓ})_{S, T} = φ(r)`. -/
theorem sum_normSubspaceLinMat_of_inter_dim (F : Type*) [Field F] [Fintype F]
    {n m ℓ r : ℕ} [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (hr : r ≤ min m ℓ) (φ : ℤ → ℝ) :
    ∑ S : SubspaceOfDim F n m, ∑ T : SubspaceOfDim F n ℓ,
        (if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then
          normSubspaceLinMat F n m ℓ φ S T else 0) =
      φ r := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hpos : 0 < subspaceMatL1Val (Fintype.card F) n m ℓ r := subspaceMatL1Val_pos hq hmn hr
  have hterm (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      (if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then
        normSubspaceLinMat F n m ℓ φ S T else 0) =
      (φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r) * ‖subspaceMat F n m ℓ r S T‖ := by
    rw [normSubspaceLinMat_apply, subspaceMat_apply]
    split_ifs with h
    · rw [h]; simp
    · simp
  simp_rw [hterm, ← Finset.mul_sum]
  change (φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r) * l1Norm (subspaceMat F n m ℓ r) = φ r
  rw [l1Norm_subspaceMat_eq_val F, div_mul_cancel₀ _ hpos.ne']

/-- **Metric property (absolute sum on fiber)** (`ff-rank.tex:4916`):
for `m + ℓ ≤ n` and `r ≤ min m ℓ`,
`∑_{dim(S ∩ T) = r} |(J̄_φ^{n, m, ℓ})_{S, T}| = |φ(r)|`. -/
theorem sum_abs_normSubspaceLinMat_of_inter_dim (F : Type*) [Field F] [Fintype F]
    {n m ℓ r : ℕ} [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (hr : r ≤ min m ℓ) (φ : ℤ → ℝ) :
    ∑ S : SubspaceOfDim F n m, ∑ T : SubspaceOfDim F n ℓ,
        (if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then
          |normSubspaceLinMat F n m ℓ φ S T| else 0) =
      |φ r| := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hpos : 0 < subspaceMatL1Val (Fintype.card F) n m ℓ r := subspaceMatL1Val_pos hq hmn hr
  have hpt (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      (if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then
        |normSubspaceLinMat F n m ℓ φ S T| else 0) =
      (if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then
        normSubspaceLinMat F n m ℓ (fun z ↦ |φ z|) S T else 0) := by
    split_ifs with h
    · rw [normSubspaceLinMat_apply, normSubspaceLinMat_apply, h, abs_div, abs_of_pos hpos]
    · rfl
  simp_rw [hpt]
  exact sum_normSubspaceLinMat_of_inter_dim F hmn hr (fun z ↦ |φ z|)

/-- **`ℓ₁` norm of `J̄_φ^{n, m, ℓ}`** (`lem:J-bar-metric`, `eq:J-bar-ell1`, `ff-rank.tex:4899`):
for `m + ℓ ≤ n`, `‖J̄_φ^{n, m, ℓ}‖₁ = ∑_{r=0}^{min(m, ℓ)} |φ(r)|`. -/
theorem l1Norm_normSubspaceLinMat (F : Type*) [Field F] [Fintype F]
    {n m ℓ : ℕ} [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (φ : ℤ → ℝ) :
    l1Norm (normSubspaceLinMat F n m ℓ φ) =
      ∑ r ∈ Finset.range (min m ℓ + 1), |φ r| := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [normSubspaceLinMat_eq_subspaceLinMat, l1Norm_subspaceLinMat]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ min m ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hcond : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((min m ℓ : ℕ) : ℤ) := by omega
  have hpos : 0 < subspaceMatL1Val (Fintype.card F) n m ℓ r := subspaceMatL1Val_pos hq hmn hrle
  simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast, abs_div, abs_of_pos hpos,
    l1Norm_subspaceMat_eq_val F]
  exact div_mul_cancel₀ _ hpos.ne'

/-- **Normalized spectral function `Λ̄_r^{n, m, ℓ}(k) = ‖J_r‖₁⁻¹ Λ_r^{n, m, ℓ}(k)`**
(`def:Lambda-bar`, `ff-rank.tex:4927`). -/
@[expose] noncomputable def normSubspaceLambda (q : ℝ) (n m ℓ r k : ℕ) : ℝ :=
  (subspaceMatL1Val q n m ℓ r)⁻¹ * subspaceLambda q n m ℓ r k

/-- **Normalized spectral function `Λ̄_φ^{n, m, ℓ}(k) = ∑_{r=0}^{min(m, ℓ)} φ(r) Λ̄_r(k)`**
(`def:Lambda-bar`, `ff-rank.tex:4931`). -/
@[expose] noncomputable def normSubspaceLambdaPhi (q : ℝ) (n m ℓ : ℕ) (φ : ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (min m ℓ + 1), φ r * normSubspaceLambda q n m ℓ r k

/-- Sum expansion of `normSubspaceLambdaPhi`. -/
theorem normSubspaceLambdaPhi_eq_sum (q : ℝ) (n m ℓ : ℕ) (φ : ℤ → ℝ) (k : ℕ) :
    normSubspaceLambdaPhi q n m ℓ φ k =
      ∑ r ∈ Finset.range (min m ℓ + 1), φ r * normSubspaceLambda q n m ℓ r k := rfl

private theorem subspaceLambdaPhi_scaled_eq (F : Type*) [Field F] [Fintype F]
    (n m ℓ : ℕ) (φ : ℤ → ℝ) (k : ℕ) :
    let φ' : ℤ → ℝ := fun r ↦
      if 0 ≤ r ∧ r ≤ min m ℓ then
        φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r.toNat
      else 0
    subspaceLambdaPhi (Fintype.card F) n m ℓ φ' k =
      normSubspaceLambdaPhi (Fintype.card F) n m ℓ φ k ∧
    subspaceLambdaPhi (Fintype.card F) n ℓ m φ' k =
      normSubspaceLambdaPhi (Fintype.card F) n ℓ m φ k := by
  intro φ'
  constructor
  · rw [subspaceLambdaPhi_eq_sum, normSubspaceLambdaPhi_eq_sum]
    unfold normSubspaceLambda
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ min m ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hcond : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((min m ℓ : ℕ) : ℤ) := by omega
    simp only [φ', hcond, and_self, ↓reduceIte, Int.toNat_natCast, div_eq_mul_inv]
    ring
  · rw [subspaceLambdaPhi_eq_sum, normSubspaceLambdaPhi_eq_sum, min_comm ℓ m]
    unfold normSubspaceLambda
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ min m ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hcond : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((min m ℓ : ℕ) : ℤ) := by omega
    simp only [φ', hcond, and_self, ↓reduceIte, Int.toNat_natCast, div_eq_mul_inv,
      subspaceMatL1Val_symm F n m ℓ r]
    ring

/-- **Exact singular values of `J̄_φ^{n, m, ℓ}`** (`thm:J-bar-singular-values`,
`ff-rank.tex:4938`): for `m + ℓ ≤ n`, the singular values of `J̄_φ^{n, m, ℓ}` equal
`√(Λ̄_φ^{n, m, ℓ}(k) * Λ̄_φ^{n, ℓ, m}(k))` with multiplicity
`\binom{n}{k}_q - \binom{n}{k - 1}_q` (`k = 0, ..., min m ℓ`). -/
theorem normSubspaceLinMat_singularValues_eq (F : Type*) [Field F] [Fintype F]
    {n m ℓ : ℕ} [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (φ : ℤ → ℝ) :
    let := subspaceFintype F n (min m ℓ)
    ∃ π : Fin (Fintype.card (SubspaceOfDim F n (min m ℓ))) ≃
        (Σ k : Fin (min m ℓ + 1), Fin (finrank ℝ (eigenspaceS F n (min m ℓ) k.1))),
      ∀ i : Fin (Fintype.card (SubspaceOfDim F n (min m ℓ))),
        (normSubspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues i.1 =
          √(normSubspaceLambdaPhi (Fintype.card F) n m ℓ φ (π i).1.1 *
            normSubspaceLambdaPhi (Fintype.card F) n ℓ m φ (π i).1.1) := by
  let φ' : ℤ → ℝ := fun r ↦
    if 0 ≤ r ∧ r ≤ min m ℓ then
      φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r.toNat
    else 0
  obtain ⟨π, hπ⟩ := subspaceLinMat_singularValues_eq F hmn φ'
  refine ⟨π, fun i ↦ ?_⟩
  rw [normSubspaceLinMat_eq_subspaceLinMat]
  have ⟨h1, h2⟩ := subspaceLambdaPhi_scaled_eq F n m ℓ φ (π i).1.1
  rw [← h1, ← h2]
  exact hπ i

/-- **Spectral norm upper bound for `J̄_φ^{n, m, ℓ}`** (`thm:J-bar-singular-values`,
`ff-rank.tex:5175`): for `m + ℓ ≤ n`,
`‖J̄_φ^{n, m, ℓ}‖ ≤ C` whenever `√(Λ̄_φ^{n, m, ℓ}(k) * Λ̄_φ^{n, ℓ, m}(k)) ≤ C` for all
`k ≤ min m ℓ`. -/
theorem specNorm_normSubspaceLinMat_le (F : Type*) [Field F] [Fintype F]
    {n m ℓ : ℕ} [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    [DecidableEq (SubspaceOfDim F n ℓ)] (hmn : m + ℓ ≤ n) (φ : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k ≤ min m ℓ,
      √(normSubspaceLambdaPhi (Fintype.card F) n m ℓ φ k *
        normSubspaceLambdaPhi (Fintype.card F) n ℓ m φ k) ≤ C) :
    specNorm (normSubspaceLinMat F n m ℓ φ) ≤ C := by
  let φ' : ℤ → ℝ := fun r ↦
    if 0 ≤ r ∧ r ≤ min m ℓ then
      φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r.toNat
    else 0
  rw [normSubspaceLinMat_eq_subspaceLinMat]
  refine specNorm_subspaceLinMat_le F hmn φ' hC fun k hk ↦ ?_
  have ⟨h1, h2⟩ := subspaceLambdaPhi_scaled_eq F n m ℓ φ k
  rw [h1, h2]
  exact hbound k hk

/-- Nonnegativity of `Λ̄_φ^{n, m, ℓ}(k) * Λ̄_φ^{n, ℓ, m}(k)` for `m + ℓ ≤ n` and `k ≤ min m ℓ`. -/
theorem normSubspaceLambdaPhi_mul_nonneg (F : Type*) [Field F] [Fintype F]
    {n m ℓ k : ℕ} (hmn : m + ℓ ≤ n) (hk : k ≤ min m ℓ) (φ : ℤ → ℝ) :
    0 ≤ normSubspaceLambdaPhi (Fintype.card F) n m ℓ φ k *
      normSubspaceLambdaPhi (Fintype.card F) n ℓ m φ k := by
  let φ' : ℤ → ℝ := fun r ↦
    if 0 ≤ r ∧ r ≤ min m ℓ then
      φ r / subspaceMatL1Val (Fintype.card F) n m ℓ r.toNat
    else 0
  have ⟨h1, h2⟩ := subspaceLambdaPhi_scaled_eq F n m ℓ φ k
  rw [← h1, ← h2]
  exact subspaceLambdaPhi_mul_nonneg F hmn hk φ'

/-- Gaussian binomial ratio identity (`eq:gaussian-ratio1`, `eq:gaussian-ratio2`,
`ff-rank.tex:4988`): for `q > 1`, `b ≤ a`, and `i ≤ a`,
`\binom{a - i}{b - i}_q / \binom{a}{b}_q = ∏_{j < i} (q^b - q^j) / (q^a - q^j)`. -/
private theorem qBinom_sub_div_qBinom {q : ℝ} (hq : 1 < q) {a b i : ℕ}
    (hba : b ≤ a) (hia : i ≤ a) :
    qBinom q ((a : ℤ) - i) ((b : ℤ) - i) / qBinom q a b =
      ∏ j ∈ Finset.range i, (q ^ b - q ^ j) / (q ^ a - q ^ j) := by
  have hq0 : 0 < q := by linarith
  by_cases hbi : b < i
  · rw [qBinom_of_neg_right q _ (by omega), zero_div]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hbi) ?_
    simp
  · push Not at hbi
    have h1 : (a : ℤ) - i = ((a - i : ℕ) : ℤ) := by omega
    have h2 : (b : ℤ) - i = ((b - i : ℕ) : ℤ) := by omega
    rw [h1, h2, qBinom_nat_eq q (by omega), qBinom_nat_eq q hba]
    have hsplit :
        ∏ j ∈ Finset.range b, (q ^ (a - j) - 1) / (q ^ (b - j) - 1) =
          (∏ j ∈ Finset.range i, (q ^ (a - j) - 1) / (q ^ (b - j) - 1)) *
          (∏ t ∈ Finset.range (b - i), (q ^ (a - i - t) - 1) / (q ^ (b - i - t) - 1)) := by
      have hbi' : b = i + (b - i) := (Nat.add_sub_of_le hbi).symm
      have hrng : Finset.range b = Finset.range (i + (b - i)) := congrArg Finset.range hbi'
      conv_lhs => rw [hrng, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have e1 : a - (i + t) = a - i - t := by omega
      have e2 : b - (i + t) = b - i - t := by omega
      rw [e1, e2]
    rw [hsplit]
    have htail_ne :
        (∏ t ∈ Finset.range (b - i), (q ^ (a - i - t) - 1) / (q ^ (b - i - t) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
        have hlt : t < b - i := Finset.mem_range.mp ht
        exact div_ne_zero (sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne')
          (sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne')
    rw [mul_comm (∏ j ∈ Finset.range i, _), div_mul_eq_div_div, div_self htail_ne, one_div,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hlt : j < i := Finset.mem_range.mp hj
    have ha : q ^ a - q ^ j = q ^ j * (q ^ (a - j) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have hb : q ^ b - q ^ j = q ^ j * (q ^ (b - j) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [ha, hb, inv_div, mul_div_mul_left _ _ (pow_pos hq0 j).ne']

/-- Simplified product form of `Λ̄_r^{n, m, ℓ}(k)` (`eq:Lambda-bar-simplified`,
`ff-rank.tex:5002`). -/
private theorem normSubspaceLambda_eq_sum_prod {q : ℝ} (hq : 1 < q) {n m ℓ r k : ℕ}
    (hmn : m + ℓ ≤ n) (hk : k ≤ min m ℓ) (hr : r ≤ min m ℓ) :
    normSubspaceLambda q n m ℓ r k =
      (qBinom q n m)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * qBinom q k i *
            q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
            (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j)) := by
  have hq0 : 0 < q := by linarith
  unfold normSubspaceLambda subspaceMatL1Val
  rw [subspaceLambda_eq_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hr1 : qBinom q ((n : ℤ) - m - i) ((ℓ : ℤ) - r - i) /
      qBinom q ((n : ℤ) - m) ((ℓ : ℤ) - r) =
      ∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j) := by
    have h := qBinom_sub_div_qBinom hq (a := n - m) (b := ℓ - r) (i := i) (by omega) (by omega)
    have e1 : ((n - m : ℕ) : ℤ) = (n : ℤ) - m := by omega
    have e2 : ((ℓ - r : ℕ) : ℤ) = (ℓ : ℤ) - r := by omega
    simpa only [e1, e2] using h
  have hr2 : qBinom q ((m : ℤ) - k + i) ((r : ℤ) - k + i) / qBinom q m r =
      ∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j) := by
    have h := qBinom_sub_div_qBinom hq (a := m) (b := r) (i := k - i) (by omega) (by omega)
    have e1 : (m : ℤ) - ((k - i : ℕ) : ℤ) = (m : ℤ) - k + i := by omega
    have e2 : (r : ℤ) - ((k - i : ℕ) : ℤ) = (r : ℤ) - k + i := by omega
    simpa only [e1, e2] using h
  by_cases hℓri : ℓ - r < i
  · have hq0_l : qBinom q ((n : ℤ) - m - i) ((ℓ : ℤ) - r - i) = 0 :=
      qBinom_of_neg_right q _ (by omega)
    rw [hq0_l, zero_div] at hr1
    rw [hq0_l, ← hr1]
    ring
  · push Not at hℓri
    have hpow :
        (q ^ ((m - r) * (ℓ - r)))⁻¹ * q ^ (i.choose 2 + (m - r) * (ℓ - r - i)) =
        q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) := by
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hq0.ne']
      congr 1
      have a : ((m - r : ℕ) : ℤ) = (m : ℤ) - r := by omega
      have b : ((ℓ - r : ℕ) : ℤ) = (ℓ : ℤ) - r := by omega
      have c : ((ℓ - r - i : ℕ) : ℤ) = (ℓ : ℤ) - r - i := by omega
      push_cast
      rw [a, b, c]
      ring
    rw [← hr1, ← hr2, ← hpow]
    simp only [mul_inv, div_eq_mul_inv]
    ring

/-- **Polynomiality of `Λ̄_r^{n, m, ℓ}(k)` in `q^r`** (`lem:Lambda-r-bar` (1),
`ff-rank.tex:4968`): for `q > 1`, `m + ℓ ≤ n`, and `k ≤ min m ℓ`, there exists a real polynomial
`p` of degree at most `k` such that `Λ̄_r^{n, m, ℓ}(k) = p.eval (q^r)` for all `r ≤ min m ℓ`. -/
theorem normSubspaceLambda_poly {q : ℝ} (hq : 1 < q) {n m ℓ k : ℕ}
    (hmn : m + ℓ ≤ n) (hk : k ≤ min m ℓ) :
    ∃ p : Polynomial ℝ, p.degree ≤ k ∧
      ∀ r ≤ min m ℓ, normSubspaceLambda q n m ℓ r k = p.eval (q ^ r) := by
  have hq0 : 0 < q := by linarith
  let termPoly (i : ℕ) : Polynomial ℝ :=
    Polynomial.C ((qBinom q n m)⁻¹ * (-1 : ℝ) ^ i * qBinom q k i *
        q ^ ((i.choose 2 : ℤ) - (m : ℤ) * i)) *
      (∏ j ∈ Finset.range i,
        Polynomial.C ((q ^ (n - m) - q ^ j)⁻¹) *
          (Polynomial.C (q ^ ℓ) - Polynomial.C (q ^ j) * Polynomial.X)) *
      (∏ j ∈ Finset.range (k - i),
        Polynomial.C ((q ^ m - q ^ j)⁻¹) * (Polynomial.X - Polynomial.C (q ^ j)))
  refine ⟨∑ i ∈ Finset.range (k + 1), termPoly i, ?_, fun r hr ↦ ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdeg1 : (∏ j ∈ Finset.range i,
        Polynomial.C ((q ^ (n - m) - q ^ j)⁻¹) *
          (Polynomial.C (q ^ ℓ) - Polynomial.C (q ^ j) * Polynomial.X)).degree ≤
        (i : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      have hle : ∑ j ∈ Finset.range i,
          (Polynomial.C ((q ^ (n - m) - q ^ j)⁻¹) *
            (Polynomial.C (q ^ ℓ) - Polynomial.C (q ^ j) * Polynomial.X)).degree ≤
          ∑ _j ∈ Finset.range i, (1 : WithBot ℕ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc (Polynomial.C ((q ^ (n - m) - q ^ j)⁻¹) *
                (Polynomial.C (q ^ ℓ) - Polynomial.C (q ^ j) * Polynomial.X)).degree
            ≤ (Polynomial.C ((q ^ (n - m) - q ^ j)⁻¹)).degree +
                (Polynomial.C (q ^ ℓ) - Polynomial.C (q ^ j) * Polynomial.X).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + max (Polynomial.C (q ^ ℓ)).degree (Polynomial.C (q ^ j) * Polynomial.X).degree :=
              add_le_add Polynomial.degree_C_le (Polynomial.degree_sub_le _ _)
          _ ≤ 0 + max 0 (0 + 1) := by
              refine add_le_add le_rfl (max_le_max Polynomial.degree_C_le ?_)
              exact (Polynomial.degree_mul_le _ _).trans
                (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
          _ = 1 := rfl
      simpa using hle
    have hdeg2 : (∏ j ∈ Finset.range (k - i),
        Polynomial.C ((q ^ m - q ^ j)⁻¹) * (Polynomial.X - Polynomial.C (q ^ j))).degree ≤
        ((k - i : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      have hle : ∑ j ∈ Finset.range (k - i),
          (Polynomial.C ((q ^ m - q ^ j)⁻¹) * (Polynomial.X - Polynomial.C (q ^ j))).degree ≤
          ∑ _j ∈ Finset.range (k - i), (1 : WithBot ℕ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc (Polynomial.C ((q ^ m - q ^ j)⁻¹) * (Polynomial.X - Polynomial.C (q ^ j))).degree
            ≤ (Polynomial.C ((q ^ m - q ^ j)⁻¹)).degree +
                (Polynomial.X - Polynomial.C (q ^ j)).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + max Polynomial.X.degree (Polynomial.C (q ^ j)).degree :=
              add_le_add Polynomial.degree_C_le (Polynomial.degree_sub_le _ _)
          _ ≤ 0 + max 1 0 := add_le_add le_rfl (max_le_max Polynomial.degree_X_le
                Polynomial.degree_C_le)
          _ = 1 := rfl
      simpa using hle
    calc (termPoly i).degree
        ≤ (Polynomial.C ((qBinom q n m)⁻¹ * (-1 : ℝ) ^ i * qBinom q k i *
            q ^ ((i.choose 2 : ℤ) - (m : ℤ) * i)) *
            (∏ j ∈ Finset.range i,
              Polynomial.C ((q ^ (n - m) - q ^ j)⁻¹) *
                (Polynomial.C (q ^ ℓ) - Polynomial.C (q ^ j) * Polynomial.X))).degree +
          (∏ j ∈ Finset.range (k - i),
            Polynomial.C ((q ^ m - q ^ j)⁻¹) * (Polynomial.X - Polynomial.C (q ^ j))).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ ((0 : WithBot ℕ) + (i : WithBot ℕ)) + ((k - i : ℕ) : WithBot ℕ) :=
          add_le_add ((Polynomial.degree_mul_le _ _).trans
            (add_le_add Polynomial.degree_C_le hdeg1)) hdeg2
      _ = (k : WithBot ℕ) := by
          rw [zero_add]
          exact_mod_cast Nat.add_sub_of_le hik
  · rw [normSubspaceLambda_eq_sum_prod hq hmn hk hr]
    have hev : (∑ i ∈ Finset.range (k + 1), termPoly i).eval (q ^ r) =
        ∑ i ∈ Finset.range (k + 1), (termPoly i).eval (q ^ r) :=
      map_sum (Polynomial.evalRingHom (q ^ r)) _ _
    rw [hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [termPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hprod_eq :
        q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) =
        q ^ ((i.choose 2 : ℤ) - (m : ℤ) * i) *
          (∏ j ∈ Finset.range i, (q ^ (n - m) - q ^ j)⁻¹ * (q ^ ℓ - q ^ j * q ^ r)) := by
      have hqr : q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) =
          q ^ ((i.choose 2 : ℤ) - (m : ℤ) * i) * (q ^ r) ^ i := by
        rw [← zpow_natCast (q ^ r), ← zpow_natCast q, ← _root_.zpow_mul, ← zpow_add₀ hq0.ne']
        congr 1; ring
      have hpow_prod : (q ^ r) ^ i = ∏ _j ∈ Finset.range i, q ^ r := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hqr, mul_assoc, hpow_prod]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpow : q ^ r * q ^ (ℓ - r) = q ^ ℓ := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [div_eq_inv_mul, mul_left_comm, mul_sub, hpow, mul_comm (q ^ r) (q ^ j)]
    have hprod2 :
        ∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j) =
        ∏ j ∈ Finset.range (k - i), (q ^ m - q ^ j)⁻¹ * (q ^ r - q ^ j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_inv_mul]
    rw [hprod2]
    calc (qBinom q n m)⁻¹ *
          ((-1 : ℝ) ^ i * qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
            ∏ j ∈ Finset.range (k - i), (q ^ m - q ^ j)⁻¹ * (q ^ r - q ^ j))
        = (qBinom q n m)⁻¹ * (-1 : ℝ) ^ i * qBinom q k i *
            (q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
              (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j))) *
            ∏ j ∈ Finset.range (k - i), (q ^ m - q ^ j)⁻¹ * (q ^ r - q ^ j) := by ring
      _ = _ := by rw [hprod_eq]; ring

/-- Helper inequality: for `0 < c ≤ a ≤ b`, `(a - c) / (b - c) ≤ a / b`. -/
private theorem sub_div_sub_le_div {a b c : ℝ} (hc : 0 < c) (hca : c < a) (hab : a ≤ b) :
    (a - c) / (b - c) ≤ a / b := by
  have hb : 0 < b := by linarith
  have hbc : 0 < b - c := by linarith
  rw [div_le_div_iff₀ hbc hb]
  nlinarith

/-- **Analytic decay bound on `|Λ̄_r^{n, m, ℓ}(k)|`** (`lem:Lambda-r-bar` (2),
`ff-rank.tex:4971`): for `q ≥ 2`, `m + ℓ ≤ n`, `k ≤ min m ℓ`, and `r ≤ min m ℓ`,
`|Λ̄_r^{n, m, ℓ}(k)| ≤ 8 * \binom{n}{m}_q⁻¹ * q^{-(k * (m - r) : ℝ) / 2}`. -/
theorem abs_normSubspaceLambda_le {q : ℝ} (hq : 2 ≤ q) {n m ℓ r k : ℕ}
    (hmn : m + ℓ ≤ n) (hk : k ≤ min m ℓ) (hr : r ≤ min m ℓ) :
    |normSubspaceLambda q n m ℓ r k| ≤
      8 * (qBinom q n m)⁻¹ * q ^ (-((k * (m - r) : ℕ) : ℝ) / 2) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqbin_pos : 0 < qBinom q n m := qBinom_pos hq1 (by omega) (by omega)
  rw [normSubspaceLambda_eq_sum_prod hq1 hmn hk hr, abs_mul, abs_of_pos (inv_pos.mpr hqbin_pos)]
  let i₀ : ℕ := k - r
  let i₁ : ℕ := min k (ℓ - r)
  let A (i : ℕ) : ℤ :=
    (i : ℤ) * ((k : ℤ) - r - i) + ((i.choose 2 : ℕ) : ℤ) - (k : ℤ) * ((m : ℤ) - r)
  have hsum_le :
      |∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
          (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j))| ≤
      ∑ i ∈ Finset.Icc i₀ i₁, 4 * q ^ (A i) := by
    have hdrop :
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
            (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j)) =
        ∑ i ∈ Finset.Icc i₀ i₁,
          (-1 : ℝ) ^ i * qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
            (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j)) := by
      have hsub : Finset.Icc i₀ i₁ ⊆ Finset.range (k + 1) := fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      intro i hi hnot
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with hlo | hhi
      · have hri : r < k - i := by omega
        have hzero : ∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hri) (by simp)
        rw [hzero, mul_zero]
      · have hℓi : ℓ - r < i := by omega
        have hzero : ∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hℓi) (by simp)
        rw [hzero, mul_zero, zero_mul]
    rw [hdrop]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Finset.mem_Icc] at hi
    have hik : i ≤ k := by omega
    have hki_r : k - i ≤ r := by omega
    have hi_ℓr : i ≤ ℓ - r := by omega
    have hprod1_nn : 0 ≤ ∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j) :=
      Finset.prod_nonneg fun j hj ↦ by
        have hlt : j < i := Finset.mem_range.mp hj
        exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega)))
          (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega)))
    have hprod1_le :
        ∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j) ≤
          q ^ (((ℓ : ℤ) - r - n + m) * i) := by
      calc ∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)
          ≤ ∏ _j ∈ Finset.range i, (q ^ (ℓ - r) / q ^ (n - m)) :=
            Finset.prod_le_prod₀
              (fun j hj ↦ by
                have hlt : j < i := Finset.mem_range.mp hj
                exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega)))
                  (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega))))
              (fun j hj ↦ by
                have hlt : j < i := Finset.mem_range.mp hj
                exact sub_div_sub_le_div (pow_pos hq0 j) (pow_lt_pow_right₀ hq1 (by omega))
                  (pow_le_pow_right₀ hq1.le (by omega)))
        _ = (q ^ (ℓ - r) / q ^ (n - m)) ^ i := by rw [Finset.prod_const, Finset.card_range]
        _ = q ^ (((ℓ : ℤ) - r - n + m) * i) := by
            rw [← zpow_natCast q (ℓ - r), ← zpow_natCast q (n - m), ← zpow_sub₀ hq0.ne',
              ← zpow_natCast _ i, ← _root_.zpow_mul]
            congr 1
            have e1 : ((ℓ - r : ℕ) : ℤ) = (ℓ : ℤ) - r := by omega
            have e2 : ((n - m : ℕ) : ℤ) = (n : ℤ) - m := by omega
            rw [e1, e2]; ring
    have hprod2_nn : 0 ≤ ∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j) :=
      Finset.prod_nonneg fun j hj ↦ by
        have hlt : j < k - i := Finset.mem_range.mp hj
        exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega)))
          (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega)))
    have hprod2_le :
        ∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j) ≤
          q ^ (-(((m : ℤ) - r) * ((k : ℤ) - i))) := by
      calc ∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j)
          ≤ ∏ _j ∈ Finset.range (k - i), (q ^ r / q ^ m) :=
            Finset.prod_le_prod₀
              (fun j hj ↦ by
                have hlt : j < k - i := Finset.mem_range.mp hj
                exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega)))
                  (sub_nonneg.mpr (pow_le_pow_right₀ hq1.le (by omega))))
              (fun j hj ↦ by
                have hlt : j < k - i := Finset.mem_range.mp hj
                exact sub_div_sub_le_div (pow_pos hq0 j) (pow_lt_pow_right₀ hq1 (by omega))
                  (pow_le_pow_right₀ hq1.le (by omega)))
        _ = (q ^ r / q ^ m) ^ (k - i) := by rw [Finset.prod_const, Finset.card_range]
        _ = q ^ (-(((m : ℤ) - r) * ((k : ℤ) - i))) := by
            rw [← zpow_natCast q r, ← zpow_natCast q m, ← zpow_sub₀ hq0.ne',
              ← zpow_natCast _ (k - i), ← _root_.zpow_mul]
            congr 1
            have e1 : ((k - i : ℕ) : ℤ) = (k : ℤ) - i := by omega
            rw [e1]; ring
    have hqbin_le : qBinom q k i ≤ 4 * q ^ (i * (k - i)) := (qBinom_bounds hq hik).2
    have h1 : |(-1 : ℝ) ^ i * qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
        (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
        (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j))| =
        qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
          (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (qBinom_nonneg hq1 _ _), abs_of_pos (zpow_pos hq0 _),
        abs_of_nonneg hprod1_nn, abs_of_nonneg hprod2_nn]
    rw [h1]
    have h2 : qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) *
          (∏ j ∈ Finset.range (k - i), (q ^ r - q ^ j) / (q ^ m - q ^ j)) ≤
        (4 * q ^ (i * (k - i))) * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          q ^ (((ℓ : ℤ) - r - n + m) * i) * q ^ (-(((m : ℤ) - r) * ((k : ℤ) - i))) := by
      have hm1 : qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) ≤
          (4 * q ^ (i * (k - i))) * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) :=
        mul_le_mul_of_nonneg_right hqbin_le (zpow_pos hq0 _).le
      have hm2 : qBinom q k i * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            (∏ j ∈ Finset.range i, (q ^ (ℓ - r) - q ^ j) / (q ^ (n - m) - q ^ j)) ≤
          (4 * q ^ (i * (k - i))) * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            q ^ (((ℓ : ℤ) - r - n + m) * i) :=
        mul_le_mul hm1 hprod1_le hprod1_nn (by positivity)
      exact mul_le_mul hm2 hprod2_le hprod2_nn (by positivity)
    refine h2.trans ?_
    have hexp_eq :
        (4 * q ^ (i * (k - i))) * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          q ^ (((ℓ : ℤ) - r - n + m) * i) * q ^ (-(((m : ℤ) - r) * ((k : ℤ) - i))) =
        4 * q ^ ((((i * (k - i) : ℕ) : ℤ) + ((i.choose 2 : ℕ) : ℤ) - ((m : ℤ) - r) * i +
          ((ℓ : ℤ) - r - n + m) * i - ((m : ℤ) - r) * ((k : ℤ) - i))) := by
      rw [show (4 * q ^ (i * (k - i))) * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
          q ^ (((ℓ : ℤ) - r - n + m) * i) * q ^ (-(((m : ℤ) - r) * ((k : ℤ) - i))) =
          4 * (q ^ ((i * (k - i) : ℕ) : ℤ) * q ^ ((i.choose 2 : ℤ) - ((m : ℤ) - r) * i) *
            q ^ (((ℓ : ℤ) - r - n + m) * i) * q ^ (-(((m : ℤ) - r) * ((k : ℤ) - i)))) by
        rw [zpow_natCast]; ring]
      rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
      congr 2; ring
    rw [hexp_eq]
    refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq1.le ?_) (by norm_num)
    have e1 : ((i * (k - i) : ℕ) : ℤ) = (i : ℤ) * ((k : ℤ) - i) := by
      have a : ((k - i : ℕ) : ℤ) = (k : ℤ) - i := by omega
      push_cast [a]; rfl
    rw [e1]
    have hℓnm : ((ℓ : ℤ) - n + m) * (i : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg i)
    dsimp only [A]
    linarith
  have hA_step (i : ℕ) (hi : i₀ ≤ i) : A (i + 1) ≤ A i - 1 := by
    have hch : ((i + 1).choose 2 : ℤ) = (i.choose 2 : ℤ) + i := by
      have : (i + 1).choose 2 = i.choose 2 + i := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      exact_mod_cast this
    dsimp only [A]
    push_cast
    rw [hch]
    have hge : (k : ℤ) - r ≤ i := by omega
    nlinarith
  have hA_dec (t : ℕ) : A (i₀ + t) ≤ A i₀ - t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hA_step (i₀ + t) (by omega)
      rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
      push_cast
      linarith
  have hA_i0 : (2 : ℤ) * A i₀ ≤ -((k : ℤ) * ((m : ℤ) - r)) := by
    by_cases hkr : k ≤ r
    · have hi0 : i₀ = 0 := by omega
      rw [hi0]
      dsimp only [A]
      simp only [Nat.cast_zero, zero_mul, Nat.choose_zero_succ, add_zero, zero_sub]
      have hnn : (0 : ℤ) ≤ (k : ℤ) * ((m : ℤ) - r) :=
        mul_nonneg (Int.natCast_nonneg k) (by omega)
      linarith
    · push Not at hkr
      have hi0z : (i₀ : ℤ) = (k : ℤ) - r := by omega
      have h2ch : 2 * ((i₀.choose 2 : ℕ) : ℤ) = (i₀ : ℤ) * ((i₀ : ℤ) - 1) := by
        rcases i₀ with _ | d
        · omega
        · have hnat : 2 * ((d + 1).choose 2) = (d + 1) * d := by
            rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel']
            exact (Nat.even_mul_succ_self d).two_dvd.trans (by rw [mul_comm])
          have hz : (2 * ((d + 1).choose 2 : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) * (d : ℤ) := by
            exact_mod_cast hnat
          push_cast at hz ⊢
          linarith
      dsimp only [A]
      have h1 : 2 * ((i₀ : ℤ) * ((k : ℤ) - r - i₀) + ((i₀.choose 2 : ℕ) : ℤ) -
          (k : ℤ) * ((m : ℤ) - r)) =
          ((k : ℤ) - r) * ((k : ℤ) - r - 1) - 2 * (k : ℤ) * ((m : ℤ) - r) := by
        rw [mul_sub, mul_add, h2ch, hi0z]; ring
      rw [h1]
      have hle1 : ((k : ℤ) - r) * ((k : ℤ) - r - 1) ≤ (k : ℤ) * ((m : ℤ) - r) := by
        have a1 : (k : ℤ) - r ≤ (m : ℤ) - r := by omega
        have a2 : (k : ℤ) - r - 1 ≤ (k : ℤ) := by omega
        have a3 : (0 : ℤ) ≤ (k : ℤ) - r := by omega
        have a4 : (0 : ℤ) ≤ (k : ℤ) - r - 1 := by omega
        nlinarith
      linarith
  have hgeom : ∑ i ∈ Finset.Icc i₀ i₁, 4 * q ^ (A i) ≤ 8 * q ^ (A i₀) := by
    by_cases hle : i₀ ≤ i₁
    · have hshift :
          ∑ i ∈ Finset.Icc i₀ i₁, 4 * q ^ (A i) =
            4 * ∑ t ∈ Finset.range (i₁ + 1 - i₀), q ^ (A (i₀ + t)) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun i _ ↦ i - i₀) (fun i hi ↦ ?_) (fun i₁' h₁ i₂' h₂ h ↦ ?_)
          (fun t ht ↦ ?_) (fun i hi ↦ ?_)
        · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at h₁ h₂; omega
        · rw [Finset.mem_range] at ht
          exact ⟨i₀ + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hi
          rw [Nat.add_sub_of_le hi.1]
      rw [hshift]
      have hterm (t : ℕ) : q ^ (A (i₀ + t)) ≤ q ^ (A i₀) * (1 / q) ^ t := by
        refine (zpow_le_zpow_right₀ hq1.le (hA_dec t)).trans_eq ?_
        rw [zpow_sub₀ hq0.ne', zpow_natCast, _root_.one_div_pow, div_eq_mul_inv, one_div]
      calc 4 * ∑ t ∈ Finset.range (i₁ + 1 - i₀), q ^ (A (i₀ + t))
          ≤ 4 * ∑ t ∈ Finset.range (i₁ + 1 - i₀), q ^ (A i₀) * (1 / q) ^ t :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t) (by norm_num)
        _ = 4 * q ^ (A i₀) * ∑ t ∈ Finset.range (i₁ + 1 - i₀), (1 / q) ^ t := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 4 * q ^ (A i₀) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlt1 : 1 / q < 1 := (div_lt_one hq0).mpr hq1
            rw [geom_sum_eq hlt1.ne]
            have hdiv : ((1 / q) ^ (i₁ + 1 - i₀) - 1) / (1 / q - 1) =
                (1 - (1 / q) ^ (i₁ + 1 - i₀)) / (1 - 1 / q) := by
              rw [← neg_sub 1 ((1 / q) ^ (i₁ + 1 - i₀)), ← neg_sub 1 (1 / q), neg_div_neg_eq]
            rw [hdiv, div_le_iff₀ (by linarith)]
            have hnn : 0 ≤ (1 / q) ^ (i₁ + 1 - i₀) := by positivity
            have h1q : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
            linarith
        _ = 8 * q ^ (A i₀) := by ring
    · have hemp : Finset.Icc i₀ i₁ = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty]
      positivity
  have hqi0 : q ^ (A i₀) ≤ q ^ (-((k * (m - r) : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_intCast q (A i₀)]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    have hR : (2 : ℝ) * (A i₀ : ℝ) ≤ -((k : ℝ) * ((m : ℝ) - r)) := by exact_mod_cast hA_i0
    have hkmr : ((k * (m - r) : ℕ) : ℝ) = (k : ℝ) * ((m : ℝ) - r) := by
      have hm : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := by
        rw [Nat.cast_sub (by omega)]
      rw [Nat.cast_mul, hm]
    rw [hkmr]
    linarith
  calc (qBinom q n m)⁻¹ * |∑ i ∈ Finset.range (k + 1), _|
      ≤ (qBinom q n m)⁻¹ * ∑ i ∈ Finset.Icc i₀ i₁, 4 * q ^ (A i) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hqbin_pos).le
    _ ≤ (qBinom q n m)⁻¹ * (8 * q ^ (A i₀)) :=
        mul_le_mul_of_nonneg_left hgeom (inv_pos.mpr hqbin_pos).le
    _ ≤ (qBinom q n m)⁻¹ * (8 * q ^ (-((k * (m - r) : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqi0 (by norm_num))
          (inv_pos.mpr hqbin_pos).le
    _ = 8 * (qBinom q n m)⁻¹ * q ^ (-((k * (m - r) : ℕ) : ℝ) / 2) := by ring

end NormalizedSubspaceMatrices

end Papers.arxiv_2410_20094
