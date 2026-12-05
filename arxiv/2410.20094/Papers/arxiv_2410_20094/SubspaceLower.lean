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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_20094.LinearAlgebra
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.Problems
public import Papers.arxiv_2410_20094.QuantumComm
public import Papers.arxiv_2410_20094.RankDual
public import Papers.arxiv_2410_20094.SubspaceMatrices
public import Papers.arxiv_2410_20094.SubspaceNormMatrices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Trace Norm and Quantum Communication Lower Bounds for Subspace Intersection

Formalization of Sections 5.6 and 5.7 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.psiSubspace` (`lem:phi-subspace`): univariate dual object
  `ψ(r) = -φ(Δ - r)` supported on `{0, R} ∪ {R + d₁ + 1, ..., Δ - d₂}`.

## Main results

* `lem:phi-subspace` (`psiSubspace_at_zero`, `psiSubspace_at_R_pos`, `psiSubspace_eq_zero`,
  `sum_psiSubspace_poly_eq_zero`, `sum_abs_psiSubspace_tail_le`).
* `thm:approx-norm-subspace` (`approxTraceNorm_intersectProblem_ge`,
  `approxTraceNorm_intersectProblem_ge_alt`): lower bounds on the approximate trace norm of
  `INTERSECT_{0, R}^{F, n, m, ℓ}`.
* `claim:ell-R-m-R` (`subspace_exponent_claim`): analytic exponent bound.
* `lem:INTERSECT-cc-lower-bound-canonical` (`qcc_intersectProblem_zero_ge`): optimal quantum
  communication lower bound for canonical `INTERSECT_{0, R}`.
* `thm:INTERSECT-cc-lower-bound-general` (`qcc_intersectProblem_ge`): general quantum
  communication lower bound for `INTERSECT_{r, R}`.
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 5.6: Univariate dual object and approximate trace norm -/

section SubspaceDual

/-- Univariate dual function `ψ : ℤ → ℝ` (`lem:phi-subspace`, `ff-rank.tex:5090`):
`ψ(r) = -φ_{Δ, Δ - R, d₂, d₁}(Δ - r)` for `0 ≤ r ≤ Δ` and `0` otherwise. -/
noncomputable def psiSubspace (q : ℝ) (Δ R d₁ d₂ : ℕ) (r : ℤ) : ℝ :=
  if 0 ≤ r ∧ r ≤ Δ then -phiDual q Δ (Δ - R) d₂ d₁ (Δ - r.toNat) else 0

/-- **`lem:phi-subspace` (1)** (`enu:phi-at-0-subspace`, `ff-rank.tex:5068`): `ψ(0) = -1`. -/
theorem psiSubspace_at_zero {q : ℝ} (hq : 1 < q) {Δ R d₁ d₂ : ℕ}
    (hR : 0 < R) (hsum : R + d₁ + d₂ ≤ Δ) :
    psiSubspace q Δ R d₁ d₂ 0 = -1 := by
  simp only [psiSubspace, le_refl, Nat.cast_nonneg, and_self, ↓reduceIte, Int.toNat_zero,
    Nat.sub_zero]
  rw [phiDual_at_n hq (by omega) (by omega)]

/-- **`lem:phi-subspace` (2)** (`enu:phi-at-R-subspace`, `ff-rank.tex:5069`): `ψ(R) > 0`. -/
theorem psiSubspace_at_R_pos {q : ℝ} (hq : 2 ≤ q) {Δ R d₁ d₂ : ℕ}
    (hR : 0 < R) (hsum : R + d₁ + d₂ ≤ Δ) :
    0 < psiSubspace q Δ R d₁ d₂ R := by
  have hcond : (0 : ℤ) ≤ (R : ℤ) ∧ (R : ℤ) ≤ (Δ : ℤ) := by omega
  simp only [psiSubspace, hcond, and_self, ↓reduceIte, Int.toNat_natCast]
  have hneg := phiDual_at_k_neg hq (n := Δ) (k := Δ - R) (ℓ := d₂) (m := d₁) (by omega) (by omega)
  linarith

/-- **`lem:phi-subspace` (3)** (`enu:phi-vanish-subspace`, `ff-rank.tex:5070`):
`ψ(r) = 0` for `r ∈ {0, ..., Δ} \ ({R + d₁ + 1, ..., Δ - d₂} ∪ {0, R})`. -/
theorem psiSubspace_eq_zero {q : ℝ} {Δ R d₁ d₂ r : ℕ}
    (hR : 0 < R) (hsum : R + d₁ + d₂ ≤ Δ) (hrΔ : r ≤ Δ)
    (hnot_mid : ¬(R + d₁ + 1 ≤ r ∧ r ≤ Δ - d₂)) (hr0 : r ≠ 0) (hrR : r ≠ R) :
    psiSubspace q Δ R d₁ d₂ r = 0 := by
  have hcond : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ (Δ : ℤ) := by omega
  simp only [psiSubspace, hcond, and_self, ↓reduceIte, Int.toNat_natCast, neg_eq_zero]
  exact phiDual_eq_zero (by omega) (by omega) (by omega) (by omega)

/-- **`lem:phi-subspace` (4)** (`enu:phi-orthog-subspace`, `ff-rank.tex:5071`):
`∑_{r=0}^Δ ψ(r) ξ(q^r) = 0` for every real polynomial `ξ` of degree at most `Δ - R - d₁ - d₂`. -/
theorem sum_psiSubspace_poly_eq_zero {q : ℝ} (hq : 1 < q) {Δ R d₁ d₂ : ℕ}
    (hR : 0 < R) (hsum : R + d₁ + d₂ ≤ Δ) (ξ : Polynomial ℝ)
    (hξ : ξ.degree ≤ (Δ - R - d₁ - d₂ : ℕ)) :
    ∑ r ∈ Finset.range (Δ + 1), psiSubspace q Δ R d₁ d₂ r * ξ.eval (q ^ r) = 0 := by
  have hq0 : 0 < q := by linarith
  let ξ' : Polynomial ℝ := ξ.comp (Polynomial.C (q ^ Δ) * Polynomial.X)
  have hdeg' : ξ'.degree ≤ ((Δ - R) - d₂ - d₁ : ℕ) := by
    have h1 : (Polynomial.C (q ^ Δ) * Polynomial.X).natDegree ≤ 1 := by
      have hd : (Polynomial.C (q ^ Δ) * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans
          (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
      exact Polynomial.natDegree_le_of_degree_le hd
    have hcomp : ξ'.degree ≤ (ξ.natDegree : WithBot ℕ) := by
      by_cases hξ0 : ξ' = 0
      · simp [hξ0]
      · rw [Polynomial.degree_eq_natDegree hξ0]
        have hle := Polynomial.natDegree_comp_le (p := ξ) (q := Polynomial.C (q ^ Δ) * Polynomial.X)
        have hmul : ξ.natDegree * (Polynomial.C (q ^ Δ) * Polynomial.X).natDegree ≤
            ξ.natDegree := by
          calc ξ.natDegree * (Polynomial.C (q ^ Δ) * Polynomial.X).natDegree
              ≤ ξ.natDegree * 1 := Nat.mul_le_mul_left _ h1
            _ = ξ.natDegree := mul_one _
        exact_mod_cast hle.trans hmul
    by_cases hξ0 : ξ = 0
    · simp [ξ', hξ0]
    · have hnd : (ξ.natDegree : WithBot ℕ) ≤ ((Δ - R) - d₂ - d₁ : ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hξ0]
        simpa only [show (Δ - R) - d₂ - d₁ = Δ - R - d₁ - d₂ by omega] using hξ
      exact hcomp.trans hnd
  have horth := sum_phiDual_poly_eq_zero hq (n := Δ) (k := Δ - R) (ℓ := d₂) (m := d₁)
    (by omega) (by omega) ξ' hdeg'
  have hreindex :
      ∑ r ∈ Finset.range (Δ + 1), psiSubspace q Δ R d₁ d₂ r * ξ.eval (q ^ r) =
      -(∑ i ∈ Finset.range (Δ + 1), phiDual q Δ (Δ - R) d₂ d₁ i * ξ'.eval (q ^ (-(i : ℤ)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ ↦ Δ - r) (fun r hr ↦ ?_) (fun r₁ h₁ r₂ h₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_range] at hr ⊢; omega
    · rw [Finset.mem_range] at h₁ h₂; omega
    · rw [Finset.mem_range] at hi
      exact ⟨Δ - i, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hr
      have hcond : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ (Δ : ℤ) := by omega
      simp only [psiSubspace, hcond, and_self, ↓reduceIte, Int.toNat_natCast, neg_mul]
      congr 2
      simp only [ξ', Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      congr 1
      rw [← zpow_natCast q Δ, ← zpow_add₀ hq0.ne', ← zpow_natCast q r]
      congr 1
      omega
  rw [hreindex, horth, neg_zero]

/-- **`lem:phi-subspace` (5)** (`enu:phi-small-tail-subspace`, `ff-rank.tex:5073`):
`∑_{r ∈ {0, ..., Δ} \ {0, R}} |ψ(r)| ≤ 32 * q^{-(d₁ + 1)}`. -/
theorem sum_abs_psiSubspace_tail_le {q : ℝ} (hq : 2 ≤ q) {Δ R d₁ d₂ : ℕ}
    (hR : 0 < R) (hsum : R + d₁ + d₂ ≤ Δ) :
    ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0, |psiSubspace q Δ R d₁ d₂ r| ≤
      32 * q ^ (-((d₁ + 1 : ℕ) : ℤ)) := by
  have hreindex :
      ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0, |psiSubspace q Δ R d₁ d₂ r| =
      ∑ i ∈ ((Finset.range (Δ + 1)).erase (Δ - R)).erase Δ, |phiDual q Δ (Δ - R) d₂ d₁ i| := by
    refine Finset.sum_bij (fun r _ ↦ Δ - r) (fun r hr ↦ ?_) (fun r₁ h₁ r₂ h₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun r hr ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_range] at hr ⊢; omega
    · simp only [Finset.mem_erase, Finset.mem_range] at h₁ h₂; omega
    · simp only [Finset.mem_erase, Finset.mem_range] at hi
      exact ⟨Δ - i, by simp only [Finset.mem_erase, Finset.mem_range]; omega, by omega⟩
    · simp only [Finset.mem_erase, Finset.mem_range] at hr
      have hcond : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ (Δ : ℤ) := by omega
      simp [psiSubspace, hcond]
  rw [hreindex]
  exact sum_abs_phiDual_tail_le hq (n := Δ) (k := Δ - R) (ℓ := d₂) (m := d₁)
    (by omega) (by omega)

/-- Core dual-witness lower bound yielding both equations of `thm:approx-norm-subspace`
(`ff-rank.tex:5186`). -/
private theorem approxTraceNorm_intersectProblem_ge_core (F : Type*) [Field F] [Fintype F]
    {n m ℓ R d₁ d₂ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    [DecidableEq (SubspaceOfDim F n ℓ)]
    (hR : 0 < R) (hmℓ : m + ℓ ≤ n) (hd : R + d₁ + d₂ ≤ min m ℓ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let Δ : ℕ := min m ℓ
    (1 / 8 : ℝ) *
        (1 - δ - 2 * ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0,
            |psiSubspace q Δ R d₁ d₂ r|) *
        √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ ((((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) ≤
      approxTraceNorm (intersectProblem F n m ℓ 0 R) δ := by
  classical
  intro q Δ
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let ψ : ℤ → ℝ := psiSubspace q Δ R d₁ d₂
  let Φ : Matrix (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) ℝ := normSubspaceLinMat F n m ℓ ψ
  let L : ℝ := ∑ r ∈ Finset.range (Δ + 1), |ψ r|
  let T : ℝ := ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0, |ψ r|
  have hψ0 : ψ 0 = -1 := psiSubspace_at_zero hq1 hR hd
  have hψR : 0 < ψ R := psiSubspace_at_R_pos hq2 hR hd
  have hL_ge1 : 1 ≤ L := by
    have hmem : 0 ∈ Finset.range (Δ + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum (f := fun r : ℕ ↦ |ψ r|) (fun r _ ↦ abs_nonneg (ψ r)) hmem
    simpa [L, hψ0] using h1
  have hL_pos : 0 < L := by linarith
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hl1 : l1Norm Φ = L := l1Norm_normSubspaceLinMat F hmℓ ψ
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hl1_0 : l1Norm Φ = 0 := by simp [l1Norm_eq_sum, h0]
    linarith
  have hsplit_L : L = |ψ 0| + |ψ R| + T := by
    have h0mem : 0 ∈ (Finset.range (Δ + 1)).erase R :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hRmem : R ∈ Finset.range (Δ + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.add_sum_erase ((Finset.range (Δ + 1)).erase R) (fun r : ℕ ↦ |ψ r|) h0mem
    have h2 := Finset.add_sum_erase (Finset.range (Δ + 1)) (fun r : ℕ ↦ |ψ r|) hRmem
    push_cast at h1 h2
    dsimp only [L, T]
    linarith
  have hnum_ge : (1 - δ - 2 * T) * L ≤
      (∑ S : SubspaceOfDim F n m, ∑ T' : SubspaceOfDim F n ℓ,
          match intersectProblem F n m ℓ 0 R S T' with
          | some b => signVal b * Φ S T'
          | none => 0) -
        δ * l1Norm Φ -
        ∑ S : SubspaceOfDim F n m, ∑ T' : SubspaceOfDim F n ℓ,
          if intersectProblem F n m ℓ 0 R S T' = none then |Φ S T'| else 0 := by
    have hdom_sum :
        (∑ S : SubspaceOfDim F n m, ∑ T' : SubspaceOfDim F n ℓ,
            match intersectProblem F n m ℓ 0 R S T' with
            | some b => signVal b * Φ S T'
            | none => 0) =
        -ψ 0 + ψ R := by
      have hpt (S : SubspaceOfDim F n m) (T' : SubspaceOfDim F n ℓ) :
          (match intersectProblem F n m ℓ 0 R S T' with
            | some b => signVal b * Φ S T'
            | none => 0) =
          -(if finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = 0 then Φ S T' else 0) +
          (if finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = R then Φ S T' else 0) := by
        rw [intersectProblem_apply]
        by_cases h0 : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = 0
        · simp [h0, hR.ne, signVal_false]
        · by_cases hR' : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = R
          · simp [hR', hR.ne', signVal_true]
          · simp [h0, hR']
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [sum_normSubspaceLinMat_of_inter_dim F hmℓ (by omega) ψ,
        sum_normSubspaceLinMat_of_inter_dim F hmℓ (by omega) ψ]
      simp
    have hout_sum :
        (∑ S : SubspaceOfDim F n m, ∑ T' : SubspaceOfDim F n ℓ,
            if intersectProblem F n m ℓ 0 R S T' = none then |Φ S T'| else 0) = T := by
      have hpt (S : SubspaceOfDim F n m) (T' : SubspaceOfDim F n ℓ) :
          (if intersectProblem F n m ℓ 0 R S T' = none then |Φ S T'| else 0) =
          ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0,
            if finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = r then |Φ S T'| else 0 := by
        have hd_le : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) ≤ Δ := by
          have h1 : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) ≤ m :=
            (Submodule.finrank_mono inf_le_left).trans_eq S.2
          have h2 : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) ≤ ℓ :=
            (Submodule.finrank_mono inf_le_right).trans_eq T'.2
          omega
        rw [intersectProblem_apply]
        by_cases h0 : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = 0
        · simp only [h0, ↓reduceIte, reduceCtorEq]
          symm
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          simp [Ne.symm hr0]
        · by_cases hR' : finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)) = R
          · simp only [hR', hR.ne', ↓reduceIte, reduceCtorEq]
            symm
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hrR : r ≠ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [Ne.symm hrR]
          · simp only [h0, hR', ↓reduceIte]
            symm
            rw [Finset.sum_eq_single (finrank F (S.1 ⊓ T'.1 : Submodule F (Fin n → F)))]
            · simp
            · intro r _ hrd; simp [Ne.symm hrd]
            · intro h
              exact absurd (Finset.mem_erase.mpr ⟨h0,
                Finset.mem_erase.mpr ⟨hR', Finset.mem_range.mpr (by omega)⟩⟩) h
      simp_rw [hpt]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrΔ : r ≤ Δ := Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2)
      exact sum_abs_normSubspaceLinMat_of_inter_dim F hmℓ hrΔ ψ
    rw [hdom_sum, hl1, hout_sum]
    have habs0 : |ψ 0| = -ψ 0 := by rw [hψ0]; norm_num
    have habsR : |ψ R| = ψ R := abs_of_pos hψR
    have h1 : -ψ 0 + ψ R - δ * L - T = (1 - δ) * L - 2 * T := by
      linarith [hsplit_L, habs0, habsR]
    rw [h1]
    nlinarith [hL_ge1, hT_nn]
  -- Spectral norm bound on `Φ = J̄_ψ^{n, m, ℓ}` (`eq:Jbar-spectral-norm-bound`).
  have hqb_m : 0 < qBinom q n m := qBinom_pos hq1 (by omega) (by omega)
  have hqb_ℓ : 0 < qBinom q n ℓ := qBinom_pos hq1 (by omega) (by omega)
  set C : ℝ := 8 * L * (√(qBinom q n m) * √(qBinom q n ℓ))⁻¹ *
    q ^ (-(((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4)
  have hC_pos : 0 < C := by positivity
  have hspec_le : specNorm Φ ≤ C := by
    refine specNorm_normSubspaceLinMat_le F hmℓ ψ hC_pos.le fun k hk ↦ ?_
    by_cases hk_small : k ≤ Δ - R - d₁ - d₂
    · obtain ⟨p, hpdeg, hpeval⟩ := normSubspaceLambda_poly hq1 hmℓ hk
      have hlam0 : normSubspaceLambdaPhi q n m ℓ ψ k = 0 := by
        rw [normSubspaceLambdaPhi_eq_sum]
        have hcongr :
            ∑ r ∈ Finset.range (Δ + 1), ψ r * normSubspaceLambda q n m ℓ r k =
            ∑ r ∈ Finset.range (Δ + 1), ψ r * p.eval (q ^ r) :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [hpeval r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
        rw [hcongr]
        exact sum_psiSubspace_poly_eq_zero hq1 hR hd p
          (hpdeg.trans (by exact_mod_cast hk_small))
      rw [hlam0, zero_mul, Real.sqrt_zero]
      exact hC_pos.le
    · push Not at hk_small
      have hlam_bd (m' ℓ' : ℕ) (hmℓ' : m' + ℓ' ≤ n) (hmin' : min m' ℓ' = Δ) :
          |normSubspaceLambdaPhi q n m' ℓ' ψ k| ≤
            8 * L * (qBinom q n m')⁻¹ * q ^ (-((k * (m' - Δ + d₂) : ℕ) : ℝ) / 2) := by
        rw [normSubspaceLambdaPhi_eq_sum]
        rw [hmin']
        have hqb_m' : 0 < qBinom q n m' := qBinom_pos hq1 (by omega) (by omega)
        have hdrop :
            ∑ r ∈ Finset.range (Δ + 1), ψ r * normSubspaceLambda q n m' ℓ' r k =
            ∑ r ∈ Finset.range (Δ - d₂ + 1), ψ r * normSubspaceLambda q n m' ℓ' r k := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_).symm
          rw [Finset.mem_range] at hr hnot
          have h0 : ψ r = 0 := psiSubspace_eq_zero hR hd (by omega) (by omega) (by omega) (by omega)
          rw [h0, zero_mul]
        rw [hdrop]
        calc |∑ r ∈ Finset.range (Δ - d₂ + 1), ψ r * normSubspaceLambda q n m' ℓ' r k|
            ≤ ∑ r ∈ Finset.range (Δ - d₂ + 1), |ψ r * normSubspaceLambda q n m' ℓ' r k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.range (Δ - d₂ + 1),
                |ψ r| * (8 * (qBinom q n m')⁻¹ * q ^ (-((k * (m' - Δ + d₂) : ℕ) : ℝ) / 2)) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hrle : r ≤ Δ - d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := abs_normSubspaceLambda_le hq2 hmℓ' (k := k) (by omega) (r := r) (by omega)
              refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
              have hle_exp : k * (m' - Δ + d₂) ≤ k * (m' - r) :=
                Nat.mul_le_mul_left k (by omega)
              have hR' : ((k * (m' - Δ + d₂) : ℕ) : ℝ) ≤ ((k * (m' - r) : ℕ) : ℝ) := by
                exact_mod_cast hle_exp
              linarith
          _ = (∑ r ∈ Finset.range (Δ - d₂ + 1), |ψ r|) *
                (8 * (qBinom q n m')⁻¹ * q ^ (-((k * (m' - Δ + d₂) : ℕ) : ℝ) / 2)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ L * (8 * (qBinom q n m')⁻¹ * q ^ (-((k * (m' - Δ + d₂) : ℕ) : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun _ _ _ ↦ abs_nonneg _)
          _ = 8 * L * (qBinom q n m')⁻¹ * q ^ (-((k * (m' - Δ + d₂) : ℕ) : ℝ) / 2) := by ring
      have h1 := hlam_bd m ℓ hmℓ rfl
      have h2 := hlam_bd ℓ m (by omega) (min_comm ℓ m)
      have hmul_le :
          normSubspaceLambdaPhi q n m ℓ ψ k * normSubspaceLambdaPhi q n ℓ m ψ k ≤ C ^ 2 := by
        have hnn := normSubspaceLambdaPhi_mul_nonneg F hmℓ hk ψ
        calc normSubspaceLambdaPhi q n m ℓ ψ k * normSubspaceLambdaPhi q n ℓ m ψ k
            = |normSubspaceLambdaPhi q n m ℓ ψ k * normSubspaceLambdaPhi q n ℓ m ψ k| :=
              (abs_of_nonneg hnn).symm
          _ = |normSubspaceLambdaPhi q n m ℓ ψ k| * |normSubspaceLambdaPhi q n ℓ m ψ k| :=
              abs_mul _ _
          _ ≤ (8 * L * (qBinom q n m)⁻¹ * q ^ (-((k * (m - Δ + d₂) : ℕ) : ℝ) / 2)) *
              (8 * L * (qBinom q n ℓ)⁻¹ * q ^ (-((k * (ℓ - Δ + d₂) : ℕ) : ℝ) / 2)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (8 * L) ^ 2 * ((qBinom q n m)⁻¹ * (qBinom q n ℓ)⁻¹) *
              q ^ (-((k * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 2) := by
              have hprod :
                  q ^ (-((k * (m - Δ + d₂) : ℕ) : ℝ) / 2) *
                    q ^ (-((k * (ℓ - Δ + d₂) : ℕ) : ℝ) / 2) =
                  q ^ (-((k * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 2) := by
                rw [← Real.rpow_add hq0]
                congr 1
                have heq : k * (m - Δ + d₂) + k * (ℓ - Δ + d₂) =
                    k * (m + ℓ - 2 * Δ + 2 * d₂) := by
                  rw [← Nat.mul_add]; congr 1; omega
                have hR' : ((k * (m - Δ + d₂) : ℕ) : ℝ) + ((k * (ℓ - Δ + d₂) : ℕ) : ℝ) =
                    ((k * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) := by
                  exact_mod_cast heq
                linarith
              calc _ = (8 * L) ^ 2 * ((qBinom q n m)⁻¹ * (qBinom q n ℓ)⁻¹) *
                      (q ^ (-((k * (m - Δ + d₂) : ℕ) : ℝ) / 2) *
                        q ^ (-((k * (ℓ - Δ + d₂) : ℕ) : ℝ) / 2)) := by ring
                _ = _ := by rw [hprod]
          _ ≤ (8 * L) ^ 2 * ((qBinom q n m)⁻¹ * (qBinom q n ℓ)⁻¹) *
              q ^ (-(((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_)
                (by positivity)
              have hle_k : (Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) ≤
                  k * (m + ℓ - 2 * Δ + 2 * d₂) :=
                Nat.mul_le_mul_right _ (by omega)
              have hR' : (((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) ≤
                  ((k * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) := by exact_mod_cast hle_k
              linarith
          _ = C ^ 2 := by
              dsimp only [C]
              conv_rhs =>
                rw [mul_pow, mul_pow, inv_pow, mul_pow (√(qBinom q n m)),
                  Real.sq_sqrt hqb_m.le, Real.sq_sqrt hqb_ℓ.le, mul_inv,
                  ← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq0.le]
              congr 1; congr 1; ring
      exact Real.sqrt_le_iff.mpr ⟨hC_pos.le, hmul_le⟩
  -- Combine numerator and denominator via `approxTraceNorm_ge_of_witness`.
  have hspec_pos : 0 < specNorm Φ := specNorm_pos_of_ne_zero hΦ_ne
  have hratio : ((1 - δ - 2 * T) * L) / C =
      (1 / 8 : ℝ) * (1 - δ - 2 * T) * √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ ((((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) := by
    dsimp only [C]
    have hqpow_eq :
        (q ^ (-(((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4))⁻¹ =
        q ^ ((((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) := by
      rw [← Real.rpow_neg hq0.le]
      congr 1; ring
    have hsm : √(qBinom q n m) ≠ 0 := (Real.sqrt_pos.mpr hqb_m).ne'
    have hsℓ : √(qBinom q n ℓ) ≠ 0 := (Real.sqrt_pos.mpr hqb_ℓ).ne'
    have hpow_ne :
        q ^ (-(((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos hq0 _).ne'
    rw [← hqpow_eq]
    field_simp [hL_pos.ne', hsm, hsℓ, hpow_ne]
  rw [← hratio]
  by_cases hneg : 1 - δ - 2 * T ≤ 0
  · have h1 : (1 - δ - 2 * T) * L / C ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hL_pos.le) hC_pos.le
    exact h1.trans (approxTraceNorm_nonneg _ _)
  · push Not at hneg
    have hnum_pos : 0 < (1 - δ - 2 * T) * L := mul_pos hneg hL_pos
    have hw := approxTraceNorm_ge_of_witness (intersectProblem F n m ℓ 0 R) hδ hΦ_ne
    refine le_trans ?_ hw
    rw [approxTraceWitnessVal_eq_div]
    calc (1 - δ - 2 * T) * L / C
        ≤ (1 - δ - 2 * T) * L / specNorm Φ :=
          div_le_div_of_nonneg_left hnum_pos.le hspec_pos hspec_le
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hspec_pos.le

/-- **Approximate trace norm lower bound for subspace intersection**
(`thm:approx-norm-subspace`, `eq:F-m-l-trace-norm`, `ff-rank.tex:5116`). -/
theorem approxTraceNorm_intersectProblem_ge (F : Type*) [Field F] [Fintype F]
    {n m ℓ R d₁ d₂ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    [DecidableEq (SubspaceOfDim F n ℓ)]
    (hR : 0 < R) (hmℓ : m + ℓ ≤ n) (hd : R + d₁ + d₂ ≤ min m ℓ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let Δ : ℕ := min m ℓ
    (1 / 8 : ℝ) * (1 - δ - 64 / q ^ (d₁ + 1)) *
        √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ ((((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) ≤
      approxTraceNorm (intersectProblem F n m ℓ 0 R) δ := by
  intro q Δ
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  by_cases hneg : 1 - δ - 64 / q ^ (d₁ + 1) ≤ 0
  · have hnn : 0 ≤ √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ ((((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) := by positivity
    have hle : (1 / 8 : ℝ) * (1 - δ - 64 / q ^ (d₁ + 1)) * √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ ((((Δ - R - d₁ - d₂ + 1) * (m + ℓ - 2 * Δ + 2 * d₂) : ℕ) : ℝ) / 4) ≤ 0 := by
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  have htail := sum_abs_psiSubspace_tail_le hq2 hR hd
  have htail' : 2 * ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0, |psiSubspace q Δ R d₁ d₂ r| ≤
      64 / q ^ (d₁ + 1) := by
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv] at htail
    have h64 : 2 * (32 / q ^ (d₁ + 1)) = 64 / q ^ (d₁ + 1) := by ring
    linarith
  have hcore := approxTraceNorm_intersectProblem_ge_core F hR hmℓ hd hδ
  dsimp only at hcore
  refine le_trans ?_ hcore
  gcongr

/-- **Alternate approximate trace norm lower bound** (`thm:approx-norm-subspace`,
`eq:F-m-l-trace-norm-alternate`, `ff-rank.tex:5117`):
`‖F‖_{Σ, δ} ≥ ((1 - δ) / 8) * \binom{n}{m}_q^{1/2} \binom{n}{ℓ}_q^{1/2} * q^{(m + ℓ - 2R)/4}`. -/
theorem approxTraceNorm_intersectProblem_ge_alt (F : Type*) [Field F] [Fintype F]
    {n m ℓ R : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    [DecidableEq (SubspaceOfDim F n ℓ)]
    (hR : 0 < R) (hRmin : R ≤ min m ℓ) (hmℓ : m + ℓ ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := (Fintype.card F : ℝ)
    ((1 - δ) / 8 : ℝ) * √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ (((m + ℓ - 2 * R : ℕ) : ℝ) / 4) ≤
      approxTraceNorm (intersectProblem F n m ℓ 0 R) δ := by
  intro q
  set Δ : ℕ := min m ℓ
  have hcore := approxTraceNorm_intersectProblem_ge_core F (d₁ := 0) (d₂ := Δ - R)
    hR hmℓ (by omega) hδ
  dsimp only at hcore
  have htail0 : ∑ r ∈ ((Finset.range (Δ + 1)).erase R).erase 0,
      |psiSubspace q Δ R 0 (Δ - R) r| = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hr
    rw [psiSubspace_eq_zero hR (by omega) (by omega) (by omega) hr.1 hr.2.1, abs_zero]
  rw [htail0] at hcore
  have hexp : (Δ - R - 0 - (Δ - R) + 1) * (m + ℓ - 2 * Δ + 2 * (Δ - R)) = m + ℓ - 2 * R := by
    have h1 : Δ - R - 0 - (Δ - R) + 1 = 1 := by omega
    have h2 : m + ℓ - 2 * Δ + 2 * (Δ - R) = m + ℓ - 2 * R := by omega
    rw [h1, one_mul, h2]
  rw [hexp] at hcore
  simpa [sub_zero, mul_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcore

end SubspaceDual

/-! ### Section 5.7: Communication lower bounds for subspace intersection -/

section SubspaceLowerBounds

/-- **Analytic exponent bound** (`claim:ell-R-m-R`, `eq:ell-R-m-R`, `ff-rank.tex:5308`). -/
theorem subspace_exponent_claim {q : ℝ} (hq : 2 ≤ q) {m ℓ R : ℕ}
    (hmℓ : ℓ ≤ m) (hRℓ : R ≤ ℓ) {γ : ℝ}
    (hγ1 : q ^ (-((ℓ - R : ℕ) : ℝ) + 23) ≤ γ)
    (hγ2 : (1 / 3 : ℝ) * q ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5)) ≤ γ)
    (hγ_le : γ ≤ 1) :
    (1 / 160 : ℝ) *
        (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) ≤
      (1 / 8 : ℝ) *
          ((ℓ - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) *
          ((m - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) -
        Real.logb q (1 / γ) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.rpow_pos_of_pos hq0 _) hγ1
  have hlog_pos : 0 < Real.log q := Real.log_pos hq1
  have hq7 : (128 : ℝ) ≤ q ^ 7 := by
    have : (2 : ℝ) ^ 7 ≤ q ^ 7 := pow_le_pow_left₀ (by norm_num) hq 7
    norm_num at this; exact this
  have hq23 : q ^ (23 : ℝ) ≤ q ^ (ℓ - R) * γ := by
    rw [← Real.rpow_natCast q (ℓ - R)]
    calc q ^ (23 : ℝ) = q ^ ((ℓ - R : ℕ) : ℝ) * q ^ (-((ℓ - R : ℕ) : ℝ) + 23) := by
          rw [← Real.rpow_add hq0]; congr 1; ring
      _ ≤ q ^ ((ℓ - R : ℕ) : ℝ) * γ :=
          mul_le_mul_of_nonneg_left hγ1 (Real.rpow_pos_of_pos hq0 _).le
  have hlog_128 : Real.logb q (128 / γ) ≤ 7 + Real.logb q (1 / γ) := by
    have h1 : 128 / γ ≤ q ^ 7 * (1 / γ) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hq7 hγ_pos.le
    calc Real.logb q (128 / γ)
        ≤ Real.logb q (q ^ 7 * (1 / γ)) := Real.logb_le_logb_of_le hq1 (by positivity) h1
      _ = Real.logb q (q ^ 7) + Real.logb q (1 / γ) :=
          Real.logb_mul (pow_pos hq0 7).ne' (by positivity)
      _ = 7 + Real.logb q (1 / γ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]; norm_num
  have hlog_inv_le1 : Real.logb q (1 / γ) ≤ ((ℓ - R : ℕ) : ℝ) - 23 := by
    have h1 : 1 / γ ≤ q ^ (((ℓ - R : ℕ) : ℝ) - 23) := by
      rw [div_le_iff₀ hγ_pos]
      calc (1 : ℝ) = q ^ (((ℓ - R : ℕ) : ℝ) - 23) * q ^ (-((ℓ - R : ℕ) : ℝ) + 23) := by
            rw [← Real.rpow_add hq0, show (((ℓ - R : ℕ) : ℝ) - 23) + (-((ℓ - R : ℕ) : ℝ) + 23) = 0
              by ring, Real.rpow_zero]
        _ ≤ q ^ (((ℓ - R : ℕ) : ℝ) - 23) * γ :=
            mul_le_mul_of_nonneg_left hγ1 (Real.rpow_pos_of_pos hq0 _).le
    calc Real.logb q (1 / γ)
        ≤ Real.logb q (q ^ (((ℓ - R : ℕ) : ℝ) - 23)) :=
          Real.logb_le_logb_of_le hq1 (by positivity) h1
      _ = ((ℓ - R : ℕ) : ℝ) - 23 := Real.logb_rpow hq0 hq1.ne'
  have hlog_inv_le2 : Real.logb q (1 / γ) ≤ (((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2 := by
    have h3 : (3 : ℝ) ≤ q ^ 2 := by nlinarith
    have h1 : 1 / γ ≤ q ^ ((((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2) := by
      rw [div_le_iff₀ hγ_pos]
      have h3inv : (1 : ℝ) ≤ q ^ (2 : ℝ) * (1 / 3) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
      calc (1 : ℝ) ≤ q ^ (2 : ℝ) * (1 / 3) := h3inv
        _ = q ^ ((((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2) *
              ((1 / 3 : ℝ) * q ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5))) := by
            have : q ^ ((((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2) *
                q ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5)) = q ^ (2 : ℝ) := by
              rw [← Real.rpow_add hq0]; congr 1; ring
            linarith
        _ ≤ q ^ ((((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2) * γ :=
            mul_le_mul_of_nonneg_left hγ2 (Real.rpow_pos_of_pos hq0 _).le
    calc Real.logb q (1 / γ)
        ≤ Real.logb q (q ^ ((((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2)) :=
          Real.logb_le_logb_of_le hq1 (by positivity) h1
      _ = (((m + ℓ - 2 * R : ℕ) : ℝ) / 5) + 2 := Real.logb_rpow hq0 hq1.ne'
  -- Bound the first factor `F₁ = (ℓ - R) - ⌊log_q(128/γ)⌋`.
  have hℓR_cast : ((ℓ - R : ℕ) : ℝ) = (ℓ : ℝ) - R := by rw [Nat.cast_sub hRℓ]
  have hmR_cast : ((m - R : ℕ) : ℝ) = (m : ℝ) - R := by rw [Nat.cast_sub (hRℓ.trans hmℓ)]
  have hmℓR_cast : ((m + ℓ - 2 * R : ℕ) : ℝ) = (m : ℝ) + ℓ - 2 * R := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hfloor_le : (Int.floor (Real.logb q (128 / γ)) : ℝ) ≤ Real.logb q (128 / γ) :=
    Int.floor_le _
  have hF1_ge16 : (16 : ℝ) ≤ (ℓ - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ) := by
    linarith [hℓR_cast, hfloor_le, hlog_128, hlog_inv_le1]
  have hceil_ℓ_le : (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) ≤ q * (q ^ (ℓ - R) * γ) := by
    have hlt : (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) < q ^ (ℓ - R) * γ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ q ^ (ℓ - R) * γ := by
      have : (1 : ℝ) ≤ q ^ (23 : ℝ) := Real.one_le_rpow hq1.le (by norm_num)
      linarith
    nlinarith
  have hceil_ℓ_pos : (0 : ℝ) < (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) := by
    have : 0 < q ^ (ℓ - R) * γ := by positivity
    exact_mod_cast Nat.ceil_pos.mpr this
  have hlog_ceil_ℓ :
      Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) ≤
        ((ℓ - R : ℕ) : ℝ) - Real.logb q (1 / γ) + 1 := by
    have h1 : Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) ≤
        Real.logb q (q * (q ^ (ℓ - R) * γ)) :=
      Real.logb_le_logb_of_le hq1 hceil_ℓ_pos hceil_ℓ_le
    have h2 : Real.logb q (q * (q ^ (ℓ - R) * γ)) =
        1 + ((ℓ - R : ℕ) : ℝ) - Real.logb q (1 / γ) := by
      rw [Real.logb_mul hq0.ne' (by positivity), Real.logb_self_eq_one hq1,
        Real.logb_mul (pow_pos hq0 _).ne' hγ_pos.ne', Real.logb_pow, Real.logb_self_eq_one hq1,
        mul_one, one_div, Real.logb_inv]
      ring
    linarith
  have hlog_ceil_ℓ_ge : (23 : ℝ) ≤ Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) := by
    have hle : q ^ (23 : ℝ) ≤ (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) := hq23.trans (Nat.le_ceil _)
    calc (23 : ℝ) = Real.logb q (q ^ (23 : ℝ)) := (Real.logb_rpow hq0 hq1.ne').symm
      _ ≤ Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) :=
          Real.logb_le_logb_of_le hq1 (Real.rpow_pos_of_pos hq0 _) hle
  have hF1_ge :
      (1 / 2 : ℝ) * (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) ≤
        (ℓ - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ) := by
    linarith [hℓR_cast, hfloor_le, hlog_128, hlog_ceil_ℓ, hlog_ceil_ℓ_ge]
  -- Bound the second factor `F₂ = (m - R) - ⌊log_q(128/γ)⌋ - (1/2) log_q(1/γ)`.
  have hceil_m_le : (Nat.ceil (q ^ (m - R) * γ) : ℝ) ≤ q ^ (m - R + 1) := by
    have hlt : (Nat.ceil (q ^ (m - R) * γ) : ℝ) < q ^ (m - R) * γ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : q ^ (m - R) * γ ≤ q ^ (m - R) := mul_le_of_le_one_right (pow_pos hq0 _).le hγ_le
    have h2 : (1 : ℝ) ≤ q ^ (m - R) := one_le_pow₀ hq1.le
    rw [pow_succ]
    nlinarith
  have hceil_m_pos : (0 : ℝ) < (Nat.ceil (q ^ (m - R) * γ) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
  have hlog_ceil_m : Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) ≤ (m - R : ℝ) + 1 := by
    calc Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ)
        ≤ Real.logb q (q ^ (m - R + 1)) :=
          Real.logb_le_logb_of_le hq1 hceil_m_pos hceil_m_le
      _ = ((m - R + 1 : ℕ) : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]
      _ = (m - R : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one, hmR_cast]
  have hF2_ge :
      (1 / 10 : ℝ) * (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) ≤
        (m - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ) - (1 / 2) * Real.logb q (1 / γ) := by
    have hmin_avg :
        Real.logb q (1 / γ) ≤
          (1 / 3 : ℝ) * (((m - R : ℝ) - 23)) + (2 / 3 : ℝ) * ((2 / 5 : ℝ) * (m - R : ℝ) + 2) := by
      have hm_ge_ℓ : (ℓ : ℝ) ≤ m := by exact_mod_cast hmℓ
      have h1' : Real.logb q (1 / γ) ≤ (m - R : ℝ) - 23 := by linarith [hlog_inv_le1, hℓR_cast]
      have h2' : Real.logb q (1 / γ) ≤ (2 / 5 : ℝ) * (m - R : ℝ) + 2 := by
        linarith [hlog_inv_le2, hmℓR_cast]
      linarith
    linarith [hfloor_le, hlog_128, hmin_avg, hlog_ceil_m]
  have hlog_nn : 0 ≤ Real.logb q (1 / γ) := by
    apply Real.logb_nonneg hq1
    rw [one_le_div hγ_pos]
    exact hγ_le
  have h1 :
      (1 / 8 : ℝ) * ((ℓ - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) *
          ((m - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ) - (1 / 2) * Real.logb q (1 / γ)) ≤
      (1 / 8 : ℝ) * ((ℓ - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) *
          ((m - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) -
        Real.logb q (1 / γ) := by
    have hmul := mul_le_mul_of_nonneg_right hF1_ge16 hlog_nn
    linarith
  have hceil_m_ge1 : (1 : ℝ) ≤ (Nat.ceil (q ^ (m - R) * γ) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
  have hlog_m_nn : 0 ≤ Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) :=
    Real.logb_nonneg hq1 hceil_m_ge1
  have h2 :
      (1 / 160 : ℝ) * (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) ≤
      (1 / 8 : ℝ) * ((ℓ - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) *
          ((m - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ) -
            (1 / 2) * Real.logb q (1 / γ)) := by
    have hprod := mul_le_mul hF1_ge hF2_ge (by positivity) (by linarith)
    have hscale :
        (1 / 160 : ℝ) * (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) =
        (1 / 8 : ℝ) *
          (((1 / 2 : ℝ) * (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1)) *
            ((1 / 10 : ℝ) * (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1))) := by ring
    linarith [hprod, hscale]
  exact h2.trans h1

/-- Canonical approximate trace norm lower bound (`eq:INTERSECT-trace-norm`,
`ff-rank.tex:5242`) with explicit constant `c' = 1 / 960`. -/
private theorem approxTraceNorm_intersectProblem_canonical (F : Type*) [Field F] [Fintype F]
    {n m ℓ R : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    [DecidableEq (SubspaceOfDim F n ℓ)]
    (hR : 0 < R) (hRmin : R ≤ min m ℓ) (hRmax : R < max m ℓ) (hmℓ : m + ℓ ≤ n)
    {γ : ℝ} (hγ_lo : (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5)) ≤ γ)
    (hγ_hi : γ ≤ 1) :
    let q : ℝ := (Fintype.card F : ℝ)
    (1 / 24 : ℝ) * √(qBinom q n m) * √(qBinom q n ℓ) *
        q ^ ((1 / 960 : ℝ) *
          (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1)) ≤
      approxTraceNorm (intersectProblem F n m ℓ 0 R) (1 - γ) := by
  classical
  -- Reduce to the symmetric case `ℓ ≤ m`.
  suffices hsym : ∀ (m' ℓ' : ℕ) [Fintype (SubspaceOfDim F n m')] [Fintype (SubspaceOfDim F n ℓ')]
      [DecidableEq (SubspaceOfDim F n ℓ')],
      R ≤ ℓ' → ℓ' ≤ m' → R < m' → m' + ℓ' ≤ n →
      (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m' + ℓ' - 2 * R : ℕ) : ℝ) / 5)) ≤ γ →
      let q : ℝ := (Fintype.card F : ℝ)
      (1 / 24 : ℝ) * √(qBinom q n m') * √(qBinom q n ℓ') *
          q ^ ((1 / 960 : ℝ) *
            (Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1)) ≤
        approxTraceNorm (intersectProblem F n m' ℓ' 0 R) (1 - γ) by
    rcases le_total ℓ m with hℓm | hmℓ'
    · exact hsym m ℓ (by omega) hℓm (by omega) hmℓ hγ_lo
    · have hswap :
          approxTraceNorm (intersectProblem F n ℓ m 0 R) (1 - γ) =
            approxTraceNorm (intersectProblem F n m ℓ 0 R) (1 - γ) := by
        have hle_dir : ∀ (a b : ℕ) [Fintype (SubspaceOfDim F n a)] [Fintype (SubspaceOfDim F n b)]
            [DecidableEq (SubspaceOfDim F n a)] [DecidableEq (SubspaceOfDim F n b)],
            approxTraceNorm (intersectProblem F n a b 0 R) (1 - γ) ≤
              approxTraceNorm (intersectProblem F n b a 0 R) (1 - γ) := by
          intro a b _ _ _ _
          refine le_approxTraceNorm_of_forall (by linarith) fun M hM ↦ ?_
          have hMt : IsApproxSign (intersectProblem F n a b 0 R) (1 - γ) Mᵀ := by
            constructor
            · intro S T v h
              have h' : intersectProblem F n b a 0 R T S = some v := by
                rw [intersectProblem_apply] at h ⊢; rwa [inf_comm]
              simpa [Matrix.transpose_apply] using hM.1 T S v h'
            · intro S T h
              have h' : intersectProblem F n b a 0 R T S = none := by
                rw [intersectProblem_apply] at h ⊢; rwa [inf_comm]
              simpa [Matrix.transpose_apply] using hM.2 T S h'
          have htr : traceNorm Mᵀ = traceNorm M := by
            rw [traceNorm_eq_sum_singularValues, traceNorm_eq_sum_singularValues]
            have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
            rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
            rw [h, LinearMap.singularValues_adjoint]
          rw [← htr]
          exact approxTraceNorm_le_of_isApproxSign hMt
        exact le_antisymm (hle_dir ℓ m) (hle_dir m ℓ)
      rw [← hswap]
      have hres := hsym ℓ m (by omega) hmℓ' (by omega) (by omega)
        (by simpa only [Nat.add_comm ℓ m] using hγ_lo)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hres
  intro m' ℓ' _ _ _ hRℓ hℓm hRm hmℓ' hγ_lo'
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo'
  have hδ : 0 ≤ 1 - γ := by linarith
  by_cases hγ_small : γ ≤ q ^ (-((ℓ' - R : ℕ) : ℝ) + 23)
  · -- Case 1: `γ ≤ q^{-(ℓ' - R) + 23}` via `approxTraceNorm_intersectProblem_ge_alt`.
    have halt := approxTraceNorm_intersectProblem_ge_alt F hR (by omega) hmℓ' hδ
    have h1m : 1 - (1 - γ) = γ := by ring
    rw [h1m] at halt
    refine le_trans ?_ halt
    have hqb_nn : 0 ≤ √(qBinom q n m') * √(qBinom q n ℓ') := by positivity
    have hfactor :
        (1 / 24 : ℝ) * q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 20) ≤
          (γ / 8 : ℝ) * q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 4) := by
      calc (1 / 24 : ℝ) * q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 20)
          = ((1 / 3 : ℝ) * q ^ (-(((m' + ℓ' - 2 * R : ℕ) : ℝ) / 5)) / 8) *
              q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 4) := by
            have hpow : q ^ (-(((m' + ℓ' - 2 * R : ℕ) : ℝ) / 5)) *
                q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 4) =
                q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 20) := by
              rw [← Real.rpow_add hq0]; congr 1; ring
            linarith
        _ ≤ (γ / 8 : ℝ) * q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 4) := by
            gcongr
    have hexp_le :
        (1 / 960 : ℝ) *
          (Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1) ≤
        ((m' + ℓ' - 2 * R : ℕ) : ℝ) / 20 := by
      have hceil_ℓ_le : (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) ≤ q ^ (23 : ℕ) := by
        have h1 : q ^ (ℓ' - R) * γ ≤ q ^ (23 : ℕ) := by
          rw [← Real.rpow_natCast q (ℓ' - R), ← Real.rpow_natCast q 23]
          calc q ^ ((ℓ' - R : ℕ) : ℝ) * γ
              ≤ q ^ ((ℓ' - R : ℕ) : ℝ) * q ^ (-((ℓ' - R : ℕ) : ℝ) + 23) :=
                mul_le_mul_of_nonneg_left hγ_small (Real.rpow_pos_of_pos hq0 _).le
            _ = q ^ (23 : ℝ) := by rw [← Real.rpow_add hq0]; congr 1; ring
        have hnat : q ^ (23 : ℕ) = ((Fintype.card F ^ 23 : ℕ) : ℝ) := by simp [q]
        rw [hnat] at h1 ⊢
        exact_mod_cast Nat.ceil_le.mpr h1
      have hceil_m_le : (Nat.ceil (q ^ (m' - R) * γ) : ℝ) ≤ q ^ (m' - R) := by
        have h1 : q ^ (m' - R) * γ ≤ q ^ (m' - R) :=
          mul_le_of_le_one_right (pow_pos hq0 _).le hγ_hi
        have hnat : q ^ (m' - R) = ((Fintype.card F ^ (m' - R) : ℕ) : ℝ) := by simp [q]
        rw [hnat] at h1 ⊢
        exact_mod_cast Nat.ceil_le.mpr h1
      have hlog_ℓ : Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1 ≤ 24 := by
        have hpos : (0 : ℝ) < (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) := by
          exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
        have h1 := Real.logb_le_logb_of_le hq1 hpos hceil_ℓ_le
        rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at h1
        norm_num at h1; linarith
      have hlog_m : Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1 ≤ ((m' - R : ℕ) : ℝ) + 1 := by
        have hpos : (0 : ℝ) < (Nat.ceil (q ^ (m' - R) * γ) : ℝ) := by
          exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
        have h1 := Real.logb_le_logb_of_le hq1 hpos hceil_m_le
        rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at h1
        linarith
      have hlog_m_nn : 0 ≤ Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1 := by
        have hge1 : (1 : ℝ) ≤ (Nat.ceil (q ^ (m' - R) * γ) : ℝ) := by
          exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
        linarith [Real.logb_nonneg hq1 hge1]
      have hlog_ℓ_nn : 0 ≤ Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1 := by
        have hge1 : (1 : ℝ) ≤ (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) := by
          exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
        linarith [Real.logb_nonneg hq1 hge1]
      have hmR_ge1 : (1 : ℝ) ≤ ((m' - R : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m' - R by omega)
      have hmℓ_ge : ((m' - R : ℕ) : ℝ) ≤ ((m' + ℓ' - 2 * R : ℕ) : ℝ) := by
        exact_mod_cast (show m' - R ≤ m' + ℓ' - 2 * R by omega)
      have hprod := mul_le_mul hlog_m hlog_ℓ hlog_ℓ_nn (by linarith)
      linarith
    set E : ℝ := (1 / 960 : ℝ) *
      (Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1) *
      (Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1)
    have hpow_le : q ^ E ≤ q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le
    calc (1 / 24 : ℝ) * √(qBinom q n m') * √(qBinom q n ℓ') * q ^ E
        = (√(qBinom q n m') * √(qBinom q n ℓ')) * ((1 / 24 : ℝ) * q ^ E) := by ring
      _ ≤ (√(qBinom q n m') * √(qBinom q n ℓ')) *
            ((1 / 24 : ℝ) * q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 20)) := by gcongr
      _ ≤ (√(qBinom q n m') * √(qBinom q n ℓ')) *
            ((γ / 8 : ℝ) * q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 4)) := by gcongr
      _ = (γ / 8 : ℝ) * √(qBinom q n m') * √(qBinom q n ℓ') *
            q ^ (((m' + ℓ' - 2 * R : ℕ) : ℝ) / 4) := by ring
  · -- Case 2: `γ ≥ q^{-(ℓ' - R) + 23}` via `approxTraceNorm_intersectProblem_ge`
    -- and `subspace_exponent_claim`.
    push Not at hγ_small
    have hlog_ge0 : 0 ≤ Real.logb q (128 / γ) := by
      apply Real.logb_nonneg hq1
      rw [one_le_div hγ_pos]; linarith
    let d₁ : ℕ := Nat.floor (Real.logb q (128 / γ))
    let d₂ : ℕ := (ℓ' - R - d₁ + 1) / 2
    have hd1_int_eq : (d₁ : ℤ) = Int.floor (Real.logb q (128 / γ)) := by
      symm; rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast Nat.floor_le hlog_ge0, by exact_mod_cast Nat.lt_floor_add_one _⟩
    have hd1_int : (d₁ : ℝ) = (Int.floor (Real.logb q (128 / γ)) : ℝ) := by
      exact_mod_cast hd1_int_eq
    have hd1_le : d₁ ≤ ℓ' - R := by
      have hq7 : (128 : ℝ) ≤ q ^ 7 := by
        have : (2 : ℝ) ^ 7 ≤ q ^ 7 := pow_le_pow_left₀ (by norm_num) hq2 7
        norm_num at this; exact this
      have hle : 128 / γ ≤ q ^ (ℓ' - R) := by
        rw [div_le_iff₀ hγ_pos, ← Real.rpow_natCast q (ℓ' - R)]
        calc (128 : ℝ) ≤ q ^ (7 : ℕ) := hq7
          _ ≤ q ^ (23 : ℝ) := by
              rw [← Real.rpow_natCast q 7]
              exact Real.rpow_le_rpow_of_exponent_le hq1.le (by norm_num)
          _ = q ^ ((ℓ' - R : ℕ) : ℝ) * q ^ (-((ℓ' - R : ℕ) : ℝ) + 23) := by
              rw [← Real.rpow_add hq0]; congr 1; ring
          _ ≤ q ^ ((ℓ' - R : ℕ) : ℝ) * γ :=
              mul_le_mul_of_nonneg_left hγ_small.le (Real.rpow_pos_of_pos hq0 _).le
      have hlog_le : Real.logb q (128 / γ) ≤ ((ℓ' - R : ℕ) : ℝ) := by
        calc Real.logb q (128 / γ)
            ≤ Real.logb q (q ^ (ℓ' - R)) :=
              Real.logb_le_logb_of_le hq1 (by positivity) hle
          _ = ((ℓ' - R : ℕ) : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]
      exact Nat.floor_le_of_le hlog_le
    have hmin_eq : min m' ℓ' = ℓ' := min_eq_right hℓm
    have hd_sum : R + d₁ + d₂ ≤ min m' ℓ' := by omega
    have hmain := approxTraceNorm_intersectProblem_ge F (d₁ := d₁) (d₂ := d₂) hR hmℓ' hd_sum hδ
    dsimp only at hmain
    rw [hmin_eq] at hmain
    refine le_trans ?_ hmain
    have h64 : 64 / q ^ (d₁ + 1) ≤ γ / 2 := by
      have hlt : Real.logb q (128 / γ) < (d₁ + 1 : ℕ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb q (128 / γ))
      have hpow : 128 / γ < q ^ (d₁ + 1) := by
        calc 128 / γ = q ^ Real.logb q (128 / γ) :=
              (Real.rpow_logb hq0 hq1.ne' (by positivity)).symm
          _ < q ^ ((d₁ + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1 hlt
          _ = q ^ (d₁ + 1) := Real.rpow_natCast q _
      rw [div_lt_iff₀ hγ_pos] at hpow
      rw [div_le_iff₀ (pow_pos hq0 _)]
      linarith
    have hcoeff : γ / 2 ≤ 1 - (1 - γ) - 64 / q ^ (d₁ + 1) := by linarith
    have hexp1 :
        (((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8 ≤
          (((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) : ℕ) : ℝ) / 4 := by
      have hnat : (ℓ' - R - d₁) * (m' - R - d₁) ≤
          2 * ((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂)) := by
        have ha : ℓ' - R - d₁ ≤ 2 * (ℓ' - R - d₁ - d₂ + 1) := by omega
        have hb : m' - R - d₁ ≤ m' + ℓ' - 2 * ℓ' + 2 * d₂ := by omega
        calc (ℓ' - R - d₁) * (m' - R - d₁)
            ≤ (2 * (ℓ' - R - d₁ - d₂ + 1)) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) :=
              Nat.mul_le_mul ha hb
          _ = 2 * ((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂)) := by ring
      have hR' : (((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) ≤
          2 * (((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hclaim := subspace_exponent_claim hq2 hℓm hRℓ hγ_small.le hγ_lo' hγ_hi
    have hprod_cast :
        (((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) =
        ((ℓ' - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) *
          ((m' - R : ℝ) - (Int.floor (Real.logb q (128 / γ)) : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hd1_le, Nat.cast_sub (hd1_le.trans (by omega)),
        Nat.cast_sub hRℓ, Nat.cast_sub (hRℓ.trans hℓm), hd1_int]
    have hγ_pow :
        γ * q ^ ((((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8) =
        q ^ ((((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8 - Real.logb q (1 / γ)) := by
      have hγ_eq : γ = q ^ (-Real.logb q (1 / γ)) := by
        rw [Real.rpow_neg hq0.le, Real.rpow_logb hq0 hq1.ne' (by positivity), one_div, inv_inv]
      conv_lhs => rw [hγ_eq]
      rw [← Real.rpow_add hq0]
      congr 1; ring
    set E : ℝ := (1 / 960 : ℝ) *
      (Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1) *
      (Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1)
    have hexp_final :
        E ≤ (((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8 - Real.logb q (1 / γ) := by
      have hpos_m : 0 ≤ Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1 := by
        have hge1 : (1 : ℝ) ≤ (Nat.ceil (q ^ (m' - R) * γ) : ℝ) := by
          exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
        linarith [Real.logb_nonneg hq1 hge1]
      have hpos_ℓ : 0 ≤ Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1 := by
        have hge1 : (1 : ℝ) ≤ (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) := by
          exact_mod_cast Nat.ceil_pos.mpr (mul_pos (pow_pos hq0 _) hγ_pos)
        linarith [Real.logb_nonneg hq1 hge1]
      rw [hprod_cast]
      have hle160 :
          E ≤ (1 / 160 : ℝ) * (Real.logb q (Nat.ceil (q ^ (m' - R) * γ) : ℝ) + 1) *
              (Real.logb q (Nat.ceil (q ^ (ℓ' - R) * γ) : ℝ) + 1) := by
        dsimp only [E]
        have hnn := mul_nonneg hpos_m hpos_ℓ
        linarith
      linarith
    have hpow_chain :
        (1 / 24 : ℝ) * q ^ E ≤
        (1 / 8 : ℝ) * (1 - (1 - γ) - 64 / q ^ (d₁ + 1)) *
          q ^ ((((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) : ℕ) : ℝ) / 4) := by
      calc (1 / 24 : ℝ) * q ^ E
          ≤ (1 / 16 : ℝ) *
              q ^ ((((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8 - Real.logb q (1 / γ)) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le hq1.le hexp_final
            have hnn := (Real.rpow_pos_of_pos hq0
              ((((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8 - Real.logb q (1 / γ))).le
            linarith
        _ = (1 / 8 : ℝ) * (γ / 2) * q ^ ((((ℓ' - R - d₁) * (m' - R - d₁) : ℕ) : ℝ) / 8) := by
            rw [← hγ_pow]; ring
        _ ≤ (1 / 8 : ℝ) * (1 - (1 - γ) - 64 / q ^ (d₁ + 1)) *
              q ^ ((((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) : ℕ) : ℝ) / 4) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le hq1.le hexp1
            exact mul_le_mul (by linarith) h1 (Real.rpow_pos_of_pos hq0 _).le (by linarith)
    calc (1 / 24 : ℝ) * √(qBinom q n m') * √(qBinom q n ℓ') * q ^ E
        = (√(qBinom q n m') * √(qBinom q n ℓ')) * ((1 / 24 : ℝ) * q ^ E) := by ring
      _ ≤ (√(qBinom q n m') * √(qBinom q n ℓ')) *
            ((1 / 8 : ℝ) * (1 - (1 - γ) - 64 / q ^ (d₁ + 1)) *
              q ^ ((((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hpow_chain (by positivity)
      _ = (1 / 8 : ℝ) * (1 - (1 - γ) - 64 / q ^ (d₁ + 1)) * √(qBinom q n m') * √(qBinom q n ℓ') *
            q ^ ((((ℓ' - R - d₁ - d₂ + 1) * (m' + ℓ' - 2 * ℓ' + 2 * d₂) : ℕ) : ℝ) / 4) := by
          ring

/-- Coordinate-basis helper: `1 ≤ qcc ε (intersectProblem F n m ℓ r R)` whenever
`m + ℓ ≤ n + r`, `r < R ≤ min m ℓ`, and `ε < 1 / 2`. -/
private theorem one_le_qcc_intersectProblem (F : Type*) [Field F] {n m ℓ r R : ℕ}
    (hr_lo : m + ℓ ≤ n + r) (hrR : r < R) (hRmin : R ≤ min m ℓ) {ε : ℝ} (hε : ε < 1 / 2) :
    (1 : ℕ∞) ≤ qcc ε (intersectProblem F n m ℓ r R) := by
  classical
  let coordSub (s : Finset (Fin n)) : Submodule F (Fin n → F) :=
    Submodule.span F ((fun i : Fin n ↦ Pi.single i (1 : F)) '' (s : Set (Fin n)))
  have hmem_coord (s : Finset (Fin n)) (v : Fin n → F) :
      v ∈ coordSub s ↔ ∀ i, i ∉ s → v i = 0 := by
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun w _ ↦ ∀ i, i ∉ s → w i = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩ i hi
        exact Pi.single_eq_of_ne (fun h ↦ hi (by rwa [h])) 1
      · intro _ _; rfl
      · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
      · intro c x _ hx i hi; simp [hx i hi]
    · intro hv
      have hdecomp : v = ∑ i ∈ s, v i • Pi.single i (1 : F) := by
        ext j
        rw [Finset.sum_apply]
        by_cases hj : j ∈ s
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
          · intro h; exact absurd hj h
        · rw [hv j hj]
          exact (Finset.sum_eq_zero fun i hi ↦ by
            simp [Pi.single_eq_of_ne (fun h : j = i ↦ hj (h ▸ hi))]).symm
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hdim_coord (s : Finset (Fin n)) : finrank F (coordSub s) = s.card := by
    let e : coordSub s ≃ₗ[F] (s → F) :=
      { toFun := fun v i ↦ v.1 i.1
        invFun := fun f ↦ ⟨fun j ↦ if h : j ∈ s then f ⟨j, h⟩ else 0,
          (hmem_coord s _).mpr fun j hj ↦ by simp [hj]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by
          apply Subtype.ext; ext j
          by_cases hj : j ∈ s
          · simp [hj]
          · simp [hj, (hmem_coord s v.1).mp v.2 j hj]
        right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj] }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hinf_coord (s t : Finset (Fin n)) : coordSub s ⊓ coordSub t = coordSub (s ∩ t) := by
    ext v; simp only [Submodule.mem_inf, hmem_coord, Finset.mem_inter, not_and_or]
    constructor
    · rintro ⟨hs, ht⟩ i (hi | hi)
      · exact hs i hi
      · exact ht i hi
    · intro h; exact ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩
  let sFirst (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hcard_first {k : ℕ} (hk : k ≤ n) : (sFirst k).card = k := by
    have hbij : (sFirst k).card = (Finset.univ : Finset (Fin k)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  let sSplit (a b c : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ i.1 < a ∨ (b ≤ i.1 ∧ i.1 < b + c)
  have hcard_split {a b c : ℕ} (hab : a ≤ b) (hbn : b + c ≤ n) : (sSplit a b c).card = a + c := by
    have hdisj : Disjoint (sFirst a)
        (Finset.univ.filter fun i : Fin n ↦ b ≤ i.1 ∧ i.1 < b + c) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [sFirst, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : sSplit a b c =
        sFirst a ∪ (Finset.univ.filter fun i : Fin n ↦ b ≤ i.1 ∧ i.1 < b + c) := by
      ext i; simp [sSplit, sFirst]
    have hcard2 : (Finset.univ.filter fun i : Fin n ↦ b ≤ i.1 ∧ i.1 < b + c).card = c := by
      have hbij := Finset.card_bij (s := Finset.univ.filter fun i : Fin n ↦ b ≤ i.1 ∧ i.1 < b + c)
        (t := (Finset.univ : Finset (Fin c)))
        (fun i hi ↦ ⟨i.1 - b, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ h₁ i₂ h₂ h ↦ by
          have hv : i₁.1 - b = i₂.1 - b := congrArg (Fin.val (n := c)) h
          have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨b + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
      simpa using hbij
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_first (by omega), hcard2]
  have hinter_first_split {a b c : ℕ} (hab : a ≤ b) : sFirst b ∩ sSplit a b c = sFirst a := by
    ext i; simp only [Finset.mem_inter, sFirst, sSplit, Finset.mem_filter, Finset.mem_univ,
      true_and]; omega
  let T₀ : SubspaceOfDim F n ℓ := ⟨coordSub (sFirst ℓ), by rw [hdim_coord, hcard_first (by omega)]⟩
  let S₁ : SubspaceOfDim F n m :=
    ⟨coordSub (sSplit r ℓ (m - r)), by rw [hdim_coord, hcard_split (by omega) (by omega)]; omega⟩
  let S₂ : SubspaceOfDim F n m :=
    ⟨coordSub (sSplit R ℓ (m - R)), by rw [hdim_coord, hcard_split (by omega) (by omega)]; omega⟩
  let S₀ : SubspaceOfDim F n m := ⟨coordSub (sFirst m), by rw [hdim_coord, hcard_first (by omega)]⟩
  let T₁ : SubspaceOfDim F n ℓ :=
    ⟨coordSub (sSplit r m (ℓ - r)), by rw [hdim_coord, hcard_split (by omega) (by omega)]; omega⟩
  let T₂ : SubspaceOfDim F n ℓ :=
    ⟨coordSub (sSplit R m (ℓ - R)), by rw [hdim_coord, hcard_split (by omega) (by omega)]; omega⟩
  have hS1T0 : finrank F (S₁.1 ⊓ T₀.1 : Submodule F (Fin n → F)) = r := by
    dsimp only [S₁, T₀]; rw [inf_comm, hinf_coord, hinter_first_split (by omega), hdim_coord,
      hcard_first (by omega)]
  have hS2T0 : finrank F (S₂.1 ⊓ T₀.1 : Submodule F (Fin n → F)) = R := by
    dsimp only [S₂, T₀]; rw [inf_comm, hinf_coord, hinter_first_split (by omega), hdim_coord,
      hcard_first (by omega)]
  have hS0T1 : finrank F (S₀.1 ⊓ T₁.1 : Submodule F (Fin n → F)) = r := by
    dsimp only [S₀, T₁]; rw [hinf_coord, hinter_first_split (by omega), hdim_coord,
      hcard_first (by omega)]
  have hS0T2 : finrank F (S₀.1 ⊓ T₂.1 : Submodule F (Fin n → F)) = R := by
    dsimp only [S₀, T₂]; rw [hinf_coord, hinter_first_split (by omega), hdim_coord,
      hcard_first (by omega)]
  refine one_le_qcc_of_flips hε (x₁ := S₁) (x₂ := S₂) (y₀ := T₀)
    (x₀ := S₀) (y₁ := T₁) (y₂ := T₂) ?_ ?_
  · exact ⟨by simp [intersectProblem_apply, hS1T0],
      by simp [intersectProblem_apply, hS2T0, hrR.ne']⟩
  · exact ⟨by simp [intersectProblem_apply, hS0T1],
      by simp [intersectProblem_apply, hS0T2, hrR.ne']⟩

/-- **Canonical quantum communication lower bound for subspace intersection**
(`lem:INTERSECT-cc-lower-bound-canonical`, `eq:INTERSECT-cc-lower-bound-canonical`,
`ff-rank.tex:5206`): with explicit constant `c = 1 / 8640`, for `0 < R ≤ min m ℓ`,
`R < max m ℓ`, `m + ℓ ≤ n`, and `γ ∈ [(1/3) q^{-(m + ℓ - 2R)/5}, 1]`, every entangled quantum
protocol solving `INTERSECT_{0, R}^{F, n, m, ℓ}` to error `(1 - γ) / 2` has cost at least
`(1 / 8640) * (log_q ⌈q^{m - R} γ⌉ + 1) * (log_q ⌈q^{ℓ - R} γ⌉ + 1) * log₂ q`. -/
theorem qcc_intersectProblem_zero_ge (F : Type*) [Field F] [Fintype F]
    {n m ℓ R : ℕ} (hR : 0 < R) (hRmin : R ≤ min m ℓ) (hRmax : R < max m ℓ) (hmℓ : m + ℓ ≤ n)
    {γ : ℝ} (hγ_lo : (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5)) ≤ γ)
    (hγ_hi : γ ≤ 1)
    (P : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ))
    (hP : P.Solves ((1 - γ) / 2) (intersectProblem F n m ℓ 0 R)) :
    let q : ℝ := (Fintype.card F : ℝ)
    (1 / 8640 : ℝ) *
        (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) *
        Real.logb 2 q ≤
      (P.cost : ℝ) := by
  classical
  intro q
  let := subspaceFintype F n m
  let := subspaceFintype F n ℓ
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  -- Non-constancy gives `1 ≤ P.cost`.
  have hcost1 : (1 : ℝ) ≤ (P.cost : ℝ) := by
    have hq1_le := one_le_qcc_intersectProblem F (r := 0) (R := R) (by omega) hR hRmin
      (ε := (1 - γ) / 2) (by linarith)
    have hle : qcc ((1 - γ) / 2) (intersectProblem F n m ℓ 0 R) ≤ P.cost := qcc_le_cost hP
    have hnat : 1 ≤ P.cost := by exact_mod_cast hq1_le.trans hle
    exact_mod_cast hnat
  -- Approximate trace norm method gives `2^(2 * P.cost) ≥ (1/72) * q^((1/960) * L)`.
  set L : ℝ := (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
    (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1)
  have hlb := approxTraceNorm_intersectProblem_canonical F hR hRmin hRmax hmℓ hγ_lo hγ_hi
  have h4 := four_pow_cost_ge_approxTraceNorm (by linarith : 0 ≤ (1 - γ) / 2) hP
  have h2ε : 2 * ((1 - γ) / 2) = 1 - γ := by ring
  rw [h2ε] at h4
  have hcard_m : (Fintype.card (SubspaceOfDim F n m) : ℝ) = qBinom q n m :=
    fintype_card_subspaceOfDim F
  have hcard_ℓ : (Fintype.card (SubspaceOfDim F n ℓ) : ℝ) = qBinom q n ℓ :=
    fintype_card_subspaceOfDim F
  have hqb_m : 0 < qBinom q n m := qBinom_pos hq1 (by omega) (by omega)
  have hqb_ℓ : 0 < qBinom q n ℓ := qBinom_pos hq1 (by omega) (by omega)
  rw [hcard_m, hcard_ℓ, Real.sqrt_mul hqb_m.le] at h4
  have hub : approxTraceNorm (intersectProblem F n m ℓ 0 R) (1 - γ) ≤
      3 * (√(qBinom q n m) * √(qBinom q n ℓ)) * (2 : ℝ) ^ (2 * P.cost) := by
    have h4eq : (4 : ℝ) ^ P.cost = (2 : ℝ) ^ (2 * P.cost) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4eq, div_le_iff₀ (by positivity)] at h4
    linarith
  have hcomb : (1 / 24 : ℝ) * √(qBinom q n m) * √(qBinom q n ℓ) * q ^ ((1 / 960 : ℝ) * L) ≤
      3 * (√(qBinom q n m) * √(qBinom q n ℓ)) * (2 : ℝ) ^ (2 * P.cost) := by
    have h1 := hlb.trans hub
    simpa only [L, mul_assoc] using h1
  have hsqrt_pos : 0 < √(qBinom q n m) * √(qBinom q n ℓ) :=
    mul_pos (Real.sqrt_pos.mpr hqb_m) (Real.sqrt_pos.mpr hqb_ℓ)
  have hpow_ge : (1 / 72 : ℝ) * q ^ ((1 / 960 : ℝ) * L) ≤ (2 : ℝ) ^ (2 * P.cost) := by
    have h1 : (√(qBinom q n m) * √(qBinom q n ℓ)) * ((1 / 24 : ℝ) * q ^ ((1 / 960 : ℝ) * L)) ≤
        (√(qBinom q n m) * √(qBinom q n ℓ)) * (3 * (2 : ℝ) ^ (2 * P.cost)) := by
      linarith
    have h2 := le_of_mul_le_mul_left h1 hsqrt_pos
    linarith
  have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_ge
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hq0 _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hq0] at hlog2
  have hlog72 : -7 ≤ Real.logb 2 (1 / 72 : ℝ) := by
    rw [one_div, Real.logb_inv, neg_le_neg_iff]
    calc Real.logb 2 (72 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 7) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 7 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  have hcost_log : (1 / 1920 : ℝ) * L * Real.logb 2 q - 7 / 2 ≤ (P.cost : ℝ) := by
    push_cast at hlog2
    linarith
  have havg : (1 / 8640 : ℝ) * L * Real.logb 2 q ≤ (P.cost : ℝ) := by
    linarith [hcost_log, hcost1]
  simpa only [L, mul_assoc] using havg

/-- **General quantum communication lower bound for subspace intersection**
(`thm:INTERSECT-cc-lower-bound-general`, `ff-rank.tex:5350`):
for `max 0 (m + ℓ - n) ≤ r < R ≤ min m ℓ` and `γ ∈ [(1/3) q^{-(m + ℓ - 2R)/5}, 1]`,
every entangled quantum protocol solving `INTERSECT_{r, R}^{F, n, m, ℓ}` to error `(1 - γ) / 2`
satisfies `P.cost ≥ 1` (when `R = m = ℓ`), and otherwise
`P.cost ≥ (1 / 8640) * (log_q ⌈q^{m - R} γ⌉ + 1) * (log_q ⌈q^{ℓ - R} γ⌉ + 1) * log₂ q`. -/
theorem qcc_intersectProblem_ge (F : Type*) [Field F] [Fintype F]
    {n m ℓ r R : ℕ} (hr_lo : m + ℓ ≤ n + r) (hrR : r < R) (hRmin : R ≤ min m ℓ)
    {γ : ℝ} (hγ_lo : (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5)) ≤ γ)
    (hγ_hi : γ ≤ 1)
    (P : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ))
    (hP : P.Solves ((1 - γ) / 2) (intersectProblem F n m ℓ r R)) :
    let q : ℝ := (Fintype.card F : ℝ)
    (if R = m ∧ R = ℓ then (1 : ℝ)
     else (1 / 8640 : ℝ) *
        (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) *
        Real.logb 2 q) ≤
      (P.cost : ℝ) := by
  have hm_le : m ≤ n := by omega
  have hℓ_le : ℓ ≤ n := by omega
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by
    have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity) hγ_lo
  split_ifs with heq
  · have h1 := one_le_qcc_intersectProblem F hr_lo hrR hRmin (ε := (1 - γ) / 2) (by linarith)
    have h2 : qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤ P.cost := qcc_le_cost hP
    have hnat : 1 ≤ P.cost := by exact_mod_cast h1.trans h2
    exact_mod_cast hnat
  · have hred := commReduces_intersect_zero F hrR (by omega) (by omega) hm_le hℓ_le
    obtain ⟨fA, fB, hf⟩ := hred
    let P' : QuantumProtocol (SubspaceOfDim F (n - r) (m - r))
        (SubspaceOfDim F (n - r) (ℓ - r)) :=
      { dA := P.dA
        dB := P.dB
        cost := P.cost
        who := P.who
        init := P.init
        init_norm := P.init_norm
        aliceStep := fun t ht x ↦ P.aliceStep t ht (fA x)
        aliceStep_unitary := fun t ht x ↦ P.aliceStep_unitary t ht (fA x)
        bobStep := fun t ht y ↦ P.bobStep t ht (fB y)
        bobStep_unitary := fun t ht y ↦ P.bobStep_unitary t ht (fB y)
        outputByBob := P.outputByBob
        finalBob := fun y ↦ P.finalBob (fB y)
        finalBob_unitary := fun y ↦ P.finalBob_unitary (fB y)
        finalAlice := fun x ↦ P.finalAlice (fA x)
        finalAlice_unitary := fun x ↦ P.finalAlice_unitary (fA x) }
    have hP'_solves :
        P'.Solves ((1 - γ) / 2) (intersectProblem F (n - r) (m - r) (ℓ - r) 0 (R - r)) := by
      intro x y b hxy
      have hst : ∀ t (ht : t ≤ P.cost), P'.stateAt x y t ht = P.stateAt (fA x) (fB y) t ht := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [QuantumProtocol.stateAt_succ, ih (Nat.le_of_succ_le ht)]
          rfl
      have hfin : P'.finalState x y = P.finalState (fA x) (fB y) := by
        simp only [QuantumProtocol.finalState_eq]
        dsimp only [P']
        rw [hst P.cost le_rfl]
      have hacc : P'.acceptProb x y = P.acceptProb (fA x) (fB y) := by
        rw [QuantumProtocol.acceptProb_eq_sum, QuantumProtocol.acceptProb_eq_sum]
        dsimp only [P']
        rw [hfin]
      rw [hacc]
      exact hP (fA x) (fB y) b (hf x y b hxy)
    have hlb := qcc_intersectProblem_zero_ge F (n := n - r) (m := m - r) (ℓ := ℓ - r)
      (R := R - r) (by omega) (by omega) (by omega) (by omega)
      (by simpa only [show (m - r) + (ℓ - r) - 2 * (R - r) = m + ℓ - 2 * R by omega] using hγ_lo)
      hγ_hi P' hP'_solves
    simpa only [P', show (m - r) - (R - r) = m - R by omega,
      show (ℓ - r) - (R - r) = ℓ - R by omega] using hlb

end SubspaceLowerBounds

end Papers.arxiv_2410_20094
