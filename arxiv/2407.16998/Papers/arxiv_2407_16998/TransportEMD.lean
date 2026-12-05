module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, "Proximal Projection Method
   for Stable Linearly Constrained Optimization", arXiv:2407.16998,
   https://arxiv.org/abs/2407.16998. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2407_16998.Projection
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.MonotoneOperator.DouglasRachford
import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import PaperLib.Optimization.VariationalAnalysis.RelativeInteriorSubdiff
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-! # Proximal Projection Method for Discrete Optimal Transport (EMD)
Sec. 3.3 & App. C.3 (`(EMD_ε)`, divergence/adjoint, equal-mass range, repaired Lemma 2 projection,
Algorithm 4 convergence, unbalanced-mass erratum) from H. Heaton (`arXiv:2407.16998v2`).
## Main declarations
`EmdFlux`, `backwardDiffMat`, `emdDiv`, `emdStack`, `emdAdjoint`, `emdStack_emdAdjoint`,
`frobenius_inner_emdDiv`, `emdDiv_emdAdjoint`, `sum_col_backwardDiffMat`, `sum_emdDiv_eq_zero`,
`exists_emdDiv_eq_of_sum_eq`, `condC3_emd_of_sum_eq`, `emdObj`, `emdConstraintSet`,
`emdPadSigma`, `emdYMat`, `existsUnique_emdTau`, `emdTau`, `emdProj`, `emdProj_eq`,
`emdProj_eq_of_sum_eq`, `emdStack_emdProj_of_lt`, `emdShrinkMat`, `ppEmdIterZ`, `ppEmdIterM`,
`ppEmdIterM_mem_emdConstraintSet`, `ppEmd_convergence`,
  `exists_counterexample_lemma_emd_unbalanced_no_tau`.
## Source correspondence & errata
`main-v2.tex`, Sec. 3.3 & App. C.3 (Eq. 13, 15--16, Lemma 2, Alg. 4).
Lemma 2 errata: omits $\varepsilon > 0$ & $\sum \rho^0 = \sum \rho^1$, writes $Kz + zK^\top$ for
$Kz^1 + z^2 K^\top$, and omits transpose in $z^2 - U Y_\tau U^\top K$. -/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2407_16998

/-! ### Discrete Divergence, Stacking, and Adjoint Operators -/

section DiscreteOperators
/-- Two-dimensional discrete flux pair `(m¹, m²)` on an `n × n` grid with Neumann BCs. -/
abbrev EmdFlux (n : ℕ) : Type := Matrix (Fin (n - 1)) (Fin n) ℝ × Matrix (Fin n) (Fin (n - 1)) ℝ
/-- Backward finite-difference matrix $K \in \mathbb{R}^{n \times (n-1)}$ with step size $h$. -/
noncomputable def backwardDiffMat (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin (n - 1)) ↦
    if (i : ℕ) = (j : ℕ) then 1 / h else if (i : ℕ) = (j : ℕ) + 1 then -1 / h else 0
theorem backwardDiffMat_def (n : ℕ) (h : ℝ) : backwardDiffMat n h = Matrix.of fun (i : Fin n)
    (j : Fin (n - 1)) ↦ if (i : ℕ) = (j : ℕ) then 1 / h else if (i : ℕ) = (j : ℕ) + 1
    then -1 / h else 0 := rfl
@[simp, grind =] theorem backwardDiffMat_apply (n : ℕ) (h : ℝ) (i : Fin n) (j : Fin (n - 1)) :
    backwardDiffMat n h i j =
      if (i : ℕ) = (j : ℕ) then 1 / h else if (i : ℕ) = (j : ℕ) + 1 then -1 / h else 0 := rfl
/-- Discrete divergence operator $\mathrm{div}(m) = K m^1 + m^2 K^\top \in \mathbb{R}^{n \times n}$.
-/
noncomputable def emdDiv {n : ℕ} (h : ℝ) (m : EmdFlux n) : Matrix (Fin n) (Fin n) ℝ :=
  backwardDiffMat n h * m.1 + m.2 * (backwardDiffMat n h)ᵀ
theorem emdDiv_def {n : ℕ} (h : ℝ) (m : EmdFlux n) : emdDiv h m =
    backwardDiffMat n h * m.1 + m.2 * (backwardDiffMat n h)ᵀ := rfl
@[simp] theorem emdDiv_zero {n : ℕ} (h : ℝ) : emdDiv h (0 : EmdFlux n) = 0 := by simp [emdDiv_def]
/-- Additivity of the discrete divergence operator `emdDiv h`. -/
theorem emdDiv_add {n : ℕ} (h : ℝ) (m₁ m₂ : EmdFlux n) :
    emdDiv h (m₁ + m₂) = emdDiv h m₁ + emdDiv h m₂ := by
  simp only [emdDiv_def, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]; abel
/-- Subtraction compatibility of the discrete divergence operator `emdDiv h`. -/
theorem emdDiv_sub {n : ℕ} (h : ℝ) (m₁ m₂ : EmdFlux n) :
    emdDiv h (m₁ - m₂) = emdDiv h m₁ - emdDiv h m₂ := by
  simp only [emdDiv_def, Prod.fst_sub, Prod.snd_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
/-- Negation compatibility of the discrete divergence operator `emdDiv h`. -/
theorem emdDiv_neg {n : ℕ} (h : ℝ) (m : EmdFlux n) : emdDiv h (-m) = -emdDiv h m := by
  simp only [emdDiv_def, Prod.fst_neg, Prod.snd_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
/-- Scalar multiplication compatibility of the discrete divergence operator `emdDiv h`. -/
theorem emdDiv_smul {n : ℕ} (h c : ℝ) (m : EmdFlux n) : emdDiv h (c • m) = c • emdDiv h m := by
  simp only [emdDiv_def, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul, smul_add]
/-- Vertically stacked matrix $[m^1; (m^2)^\top]$ of a discrete flux pair `m = (m¹, m²)`. -/
def emdStack {n : ℕ} (m : EmdFlux n) : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) (Fin n) ℝ :=
  Matrix.fromRows m.1 m.2ᵀ
theorem emdStack_def {n : ℕ} (m : EmdFlux n) : emdStack m = Matrix.fromRows m.1 m.2ᵀ := rfl
@[simp] theorem emdStack_apply_inl {n : ℕ} (m : EmdFlux n) (i : Fin (n - 1)) (j : Fin n) :
    emdStack m (Sum.inl i) j = m.1 i j := rfl
@[simp] theorem emdStack_apply_inr {n : ℕ} (m : EmdFlux n) (i : Fin (n - 1)) (j : Fin n) :
    emdStack m (Sum.inr i) j = m.2 j i := rfl
@[simp] theorem emdStack_zero {n : ℕ} : emdStack (0 : EmdFlux n) = 0 := by ext (i | i) j <;> simp
/-- Additivity of the flux stacking operator `emdStack`. -/
theorem emdStack_add {n : ℕ} (m₁ m₂ : EmdFlux n) :
    emdStack (m₁ + m₂) = emdStack m₁ + emdStack m₂ := by ext (i | i) j <;> simp
/-- Subtraction compatibility of the flux stacking operator `emdStack`. -/
theorem emdStack_sub {n : ℕ} (m₁ m₂ : EmdFlux n) :
    emdStack (m₁ - m₂) = emdStack m₁ - emdStack m₂ := by ext (i | i) j <;> simp
/-- Negation compatibility of the flux stacking operator `emdStack`. -/
theorem emdStack_neg {n : ℕ} (m : EmdFlux n) :
    emdStack (-m) = -emdStack m := by ext (i | i) j <;> simp
/-- Scalar multiplication compatibility of the flux stacking operator `emdStack`. -/
theorem emdStack_smul {n : ℕ} (c : ℝ) (m : EmdFlux n) :
    emdStack (c • m) = c • emdStack m := by ext (i | i) j <;> simp
/-- Formal Frobenius adjoint $A^\top b = (K^\top b, b K)$ of `emdDiv h`. -/
noncomputable def emdAdjoint {n : ℕ} (h : ℝ) (b : Matrix (Fin n) (Fin n) ℝ) : EmdFlux n :=
  ((backwardDiffMat n h)ᵀ * b, b * backwardDiffMat n h)
theorem emdAdjoint_def {n : ℕ} (h : ℝ) (b : Matrix (Fin n) (Fin n) ℝ) : emdAdjoint h b =
    ((backwardDiffMat n h)ᵀ * b, b * backwardDiffMat n h) := rfl
/-- Stacked block-row representation $\mathrm{emdStack}(A^\top b) = [K^\top b; K^\top b^\top]$. -/
theorem emdStack_emdAdjoint {n : ℕ} (h : ℝ) (b : Matrix (Fin n) (Fin n) ℝ) :
    emdStack (emdAdjoint h b) =
      Matrix.fromRows ((backwardDiffMat n h)ᵀ * b) ((backwardDiffMat n h)ᵀ * bᵀ) := by
  rw [emdStack_def, emdAdjoint_def, Matrix.transpose_mul]
/-- Frobenius adjoint identity $\langle \mathrm{div}(m), b \rangle_F = \langle m, A^\top b
  \rangle$. -/
theorem frobenius_inner_emdDiv {n : ℕ} (h : ℝ) (m : EmdFlux n) (b : Matrix (Fin n) (Fin n) ℝ) :
    ⟪emdDiv h m, b⟫_ℝ = ⟪m.1, (emdAdjoint h b).1⟫_ℝ + ⟪m.2, (emdAdjoint h b).2⟫_ℝ := by
  set K := backwardDiffMat n h; rw [emdDiv_def, emdAdjoint_def, inner_add_left]
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_cycle K m.2ᵀ b, Matrix.trace_mul_comm (b * K) m.2ᵀ]
/-- Stacked Frobenius adjoint identity. -/
theorem frobenius_inner_emdDiv_eq_emdStack {n : ℕ} (h : ℝ) (m : EmdFlux n)
    (b : Matrix (Fin n) (Fin n) ℝ) :
    ⟪emdDiv h m, b⟫_ℝ = ⟪emdStack m, emdStack (emdAdjoint h b)⟫_ℝ := by
  rw [frobenius_inner_emdDiv]; simp only [Matrix.frobenius_real_inner_eq_sum_mul,
    Fintype.sum_sum_type, emdStack_apply_inl, emdStack_apply_inr]; congr 1; exact Finset.sum_comm
/-- Normal equation $\mathrm{div}(A^\top b) = (K K^\top) b + b (K K^\top)$. -/
theorem emdDiv_emdAdjoint {n : ℕ} (h : ℝ) (b : Matrix (Fin n) (Fin n) ℝ) :
    emdDiv h (emdAdjoint h b) = (backwardDiffMat n h * (backwardDiffMat n h)ᵀ) * b +
        b * (backwardDiffMat n h * (backwardDiffMat n h)ᵀ) := by
  simp only [emdDiv_def, emdAdjoint_def, Matrix.mul_assoc]

end DiscreteOperators

/-! ### Equal-Mass Range Characterization -/

section EqualMassRange
/-- Every column of `backwardDiffMat n h` sums to zero. -/
theorem sum_col_backwardDiffMat (n : ℕ) (h : ℝ) (j : Fin (n - 1)) :
    ∑ i : Fin n, backwardDiffMat n h i j = 0 := by
  have hj_lt := j.2; let i₁ : Fin n := ⟨j.1, by omega⟩; let i₂ : Fin n := ⟨j.1 + 1, by omega⟩
  have hne : i₁ ≠ i₂ := fun heq ↦ by have hv := congrArg Fin.val heq; dsimp [i₁, i₂] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩), Finset.sum_eq_zero fun i hi ↦ by
      have hv1 : (i : ℕ) ≠ (j : ℕ) := fun hv ↦
        (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Fin.ext hv)
      have hv2 : (i : ℕ) ≠ (j : ℕ) + 1 := fun hv ↦ (Finset.mem_erase.1 hi).1 (Fin.ext hv)
      simp [backwardDiffMat_apply, hv1, hv2]]
  simp [i₁, i₂]; ring
/-- The total entry sum of `emdDiv h m` is zero for every flux `m`. -/
theorem sum_emdDiv_eq_zero {n : ℕ} (h : ℝ) (m : EmdFlux n) :
    ∑ i : Fin n, ∑ j : Fin n, emdDiv h m i j = 0 := by
  set K := backwardDiffMat n h
  simp only [emdDiv_def, Matrix.add_apply, Finset.sum_add_distrib, Matrix.mul_apply,
    Matrix.transpose_apply]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (n - 1), K i k * m.1 k j) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul, sum_col_backwardDiffMat, zero_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (n - 1), m.2 i k * K j k) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, sum_col_backwardDiffMat, mul_zero]
  rw [h1, h2, add_zero]
private lemma backwardDiffMat_mul_prefix_sum {n : ℕ} {h : ℝ} (hh : h ≠ 0) (r : Fin n → ℝ)
    (hr : ∑ i : Fin n, r i = 0) (i : Fin n) : (∑ k : Fin (n - 1), backwardDiffMat n h i k *
      (h * ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) ≤ (k : ℕ)), r p)) = r i := by
  let s : Fin (n - 1) → ℝ := fun k ↦
    h * ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) ≤ (k : ℕ)), r p
  have hterm : ∀ k : Fin (n - 1), backwardDiffMat n h i k * s k =
      (if (i : ℕ) = (k : ℕ) then s k / h else 0) -
        (if (i : ℕ) = (k : ℕ) + 1 then s k / h else 0) := fun k ↦ by
    rw [backwardDiffMat_apply]; split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_sub_distrib]
  have hs_div : ∀ k : Fin (n - 1), s k / h =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) ≤ (k : ℕ)), r p := fun k ↦ by
    dsimp [s]; field_simp [hh]
  have hS1 : (∑ k : Fin (n - 1), if (i : ℕ) = (k : ℕ) then s k / h else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) ≤ (i : ℕ)), r p := by
    by_cases hi : (i : ℕ) < n - 1
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk ↦ ite_eq_right (fun e ↦ hk (Fin.ext e.symm)))
        (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left rfl, hs_div]
    · rw [Finset.filter_true_of_mem (fun p _ ↦ by have := p.2; have := i.2; omega), hr]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun e ↦ by have := k.2; omega)
  have hS2 : (∑ k : Fin (n - 1), if (i : ℕ) = (k : ℕ) + 1 then s k / h else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) < (i : ℕ)), r p := by
    by_cases hi0 : 0 < (i : ℕ)
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by have := i.2; omega⟩
        (fun k _ hk ↦ ite_eq_right (fun e ↦ hk (Fin.ext (by dsimp; omega))))
        (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left (by dsimp; omega), hs_div]
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · rw [Finset.filter_eq_empty_iff.2 (fun p _ ↦ by omega), Finset.sum_empty]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun e ↦ by omega)
  rw [hS1, hS2, ← show insert i (Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) < (i : ℕ))) =
    Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) ≤ (i : ℕ)) by ext p; simp [Fin.ext_iff]; omega,
    Finset.sum_insert (by simp), add_sub_cancel_right]
private lemma row_vec_mul_backwardDiffMat_transpose {n : ℕ} {h : ℝ} (hh : h ≠ 0)
    (b : Fin n → ℝ) (j : Fin n) : (∑ k : Fin (n - 1),
      (-h * ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)), b q) *
        backwardDiffMat n h j k) = if (j : ℕ) = 0 then b j - ∑ q : Fin n, b q else b j := by
  let f : Fin n → ℝ := fun q ↦ if (q : ℕ) = 0 then b q - ∑ l : Fin n, b l else b q
  let q₀ : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩
  have hsum_f : ∑ q : Fin n, f q = 0 := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ q₀),
      show f q₀ = b q₀ - ∑ l : Fin n, b l by simp [f, q₀], Finset.sum_congr rfl
        (fun q hq ↦ ite_eq_right fun h0 ↦ (Finset.mem_erase.1 hq).1 (Fin.ext h0)),
      ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ q₀)]
    ring
  have heq : (∑ k : Fin (n - 1),
      (-h * ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)), b q) *
        backwardDiffMat n h j k) = ∑ k : Fin (n - 1), backwardDiffMat n h j k *
        (h * ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (q : ℕ) ≤ (k : ℕ)), f q) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm]; congr 1
    have hdisj : Disjoint (Finset.univ.filter (fun q : Fin n ↦ (q : ℕ) ≤ (k : ℕ)))
        (Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ))) :=
      Finset.disjoint_filter.2 fun q _ h1 h2 ↦ by omega
    have hadd := Finset.sum_union hdisj (f := f)
    rw [show Finset.univ.filter (fun q : Fin n ↦ (q : ℕ) ≤ (k : ℕ)) ∪ Finset.univ.filter
      (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)) = Finset.univ by ext q; simp; omega, hsum_f,
      show (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)), f q) = ∑ q ∈
        Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)), b q from Finset.sum_congr rfl
        fun q hq ↦ ite_eq_right fun h0 ↦ by have := (Finset.mem_filter.1 hq).2; omega] at hadd
    rw [show (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (q : ℕ) ≤ (k : ℕ)), f q) =
      -(∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)), b q) by linarith]; ring
  rw [heq]; exact backwardDiffMat_mul_prefix_sum hh f hsum_f j
/-- Equal-mass range theorem: `∑ ρ₀ = ∑ ρ₁` implies `∃ m, emdDiv h m = ρ₀ - ρ₁`. -/
theorem exists_emdDiv_eq_of_sum_eq {n : ℕ} {h : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hh : h ≠ 0)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, ρ₀ i j = ∑ i : Fin n, ∑ j : Fin n, ρ₁ i j) :
    ∃ m : EmdFlux n, emdDiv h m = ρ₀ - ρ₁ := by
  let B : Matrix (Fin n) (Fin n) ℝ := ρ₀ - ρ₁
  have hBsum : ∑ i : Fin n, ∑ j : Fin n, B i j = 0 := by
    simp only [B, Matrix.sub_apply, Finset.sum_sub_distrib, hsum, sub_self]
  rcases eq_or_lt_of_le hn with rfl | _
  · refine ⟨0, ?_⟩
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simpa [B] using hBsum.symm
  · let m₁ : Matrix (Fin (n - 1)) (Fin n) ℝ := Matrix.of fun k j ↦ if (j : ℕ) = 0 then
      h * ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) ≤ (k : ℕ)), ∑ l : Fin n, B p l else 0
    let m₂ : Matrix (Fin n) (Fin (n - 1)) ℝ := Matrix.of fun i k ↦
      -h * ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ (k : ℕ) + 1 ≤ (q : ℕ)), B i q
    refine ⟨(m₁, m₂), ?_⟩
    ext i j; rw [emdDiv_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hm₂ : (∑ k : Fin (n - 1), m₂ i k * (backwardDiffMat n h)ᵀ k j) = if (j : ℕ) = 0 then
        B i j - ∑ l : Fin n, B i l else B i j := by
      simpa [m₂, Matrix.transpose_apply] using row_vec_mul_backwardDiffMat_transpose hh (B i) j
    by_cases hj0 : (j : ℕ) = 0
    · rw [show (∑ k : Fin (n - 1), backwardDiffMat n h i k * m₁ k j) = ∑ l : Fin n, B i l by
        simp only [m₁, Matrix.of_apply, hj0, ↓reduceIte]
        exact backwardDiffMat_mul_prefix_sum hh (fun p ↦ ∑ l : Fin n, B p l) hBsum i,
        hm₂, ite_eq_left hj0]; ring
    · rw [Finset.sum_eq_zero fun k _ ↦ by simp [m₁, hj0], hm₂, ite_eq_right hj0, zero_add]
/-- Condition `(C3)` (strict feasibility) for `(EMD_ε)` under equal total mass. -/
theorem condC3_emd_of_sum_eq {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hh : h ≠ 0) (hε : 0 < ε)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, ρ₀ i j = ∑ i : Fin n, ∑ j : Fin n, ρ₁ i j) :
    ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε := by
  obtain ⟨y, hy⟩ := exists_emdDiv_eq_of_sum_eq hn hh hsum
  exact ⟨y, by rw [hy, sub_add_cancel, sub_self, norm_zero]; exact hε⟩

end EqualMassRange

/-! ### Repaired Lemma 2: EMD Constraint Projection -/

section EmdProjection
/-- Objective functional $\ell_1(m) = \|m^1\|_1 + \|m^2\|_1$ of `(EMD_ε)` as an `EReal`. -/
noncomputable def emdObj {n : ℕ} (m : EmdFlux n) : EReal :=
  (((∑ i : Fin (n - 1), ∑ j : Fin n, |m.1 i j| +
    ∑ i : Fin n, ∑ j : Fin (n - 1), |m.2 i j|) : ℝ) : EReal)
theorem emdObj_def {n : ℕ} (m : EmdFlux n) :
    emdObj m = (((∑ i : Fin (n - 1), ∑ j : Fin n, |m.1 i j| +
      ∑ i : Fin n, ∑ j : Fin (n - 1), |m.2 i j|) : ℝ) : EReal) := rfl
/-- Equivalence between `emdObj m` and the entrywise $\ell_1$ norm of `emdStack m`. -/
theorem emdObj_eq_sum_emdStack {n : ℕ} (m : EmdFlux n) : emdObj m =
      ((∑ i : Fin (n - 1) ⊕ Fin (n - 1), ∑ j : Fin n, |emdStack m i j| : ℝ) : EReal) := by
  simp only [emdObj_def, Fintype.sum_sum_type, emdStack_apply_inl, emdStack_apply_inr]
  congr 2; exact Finset.sum_comm
/-- Feasible constraint set $\mathcal{C} = \{m \mid \|\mathrm{div}(m) + \rho^1 - \rho^0\|_F \le
  \varepsilon\}$. -/
def emdConstraintSet {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : Set (EmdFlux n) :=
  {m | ‖emdDiv h m + ρ₁ - ρ₀‖ ≤ ε}
theorem emdConstraintSet_def {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    emdConstraintSet h ρ₀ ρ₁ ε = {m | ‖emdDiv h m + ρ₁ - ρ₀‖ ≤ ε} := rfl
@[simp, grind =] theorem mem_emdConstraintSet_iff {n : ℕ} {h : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} {m : EmdFlux n} : m ∈ emdConstraintSet h ρ₀ ρ₁ ε ↔ ‖emdDiv h m + ρ₁ - ρ₀‖ ≤ ε := Iff.rfl
/-- Padded singular values $\sigma_i$ ($i \in \mathrm{Fin}\, n$) of a full SVD
$D \in \mathrm{FullSVD}(n, n - 1)$ of $K$, extending the $n - 1$ singular values by $0$. -/
def emdPadSigma {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (i : Fin n) : ℝ :=
  if hi : i.1 < min n (n - 1) then D.s ⟨i.1, hi⟩ else 0
theorem emdPadSigma_def {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (i : Fin n) : emdPadSigma D i =
    if hi : i.1 < min n (n - 1) then D.s ⟨i.1, hi⟩ else 0 := rfl
/-- Nonnegativity of padded singular values `emdPadSigma D i` for any full SVD `D` of `K`. -/
theorem emdPadSigma_nonneg {n : ℕ} {D : Matrix.FullSVD n (n - 1)}
    {K : Matrix (Fin n) (Fin (n - 1)) ℝ} (hD : D.IsFullSVD K) (i : Fin n) :
    0 ≤ emdPadSigma D i := by
  rw [emdPadSigma_def]; split_ifs with hi
  · exact hD.2.2.1 ⟨i.1, hi⟩
  · exact le_rfl
/-- Auxiliary scaled spectral matrix $Y_\tau$ from Lemma 2. -/
noncomputable def emdYMat {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (ε τ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (D.Uᵀ * R * D.U) i j / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ)
theorem emdYMat_def {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (ε τ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : emdYMat D ε τ R = Matrix.of fun i j ↦
      (D.Uᵀ * R * D.U) i j / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ) := rfl
@[simp, grind =] theorem emdYMat_apply {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (ε τ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : emdYMat D ε τ R i j =
      (D.Uᵀ * R * D.U) i j / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ) := rfl
private lemma transpose_mem_orthogonalGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' _ _).1 hQ
private lemma frobenius_norm_mul_orthogonal_right {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) : ‖A * Q‖ = ‖A‖ := by
  have hQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hQ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_mul, Matrix.trace_mul_comm (Qᵀ * Aᵀ) (A * Q), Matrix.mul_assoc A Q,
    ← Matrix.mul_assoc Q Qᵀ, hQt, Matrix.one_mul, Matrix.trace_mul_comm A Aᵀ]
private lemma frobenius_norm_orthogonal_mul_left {m k : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin k) ℝ) : ‖Q * A‖ = ‖A‖ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hQ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_mul, Matrix.mul_assoc Aᵀ Qᵀ (Q * A), ← Matrix.mul_assoc Qᵀ Q A, hQtQ,
    Matrix.one_mul]
private lemma sigmaMatrix_mul_transpose_emd {n : ℕ} (D : Matrix.FullSVD n (n - 1)) :
    D.sigmaMatrix * D.sigmaMatrixᵀ = Matrix.diagonal (fun i : Fin n ↦ emdPadSigma D i ^ 2) := by
  ext i₁ i₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; by_cases hi : i₁.1 < min n (n - 1)
    · rw [Finset.sum_eq_single ⟨i₁.1, lt_of_lt_of_le hi (min_le_right n (n - 1))⟩
        (fun k _ hk ↦ by simp [Matrix.FullSVD.sigmaMatrix_apply,
          show i₁.1 ≠ k.1 from fun e ↦ hk (Fin.ext e.symm)])
        (fun hk ↦ absurd (Finset.mem_univ _) hk),
        Matrix.FullSVD.sigmaMatrix_apply, Matrix.transpose_apply,
        Matrix.FullSVD.sigmaMatrix_apply, dite_eq_left rfl, emdPadSigma, dite_eq_left hi, sq]
    · have hnin : ¬ i₁.1 < n - 1 := fun hin ↦ hi (Nat.lt_min.2 ⟨i₁.2, hin⟩)
      simp only [emdPadSigma, dite_eq_right hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [Matrix.FullSVD.sigmaMatrix_apply, show i₁.1 ≠ k.1 from fun e ↦ hnin (e ▸ k.2)]
  · exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : i₁.1 = k.1
      · simp [Matrix.FullSVD.sigmaMatrix_apply,
          show i₂.1 ≠ k.1 from fun h2 ↦ h (Fin.ext (hk.trans h2.symm))]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, hk]
private lemma sylvester_emdYMat {n : ℕ} {D : Matrix.FullSVD n (n - 1)}
    {K : Matrix (Fin n) (Fin (n - 1)) ℝ} (hD : D.IsFullSVD K)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (R : Matrix (Fin n) (Fin n) ℝ) :
    let q := D.U * emdYMat D ε τ R * D.Uᵀ
    (K * Kᵀ) * q + q * (K * Kᵀ) + (ε * τ) • q = R := by
  intro q; set Y := emdYMat D ε τ R
  set S₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i : Fin n ↦ emdPadSigma D i ^ 2)
  have hU1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hD.1
  have hUtU := (Matrix.mem_orthogonalGroup_iff' _ _).1 hD.1
  have hV1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hD.2.1
  have hKKt : K * Kᵀ = D.U * S₂ * D.Uᵀ := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, show D.U * D.sigmaMatrix * D.Vᵀ * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))
        = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ) * D.Uᵀ by
        simp only [Matrix.mul_assoc], hV1, Matrix.mul_one, sigmaMatrix_mul_transpose_emd]
  have h1 : (K * Kᵀ) * q = D.U * (S₂ * Y) * D.Uᵀ := by
    dsimp [q]; rw [hKKt, show D.U * S₂ * D.Uᵀ * (D.U * Y * D.Uᵀ) = D.U * (S₂ * (D.Uᵀ * D.U) * Y)
      * D.Uᵀ by simp only [Matrix.mul_assoc], hUtU, Matrix.mul_one]
  have h2 : q * (K * Kᵀ) = D.U * (Y * S₂) * D.Uᵀ := by
    dsimp [q]; rw [hKKt, show D.U * Y * D.Uᵀ * (D.U * S₂ * D.Uᵀ) = D.U * (Y * (D.Uᵀ * D.U) * S₂)
      * D.Uᵀ by simp only [Matrix.mul_assoc], hUtU, Matrix.mul_one]
  have h3 : (ε * τ) • q = D.U * ((ε * τ) • Y) * D.Uᵀ := by
    dsimp [q]; rw [Matrix.mul_smul, Matrix.smul_mul]
  have hmid : S₂ * Y + Y * S₂ + (ε * τ) • Y = D.Uᵀ * R * D.U := by
    ext i j; simp only [S₂, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, Y, emdYMat_apply]
    field_simp [(by positivity : 0 < emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ).ne']
  rw [h1, h2, h3, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, hmid,
    show D.U * (D.Uᵀ * R * D.U) * D.Uᵀ = (D.U * D.Uᵀ) * R * (D.U * D.Uᵀ) by
      simp only [Matrix.mul_assoc], hU1, Matrix.one_mul, Matrix.mul_one]
private lemma norm_emdYMat_eq_of_isFullSVD {n : ℕ}
    {D₁ D₂ : Matrix.FullSVD n (n - 1)} {K : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hD₁ : D₁.IsFullSVD K) (hD₂ : D₂.IsFullSVD K) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (R : Matrix (Fin n) (Fin n) ℝ) : ‖emdYMat D₁ ε τ R‖ = ‖emdYMat D₂ ε τ R‖ := by
  set q₁ := D₁.U * emdYMat D₁ ε τ R * D₁.Uᵀ; set q₂ := D₂.U * emdYMat D₂ ε τ R * D₂.Uᵀ
  set d := q₁ - q₂
  have hs1 := sylvester_emdYMat hD₁ hε hτ R; have hs2 := sylvester_emdYMat hD₂ hε hτ R
  have hd_eq : (K * Kᵀ) * d + d * (K * Kᵀ) + (ε * τ) • d = 0 := by
    dsimp [d]; rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, show ((K * Kᵀ) * q₁ - (K * Kᵀ) * q₂)
      + (q₁ * (K * Kᵀ) - q₂ * (K * Kᵀ)) + ((ε * τ) • q₁ - (ε * τ) • q₂) = ((K * Kᵀ) * q₁ + q₁ *
      (K * Kᵀ) + (ε * τ) • q₁) - ((K * Kᵀ) * q₂ + q₂ * (K * Kᵀ) + (ε * τ) • q₂) by abel,
      hs1, hs2, sub_self]
  have htr : (dᵀ * ((K * Kᵀ) * d + d * (K * Kᵀ) + (ε * τ) • d)).trace = 0 := by
    rw [hd_eq, Matrix.mul_zero, Matrix.trace_zero]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul] at htr
  have ht1 : (dᵀ * ((K * Kᵀ) * d)).trace = ‖Kᵀ * d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]
  have ht2 : (dᵀ * (d * (K * Kᵀ))).trace = ‖d * K‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      ← Matrix.mul_assoc dᵀ d (K * Kᵀ), ← Matrix.mul_assoc (dᵀ * d) K Kᵀ, Matrix.trace_mul_comm
      (dᵀ * d * K) Kᵀ, ← Matrix.mul_assoc Kᵀ (dᵀ * d) K, ← Matrix.mul_assoc Kᵀ dᵀ d,
      Matrix.mul_assoc (Kᵀ * dᵀ) d K]
  have ht3 : (dᵀ * d).trace = ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [ht1, ht2, ht3] at htr
  have hq : q₁ = q₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg ‖Kᵀ * d‖, sq_nonneg ‖d * K‖, sq_nonneg ‖d‖, mul_pos hε hτ])))
  rw [← show ‖q₁‖ = ‖emdYMat D₁ ε τ R‖ by dsimp [q₁]; rw [frobenius_norm_mul_orthogonal_right _
    (transpose_mem_orthogonalGroup hD₁.1), frobenius_norm_orthogonal_mul_left hD₁.1], ← show ‖q₂‖ =
    ‖emdYMat D₂ ε τ R‖ by dsimp [q₂]; rw [frobenius_norm_mul_orthogonal_right _
    (transpose_mem_orthogonalGroup hD₂.1), frobenius_norm_orthogonal_mul_left hD₂.1], hq]
private noncomputable def emdTauPhi {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (ε : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : ℝ := ∑ i : Fin n, ∑ j : Fin n,
    (τ / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ)) ^ 2 * W i j ^ 2
private lemma emdTauPhi_eq_mul_norm_sq {n : ℕ} (D : Matrix.FullSVD n (n - 1)) (ε τ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    emdTauPhi D ε (D.Uᵀ * R * D.U) τ = (τ * ‖emdYMat D ε τ R‖) ^ 2 := by
  rw [mul_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [emdYMat_apply]; ring
private lemma Ut_mul_K_eq_zero_of_padSigma_eq_zero {n : ℕ} {D : Matrix.FullSVD n (n - 1)}
    {K : Matrix (Fin n) (Fin (n - 1)) ℝ} (hD : D.IsFullSVD K) {i : Fin n}
    (hsi : emdPadSigma D i = 0) (k : Fin (n - 1)) : (D.Uᵀ * K) i k = 0 := by
  rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' _ _).1 hD.1, Matrix.one_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Matrix.FullSVD.sigmaMatrix_apply]; split_ifs with hip
  · have hi_lt : i.1 < min n (n - 1) := Nat.lt_min.2 ⟨i.2, hip ▸ p.2⟩
    have hpad : emdPadSigma D i = D.s ⟨i.1, hi_lt⟩ := by rw [emdPadSigma_def, dite_eq_left hi_lt]
    rw [← hpad, hsi, zero_mul]
  · rw [zero_mul]
private lemma Kt_mul_U_eq_zero_of_padSigma_eq_zero {n : ℕ} {D : Matrix.FullSVD n (n - 1)}
    {K : Matrix (Fin n) (Fin (n - 1)) ℝ} (hD : D.IsFullSVD K) {j : Fin n}
    (hsj : emdPadSigma D j = 0) (k : Fin (n - 1)) : (Kᵀ * D.U) k j = 0 := by
  change ((Kᵀ * D.U)ᵀ) j k = 0; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact Ut_mul_K_eq_zero_of_padSigma_eq_zero hD hsj k
private lemma exists_pos_sigma_sq_add_ne_zero {n : ℕ} {h ε : ℝ}
    {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ} {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε)
    (hfeas : ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) (hz : ε < ‖emdDiv h z + ρ₁ - ρ₀‖) :
    ∃ i₀ j₀ : Fin n, 0 < emdPadSigma D i₀ ^ 2 + emdPadSigma D j₀ ^ 2 ∧
      (D.Uᵀ * (emdDiv h z + ρ₁ - ρ₀) * D.U) i₀ j₀ ≠ 0 := by
  by_contra hnone; push Not at hnone
  set K := backwardDiffMat n h; set R := emdDiv h z + ρ₁ - ρ₀; set W := D.Uᵀ * R * D.U
  have hU1 : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hD.1
  have hR_eq : R = D.U * W * D.Uᵀ := by
    dsimp [W]; rw [show D.U * (D.Uᵀ * R * D.U) * D.Uᵀ = (D.U * D.Uᵀ) * R * (D.U * D.Uᵀ) by
      simp only [Matrix.mul_assoc], hU1, Matrix.one_mul, Matrix.mul_one]
  have hKtR : Kᵀ * R = 0 := by
    have hmid : (Kᵀ * D.U) * W = 0 := by
      ext k j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases eq_or_lt_of_le (emdPadSigma_nonneg hD i) with hi0 | hipos
      · rw [Kt_mul_U_eq_zero_of_padSigma_eq_zero hD hi0.symm k, zero_mul]
      · rw [hnone i j (by positivity), mul_zero]
    rw [hR_eq, ← Matrix.mul_assoc Kᵀ (D.U * W) D.Uᵀ, ← Matrix.mul_assoc Kᵀ D.U W, hmid,
      Matrix.zero_mul]
  have hRK : R * K = 0 := by
    have hmid : W * (D.Uᵀ * K) = 0 := by
      ext i k; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_lt_of_le (emdPadSigma_nonneg hD j) with hj0 | hjpos
      · rw [Ut_mul_K_eq_zero_of_padSigma_eq_zero hD hj0.symm k, mul_zero]
      · rw [hnone i j (by positivity), zero_mul]
    rw [hR_eq, Matrix.mul_assoc (D.U * W) D.Uᵀ K, Matrix.mul_assoc D.U W (D.Uᵀ * K), hmid,
      Matrix.mul_zero]
  obtain ⟨y, hy⟩ := hfeas
  have hdiv_ortho : ⟪emdDiv h (z - y), R⟫_ℝ = 0 := by
    rw [frobenius_inner_emdDiv, emdAdjoint_def, hKtR, hRK, inner_zero_right, inner_zero_right,
      add_zero]
  have hR_sq : ‖R‖ ^ 2 ≤ ‖R‖ * ‖emdDiv h y + ρ₁ - ρ₀‖ := by
    calc ‖R‖ ^ 2 = ⟪R, R⟫_ℝ := (real_inner_self_eq_norm_sq R).symm
      _ = ⟪emdDiv h (z - y) + (emdDiv h y + ρ₁ - ρ₀), R⟫_ℝ := by
          rw [← show R = emdDiv h (z - y) + (emdDiv h y + ρ₁ - ρ₀) by
            rw [emdDiv_sub]; dsimp [R]; abel]
      _ = ⟪emdDiv h y + ρ₁ - ρ₀, R⟫_ℝ := by rw [inner_add_left, hdiv_ortho, zero_add]
      _ ≤ ‖R‖ * ‖emdDiv h y + ρ₁ - ρ₀‖ := (real_inner_le_norm _ _).trans_eq (mul_comm _ _)
  have hlt : ‖R‖ * ‖emdDiv h y + ρ₁ - ρ₀‖ < ‖R‖ ^ 2 := by nlinarith [lt_trans hε hz]
  linarith
private lemma strictMonoOn_emdTauPhi {n : ℕ} (D : Matrix.FullSVD n (n - 1)) {ε : ℝ}
    (hε : 0 < ε) (W : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∃ i₀ j₀ : Fin n, 0 < emdPadSigma D i₀ ^ 2 + emdPadSigma D j₀ ^ 2 ∧ W i₀ j₀ ≠ 0) :
    StrictMonoOn (emdTauPhi D ε W) (Set.Ioi 0) := by
  intro τ₁ (hτ₁ : 0 < τ₁) τ₂ (hτ₂ : 0 < τ₂) hlt; obtain ⟨i₀, j₀, hs₀, hW₀⟩ := hpos
  have hterm_le : ∀ i j : Fin n,
      (τ₁ / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ₁)) ^ 2 * W i j ^ 2 ≤
        (τ₂ / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τ₂)) ^ 2 * W i j ^ 2 := fun i j ↦ by
    set s := emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2
    have hd1 : 0 < s + ε * τ₁ := by positivity
    have hd2 : 0 < s + ε * τ₂ := by positivity
    have hfrac : τ₁ / (s + ε * τ₁) ≤ τ₂ / (s + ε * τ₂) := by
      rw [div_le_div_iff₀ hd1 hd2]; nlinarith [show 0 ≤ s by positivity]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hτ₁.le hd1.le) hfrac 2) (sq_nonneg _)
  have hterm_lt :
      (τ₁ / (emdPadSigma D i₀ ^ 2 + emdPadSigma D j₀ ^ 2 + ε * τ₁)) ^ 2 * W i₀ j₀ ^ 2 <
        (τ₂ / (emdPadSigma D i₀ ^ 2 + emdPadSigma D j₀ ^ 2 + ε * τ₂)) ^ 2 * W i₀ j₀ ^ 2 := by
    set s₀ := emdPadSigma D i₀ ^ 2 + emdPadSigma D j₀ ^ 2
    have hd1 : 0 < s₀ + ε * τ₁ := by positivity
    have hd2 : 0 < s₀ + ε * τ₂ := by positivity
    have hfrac : τ₁ / (s₀ + ε * τ₁) < τ₂ / (s₀ + ε * τ₂) := by
      rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hfrac (div_nonneg hτ₁.le hd1.le) two_ne_zero) (sq_pos_of_ne_zero hW₀)
  dsimp [emdTauPhi]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  linarith [Finset.sum_le_sum (s := Finset.univ.erase j₀) fun j _ ↦ hterm_le i₀ j,
    Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm_le i j]
private lemma emdTauPhi_tauLo_lt {n : ℕ} {h ε τHi : ℝ}
    {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ} {z y : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε) (hτHi : 0 < τHi)
    (hy : ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) : ∃ τLo : ℝ, 0 < τLo ∧ τLo ≤ τHi ∧
      emdTauPhi D ε (D.Uᵀ * (emdDiv h z + ρ₁ - ρ₀) * D.U) τLo < 1 := by
  set K := backwardDiffMat n h; set R := emdDiv h z + ρ₁ - ρ₀
  set S := emdDiv h y + ρ₁ - ρ₀; set w := z - y
  set A := D.Uᵀ * (K * w.1 + w.2 * Kᵀ) * D.U; set B := D.Uᵀ * S * D.U
  have hW_split : D.Uᵀ * R * D.U = A + B := by dsimp [A, B]; rw [show R = (K * w.1 + w.2 * Kᵀ) +
    S by rw [← show emdDiv h w = K * w.1 + w.2 * Kᵀ from rfl, emdDiv_sub]; dsimp [R, S]; abel,
    Matrix.mul_add, Matrix.add_mul]
  have hA_zero : ∀ i j : Fin n, emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 = 0 → A i j = 0 := by
    intro i j hij
    have hsi : emdPadSigma D i = 0 := by
      nlinarith [sq_nonneg (emdPadSigma D i), sq_nonneg (emdPadSigma D j)]
    have hsj : emdPadSigma D j = 0 := by
      nlinarith [sq_nonneg (emdPadSigma D i), sq_nonneg (emdPadSigma D j)]
    dsimp [A]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    have ht1 : (D.Uᵀ * (K * w.1) * D.U) i j = 0 := by
      rw [← Matrix.mul_assoc D.Uᵀ K w.1, Matrix.mul_assoc (D.Uᵀ * K) w.1 D.U, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Ut_mul_K_eq_zero_of_padSigma_eq_zero hD hsi k,
        zero_mul]
    have ht2 : (D.Uᵀ * (w.2 * Kᵀ) * D.U) i j = 0 := by
      rw [← Matrix.mul_assoc D.Uᵀ w.2 Kᵀ, Matrix.mul_assoc (D.Uᵀ * w.2) Kᵀ D.U, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Kt_mul_U_eq_zero_of_padSigma_eq_zero hD hsj k,
        mul_zero]
    rw [ht1, ht2, add_zero]
  have hB_sq : ∑ i : Fin n, ∑ j : Fin n, B i j ^ 2 = ‖S‖ ^ 2 := by
    rw [show ‖S‖ = ‖B‖ by dsimp [B]; rw [frobenius_norm_mul_orthogonal_right _ hD.1,
      frobenius_norm_orthogonal_mul_left (transpose_mem_orthogonalGroup hD.1)],
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
  set r : ℝ := ‖S‖ / ε; have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) hε.le
  have hr_lt : r < 1 := (div_lt_one hε).2 hy
  set θ : ℝ := (1 + r) / 2; have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 (by dsimp [θ]; linarith)
  set C_A2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, if 0 < emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 then
      A i j ^ 2 / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2) ^ 2 else 0
  have hCA2_nn : 0 ≤ C_A2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs
    <;> positivity
  set τLo : ℝ := min τHi (Real.sqrt (((1 - r) / 2) * (1 - θ) / (C_A2 + 1)))
  have hτLo_pos : 0 < τLo := lt_min hτHi (Real.sqrt_pos.2 (by positivity))
  refine ⟨τLo, hτLo_pos, min_le_left _ _, ?_⟩
  have hsplit_term : ∀ i j : Fin n,
      (τLo / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τLo)) ^ 2 * (D.Uᵀ * R * D.U) i j ^ 2 ≤
        (1 - θ)⁻¹ * (τLo ^ 2 * (if 0 < emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 then
          A i j ^ 2 / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2) ^ 2 else 0)) +
        θ⁻¹ * (B i j ^ 2 / ε ^ 2) := fun i j ↦ by
    set s := emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2; set d := s + ε * τLo
    have hd_pos : 0 < d := by positivity
    have hquad : (τLo / d * (D.Uᵀ * R * D.U) i j) ^ 2 ≤
        (1 - θ)⁻¹ * (τLo / d * A i j) ^ 2 + θ⁻¹ * (τLo / d * B i j) ^ 2 := by
      rw [show (D.Uᵀ * R * D.U) i j = A i j + B i j by rw [hW_split, Matrix.add_apply], mul_add]
      set u := τLo / d * A i j; set v := τLo / d * B i j; rw [← sub_nonneg, show (1 - θ)⁻¹ * u ^ 2 +
        θ⁻¹ * v ^ 2 - (u + v) ^ 2 = (θ * u - (1 - θ) * v) ^ 2 / (θ * (1 - θ)) by
        field_simp [hθ_pos.ne', h1θ_pos.ne']; ring]; positivity
    have hA_bound : (τLo / d * A i j) ^ 2 ≤ τLo ^ 2 * (if 0 < s then A i j ^ 2 / s ^ 2 else 0) := by
      by_cases hs : 0 < s
      · rw [ite_eq_left hs]; have hle_d : s ≤ d := by dsimp [d]; linarith [mul_pos hε hτLo_pos]
        have hsq := pow_le_pow_left₀ (div_nonneg hτLo_pos.le hd_pos.le)
          (div_le_div_of_nonneg_left hτLo_pos.le hs hle_d) 2
        calc (τLo / d * A i j) ^ 2 = (τLo / d) ^ 2 * A i j ^ 2 := by ring
          _ ≤ (τLo / s) ^ 2 * A i j ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = τLo ^ 2 * (A i j ^ 2 / s ^ 2) := by ring_nf
      · rw [ite_eq_right hs, hA_zero i j (le_antisymm (not_lt.1 hs) (by positivity)),
          mul_zero, zero_pow two_ne_zero, mul_zero]
    have hB_bound : (τLo / d * B i j) ^ 2 ≤ B i j ^ 2 / ε ^ 2 := by
      have hfrac : τLo / d ≤ 1 / ε := by
        rw [div_le_div_iff₀ hd_pos hε]; dsimp [d]; linarith [show 0 ≤ s by positivity]
      have hsq := pow_le_pow_left₀ (div_nonneg hτLo_pos.le hd_pos.le) hfrac 2
      calc (τLo / d * B i j) ^ 2 = (τLo / d) ^ 2 * B i j ^ 2 := by ring
        _ ≤ (1 / ε) ^ 2 * B i j ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = B i j ^ 2 / ε ^ 2 := by ring
    rw [show (τLo / d) ^ 2 * (D.Uᵀ * R * D.U) i j ^ 2 = (τLo / d * (D.Uᵀ * R * D.U) i j) ^ 2 by
      ring]
    linarith [mul_le_mul_of_nonneg_left hA_bound (inv_nonneg.2 h1θ_pos.le),
      mul_le_mul_of_nonneg_left hB_bound (inv_nonneg.2 hθ_pos.le)]
  have hsum_le : emdTauPhi D ε (D.Uᵀ * R * D.U) τLo ≤ (1 - θ)⁻¹ * (τLo ^ 2 * C_A2) + θ⁻¹ * r ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsplit_term i j).trans_eq (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, C_A2, hB_sq]; congr 1;
        dsimp [r]; ring)
  have hτLo_sq : τLo ^ 2 ≤ ((1 - r) / 2) * (1 - θ) / (C_A2 + 1) :=
    (pow_le_pow_left₀ hτLo_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have htermA : (1 - θ)⁻¹ * (τLo ^ 2 * C_A2) ≤ (1 - r) / 2 := by
    have hCA_le : C_A2 / (C_A2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτLo_sq hCA2_nn)
      (inv_nonneg.2 h1θ_pos.le)).trans (by rw [show (1 - θ)⁻¹ * ((((1 - r) / 2) * (1 - θ) /
      (C_A2 + 1)) * C_A2) = ((1 - r) / 2) * (C_A2 / (C_A2 + 1)) by
        field_simp [h1θ_pos.ne', (by positivity : C_A2 + 1 ≠ 0)]]; nlinarith)
  have htermB : θ⁻¹ * r ^ 2 ≤ r := by rw [inv_mul_le_iff₀ hθ_pos]; dsimp [θ]; nlinarith
  linarith
/-- Repaired Lemma 2: existence and uniqueness of $\tau > 0$ with $\tau \|Y_\tau\|_F = 1$. -/
theorem existsUnique_emdTau {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε)
    (hfeas : ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) (hz : ε < ‖emdDiv h z + ρ₁ - ρ₀‖) :
    ∃! τ : ℝ, 0 < τ ∧ τ * ‖emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)‖ = 1 := by
  set K := backwardDiffMat n h; set R := emdDiv h z + ρ₁ - ρ₀; set W := D.Uᵀ * R * D.U
  have hR_pos : 0 < ‖R‖ := lt_trans hε hz
  have hW_sq : ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 = ‖R‖ ^ 2 := by
    rw [show ‖R‖ = ‖W‖ by dsimp [W]; rw [frobenius_norm_mul_orthogonal_right _ hD.1,
      frobenius_norm_orthogonal_mul_left (transpose_mem_orthogonalGroup hD.1)],
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
  have hstrict := strictMonoOn_emdTauPhi D hε W (exists_pos_sigma_sq_add_ne_zero D hD hε hfeas hz)
  have hiff : ∀ τ : ℝ, 0 < τ → (τ * ‖emdYMat D ε τ R‖ = 1 ↔ emdTauPhi D ε W τ = 1) := fun τ hτ ↦ by
    rw [emdTauPhi_eq_mul_norm_sq]; have := mul_nonneg hτ.le (norm_nonneg (emdYMat D ε τ R))
    exact ⟨fun e ↦ by rw [e, one_pow], fun e ↦ by nlinarith⟩
  have hsigma_le : ∀ i : Fin n, emdPadSigma D i ^ 2 ≤ ‖K‖ ^ 2 := fun i ↦ by
    rw [emdPadSigma_def]; split_ifs with hi
    · have hsum_sq := hD.toOrderedThinSVD.1.sum_sq_eq_sum_sq_entries
      have hK_sq : ∑ i' : Fin n, ∑ j' : Fin (n - 1), K i' j' ^ 2 = ‖K‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
      rw [hK_sq] at hsum_sq; rw [← hsum_sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (D.s k))
        (Finset.mem_univ (⟨i.1, hi⟩ : Fin (min n (n - 1))))
    · simp
  set M₂ : ℝ := 2 * ‖K‖ ^ 2 + 1; have hdiff_pos : 0 < ‖R‖ - ε := sub_pos.2 hz
  set τHi : ℝ := M₂ / (‖R‖ - ε); have hτHi_pos : 0 < τHi := div_pos (by positivity) hdiff_pos
  have hhi : 1 ≤ emdTauPhi D ε W τHi := by
    have hterm : ∀ i j : Fin n, (1 / ‖R‖) ^ 2 * W i j ^ 2 ≤
        (τHi / (emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2 + ε * τHi)) ^ 2 * W i j ^ 2 := by
      intro i j; set s := emdPadSigma D i ^ 2 + emdPadSigma D j ^ 2
      have hd : 0 < s + ε * τHi := by positivity
      have hs_le : s ≤ M₂ := by dsimp [s, M₂]; linarith [hsigma_le i, hsigma_le j]
      have hM₂_eq : M₂ = (‖R‖ - ε) * τHi := by dsimp [τHi]; field_simp [hdiff_pos.ne']
      have hfrac : 1 / ‖R‖ ≤ τHi / (s + ε * τHi) := by rw [div_le_div_iff₀ hR_pos hd]; linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac 2) (sq_nonneg _)
    calc 1 = (1 / ‖R‖) ^ 2 * ‖R‖ ^ 2 := by field_simp [hR_pos.ne']
      _ = ∑ i : Fin n, ∑ j : Fin n, (1 / ‖R‖) ^ 2 * W i j ^ 2 := by
          rw [← hW_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ ≤ emdTauPhi D ε W τHi := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  obtain ⟨y, hy⟩ := hfeas
  obtain ⟨τLo, hτLo_pos, hτLo_le, hlo⟩ := emdTauPhi_tauLo_lt (z := z) D hD hε hτHi_pos hy
  have hcont : ContinuousOn (emdTauPhi D ε W) (Set.Icc τLo τHi) := by
    have hsum : ContinuousOn (∑ i : Fin n, ∑ j : Fin n, fun τ : ℝ ↦ (τ / (emdPadSigma D i ^ 2 +
        emdPadSigma D j ^ 2 + ε * τ)) ^ 2 * W i j ^ 2) (Set.Icc τLo τHi) :=
      Finset.sum_induction _ (fun g ↦ ContinuousOn g (Set.Icc τLo τHi))
        (fun _ _ ha hb ↦ ha.add hb) continuousOn_const fun i _ ↦
        Finset.sum_induction _ (fun g ↦ ContinuousOn g (Set.Icc τLo τHi))
          (fun _ _ ha hb ↦ ha.add hb) continuousOn_const fun j _ ↦
          ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.div (s := Set.Icc τLo τHi)
            continuousOn_id (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            fun τ hτ ↦ (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hε
              (lt_of_lt_of_le hτLo_pos hτ.1))).ne') 2) continuousOn_const
    convert hsum using 1; ext τ; simp [emdTauPhi]
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc hτLo_le hcont ⟨hlo.le, hhi⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτLo_pos hτ_mem.1
  exact ⟨τ, ⟨hτ_pos, (hiff τ hτ_pos).2 hτ_eq⟩, fun τ' ⟨hτ'_pos, hτ'_eq⟩ ↦ hstrict.injOn hτ'_pos
    hτ_pos
    (((hiff τ' hτ'_pos).1 hτ'_eq).trans hτ_eq.symm)⟩
/-- Unique positive scaling parameter $\tau > 0$ solving $1 = \tau \|Y_\tau\|_F$ in Lemma 2. -/
noncomputable def emdTau {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (z : EmdFlux n) : ℝ := by
  classical
  let D := Matrix.canonicalFullSVD (backwardDiffMat n h)
  exact if hτ : ∃! τ : ℝ, 0 < τ ∧
      τ * ‖emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)‖ = 1 then hτ.exists.choose else 1
/-- Positivity and fixed-point equation $\tau \|Y_\tau\|_F = 1$ for `emdTau`. -/
theorem emdTau_spec {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε)
    (hfeas : ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) (hz : ε < ‖emdDiv h z + ρ₁ - ρ₀‖) :
    0 < emdTau h ρ₀ ρ₁ ε z ∧
      emdTau h ρ₀ ρ₁ ε z * ‖emdYMat D ε (emdTau h ρ₀ ρ₁ ε z) (emdDiv h z + ρ₁ - ρ₀)‖ = 1 := by
  classical
  let D₀ := Matrix.canonicalFullSVD (backwardDiffMat n h)
  have hD₀ : D₀.IsFullSVD (backwardDiffMat n h) :=
    Matrix.isFullSVD_canonicalFullSVD (backwardDiffMat n h)
  have hex := existsUnique_emdTau D₀ hD₀ hε hfeas hz
  have hdef : emdTau h ρ₀ ρ₁ ε z = hex.exists.choose := by simp only [emdTau, D₀, dite_eq_left hex]
  have hspec := hex.exists.choose_spec; rw [← hdef] at hspec; refine ⟨hspec.1, ?_⟩
  rw [norm_emdYMat_eq_of_isFullSVD hD hD₀ hε hspec.1]; exact hspec.2
/-- Equivalence flattening discrete flux grid coordinates onto a single finite index type. -/
def emdIdxEquiv (n : ℕ) :
    (Fin (n - 1) × Fin n) ⊕ (Fin n × Fin (n - 1)) ≃ Fin ((n - 1) * n + n * (n - 1)) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
/-- Euclidean vectorization of a discrete flux pair `m : EmdFlux n`. -/
def emdToVec {n : ℕ} (m : EmdFlux n) : EuclideanSpace ℝ (Fin ((n - 1) * n + n * (n - 1))) :=
  WithLp.toLp 2 fun k ↦ match (emdIdxEquiv n).symm k with
    | Sum.inl (i, j) => m.1 i j
    | Sum.inr (i, j) => m.2 i j
/-- Inverse reconstruction of a discrete flux pair `EmdFlux n` from its Euclidean vector. -/
def emdOfVec {n : ℕ} (v : EuclideanSpace ℝ (Fin ((n - 1) * n + n * (n - 1)))) : EmdFlux n :=
  (Matrix.of fun i j ↦ v (emdIdxEquiv n (Sum.inl (i, j))),
   Matrix.of fun i j ↦ v (emdIdxEquiv n (Sum.inr (i, j))))
private lemma emdOfVec_emdToVec {n : ℕ} (m : EmdFlux n) :
    emdOfVec (emdToVec m) = m := by ext i j <;> simp [emdOfVec, emdToVec]
private lemma emdToVec_emdOfVec {n : ℕ} (v : EuclideanSpace ℝ (Fin ((n - 1) * n + n * (n - 1)))) :
    emdToVec (emdOfVec v) = v := by
  ext k; rcases h : (emdIdxEquiv n).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp [emdToVec, emdOfVec, (Equiv.symm_apply_eq (emdIdxEquiv n)).1 h]
private lemma emdToVec_add {n : ℕ} (m₁ m₂ : EmdFlux n) :
    emdToVec (m₁ + m₂) = emdToVec m₁ + emdToVec m₂ := by
  ext k; simp only [emdToVec, PiLp.add_apply, PiLp.toLp_apply]
  rcases (emdIdxEquiv n).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
private lemma emdToVec_sub {n : ℕ} (m₁ m₂ : EmdFlux n) :
    emdToVec (m₁ - m₂) = emdToVec m₁ - emdToVec m₂ := by
  ext k; simp only [emdToVec, PiLp.sub_apply, PiLp.toLp_apply]
  rcases (emdIdxEquiv n).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
private lemma emdToVec_nsmul {n : ℕ} (k : ℕ) (m : EmdFlux n) :
    emdToVec (k • m) = k • emdToVec m := by
  ext j; simp only [emdToVec, PiLp.smul_apply, nsmul_eq_mul, PiLp.toLp_apply]
  rcases (emdIdxEquiv n).symm j with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [nsmul_eq_mul]
private lemma inner_emdToVec {n : ℕ} (m₁ m₂ : EmdFlux n) :
    ⟪emdToVec m₁, emdToVec m₂⟫_ℝ = ⟪m₁.1, m₂.1⟫_ℝ + ⟪m₁.2, m₂.2⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_equiv (emdIdxEquiv n).symm _ (fun s ↦ match s with
      | Sum.inl (i, j) => m₁.1 i j * m₂.1 i j
      | Sum.inr (i, j) => m₁.2 i j * m₂.2 i j)
    (fun k ↦ by rcases h : (emdIdxEquiv n).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;>
      simp [emdToVec, h, mul_comm])]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
private lemma continuous_emdOfVec {n : ℕ} : Continuous (@emdOfVec n) :=
  Continuous.prodMk (continuous_matrix fun _ _ ↦ PiLp.continuous_apply 2 _ _)
    (continuous_matrix fun _ _ ↦ PiLp.continuous_apply 2 _ _)
/-- Euclidean vectorization of an `n × n` real matrix. -/
def emdMatToVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin (n * n)) :=
  WithLp.toLp 2 fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
private lemma norm_emdMatToVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ‖emdMatToVec M‖ = ‖M‖ := by
  have hin : ⟪emdMatToVec M, emdMatToVec M⟫_ℝ = ⟪M, M⟫_ℝ := by
    rw [PiLp.inner_apply, Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin n × Fin n ↦ M p.1 p.2 * M p.1 p.2) (fun k ↦ by simp [emdMatToVec]; ring)]
    simp only [Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hin]
/-- Linear map realizing `emdDiv h` on vectorized discrete fluxes. -/
noncomputable def emdDivLinear (n : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (Fin ((n - 1) * n + n * (n - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n * n)) where
  toFun v := emdMatToVec (emdDiv h (emdOfVec v))
  map_add' u v := by rw [show emdOfVec (u + v) = emdOfVec u + emdOfVec v from rfl, emdDiv_add]; rfl
  map_smul' c v := by rw [show emdOfVec (c • v) = c • emdOfVec v from rfl, emdDiv_smul]; rfl
/-- Matrix representation of `emdDivLinear n h` in standard Euclidean coordinates. -/
noncomputable def emdDivMat (n : ℕ) (h : ℝ) :
    Matrix (Fin (n * n)) (Fin ((n - 1) * n + n * (n - 1))) ℝ :=
  Matrix.toEuclideanLin.symm (emdDivLinear n h)
private lemma toEuclideanLin_emdDivMat {n : ℕ} (h : ℝ)
    (v : EuclideanSpace ℝ (Fin ((n - 1) * n + n * (n - 1)))) :
    (emdDivMat n h).toEuclideanLin v = emdMatToVec (emdDiv h (emdOfVec v)) :=
  congrArg (fun f ↦ f v) (Matrix.toEuclideanLin.apply_symm_apply (emdDivLinear n h))
private lemma mem_constraintSet_emdToVec_iff {n : ℕ} {h : ℝ}
    {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} {m : EmdFlux n} :
    emdToVec m ∈ constraintSet (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε ↔
      m ∈ emdConstraintSet h ρ₀ ρ₁ ε := by
  rw [mem_constraintSet_iff, toEuclideanLin_emdDivMat, emdOfVec_emdToVec,
    show emdMatToVec (emdDiv h m) - emdMatToVec (ρ₀ - ρ₁) =
      emdMatToVec (emdDiv h m - (ρ₀ - ρ₁)) from rfl,
    norm_emdMatToVec, mem_emdConstraintSet_iff,
    show emdDiv h m - (ρ₀ - ρ₁) = emdDiv h m + ρ₁ - ρ₀ by abel]
/-- Euclidean projection onto the `(EMD_ε)` constraint set `emdConstraintSet h ρ₀ ρ₁ ε`. -/
noncomputable def emdProj {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (z : EmdFlux n) : EmdFlux n :=
  emdOfVec (projConstraint (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε (emdToVec z))
theorem emdProj_def {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (z : EmdFlux n) :
    emdProj h ρ₀ ρ₁ ε z =
      emdOfVec (projConstraint (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε (emdToVec z)) := rfl
/-- Membership of `emdProj h ρ₀ ρ₁ ε z` in `emdConstraintSet h ρ₀ ρ₁ ε`. -/
theorem emdProj_mem_emdConstraintSet {n : ℕ} {h : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} (hne : (emdConstraintSet h ρ₀ ρ₁ ε).Nonempty) (z : EmdFlux n) :
    emdProj h ρ₀ ρ₁ ε z ∈ emdConstraintSet h ρ₀ ρ₁ ε := by
  obtain ⟨m₀, hm₀⟩ := hne
  have hmem := projConstraint_mem_constraintSet (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε
    ⟨emdToVec m₀, mem_constraintSet_emdToVec_iff.2 hm₀⟩ (emdToVec z)
  rwa [← mem_constraintSet_emdToVec_iff, emdProj_def, emdToVec_emdOfVec]
private lemma eq_emdProj_iff_inner_nonpos {n : ℕ} {h : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hne : (emdConstraintSet h ρ₀ ρ₁ ε).Nonempty) (z u : EmdFlux n) : u = emdProj h ρ₀ ρ₁ ε z ↔
      u ∈ emdConstraintSet h ρ₀ ρ₁ ε ∧ ∀ m ∈ emdConstraintSet h ρ₀ ρ₁ ε,
        ⟪m.1 - u.1, z.1 - u.1⟫_ℝ + ⟪m.2 - u.2, z.2 - u.2⟫_ℝ ≤ 0 := by
  obtain ⟨m₀, hm₀⟩ := hne
  have hiff := eq_projConstraint_iff_inner_nonpos (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε
    ⟨emdToVec m₀, mem_constraintSet_emdToVec_iff.2 hm₀⟩ (emdToVec z) (emdToVec u)
  have hu_eq : u = emdProj h ρ₀ ρ₁ ε z ↔ emdToVec u = projConstraint (emdDivMat n h)
      (emdMatToVec (ρ₀ - ρ₁)) ε (emdToVec z) := ⟨fun h ↦ by subst h; rw [emdProj_def,
      emdToVec_emdOfVec], fun h ↦ by rw [emdProj_def, ← h, emdOfVec_emdToVec]⟩
  rw [hu_eq, hiff, mem_constraintSet_emdToVec_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall m hm ↦ ?_, fun hall v hv ↦ ?_⟩
  · have hle := hall (emdToVec m) (mem_constraintSet_emdToVec_iff.2 hm)
    rwa [← emdToVec_sub, ← emdToVec_sub, inner_emdToVec] at hle
  · have hm : emdOfVec v ∈ emdConstraintSet h ρ₀ ρ₁ ε := by
      rwa [← mem_constraintSet_emdToVec_iff, emdToVec_emdOfVec]
    have hle := hall (emdOfVec v) hm
    rw [← emdToVec_emdOfVec v, ← emdToVec_sub, ← emdToVec_sub, inner_emdToVec]; exact hle
/-- Repaired Lemma 2 (interior/boundary case): $\mathcal{P}_{\mathcal{C}}(z) = z$. -/
theorem emdProj_eq_of_le {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (hz : ‖emdDiv h z + ρ₁ - ρ₀‖ ≤ ε) : emdProj h ρ₀ ρ₁ ε z = z := by
  have hle : ‖(emdDivMat n h).toEuclideanLin (emdToVec z) - emdMatToVec (ρ₀ - ρ₁)‖ ≤ ε := by
    rw [toEuclideanLin_emdDivMat, emdOfVec_emdToVec,
      show emdMatToVec (emdDiv h z) - emdMatToVec (ρ₀ - ρ₁) =
        emdMatToVec (emdDiv h z - (ρ₀ - ρ₁)) from rfl,
      norm_emdMatToVec, show emdDiv h z - (ρ₀ - ρ₁) = emdDiv h z + ρ₁ - ρ₀ by abel]
    exact hz
  rw [emdProj_def, projConstraint_eq_of_le (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε
    (emdToVec z) hle, emdOfVec_emdToVec]
/-- Repaired Lemma 2 (exterior case): closed-form SVD projection when $\|\mathrm{div}(z) + \rho^1 -
  \rho^0\|_F > \varepsilon$. -/
theorem emdProj_eq_of_lt {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε)
    (hfeas : ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) (hz : ε < ‖emdDiv h z + ρ₁ - ρ₀‖) :
    let τ := emdTau h ρ₀ ρ₁ ε z
    let Y := emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)
    let K := backwardDiffMat n h
    emdProj h ρ₀ ρ₁ ε z = (z.1 - Kᵀ * D.U * Y * D.Uᵀ, z.2 - D.U * Y * D.Uᵀ * K) := by
  intro τ Y K; obtain ⟨hτ_pos, hτ_norm⟩ := emdTau_spec D hD hε hfeas hz
  set R := emdDiv h z + ρ₁ - ρ₀; set q := D.U * Y * D.Uᵀ; set u : EmdFlux n := (z.1 - Kᵀ * q, z.2 -
    q * K)
  rw [← show u = (z.1 - Kᵀ * D.U * Y * D.Uᵀ, z.2 - D.U * Y * D.Uᵀ * K) by
    dsimp [u, q]; simp only [Matrix.mul_assoc]]
  have hdiv_u : emdDiv h u + ρ₁ - ρ₀ = (ε * τ) • q := by
    change emdDiv h (z - emdAdjoint h q) + ρ₁ - ρ₀ = (ε * τ) • q; rw [emdDiv_sub, emdDiv_emdAdjoint,
      show emdDiv h z - ((K * Kᵀ) * q + q * (K * Kᵀ)) + ρ₁ - ρ₀ =
        R - ((K * Kᵀ) * q + q * (K * Kᵀ)) by dsimp [R]; abel, ← sylvester_emdYMat hD hε hτ_pos R];
          abel
  have hq_norm : ‖q‖ = ‖Y‖ := by
    dsimp [q]; rw [frobenius_norm_mul_orthogonal_right _ (transpose_mem_orthogonalGroup hD.1),
      frobenius_norm_orthogonal_mul_left hD.1]
  have hu_mem : u ∈ emdConstraintSet h ρ₀ ρ₁ ε := by
    rw [mem_emdConstraintSet_iff, hdiv_u, norm_smul, Real.norm_of_nonneg (mul_pos hε hτ_pos).le,
      hq_norm, mul_assoc, hτ_norm, mul_one]
  symm; refine (eq_emdProj_iff_inner_nonpos ⟨u, hu_mem⟩ z u).2 ⟨hu_mem, fun m hm ↦ ?_⟩
  rw [show ⟪m.1 - u.1, z.1 - u.1⟫_ℝ + ⟪m.2 - u.2, z.2 - u.2⟫_ℝ = ⟪emdDiv h (m - u), q⟫_ℝ by
      rw [show m.1 - u.1 = (m - u).1 from rfl, show m.2 - u.2 = (m - u).2 from rfl,
        show z.1 - u.1 = (z - u).1 from rfl, show z.2 - u.2 = (z - u).2 from rfl,
        show z - u = emdAdjoint h q by change z - (z - emdAdjoint h q) = _; abel,
        ← frobenius_inner_emdDiv],
    show emdDiv h (m - u) = (emdDiv h m + ρ₁ - ρ₀) - (ε * τ) • q by
      rw [emdDiv_sub, ← hdiv_u]; abel, inner_sub_left]
  have hcs : ⟪emdDiv h m + ρ₁ - ρ₀, q⟫_ℝ ≤ ε * ‖q‖ := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (mem_emdConstraintSet_iff.1 hm) (norm_nonneg _))
  have hpen : ⟪(ε * τ) • q, q⟫_ℝ = ε * ‖q‖ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq,
      show (ε * τ) * ‖q‖ ^ 2 = ε * (τ * ‖q‖) * ‖q‖ by ring, hq_norm, hτ_norm, mul_one]
  linarith
/-- Repaired Lemma 2 (full statement). -/
theorem emdProj_eq {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε)
    (hfeas : ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) :
    let τ := emdTau h ρ₀ ρ₁ ε z
    let Y := emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)
    let K := backwardDiffMat n h
    emdProj h ρ₀ ρ₁ ε z = if ‖emdDiv h z + ρ₁ - ρ₀‖ ≤ ε then z
      else (z.1 - Kᵀ * D.U * Y * D.Uᵀ, z.2 - D.U * Y * D.Uᵀ * K) := by
  intro τ Y K; split_ifs with hz
  · exact emdProj_eq_of_le hz
  · exact emdProj_eq_of_lt D hD hε hfeas (lt_of_not_ge hz)
/-- Repaired Lemma 2 under equal total mass. -/
theorem emdProj_eq_of_sum_eq {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hn : 1 ≤ n) (hh : 0 < h) (hε : 0 < ε)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, ρ₀ i j = ∑ i : Fin n, ∑ j : Fin n, ρ₁ i j) :
    let τ := emdTau h ρ₀ ρ₁ ε z
    let Y := emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)
    let K := backwardDiffMat n h
    emdProj h ρ₀ ρ₁ ε z = if ‖emdDiv h z + ρ₁ - ρ₀‖ ≤ ε then z
      else (z.1 - Kᵀ * D.U * Y * D.Uᵀ, z.2 - D.U * Y * D.Uᵀ * K) :=
  emdProj_eq D hD hε (condC3_emd_of_sum_eq hn hh.ne' hε hsum)
/-- Stacked block-row projection identity. -/
theorem emdStack_emdProj_of_lt {n : ℕ} {h ε : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hε : 0 < ε)
    (hfeas : ∃ y : EmdFlux n, ‖emdDiv h y + ρ₁ - ρ₀‖ < ε) (hz : ε < ‖emdDiv h z + ρ₁ - ρ₀‖) :
    let τ := emdTau h ρ₀ ρ₁ ε z
    let Y := emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)
    let K := backwardDiffMat n h
    emdStack (emdProj h ρ₀ ρ₁ ε z) = emdStack z -
        Matrix.fromBlocks (Kᵀ * D.U) 0 0 (Kᵀ * D.U) * Matrix.fromRows Y Yᵀ * D.Uᵀ := by
  intro τ Y K; rw [emdProj_eq_of_lt D hD hε hfeas hz, show Matrix.fromBlocks (Kᵀ * D.U) 0 0
    (Kᵀ * D.U) * Matrix.fromRows Y Yᵀ * D.Uᵀ = emdStack (Kᵀ * D.U * Y * D.Uᵀ, D.U * Y * D.Uᵀ * K)
    by simp only [Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromRows_mul, emdStack_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc], ← emdStack_sub]; rfl

end EmdProjection

/-! ### Algorithm 4: Proximal Projection Method for EMD and Convergence -/

section Algorithm4
/-- Entrywise soft-thresholding shrinkage operator on matrices with threshold $\alpha$. -/
noncomputable def emdShrinkMat {p q : ℕ} (α : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ := Matrix.of fun i j ↦ Real.softThreshold α (M i j)
theorem emdShrinkMat_def {p q : ℕ} (α : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) : emdShrinkMat α M =
    Matrix.of fun i j ↦ Real.softThreshold α (M i j) := rfl
@[simp, grind =] theorem emdShrinkMat_apply {p q : ℕ} (α : ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin q) : emdShrinkMat α M i j = Real.softThreshold α (M i j) := rfl
/-- Dual/shadow iterate sequence $\{z^k\}$ of Algorithm 4. -/
noncomputable def ppEmdIterZ {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (z₀ : EmdFlux n) : ℕ → EmdFlux n
  | 0 => z₀
  | k + 1 =>
    let z := ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k
    let m := emdProj h ρ₀ ρ₁ ε z
    (z.1 + emdShrinkMat α (2 • m.1 - z.1) - m.1, z.2 + emdShrinkMat α (2 • m.2 - z.2) - m.2)
/-- Primal flux iterate sequence $\{m^k\}$ of Algorithm 4. -/
noncomputable def ppEmdIterM {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (z₀ : EmdFlux n) (k : ℕ) : EmdFlux n :=
  emdProj h ρ₀ ρ₁ ε (ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k)
theorem ppEmdIterZ_zero {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (z₀ : EmdFlux n) : ppEmdIterZ h ρ₀ ρ₁ ε α z₀ 0 = z₀ := rfl
theorem ppEmdIterZ_succ {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (z₀ : EmdFlux n) (k : ℕ) :
    let z := ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k
    let m := ppEmdIterM h ρ₀ ρ₁ ε α z₀ k
    ppEmdIterZ h ρ₀ ρ₁ ε α z₀ (k + 1) = (z.1 + emdShrinkMat α (2 • m.1 - z.1) - m.1,
      z.2 + emdShrinkMat α (2 • m.2 - z.2) - m.2) := rfl
theorem ppEmdIterM_def {n : ℕ} (h : ℝ) (ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (z₀ : EmdFlux n) (k : ℕ) : ppEmdIterM h ρ₀ ρ₁ ε α z₀ k =
    emdProj h ρ₀ ρ₁ ε (ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k) := rfl
/-- Closed-form SVD expression for `ppEmdIterM` under equal total mass. -/
theorem ppEmdIterM_eq {n : ℕ} {h ε α : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    {z₀ : EmdFlux n} (D : Matrix.FullSVD n (n - 1))
    (hD : D.IsFullSVD (backwardDiffMat n h)) (hn : 1 ≤ n) (hh : 0 < h) (hε : 0 < ε)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, ρ₀ i j = ∑ i : Fin n, ∑ j : Fin n, ρ₁ i j) (k : ℕ) :
    let z := ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k
    let τ := emdTau h ρ₀ ρ₁ ε z
    let Y := emdYMat D ε τ (emdDiv h z + ρ₁ - ρ₀)
    let K := backwardDiffMat n h
    ppEmdIterM h ρ₀ ρ₁ ε α z₀ k = if ‖emdDiv h z + ρ₁ - ρ₀‖ ≤ ε then z
      else (z.1 - Kᵀ * D.U * Y * D.Uᵀ, z.2 - D.U * Y * D.Uᵀ * K) :=
  emdProj_eq_of_sum_eq D hD hn hh hε hsum
/-- Every primal iterate `ppEmdIterM` of Algorithm 4 belongs to `emdConstraintSet h ρ₀ ρ₁ ε`. -/
theorem ppEmdIterM_mem_emdConstraintSet {n : ℕ} {h ε α : ℝ}
    {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ} {z₀ : EmdFlux n} (hn : 1 ≤ n) (hh : 0 < h) (hε : 0 < ε)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, ρ₀ i j = ∑ i : Fin n, ∑ j : Fin n, ρ₁ i j) (k : ℕ) :
    ppEmdIterM h ρ₀ ρ₁ ε α z₀ k ∈ emdConstraintSet h ρ₀ ρ₁ ε := by
  obtain ⟨y, hy⟩ := exists_emdDiv_eq_of_sum_eq hn hh.ne' hsum
  exact emdProj_mem_emdConstraintSet ⟨y, by simp [hy, hε.le]⟩ _
private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have := hf a (Finset.mem_insert_self a s)
    have := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma softThreshold_emdToVec {n : ℕ} (α : ℝ) (w : EmdFlux n) :
    EuclideanSpace.softThreshold α (emdToVec w) =
      emdToVec (emdShrinkMat α w.1, emdShrinkMat α w.2) := by
  rw [← show emdOfVec (EuclideanSpace.softThreshold α (emdToVec w)) = (emdShrinkMat α w.1,
    emdShrinkMat α w.2) by ext i j <;> simp [emdOfVec, emdToVec,
      EuclideanSpace.softThreshold_apply], emdToVec_emdOfVec]
private lemma inGamma0_l1_euclid (N : ℕ) : VariationalAnalysis.InGamma0
    (fun x : EuclideanSpace ℝ (Fin N) ↦ ((∑ k : Fin N, |x k| : ℝ) : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ k : Fin N, |x k| := by
      rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ k : Fin N, |x k|) =
        ∑ k ∈ (Finset.univ : Finset (Fin N)), fun x : EuclideanSpace ℝ (Fin N) ↦ |x k| by ext; simp]
      exact Finset.sum_induction (fun k (x : EuclideanSpace ℝ (Fin N)) ↦ |x k|) Continuous
        (fun _ _ ha hb ↦ ha.add hb) continuous_const
        (fun k _ ↦ continuous_abs.comp (PiLp.continuous_apply 2 _ k))
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have hterm : ∀ k : Fin N, |a * x₁ k + b * x₂ k| ≤ a * |x₁ k| + b * |x₂ k| := fun k ↦
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hle := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hterm k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle; exact hle.trans (by nlinarith)
private lemma isCoercive_l1_euclid (N : ℕ) : VariationalAnalysis.IsCoercive
    (fun x : EuclideanSpace ℝ (Fin N) ↦ ((∑ k : Fin N, |x k| : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M; refine ⟨max M 0, fun x hx ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ (∑ k : Fin N, |x k|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
    exact sum_sq_le_sq_sum_nonneg Finset.univ (fun k ↦ |x k|) fun k _ ↦ abs_nonneg _
  have hsum_nn : 0 ≤ ∑ k : Fin N, |x k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  exact EReal.coe_le_coe_iff.2 ((le_max_left M 0).trans (hx.trans (by nlinarith [norm_nonneg x])))
/-- **Convergence of Algorithm 4**: global convergence to an $\ell_1$-optimal feasible flux. -/
theorem ppEmd_convergence {n : ℕ} {h ε α : ℝ} {ρ₀ ρ₁ : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hh : 0 < h) (hε : 0 < ε) (hα : 0 < α)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, ρ₀ i j = ∑ i : Fin n, ∑ j : Fin n, ρ₁ i j) (z₀ : EmdFlux n) :
    ∃ zStar mStar : EmdFlux n, Tendsto (ppEmdIterZ h ρ₀ ρ₁ ε α z₀) atTop (𝓝 zStar) ∧
      Tendsto (ppEmdIterM h ρ₀ ρ₁ ε α z₀) atTop (𝓝 mStar) ∧ mStar ∈ emdConstraintSet h ρ₀ ρ₁ ε ∧
      IsMinOn emdObj (emdConstraintSet h ρ₀ ρ₁ ε) mStar := by
  let N := (n - 1) * n + n * (n - 1); let H := EuclideanSpace ℝ (Fin N)
  let f : H → EReal := fun x ↦ ((∑ k : Fin N, |x k| : ℝ) : EReal)
  let C : Set H := constraintSet (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε
  have hf_eq : ∀ m : EmdFlux n, emdObj m = f (emdToVec m) := fun m ↦ by
    simp only [emdObj_def, f, EReal.coe_eq_coe_iff]; symm
    rw [Fintype.sum_equiv (emdIdxEquiv n).symm _ (fun s ↦ match s with
        | Sum.inl (i, j) => |m.1 i j|
        | Sum.inr (i, j) => |m.2 i j|)
      (fun k ↦ by rcases h : (emdIdxEquiv n).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [emdToVec, h])]
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hf_gamma := inGamma0_l1_euclid N
  obtain ⟨y₀, hy₀⟩ := exists_emdDiv_eq_of_sum_eq hn hh.ne' hsum; let y : H := emdToVec y₀
  have hy_lin : (emdDivMat n h).toEuclideanLin y = emdMatToVec (ρ₀ - ρ₁) := by
    rw [toEuclideanLin_emdDivMat, emdOfVec_emdToVec, hy₀]
  have hy_int : y ∈ interior C := by
    let L := (emdDivMat n h).toEuclideanLin.toContinuousLinearMap; let r : ℝ := ε / (‖L‖ + 1)
    refine mem_interior.2 ⟨Metric.ball y r, fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (div_pos hε (by positivity))⟩
    rw [mem_constraintSet_iff, ← sub_zero (emdMatToVec (ρ₀ - ρ₁)), ← hy_lin, sub_zero, ← map_sub]
    have hmul : ‖L‖ * ‖x - y‖ ≤ ‖L‖ * r :=
      mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hx).le (norm_nonneg _)
    have hr_le : ‖L‖ * r < ε := by
      dsimp [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    exact (L.le_opNorm (x - y)).trans (hmul.trans hr_le.le)
  have hy_C : y ∈ C := interior_subset hy_int
  have hC_conv := convex_constraintSet (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε
  have hri : (intrinsicInterior ℝ {x : H | f x ≠ ⊤} ∩ intrinsicInterior ℝ C).Nonempty :=
    ⟨y, by rw [show {x : H | f x ≠ ⊤} = Set.univ from Set.eq_univ_of_forall fun _ ↦
        EReal.coe_ne_top _, TauCeti.intrinsicInterior_univ]; exact Set.mem_univ y,
      TauCeti.mem_intrinsicInterior_iff_eventually.2 ⟨subset_affineSpan ℝ C hy_C,
        Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hy_int) fun _ hw _ ↦ hw⟩⟩
  have hC_gamma : VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨⟨y, hy_C⟩,
      isClosed_constraintSet (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε, hC_conv⟩
  let g : H → EReal := fun x ↦ f x + VariationalAnalysis.charIndicator C x
  have hg_gamma : VariationalAnalysis.InGamma0 g :=
    hf_gamma.add_of_exists_ne_top hC_gamma ⟨y, EReal.coe_ne_top _, by simp [hy_C]⟩
  have hg_coer : VariationalAnalysis.IsCoercive g := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    have hR := VariationalAnalysis.isCoercive_iff_forall_exists.1 (isCoercive_l1_euclid N)
    intro M; obtain ⟨r, hr⟩ := hR M; refine ⟨r, fun x hx ↦ (hr x hx).trans ?_⟩
    simpa using add_le_add_right (VariationalAnalysis.charIndicator_nonneg C x) (f x)
  obtain ⟨xOpt, hxOpt⟩ := hg_gamma.exists_isMinOn_of_isCoercive hg_coer
  have hxOpt_C : xOpt ∈ C := by
    by_contra hnot; have hle := (isMinOn_univ_iff.1 hxOpt) y
    change f xOpt + VariationalAnalysis.charIndicator C xOpt ≤
      f y + VariationalAnalysis.charIndicator C y at hle
    simp only [VariationalAnalysis.charIndicator_of_notMem hnot,
      VariationalAnalysis.charIndicator_of_mem hy_C, add_zero] at hle
    rw [EReal.add_top_of_ne_bot (hf_gamma.1.ne_bot xOpt), top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hxOpt_min : IsMinOn f C xOpt := fun x hx ↦ by
    have hle := (isMinOn_univ_iff.1 hxOpt) x
    change f xOpt + VariationalAnalysis.charIndicator C xOpt ≤
      f x + VariationalAnalysis.charIndicator C x at hle
    rwa [VariationalAnalysis.charIndicator_of_mem hxOpt_C,
      VariationalAnalysis.charIndicator_of_mem hx, add_zero, add_zero] at hle
  let A_op := TauCeti.subdifferential (innerₗ H) f
  let B_op := TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C)
  have hA_max :=
    MonotoneOperator.isMaximalMonotone_subdifferential hf_gamma.1 hf_gamma.2.2 hf_gamma.2.1
  have hB_max :=
    MonotoneOperator.isMaximalMonotone_subdifferential hC_gamma.1 hC_gamma.2.2 hC_gamma.2.1
  have hxOpt_zero : xOpt ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A_op B_op) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    obtain ⟨u, hu, hneg⟩ :=
      (VariationalAnalysis.isMinOn_iff_zero_mem_subdifferential_add_subdifferential_charIndicator
        hf_gamma.2.2 hf_gamma.1.ne_bot hC_conv hri hxOpt_C).1 hxOpt_min
    exact ⟨u, hu, -u, hneg, add_neg_cancel u⟩
  obtain ⟨wOpt, hwOpt, -⟩ := (MonotoneOperator.mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator
      hA_max hB_max hα one_ne_zero).1 hxOpt_zero
  let T := MonotoneOperator.drOperator A_op B_op α 1
  have hT_avg : IsAveraged (1 / 2) T :=
    MonotoneOperator.isAveraged_drOperator hA_max hB_max hα (by norm_num)
  have hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive 1 T := fun x y hy ↦ by
    have h := hT_avg.isStronglyQuasiNonexpansive x y hy; norm_num at h ⊢; exact h
  obtain ⟨wStar, ⟨hwStar_fix, hwStar_weak⟩, -⟩ := (
  MonotoneOperator.existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
    (γ := fun _ : ℕ ↦ (1 : ℝ)) hT_sqne ⟨wOpt, hwOpt⟩ hT_avg.isWeaklyDemiclosedAtZero
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) ⟨1, zero_lt_one, fun _ ↦ by norm_num⟩ (emdToVec z₀))
  obtain ⟨Bnd, hBnd⟩ := isBounded_iff_forall_norm_le.1 hwStar_weak.isBounded_range_of_toWeakSpace
  have hwStar_strong :
      Tendsto (krasnoselskiiMann T (fun _ ↦ 1) (emdToVec z₀)) atTop (𝓝 wStar) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) Bnd)
      (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.2 (hBnd _ (mem_range_self k)))
      hwStar_weak
  have hresB : ∀ w : H, MonotoneOperator.resolvent B_op α w =
      projConstraint (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε w := fun w ↦ by
    rw [MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hC_gamma.1 hC_gamma.2.2
      hC_gamma.2.1 hα, ← proxOp_def (VariationalAnalysis.charIndicator C) α hα w]
    exact proxOp_charIndicator_eq_projConstraint (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε ⟨y, hy_C⟩
      α hα w
  have hresA : ∀ w : H, MonotoneOperator.resolvent A_op α w = EuclideanSpace.softThreshold α w :=
    fun w ↦ by
    rw [MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hf_gamma.1 hf_gamma.2.2
      hf_gamma.2.1 hα, ← proxOp_def f α hα w, eq_comm,
      eq_proxOp_iff_isMin hf_gamma.2.1 hf_gamma.2.2 hf_gamma.1 hα, isMinOn_univ_iff]; intro z'
    have hrew : ∀ v : H, ((α : EReal) * f v + ((1 / 2 * ‖v - w‖ ^ 2 : ℝ) : EReal)) =
        (((1 / 2) * ‖w - v‖ ^ 2 + α * ∑ j : Fin N, |v j| : ℝ) : EReal) := fun v ↦ by
      simp only [f, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff, norm_sub_rev v w]; ring
    rw [hrew, hrew, EReal.coe_le_coe_iff]
    exact (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hα.le w _).2 rfl z'
  have hkm_eq : ∀ k : ℕ, emdToVec (ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k) =
      krasnoselskiiMann T (fun _ ↦ 1) (emdToVec z₀) k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ppEmdIterZ_succ, krasnoselskiiMann_succ, sub_self, zero_smul, zero_add, one_smul, ← ih]
      set zk := ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k; set mk := ppEmdIterM h ρ₀ ρ₁ ε α z₀ k
      have hT_eq : T (emdToVec zk) = emdToVec zk + (EuclideanSpace.softThreshold α
          (2 • emdToVec mk - emdToVec zk) - emdToVec mk) := by
        change MonotoneOperator.drOperator A_op B_op α 1 (emdToVec zk) = _
        rw [MonotoneOperator.drOperator_eq_add_smul_sub, one_smul,
          show emdToVec mk = MonotoneOperator.resolvent B_op α (emdToVec zk) by
            dsimp [mk, zk]; rw [ppEmdIterM_def, emdProj_def, emdToVec_emdOfVec, hresB],
          hresA, two_smul ℝ, two_smul ℕ]
      rw [hT_eq, show EuclideanSpace.softThreshold α (2 • emdToVec mk - emdToVec zk) = emdToVec
          (emdShrinkMat α (2 • mk.1 - zk.1), emdShrinkMat α (2 • mk.2 - zk.2)) by
          rw [← emdToVec_nsmul, ← emdToVec_sub, softThreshold_emdToVec]; rfl,
        ← emdToVec_sub, ← emdToVec_add]; congr 1; ext <;> simp [add_sub_assoc]
  have hz_tendsto : Tendsto (fun k ↦ emdToVec (ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k)) atTop (𝓝 wStar) :=
    by simpa only [hkm_eq] using hwStar_strong
  let mVecStar : H := MonotoneOperator.resolvent B_op α wStar
  have hm_tendsto :
      Tendsto (fun k ↦ emdToVec (ppEmdIterM h ρ₀ ρ₁ ε α z₀ k)) atTop (𝓝 mVecStar) := by
    simp_rw [show ∀ k : ℕ, emdToVec (ppEmdIterM h ρ₀ ρ₁ ε α z₀ k) =
        MonotoneOperator.resolvent B_op α (emdToVec (ppEmdIterZ h ρ₀ ρ₁ ε α z₀ k)) from fun k ↦ by
      rw [ppEmdIterM_def, emdProj_def, emdToVec_emdOfVec, hresB]]
    exact ((hB_max.isFirmlyNonexpansive_resolvent hα).lipschitzWith_one.continuous.tendsto
      wStar).comp hz_tendsto
  have hmVecStar_C : mVecStar ∈ C := by
    dsimp [mVecStar]; rw [hresB]
    exact projConstraint_mem_constraintSet (emdDivMat n h) (emdMatToVec (ρ₀ - ρ₁)) ε ⟨y, hy_C⟩ wStar
  have hmVecStar_min : IsMinOn f C mVecStar := by
    have hzero_m := MonotoneOperator.resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator
      hA_max hB_max hα one_ne_zero hwStar_fix
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hzero_m
    obtain ⟨u, hu, v, hv, huv⟩ := hzero_m; rw [eq_neg_of_add_eq_zero_right huv] at hv
    exact (
    VariationalAnalysis.isMinOn_iff_zero_mem_subdifferential_add_subdifferential_charIndicator
      hf_gamma.2.2 hf_gamma.1.ne_bot hC_conv hri hmVecStar_C).2 ⟨u, hu, hv⟩
  refine ⟨emdOfVec wStar, emdOfVec mVecStar, by simpa only [Function.comp_def, emdOfVec_emdToVec]
    using (continuous_emdOfVec.tendsto wStar).comp hz_tendsto, by simpa only [Function.comp_def,
    emdOfVec_emdToVec] using (continuous_emdOfVec.tendsto mVecStar).comp hm_tendsto, by rwa
    [← mem_constraintSet_emdToVec_iff, emdToVec_emdOfVec], ?_⟩
  · intro m hm; change emdObj (emdOfVec mVecStar) ≤ emdObj m
    rw [hf_eq (emdOfVec mVecStar), hf_eq m, emdToVec_emdOfVec]
    exact hmVecStar_min (mem_constraintSet_emdToVec_iff.2 hm)

end Algorithm4

/-! ### Source Erratum Counterexample (Unbalanced Mass in Lemma 2) -/

section ErratumCounterexample
/-- Concrete $2 \times 2$ unbalanced-mass counterexample to unguarded Lemma 2 (`emdConstraintSet 1
  ρ₀ ρ₁ ε = ∅`). -/
theorem exists_counterexample_lemma_emd_unbalanced_no_tau :
    ∃ (ε : ℝ) (ρ₀ ρ₁ : Matrix (Fin 2) (Fin 2) ℝ) (z : EmdFlux 2) (D : Matrix.FullSVD 2 (2 - 1)),
      0 < ε ∧ D.IsFullSVD (backwardDiffMat 2 1) ∧ ε < ‖emdDiv 1 z + ρ₁ - ρ₀‖ ∧
      (∀ τ : ℝ, 0 < τ → 2 ≤ τ * ‖emdYMat D ε τ (emdDiv 1 z + ρ₁ - ρ₀)‖) ∧
      (¬ ∃ τ : ℝ, 0 < τ ∧ τ * ‖emdYMat D ε τ (emdDiv 1 z + ρ₁ - ρ₀)‖ = 1) ∧
      emdConstraintSet 1 ρ₀ ρ₁ ε = ∅ := by
  let ε : ℝ := 1 / 4; let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := 0; let z : EmdFlux 2 := 0; let s₂ : ℝ := Real.sqrt 2
  have hs₂_ne : s₂ ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs₂_sq : s₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![1 / s₂, 1 / s₂; -1 / s₂, 1 / s₂]
  let D : Matrix.FullSVD 2 (2 - 1) := ⟨U, fun _ ↦ s₂, 1⟩
  have hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [U, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs₂_ne]; linarith [hs₂_sq])
  have hD : D.IsFullSVD (backwardDiffMat 2 1) := by
    refine ⟨hU, OneMemClass.one_mem _, fun _ ↦ Real.sqrt_nonneg 2, antitone_const, ?_⟩
    rw [← Matrix.FullSVD.toThin_eval]; ext i j
    rw [Matrix.CompactSVD.eval_apply, Finset.sum_eq_single ⟨0, by decide⟩
      (fun k _ hk ↦ absurd (Fin.ext (by omega)) hk) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    fin_cases i <;> fin_cases j <;> (simp [D, U, backwardDiffMat_apply]; field_simp [hs₂_ne])
  have hR_sq : ‖emdDiv 1 z + ρ₁ - ρ₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [z, ρ₁, ρ₀,
      Fin.sum_univ_two]
  have hz_gt : ε < ‖emdDiv 1 z + ρ₁ - ρ₀‖ := by
    have := norm_nonneg (emdDiv 1 z + ρ₁ - ρ₀); dsimp [ε]; nlinarith
  have htau_ge : ∀ τ : ℝ, 0 < τ → 2 ≤ τ * ‖emdYMat D ε τ (emdDiv 1 z + ρ₁ - ρ₀)‖ := by
    intro τ hτ
    set Y := emdYMat D ε τ (emdDiv 1 z + ρ₁ - ρ₀)
    have hnum : (D.Uᵀ * (emdDiv 1 z + ρ₁ - ρ₀) * D.U) 1 1 = -1 / 2 := by
      simp [D, U, z, ρ₁, ρ₀, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs₂_ne]
      linarith [hs₂_sq]
    have hY11 : Y 1 1 = -2 / τ := by
      simp only [Y, emdYMat_apply, hnum, show emdPadSigma D 1 = 0 by simp [emdPadSigma]]
      dsimp [ε]; field_simp [hτ.ne']; ring
    have hle : 2 / τ ≤ ‖Y‖ := by
      simpa [hY11, abs_div, abs_of_pos hτ] using Matrix.norm_apply_le_frobenius_norm Y 1 1
    exact (mul_le_mul_of_nonneg_left hle hτ.le).trans_eq' (by field_simp [hτ.ne'])
  exact ⟨ε, ρ₀, ρ₁, z, D, by norm_num, hD, hz_gt, htau_ge,
    fun ⟨τ, hτ, _⟩ ↦ by linarith [htau_ge τ hτ],
    Set.eq_empty_iff_forall_notMem.2 (fun m hm ↦ by
      rw [mem_emdConstraintSet_iff] at hm; set M := emdDiv 1 m + ρ₁ - ρ₀
      have hsumM : ∑ i : Fin 2, ∑ j : Fin 2, M i j = -1 := by
        simp only [M, Matrix.sub_apply, Matrix.add_apply, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, sum_emdDiv_eq_zero]
        simp [ρ₁, ρ₀, Fin.sum_univ_two]
      have hM_sq : ‖M‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, M i j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
      simp only [Fin.sum_univ_two] at hsumM hM_sq
      have hle16 : ‖M‖ ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ (norm_nonneg M) hm 2).trans_eq (by
        norm_num)
      nlinarith [sq_nonneg (M 0 0 - M 0 1), sq_nonneg (M 0 0 - M 1 0), sq_nonneg (M 0 0 - M 1 1),
        sq_nonneg (M 0 1 - M 1 0), sq_nonneg (M 0 1 - M 1 1), sq_nonneg (M 1 0 - M 1 1)])⟩

end ErratumCounterexample

end Papers.arxiv_2407_16998
