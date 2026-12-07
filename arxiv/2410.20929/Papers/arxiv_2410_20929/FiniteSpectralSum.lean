module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.SpaceTimeFormFactors
public import Papers.arxiv_2410_20929.ThermodynamicLimit
public import Papers.arxiv_2410_20929.FredholmDeterminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite-$L$ Cauchy–Binet Spectral-Sum-to-Determinant Identity

Formalization of the finite-$L$ algebraic step in Appendix A (`main.tex:691–716`) of Sant'Ana and
Liu (`arXiv:2410.20929v4`): deriving the bordered / rank-1-shifted determinant formula directly
from the normalized spectral sum
$$
  \frac{1}{L^{2N+1}(N+1)!}
  \sum_{\boldsymbol{\mu} \in \mathbb{H}_{N+1}} \mathcal{F}(x, t)\mathcal{F}^*(0, 0)
$$
over `tgSpaceTimeFormFactor` via the bordered Cauchy determinant identity, discrete Cauchy–Binet
factorization, and bordered Gram-matrix rank-1 expansion (`tgFiniteGramMatrix`).

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open scoped BigOperators Matrix Nat

/-- Finite-$L$ Gram matrix kernel entering the Cauchy–Binet spectral-sum representation of the
Tonks–Girardeau field correlator (Appendix A, `main.tex:708–716`), using the `main.tex:692`
$-t$ exponential weight $e^{-i(t\mu^2 + x\mu)} = e^{i((-t)\mu^2 - x\mu)}$ from
$\mathcal{F}(x, t)\mathcal{F}^*(0, 0)$. -/
def tgFiniteGramMatrix (L : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ} (lam : Fin N → ℝ)
    (ξ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j l ↦
    ((4 : ℂ) / (L : ℂ) ^ 2) *
        ∑ μ ∈ M, Complex.exp (Complex.I * (((-t) * μ ^ 2 - x * μ : ℝ) : ℂ)) /
          (((μ : ℂ) - (lam j : ℂ)) * ((μ : ℂ) - (lam l : ℂ))) -
      (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
        tgDiscreteXi L M x (-t) (lam j) * tgDiscreteXi L M x (-t) (lam l)

/-- Unapplied defining equation for `tgFiniteGramMatrix`. -/
theorem tgFiniteGramMatrix_def :
    @tgFiniteGramMatrix =
      fun (L : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ} (lam : Fin N → ℝ) (ξ : ℂ) ↦
        Matrix.of fun j l ↦
          ((4 : ℂ) / (L : ℂ) ^ 2) *
              ∑ μ ∈ M, Complex.exp (Complex.I * (((-t) * μ ^ 2 - x * μ : ℝ) : ℂ)) /
                (((μ : ℂ) - (lam j : ℂ)) * ((μ : ℂ) - (lam l : ℂ))) -
            (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
              tgDiscreteXi L M x (-t) (lam j) * tgDiscreteXi L M x (-t) (lam l) := by
  funext L M x t N lam ξ; simp [tgFiniteGramMatrix]

/-- Entrywise evaluation of `tgFiniteGramMatrix`. -/
@[simp] theorem tgFiniteGramMatrix_apply (L : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ}
    (lam : Fin N → ℝ) (ξ : ℂ) (j l : Fin N) :
    tgFiniteGramMatrix L M x t lam ξ j l =
      ((4 : ℂ) / (L : ℂ) ^ 2) *
          ∑ μ ∈ M, Complex.exp (Complex.I * (((-t) * μ ^ 2 - x * μ : ℝ) : ℂ)) /
            (((μ : ℂ) - (lam j : ℂ)) * ((μ : ℂ) - (lam l : ℂ))) -
        (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
          tgDiscreteXi L M x (-t) (lam j) * tgDiscreteXi L M x (-t) (lam l) := by
  simp [tgFiniteGramMatrix]

/-- Off-diagonal ($j \ne l$) partial-fraction simplification of `tgFiniteGramMatrix` matching
the off-diagonal structure of `main.tex:711` when `lam` is injective and disjoint from `M` and
`L ≠ 0`. -/
theorem tgFiniteGramMatrix_offDiag {L : ℝ} (hL : L ≠ 0) {M : Finset ℝ} (x t : ℝ) {N : ℕ}
    {lam : Fin N → ℝ} (hlam : Function.Injective lam) (hdisj : ∀ μ ∈ M, ∀ j, μ ≠ lam j)
    (ξ : ℂ) {j l : Fin N} (hjl : j ≠ l) :
    tgFiniteGramMatrix L M x t lam ξ j l =
      (2 / ((Real.pi : ℂ) * (L : ℂ) * ((lam j : ℂ) - (lam l : ℂ)))) *
          (tgDiscreteXi L M x (-t) (lam j) - tgDiscreteXi L M x (-t) (lam l)) -
        (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
          tgDiscreteXi L M x (-t) (lam j) * tgDiscreteXi L M x (-t) (lam l) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff : (lam j : ℂ) - (lam l : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (mt Complex.ofReal_inj.mp (hlam.ne hjl))
  rw [tgFiniteGramMatrix_apply, tgDiscreteXi_apply, tgDiscreteXi_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  have hsum : (∑ μ ∈ M,
      Complex.exp (Complex.I * (((-t) * μ ^ 2 - x * μ : ℝ) : ℂ)) /
        (((μ : ℂ) - (lam j : ℂ)) * ((μ : ℂ) - (lam l : ℂ)))) =
      (1 / ((lam j : ℂ) - (lam l : ℂ))) *
        ∑ μ ∈ M,
          (Complex.exp (Complex.I * (((-t) * μ ^ 2 - x * μ : ℝ) : ℂ)) /
              ((μ : ℂ) - (lam j : ℂ)) -
            Complex.exp (Complex.I * (((-t) * μ ^ 2 - x * μ : ℝ) : ℂ)) /
              ((μ : ℂ) - (lam l : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hj0 : (μ : ℂ) - (lam j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (mt Complex.ofReal_inj.mp (hdisj μ hμ j))
    have hl0 : (μ : ℂ) - (lam l : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (mt Complex.ofReal_inj.mp (hdisj μ hμ l))
    field_simp [hdiff, hj0, hl0]; ring
  rw [hsum]; field_simp [hLc, hpi, hdiff]; ring

private lemma deriv_det_sub_rankOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    M.det + deriv (fun ξ : ℂ ↦ (M - ξ • Matrix.of fun i j ↦ u i * v j).det) 0 =
      (M - Matrix.of fun i j ↦ u i * v j).det := by
  have h := add_deriv_det_one_add_sub_rankOne (M - 1) u v 1
  dsimp only at h
  simp only [add_sub_cancel, sub_self, mul_zero, zero_add, zero_smul, sub_zero, one_mul] at h
  exact h

private lemma bordered_det_eq_add_deriv_det {N : ℕ} (A : Fin (N + 1) → Fin N → ℂ) :
    (Matrix.of fun j : Fin (N + 1) ↦ Fin.snoc (A j) 1).det =
      (rankOneRowShiftMatrix A 0).det +
        deriv (fun ξ : ℂ ↦ (rankOneRowShiftMatrix A ξ).det) 0 := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun j ↦ Fin.snoc (A j) 1
  have hrow : ∀ s : Finset (Fin (N + 1)), s ⊆ Finset.univ.erase (Fin.last N) →
      (Matrix.of fun j l ↦ if j ∈ s then B j l - B (Fin.last N) l else B j l).det = B.det := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [B]
    | @insert a s has ih =>
      intro hs
      have ha_mem := hs (Finset.mem_insert_self a s)
      have ha_ne : a ≠ Fin.last N := (Finset.mem_erase.mp ha_mem).1
      have hlast : Fin.last N ∉ s := fun h ↦
        (Finset.mem_erase.mp (hs (Finset.mem_insert_of_mem h))).1 rfl
      let M₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
        Matrix.of fun j l ↦ if j ∈ s then B j l - B (Fin.last N) l else B j l
      have hM_eq : (Matrix.of fun j l ↦
            if j ∈ insert a s then B j l - B (Fin.last N) l else B j l) =
          M₀.updateRow a (M₀ a + (-1 : ℂ) • M₀ (Fin.last N)) := by
        ext j l
        by_cases hj : j = a
        · subst hj
          simp [M₀, has, hlast, sub_eq_add_neg]
        · simp [M₀, hj]
      rw [hM_eq, Matrix.det_updateRow_add_smul_self M₀ ha_ne (-1)]
      exact ih (Finset.Subset.trans (Finset.subset_insert a s) hs)
  have hsub := hrow (Finset.univ.erase (Fin.last N)) Finset.Subset.rfl
  let M_fin : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun j l ↦
      if j ∈ Finset.univ.erase (Fin.last N) then B j l - B (Fin.last N) l else B j l
  have hcol : M_fin.det =
      (Matrix.of fun j l : Fin N ↦ A j.castSucc l - A (Fin.last N) l).det := by
    rw [Matrix.det_succ_column M_fin (Fin.last N), Finset.sum_eq_single (Fin.last N)]
    · have hminor : M_fin.submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
          Matrix.of fun j l : Fin N ↦ A j.castSucc l - A (Fin.last N) l := by
        ext j l
        have hne : j.castSucc ≠ Fin.last N := Fin.castSucc_ne_last j
        simp [M_fin, B, Fin.succAbove_last, hne]
      have hpow : (-1 : ℂ) ^ ((Fin.last N : ℕ) + (Fin.last N : ℕ)) = 1 := by
        simp [← two_mul, pow_mul]
      rw [hminor, hpow]
      simp [M_fin, B]
    · intro i _ hi
      have h0 : M_fin i (Fin.last N) = 0 := by simp [M_fin, B, hi]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (rankOneRowShiftMatrix A 0).det +
      deriv (fun ξ : ℂ ↦ (rankOneRowShiftMatrix A ξ).det) 0 =
      (Matrix.of fun j l : Fin N ↦ A j.castSucc l - A (Fin.last N) l).det := by
    let M₀ : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j l : Fin N ↦ A j.castSucc l
    let u₀ : Fin N → ℂ := fun _ ↦ 1
    let v₀ : Fin N → ℂ := fun l ↦ A (Fin.last N) l
    have hmat : ∀ ξ : ℂ, rankOneRowShiftMatrix A ξ =
        M₀ - ξ • Matrix.of fun j l : Fin N ↦ u₀ j * v₀ l := fun ξ ↦ by
      ext j l; simp [M₀, u₀, v₀]
    rw [hmat 0, show (fun ξ : ℂ ↦ (rankOneRowShiftMatrix A ξ).det) =
        fun ξ : ℂ ↦ (M₀ - ξ • Matrix.of fun j l : Fin N ↦ u₀ j * v₀ l).det from
      funext fun ξ ↦ congrArg Matrix.det (hmat ξ)]
    rw [zero_smul, sub_zero]
    have hadd := deriv_det_sub_rankOne M₀ u₀ v₀
    have hM_sub : M₀ - Matrix.of (fun j l : Fin N ↦ u₀ j * v₀ l) =
        Matrix.of fun j l : Fin N ↦ A j.castSucc l - A (Fin.last N) l := by
      ext j l; simp [M₀, u₀, v₀]
    rw [hM_sub] at hadd
    exact hadd
  exact hsub.symm.trans (hcol.trans hrhs.symm)

private lemma det_borderedGram_eq_add_deriv_det {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) (u : ℂ) :
    (Matrix.of fun a b : Fin (N + 1) ↦
        Fin.lastCases (Fin.lastCases u v)
          (fun j ↦ Fin.lastCases (v j) (fun l ↦ C j l)) a b).det =
      u * C.det +
        deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0 := by
  let G (x₀ : ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun a b ↦
      Fin.lastCases (Fin.lastCases x₀ v) (fun j ↦ Fin.lastCases (v j) (fun l ↦ C j l)) a b
  have hpow : (-1 : ℂ) ^ ((Fin.last N : ℕ) + (Fin.last N : ℕ)) = 1 := by
    simp [← two_mul, pow_mul]
  have hminor : ∀ x₀ : ℂ,
      (G x₀).submatrix (Fin.last N).succAbove (Fin.last N).succAbove = C := fun x₀ ↦ by
    ext j l; simp [G, Fin.succAbove_last]
  have herase_eq : ∀ x₀ : ℂ,
      (∑ i ∈ Finset.univ.erase (Fin.last N),
        (-1 : ℂ) ^ ((i : ℕ) + (Fin.last N : ℕ)) * G x₀ i (Fin.last N) *
          ((G x₀).submatrix i.succAbove (Fin.last N).succAbove).det) =
      ∑ i ∈ Finset.univ.erase (Fin.last N),
        (-1 : ℂ) ^ ((i : ℕ) + (Fin.last N : ℕ)) * G 0 i (Fin.last N) *
          ((G 0).submatrix i.succAbove (Fin.last N).succAbove).det := fun x₀ ↦ by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : i ≠ Fin.last N := (Finset.mem_erase.mp hi).1
    obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
    have hentry : G x₀ i₀.castSucc (Fin.last N) = G 0 i₀.castSucc (Fin.last N) := by
      simp [G]
    have hsubm : (G x₀).submatrix i₀.castSucc.succAbove (Fin.last N).succAbove =
        (G 0).submatrix i₀.castSucc.succAbove (Fin.last N).succAbove := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) (i₀.castSucc.succAbove a) <;> simp [G]
    rw [hentry, hsubm]
  have hsplit : ∀ x₀ : ℂ, (G x₀).det = x₀ * C.det + (G 0).det := fun x₀ ↦ by
    rw [Matrix.det_succ_column (G x₀) (Fin.last N), Matrix.det_succ_column (G 0) (Fin.last N),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last N)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last N))]
    have hdiag0 : G 0 (Fin.last N) (Fin.last N) = 0 := by simp [G]
    have hdiagx : G x₀ (Fin.last N) (Fin.last N) = x₀ := by simp [G]
    rw [hminor x₀, hpow, hdiagx, hdiag0, mul_zero, zero_mul, zero_add, herase_eq x₀]
    ring
  have hG1 : (G 1).det = (C - Matrix.of fun j l ↦ v j * v l).det := by
    let vExt : Fin (N + 1) → ℂ := Fin.snoc v 0
    have hrow : ∀ s : Finset (Fin (N + 1)), s ⊆ Finset.univ.erase (Fin.last N) →
        (Matrix.of fun a b ↦
          if a ∈ s then G 1 a b - vExt a * G 1 (Fin.last N) b else G 1 a b).det =
        (G 1).det := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [G]
      | @insert a s has ih =>
        intro hs
        have ha_mem := hs (Finset.mem_insert_self a s)
        have ha_ne : a ≠ Fin.last N := (Finset.mem_erase.mp ha_mem).1
        have hlast : Fin.last N ∉ s := fun h ↦
          (Finset.mem_erase.mp (hs (Finset.mem_insert_of_mem h))).1 rfl
        let M₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
          Matrix.of fun x y ↦
            if x ∈ s then G 1 x y - vExt x * G 1 (Fin.last N) y else G 1 x y
        have hM_eq : (Matrix.of fun x y ↦
              if x ∈ insert a s then G 1 x y - vExt x * G 1 (Fin.last N) y else G 1 x y) =
            M₀.updateRow a (M₀ a + (-vExt a) • M₀ (Fin.last N)) := by
          ext x y
          by_cases hx : x = a
          · subst hx
            simp [M₀, has, hlast, sub_eq_add_neg]
          · simp [M₀, hx]
        rw [hM_eq, Matrix.det_updateRow_add_smul_self M₀ ha_ne (-vExt a)]
        exact ih (Finset.Subset.trans (Finset.subset_insert a s) hs)
    have hsub := hrow (Finset.univ.erase (Fin.last N)) Finset.Subset.rfl
    let M_fin : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun x y ↦
        if x ∈ Finset.univ.erase (Fin.last N) then
          G 1 x y - vExt x * G 1 (Fin.last N) y
        else G 1 x y
    have hcol : M_fin.det = (C - Matrix.of fun j l ↦ v j * v l).det := by
      rw [Matrix.det_succ_column M_fin (Fin.last N), Finset.sum_eq_single (Fin.last N)]
      · have hminor_fin : M_fin.submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
            C - Matrix.of fun j l ↦ v j * v l := by
          ext j l
          have hne : j.castSucc ≠ Fin.last N := Fin.castSucc_ne_last j
          simp [M_fin, G, vExt, Fin.succAbove_last, hne, Fin.snoc_castSucc]
        rw [hminor_fin, hpow]
        simp [M_fin, G]
      · intro i _ hi
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        have h0 : M_fin j.castSucc (Fin.last N) = 0 := by
          simp [M_fin, G, vExt, hi, Fin.snoc_castSucc]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsub.symm.trans hcol
  have hG0 : (G 0).det = (C - Matrix.of fun j l ↦ v j * v l).det - C.det := by
    have h1 := hsplit 1
    rw [one_mul, hG1] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hderiv : C.det + deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0 =
      (C - Matrix.of fun j l ↦ v j * v l).det :=
    deriv_det_sub_rankOne C v v
  have hG0_deriv : (G 0).det =
      deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0 := by
    rw [hG0]; exact (eq_sub_of_add_eq' hderiv).symm
  change (G u).det = _
  rw [hsplit u, hG0_deriv]

private lemma cauchy_binet_bordered_sum {N : ℕ} (M : Finset ℝ) (w : ℝ → ℂ)
    (col : ℝ → Fin (N + 1) → ℂ) :
    (∑ μ : Fin (N + 1) → M,
        (∏ j : Fin (N + 1), w (μ j).1) *
          (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j).1 a).det ^ 2) =
      ((N + 1)! : ℂ) *
        (Matrix.of fun a b : Fin (N + 1) ↦ ∑ m ∈ M, w m * col m a * col m b).det := by
  let G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun a b ↦ ∑ m ∈ M, w m * col m a * col m b
  have hdet_sq : ∀ μ : Fin (N + 1) → M,
      (∏ j : Fin (N + 1), w (μ j).1) *
        (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j).1 a).det ^ 2 =
      ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin (N + 1), (w (μ j).1 * col (μ j).1 (σ j) * col (μ j).1 (τ j)) := fun μ ↦ by
    rw [← Matrix.det_transpose (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j).1 a), sq,
      Matrix.det_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    have hmul : (∏ j : Fin (N + 1), w (μ j).1) *
          ((∏ j : Fin (N + 1), col (μ j).1 (σ j)) * ∏ j : Fin (N + 1), col (μ j).1 (τ j)) =
        ∏ j : Fin (N + 1), (w (μ j).1 * col (μ j).1 (σ j) * col (μ j).1 (τ j)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    calc (∏ j : Fin (N + 1), w (μ j).1) *
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, col (μ j).1 (σ j)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j, col (μ j).1 (τ j)))
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ((∏ j : Fin (N + 1), w (μ j).1) *
              ((∏ j : Fin (N + 1), col (μ j).1 (σ j)) *
                ∏ j : Fin (N + 1), col (μ j).1 (τ j))) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hdet_sq]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (N + 1) → M)))]
  have hprod_sum : ∀ σ τ : Equiv.Perm (Fin (N + 1)),
      (∑ μ : Fin (N + 1) → M,
        ∏ j : Fin (N + 1), (w (μ j).1 * col (μ j).1 (σ j) * col (μ j).1 (τ j))) =
      ∏ j : Fin (N + 1), G (σ j) (τ j) := fun σ τ ↦ by
    rw [← Fintype.prod_sum fun j (m : M) ↦ w m.1 * col m.1 (σ j) * col m.1 (τ j)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Finset.sum_coe_sort M fun m ↦ w m * col m (σ j) * col m (τ j)
  calc (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        ∑ μ : Fin (N + 1) → M,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin (N + 1), (w (μ j).1 * col (μ j).1 (σ j) * col (μ j).1 (τ j)))
      = ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin (N + 1), G (σ j) (τ j) := by
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [← Finset.mul_sum, hprod_sum σ τ]
    _ = ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ ρ : Equiv.Perm (Fin (N + 1)),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin (N + 1), G i (ρ i) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          refine (Equiv.sum_comp (Equiv.mulRight σ) fun τ ↦
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ j : Fin (N + 1), G (σ j) (τ j)).symm.trans ?_
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hprod : (∏ j : Fin (N + 1), G (σ j) (ρ (σ j))) =
              ∏ i : Fin (N + 1), G i (ρ i) :=
            Equiv.prod_comp σ fun i ↦ G i (ρ i)
          simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, map_mul,
            Units.val_mul, Int.cast_mul, hprod]
          calc ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
                ∏ i : Fin (N + 1), G i (ρ i)
              = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
                  (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin (N + 1), G i (ρ i)) := by ring
            _ = ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin (N + 1), G i (ρ i) := by
                rw [hsign_sq, one_mul]
    _ = ((N + 1)! : ℂ) * G.det := by
          have hdet : G.det =
              ∑ ρ : Equiv.Perm (Fin (N + 1)),
                ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin (N + 1), G i (ρ i) := by
            rw [← Matrix.det_transpose, Matrix.det_apply]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
          rw [← hdet, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]

/-- Exact finite-$L$ Cauchy–Binet derivation of the normalized Tonks–Girardeau spectral sum
over all rapidity tuples `μ : Fin (N + 1) → M` directly from
`tgSpaceTimeFormFactor x t eta μ lam * star (tgSpaceTimeFormFactor 0 0 eta μ lam)`
(Appendix A, `main.tex:691–716`), relating it to `tgDiscreteUpsilon`, `tgDiscreteXi`, and
`tgFiniteGramMatrix` with the true second-order diagonal sum. -/
theorem tgSpaceTimeFormFactor_mul_star_zero_sum {L : ℝ} (hL : L ≠ 0) (eta x t : ℝ)
    (M : Finset ℝ) {N : ℕ} (lam : Fin N → ℝ) :
    ((L : ℂ) ^ (2 * N + 1) * ((N + 1)! : ℂ))⁻¹ *
        ∑ μ : Fin (N + 1) → M,
          tgSpaceTimeFormFactor x t eta (fun j ↦ (μ j).1) lam *
            star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ j).1) lam) =
      Complex.exp (Complex.I * (t : ℂ) * ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (eta : ℂ)) +
          Complex.I * (x : ℂ) * (∑ j : Fin N, (lam j : ℂ))) *
        ((1 / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x (-t) *
            (tgFiniteGramMatrix L M x t lam 0).det +
          deriv (fun ξ : ℂ ↦ (tgFiniteGramMatrix L M x t lam ξ).det) 0) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : ((N + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1))
  let w : ℝ → ℂ := fun m ↦ Complex.exp (Complex.I * (((-t) * m ^ 2 - x * m : ℝ) : ℂ))
  let col : ℝ → Fin (N + 1) → ℂ := fun m a ↦
    Fin.snoc (α := fun _ ↦ ℂ) (fun l : Fin N ↦ (((m - lam l : ℝ)⁻¹ : ℝ) : ℂ)) 1 a
  let P : ℂ := Complex.exp (Complex.I * (t : ℂ) * ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (eta : ℂ)) +
      Complex.I * (x : ℂ) * (∑ j : Fin N, (lam j : ℂ)))
  have hterm : ∀ μ : Fin (N + 1) → ℝ,
      tgSpaceTimeFormFactor x t eta μ lam * star (tgSpaceTimeFormFactor 0 0 eta μ lam) =
        (4 : ℂ) ^ N * P * (∏ j : Fin (N + 1), w (μ j)) *
          (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j) a).det ^ 2 := fun μ ↦ by
    rw [tgSpaceTimeFormFactor_mul_star_zero]
    let A_r : Fin (N + 1) → Fin N → ℝ := fun j l ↦ (μ j - lam l)⁻¹
    let A_c : Fin (N + 1) → Fin N → ℂ := Matrix.of fun j l ↦ ((μ j : ℂ) - (lam l : ℂ))⁻¹
    let B_r : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.of fun j ↦ Fin.snoc (A_r j) 1
    let B_c : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun j ↦ Fin.snoc (A_c j) 1
    have hBc_eq : B_c = B_r.map Complex.ofRealHom := by
      ext j a
      refine Fin.lastCases ?_ (fun l ↦ ?_) a
      · simp [B_c, B_r]
      · simp [B_c, B_r, A_c, A_r]
    have hD_eq :
        (cauchyShiftMatrix (fun j ↦ (μ j : ℂ)) (fun l ↦ (lam l : ℂ)) 0).det +
          deriv (fun ξ : ℂ ↦
            (cauchyShiftMatrix (fun j ↦ (μ j : ℂ)) (fun l ↦ (lam l : ℂ)) ξ).det) 0 =
        B_c.det := by
      symm
      simpa only [cauchyShiftMatrix_def] using bordered_det_eq_add_deriv_det A_c
    have hnorm_sq :
        ((‖(cauchyShiftMatrix (fun j ↦ (μ j : ℂ)) (fun l ↦ (lam l : ℂ)) 0).det +
            deriv (fun ξ : ℂ ↦
              (cauchyShiftMatrix (fun j ↦ (μ j : ℂ)) (fun l ↦ (lam l : ℂ)) ξ).det) 0‖ ^ 2 :
                ℝ) : ℂ) =
          (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j) a).det ^ 2 := by
      have hBc_col : B_c = Matrix.of fun j a : Fin (N + 1) ↦ col (μ j) a := by
        ext j a
        refine Fin.lastCases ?_ (fun l ↦ ?_) a <;> simp [B_c, col, A_c]
      have hBc_det : B_c.det = (B_r.det : ℂ) := by
        rw [hBc_eq]
        exact (RingHom.map_det Complex.ofRealHom B_r).symm
      rw [hD_eq, hBc_det, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      rw [← hBc_det, hBc_col]
    have hexp :
        Complex.exp (Complex.I * (t : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (μ j : ℂ) ^ 2) -
              (eta : ℂ))) *
          Complex.exp (Complex.I * (x : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (μ j : ℂ)))) =
        P * ∏ j : Fin (N + 1), w (μ j) := by
      have hw_prod : (∏ j : Fin (N + 1), w (μ j)) =
          Complex.exp (∑ j : Fin (N + 1),
            Complex.I * (((-t) * (μ j) ^ 2 - x * (μ j) : ℝ) : ℂ)) :=
        (Complex.exp_sum _ _).symm
      rw [hw_prod, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hnorm_sq]
    calc (4 : ℂ) ^ N *
          Complex.exp (Complex.I * (t : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (μ j : ℂ) ^ 2) -
              (eta : ℂ))) *
          Complex.exp (Complex.I * (x : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (μ j : ℂ)))) *
          (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j) a).det ^ 2
        = (4 : ℂ) ^ N *
            (Complex.exp (Complex.I * (t : ℂ) *
                ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (μ j : ℂ) ^ 2) -
                  (eta : ℂ))) *
              Complex.exp (Complex.I * (x : ℂ) *
                ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (μ j : ℂ))))) *
            (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j) a).det ^ 2 := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hterm]
  have hpull : (∑ μ : Fin (N + 1) → M,
      (4 : ℂ) ^ N * P * (∏ j : Fin (N + 1), w (μ j).1) *
        (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j).1 a).det ^ 2) =
      ((4 : ℂ) ^ N * P) * ∑ μ : Fin (N + 1) → M,
        (∏ j : Fin (N + 1), w (μ j).1) *
          (Matrix.of fun j a : Fin (N + 1) ↦ col (μ j).1 a).det ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hpull, cauchy_binet_bordered_sum M w col]
  let C : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j l ↦
    ∑ m ∈ M, w m / (((m : ℂ) - (lam j : ℂ)) * ((m : ℂ) - (lam l : ℂ)))
  let v : Fin N → ℂ := fun j ↦ ∑ m ∈ M, w m / ((m : ℂ) - (lam j : ℂ))
  let u : ℂ := ∑ m ∈ M, w m
  have hG_eq :
      (Matrix.of fun a b : Fin (N + 1) ↦ ∑ m ∈ M, w m * col m a * col m b) =
        Matrix.of fun a b : Fin (N + 1) ↦
          Fin.lastCases (Fin.lastCases u v)
            (fun j ↦ Fin.lastCases (v j) (fun l ↦ C j l)) a b := by
    ext a b
    refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
    · simp [u, col]
    · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, v, col,
        Fin.snoc_last, Fin.snoc_castSucc, mul_one, Complex.ofReal_inv, Complex.ofReal_sub,
        div_eq_mul_inv]
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, v, col,
        Fin.snoc_castSucc, Fin.snoc_last, mul_one, Complex.ofReal_inv, Complex.ofReal_sub,
        div_eq_mul_inv]
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, C, col, Fin.snoc_castSucc,
        Complex.ofReal_inv, Complex.ofReal_sub, div_eq_mul_inv, mul_inv]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hG_eq, det_borderedGram_eq_add_deriv_det C v u]
  let c : ℂ := (4 : ℂ) / (L : ℂ) ^ 2
  let d : ℂ := (L : ℂ)⁻¹
  have hC_L : tgFiniteGramMatrix L M x t lam 0 = c • C := by
    ext j l
    simp only [tgFiniteGramMatrix_apply, zero_div, zero_mul, sub_zero, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, C, w, c]
  have hC_L_det : (tgFiniteGramMatrix L M x t lam 0).det = c ^ N * C.det := by
    rw [hC_L, Matrix.det_smul, Fintype.card_fin]
  have hv_xi : ∀ j : Fin N,
      v j = ((L : ℂ) / (2 * (Real.pi : ℂ))) * tgDiscreteXi L M x (-t) (lam j) := fun j ↦ by
    rw [tgDiscreteXi_apply]
    dsimp only [v, w]
    field_simp [hLc, hpi]
  have hu_ups : u = ((L : ℂ) / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x (-t) := by
    rw [tgDiscreteUpsilon_apply]
    dsimp only [u, w]
    field_simp [hLc, hpi]
  have h1_mat : tgFiniteGramMatrix L M x t lam 1 =
      c • (C - d • Matrix.of fun j l ↦ v j * v l) := by
    ext j l
    simp only [tgFiniteGramMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Matrix.of_apply, C, w, c, d, hv_xi j, hv_xi l]
    field_simp [hLc, hpi]
    ring
  have hderiv_L : deriv (fun ξ : ℂ ↦ (tgFiniteGramMatrix L M x t lam ξ).det) 0 =
      (tgFiniteGramMatrix L M x t lam 1).det - (tgFiniteGramMatrix L M x t lam 0).det := by
    let v₁ : Fin N → ℂ := fun j ↦
      ((1 : ℂ) / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) * tgDiscreteXi L M x (-t) (lam j)
    let v₂ : Fin N → ℂ := fun l ↦ tgDiscreteXi L M x (-t) (lam l)
    have hmat : ∀ ξ : ℂ, tgFiniteGramMatrix L M x t lam ξ =
        tgFiniteGramMatrix L M x t lam 0 - ξ • Matrix.of fun j l ↦ v₁ j * v₂ l :=
      fun ξ ↦ by
        ext j l
        simp only [tgFiniteGramMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, zero_div, zero_mul, sub_zero, v₁, v₂]
        ring
    have hadd := deriv_det_sub_rankOne (tgFiniteGramMatrix L M x t lam 0) v₁ v₂
    have h1_eq : tgFiniteGramMatrix L M x t lam 0 - Matrix.of (fun j l ↦ v₁ j * v₂ l) =
        tgFiniteGramMatrix L M x t lam 1 := by
      simpa only [one_smul] using (hmat 1).symm
    rw [h1_eq] at hadd
    rw [show (fun ξ : ℂ ↦ (tgFiniteGramMatrix L M x t lam ξ).det) =
        fun ξ : ℂ ↦ (tgFiniteGramMatrix L M x t lam 0 - ξ • Matrix.of fun j l ↦ v₁ j * v₂ l).det
      from funext fun ξ ↦ congrArg Matrix.det (hmat ξ)]
    exact eq_sub_of_add_eq' hadd
  have hderiv_C :
      c ^ N * d * deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0 =
        deriv (fun ξ : ℂ ↦ (tgFiniteGramMatrix L M x t lam ξ).det) 0 := by
    have hadd_C : C.det + deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0 =
        (C - Matrix.of fun j l ↦ v j * v l).det :=
      deriv_det_sub_rankOne C v v
    have hC_d : (C - d • Matrix.of fun j l ↦ v j * v l).det =
        (1 - d) * C.det + d * (C - Matrix.of fun j l ↦ v j * v l).det :=
      det_sub_smul_rankOne C v v d
    rw [hderiv_L, h1_mat, hC_L_det, Matrix.det_smul, Fintype.card_fin, hC_d, ← hadd_C]
    ring
  have hterm1 : (1 / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x (-t) *
      (tgFiniteGramMatrix L M x t lam 0).det = c ^ N * d * (u * C.det) := by
    rw [hu_ups, hC_L_det]
    dsimp only [d]
    field_simp [hLc, hpi]
  have hscale : ((L : ℂ) ^ (2 * N + 1) * ((N + 1)! : ℂ))⁻¹ *
      ((4 : ℂ) ^ N * P * ((N + 1)! : ℂ)) = P * (c ^ N * d) := by
    dsimp only [c, d]
    have hL2N : (L : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ hLc
    have hpowL : ((L : ℂ) ^ 2) ^ N = (L : ℂ) ^ (2 * N) := by rw [← pow_mul, mul_comm 2 N]
    rw [div_pow, hpowL, pow_add, pow_one]
    field_simp [hLc, hL2N, hfac]
  calc ((L : ℂ) ^ (2 * N + 1) * ((N + 1)! : ℂ))⁻¹ *
        ((4 : ℂ) ^ N * P *
          (((N + 1)! : ℂ) *
            (u * C.det + deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0)))
      = (((L : ℂ) ^ (2 * N + 1) * ((N + 1)! : ℂ))⁻¹ * ((4 : ℂ) ^ N * P * ((N + 1)! : ℂ))) *
          (u * C.det + deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0) := by
        ring
    _ = P * (c ^ N * d * (u * C.det) +
          c ^ N * d * deriv (fun ξ : ℂ ↦ (C - ξ • Matrix.of fun j l ↦ v j * v l).det) 0) := by
        rw [hscale]; ring
    _ = _ := by rw [hterm1, hderiv_C]

/-- Equivalent injective-tuple ($\mathbb{H}_{N+1}$) version of
`tgSpaceTimeFormFactor_mul_star_zero_sum`: non-injective rapidities contribute `0` because
two rows of the bordered Cauchy matrix coincide, so summing over injective tuples
`{μ : Fin (N + 1) → M // Function.Injective μ}` gives the exact same finite-$L$ determinant
formula (Appendix A, `main.tex:691–716`). -/
theorem tgSpaceTimeFormFactor_mul_star_zero_sum_injective {L : ℝ} (hL : L ≠ 0) (eta x t : ℝ)
    (M : Finset ℝ) {N : ℕ} (lam : Fin N → ℝ) :
    ((L : ℂ) ^ (2 * N + 1) * ((N + 1)! : ℂ))⁻¹ *
        ∑ μ : {μ : Fin (N + 1) → M // Function.Injective μ},
          tgSpaceTimeFormFactor x t eta (fun j ↦ (μ.1 j).1) lam *
            star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ.1 j).1) lam) =
      Complex.exp (Complex.I * (t : ℂ) * ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (eta : ℂ)) +
          Complex.I * (x : ℂ) * (∑ j : Fin N, (lam j : ℂ))) *
        ((1 / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x (-t) *
            (tgFiniteGramMatrix L M x t lam 0).det +
          deriv (fun ξ : ℂ ↦ (tgFiniteGramMatrix L M x t lam ξ).det) 0) := by
  have hzero : ∀ μ : Fin (N + 1) → M, ¬ Function.Injective μ →
      tgSpaceTimeFormFactor x t eta (fun j ↦ (μ j).1) lam *
        star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ j).1) lam) = 0 := by
    intro μ hni
    simp only [Function.Injective, not_forall] at hni
    rcases hni with ⟨j₁, j₂, heq, hne⟩
    let A : Fin (N + 1) → Fin N → ℂ := Matrix.of fun j l ↦ ((μ j).1 - (lam l : ℂ))⁻¹
    let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun j ↦ Fin.snoc (A j) 1
    have hrow : B j₁ = B j₂ := by
      ext a
      refine Fin.lastCases ?_ (fun l ↦ ?_) a
      · simp [B]
      · simp [B, A, heq]
    have hB0 : B.det = 0 := Matrix.det_zero_of_row_eq hne hrow
    have hD0 :
        (cauchyShiftMatrix (fun j ↦ ((μ j).1 : ℂ)) (fun l ↦ (lam l : ℂ)) 0).det +
          deriv (fun ξ : ℂ ↦
            (cauchyShiftMatrix (fun j ↦ ((μ j).1 : ℂ)) (fun l ↦ (lam l : ℂ)) ξ).det) 0 = 0 := by
      simpa only [cauchyShiftMatrix_def] using (bordered_det_eq_add_deriv_det A).symm.trans hB0
    rw [tgSpaceTimeFormFactor_mul_star_zero, hD0, norm_zero, sq, mul_zero, Complex.ofReal_zero,
      mul_zero]
  have hsum : (∑ μ : Fin (N + 1) → M,
      tgSpaceTimeFormFactor x t eta (fun j ↦ (μ j).1) lam *
        star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ j).1) lam)) =
      ∑ μ : {μ : Fin (N + 1) → M // Function.Injective μ},
        tgSpaceTimeFormFactor x t eta (fun j ↦ (μ.1 j).1) lam *
          star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ.1 j).1) lam) := by
    rw [← Fintype.sum_subtype_add_sum_subtype
      Function.Injective
      (fun μ : Fin (N + 1) → M ↦
        tgSpaceTimeFormFactor x t eta (fun j ↦ (μ j).1) lam *
          star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ j).1) lam))]
    have h0 : (∑ μ : {μ : Fin (N + 1) → M // ¬ Function.Injective μ},
        tgSpaceTimeFormFactor x t eta (fun j ↦ (μ.1 j).1) lam *
          star (tgSpaceTimeFormFactor 0 0 eta (fun j ↦ (μ.1 j).1) lam)) = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ hzero μ.1 μ.2
    rw [h0, add_zero]
  rw [← hsum]
  exact tgSpaceTimeFormFactor_mul_star_zero_sum hL eta x t M lam

end Papers.arxiv_2410_20929

end
