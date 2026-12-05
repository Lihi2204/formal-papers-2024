module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian L Burrows, "Solutions of
   time-dependent Schrodinger equations for model non-Hermitian quantum mechanical systems",
   arXiv:2412.07457 (v1), https://arxiv.org/abs/2412.07457. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConjugateSymmetricSpectrum
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2412_07457.DirichletBasis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FinCases

/-!
# PT Symmetry, Asymptotic Spectral Reality, and Phase Transition for the Confined Model

Formalizes Section 3 (lines 203--286) of Burrows (`arXiv:2412.07457v1`) for the confined
PT-symmetric operator `H = -d²/dx² + i μ x` on `(-T/2, T/2)` and its `2N × 2N` Dirichlet
Galerkin truncation `galerkinMatrix T μ N` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. PT reflection `ptReflection` and invariance `H (PT ψ) = PT (H ψ)` for `schrodinger1DOp`,
   mode parity eigenvalues explaining `galerkinParityMatrix N`, and conjugate eigenvalue pairing.
2. Pseudo-Hermiticity of `galerkinMatrix T μ N` with respect to `galerkinParityMatrix N`,
   star-self-conjugate characteristic polynomial, conjugate pairing of roots/eigenvalues, and
   real diagonal entries.
3. Sharp off-diagonal row-sum bound `offDiagRowSum j ≤ |μ| * T / 2` via the Basel series
   `hasSum_zeta_two` (`∑ (2k+1)^{-2} = π² / 8`), together with the paper's `O(n T)` bound.
4. Diagonal separation, isolated-disc asymptotic spectral reality (`galerkinMatrix_diag_gap_ge`,
   `exists_threshold_galerkinMatrix_tail_real`), and full diagonalizable real spectrum for
   `|μ| * T ^ 3 < 3 * Real.pi ^ 2`.
5. Exact `N = 1` (`2 × 2`) characteristic polynomial, real-to-complex phase transition dichotomy,
   critical exceptional point `32 * |μ| * T ^ 3 = 27 * Real.pi ^ 4`, and concrete witnesses for
   `T = 12, μ = 1` (complex pair) and `T = 2, μ = 1` (two distinct real eigenvalues).
-/

public section

namespace Papers.arxiv_2412_07457

noncomputable section

open Polynomial
open scoped Matrix Real

/-! ### 1. PT Symmetry of `H = -d²/dx² + i μ x` and Dirichlet Mode Parity -/

/-- Parity-time reflection `(PT ψ)(x) = star (ψ (-x))` acting on wavefunctions `ℝ → ℂ`. -/
def ptReflection (ψ : ℝ → ℂ) (x : ℝ) : ℂ := star (ψ (-x))

theorem ptReflection_def (ψ : ℝ → ℂ) : ptReflection ψ = fun x ↦ star (ψ (-x)) := by
  ext x; rw [ptReflection]

@[simp]
theorem ptReflection_apply (ψ : ℝ → ℂ) (x : ℝ) : ptReflection ψ x = star (ψ (-x)) := by
  rw [ptReflection]

@[simp]
theorem ptReflection_involutive : Function.Involutive ptReflection := by
  intro ψ; ext x; simp [ptReflection_apply]

theorem ptReflection_hasDirichletBoundary_iff (T : ℝ) (ψ : ℝ → ℂ) :
    HasDirichletBoundary T (ptReflection ψ) ↔ HasDirichletBoundary T ψ := by
  simp only [hasDirichletBoundary_iff, ptReflection_apply, neg_div, neg_neg, star_eq_zero]
  exact and_comm

/-- Confined 1D non-Hermitian Schrödinger operator `(H ψ)(x) = -ψ''(x) + i μ x ψ(x)`. -/
def schrodinger1DOp (μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv ψ) x + Complex.I * (μ : ℂ) * (x : ℂ) * ψ x

theorem schrodinger1DOp_def (μ : ℝ) (ψ : ℝ → ℂ) :
    schrodinger1DOp μ ψ =
      fun x ↦ -deriv (deriv ψ) x + Complex.I * (μ : ℂ) * (x : ℂ) * ψ x := by
  ext x; rw [schrodinger1DOp]

@[simp]
theorem schrodinger1DOp_apply (μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    schrodinger1DOp μ ψ x = -deriv (deriv ψ) x + Complex.I * (μ : ℂ) * (x : ℂ) * ψ x := by
  rw [schrodinger1DOp]

private lemma hasDerivAt_ptReflection {ψ : ℝ → ℂ} {ψ' : ℂ} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' (-x)) :
    HasDerivAt (ptReflection ψ) (-star ψ') x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
  have hcomp : HasDerivAt (fun y : ℝ ↦ ψ (-y)) (-ψ') x :=
    (HasDerivAt.scomp x hψ hneg).congr_deriv (by simp)
  have hstar : HasDerivAt (fun y : ℝ ↦ star (ψ (-y))) (star (-ψ')) x := hcomp.star
  rw [← ptReflection_def] at hstar
  simpa [star_neg] using hstar

private lemma deriv_ptReflection_eq {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ) :
    deriv (ptReflection ψ) x = -star (deriv ψ (-x)) :=
  (hasDerivAt_ptReflection (hψ (-x)).hasDerivAt).deriv

theorem ptReflection_schrodinger1DOp {μ : ℝ} {ψ : ℝ → ℂ} (hψ₁ : Differentiable ℝ ψ)
    (hψ₂ : Differentiable ℝ (deriv ψ)) (x : ℝ) :
    schrodinger1DOp μ (ptReflection ψ) x = ptReflection (schrodinger1DOp μ ψ) x := by
  have h1 : deriv (ptReflection ψ) = fun y ↦ -ptReflection (deriv ψ) y := by
    ext y; rw [deriv_ptReflection_eq hψ₁ y, ptReflection_apply]
  have hd : HasDerivAt (deriv (ptReflection ψ)) (star (deriv (deriv ψ) (-x))) x := by
    rw [h1]
    have hpt : HasDerivAt (ptReflection (deriv ψ)) (-star (deriv (deriv ψ) (-x))) x :=
      hasDerivAt_ptReflection (hψ₂ (-x)).hasDerivAt
    exact (hpt.neg).congr_deriv (by simp)
  rw [schrodinger1DOp_apply, hd.deriv, ptReflection_apply, ptReflection_apply,
    schrodinger1DOp_apply]
  simp only [Complex.star_def, map_add, map_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg]
  ring

theorem ptReflection_schrodinger1DOp_of_contDiff {μ : ℝ} {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    schrodinger1DOp μ (ptReflection ψ) x = ptReflection (schrodinger1DOp μ ψ) x :=
  ptReflection_schrodinger1DOp (hψ.differentiable (by norm_num)) hψ.differentiable_deriv_two x

theorem ptReflection_normDirichletMode (T : ℝ) (k : ℕ) :
    ptReflection (fun x ↦ (normDirichletMode T (k + 1) x : ℂ)) =
      (if k % 2 = 0 then (1 : ℂ) else -1) •
        (fun x ↦ (normDirichletMode T (k + 1) x : ℂ)) := by
  ext x
  simp only [ptReflection_apply, normDirichletMode_apply, dirichletMode_neg_eq,
    Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Pi.smul_apply,
    smul_eq_mul]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hodd : Odd (k + 1) := Nat.odd_iff.mpr (by omega)
    simp [hk, hodd]
  · have heven : ¬ Odd (k + 1) := by rw [Nat.odd_iff]; omega
    simp [hk, heven]

theorem ptReflection_eigenfunction_on_interval {T μ : ℝ} {ψ : ℝ → ℂ} {E : ℂ}
    (hψ₁ : Differentiable ℝ ψ) (hψ₂ : Differentiable ℝ (deriv ψ))
    (hdir : HasDirichletBoundary T ψ)
    (heig : ∀ x ∈ Set.Ioo (-T / 2) (T / 2), schrodinger1DOp μ ψ x = E * ψ x) :
    HasDirichletBoundary T (ptReflection ψ) ∧
      ∀ x ∈ Set.Ioo (-T / 2) (T / 2),
        schrodinger1DOp μ (ptReflection ψ) x = star E * ptReflection ψ x := by
  refine ⟨(ptReflection_hasDirichletBoundary_iff T ψ).mpr hdir, fun x hx ↦ ?_⟩
  have hneg_mem : -x ∈ Set.Ioo (-T / 2) (T / 2) := by
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨by linarith, by linarith⟩
  rw [ptReflection_schrodinger1DOp hψ₁ hψ₂ x, ptReflection_apply, heig (-x) hneg_mem,
    ptReflection_apply]
  simp only [Complex.star_def, map_mul]

/-! ### 2. Weakly Pseudo-Hermitian & Conjugate-Pair Spectral Symmetry of `galerkinMatrix` -/

theorem galerkinMatrix_isWeaklyPseudoHermitianWith {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) :
    PaperLib.Matrix.IsWeaklyPseudoHermitianWith (galerkinMatrix T μ N)
      (galerkinParityMatrix N) :=
  PaperLib.Matrix.isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq.mpr
    ⟨galerkinParityMatrix_isUnit N, galerkinMatrix_conjTranspose_mul_parity hT μ N⟩

theorem galerkinMatrix_isPseudoHermitianWith {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) :
    PaperLib.Matrix.IsPseudoHermitianWith (galerkinMatrix T μ N)
      (galerkinParityMatrix N) :=
  ⟨galerkinParityMatrix_isHermitian N, galerkinMatrix_isWeaklyPseudoHermitianWith hT μ N⟩

theorem galerkinMatrix_charpoly_map_starRingEnd {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ) :
    (galerkinMatrix T μ N).charpoly.map (starRingEnd ℂ) =
      (galerkinMatrix T μ N).charpoly :=
  (galerkinMatrix_isWeaklyPseudoHermitianWith hT μ N).charpoly_map_starRingEnd

theorem galerkinMatrix_isRoot_charpoly_star_iff {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (lam : ℂ) :
    (galerkinMatrix T μ N).charpoly.IsRoot (star lam) ↔
      (galerkinMatrix T μ N).charpoly.IsRoot lam :=
  (galerkinMatrix_isWeaklyPseudoHermitianWith hT μ N).isRoot_charpoly_star_iff lam

theorem galerkinMatrix_hasEigenvalue_star_iff {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (lam : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) (star lam) ↔
      Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) lam := by
  have hiff : ∀ ν : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) ν ↔
      ∃ v ≠ 0, galerkinMatrix T μ N *ᵥ v = ν • v := fun ν ↦ by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine exists_congr fun v ↦ ?_
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, and_comm]
  rw [hiff (star lam), hiff lam]
  exact (galerkinMatrix_isWeaklyPseudoHermitianWith hT μ N).exists_eigenvector_star_iff lam

theorem galerkinMatrix_im_diag_eq_zero {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (j : Fin (2 * N)) :
    (galerkinMatrix T μ N j j).im = 0 := by
  rw [galerkinMatrix_diag hT μ N j, Complex.ofReal_im]

/-! ### 3. Sharp Off-Diagonal Row-Sum Bound via the Basel Series (`hasSum_zeta_two`) -/

theorem hasSum_odd_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have hz : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have heven : HasSum (fun m : ℕ ↦ (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have hmul : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2))
        ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) := hz.mul_left (1 / 4)
    refine hmul.congr_fun (fun m ↦ ?_) |>.trans_eq (by ring)
    push_cast; ring
  have hodd_summable : Summable (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hz.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hsum_eq := hz.unique (heven.even_add_odd hodd_summable.hasSum)
  have hval : (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 8 := by
    linarith
  exact hval ▸ hodd_summable.hasSum

theorem sum_range_odd_sq_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 8 :=
  sum_le_hasSum (Finset.range M) (fun k _ ↦ by positivity) hasSum_odd_sq

private lemma sum_range_shift_int_odd_sq_le (c₀ : ℤ) (hodd : Odd c₀) (N : ℕ) :
    ∑ d ∈ Finset.range N,
      (1 : ℝ) / ((2 * (d : ℤ) + c₀ : ℤ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 4 := by
  let f : ℕ → ℝ := fun d ↦ (1 : ℝ) / ((2 * (d : ℤ) + c₀ : ℤ) : ℝ) ^ 2
  have hsplit : ∑ d ∈ Finset.range N, f d =
      (∑ d ∈ (Finset.range N).filter (fun d : ℕ ↦ 0 ≤ 2 * (d : ℤ) + c₀), f d) +
        (∑ d ∈ (Finset.range N).filter (fun d : ℕ ↦ ¬ 0 ≤ 2 * (d : ℤ) + c₀), f d) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun d : ℕ ↦ 0 ≤ 2 * (d : ℤ) + c₀) f).symm
  let M : ℕ := 2 * N + c₀.natAbs + 1
  have hpos : ∑ d ∈ (Finset.range N).filter (fun d : ℕ ↦ 0 ≤ 2 * (d : ℤ) + c₀), f d ≤
      ∑ k ∈ Finset.range M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    let S₁ : Finset ℕ := (Finset.range N).filter (fun d : ℕ ↦ 0 ≤ 2 * (d : ℤ) + c₀)
    have him : ∑ d ∈ S₁, f d =
        ∑ k ∈ S₁.image (fun d : ℕ ↦ ((2 * (d : ℤ) + c₀ - 1) / 2).toNat),
          (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hge : 0 ≤ 2 * (d : ℤ) + c₀ := (Finset.mem_filter.mp hd).2
        obtain ⟨r, hr⟩ := hodd
        have heq : 2 * (d : ℤ) + c₀ =
            ((2 * ((2 * (d : ℤ) + c₀ - 1) / 2).toNat + 1 : ℕ) : ℤ) := by omega
        have hcast : ((2 * (d : ℤ) + c₀ : ℤ) : ℝ) =
            ((2 * ((2 * (d : ℤ) + c₀ - 1) / 2).toNat + 1 : ℕ) : ℝ) := by
          exact_mod_cast heq
        dsimp [f]; rw [hcast]
      · intro d₁ hd₁ d₂ hd₂ hsub
        have h1 : 0 ≤ 2 * (d₁ : ℤ) + c₀ := (Finset.mem_filter.mp hd₁).2
        have h2 : 0 ≤ 2 * (d₂ : ℤ) + c₀ := (Finset.mem_filter.mp hd₂).2
        obtain ⟨r, hr⟩ := hodd
        dsimp only at hsub; omega
    rw [him]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hd
    rw [Finset.mem_range]; omega
  have hneg : ∑ d ∈ (Finset.range N).filter (fun d : ℕ ↦ ¬ 0 ≤ 2 * (d : ℤ) + c₀), f d ≤
      ∑ k ∈ Finset.range M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    let S₂ : Finset ℕ := (Finset.range N).filter (fun d : ℕ ↦ ¬ 0 ≤ 2 * (d : ℤ) + c₀)
    have him : ∑ d ∈ S₂, f d =
        ∑ k ∈ S₂.image (fun d : ℕ ↦ ((-(2 * (d : ℤ) + c₀) - 1) / 2).toNat),
          (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hlt : 2 * (d : ℤ) + c₀ < 0 := not_le.mp (Finset.mem_filter.mp hd).2
        obtain ⟨r, hr⟩ := hodd
        have heq : 2 * (d : ℤ) + c₀ =
            -((2 * ((-(2 * (d : ℤ) + c₀) - 1) / 2).toNat + 1 : ℕ) : ℤ) := by omega
        have hcast : ((2 * (d : ℤ) + c₀ : ℤ) : ℝ) =
            -((2 * ((-(2 * (d : ℤ) + c₀) - 1) / 2).toNat + 1 : ℕ) : ℝ) := by
          exact_mod_cast heq
        dsimp [f]; rw [hcast, neg_sq]
      · intro d₁ hd₁ d₂ hd₂ hsub
        have h1 : 2 * (d₁ : ℤ) + c₀ < 0 := not_le.mp (Finset.mem_filter.mp hd₁).2
        have h2 : 2 * (d₂ : ℤ) + c₀ < 0 := not_le.mp (Finset.mem_filter.mp hd₂).2
        obtain ⟨r, hr⟩ := hodd
        dsimp only at hsub; omega
    rw [him]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hd
    rw [Finset.mem_range]; omega
  have h1 := hpos.trans (sum_range_odd_sq_le M)
  have h2 := hneg.trans (sum_range_odd_sq_le M)
  rw [hsplit]; linarith

private lemma sum_range_int_odd_sq_le (a N : ℕ) :
    ∑ b ∈ Finset.range N,
      (1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 4 := by
  have h := sum_range_shift_int_odd_sq_le (1 - 2 * (a : ℤ)) ⟨-(a : ℤ), by ring⟩ N
  refine h.trans_eq' (Finset.sum_congr rfl fun b _ ↦ ?_)
  have heq : 2 * (b : ℤ) - 2 * (a : ℤ) + 1 = 2 * (b : ℤ) + (1 - 2 * (a : ℤ)) := by ring
  rw [heq]

private lemma sum_range_symm_int_odd_sq_le (b N : ℕ) :
    ∑ a ∈ Finset.range N,
      (1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 4 := by
  have h := sum_range_shift_int_odd_sq_le (-1 - 2 * (b : ℤ)) ⟨-(b : ℤ) - 1, by ring⟩ N
  refine h.trans_eq' (Finset.sum_congr rfl fun a _ ↦ ?_)
  have heq : (2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) = -(2 * (a : ℤ) + (-1 - 2 * (b : ℤ))) := by
    ring
  rw [heq, Int.cast_neg, neg_sq]

private lemma norm_galerkinMatrix_cross_le {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j k : Fin (2 * N)} {a b : ℕ} (hj : j.1 = 2 * a) (hk : k.1 = 2 * b + 1) :
    ‖galerkinMatrix T μ N j k‖ ≤
      (2 * |μ| * T / Real.pi ^ 2) *
        ((1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
  rw [galerkinMatrix_cross_parity hT μ N hj hk]
  have hsign : (-1 : ℝ) ^ (a + b + 1) = -((-1 : ℝ) ^ ((b : ℤ) - (a : ℤ))) := by
    have hexp : ((a + b + 1 : ℕ) : ℤ) = ((b : ℤ) - (a : ℤ)) + (2 * (a : ℤ) + 1) := by omega
    rw [← zpow_natCast (-1 : ℝ), hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  set d1 : ℝ := ((2 * a + 2 * b + 3 : ℕ) : ℝ)
  set d2 : ℝ := ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ)
  have hd2_sq_lt : d2 ^ 2 < d1 ^ 2 := by
    have hdiff : d1 ^ 2 - d2 ^ 2 = (4 * (a : ℝ) + 2) * (4 * (b : ℝ) + 4) := by
      simp only [d1, d2]; push_cast; ring
    linarith [show 0 < (4 * (a : ℝ) + 2) * (4 * (b : ℝ) + 4) by positivity]
  have hd2_ne : d2 ≠ 0 := fun hz ↦ by
    have hzi : (2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) = 0 := Int.cast_eq_zero.mp hz
    omega
  have hdiff_pos : 0 < 1 / d2 ^ 2 - 1 / d1 ^ 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_ne_zero hd2_ne) hd2_sq_lt)
  have hdiff_le : 1 / d2 ^ 2 - 1 / d1 ^ 2 ≤ 1 / d2 ^ 2 := by
    linarith [show (0 : ℝ) < 1 / d1 ^ 2 by positivity]
  have hfac : ((-1 : ℝ) ^ (a + b + 1) / d1 ^ 2 + (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) / d2 ^ 2) =
      (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) * (1 / d2 ^ 2 - 1 / d1 ^ 2) := by
    rw [hsign]; ring
  have hnorm_eq : ‖Complex.I * (μ : ℂ) *
      (((2 * T / Real.pi ^ 2) *
        ((-1 : ℝ) ^ (a + b + 1) / d1 ^ 2 + (-1 : ℝ) ^ ((b : ℤ) - (a : ℤ)) / d2 ^ 2) : ℝ) :
        ℂ)‖ = (2 * |μ| * T / Real.pi ^ 2) * (1 / d2 ^ 2 - 1 / d1 ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul, abs_of_pos (div_pos (mul_pos two_pos hT) (sq_pos_of_pos Real.pi_pos)),
      abs_of_pos hdiff_pos]
    ring
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)

private lemma sum_parity_fin_le {N : ℕ} (r : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = r), f (k.1 / 2) ≤
      ∑ m ∈ Finset.range N, f m := by
  let S := (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = r)
  have hsub : Finset.image (fun k : Fin (2 * N) ↦ k.1 / 2) S ⊆ Finset.range N := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, -, rfl⟩
    rw [Finset.mem_range]; omega
  calc ∑ k ∈ S, f (k.1 / 2)
      = ∑ m ∈ Finset.image (fun k : Fin (2 * N) ↦ k.1 / 2) S, f m := by
          rw [Finset.sum_image]
          intro k₁ hk₁ k₂ hk₂ hdiv
          have hm1 : k₁.1 % 2 = r := (Finset.mem_filter.mp hk₁).2
          have hm2 : k₂.1 % 2 = r := (Finset.mem_filter.mp hk₂).2
          dsimp only at hdiv
          exact Fin.ext (by omega)
    _ ≤ ∑ m ∈ Finset.range N, f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ hf m)

/-- Sharp Basel-series bound on every off-diagonal row sum of `galerkinMatrix T μ N`. -/
theorem galerkinMatrix_offDiagRowSum_le {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (j : Fin (2 * N)) :
    (galerkinMatrix T μ N).offDiagRowSum j ≤ |μ| * T / 2 := by
  rw [Matrix.offDiagRowSum_def]
  let c : ℝ := 2 * |μ| * T / Real.pi ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hsplit : ∑ k ∈ Finset.univ.erase j, ‖galerkinMatrix T μ N j k‖ =
      ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ j.1 % 2 ≠ k.1 % 2),
        ‖galerkinMatrix T μ N j k‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
        (fun k ↦ j.1 % 2 ≠ k.1 % 2) (fun k ↦ ‖galerkinMatrix T μ N j k‖)]
    have hzero : ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ ¬ j.1 % 2 ≠ k.1 % 2),
        ‖galerkinMatrix T μ N j k‖ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_erase, not_not] at hk
      rw [galerkinMatrix_eq_zero_of_same_parity hT μ N hk.1.1.symm hk.2, norm_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
  · let a : ℕ := j.1 / 2
    have hja : j.1 = 2 * a := by omega
    have hsub : (Finset.univ.erase j).filter (fun k ↦ j.1 % 2 ≠ k.1 % 2) ⊆
        (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 1) := by
      intro k hk; rw [Finset.mem_filter, Finset.mem_erase] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ ↦ norm_nonneg _) (f := fun k ↦ ‖galerkinMatrix T μ N j k‖)
    have h2 : ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 1),
          ‖galerkinMatrix T μ N j k‖ ≤
        ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 1),
          c * ((1 : ℝ) / ((2 * ((k.1 / 2 : ℕ) : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : k.1 % 2 = 1 := (Finset.mem_filter.mp hk).2
      exact norm_galerkinMatrix_cross_le hT μ N hja (by omega : k.1 = 2 * (k.1 / 2) + 1)
    have h3 : ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 1),
          c * ((1 : ℝ) / ((2 * ((k.1 / 2 : ℕ) : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤
        c * ∑ b ∈ Finset.range N,
          (1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact sum_parity_fin_le 1
        (fun b ↦ c * ((1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2))
        (fun _ ↦ by positivity)
    have h4 : c * ∑ b ∈ Finset.range N,
          (1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2 ≤ c * (Real.pi ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (sum_range_int_odd_sq_le a N) hc0
    have h5 : c * (Real.pi ^ 2 / 4) = |μ| * T / 2 := by
      dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    exact h1.trans (h2.trans (h3.trans (h4.trans_eq h5)))
  · let b : ℕ := j.1 / 2
    have hjb : j.1 = 2 * b + 1 := by omega
    have hsub : (Finset.univ.erase j).filter (fun k ↦ j.1 % 2 ≠ k.1 % 2) ⊆
        (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 0) := by
      intro k hk; rw [Finset.mem_filter, Finset.mem_erase] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ ↦ norm_nonneg _) (f := fun k ↦ ‖galerkinMatrix T μ N j k‖)
    have h2 : ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 0),
          ‖galerkinMatrix T μ N j k‖ ≤
        ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 0),
          c * ((1 : ℝ) / ((2 * (b : ℤ) - 2 * ((k.1 / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk0 : k.1 % 2 = 0 := (Finset.mem_filter.mp hk).2
      rw [galerkinMatrix_symm hT μ N j k]
      exact norm_galerkinMatrix_cross_le hT μ N (by omega : k.1 = 2 * (k.1 / 2)) hjb
    have h3 : ∑ k ∈ (Finset.univ : Finset (Fin (2 * N))).filter (fun k ↦ k.1 % 2 = 0),
          c * ((1 : ℝ) / ((2 * (b : ℤ) - 2 * ((k.1 / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤
        c * ∑ a ∈ Finset.range N,
          (1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact sum_parity_fin_le 0
        (fun a ↦ c * ((1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2))
        (fun _ ↦ by positivity)
    have h4 : c * ∑ a ∈ Finset.range N,
          (1 : ℝ) / ((2 * (b : ℤ) - 2 * (a : ℤ) + 1 : ℤ) : ℝ) ^ 2 ≤ c * (Real.pi ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (sum_range_symm_int_odd_sq_le b N) hc0
    have h5 : c * (Real.pi ^ 2 / 4) = |μ| * T / 2 := by
      dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    exact h1.trans (h2.trans (h3.trans (h4.trans_eq h5)))

/-- Linear `O(n T)` bound on off-diagonal row sums matching the paper's Section 3 estimate. -/
theorem galerkinMatrix_offDiagRowSum_le_linear {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    (j : Fin (2 * N)) :
    (galerkinMatrix T μ N).offDiagRowSum j ≤ (j.1 + 1 : ℝ) * |μ| * T := by
  have h1 := galerkinMatrix_offDiagRowSum_le hT μ N j
  have h2 : |μ| * T / 2 ≤ (j.1 + 1 : ℝ) * |μ| * T := by
    have hnonneg : 0 ≤ |μ| * T := mul_nonneg (abs_nonneg μ) hT.le
    have hhalf : (1 / 2 : ℝ) ≤ (j.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j.1]
    calc |μ| * T / 2 = (1 / 2 : ℝ) * (|μ| * T) := by ring
      _ ≤ (j.1 + 1 : ℝ) * (|μ| * T) := mul_le_mul_of_nonneg_right hhalf hnonneg
      _ = (j.1 + 1 : ℝ) * |μ| * T := by ring
  exact h1.trans h2

/-! ### 4. Diagonal Separation and Asymptotic Spectral Reality (Lines 278--286) -/

/-- Row-wise diagonal gap `(2 j + 1) π² / T² ≤ ‖G_{j,j} - G_{k,k}‖` for `j ≠ k`. -/
theorem galerkinMatrix_diag_gap_ge {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j k : Fin (2 * N)} (hne : j ≠ k) :
    (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2 / T ^ 2 ≤
      ‖galerkinMatrix T μ N j j - galerkinMatrix T μ N k k‖ := by
  rw [galerkinMatrix_diag hT μ N j, galerkinMatrix_diag hT μ N k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff : ((j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 -
      (k.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2) =
      ((j.1 + 1 : ℝ) ^ 2 - (k.1 + 1 : ℝ) ^ 2) * (Real.pi ^ 2 / T ^ 2) := by ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hT))]
  have hsq : (2 * (j.1 : ℝ) + 1) ≤ |(j.1 + 1 : ℝ) ^ 2 - (k.1 + 1 : ℝ) ^ 2| := by
    have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne hne
    rcases Nat.lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · have h1 : (j.1 + 1 : ℝ) + 1 ≤ (k.1 + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (show j.1 + 1 ≤ k.1 from hlt)
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · exact absurd heq hjk
    · have h1 : (k.1 + 1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (show k.1 + 1 ≤ j.1 from hgt)
      rw [abs_of_pos (by nlinarith)]; nlinarith
  calc (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2 / T ^ 2
      = (2 * (j.1 : ℝ) + 1) * (Real.pi ^ 2 / T ^ 2) := by ring
    _ ≤ |(j.1 + 1 : ℝ) ^ 2 - (k.1 + 1 : ℝ) ^ 2| * (Real.pi ^ 2 / T ^ 2) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Uniform minimal diagonal gap `3 π² / T² ≤ ‖G_{j,j} - G_{k,k}‖` for all `j ≠ k`. -/
theorem galerkinMatrix_diag_gap_ge_three {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j k : Fin (2 * N)} (hne : j ≠ k) :
    3 * Real.pi ^ 2 / T ^ 2 ≤ ‖galerkinMatrix T μ N j j - galerkinMatrix T μ N k k‖ := by
  rw [galerkinMatrix_diag hT μ N j, galerkinMatrix_diag hT μ N k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff : ((j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 -
      (k.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2) =
      ((j.1 + 1 : ℝ) ^ 2 - (k.1 + 1 : ℝ) ^ 2) * (Real.pi ^ 2 / T ^ 2) := by ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hT))]
  have hsq : (3 : ℝ) ≤ |(j.1 + 1 : ℝ) ^ 2 - (k.1 + 1 : ℝ) ^ 2| := by
    have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne hne
    rcases Nat.lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · have h1 : (j.1 + 1 : ℝ) + 1 ≤ (k.1 + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (show j.1 + 1 ≤ k.1 from hlt)
      have hj0 : (1 : ℝ) ≤ (j.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j.1]
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · exact absurd heq hjk
    · have h1 : (k.1 + 1 : ℝ) + 1 ≤ (j.1 + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (show k.1 + 1 ≤ j.1 from hgt)
      have hk0 : (1 : ℝ) ≤ (k.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
      rw [abs_of_pos (by nlinarith)]; nlinarith
  calc 3 * Real.pi ^ 2 / T ^ 2 = 3 * (Real.pi ^ 2 / T ^ 2) := by ring
    _ ≤ |(j.1 + 1 : ℝ) ^ 2 - (k.1 + 1 : ℝ) ^ 2| * (Real.pi ^ 2 / T ^ 2) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Isolation of the `j`-th Gershgorin disc whenever `|μ| T³ < (2 j + 1) π²`. -/
theorem galerkinMatrix_disjoint_gershgorinDisc_of_threshold {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (N : ℕ) {j : Fin (2 * N)} (hj : |μ| * T ^ 3 < (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2)
    {k : Fin (2 * N)} (hne : k ≠ j) :
    Disjoint ((galerkinMatrix T μ N).gershgorinDisc j)
      ((galerkinMatrix T μ N).gershgorinDisc k) := by
  rw [Matrix.disjoint_gershgorinDisc_iff]
  have hrj := galerkinMatrix_offDiagRowSum_le hT μ N j
  have hrk := galerkinMatrix_offDiagRowSum_le hT μ N k
  have hsum : (galerkinMatrix T μ N).offDiagRowSum j + (galerkinMatrix T μ N).offDiagRowSum k ≤
      |μ| * T := by linarith
  have hlt : |μ| * T < (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2 / T ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hT)]
    calc |μ| * T * T ^ 2 = |μ| * T ^ 3 := by ring
      _ < (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2 := hj
  exact hsum.trans_lt (hlt.trans_le (galerkinMatrix_diag_gap_ge hT μ N hne.symm))

/-- Isolated-disc asymptotic spectral reality: above `|μ| T³ / π² < 2 j + 1`, the `j`-th
Gershgorin disc contains a unique simple real eigenvalue `h_{j,j} + ε_j` with `|ε_j| ≤ |μ| T / 2`.
-/
theorem galerkinMatrix_asymptotic_real_eigenvalues {T : ℝ} (hT : 0 < T) (μ : ℝ) (N : ℕ)
    {j : Fin (2 * N)} (hj : |μ| * T ^ 3 / Real.pi ^ 2 < 2 * (j.1 : ℝ) + 1) :
    (∃! E : ℝ, (E : ℂ) ∈ (galerkinMatrix T μ N).gershgorinDisc j ∧
      Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) (E : ℂ)) ∧
      (∀ lam : ℂ, lam ∈ (galerkinMatrix T μ N).gershgorinDisc j →
        (galerkinMatrix T μ N).charpoly.IsRoot lam →
        lam.im = 0 ∧
          |lam.re - (j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2| ≤ |μ| * T / 2 ∧
          (galerkinMatrix T μ N).charpoly.rootMultiplicity lam = 1) := by
  have hj' : |μ| * T ^ 3 < (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2 := by
    rwa [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)] at hj
  have hdisj : ∀ k : Fin (2 * N), k ≠ j →
      Disjoint ((galerkinMatrix T μ N).gershgorinDisc j)
        ((galerkinMatrix T μ N).gershgorinDisc k) := fun k hk ↦
    galerkinMatrix_disjoint_gershgorinDisc_of_threshold hT μ N hj' hk
  have hchar := galerkinMatrix_charpoly_map_starRingEnd hT μ N
  have hdiag := galerkinMatrix_im_diag_eq_zero hT μ N j
  refine ⟨Matrix.existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinDisc
      hchar hdiag hdisj, fun lam hlam hroot ↦ ?_⟩
  have him := Matrix.im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
    hchar hdiag hdisj hlam hroot
  have hre_diag : (galerkinMatrix T μ N j j).re = (j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 := by
    rw [galerkinMatrix_diag hT μ N j, Complex.ofReal_re]
  have hbound : |lam.re - (j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2| ≤ |μ| * T / 2 := by
    have h1 :=
      Matrix.abs_re_sub_le_offDiagRowSum_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
        (galerkinMatrix_charpoly_map_starRingEnd hT μ N) hdiag hdisj hlam hroot
    rw [hre_diag] at h1
    exact h1.trans (galerkinMatrix_offDiagRowSum_le hT μ N j)
  exact ⟨him, hbound,
    Matrix.rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc hdisj hlam hroot⟩

/-- Uniform truncation-independent threshold `N₀` above which every mode disc is isolated and
contains a unique simple real eigenvalue `((j + 1) π / T)² + ε_j`. -/
theorem exists_threshold_galerkinMatrix_tail_real {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (j : Fin (2 * N)), N₀ ≤ j.1 →
      (∀ k : Fin (2 * N), k ≠ j →
        Disjoint ((galerkinMatrix T μ N).gershgorinDisc j)
          ((galerkinMatrix T μ N).gershgorinDisc k)) ∧
      (∃! E : ℝ, (E : ℂ) ∈ (galerkinMatrix T μ N).gershgorinDisc j ∧
        |E - ((j.1 + 1 : ℝ) * Real.pi / T) ^ 2| ≤ |μ| * T / 2 ∧
        Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) (E : ℂ) ∧
        (galerkinMatrix T μ N).charpoly.rootMultiplicity (E : ℂ) = 1) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|μ| * T ^ 3 / Real.pi ^ 2)
  refine ⟨N₀, fun N j hj ↦ ?_⟩
  have hj_lt : |μ| * T ^ 3 / Real.pi ^ 2 < 2 * (j.1 : ℝ) + 1 := by
    have hjr : (N₀ : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hj' : |μ| * T ^ 3 < (2 * (j.1 : ℝ) + 1) * Real.pi ^ 2 := by
    rwa [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)] at hj_lt
  have hdisj : ∀ k : Fin (2 * N), k ≠ j →
      Disjoint ((galerkinMatrix T μ N).gershgorinDisc j)
        ((galerkinMatrix T μ N).gershgorinDisc k) := fun k hk ↦
    galerkinMatrix_disjoint_gershgorinDisc_of_threshold hT μ N hj' hk
  refine ⟨hdisj, ?_⟩
  have hasym := galerkinMatrix_asymptotic_real_eigenvalues hT μ N hj_lt
  obtain ⟨E, ⟨hEd, hEe⟩, hEu⟩ := hasym.1
  have hEr : (galerkinMatrix T μ N).charpoly.IsRoot (E : ℂ) := by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin']
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hEe
  obtain ⟨-, hEb, hEm⟩ := hasym.2 (E : ℂ) hEd hEr
  have hEsq : ((j.1 + 1 : ℝ) * Real.pi / T) ^ 2 =
      (j.1 + 1 : ℝ) ^ 2 * Real.pi ^ 2 / T ^ 2 := by ring
  refine ⟨E, ⟨hEd, by simpa [hEsq] using hEb, hEe, hEm⟩, fun E' hE' ↦ ?_⟩
  exact hEu E' ⟨hE'.1, hE'.2.2.1⟩

/-- Unbounded growth of distinct simple real eigenvalues as `N → ∞` for fixed `T > 0` and `μ`. -/
theorem exists_threshold_galerkinMatrix_real_eigenvalue_count {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, ∃ S : Finset ℝ,
      2 * N - min (2 * N) N₀ ≤ S.card ∧
        ∀ E ∈ S, Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) (E : ℂ) ∧
          (galerkinMatrix T μ N).charpoly.rootMultiplicity (E : ℂ) = 1 := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_galerkinMatrix_tail_real hT μ
  refine ⟨N₀, fun N ↦ ?_⟩
  let I : Finset (Fin (2 * N)) := Finset.univ.filter (fun j : Fin (2 * N) ↦ N₀ ≤ j.1)
  have hspec : ∀ j : Fin (2 * N), j ∈ I →
      ∃ E : ℝ, (E : ℂ) ∈ (galerkinMatrix T μ N).gershgorinDisc j ∧
        Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) (E : ℂ) ∧
        (galerkinMatrix T μ N).charpoly.rootMultiplicity (E : ℂ) = 1 := by
    intro j hj
    obtain ⟨_, ⟨E, ⟨hEd, _, hEe, hEm⟩, _⟩⟩ := hN₀ N j (Finset.mem_filter.mp hj).2
    exact ⟨E, hEd, hEe, hEm⟩
  choose eig heig_disc heig_val heig_mult using fun j : {j : Fin (2 * N) // j ∈ I} ↦ hspec j.1 j.2
  let S : Finset ℝ := I.attach.image eig
  refine ⟨S, ?_, fun E hE ↦ ?_⟩
  · have hinj : Function.Injective eig := by
      intro j₁ j₂ hij
      by_contra hne
      have hne1 : j₂.1 ≠ j₁.1 := fun h ↦ hne (Subtype.ext h.symm)
      have hdisj := (hN₀ N j₁.1 (Finset.mem_filter.mp j₁.2).2).1 j₂.1 hne1
      exact Set.disjoint_left.mp hdisj (heig_disc j₁) (hij ▸ heig_disc j₂)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hsplit : (Finset.univ : Finset (Fin (2 * N))).card =
        I.card + (Finset.univ.filter (fun j : Fin (2 * N) ↦ ¬ N₀ ≤ j.1)).card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hcomp : (Finset.univ.filter (fun j : Fin (2 * N) ↦ ¬ N₀ ≤ j.1)).card ≤
        min (2 * N) N₀ := by
      have hsub : (Finset.univ.filter (fun j : Fin (2 * N) ↦ ¬ N₀ ≤ j.1)).image Fin.val ⊆
          Finset.range (min (2 * N) N₀) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (lt_min j.2 (Nat.lt_of_not_le (Finset.mem_filter.mp hj).2))
      calc (Finset.univ.filter (fun j : Fin (2 * N) ↦ ¬ N₀ ≤ j.1)).card
          = ((Finset.univ.filter (fun j : Fin (2 * N) ↦ ¬ N₀ ≤ j.1)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range (min (2 * N) N₀)).card := Finset.card_le_card hsub
        _ = min (2 * N) N₀ := Finset.card_range _
    rw [Finset.card_fin] at hsplit; omega
  · rcases Finset.mem_image.mp hE with ⟨j, -, rfl⟩
    exact ⟨heig_val j, heig_mult j⟩

/-- Small-interval / small-coupling full reality: whenever `|μ| T³ < 3 π²`, `galerkinMatrix T μ N`
is diagonalizable with all `2 N` eigenvalues distinct and real for every `N`. -/
theorem galerkinMatrix_all_eigenvalues_real_of_small_interval {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (hsmall : |μ| * T ^ 3 < 3 * Real.pi ^ 2) (N : ℕ) :
    (galerkinMatrix T μ N).IsDiagonalizable ∧
      (∀ lam : ℂ, (galerkinMatrix T μ N).charpoly.IsRoot lam → lam.im = 0) ∧
      (∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ N)) lam →
        lam.im = 0) ∧
      (galerkinMatrix T μ N).charpoly.roots.toFinset.card = 2 * N := by
  have hdisj : Pairwise fun j k : Fin (2 * N) ↦
      Disjoint ((galerkinMatrix T μ N).gershgorinDisc j)
        ((galerkinMatrix T μ N).gershgorinDisc k) := by
    intro j k hne
    rw [Matrix.disjoint_gershgorinDisc_iff]
    have hsum : (galerkinMatrix T μ N).offDiagRowSum j + (galerkinMatrix T μ N).offDiagRowSum k ≤
        |μ| * T := by
      linarith [galerkinMatrix_offDiagRowSum_le hT μ N j, galerkinMatrix_offDiagRowSum_le hT μ N k]
    have hlt : |μ| * T < 3 * Real.pi ^ 2 / T ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hT)]
      calc |μ| * T * T ^ 2 = |μ| * T ^ 3 := by ring
        _ < 3 * Real.pi ^ 2 := hsmall
    exact hsum.trans_lt (hlt.trans_le (galerkinMatrix_diag_gap_ge_three hT μ N hne))
  open Matrix in
  have hres :=
    isDiagonalizable_and_real_spectrum_of_charpoly_map_star_of_pairwise_disjoint_gershgorinDisc
      (galerkinMatrix_charpoly_map_starRingEnd hT μ N)
      (galerkinMatrix_im_diag_eq_zero hT μ N) hdisj
  simpa [Fintype.card_fin] using hres

/-! ### 5. Exact `N = 1` (`2 × 2`) Truncation and Real-to-Complex Phase Transition -/

/-- Coupling constant `c(T, μ) = 16 μ T / (9 π²)` appearing in the `2 × 2` truncation. -/
noncomputable def galerkinOneCoupling (T μ : ℝ) : ℝ :=
  16 * μ * T / (9 * Real.pi ^ 2)

theorem galerkinOneCoupling_def (T μ : ℝ) :
    galerkinOneCoupling T μ = 16 * μ * T / (9 * Real.pi ^ 2) := by
  rw [galerkinOneCoupling]

theorem galerkinMatrix_one_entry_0_0 {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    galerkinMatrix T μ 1 0 0 = ((Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) := by
  rw [galerkinMatrix_diag hT μ 1 0, Fin.val_zero]; norm_num

theorem galerkinMatrix_one_entry_1_1 {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    galerkinMatrix T μ 1 1 1 = ((4 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) := by
  rw [galerkinMatrix_diag hT μ 1 1, Fin.val_one]; norm_num

theorem galerkinMatrix_one_entry_0_1 {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    galerkinMatrix T μ 1 0 1 = Complex.I * (galerkinOneCoupling T μ : ℂ) := by
  rw [galerkinMatrix_cross_parity hT μ 1 (a := 0) (b := 0) rfl rfl, galerkinOneCoupling_def]
  norm_num; ring

theorem galerkinMatrix_one_entry_1_0 {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    galerkinMatrix T μ 1 1 0 = Complex.I * (galerkinOneCoupling T μ : ℂ) := by
  rw [galerkinMatrix_symm hT μ 1 1 0, galerkinMatrix_one_entry_0_1 hT μ]

theorem galerkinMatrix_one_trace {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    (galerkinMatrix T μ 1).trace = ((5 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, galerkinMatrix_one_entry_0_0 hT, galerkinMatrix_one_entry_1_1 hT]
  push_cast; ring

theorem galerkinMatrix_one_det {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    (galerkinMatrix T μ 1).det =
      ((4 * Real.pi ^ 4 / T ^ 4 + (galerkinOneCoupling T μ) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, galerkinMatrix_one_entry_0_0 hT, galerkinMatrix_one_entry_1_1 hT,
    galerkinMatrix_one_entry_0_1 hT, galerkinMatrix_one_entry_1_0 hT]
  have hI2 : (Complex.I * (galerkinOneCoupling T μ : ℂ)) *
      (Complex.I * (galerkinOneCoupling T μ : ℂ)) =
      -((galerkinOneCoupling T μ : ℂ) ^ 2) := by
    calc (Complex.I * (galerkinOneCoupling T μ : ℂ)) *
          (Complex.I * (galerkinOneCoupling T μ : ℂ))
        = Complex.I ^ 2 * (galerkinOneCoupling T μ : ℂ) ^ 2 := by ring
      _ = -((galerkinOneCoupling T μ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  rw [hI2]; push_cast; ring

/-- Exact characteristic polynomial of the `2 × 2` truncation `galerkinMatrix T μ 1`. -/
theorem galerkinMatrix_one_charpoly {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    (galerkinMatrix T μ 1).charpoly =
      X ^ 2 - C ((5 * Real.pi ^ 2 / T ^ 2 : ℝ) : ℂ) * X +
        C ((4 * Real.pi ^ 4 / T ^ 4 + (galerkinOneCoupling T μ) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two, galerkinMatrix_one_trace hT, galerkinMatrix_one_det hT]

private lemma galerkinMatrix_one_discrim_eq {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2 =
      (729 * Real.pi ^ 8 - 1024 * μ ^ 2 * T ^ 6) / (81 * Real.pi ^ 4 * T ^ 4) := by
  rw [galerkinOneCoupling_def]
  field_simp [hT.ne', Real.pi_ne_zero]; ring

private lemma galerkinMatrix_one_threshold_sq_lt {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (h : 32 * |μ| * T ^ 3 < 27 * Real.pi ^ 4) :
    4 * (galerkinOneCoupling T μ) ^ 2 < 9 * Real.pi ^ 4 / T ^ 4 := by
  have hpos : 0 ≤ 32 * |μ| * T ^ 3 := by positivity
  have hsq : (32 * |μ| * T ^ 3) ^ 2 < (27 * Real.pi ^ 4) ^ 2 := by nlinarith
  have hnum : 0 < 729 * Real.pi ^ 8 - 1024 * μ ^ 2 * T ^ 6 := by
    rw [← sq_abs μ]; linarith [hsq]
  have hpos_diff := div_pos hnum (show 0 < 81 * Real.pi ^ 4 * T ^ 4 by positivity)
  rw [← galerkinMatrix_one_discrim_eq hT μ] at hpos_diff
  linarith

private lemma galerkinMatrix_one_threshold_sq_eq {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (h : 32 * |μ| * T ^ 3 = 27 * Real.pi ^ 4) :
    4 * (galerkinOneCoupling T μ) ^ 2 = 9 * Real.pi ^ 4 / T ^ 4 := by
  have hsq : (32 * |μ| * T ^ 3) ^ 2 = (27 * Real.pi ^ 4) ^ 2 := congrArg (· ^ 2) h
  have hnum : 729 * Real.pi ^ 8 - 1024 * μ ^ 2 * T ^ 6 = 0 := by
    rw [← sq_abs μ]; linarith [hsq]
  have hzero : (729 * Real.pi ^ 8 - 1024 * μ ^ 2 * T ^ 6) / (81 * Real.pi ^ 4 * T ^ 4) = 0 := by
    rw [hnum, zero_div]
  rw [← galerkinMatrix_one_discrim_eq hT μ] at hzero
  linarith

private lemma galerkinMatrix_one_threshold_sq_gt {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (h : 27 * Real.pi ^ 4 < 32 * |μ| * T ^ 3) :
    9 * Real.pi ^ 4 / T ^ 4 < 4 * (galerkinOneCoupling T μ) ^ 2 := by
  have hpos : 0 < 27 * Real.pi ^ 4 := by positivity
  have hsq : (27 * Real.pi ^ 4) ^ 2 < (32 * |μ| * T ^ 3) ^ 2 := by nlinarith
  have hnum : 729 * Real.pi ^ 8 - 1024 * μ ^ 2 * T ^ 6 < 0 := by
    rw [← sq_abs μ]; linarith [hsq]
  have hneg_diff := div_neg_of_neg_of_pos hnum (show 0 < 81 * Real.pi ^ 4 * T ^ 4 by positivity)
  rw [← galerkinMatrix_one_discrim_eq hT μ] at hneg_diff
  linarith

private lemma galerkinMatrix_one_charpoly_eval {T : ℝ} (hT : 0 < T) (μ : ℝ) (z : ℂ) :
    (galerkinMatrix T μ 1).charpoly.eval z =
      (z - ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ)) ^ 2 -
        (((9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2) / 4 : ℝ) : ℂ) := by
  rw [galerkinMatrix_one_charpoly hT μ]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  push_cast; ring

theorem galerkinMatrix_one_hasEigenvalue_iff {T : ℝ} (hT : 0 < T) (μ : ℝ) (lam : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ 1)) lam ↔
      (lam - ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ)) ^ 2 =
        (((9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2) / 4 : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum,
    show spectrum ℂ (Matrix.toLin' (galerkinMatrix T μ 1)) =
      spectrum ℂ (galerkinMatrix T μ 1) from Matrix.spectrum_toLin' (galerkinMatrix T μ 1),
    Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    galerkinMatrix_one_charpoly_eval hT μ lam, sub_eq_zero]

/-- Exact spectral phase-transition trichotomy for `galerkinMatrix T μ 1` across the critical
exceptional point `32 |μ| T³ = 27 π⁴`. -/
theorem galerkinMatrix_one_spectrum_dichotomy {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    (32 * |μ| * T ^ 3 < 27 * Real.pi ^ 4 →
      ∃ E₁ E₂ : ℝ, E₁ < E₂ ∧
        E₁ = 5 * Real.pi ^ 2 / (2 * T ^ 2) -
          Real.sqrt (9 * Real.pi ^ 4 / (4 * T ^ 4) - (galerkinOneCoupling T μ) ^ 2) ∧
        E₂ = 5 * Real.pi ^ 2 / (2 * T ^ 2) +
          Real.sqrt (9 * Real.pi ^ 4 / (4 * T ^ 4) - (galerkinOneCoupling T μ) ^ 2) ∧
        (∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ 1)) lam ↔
          lam = (E₁ : ℂ) ∨ lam = (E₂ : ℂ))) ∧
    (32 * |μ| * T ^ 3 = 27 * Real.pi ^ 4 →
      (∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ 1)) lam ↔
        lam = ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ)) ∧
      (galerkinMatrix T μ 1).charpoly =
        (X - C ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ)) ^ 2) ∧
    (27 * Real.pi ^ 4 < 32 * |μ| * T ^ 3 →
      ∃ y : ℝ, 0 < y ∧
        y = Real.sqrt ((galerkinOneCoupling T μ) ^ 2 - 9 * Real.pi ^ 4 / (4 * T ^ 4)) ∧
        let lam₁ : ℂ := ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) + Complex.I * (y : ℂ)
        let lam₂ : ℂ := ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) - Complex.I * (y : ℂ)
        lam₁.im ≠ 0 ∧ lam₂ = star lam₁ ∧
        (∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix T μ 1)) lam ↔
          lam = lam₁ ∨ lam = lam₂)) := by
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hd_lt := galerkinMatrix_one_threshold_sq_lt hT μ hlt
    let d : ℝ := 9 * Real.pi ^ 4 / (4 * T ^ 4) - (galerkinOneCoupling T μ) ^ 2
    have hd_pos : 0 < d := by
      dsimp [d]
      linarith [show 9 * Real.pi ^ 4 / (4 * T ^ 4) - (galerkinOneCoupling T μ) ^ 2 =
        (9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2) / 4 by ring]
    have hsq_d : (Real.sqrt d : ℂ) ^ 2 =
        (((9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2) / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]; congr 1; dsimp [d]; ring
    let E₁ : ℝ := 5 * Real.pi ^ 2 / (2 * T ^ 2) - Real.sqrt d
    let E₂ : ℝ := 5 * Real.pi ^ 2 / (2 * T ^ 2) + Real.sqrt d
    have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    refine ⟨E₁, E₂, by dsimp [E₁, E₂]; linarith, rfl, rfl, fun lam ↦ ?_⟩
    rw [galerkinMatrix_one_hasEigenvalue_iff hT μ lam, ← hsq_d, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · right; dsimp [E₂]; rw [Complex.ofReal_add]; linear_combination h
      · left; dsimp [E₁]; rw [Complex.ofReal_sub]; linear_combination h
    · rintro (rfl | rfl)
      · right; dsimp [E₁]; rw [Complex.ofReal_sub]; ring
      · left; dsimp [E₂]; rw [Complex.ofReal_add]; ring
  · have hd_eq := galerkinMatrix_one_threshold_sq_eq hT μ heq
    have hzero : (((9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2) / 4 : ℝ) : ℂ) =
        0 := by rw [hd_eq, sub_self, zero_div, Complex.ofReal_zero]
    refine ⟨fun lam ↦ ?_, ?_⟩
    · rw [galerkinMatrix_one_hasEigenvalue_iff hT μ lam, hzero, sq_eq_zero_iff, sub_eq_zero]
    · apply Polynomial.funext; intro z
      rw [galerkinMatrix_one_charpoly_eval hT μ z, hzero, sub_zero]
      simp only [eval_pow, eval_sub, eval_X, eval_C]
  · have hd_gt := galerkinMatrix_one_threshold_sq_gt hT μ hgt
    let y : ℝ := Real.sqrt ((galerkinOneCoupling T μ) ^ 2 - 9 * Real.pi ^ 4 / (4 * T ^ 4))
    have hy_sq_pos : 0 < (galerkinOneCoupling T μ) ^ 2 - 9 * Real.pi ^ 4 / (4 * T ^ 4) := by
      linarith [show (galerkinOneCoupling T μ) ^ 2 - 9 * Real.pi ^ 4 / (4 * T ^ 4) =
        (4 * (galerkinOneCoupling T μ) ^ 2 - 9 * Real.pi ^ 4 / T ^ 4) / 4 by ring]
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hy_sq_pos
    have hIy : (Complex.I * (y : ℂ)) ^ 2 =
        (((9 * Real.pi ^ 4 / T ^ 4 - 4 * (galerkinOneCoupling T μ) ^ 2) / 4 : ℝ) : ℂ) := by
      calc (Complex.I * (y : ℂ)) ^ 2 = Complex.I ^ 2 * ((y ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = -(((galerkinOneCoupling T μ) ^ 2 - 9 * Real.pi ^ 4 / (4 * T ^ 4) : ℝ) : ℂ) := by
            rw [Complex.I_sq, Real.sq_sqrt hy_sq_pos.le]; ring
        _ = _ := by push_cast; ring
    refine ⟨y, hy_pos, rfl, ?_⟩; dsimp only
    have him_ne : (((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) + Complex.I * (y : ℂ)).im ≠ 0 := by
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul]
      exact hy_pos.ne'
    have hconj : ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) - Complex.I * (y : ℂ) =
        star (((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) + Complex.I * (y : ℂ)) := by
      simp [sub_eq_add_neg]
    refine ⟨him_ne, hconj, fun lam ↦ ?_⟩
    rw [galerkinMatrix_one_hasEigenvalue_iff hT μ lam, ← hIy, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl)
      · left; ring
      · right; ring

/-- At the critical threshold `32 |μ| T³ = 27 π⁴`, `galerkinMatrix T μ 1` is an exceptional
point (`Matrix.IsExceptionalPoint2`). -/
theorem galerkinMatrix_one_exceptionalPoint2_at_critical {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (heq : 32 * |μ| * T ^ 3 = 27 * Real.pi ^ 4) :
    PaperLib.Matrix.IsExceptionalPoint2 (galerkinMatrix T μ 1) := by
  have hc_ne : galerkinOneCoupling T μ ≠ 0 := by
    have hμ : μ ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, mul_zero, zero_mul] at heq
      linarith [show 0 < 27 * Real.pi ^ 4 by positivity]
    rw [galerkinOneCoupling_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ) hT.ne')
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
  let E : ℂ := ((5 * Real.pi ^ 2 / (2 * T ^ 2) : ℝ) : ℂ)
  have htr : (galerkinMatrix T μ 1).trace = 2 * E := by
    rw [galerkinMatrix_one_trace hT μ]; dsimp [E]; push_cast; ring
  have hdet : (galerkinMatrix T μ 1).det = E ^ 2 := by
    have hsq := galerkinMatrix_one_threshold_sq_eq hT μ heq
    have h4 : (galerkinOneCoupling T μ) ^ 2 = 9 * Real.pi ^ 4 / (4 * T ^ 4) := by
      linarith [show 9 * Real.pi ^ 4 / (4 * T ^ 4) = (9 * Real.pi ^ 4 / T ^ 4) / 4 by ring]
    rw [galerkinMatrix_one_det hT μ, h4]; dsimp [E]; push_cast; ring
  have hne : galerkinMatrix T μ 1 ≠ E • 1 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    rw [galerkinMatrix_one_entry_0_1 hT μ] at h01
    simp only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_zero] at h01
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc_ne) h01
  exact PaperLib.Matrix.isExceptionalPoint2_iff_exists_trace_det_ne.mpr ⟨E, htr, hdet, hne⟩

/-- Witness for `T = 12, μ = 1, N = 1` (Table 1 regime): non-real conjugate pair of
eigenvalues. -/
theorem galerkinMatrix_one_T12_complex_pair_witness :
    ∃ lam : ℂ, lam.im ≠ 0 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix 12 1 1)) lam ∧
      Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix 12 1 1)) (star lam) := by
  have hpi : Real.pi ^ 4 < 256 := by
    calc Real.pi ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
      _ = 256 := by norm_num
  have hgt : 27 * Real.pi ^ 4 < 32 * |(1 : ℝ)| * (12 : ℝ) ^ 3 := by norm_num; linarith
  obtain ⟨y, _, _, him, hstar, heig⟩ :=
    (galerkinMatrix_one_spectrum_dichotomy (by norm_num : (0 : ℝ) < 12) 1).2.2 hgt
  let lam₁ : ℂ := ((5 * Real.pi ^ 2 / (2 * (12 : ℝ) ^ 2) : ℝ) : ℂ) + Complex.I * (y : ℂ)
  let lam₂ : ℂ := ((5 * Real.pi ^ 2 / (2 * (12 : ℝ) ^ 2) : ℝ) : ℂ) - Complex.I * (y : ℂ)
  refine ⟨lam₁, him, (heig lam₁).mpr (Or.inl rfl), ?_⟩
  rw [← hstar]; exact (heig lam₂).mpr (Or.inr rfl)

/-- Witness for `T = 2, μ = 1, N = 1`: two distinct real eigenvalues. -/
theorem galerkinMatrix_one_T2_real_pair_witness :
    ∃ E₁ E₂ : ℝ, E₁ < E₂ ∧
      Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix 2 1 1)) (E₁ : ℂ) ∧
      Module.End.HasEigenvalue (Matrix.toLin' (galerkinMatrix 2 1 1)) (E₂ : ℂ) := by
  have hpi : (81 : ℝ) < Real.pi ^ 4 := by
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ < Real.pi ^ 4 := pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by norm_num)
  have hlt : 32 * |(1 : ℝ)| * (2 : ℝ) ^ 3 < 27 * Real.pi ^ 4 := by norm_num; linarith
  obtain ⟨E₁, E₂, hE12, _, _, heig⟩ :=
    (galerkinMatrix_one_spectrum_dichotomy (by norm_num : (0 : ℝ) < 2) 1).1 hlt
  exact ⟨E₁, E₂, hE12, (heig (E₁ : ℂ)).mpr (Or.inl rfl), (heig (E₂ : ℂ)).mpr (Or.inr rfl)⟩

end

end Papers.arxiv_2412_07457
