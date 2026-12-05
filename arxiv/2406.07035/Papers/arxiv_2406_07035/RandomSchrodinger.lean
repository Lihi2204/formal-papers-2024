module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_07035.RadonNikodym
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# One-Dimensional Random Schrödinger Operators, Jacobi Simple Spectrum, and Rifkind–Virág Profiles

Formalizes the one-dimensional discrete random Schrödinger operator material from
`arXiv:2406.07035v1` (`random_center_for_random_operator.tex`, Section 3.2 lines 319–323 and
Section 3.3 lines 334–366) under standard Lean axioms: (1) the `2 × 2` unimodular Schrödinger
transfer matrix, its ordered finite products, three-term eigenvector recurrence, and universal
Jacobi simple-spectrum theorem `strictMono_symmEigenvalueInc_symTridiag`; (2) the critical
operator `-Δ + (√n)⁻¹ V` and rescaled `n`-site Anderson model `(andersonHoppingMatrix n,
andersonSiteLaw n)` on `Set.Icc 0 1`; and (3) the finite-`n` normalized Green's function profile,
uniform random-center marginal of `mu2`, and normalized continuum Rifkind–Virág profile.

Source discrepancies: None.
-/

public section
open scoped ENNReal InnerProductSpace Matrix
namespace Papers.arxiv_2406_07035
open MeasureTheory ProbabilityTheory Matrix

/-! ### 1. `2 × 2` Schrödinger Transfer Matrix and Jacobi Simple-Spectrum Theorem
(`random_center_for_random_operator.tex`, Section 3.2, lines 319–323) -/

/-- The `2 × 2` one-dimensional discrete Schrödinger transfer matrix at spectral parameter `lam`
and site potential value `vx`. -/
def schrodingerTransferMatrix (lam vx : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then lam - vx else -1) else (if j = 0 then 1 else 0)
theorem schrodingerTransferMatrix_def (lam vx : ℝ) :
    schrodingerTransferMatrix lam vx = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then lam - vx else -1) else (if j = 0 then 1 else 0) := by rfl
theorem schrodingerTransferMatrix_apply (lam vx : ℝ) (i j : Fin 2) :
    schrodingerTransferMatrix lam vx i j =
      if i = 0 then (if j = 0 then lam - vx else -1) else (if j = 0 then 1 else 0) := by rfl
@[simp, grind =] theorem schrodingerTransferMatrix_zero_zero (lam vx : ℝ) :
    schrodingerTransferMatrix lam vx 0 0 = lam - vx := by rfl
@[simp, grind =] theorem schrodingerTransferMatrix_zero_one (lam vx : ℝ) :
    schrodingerTransferMatrix lam vx 0 1 = -1 := by rfl
@[simp, grind =] theorem schrodingerTransferMatrix_one_zero (lam vx : ℝ) :
    schrodingerTransferMatrix lam vx 1 0 = 1 := by rfl
@[simp, grind =] theorem schrodingerTransferMatrix_one_one (lam vx : ℝ) :
    schrodingerTransferMatrix lam vx 1 1 = 0 := by rfl
@[simp, grind =] theorem det_schrodingerTransferMatrix (lam vx : ℝ) :
    (schrodingerTransferMatrix lam vx).det = 1 := by rw [Matrix.det_fin_two]; simp

private lemma symTridiag_mulVec_interior {n : ℕ} (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ)
    (u : Fin (n + 2) → ℝ) (k : Fin n) :
    (Matrix.symTridiag (n + 2) a b *ᵥ u) ⟨k.1 + 1, by omega⟩ =
      b ⟨k.1, by omega⟩ * u ⟨k.1, by omega⟩ + a ⟨k.1 + 1, by omega⟩ * u ⟨k.1 + 1, by omega⟩ +
        b ⟨k.1 + 1, by omega⟩ * u ⟨k.1 + 2, by omega⟩ := by
  let j₀ : Fin (n + 2) := ⟨k.1, by omega⟩
  let j₁ : Fin (n + 2) := ⟨k.1 + 1, by omega⟩
  let j₂ : Fin (n + 2) := ⟨k.1 + 2, by omega⟩
  have h01 : j₀ ≠ j₁ := fun h ↦ by have v := congrArg Fin.val h; dsimp [j₀, j₁] at v; omega
  have h02 : j₀ ≠ j₂ := fun h ↦ by have v := congrArg Fin.val h; dsimp [j₀, j₂] at v; omega
  have h12 : j₁ ≠ j₂ := fun h ↦ by have v := congrArg Fin.val h; dsimp [j₁, j₂] at v; omega
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j₁⟩),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ j₂⟩⟩)]
  have hrest : ∑ j ∈ ((Finset.univ.erase j₀).erase j₁).erase j₂,
      Matrix.symTridiag (n + 2) a b j₁ j * u j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : j.1 ≠ k.1 + 2 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
    have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj0 : j.1 ≠ k.1 := fun hv ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1 (Fin.ext hv)
    rw [Matrix.symTridiag_eq_zero_of_dist_gt_one (N := n + 2) a b hj1.symm
      (fun hv ↦ hj2 (by dsimp only [j₁] at hv; omega))
      (fun hv ↦ hj0 (by dsimp only [j₁] at hv; omega)), zero_mul]
  rw [hrest, add_zero, Matrix.symTridiag_pred (N := n + 2) a b ⟨k.1, by omega⟩,
    Matrix.symTridiag_apply_self (N := n + 2) a b j₁,
    Matrix.symTridiag_succ (N := n + 2) a b ⟨k.1 + 1, by omega⟩, ← add_assoc]

/-- Three-term transfer-matrix recurrence for interior coordinates of an eigenvector of the
one-dimensional discrete Schrödinger operator `Matrix.symTridiag (n + 2) v (fun _ ↦ 1)`. -/
theorem mulVec_schrodingerTransferMatrix_recurrence {n : ℕ} (v u : Fin (n + 2) → ℝ) (lam : ℝ)
    (k : Fin n) (h : Matrix.symTridiag (n + 2) v (fun _ ↦ 1) *ᵥ u = lam • u) :
    schrodingerTransferMatrix lam (v ⟨k.1 + 1, by omega⟩) *ᵥ
        (fun j : Fin 2 ↦ if j = 0 then u ⟨k.1 + 1, by omega⟩ else u ⟨k.1, by omega⟩) =
      (fun j : Fin 2 ↦ if j = 0 then u ⟨k.1 + 2, by omega⟩ else u ⟨k.1 + 1, by omega⟩) := by
  let i₀ : Fin (n + 2) := ⟨k.1, by omega⟩
  let i₁ : Fin (n + 2) := ⟨k.1 + 1, by omega⟩
  let i₂ : Fin (n + 2) := ⟨k.1 + 2, by omega⟩
  have hrow : u i₀ + v i₁ * u i₁ + u i₂ = lam * u i₁ := by
    simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using
      (symTridiag_mulVec_interior v (fun _ ↦ 1) u k).symm.trans (congrFun h i₁)
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, schrodingerTransferMatrix_zero_zero,
      schrodingerTransferMatrix_zero_one, sub_mul, neg_mul, one_mul]
    change lam * u i₁ - v i₁ * u i₁ + -u i₀ = u i₂; refine sub_eq_zero.mp ?_
    calc (lam * u i₁ - v i₁ * u i₁ + -u i₀) - u i₂
        = -((u i₀ + v i₁ * u i₁ + u i₂) - lam * u i₁) := by ring
      _ = 0 := by rw [sub_eq_zero.mpr hrow, neg_zero]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Companion three-term transfer-matrix recurrence under negative off-diagonal hopping
`Matrix.symTridiag (n + 2) v (fun _ ↦ -1) *ᵥ u = lam • u`. -/
theorem mulVec_schrodingerTransferMatrix_neg_hop {n : ℕ} (v u : Fin (n + 2) → ℝ) (lam : ℝ)
    (k : Fin n) (h : Matrix.symTridiag (n + 2) v (fun _ ↦ -1) *ᵥ u = lam • u) :
    schrodingerTransferMatrix (-lam) (-v ⟨k.1 + 1, by omega⟩) *ᵥ
        (fun j : Fin 2 ↦ if j = 0 then u ⟨k.1 + 1, by omega⟩ else u ⟨k.1, by omega⟩) =
      (fun j : Fin 2 ↦ if j = 0 then u ⟨k.1 + 2, by omega⟩ else u ⟨k.1 + 1, by omega⟩) := by
  refine mulVec_schrodingerTransferMatrix_recurrence (-v) u (-lam) k ?_
  have hneg : Matrix.symTridiag (n + 2) (-v) (fun _ ↦ 1) =
      -Matrix.symTridiag (n + 2) v (fun _ ↦ -1) := by
    rw [Matrix.symTridiag_neg]; congr 1; ext j; simp
  rw [hneg, Matrix.neg_mulVec, h, neg_smul]

/-- Ordered product of `m` consecutive `2 × 2` Schrödinger transfer matrices along interior sites
`1, …, m` of a `(n + 2)`-site chain. -/
def schrodingerTransferProduct {n : ℕ} (lam : ℝ) (v : Fin (n + 2) → ℝ) :
    (m : ℕ) → (hm : m ≤ n) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | m + 1, hm =>
    schrodingerTransferMatrix lam (v ⟨m + 1, by omega⟩) *
      schrodingerTransferProduct lam v m (by omega)
@[simp, grind =] theorem schrodingerTransferProduct_zero {n : ℕ} (lam : ℝ) (v : Fin (n + 2) → ℝ)
    (hm : 0 ≤ n) : schrodingerTransferProduct lam v 0 hm = 1 := by rfl
@[simp, grind =] theorem schrodingerTransferProduct_succ {n : ℕ} (lam : ℝ) (v : Fin (n + 2) → ℝ)
    (m : ℕ) (hm : m + 1 ≤ n) :
    schrodingerTransferProduct lam v (m + 1) hm =
      schrodingerTransferMatrix lam (v ⟨m + 1, by omega⟩) *
        schrodingerTransferProduct lam v m (by omega) := by rfl
@[simp, grind =] theorem det_schrodingerTransferProduct {n : ℕ} (lam : ℝ) (v : Fin (n + 2) → ℝ)
    (m : ℕ) (hm : m ≤ n) : (schrodingerTransferProduct lam v m hm).det = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih (by omega)]
theorem mulVec_schrodingerTransferProduct {n : ℕ} (v u : Fin (n + 2) → ℝ) (lam : ℝ)
    (h : Matrix.symTridiag (n + 2) v (fun _ ↦ 1) *ᵥ u = lam • u) (m : ℕ) (hm : m ≤ n) :
    schrodingerTransferProduct lam v m hm *ᵥ
        (fun j : Fin 2 ↦ if j = 0 then u ⟨1, by omega⟩ else u ⟨0, by omega⟩) =
      (fun j : Fin 2 ↦ if j = 0 then u ⟨m + 1, by omega⟩ else u ⟨m, by omega⟩) := by
  induction m with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    rw [schrodingerTransferProduct_succ, ← Matrix.mulVec_mulVec, ih (by omega)]
    exact mulVec_schrodingerTransferMatrix_recurrence v u lam ⟨m, hm⟩ h

/-- Any solution `z` to `Matrix.symTridiag n a b *ᵥ z = μ • z` with nonvanishing off-diagonal
couplings `∀ i, b i ≠ 0` that vanishes at site `0` vanishes identically. -/
theorem eq_zero_of_symTridiag_mulVec_eq_smul_of_zero {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {b : Fin (n - 1) → ℝ} (hb : ∀ i, b i ≠ 0) {μ : ℝ} {z : Fin n → ℝ}
    (heig : Matrix.symTridiag n a b *ᵥ z = μ • z) (hz0 : z ⟨0, NeZero.pos n⟩ = 0) : z = 0 := by
  suffices h_all : ∀ m : ℕ, ∀ hm : m < n, z ⟨m, hm⟩ = 0 by ext j; exact h_all j.1 j.2
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; cases m with
    | zero => exact hz0
    | succ k =>
      have hk : k < n := by omega
      have hk' : k < n - 1 := by omega
      have hrow := congrFun heig ⟨k, hk⟩
      rw [Pi.smul_apply, smul_eq_mul, ih k (by omega) hk, mul_zero, Matrix.mulVec,
        dotProduct] at hrow
      have hsingle : (∑ j : Fin n, Matrix.symTridiag n a b ⟨k, hk⟩ j * z j) =
          Matrix.symTridiag n a b ⟨k, hk⟩ ⟨k + 1, hm⟩ * z ⟨k + 1, hm⟩ := by
        refine Finset.sum_eq_single (⟨k + 1, hm⟩ : Fin n) (fun j _ hj ↦ ?_) (fun h ↦ absurd
          (Finset.mem_univ _) h)
        have hj_ne : j.1 ≠ k + 1 := fun hv ↦ hj (Fin.ext hv)
        by_cases hle : j.1 ≤ k
        · rw [show z j = 0 by simpa only [Fin.eta] using ih j.1 (by omega) j.2, mul_zero]
        · rw [Matrix.symTridiag_eq_zero_of_dist_gt_one a b
            (fun hv ↦ by have hv' := congrArg Fin.val hv; dsimp only at hv'; omega)
            (fun hv ↦ hj_ne (by dsimp only at hv; exact hv.symm))
            (fun hv ↦ by dsimp only at hv; omega), zero_mul]
      rw [hsingle, Matrix.symTridiag_succ a b ⟨k, hk'⟩] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (hb ⟨k, hk'⟩)

private lemma smul_eq_smul_of_symTridiag_mulVec_eq_smul {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {b : Fin (n - 1) → ℝ} (hb : ∀ i, b i ≠ 0) {μ : ℝ} {u w : Fin n → ℝ}
    (hu : Matrix.symTridiag n a b *ᵥ u = μ • u) (hw : Matrix.symTridiag n a b *ᵥ w = μ • w) :
    w ⟨0, NeZero.pos n⟩ • u = u ⟨0, NeZero.pos n⟩ • w := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hlin : Matrix.symTridiag n a b *ᵥ (w i₀ • u - u i₀ • w) = μ • (w i₀ • u - u i₀ • w) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hw]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hz0 : (w i₀ • u - u i₀ • w) i₀ = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact sub_eq_zero.mp (eq_zero_of_symTridiag_mulVec_eq_smul_of_zero a hb hlin hz0)

/-- Every symmetric tridiagonal Jacobi matrix `Matrix.symTridiag n a b` with nonvanishing
off-diagonal entries `∀ i, b i ≠ 0` has injective unordered eigenvalues (simple spectrum). -/
theorem injective_eigenvalues_symTridiag {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {b : Fin (n - 1) → ℝ} (hb : ∀ i, b i ≠ 0) :
    Function.Injective
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symTridiag n a b)).eigenvalues := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symTridiag n a b)
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  intro i j hij; by_contra hne
  let eu : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis i
  let ew : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis j
  have hu_eig : Matrix.symTridiag n a b *ᵥ ⇑eu = hH.eigenvalues i • ⇑eu :=
    hH.mulVec_eigenvectorBasis i
  have hw_eig : Matrix.symTridiag n a b *ᵥ ⇑ew = hH.eigenvalues i • ⇑ew := by
    rw [hij]; exact hH.mulVec_eigenvectorBasis j
  have hprop := smul_eq_smul_of_symTridiag_mulVec_eq_smul a hb hu_eig hw_eig
  have heu_norm : ‖eu‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have heu_ne : (⇑eu : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have hzero : eu = 0 := by ext k; exact congrFun h0 k
    rw [hzero, norm_zero] at heu_norm; norm_num at heu_norm
  have hu0_ne : eu i₀ ≠ 0 := fun h0 ↦
    heu_ne (eq_zero_of_symTridiag_mulVec_eq_smul_of_zero a hb hu_eig h0)
  have hew_eq : ew = (ew i₀ / eu i₀) • eu := by
    ext k; have hk := congrFun hprop k; simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
    calc ew k = (eu i₀ * ew k) / eu i₀ := by field_simp [hu0_ne]
      _ = (ew i₀ * eu k) / eu i₀ := by rw [← hk]
      _ = (ew i₀ / eu i₀) * eu k := by ring
  have horth : ⟪eu, ew⟫_ℝ = 0 := hH.eigenvectorBasis.orthonormal.2 hne
  rw [hew_eq, inner_smul_right, real_inner_self_eq_norm_sq, heu_norm, one_pow, mul_one] at horth
  have hew0 : ew i₀ = 0 := (div_eq_zero_iff.mp horth).resolve_right hu0_ne
  rw [hew0, zero_div, zero_smul] at hew_eq
  have hew_norm : ‖ew‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  rw [hew_eq, norm_zero] at hew_norm; norm_num at hew_norm

/-- Universal simple-spectrum theorem for symmetric Jacobi matrices: whenever `∀ i, b i ≠ 0`,
the ordered eigenvalues `Matrix.symmEigenvalueInc (Matrix.symTridiag n a b)` are strictly
increasing. -/
theorem strictMono_symmEigenvalueInc_symTridiag {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {b : Fin (n - 1) → ℝ} (hb : ∀ i, b i ≠ 0) :
    StrictMono (Matrix.symmEigenvalueInc (Matrix.symTridiag n a b)) :=
  (Matrix.isSymm_symTridiag n a b).injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mp
    (injective_eigenvalues_symTridiag a hb)

/-! ### 2. Critical and Rescaled `n`-Site 1D Discrete Random Schrödinger Operators
(`random_center_for_random_operator.tex`, Section 3.3, lines 336–365) -/

private lemma symTridiag_zero_offDiag_eq_diagonal (n : ℕ) (d : Fin n → ℝ) :
    Matrix.symTridiag n d 0 = Matrix.diagonal d := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.symTridiag_def]; simp [hij]
private lemma symTridiag_add_diagonal (n : ℕ) (a d : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    Matrix.symTridiag n a b + Matrix.diagonal d = Matrix.symTridiag n (a + d) b := by
  rw [← symTridiag_zero_offDiag_eq_diagonal n d, Matrix.symTridiag_add, add_zero]
/-- One-dimensional `n`-site discrete negative adjacency Laplacian
`Matrix.symTridiag n 0 (fun _ ↦ -1)` with unit nearest-neighbor couplings. -/
def discreteAdjLaplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symTridiag n 0 (fun _ ↦ -1)
theorem discreteAdjLaplacian1D_def (n : ℕ) :
    discreteAdjLaplacian1D n = Matrix.symTridiag n 0 (fun _ ↦ -1) := by rfl
theorem isSymm_discreteAdjLaplacian1D (n : ℕ) : (discreteAdjLaplacian1D n).IsSymm := by
  rw [discreteAdjLaplacian1D_def]; exact Matrix.isSymm_symTridiag n 0 (fun _ ↦ -1)
@[simp, grind =] theorem discreteAdjLaplacian1D_apply_self {n : ℕ} (i : Fin n) :
    discreteAdjLaplacian1D n i i = 0 := by
  rw [discreteAdjLaplacian1D_def, Matrix.symTridiag_apply_self]; rfl
@[simp, grind =] theorem discreteAdjLaplacian1D_succ {n : ℕ} (i : Fin (n - 1)) :
    discreteAdjLaplacian1D n ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = -1 := by
  rw [discreteAdjLaplacian1D_def, Matrix.symTridiag_succ]
@[simp, grind =] theorem discreteAdjLaplacian1D_pred {n : ℕ} (i : Fin (n - 1)) :
    discreteAdjLaplacian1D n ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = -1 := by
  rw [discreteAdjLaplacian1D_def, Matrix.symTridiag_pred]
/-- Critical `n`-site one-dimensional discrete random Schrödinger operator
`discreteAdjLaplacian1D n + (Real.sqrt n)⁻¹ • Matrix.diagonal v`. -/
noncomputable def criticalSchrodingerMatrix (n : ℕ) (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  discreteAdjLaplacian1D n + (Real.sqrt n)⁻¹ • Matrix.diagonal v
theorem criticalSchrodingerMatrix_def (n : ℕ) (v : Fin n → ℝ) :
    criticalSchrodingerMatrix n v =
      discreteAdjLaplacian1D n + (Real.sqrt n)⁻¹ • Matrix.diagonal v := by rfl
theorem criticalSchrodingerMatrix_eq_randomMatrix_smul (n : ℕ) (v : Fin n → ℝ) :
    criticalSchrodingerMatrix n v =
      randomMatrix (discreteAdjLaplacian1D n) ((Real.sqrt n)⁻¹ • v) := by
  rw [criticalSchrodingerMatrix_def, randomMatrix_def, Matrix.diagonal_smul]
theorem criticalSchrodingerMatrix_eq_symTridiag (n : ℕ) (v : Fin n → ℝ) :
    criticalSchrodingerMatrix n v = Matrix.symTridiag n ((Real.sqrt n)⁻¹ • v) (fun _ ↦ -1) := by
  rw [criticalSchrodingerMatrix_eq_randomMatrix_smul, randomMatrix_def,
    discreteAdjLaplacian1D_def, symTridiag_add_diagonal, zero_add]
theorem isSymm_criticalSchrodingerMatrix (n : ℕ) (v : Fin n → ℝ) :
    (criticalSchrodingerMatrix n v).IsSymm := by
  rw [criticalSchrodingerMatrix_eq_symTridiag]; exact Matrix.isSymm_symTridiag n _ _
theorem strictMono_symmEigenvalueInc_criticalSchrodingerMatrix {n : ℕ} [NeZero n]
    (v : Fin n → ℝ) : StrictMono (Matrix.symmEigenvalueInc (criticalSchrodingerMatrix n v)) := by
  rw [criticalSchrodingerMatrix_eq_symTridiag]
  exact strictMono_symmEigenvalueInc_symTridiag _ fun _ ↦ by norm_num
/-- Rescaled `n`-site one-dimensional Anderson background hopping matrix with diagonal baseline
`1 / 4` and nearest-neighbor hopping `-1 / 10`. -/
noncomputable def andersonHoppingMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symTridiag n (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 10)
theorem andersonHoppingMatrix_def (n : ℕ) :
    andersonHoppingMatrix n = Matrix.symTridiag n (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 10) := by rfl
theorem isSymm_andersonHoppingMatrix (n : ℕ) : (andersonHoppingMatrix n).IsSymm := by
  rw [andersonHoppingMatrix_def]; exact Matrix.isSymm_symTridiag n _ _
theorem andersonHoppingMatrix_zero_one_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    andersonHoppingMatrix n ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  rw [andersonHoppingMatrix_def]; simpa using (Matrix.symTridiag_succ (N := n)
    (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (-1 / 10 : ℝ)) ⟨0, by omega⟩).trans_ne (by norm_num)
theorem randomMatrix_andersonHoppingMatrix_eq_symTridiag (n : ℕ) (v : Fin n → ℝ) :
    randomMatrix (andersonHoppingMatrix n) v =
      Matrix.symTridiag n (fun x ↦ 1 / 4 + v x) (fun _ ↦ -1 / 10) := by
  rw [randomMatrix_def, andersonHoppingMatrix_def, symTridiag_add_diagonal]; rfl

/-- Independent identically distributed site potential laws
`TauCeti.Probability.uniformMeasure (1 / 4) (1 / 2)` for the rescaled `n`-site 1D Anderson model.
-/
noncomputable def andersonSiteLaw (n : ℕ) : Fin n → Measure ℝ :=
  fun _ ↦ TauCeti.Probability.uniformMeasure (1 / 4) (1 / 2)
theorem andersonSiteLaw_def (n : ℕ) :
    andersonSiteLaw n = fun _ ↦ TauCeti.Probability.uniformMeasure (1 / 4) (1 / 2) := by rfl
@[simp, grind =] theorem andersonSiteLaw_apply (n : ℕ) (x : Fin n) :
    andersonSiteLaw n x = TauCeti.Probability.uniformMeasure (1 / 4) (1 / 2) := by rfl
instance instIsProbabilityMeasureAndersonSiteLaw (n : ℕ) (x : Fin n) :
    IsProbabilityMeasure (andersonSiteLaw n x) := by
  rw [andersonSiteLaw_apply]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
theorem absolutelyContinuous_andersonSiteLaw (n : ℕ) (x : Fin n) :
    andersonSiteLaw n x ≪ volume := by
  rw [andersonSiteLaw_apply, TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _
theorem supDensityNorm_andersonSiteLaw_le (n : ℕ) :
    supDensityNorm (andersonSiteLaw n) ≤ 4 := by
  rw [supDensityNorm_def]; refine iSup_le fun x ↦ ?_
  rw [andersonSiteLaw_apply, eLpNorm_exponent_top (Measurable.aestronglyMeasurable
      ((TauCeti.Probability.uniformMeasure (1 / 4) (1 / 2)).measurable_rnDeriv volume)),
    eLpNormEssSup]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards
    [TauCeti.Probability.rnDeriv_uniformMeasure (a := (1 / 4 : ℝ)) (b := 1 / 2)] with t ht
  rw [eNorm_eq_self, ht, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  by_cases hmem : t ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2)
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hmem,
      show (1 / 2 - 1 / 4 : ℝ)⁻¹ = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem]
    simp
theorem supDensityNorm_andersonSiteLaw_lt_top (n : ℕ) :
    supDensityNorm (andersonSiteLaw n) < ⊤ :=
  (supDensityNorm_andersonSiteLaw_le n).trans_lt (by norm_num)
theorem strictMono_andersonRandomMatrix {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    StrictMono (Matrix.symmEigenvalueInc (randomMatrix (andersonHoppingMatrix n) v)) := by
  rw [randomMatrix_andersonHoppingMatrix_eq_symTridiag]
  exact strictMono_symmEigenvalueInc_symTridiag _ fun _ ↦ by norm_num
theorem ae_strictMono_andersonRandomMatrix {n : ℕ} [NeZero n] :
    ∀ᵐ v ∂Measure.pi (andersonSiteLaw n),
      StrictMono (Matrix.symmEigenvalueInc (randomMatrix (andersonHoppingMatrix n) v)) :=
  Filter.Eventually.of_forall strictMono_andersonRandomMatrix

/-- Deterministic spectral enclosure in `Set.Icc 0 1` for the rescaled `n`-site Anderson model
whenever every site potential lies in `Set.Icc (1 / 4) (1 / 2)`. -/
theorem spectrum_andersonRandomMatrix_subset_Icc {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ x, v x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    spectrum ℝ (randomMatrix (andersonHoppingMatrix n) v) ⊆ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => intro z hz; exact False.elim (hz (isUnit_of_subsingleton _))
  | succ m =>
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.symTridiag (m + 1) (fun x ↦ v x - 1 / 4) (fun _ ↦ -1 / 10)
    have hdecomp : randomMatrix (andersonHoppingMatrix (m + 1)) v =
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + B := by
      have h1 : (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
          Matrix.diagonal (fun _ : Fin (m + 1) ↦ (1 / 2 : ℝ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hsum_diag : B + Matrix.diagonal (fun _ : Fin (m + 1) ↦ (1 / 2 : ℝ)) =
          Matrix.symTridiag (m + 1) (fun x ↦ 1 / 4 + v x) (fun _ ↦ -1 / 10) := by
        dsimp only [B]; rw [symTridiag_add_diagonal]; congr 1
        ext x; simp only [Pi.add_apply]; ring
      rw [randomMatrix_andersonHoppingMatrix_eq_symTridiag, h1, add_comm _ B, hsum_diag]
    let hHB := Matrix.isHermitian_symTridiag (m + 1) (fun x ↦ v x - 1 / 4) (fun _ ↦ -1 / 10)
    have hrad : hHB.spectralRadius ≤ 9 / 20 := by
      have hincl := (Matrix.symTridiag_spectral_inclusion (N := m + 1)
        (fun x ↦ v x - 1 / 4) (fun _ ↦ -1 / 10)).2.2
      refine hincl.trans (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_)
      have hvx := hv x
      have ha : |v x - 1 / 4| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hvx.1], by linarith [hvx.2]⟩
      have hbL : |if h : 0 < x.1 then (-1 / 10 : ℝ) else 0| ≤ 1 / 10 := by split_ifs <;> norm_num
      have hbR : |if h : x.1 + 1 < m + 1 then (-1 / 10 : ℝ) else 0| ≤ 1 / 10 := by
        split_ifs <;> norm_num
      linarith
    intro z hz
    have hzB : z - 1 / 2 ∈ spectrum ℝ B := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
      have heq : (z - 1 / 2 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - B =
          z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
            randomMatrix (andersonHoppingMatrix (m + 1)) v := by
        rw [hdecomp, sub_smul, sub_add_eq_sub_sub]
      rwa [heq]
    rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hHB] at hzB
    rcases hzB with ⟨j, hj⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    have hk : hHB.eigenvalues j = hHB.eigenvalues₀ (e.symm j) := by
      simpa [e] using hHB.eigenvalues_apply_equivOfCardEq (e.symm j)
    have habs : |z - 1 / 2| ≤ 9 / 20 := by
      rw [← hj, hk]; exact (hHB.abs_eigenvalues₀_le_spectralRadius (e.symm j)).trans hrad
    rcases abs_le.mp habs with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩

/-- Almost-sure spectral enclosure in `Set.Icc 0 1` under `Measure.pi (andersonSiteLaw n)`. -/
theorem ae_spectrum_andersonRandomMatrix_subset_Icc (n : ℕ) :
    ∀ᵐ v ∂Measure.pi (andersonSiteLaw n),
      spectrum ℝ (randomMatrix (andersonHoppingMatrix n) v) ⊆ Set.Icc (0 : ℝ) 1 := by
  have hall : ∀ᵐ v ∂Measure.pi (andersonSiteLaw n),
      ∀ x : Fin n, v x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    rw [ae_all_iff]; intro x
    have hmem : ∀ᵐ t ∂andersonSiteLaw n x, t ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2) := by
      rw [andersonSiteLaw_apply]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 / 4) (b := 1 / 2)
    have hx := (Measure.quasiMeasurePreserving_eval (μ := andersonSiteLaw n) x).ae hmem
    exact hx.mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht
  filter_upwards [hall] with v hv using spectrum_andersonRandomMatrix_subset_Icc hv

/-! ### 3. Finite-`n` Random-Center Green's Profile and Continuum Rifkind–Virág Profile
(`random_center_for_random_operator.tex`, Section 3.3, lines 344–365) -/

private lemma norm_sq_resolventColVec_eq_sum {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {B : Matrix Λ Λ ℝ} (hB : B.IsSymm) (xStar : Λ) (lam : ℝ) :
    ‖Matrix.resolventColVec B xStar lam‖ ^ 2 = ∑ z : Λ, ((B - lam • 1)⁻¹ xStar z) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, hB.resolventColVec_apply]

/-- Strict positivity of the Green's function normalization sum on the secular regular set. -/
theorem green_profile_normConst_pos {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) {xStar : Λ} (w : DeletedPotential Λ xStar) {lam : ℝ}
    (hlam : lam ∈ Matrix.secularRegSet (zeroedMatrix T (extendPotential w 0) xStar) xStar) :
    0 < ∑ z : Λ, ((zeroedMatrix T (extendPotential w 0) xStar - lam • 1)⁻¹ xStar z) ^ 2 := by
  rw [← norm_sq_resolventColVec_eq_sum (isSymm_zeroedMatrix hT (extendPotential w 0) xStar)
    xStar lam]
  exact sq_pos_of_pos (Matrix.norm_resolventColVec_pos_of_isUnit
    (Matrix.mem_secularRegSet_iff.mp hlam).1)

/-- Squared coordinate profile of `Matrix.resolventUnitVec` at random center `xStar` as the
normalized squared deleted-site Green's function row. -/
theorem resolventUnitVec_sq_eq_green_profile {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) {xStar : Λ} (w : DeletedPotential Λ xStar) {lam : ℝ}
    (hlam : lam ∈ Matrix.secularRegSet (zeroedMatrix T (extendPotential w 0) xStar) xStar)
    (y : Λ) :
    ((Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar lam :
        EuclideanSpace ℝ Λ) y) ^ 2 =
      ((zeroedMatrix T (extendPotential w 0) xStar - lam • 1)⁻¹ xStar y) ^ 2 /
        ∑ z : Λ, ((zeroedMatrix T (extendPotential w 0) xStar - lam • 1)⁻¹ xStar z) ^ 2 := by
  have hB := isSymm_zeroedMatrix hT (extendPotential w 0) xStar
  have hu := (Matrix.mem_secularRegSet_iff.mp hlam).1
  rw [Matrix.resolventUnitVec_coe_of_isUnit hu, PiLp.smul_apply, smul_eq_mul,
    hB.resolventColVec_apply, mul_pow, inv_pow, ← norm_sq_resolventColVec_eq_sum hB xStar lam,
    div_eq_inv_mul]

/-- Any unit eigenvector `φ` at eigenvalue `lam` with invertible deleted operator
`zeroedMatrix T (extendPotential w 0) xStar - lam • 1` has squared coordinate profile equal to
the normalized deleted-site Green's function row `|(H_{v_{x*}=0} - lam)⁻¹ xStar y|^2`. -/
theorem eigenvector_sq_eq_green_profile {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) {xStar : Λ} (w : DeletedPotential Λ xStar) {t lam : ℝ}
    {φ : UnitSphere Λ} (hu : IsUnit (zeroedMatrix T (extendPotential w 0) xStar - lam • 1))
    (hφ : randomMatrix T (extendPotential w t) *ᵥ (φ : EuclideanSpace ℝ Λ).ofLp =
      lam • (φ : EuclideanSpace ℝ Λ).ofLp)
    (y : Λ) :
    ((φ : EuclideanSpace ℝ Λ) y) ^ 2 =
      ((zeroedMatrix T (extendPotential w 0) xStar - lam • 1)⁻¹ xStar y) ^ 2 /
        ∑ z : Λ, ((zeroedMatrix T (extendPotential w 0) xStar - lam • 1)⁻¹ xStar z) ^ 2 := by
  have hinv := coupling_and_eigenvector_of_eigenvalue w hu hφ
  have hreg := hinv.2.1
  rcases hinv.2.2.2.2.2 with hpos | hneg
  · rw [hpos, resolventUnitVec_sq_eq_green_profile hT w hreg y]
  · rw [hneg, coe_neg_sphere, PiLp.neg_apply, neg_sq,
      resolventUnitVec_sq_eq_green_profile hT w hreg y]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (t : Finset ι)
    (ν : ι → Measure α) (s : Set α) : (∑ i ∈ t, ν i) s = ∑ i ∈ t, ν i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.sum_insert hj, add_apply, ih, Finset.sum_insert hj]
/-- The random-center coordinate marginal of `mu2Det T ρ` is the uniform counting probability
distribution on the finite lattice `Λ`. -/
theorem map_center_mu2Det {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [MeasurableSpace Λ]
    (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) [∀ y, IsProbabilityMeasure (ρ y)] :
    (mu2Det T ρ).map (fun ω ↦ ω.2.2.2) =
      (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ x : Λ, Measure.dirac x := by
  have hproj : Measurable (fun ω : Omega Λ ↦ ω.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hproj hs, ← lintegral_indicator_one (hs.preimage hproj),
    lintegral_mu2Det T ρ (measurable_one.indicator (hs.preimage hproj)), smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun xStar _ ↦ ?_)
  have hind : ∀ v lam φ, ((fun ω : Omega Λ ↦ ω.2.2.2) ⁻¹' s).indicator (1 : Omega Λ → ℝ≥0∞)
      (v, lam, φ, xStar) = s.indicator 1 xStar := fun v lam φ ↦ by
    by_cases hx : xStar ∈ s <;> simp [hx]
  simp only [hind, lintegral_const, measure_univ, mul_one, Measure.dirac_apply' _ hs]
/-- The random-center coordinate marginal of `mu2 T ρ` is the uniform counting probability
distribution on the finite lattice `Λ`. -/
theorem map_center_mu2 {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [MeasurableSpace Λ]
    (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) [∀ y, IsProbabilityMeasure (ρ y)] :
    (mu2 T ρ).map (fun ω ↦ ω.2.2.2) =
      (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ x : Λ, Measure.dirac x := by
  have hproj : Measurable (fun ω : Omega Λ ↦ ω.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine Measure.ext fun s hs ↦ ?_
  have hf : Measurable ((fun ω : Omega Λ ↦ ω.2.2.2) ⁻¹' s |>.indicator (1 : Omega Λ → ℝ≥0∞)) :=
    measurable_one.indicator (hs.preimage hproj)
  rw [Measure.map_apply hproj hs, ← lintegral_indicator_one (hs.preimage hproj),
    lintegral_mu2_eq_lintegral_mu2Det_of_even T ρ hf (fun _ _ _ _ ↦ rfl),
    lintegral_indicator_one (hs.preimage hproj), ← Measure.map_apply hproj hs,
    map_center_mu2Det T ρ]

/-- Unnormalized continuum Rifkind–Virág exponential profile
`t ↦ exp (-τ * (|t - U| / 4 + B (t - U) / √2))` centered at `U` for path `B`. -/
noncomputable def rifkindViragWeight (τ U : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-τ * (|t - U| / 4 + B (t - U) / Real.sqrt 2))
theorem rifkindViragWeight_def (τ U : ℝ) (B : ℝ → ℝ) :
    rifkindViragWeight τ U B =
      fun t ↦ Real.exp (-τ * (|t - U| / 4 + B (t - U) / Real.sqrt 2)) := by rfl
@[simp, grind =] theorem rifkindViragWeight_apply (τ U : ℝ) (B : ℝ → ℝ) (t : ℝ) :
    rifkindViragWeight τ U B t = Real.exp (-τ * (|t - U| / 4 + B (t - U) / Real.sqrt 2)) := by rfl
theorem rifkindViragWeight_pos (τ U : ℝ) (B : ℝ → ℝ) (t : ℝ) :
    0 < rifkindViragWeight τ U B t := by rw [rifkindViragWeight_apply]; exact Real.exp_pos _
theorem rifkindViragWeight_self_of_map_zero (τ U : ℝ) {B : ℝ → ℝ} (hB0 : B 0 = 0) :
    rifkindViragWeight τ U B U = 1 := by simp [hB0]
theorem continuous_rifkindViragWeight (τ U : ℝ) {B : ℝ → ℝ} (hB : Continuous B) :
    Continuous (rifkindViragWeight τ U B) := by
  rw [rifkindViragWeight_def]; refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact ((continuous_id.sub continuous_const).abs.div_const 4).add
    ((hB.comp (continuous_id.sub continuous_const)).div_const (Real.sqrt 2))
/-- Continuum Rifkind–Virág normalizing constant `∫ t in Set.Icc 0 1, rifkindViragWeight τ U B t`
on the unit interval. -/
noncomputable def rifkindViragNormConst (τ U : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, rifkindViragWeight τ U B t
theorem rifkindViragNormConst_def (τ U : ℝ) (B : ℝ → ℝ) :
    rifkindViragNormConst τ U B = ∫ t in Set.Icc (0 : ℝ) 1, rifkindViragWeight τ U B t := by rfl
theorem rifkindViragNormConst_pos (τ U : ℝ) {B : ℝ → ℝ} (hB : Continuous B) :
    0 < rifkindViragNormConst τ U B := by
  rw [rifkindViragNormConst_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_rifkindViragWeight τ U hB).intervalIntegrable 0 1)
    (rifkindViragWeight_pos τ U B) zero_lt_one
/-- Normalized continuum Rifkind–Virág eigenvector-squared profile density on `Set.Icc 0 1`. -/
noncomputable def rifkindViragDensity (τ U : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (rifkindViragNormConst τ U B)⁻¹ * rifkindViragWeight τ U B t
theorem rifkindViragDensity_def (τ U : ℝ) (B : ℝ → ℝ) :
    rifkindViragDensity τ U B =
      fun t ↦ (rifkindViragNormConst τ U B)⁻¹ * rifkindViragWeight τ U B t := by rfl
@[simp, grind =] theorem rifkindViragDensity_apply (τ U : ℝ) (B : ℝ → ℝ) (t : ℝ) :
    rifkindViragDensity τ U B t =
      (rifkindViragNormConst τ U B)⁻¹ * rifkindViragWeight τ U B t := by rfl
theorem continuous_rifkindViragDensity (τ U : ℝ) {B : ℝ → ℝ} (hB : Continuous B) :
    Continuous (rifkindViragDensity τ U B) := by
  rw [rifkindViragDensity_def]; exact continuous_const.mul (continuous_rifkindViragWeight τ U hB)
theorem rifkindViragDensity_pos (τ U : ℝ) {B : ℝ → ℝ} (hB : Continuous B) (t : ℝ) :
    0 < rifkindViragDensity τ U B t := by
  rw [rifkindViragDensity_apply]
  exact mul_pos (inv_pos.mpr (rifkindViragNormConst_pos τ U hB)) (rifkindViragWeight_pos τ U B t)
theorem setIntegral_rifkindViragDensity_Icc (τ U : ℝ) {B : ℝ → ℝ} (hB : Continuous B) :
    ∫ t in Set.Icc (0 : ℝ) 1, rifkindViragDensity τ U B t = 1 := by
  rw [rifkindViragDensity_def, integral_const_mul, ← rifkindViragNormConst_def]
  exact inv_mul_cancel₀ (rifkindViragNormConst_pos τ U hB).ne'
end Papers.arxiv_2406_07035
