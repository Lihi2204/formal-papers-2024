module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   potentials in Wigner-Dunkl quantum mechanics", arXiv:2401.04586 (v1),
   https://arxiv.org/abs/2401.04586. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Symmetrizable Tridiagonal Spectra and Radial Sturm Oscillation Theory

Finite-dimensional Jacobi/tridiagonal spectral theorem for polynomial operators and Sturm
nodal-count oscillation theory on `(0, ∞)` for radial QES problems, under standard Lean axioms.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Polynomial Topology
namespace Papers.arxiv_2401_04586
open Polynomial (C X)

/-! ### Part 1: Symmetrizable Unreduced Tridiagonal Operator Spectrum -/

private lemma sum_fin_dite_unique {n : ℕ} {M : Type*} [AddCommMonoid M] (p : Fin (n + 1) → Prop)
    [DecidablePred p] (f : ∀ j : Fin (n + 1), p j → M) (k : Fin (n + 1)) (hk : p k)
    (hu : ∀ j, p j → j = k) : (∑ j : Fin (n + 1), if h : p j then f j h else 0) = f k hk := by
  rw [Finset.sum_eq_single k (fun j _ hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd (hu j h) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h)]; split_ifs; rfl
private lemma symTridiag_sum_col {n : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (j : Fin (n + 1)) (g : Fin (n + 1) → ℝ → M) (hg0 : ∀ i, g i 0 = 0) :
    (∑ i : Fin (n + 1), g i (Matrix.symTridiag (n + 1) a b i j)) =
      (if h : 0 < j.1 then g ⟨j.1 - 1, by omega⟩ (b ⟨j.1 - 1, by omega⟩) else 0) + g j (a j) +
        (if h : j.1 < n then g ⟨j.1 + 1, by omega⟩ (b ⟨j.1, h⟩) else 0) := by
  have hterm (i : Fin (n + 1)) : g i (Matrix.symTridiag (n + 1) a b i j) =
      (if h : i.1 + 1 = j.1 then g i (b ⟨i.1, by omega⟩) else 0) + (if i = j then g i (a i)
        else 0) + (if h : j.1 + 1 = i.1 then g i (b ⟨j.1, by omega⟩) else 0) := by
    rw [Matrix.symTridiag_def, Matrix.of_apply]; by_cases hij : i = j; · subst hij; simp
    by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;>
      simp only [hij, h1, h2, ↓reduceIte, ↓reduceDIte, hg0, add_zero, zero_add]; omega
  simp_rw [hterm, Finset.sum_add_distrib,
    show (∑ i : Fin (n + 1), if i = j then g i (a i) else 0) = g j (a j) by simp]
  congr 1
  · congr 1; split_ifs with h
    · exact sum_fin_dite_unique (fun i : Fin (n + 1) ↦ i.1 + 1 = j.1) _ ⟨j.1 - 1, by omega⟩
        (by dsimp; omega) fun _ hi ↦ Fin.ext (by dsimp at hi ⊢; omega)
    · exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega
  · split_ifs with h
    · exact sum_fin_dite_unique (fun i : Fin (n + 1) ↦ j.1 + 1 = i.1) _ ⟨j.1 + 1, by omega⟩ rfl
        fun _ hi ↦ Fin.ext hi.symm
    · exact Finset.sum_eq_zero fun i _ ↦ dite_eq_right_iff.mpr fun _ ↦ by have := i.2; omega
private lemma symTridiag_mulVec_apply {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : (Matrix.symTridiag (n + 1) a b *ᵥ v) i =
      (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0) + a i * v i +
        (if h : i.1 < n then b ⟨i.1, h⟩ * v ⟨i.1 + 1, by omega⟩ else 0) := by
  have htr : ∀ j, Matrix.symTridiag (n + 1) a b i j = Matrix.symTridiag (n + 1) a b j i :=
    fun j ↦ congrArg (fun M : Matrix _ _ ℝ ↦ M j i) (Matrix.symTridiag_transpose a b)
  rw [Matrix.mulVec, dotProduct]; simp_rw [htr]
  exact symTridiag_sum_col a b i (fun j x ↦ x * v j) fun _ ↦ zero_mul _

/-- Any nonzero eigenvector of an unreduced real symmetric tridiagonal matrix has nonzero head. -/
theorem symTridiag_eigenvector_head_ne_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (hb : ∀ j : Fin n, b j ≠ 0) {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (heig : Matrix.symTridiag (n + 1) a b *ᵥ v = μ • v) : v 0 ≠ 0 := fun hv0 ↦ by
  have hzero : ∀ (k : ℕ) (hk : k ≤ n), v ⟨k, by omega⟩ = 0 := fun k ↦ Nat.strong_induction_on k
    fun k ih hk ↦ by
      rcases k with _ | k; · exact hv0
      have hrow := congrFun heig ⟨k, by omega⟩; rw [symTridiag_mulVec_apply] at hrow
      dsimp only at hrow; have hvk := ih k (Nat.lt_succ_self k) (by omega)
      split_ifs at hrow <;> try omega
      all_goals try rw [ih (k - 1) (by omega) (by omega), mul_zero] at hrow
      all_goals
        simp only [Pi.smul_apply, smul_eq_mul, hvk, mul_zero, zero_add] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hb ⟨k, by omega⟩)
  exact hv (funext fun i ↦ hzero i.1 (by omega))

/-- Any nonzero eigenvector of an unreduced real symmetric tridiagonal matrix has nonzero tail. -/
theorem symTridiag_eigenvector_last_ne_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (hb : ∀ j : Fin n, b j ≠ 0) {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (heig : Matrix.symTridiag (n + 1) a b *ᵥ v = μ • v) :
    v ⟨n, Nat.lt_succ_self n⟩ ≠ 0 := fun hvn ↦ by
  have hzero : ∀ (k : ℕ) (hk : k ≤ n), v ⟨n - k, by omega⟩ = 0 := fun k ↦ Nat.strong_induction_on k
    fun k ih hk ↦ by
      rcases k with _ | k; · exact hvn
      have hrow := congrFun heig ⟨n - k, by omega⟩; rw [symTridiag_mulVec_apply] at hrow
      dsimp only at hrow; have hvk := ih k (Nat.lt_succ_self k) (by omega)
      split_ifs at hrow <;> try omega
      all_goals try rw [show (⟨n - k + 1, by omega⟩ : Fin (n + 1)) = ⟨n - (k - 1), by omega⟩
        from Fin.ext (by dsimp; omega), ih (k - 1) (by omega) (by omega), mul_zero] at hrow
      all_goals
        simp only [Pi.smul_apply, smul_eq_mul, hvk, mul_zero, add_zero] at hrow
        rw [show (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) = ⟨n - k - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]; exact (mul_eq_zero.mp hrow).resolve_left (hb _)
  exact hv (funext fun i ↦ (congrArg v (Fin.ext (by dsimp; omega))).trans (hzero (n - i.1) (by
    omega)))

private lemma eigenvectorBasis_ofLp_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsHermitian) (i : Fin n) : (hJ.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦
  zero_ne_one <| by
    have h1 := hJ.eigenvectorBasis.norm_eq_one i
    rwa [show hJ.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 (by simpa using h0),
      norm_zero] at h1
private lemma eigenbasis_rev_mulVec {n : ℕ} {J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hJ : J.IsHermitian) (k : Fin (n + 1)) :
    let i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
      (Fin.cast (Fintype.card_fin _).symm k).rev
    J *ᵥ (hJ.eigenvectorBasis i).ofLp = hJ.eigenvaluesInc
      (Fin.cast (Fintype.card_fin _).symm k) • (hJ.eigenvectorBasis i).ofLp := by
  intro i; have hmv := hJ.mulVec_eigenvectorBasis i
  rwa [show hJ.eigenvalues i = hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin _).symm k)
    from by simp [i, hJ.eigenvalues_apply_equivOfCardEq, hJ.eigenvaluesInc_def]] at hmv

/-- Ascending eigenvalues of an unreduced real symmetric tridiagonal matrix are strictly mono. -/
theorem strictMono_eigenvaluesInc_of_offDiag_ne_zero {n : ℕ} (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (hb : ∀ j : Fin n, b j ≠ 0) :
    StrictMono (Matrix.isHermitian_symTridiag (n + 1) a b).eigenvaluesInc := by
  set J := Matrix.symTridiag (n + 1) a b; set hJ := Matrix.isHermitian_symTridiag (n + 1) a b
  refine hJ.eigenvaluesInc_mono.strictMono_of_injective fun i j hij ↦ ?_; by_contra hne
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
  let u₁ := hJ.eigenvectorBasis (e i.rev); let u₂ := hJ.eigenvectorBasis (e j.rev)
  have heig₁ : J *ᵥ u₁.ofLp = hJ.eigenvaluesInc i • u₁.ofLp := by
    simpa [u₁, e] using eigenbasis_rev_mulVec hJ (Fin.cast (Fintype.card_fin _) i)
  have heig₂ : J *ᵥ u₂.ofLp = hJ.eigenvaluesInc j • u₂.ofLp := by
    simpa [u₂, e] using eigenbasis_rev_mulVec hJ (Fin.cast (Fintype.card_fin _) j)
  let wEucl : EuclideanSpace ℝ (Fin (n + 1)) := u₂.ofLp 0 • u₁ - u₁.ofLp 0 • u₂
  have hw_ne : wEucl.ofLp ≠ 0 := fun h0 ↦ by
    have h11 : ⟪u₁, u₁⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hJ.eigenvectorBasis.orthonormal.1 (e i.rev), one_pow]
    have h12 : ⟪u₁, u₂⟫_ℝ = 0 :=
      hJ.eigenvectorBasis.orthonormal.2 fun h ↦ hne (Fin.rev_inj.mp (e.injective h))
    have hinn : ⟪u₁, wEucl⟫_ℝ = u₂.ofLp 0 := by
      simp only [wEucl, inner_sub_right, inner_smul_right, h11, h12, mul_one, mul_zero, sub_zero]
    rw [show wEucl = 0 from WithLp.ofLp_injective 2 (by simpa using h0), inner_zero_right] at hinn
    exact symTridiag_eigenvector_head_ne_zero a b hb
      (eigenvectorBasis_ofLp_ne_zero hJ (e j.rev)) heig₂ hinn.symm
  have hw_eig : J *ᵥ wEucl.ofLp = hJ.eigenvaluesInc i • wEucl.ofLp := by
    simp only [wEucl, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      heig₁, heig₂, ← hij]; module
  exact symTridiag_eigenvector_head_ne_zero a b hb hw_ne hw_eig
    (by change u₂.ofLp 0 * u₁.ofLp 0 - u₁.ofLp 0 * u₂.ofLp 0 = 0; ring)

private noncomputable def diagScale (sub sup : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 | j + 1 => diagScale sub sup j * Real.sqrt (sub j / sup (j + 1))
private lemma diagScale_pos {n : ℕ} {sub sup : ℕ → ℝ} (hsub : ∀ j < n, sub j < 0)
    (hsup : ∀ j < n, sup (j + 1) < 0) : ∀ j ≤ n, 0 < diagScale sub sup j
  | 0, _ => by simp [diagScale]
  | k + 1, _ => mul_pos (diagScale_pos hsub hsup k (by omega)) (Real.sqrt_pos.mpr
      (div_pos_of_neg_of_neg (hsub k (by omega)) (hsup k (by omega))))
private lemma diagScale_mul_sub {n : ℕ} {sub sup : ℕ → ℝ} (hsub : ∀ j < n, sub j < 0)
    (hsup : ∀ j < n, sup (j + 1) < 0) {k : ℕ} (hk : k < n) : diagScale sub sup (k + 1) *
      (-Real.sqrt (sub k * sup (k + 1))) = diagScale sub sup k * sub k := by
  have hs := hsub k hk; have ht := hsup k hk
  rw [diagScale, mul_assoc, mul_neg, ← Real.sqrt_mul (div_pos_of_neg_of_neg hs ht).le, show
    sub k / sup (k + 1) * (sub k * sup (k + 1)) = (-sub k) ^ 2 by field_simp [ht.ne],
    Real.sqrt_sq (by linarith)]; ring
private lemma diagScale_mul_sup {n : ℕ} {sub sup : ℕ → ℝ} (hsub : ∀ j < n, sub j < 0)
    (hsup : ∀ j < n, sup (j + 1) < 0) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) : diagScale sub sup
      (k - 1) * (-Real.sqrt (sub (k - 1) * sup k)) = diagScale sub sup k * sup k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have hs := hsub m (by omega); have ht := hsup m (by omega)
  rw [Nat.succ_sub_one, diagScale, mul_assoc]; congr 1; symm
  conv_lhs => arg 2; rw [show sup (m + 1) = -Real.sqrt (sup (m + 1) ^ 2) by
    rw [Real.sqrt_sq_eq_abs, abs_of_neg ht]; ring]
  rw [mul_neg, ← Real.sqrt_mul (div_pos_of_neg_of_neg hs ht).le, show
    sub m / sup (m + 1) * sup (m + 1) ^ 2 = sub m * sup (m + 1) by field_simp [ht.ne]]
private noncomputable def polyOfVec (n : ℕ) (d : ℕ → ℝ) (v : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (n + 1), C (d j.1 * v j) * X ^ j.1
private lemma polyOfVec_coeff {n : ℕ} (d : ℕ → ℝ) (v : Fin (n + 1) → ℝ) (k : ℕ) :
    (polyOfVec n d v).coeff k = if hk : k ≤ n then d k * v ⟨k, by omega⟩ else 0 := by
  rw [polyOfVec, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; split_ifs with hk
  · exact sum_fin_dite_unique (fun j : Fin (n + 1) ↦ k = j.1) _ ⟨k, by omega⟩ rfl fun _ h ↦
      Fin.ext h.symm
  · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
private lemma polyOfVec_smul {n : ℕ} (d : ℕ → ℝ) (c : ℝ) (v : Fin (n + 1) → ℝ) :
    polyOfVec n d (c • v) = C c * polyOfVec n d v := by
  simp only [polyOfVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_assoc (C c), ← map_mul, show d j.1 * (c * v j) = c * (d j.1 * v j) by ring]
private lemma polyOp_polyOfVec {n : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ[X]) (sub diag sup : ℕ → ℝ)
    (hact : ∀ j ≤ n, L (X ^ j) =
      C (sub j) * X ^ (j + 1) + C (diag j) * X ^ j + C (sup j) * X ^ (j - 1))
    (hsub_n : sub n = 0) (hsup_0 : sup 0 = 0) (hsub_neg : ∀ j < n, sub j < 0)
    (hsup_neg : ∀ j < n, sup (j + 1) < 0) (v : Fin (n + 1) → ℝ) :
    L (polyOfVec n (diagScale sub sup) v) = polyOfVec n (diagScale sub sup) (Matrix.symTridiag
      (n + 1) (fun k ↦ diag k.1) (fun k ↦ -Real.sqrt (sub k.1 * sup (k.1 + 1))) *ᵥ v) := by
  set d := diagScale sub sup; let a : Fin (n + 1) → ℝ := fun k ↦ diag k.1
  let b : Fin n → ℝ := fun k ↦ -Real.sqrt (sub k.1 * sup (k.1 + 1))
  let J := Matrix.symTridiag (n + 1) a b; change L (polyOfVec n d v) = polyOfVec n d (J *ᵥ v)
  have hrhs : polyOfVec n d (J *ᵥ v) = ∑ j : Fin (n + 1), v j • ∑ i : Fin (n + 1),
      C (d i.1 * J i j) * X ^ i.1 := by
    rw [polyOfVec]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show d i.1 * (J i j * v j) =
      v j * (d i.1 * J i j) by ring, map_mul, mul_assoc, ← Polynomial.smul_eq_C_mul]
  rw [polyOfVec, map_sum, hrhs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, hact j.1 (by omega), mul_comm (d j.1), mul_smul]
  refine congrArg (v j • ·) ?_
  rw [symTridiag_sum_col a b j (fun i x ↦ C (d i.1 * x) * X ^ i.1) (fun _ ↦ by simp)]
  have h1 : (if h : j.1 < n then C (d (j.1 + 1) * b ⟨j.1, h⟩) * X ^ (j.1 + 1) else 0) =
      C (d j.1 * sub j.1) * X ^ (j.1 + 1) := by
    split_ifs with hkn; · rw [diagScale_mul_sub hsub_neg hsup_neg hkn]
    · rw [show j.1 = n by omega, hsub_n, mul_zero, map_zero, zero_mul]
  have h2 : (if h : 0 < j.1 then C (d (j.1 - 1) * b ⟨j.1 - 1, by omega⟩) * X ^ (j.1 - 1)
      else 0) = C (d j.1 * sup j.1) * X ^ (j.1 - 1) := by
    split_ifs with hj0
    · rw [show d (j.1 - 1) * b ⟨j.1 - 1, by omega⟩ = d j.1 * sup j.1 from by
        simpa [b, Nat.sub_add_cancel hj0] using diagScale_mul_sup hsub_neg hsup_neg hj0 (by omega)]
    · rw [show j.1 = 0 by omega, hsup_0, mul_zero, map_zero, zero_mul]
  rw [h1, h2]; dsimp [a]; simp only [smul_add, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  abel
private lemma symTridiag_eigen_mem_range {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    {w : Fin (n + 1) → ℝ} (hw : w ≠ 0) {E : ℝ}
    (hJw : Matrix.symTridiag (n + 1) a b *ᵥ w = E • w) :
    ∃ k : Fin (n + 1), (Matrix.isHermitian_symTridiag (n + 1) a b).eigenvaluesInc
      (Fin.cast (Fintype.card_fin _).symm k) = E := by
  let J := Matrix.symTridiag (n + 1) a b; let hJ := Matrix.isHermitian_symTridiag (n + 1) a b
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
  let wEucl : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 w; by_contra hnone; push Not at hnone
  have horth (i : Fin (n + 1)) : ⟪hJ.eigenvectorBasis i, wEucl⟫_ℝ = 0 := by
    let k : Fin (n + 1) := Fin.cast (Fintype.card_fin _) (e.symm i).rev
    have hlam_eq : hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin _).symm k) = hJ.eigenvalues i :=
      by simp only [k, hJ.eigenvaluesInc_def, Fin.cast_cast, Fin.cast_eq_self, Fin.rev_rev]
         rw [← hJ.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
    have hi_ne : hJ.eigenvalues i ≠ E := by simpa [hlam_eq] using hnone k
    have hJu : J.toEuclideanLin (hJ.eigenvectorBasis i) = hJ.eigenvalues i •
        hJ.eigenvectorBasis i := WithLp.ofLp_injective 2 (by
      simpa [Matrix.toEuclideanLin] using hJ.mulVec_eigenvectorBasis i)
    have hJw' : J.toEuclideanLin wEucl = E • wEucl :=
      WithLp.ofLp_injective 2 (by simpa [wEucl, Matrix.toEuclideanLin] using hJw)
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hJ) (hJ.eigenvectorBasis i) wEucl
    rw [hJu, hJw', inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
    exact (mul_eq_zero.mp (by linarith : (hJ.eigenvalues i - E) *
      ⟪hJ.eigenvectorBasis i, wEucl⟫_ℝ = 0)).resolve_left (sub_ne_zero.mpr hi_ne)
  have hrepr : hJ.eigenvectorBasis.repr wEucl = 0 := by
    ext i; rw [hJ.eigenvectorBasis.repr_apply_apply, horth i]; rfl
  have hw0 := hJ.eigenvectorBasis.repr.injective (hrepr.trans (map_zero _).symm)
  exact hw (by simpa [wEucl] using congrArg WithLp.ofLp hw0)

/-- Diagonalization of a symmetrizable unreduced tridiagonal polynomial operator on `ℝ[X]` of
degree `≤ n` with strictly increasing eigenvalues and monic nonvanishing-at-`0` polynomials. -/
theorem exists_strictMono_monic_eigenvalues_polyOp {n : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ[X])
    (sub diag sup : ℕ → ℝ) (hact : ∀ j ≤ n, L (X ^ j) =
      C (sub j) * X ^ (j + 1) + C (diag j) * X ^ j + C (sup j) * X ^ (j - 1))
    (hsub_n : sub n = 0) (hsup_0 : sup 0 = 0) (hsub_neg : ∀ j < n, sub j < 0)
    (hsup_neg : ∀ j < n, sup (j + 1) < 0) :
    ∃ (lam : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]), StrictMono lam ∧
      (∀ k, (p k).Monic ∧ (p k).natDegree = n ∧ (p k).eval 0 ≠ 0) ∧
      (∀ k, L (p k) = C (lam k) * p k) ∧
      (∀ E : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n → L q = C E * q → ∃ k, lam k = E) := by
  let d := diagScale sub sup; have hd_pos : ∀ j ≤ n, 0 < d j := diagScale_pos hsub_neg hsup_neg
  let a : Fin (n + 1) → ℝ := fun k ↦ diag k.1
  let b : Fin n → ℝ := fun k ↦ -Real.sqrt (sub k.1 * sup (k.1 + 1))
  have hb_ne : ∀ j : Fin n, b j ≠ 0 := fun j ↦ neg_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (hsub_neg j.1 j.2) (hsup_neg j.1 j.2))).ne'
  let J := Matrix.symTridiag (n + 1) a b; let hJ := Matrix.isHermitian_symTridiag (n + 1) a b
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
  let lam (k : Fin (n + 1)) := hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin _).symm k)
  let uVec (k : Fin (n + 1)) :=
    (hJ.eigenvectorBasis (e (Fin.cast (Fintype.card_fin _).symm k).rev)).ofLp
  let vVec (k : Fin (n + 1)) := (1 / (d n * uVec k ⟨n, Nat.lt_succ_self n⟩)) • uVec k
  let p (k : Fin (n + 1)) := polyOfVec n d (vVec k)
  refine ⟨lam, p, fun _ _ hk ↦ strictMono_eigenvaluesInc_of_offDiag_ne_zero a b hb_ne hk,
      fun k ↦ ?_, fun k ↦ ?_, fun E q hq_ne hq_deg hq_eig ↦ ?_⟩
  · have hu_eig := eigenbasis_rev_mulVec hJ k
    have hu_ne := eigenvectorBasis_ofLp_ne_zero hJ (e (Fin.cast (Fintype.card_fin _).symm k).rev)
    have hun := symTridiag_eigenvector_last_ne_zero a b hb_ne hu_ne hu_eig
    have hu0 := symTridiag_eigenvector_head_ne_zero a b hb_ne hu_ne hu_eig
    have hcn : (p k).coeff n = 1 := by
      simp only [p, polyOfVec_coeff, le_rfl, reduceDIte, vVec, uVec, Pi.smul_apply, smul_eq_mul]
      field_simp [(hd_pos n le_rfl).ne', hun]
    have hdeg : (p k).natDegree = n := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        fun m _ ↦ by simp [p, polyOfVec_coeff, show ¬ m ≤ n by omega])
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcn], hdeg, ?_⟩
    simp only [← Polynomial.coeff_zero_eq_eval_zero, p, polyOfVec_coeff, Nat.zero_le, reduceDIte]
    exact mul_ne_zero (hd_pos 0 (Nat.zero_le n)).ne'
      (mul_ne_zero (one_div_ne_zero (mul_ne_zero (hd_pos n le_rfl).ne' hun)) hu0)
  · have hv_eig : J *ᵥ vVec k = lam k • vVec k := by
      dsimp only [vVec]; rw [Matrix.mulVec_smul, eigenbasis_rev_mulVec hJ k, smul_comm]
    rw [polyOp_polyOfVec L sub diag sup hact hsub_n hsup_0 hsub_neg hsup_neg (vVec k)]
    exact congrArg (polyOfVec n d) hv_eig |>.trans (polyOfVec_smul d (lam k) (vVec k))
  · let w : Fin (n + 1) → ℝ := fun j ↦ q.coeff j.1 / d j.1
    have hq_eq : q = polyOfVec n d w := by
      ext m; rw [polyOfVec_coeff]; split_ifs with hm
      · simp [w, mul_div_cancel₀ _ (hd_pos m hm).ne']
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hJw : J *ᵥ w = E • w := by
      have hop := polyOp_polyOfVec L sub diag sup hact hsub_n hsup_0 hsub_neg hsup_neg w
      change L (polyOfVec n d w) = polyOfVec n d (J *ᵥ w) at hop
      have hpoly : polyOfVec n d (J *ᵥ w) = polyOfVec n d (E • w) := by
        rw [← hop, ← hq_eq, hq_eig, hq_eq, polyOfVec_smul]
      ext j; have hcf := congrArg (fun r : ℝ[X] ↦ r.coeff j.1) hpoly
      simp only [polyOfVec_coeff, show j.1 ≤ n by omega, reduceDIte] at hcf
      exact mul_left_cancel₀ (hd_pos j.1 (by omega)).ne' hcf
    exact symTridiag_eigen_mem_range a b (fun h0 ↦ hq_ne (by simp [hq_eq, polyOfVec, h0])) hJw

/-- Strictly increasing eigenvalue spectrum for a symmetrizable unreduced tridiagonal operator. -/
theorem exists_strictMono_eigenvalues_polyOp {n : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ[X])
    (sub diag sup : ℕ → ℝ) (hact : ∀ j ≤ n, L (X ^ j) =
      C (sub j) * X ^ (j + 1) + C (diag j) * X ^ j + C (sup j) * X ^ (j - 1))
    (hsub_n : sub n = 0) (hsup_0 : sup 0 = 0) (hsub_neg : ∀ j < n, sub j < 0)
    (hsup_neg : ∀ j < n, sup (j + 1) < 0) :
    ∃ (lam : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]), StrictMono lam ∧
      (∀ k, (p k).natDegree = n) ∧ (∀ k, L (p k) = C (lam k) * p k) ∧
      (∀ E : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n → L q = C E * q → ∃ k, lam k = E) :=
  let ⟨lam, p, hm, hmk, he, hu⟩ := exists_strictMono_monic_eigenvalues_polyOp L sub diag sup hact
    hsub_n hsup_0 hsub_neg hsup_neg; ⟨lam, p, hm, fun k ↦ (hmk k).2.1, he, hu⟩

/-- Strictly decreasing eigenvalue spectrum for a symmetrizable unreduced tridiagonal operator. -/
theorem exists_strictAnti_eigenvalues_polyOp {n : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ[X])
    (sub diag sup : ℕ → ℝ) (hact : ∀ j ≤ n, L (X ^ j) =
      C (sub j) * X ^ (j + 1) + C (diag j) * X ^ j + C (sup j) * X ^ (j - 1))
    (hsub_n : sub n = 0) (hsup_0 : sup 0 = 0) (hsub_neg : ∀ j < n, sub j < 0)
    (hsup_neg : ∀ j < n, sup (j + 1) < 0) :
    ∃ (lam : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]), StrictAnti lam ∧
      (∀ k, (p k).natDegree = n) ∧ (∀ k, L (p k) = C (lam k) * p k) ∧
      (∀ E : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n → L q = C E * q → ∃ k, lam k = E) := by
  obtain ⟨lam, p, hm, hmk, he, hu⟩ := exists_strictMono_monic_eigenvalues_polyOp L sub diag sup
    hact hsub_n hsup_0 hsub_neg hsup_neg
  refine ⟨fun k ↦ lam k.rev, fun k ↦ p k.rev, fun _ _ hij ↦ hm (Fin.rev_lt_rev.mpr hij),
    fun k ↦ (hmk k.rev).2.1, fun k ↦ he k.rev, fun E q hq0 hqdeg hqeig ↦ ?_⟩
  obtain ⟨k, hk⟩ := hu E q hq0 hqdeg hqeig; exact ⟨k.rev, by simpa only [Fin.rev_rev] using hk⟩

/-! ### Part 2: Radial Sturm Comparison and Nodal Counting on `(0, ∞)` -/

private lemma contDiffOn_hasDerivAt_twice {φ : ℝ → ℝ} (hc : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt φ (deriv φ r) r ∧ HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
  ⟨((hc.of_le (by norm_num)).differentiableOn_one.differentiableAt
    (isOpen_Ioi.mem_nhds hr)).hasDerivAt, ((hc.deriv_of_isOpen isOpen_Ioi (m := 1)
    (by norm_num)).differentiableOn_one.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt⟩
private lemma wronskian_strictMonoOn {φ₁ φ₂ V₁ V₂ : ℝ → ℝ} {D U : Set ℝ} (hD : Convex ℝ D)
    (hsub : D ⊆ Set.Ioi 0) (hDU : interior D ⊆ U) (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0))
    (hc₂ : ContDiffOn ℝ 2 φ₂ (Set.Ioi 0))
    (hode₁ : ∀ r ∈ U, -deriv (deriv φ₁) r + V₁ r * φ₁ r = 0)
    (hode₂ : ∀ r ∈ U, -deriv (deriv φ₂) r + V₂ r * φ₂ r = 0) (hV : ∀ r ∈ U, V₂ r < V₁ r)
    (hφ₁ : ∀ r ∈ U, 0 < φ₁ r) (hφ₂ : ∀ r ∈ U, 0 < φ₂ r) :
    StrictMonoOn (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) D := by
  refine strictMonoOn_of_deriv_pos hD ((((hc₁.deriv_of_isOpen isOpen_Ioi (m := 1)
    (by norm_num)).continuousOn.mul hc₂.continuousOn).sub (hc₁.continuousOn.mul
    (hc₂.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).continuousOn)).mono hsub) fun r hr ↦ ?_
  obtain ⟨hd₁, hdd₁⟩ := contDiffOn_hasDerivAt_twice hc₁ (hsub (interior_subset hr))
  obtain ⟨hd₂, hdd₂⟩ := contDiffOn_hasDerivAt_twice hc₂ (hsub (interior_subset hr))
  have hW : HasDerivAt (fun t ↦ deriv φ₁ t * φ₂ t - φ₁ t * deriv φ₂ t) _ r :=
    (hdd₁.mul hd₂).sub (hd₁.mul hdd₂)
  rw [hW.deriv, show deriv (deriv φ₁) r = V₁ r * φ₁ r by linarith [hode₁ r (hDU hr)],
    show deriv (deriv φ₂) r = V₂ r * φ₂ r by linarith [hode₂ r (hDU hr)], show V₁ r * φ₁ r * φ₂ r +
      deriv φ₁ r * deriv φ₂ r - (deriv φ₁ r * deriv φ₂ r + φ₁ r * (V₂ r * φ₂ r)) =
      (V₁ r - V₂ r) * φ₁ r * φ₂ r by ring]
  exact mul_pos (mul_pos (sub_pos.mpr (hV r (hDU hr))) (hφ₁ r (hDU hr))) (hφ₂ r (hDU hr))
private lemma wronskian_at_dirichlet_left {φ₁ φ₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0)) (ha0 : 0 < a) (ha₁ : φ₁ a = 0) (ha₂ : 0 ≤ φ₂ a)
    (hφ₁ : ∀ r ∈ Set.Ioo a b, 0 < φ₁ r) : 0 ≤ deriv φ₁ a * φ₂ a - φ₁ a * deriv φ₂ a := by
  rw [ha₁, zero_mul, sub_zero]
  refine mul_nonneg (ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (Set.notMem_Ioi.mpr le_rfl)).mp (contDiffOn_hasDerivAt_twice hc₁ ha0).1.hasDerivWithinAt)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun r hr ↦ ?_)) ha₂
  rw [slope_def_field, ha₁, sub_zero]; exact div_nonneg (hφ₁ r hr).le (sub_pos.mpr hr.1).le
private lemma nonneg_of_strictMonoOn_nhdsGT {W : ℝ → ℝ} {D : Set ℝ} {c : ℝ}
    (hmono : StrictMonoOn W D) (hsub : Set.Ioc 0 c ⊆ D) (hc : 0 < c)
    (h0 : Filter.Tendsto W (𝓝[>] 0) (𝓝 0)) : 0 ≤ W c := le_of_tendsto h0 <|
  Filter.eventually_of_mem (Ioo_mem_nhdsGT hc) fun _ hr ↦
    (hmono (hsub ⟨hr.1, hr.2.le⟩) (hsub ⟨hc, le_rfl⟩) hr.2).le
private lemma nonpos_of_strictMonoOn_atTop {W : ℝ → ℝ} {D : Set ℝ} (c : ℝ)
    (hmono : StrictMonoOn W D) (hsub : Set.Ici c ⊆ D)
    (htop : Filter.Tendsto W Filter.atTop (𝓝 0)) : W c ≤ 0 := ge_of_tendsto htop <|
  Filter.eventually_of_mem (Filter.eventually_gt_atTop c) fun _ hr ↦
    (hmono (hsub le_rfl) (hsub hr.le) hr).le

/-- Sturm comparison on `(a, b) ⊆ (0, ∞)` with Dirichlet boundary at `b` and either Dirichlet
boundary at `a > 0` or vanishing Wronskian at `0⁺`. -/
theorem sturm_comparison_radial_bounded {φ₁ φ₂ V₁ V₂ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0)) (hc₂ : ContDiffOn ℝ 2 φ₂ (Set.Ioi 0))
    (hode₁ : ∀ r ∈ Set.Ioo a b, -deriv (deriv φ₁) r + V₁ r * φ₁ r = 0)
    (hode₂ : ∀ r ∈ Set.Ioo a b, -deriv (deriv φ₂) r + V₂ r * φ₂ r = 0)
    (hV : ∀ r ∈ Set.Ioo a b, V₂ r < V₁ r) (hφ₁_pos : ∀ r ∈ Set.Ioo a b, 0 < φ₁ r)
    (hφ₂_pos : ∀ r ∈ Set.Ioo a b, 0 < φ₂ r) (hb₁ : φ₁ b = 0) (hb₂ : 0 ≤ φ₂ b)
    (ha_bc : (0 < a ∧ φ₁ a = 0 ∧ 0 ≤ φ₂ a) ∨ (a = 0 ∧ Filter.Tendsto
      (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) (𝓝[>] 0) (𝓝 0))) : False := by
  have hdb : deriv φ₁ b ≤ 0 := le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (Set.notMem_Iio.mpr le_rfl)).mp (contDiffOn_hasDerivAt_twice hc₁
      (lt_of_le_of_lt ha hab)).1.hasDerivWithinAt) <|
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun r hr ↦ by
      rw [slope_def_field, hb₁, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hφ₁_pos r hr).le (sub_neg.mpr hr.2).le
  have hWb_le : deriv φ₁ b * φ₂ b - φ₁ b * deriv φ₂ b ≤ 0 := by
    rw [hb₁, zero_mul, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg hdb hb₂
  rcases ha_bc with ⟨ha_pos, ha₁, ha₂⟩ | ⟨rfl, hW₀⟩
  · have hW := wronskian_strictMonoOn (convex_Icc a b) (fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1)
      interior_Icc.subset hc₁ hc₂ hode₁ hode₂ hV hφ₁_pos hφ₂_pos
    linarith [wronskian_at_dirichlet_left hab hc₁ ha_pos ha₁ ha₂ hφ₁_pos,
      hW (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab]
  · have hW := wronskian_strictMonoOn (convex_Ioc 0 b) Set.Ioc_subset_Ioi_self
      interior_Ioc.subset hc₁ hc₂ hode₁ hode₂ hV hφ₁_pos hφ₂_pos
    linarith [nonneg_of_strictMonoOn_nhdsGT hW (fun _ hx ↦ ⟨hx.1, hx.2.trans (half_le_self
      hab.le)⟩) (half_pos hab) hW₀, hW ⟨half_pos hab, half_le_self hab.le⟩
      (Set.right_mem_Ioc.mpr hab) (half_lt_self hab)]

/-- Sturm comparison on `(a, ∞) ⊆ (0, ∞)` with vanishing Wronskian at `∞` and either Dirichlet
boundary at `a > 0` or vanishing Wronskian at `0⁺`. -/
theorem sturm_comparison_radial_unbounded {φ₁ φ₂ V₁ V₂ : ℝ → ℝ} {a : ℝ}
    (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0)) (hc₂ : ContDiffOn ℝ 2 φ₂ (Set.Ioi 0))
    (hode₁ : ∀ r ∈ Set.Ioi a, -deriv (deriv φ₁) r + V₁ r * φ₁ r = 0)
    (hode₂ : ∀ r ∈ Set.Ioi a, -deriv (deriv φ₂) r + V₂ r * φ₂ r = 0)
    (hV : ∀ r ∈ Set.Ioi a, V₂ r < V₁ r) (hφ₁_pos : ∀ r ∈ Set.Ioi a, 0 < φ₁ r)
    (hφ₂_pos : ∀ r ∈ Set.Ioi a, 0 < φ₂ r)
    (htop : Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) Filter.atTop (𝓝 0))
    (ha_bc : (0 < a ∧ φ₁ a = 0 ∧ 0 ≤ φ₂ a) ∨ (a = 0 ∧ Filter.Tendsto
      (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) (𝓝[>] 0) (𝓝 0))) : False := by
  rcases ha_bc with ⟨ha_pos, ha₁, ha₂⟩ | ⟨rfl, hW₀⟩
  · have hW := wronskian_strictMonoOn (convex_Ici a) (fun _ hx ↦ lt_of_lt_of_le ha_pos hx)
      interior_Ici.subset hc₁ hc₂ hode₁ hode₂ hV hφ₁_pos hφ₂_pos
    linarith [wronskian_at_dirichlet_left (lt_add_one a) hc₁ ha_pos ha₁ ha₂
        (fun r hr ↦ hφ₁_pos r hr.1), hW (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (by linarith)) (lt_add_one a),
      nonpos_of_strictMonoOn_atTop (a + 1) hW (fun _ hx ↦ le_trans (by linarith) hx) htop]
  · have hW := wronskian_strictMonoOn (convex_Ioi 0) Set.Subset.rfl
      interior_Ioi.subset hc₁ hc₂ hode₁ hode₂ hV hφ₁_pos hφ₂_pos
    linarith [nonneg_of_strictMonoOn_nhdsGT hW (fun _ hx ↦ hx.1) one_pos hW₀,
      nonpos_of_strictMonoOn_atTop (2 : ℝ) hW (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx) htop,
      hW (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
        (by norm_num : (1 : ℝ) < 2)]

/-- Finset of distinct positive real roots of a real polynomial. -/
noncomputable def posRootsFinset (p : ℝ[X]) : Finset ℝ :=
  @Finset.filter ℝ (0 < ·) (Classical.decPred _) p.roots.toFinset

/-- Number of distinct positive real roots of a real polynomial. -/
noncomputable def posRootsCount (p : ℝ[X]) : ℕ := (posRootsFinset p).card

/-- Definitional expansion of `posRootsFinset`. -/
theorem posRootsFinset_def (p : ℝ[X]) : posRootsFinset p =
    @Finset.filter ℝ (0 < ·) (Classical.decPred _) p.roots.toFinset := by rfl

/-- Definitional expansion of `posRootsCount`. -/
theorem posRootsCount_def (p : ℝ[X]) : posRootsCount p = (posRootsFinset p).card := by rfl

@[simp, grind =] theorem mem_posRootsFinset_iff {p : ℝ[X]} {r : ℝ} :
    r ∈ posRootsFinset p ↔ p ≠ 0 ∧ 0 < r ∧ p.IsRoot r := by
  classical
  simp [posRootsFinset, Polynomial.mem_roots', and_comm, and_left_comm]

@[simp] theorem posRootsFinset_zero : posRootsFinset (0 : ℝ[X]) = ∅ := by ext r; simp
@[simp] theorem posRootsCount_zero : posRootsCount (0 : ℝ[X]) = 0 := by simp [posRootsCount]

/-- The number of distinct positive roots of a polynomial is at most its degree. -/
theorem posRootsCount_le_natDegree (p : ℝ[X]) : posRootsCount p ≤ p.natDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans p.card_roots')

/-- Substituting `r ↦ r ^ 2` preserves the number of distinct positive real roots. -/
theorem posRootsCount_comp_sq (p : ℝ[X]) : posRootsCount (p.comp (X ^ 2)) = posRootsCount p := by
  by_cases hp : p = 0; · subst hp; simp
  have hcomp_ne : p.comp (X ^ 2) ≠ 0 := fun h0 ↦ (Polynomial.comp_eq_zero_iff.mp h0).elim
    hp fun ⟨_, h⟩ ↦ by simpa using congrArg Polynomial.natDegree h
  refine Finset.card_nbij' (· ^ 2) Real.sqrt (fun _ hr ↦ ?_) (fun _ hu ↦ ?_)
    (fun _ hr ↦ Real.sqrt_sq (mem_posRootsFinset_iff.mp hr).2.1.le)
    (fun _ hu ↦ Real.sq_sqrt (mem_posRootsFinset_iff.mp hu).2.1.le)
  · rcases mem_posRootsFinset_iff.mp hr with ⟨_, hr0, hrt⟩
    exact mem_posRootsFinset_iff.mpr ⟨hp, sq_pos_of_pos hr0, by simpa [Polynomial.IsRoot] using hrt⟩
  · rcases mem_posRootsFinset_iff.mp hu with ⟨_, hu0, hut⟩
    exact mem_posRootsFinset_iff.mpr ⟨hcomp_ne, Real.sqrt_pos.mpr hu0,
      by simpa [Polynomial.IsRoot, Real.sq_sqrt hu0.le] using hut⟩

private lemma sign_const_on_ordConnected_of_ne_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) (hne_s : s.Nonempty) (hcont : ContinuousOn f s)
    (hne : ∀ r ∈ s, f r ≠ 0) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ s, 0 < ε * f r := by
  obtain ⟨m, hm⟩ := hne_s
  have chk {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hfx : f x < 0) (hfy : 0 < f y) : False := by
    rcases le_total x y with h | h
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo h (hcont.mono (hs.out hx hy)) ⟨hfx, hfy⟩
      exact hne z (hs.out hx hy ⟨hz.1.le, hz.2.le⟩) hfz
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' h (hcont.mono (hs.out hy hx)) ⟨hfx, hfy⟩
      exact hne z (hs.out hy hx ⟨hz.1.le, hz.2.le⟩) hfz
  have hS {r} (hr : r ∈ s) : 0 < f m ↔ 0 < f r :=
    ⟨fun hp ↦ by by_contra h; exact chk hr hm (lt_of_le_of_ne (not_lt.mp h) (hne _ hr)) hp,
     fun hp ↦ by by_contra h; exact chk hm hr (lt_of_le_of_ne (not_lt.mp h) (hne _ hm)) hp⟩
  by_cases hp : 0 < f m; · exact ⟨1, Or.inl rfl, fun r hr ↦ by simpa using (hS hr).mp hp⟩
  exact ⟨-1, Or.inr rfl, fun r hr ↦ by
    linarith [lt_of_le_of_ne (not_lt.mp fun h ↦ hp ((hS hr).mpr h)) (hne r hr)]⟩
private lemma wronskian_smul_tendsto {φ₁ φ₂ : ℝ → ℝ} {l : Filter ℝ} (s₁ s₂ : ℝ)
    (h : Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) l (𝓝 0)) :
    Filter.Tendsto (fun r ↦ deriv (fun t ↦ s₁ * φ₁ t) r * (s₂ * φ₂ r) - (s₁ * φ₁ r) *
      deriv (fun t ↦ s₂ * φ₂ t) r) l (𝓝 0) := by
  rw [show (fun r ↦ deriv (fun t ↦ s₁ * φ₁ t) r * (s₂ * φ₂ r) - (s₁ * φ₁ r) * deriv (fun t ↦
    s₂ * φ₂ t) r) = fun r ↦ (s₁ * s₂) * (deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) from funext
    fun r ↦ by simp only [deriv_const_mul_field']; ring]; simpa using h.const_mul (s₁ * s₂)
private lemma ode_smul {φ V : ℝ → ℝ} (s : ℝ) {r : ℝ} (h : -deriv (deriv φ) r + V r * φ r = 0) :
    -deriv (deriv (fun t ↦ s * φ t)) r + V r * (s * φ r) = 0 := by
  rw [deriv_const_mul_field' (v := φ) s, deriv_const_mul_field']; linear_combination s * h
private lemma mul_nonneg_at_of_pos_on {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ContDiffOn ℝ 2 f (Set.Ioi 0)) {s : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝[>] a ∨ U ∈ 𝓝[<] a)
    (hf : ∀ r ∈ U, 0 < s * f r) : 0 ≤ s * f a := by
  have hc' := (hc.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ha)).tendsto.const_mul s
  rcases hU with hU | hU <;> exact ge_of_tendsto (hc'.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem hU fun _ hr ↦ (hf _ hr).le)
private lemma exists_root_in_Ioo_of_comparison {φ₁ φ₂ V₁ V₂ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0)) (hc₂ : ContDiffOn ℝ 2 φ₂ (Set.Ioi 0))
    (hode₁ : ∀ r > 0, -deriv (deriv φ₁) r + V₁ r * φ₁ r = 0)
    (hode₂ : ∀ r > 0, -deriv (deriv φ₂) r + V₂ r * φ₂ r = 0) (hV : ∀ r > 0, V₂ r < V₁ r)
    (hφ₁_ne : ∀ r ∈ Set.Ioo a b, φ₁ r ≠ 0) (hb₁ : φ₁ b = 0) (ha_bc : (0 < a ∧ φ₁ a = 0) ∨
      (a = 0 ∧ Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r)
        (𝓝[>] 0) (𝓝 0))) : ∃ y ∈ Set.Ioo a b, φ₂ y = 0 := by
  by_contra hno; push Not at hno
  obtain ⟨s₁, _, hs₁⟩ := sign_const_on_ordConnected_of_ne_zero Set.ordConnected_Ioo ⟨(a + b) / 2,
    by linarith, by linarith⟩ (hc₁.continuousOn.mono fun _ hx ↦ lt_of_le_of_lt ha hx.1) hφ₁_ne
  obtain ⟨s₂, _, hs₂⟩ := sign_const_on_ordConnected_of_ne_zero Set.ordConnected_Ioo ⟨(a + b) / 2,
    by linarith, by linarith⟩ (hc₂.continuousOn.mono fun _ hx ↦ lt_of_le_of_lt ha hx.1) hno
  exact sturm_comparison_radial_bounded ha hab (contDiffOn_const.mul hc₁) (contDiffOn_const.mul
    hc₂) (fun r hr ↦ ode_smul s₁ (hode₁ r (lt_of_le_of_lt ha hr.1))) (fun r hr ↦ ode_smul s₂
    (hode₂ r (lt_of_le_of_lt ha hr.1))) (fun r hr ↦ hV r (lt_of_le_of_lt ha hr.1)) hs₁ hs₂
    (by simp [hb₁]) (mul_nonneg_at_of_pos_on (lt_of_le_of_lt ha hab) hc₂
    (Or.inr (Ioo_mem_nhdsLT hab)) hs₂) (ha_bc.elim (fun ⟨h0, h1⟩ ↦ Or.inl ⟨h0, by simp [h1],
    mul_nonneg_at_of_pos_on h0 hc₂ (Or.inl (Ioo_mem_nhdsGT hab)) hs₂⟩) fun ⟨h0, hW₀⟩ ↦ by
    subst h0; exact Or.inr ⟨rfl, wronskian_smul_tendsto s₁ s₂ hW₀⟩)
private lemma exists_root_in_Ioi_of_comparison {φ₁ φ₂ V₁ V₂ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0)) (hc₂ : ContDiffOn ℝ 2 φ₂ (Set.Ioi 0))
    (hode₁ : ∀ r > 0, -deriv (deriv φ₁) r + V₁ r * φ₁ r = 0)
    (hode₂ : ∀ r > 0, -deriv (deriv φ₂) r + V₂ r * φ₂ r = 0) (hV : ∀ r > 0, V₂ r < V₁ r)
    (hφ₁_ne : ∀ r ∈ Set.Ioi a, φ₁ r ≠ 0) (htop : Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r -
      φ₁ r * deriv φ₂ r) Filter.atTop (𝓝 0)) (ha_bc : (0 < a ∧ φ₁ a = 0) ∨ (a = 0 ∧
      Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) (𝓝[>] 0) (𝓝 0))) :
    ∃ y ∈ Set.Ioi a, φ₂ y = 0 := by
  by_contra hno; push Not at hno
  obtain ⟨s₁, _, hs₁⟩ := sign_const_on_ordConnected_of_ne_zero Set.ordConnected_Ioi ⟨a + 1,
    lt_add_one a⟩ (hc₁.continuousOn.mono fun _ hx ↦ lt_of_le_of_lt ha hx) hφ₁_ne
  obtain ⟨s₂, _, hs₂⟩ := sign_const_on_ordConnected_of_ne_zero Set.ordConnected_Ioi ⟨a + 1,
    lt_add_one a⟩ (hc₂.continuousOn.mono fun _ hx ↦ lt_of_le_of_lt ha hx) hno
  exact sturm_comparison_radial_unbounded (contDiffOn_const.mul hc₁) (contDiffOn_const.mul hc₂)
    (fun r hr ↦ ode_smul s₁ (hode₁ r (lt_of_le_of_lt ha hr))) (fun r hr ↦ ode_smul s₂
    (hode₂ r (lt_of_le_of_lt ha hr))) (fun r hr ↦ hV r (lt_of_le_of_lt ha hr)) hs₁ hs₂
    (wronskian_smul_tendsto s₁ s₂ htop) (ha_bc.elim (fun ⟨h0, h1⟩ ↦ Or.inl ⟨h0, by simp [h1],
    mul_nonneg_at_of_pos_on h0 hc₂ (Or.inl self_mem_nhdsWithin) hs₂⟩) fun ⟨h0, hW₀⟩ ↦ by
    subst h0; exact Or.inr ⟨rfl, wronskian_smul_tendsto s₁ s₂ hW₀⟩)

/-- Sturm oscillation theorem on `(0, ∞)`: `φ₁ = pre₁ * q₁`, `φ₂ = pre₂ * q₂` with `V₂ < V₁`
and vanishing Wronskians at `0⁺` and `∞` gives `posRootsCount q₁ + 1 ≤ posRootsCount q₂`. -/
theorem exists_pos_of_sturm_interval {φ₁ φ₂ V₁ V₂ pre₁ pre₂ : ℝ → ℝ} {q₁ q₂ : ℝ[X]}
    (hφ₁ : ∀ r > 0, φ₁ r = pre₁ r * q₁.eval r) (hφ₂ : ∀ r > 0, φ₂ r = pre₂ r * q₂.eval r)
    (hpre₁ : ∀ r > 0, 0 < pre₁ r) (hpre₂ : ∀ r > 0, 0 < pre₂ r) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hc₁ : ContDiffOn ℝ 2 φ₁ (Set.Ioi 0)) (hc₂ : ContDiffOn ℝ 2 φ₂ (Set.Ioi 0))
    (hode₁ : ∀ r > 0, -deriv (deriv φ₁) r + V₁ r * φ₁ r = 0)
    (hode₂ : ∀ r > 0, -deriv (deriv φ₂) r + V₂ r * φ₂ r = 0) (hV : ∀ r > 0, V₂ r < V₁ r)
    (hW₀ : Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Filter.Tendsto (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r)
      Filter.atTop (𝓝 0)) : posRootsCount q₁ + 1 ≤ posRootsCount q₂ := by
  let m := posRootsCount q₁; let S₁ := posRootsFinset q₁; have hm : S₁.card = m := rfl
  let r : Fin m ↪o ℝ := S₁.orderEmbOfFin hm
  have hr_mem (j : Fin m) : 0 < r j ∧ q₁.eval (r j) = 0 :=
    (mem_posRootsFinset_iff.mp (Finset.orderEmbOfFin_mem S₁ hm j)).2
  have himg : Finset.univ.image r = S₁ := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun j _ ↦ Finset.orderEmbOfFin_mem S₁ hm j)
    (by rw [Finset.card_image_of_injective _ r.injective, Finset.card_fin, hm])
  have hno_between (x : ℝ) (hx : 0 < x) (hk : ∀ k : Fin m, r k ≠ x) : φ₁ x ≠ 0 := fun h0 ↦ by
    rw [hφ₁ x hx, mul_eq_zero] at h0
    have hmem : x ∈ Finset.univ.image r :=
      himg ▸ mem_posRootsFinset_iff.mpr ⟨hq₁, hx, h0.resolve_left (hpre₁ x hx).ne'⟩
    rcases Finset.mem_image.mp hmem with ⟨l, _, hl⟩; exact hk l hl
  let leftPt (i : Fin (m + 1)) := if h : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else 0
  have hleft_nonneg (i) : 0 ≤ leftPt i := by
    dsimp [leftPt]; split_ifs <;> first | exact (hr_mem _).1.le | exact le_rfl
  have hr_le {k : Fin m} {i : Fin (m + 1)} (hki : k.1 < i.1) : r k ≤ leftPt i := by
    dsimp [leftPt]; split_ifs; exacts [r.monotone (Fin.le_def.mpr (by dsimp; omega)), by omega]
  have hleft_bc (i) : (0 < leftPt i ∧ φ₁ (leftPt i) = 0) ∨ (leftPt i = 0 ∧ Filter.Tendsto
      (fun r ↦ deriv φ₁ r * φ₂ r - φ₁ r * deriv φ₂ r) (𝓝[>] 0) (𝓝 0)) := by
    dsimp [leftPt]; split_ifs; exacts [Or.inl ⟨(hr_mem _).1,
      by rw [hφ₁ _ (hr_mem _).1, (hr_mem _).2, mul_zero]⟩, Or.inr ⟨rfl, hW₀⟩]
  have hroot_step (i : Fin (m + 1)) :
      ∃ y, leftPt i < y ∧ φ₂ y = 0 ∧ (∀ (hi : i.1 < m), y < r ⟨i.1, hi⟩) := by
    by_cases him : i.1 < m
    · let b := r ⟨i.1, him⟩; have hb0 := (hr_mem ⟨i.1, him⟩).1
      have hlt : leftPt i < b := by
        dsimp [leftPt]; split_ifs; exacts [r.strictMono (Fin.lt_def.mpr (by dsimp; omega)), hb0]
      obtain ⟨y, hy, hy0⟩ := exists_root_in_Ioo_of_comparison (hleft_nonneg i) hlt hc₁ hc₂ hode₁
        hode₂ hV (fun x hx ↦ hno_between x (lt_of_le_of_lt (hleft_nonneg i) hx.1) fun k hkx ↦ by
          by_cases hk : k.1 < i.1; · exact (hr_le hk).not_gt (hkx ▸ hx.1)
          · exact (lt_of_lt_of_le hx.2 (r.monotone (Fin.le_def.mpr (by dsimp; omega)))).ne' hkx)
        (by rw [hφ₁ b hb0, (hr_mem ⟨i.1, him⟩).2, mul_zero]) (hleft_bc i)
      exact ⟨y, hy.1, hy0, fun _ ↦ hy.2⟩
    · obtain ⟨y, hy, hy0⟩ := exists_root_in_Ioi_of_comparison (hleft_nonneg i) hc₁ hc₂ hode₁ hode₂
        hV (fun x hx ↦ hno_between x (lt_of_le_of_lt (hleft_nonneg i) hx)
          fun k hkx ↦ (lt_of_le_of_lt (hr_le (by omega)) hx).ne hkx) hWtop (hleft_bc i)
      exact ⟨y, hy, hy0, fun h ↦ absurd h him⟩
  choose y hy_gt hy_φ hy_lt using hroot_step
  have hy_mono : StrictMono y := fun i j hij ↦ lt_of_lt_of_le (hy_lt i (by omega))
    (le_trans (hr_le (k := ⟨i.1, by omega⟩) (Fin.lt_def.mp hij)) (hy_gt j).le)
  refine le_trans (by rw [← Finset.card_fin (m + 1),
    ← Finset.card_image_of_injective _ hy_mono.injective]) (Finset.card_le_card
    (Finset.image_subset_iff.mpr fun i _ ↦ ?_))
  have hy0 : 0 < y i := lt_of_le_of_lt (hleft_nonneg i) (hy_gt i)
  exact mem_posRootsFinset_iff.mpr ⟨hq₂, hy0,
    (mul_eq_zero.mp (by rw [← hφ₂ _ hy0, hy_φ])).resolve_left (hpre₂ _ hy0).ne'⟩

/-- Exact nodal-count identification for radial eigenfunctions ordered by `V₀ > V₁ > ... > Vₙ`. -/
theorem nodal_count_eq_index_of_radial_family {n : ℕ} (φ V pre : Fin (n + 1) → ℝ → ℝ)
    (q : Fin (n + 1) → ℝ[X]) (hφ : ∀ k, ∀ r > 0, φ k r = pre k r * (q k).eval r)
    (hpre : ∀ k, ∀ r > 0, 0 < pre k r) (hq_ne : ∀ k, q k ≠ 0)
    (hq_cnt : ∀ k, posRootsCount (q k) ≤ n) (hc : ∀ k, ContDiffOn ℝ 2 (φ k) (Set.Ioi 0))
    (hode : ∀ k, ∀ r > 0, -deriv (deriv (φ k)) r + V k r * φ k r = 0)
    (hV : ∀ j k : Fin (n + 1), j < k → ∀ r > 0, V k r < V j r)
    (hW₀ : ∀ j k : Fin (n + 1), j < k → Filter.Tendsto
      (fun r ↦ deriv (φ j) r * φ k r - φ j r * deriv (φ k) r) (𝓝[>] 0) (𝓝 0))
    (hWtop : ∀ j k : Fin (n + 1), j < k → Filter.Tendsto
      (fun r ↦ deriv (φ j) r * φ k r - φ j r * deriv (φ k) r) Filter.atTop (𝓝 0)) :
    ∀ k : Fin (n + 1), posRootsCount (q k) = k.1 := by
  have hstep (j : ℕ) (hj : j < n) :
      posRootsCount (q ⟨j, by omega⟩) + 1 ≤ posRootsCount (q ⟨j + 1, by omega⟩) :=
    exists_pos_of_sturm_interval (hφ _) (hφ _) (hpre _) (hpre _) (hq_ne _) (hq_ne _) (hc _) (hc _)
      (hode _) (hode _) (hV _ _ (Nat.lt_succ_self j)) (hW₀ _ _ (Nat.lt_succ_self j))
      (hWtop _ _ (Nat.lt_succ_self j))
  have hle (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
      posRootsCount (q ⟨i, by omega⟩) + (j - i) ≤ posRootsCount (q ⟨j, by omega⟩) := by
    revert hj; induction j, hij using Nat.le_induction with
    | base => intro _; simp
    | succ j _ ih => intro hj; have := ih (by omega); have := hstep j (by omega); omega
  intro k; have h1 := hle 0 k.1 (Nat.zero_le _) (by omega)
  have h2 := hle k.1 n (by omega) le_rfl; have h3 := hq_cnt ⟨n, Nat.lt_succ_self n⟩
  rw [show (⟨k.1, by omega⟩ : Fin (n + 1)) = k from Fin.ext rfl] at h1 h2; omega

/-- Ground-state minimality: no state `ψ` with `V_ψ > V₀` can satisfy the vanishing-Wronskian
conditions at `0⁺` and `∞` if `ψ` is nonvanishing on some `(0, δ)`. -/
theorem no_eigenvalue_below_ground_state {φ₀ ψ V₀ V_ψ : ℝ → ℝ}
    (hc₀ : ContDiffOn ℝ 2 φ₀ (Set.Ioi 0)) (hcψ : ContDiffOn ℝ 2 ψ (Set.Ioi 0))
    (hode₀ : ∀ r > 0, -deriv (deriv φ₀) r + V₀ r * φ₀ r = 0)
    (hodeψ : ∀ r > 0, -deriv (deriv ψ) r + V_ψ r * ψ r = 0)
    (hV : ∀ r > 0, V₀ r < V_ψ r) (hφ₀_ne : ∀ r > 0, φ₀ r ≠ 0)
    (hψ_near_zero : ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ψ r ≠ 0)
    (hW₀ : Filter.Tendsto (fun r ↦ deriv ψ r * φ₀ r - ψ r * deriv φ₀ r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Filter.Tendsto (fun r ↦ deriv ψ r * φ₀ r - ψ r * deriv φ₀ r)
      Filter.atTop (𝓝 0)) : False := by
  let Z : Set ℝ := {r : ℝ | 0 < r ∧ ψ r = 0}
  by_cases hZ : Z.Nonempty
  · obtain ⟨δ, hδ0, hδ⟩ := hψ_near_zero; let b := sInf Z
    have hle : ∀ r ∈ Z, δ ≤ r := fun r hr ↦ not_lt.mp fun h ↦ hδ r ⟨hr.1, h⟩ hr.2
    have hb0 : 0 < b := lt_of_lt_of_le hδ0 (le_csInf hZ hle)
    have : Filter.NeBot (nhdsWithin b Z) :=
      mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hZ ⟨δ, hle⟩)
    have hb_zero : ψ b = 0 := tendsto_nhds_unique ((hcψ.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hb0)).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun _ (hx : _ ∈ Z) ↦ hx.2.symm))
    obtain ⟨y, hy, hy0⟩ := exists_root_in_Ioo_of_comparison le_rfl hb0 hcψ hc₀ hodeψ hode₀ hV
      (fun r hr h0 ↦ by linarith [hr.2, csInf_le ⟨δ, hle⟩ ⟨hr.1, h0⟩]) hb_zero (Or.inr ⟨rfl, hW₀⟩)
    exact hφ₀_ne y hy.1 hy0
  · obtain ⟨y, hy, hy0⟩ := exists_root_in_Ioi_of_comparison le_rfl hcψ hc₀ hodeψ hode₀ hV
      (fun r hr h0 ↦ absurd ⟨r, hr, h0⟩ hZ) hWtop (Or.inr ⟨rfl, hW₀⟩)
    exact hφ₀_ne y hy hy0

/-- Ground-state minimality specialized to `φ₀ = pre₀ * q₀` (`posRootsCount q₀ = 0`) and
`ψ = pre₁ * f` right-continuous and nonvanishing at `0`. -/
theorem no_eigenvalue_below_ground_state_of_posRootsCount_zero
    {φ₀ ψ V₀ V_ψ pre₀ pre₁ f : ℝ → ℝ} {q₀ : ℝ[X]}
    (hφ₀ : ∀ r > 0, φ₀ r = pre₀ r * q₀.eval r) (hpre₀ : ∀ r > 0, 0 < pre₀ r)
    (hq₀_ne : q₀ ≠ 0) (hq₀_cnt : posRootsCount q₀ = 0)
    (hψ : ∀ r > 0, ψ r = pre₁ r * f r) (hpre₁ : ∀ r > 0, 0 < pre₁ r)
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hc₀ : ContDiffOn ℝ 2 φ₀ (Set.Ioi 0)) (hcψ : ContDiffOn ℝ 2 ψ (Set.Ioi 0))
    (hode₀ : ∀ r > 0, -deriv (deriv φ₀) r + V₀ r * φ₀ r = 0)
    (hodeψ : ∀ r > 0, -deriv (deriv ψ) r + V_ψ r * ψ r = 0) (hV : ∀ r > 0, V₀ r < V_ψ r)
    (hW₀ : Filter.Tendsto (fun r ↦ deriv ψ r * φ₀ r - ψ r * deriv φ₀ r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Filter.Tendsto (fun r ↦ deriv ψ r * φ₀ r - ψ r * deriv φ₀ r)
      Filter.atTop (𝓝 0)) : False := by
  refine no_eigenvalue_below_ground_state hc₀ hcψ hode₀ hodeψ hV (fun r hr h0 ↦ ?_) ?_ hW₀ hWtop
  · rw [hφ₀ r hr, mul_eq_zero] at h0
    simpa [Finset.card_eq_zero.mp hq₀_cnt] using
      mem_posRootsFinset_iff.mpr ⟨hq₀_ne, hr, h0.resolve_left (hpre₀ r hr).ne'⟩
  · obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hf_cont.eventually_ne hf0)
    refine ⟨δ, hδ0, fun r hr h0 ↦ ?_⟩; rw [hψ r hr.1, mul_eq_zero] at h0
    exact hδ ⟨by simpa [Real.dist_eq, abs_of_pos hr.1] using hr.2, hr.1.le⟩
      (h0.resolve_left (hpre₁ r hr.1).ne')

end Papers.arxiv_2401_04586
