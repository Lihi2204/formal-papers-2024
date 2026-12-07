module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Castera, Peter Ochs, "From Learning
   to Optimize to Learning Optimization Algorithms", arXiv:2405.18222 (v3),
   https://arxiv.org/abs/2405.18222v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2405_18222.ClassicalAlgorithms
public import Papers.arxiv_2405_18222.LoaBfgs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stateful LOA Realization, Spectral Descent, and Convergence of LOA-BFGS

This module formalizes the stateful `StateLoa` realization of `LOA-BFGS` and vanilla `BFGS`,
the coordinate-free `L`-smoothness bridge, the spectral quadratic-form and one-step descent
bounds, the convergence theorems for general quasi-Newton sequences, `LOA-BFGS`, and vanilla `BFGS`,
a non-diagonal `Fin 2` convergence witness, and critical-stepsize counterexamples in `Fin 2` and
`Fin 1` for Castera and Ochs (`arXiv:2405.18222v3`).

## Main declarations

* Stateful realization: `loaBfgsStateLoa`, `loaBfgsStateLoa_pair_eq`, `loaBfgsStateLoa_iter_eq`,
  `bfgsStateLoa_iter_eq`.
* Smoothness and spectral tools: `hasLipschitzGrad_of_isObjFn`, `eigenvalues_mem_Icc_iff_rayleigh`,
  `eigenvalues_mem_Icc_iff_min_max`, `spectral_qn_quad_le`, `qn_oneStep_descent_le`.
* Convergence results: `qn_objective_converges_of_le`, `qn_convergence`,
  `loaBfgs_objective_converges_of_le`, `loaBfgs_convergence`, `thm_convergence`, `bfgs_convergence`.
* Non-vacuity witness and sharpness counterexamples: `exists_finTwo_convergence_witness`,
  `not_convergence_at_critical_stepsize`, `not_convergence_at_critical_stepsize_finOne`.

## Source correspondence

From `arxiv.tex` (`arXiv:2405.18222v3`):

* `sec::ourL2O` (footnote): `loaBfgsStateLoa`, `loaBfgsStateLoa_iter_eq`, `bfgsStateLoa_iter_eq`.
* `thm::conv` and `app:proofs` (`eq::descentlemma`–`eq::boundedSum`):
  `hasLipschitzGrad_of_isObjFn`, `spectral_qn_quad_le`, `qn_oneStep_descent_le`,
  `qn_objective_converges_of_le`, `qn_convergence`, `loaBfgs_objective_converges_of_le`,
  `loaBfgs_convergence`, `thm_convergence`, `bfgs_convergence`.

## Formalization Notes

In `thm::conv` and its proof (`app:proofs`), the paper asserts that for any step-size
`γ ≤ 2 / (C * L)`, both `(f(x_k))` converges and `‖∇f(x_k)‖ → 0`. While monotonicity and
objective-value convergence hold for `0 ≤ γ ≤ 2 / (C * L)` (`loaBfgs_objective_converges_of_le`),
the proof divides by `γ * (1 - (L / 2) * γ * C)`, which vanishes at the upper boundary
`γ = 2 / (C * L)` (as well as at `γ = 0`). Both `not_convergence_at_critical_stepsize` (on a
non-diagonal quadratic in `Fin 2`) and `not_convergence_at_critical_stepsize_finOne` (in `Fin 1`)
verify every standing and local hypothesis with `γ = 2 / (C * L) > 0` while `‖∇f(x_k)‖` stays
bounded away from `0`. The repaired gradient convergence theorem (`thm_convergence`) assumes
`0 < γ` and `L = 0 ∨ γ < 2 / (C * L)`.
-/

@[expose] public section

namespace Papers.arxiv_2405_18222

open Filter
open scoped Gradient InnerProductSpace Matrix Topology

/-! ### Stateful `StateLoa` Realization of `LOA-BFGS` and Vanilla `BFGS` -/

section StateLoaRealization

/-- Realization of `LOA-BFGS` as a `StateLoa` instance with state `LoaBfgsState n`, `n_i = 3`
input features, `m = 1` predicted vector, `p = 216` weights, and `n_h = 1` scalar hyperparameter.
-/
noncomputable def loaBfgsStateLoa (n : ℕ) : StateLoa n (LoaBfgsState n) 3 1 216 1 where
  oracle f x s Γ := loaBfgsOracle f x s (Γ 0)
  predModel θVec I := Matrix.of fun i _ ↦ loaModel (loaWeightsEquivFin.symm θVec) I i
  update f s I y Γ :=
    (let x := s.xPrev + WithLp.toLp 2 (fun i ↦ I i 1);
    -(Γ 0) • WithLp.toLp 2
      (genBFGSUpdate s.invHess (gradient f x - s.gradPrev).ofLp
        (fun i ↦ I i 1) (fun i ↦ y i 0) *ᵥ (gradient f x).ofLp))
  storage f s x I y :=
    ⟨x, gradient f x,
      genBFGSUpdate s.invHess (gradient f x - s.gradPrev).ofLp
        (fun i ↦ I i 1) (fun i ↦ y i 0)⟩

@[simp, grind =]
lemma loaBfgsStateLoa_oracle_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : LoaBfgsState n) (Γ : Fin 1 → ℝ) :
    (loaBfgsStateLoa n).oracle f x s Γ = loaBfgsOracle f x s (Γ 0) :=
  rfl

@[simp, grind =]
lemma loaBfgsStateLoa_predModel_apply {n : ℕ} (θVec : Fin 216 → ℝ)
    (I : Matrix (Fin n) (Fin 3) ℝ) :
    (loaBfgsStateLoa n).predModel θVec I =
      Matrix.of fun i _ ↦ loaModel (loaWeightsEquivFin.symm θVec) I i :=
  rfl

@[simp, grind =]
lemma loaBfgsStateLoa_update_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : LoaBfgsState n) (I : Matrix (Fin n) (Fin 3) ℝ) (y : Matrix (Fin n) (Fin 1) ℝ)
    (Γ : Fin 1 → ℝ) :
    (loaBfgsStateLoa n).update f s I y Γ =
      (let x := s.xPrev + WithLp.toLp 2 (fun i ↦ I i 1);
      -(Γ 0) • WithLp.toLp 2
        (genBFGSUpdate s.invHess (gradient f x - s.gradPrev).ofLp
          (fun i ↦ I i 1) (fun i ↦ y i 0) *ᵥ (gradient f x).ofLp)) :=
  rfl

@[simp, grind =]
lemma loaBfgsStateLoa_storage_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : LoaBfgsState n) (x : EuclideanSpace ℝ (Fin n)) (I : Matrix (Fin n) (Fin 3) ℝ)
    (y : Matrix (Fin n) (Fin 1) ℝ) :
    (loaBfgsStateLoa n).storage f s x I y =
      ⟨x, gradient f x,
        genBFGSUpdate s.invHess (gradient f x - s.gradPrev).ofLp
          (fun i ↦ I i 1) (fun i ↦ y i 0)⟩ :=
  rfl

/-- Pair-level equivalence between `stateLoaPair (loaBfgsStateLoa n)` and `loaBfgsPair`. -/
theorem loaBfgsStateLoa_pair_eq {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    stateLoaPair (loaBfgsStateLoa n) f (loaWeightsEquivFin θ) ![γ] x₀ s₀ k =
      loaBfgsPair θ γ f x₀ s₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateLoaPair_succ, loaBfgsPair_succ, ih]
    set p := loaBfgsPair θ γ f x₀ s₀ k
    have hcol1 : (fun i : Fin n ↦ loaBfgsOracle f p.1 p.2 γ i 1) = (p.1 - p.2.xPrev).ofLp := by
      ext i
      exact loaBfgsOracle_col_one f p.1 p.2 γ i
    have hx_rec : p.2.xPrev + WithLp.toLp 2 (fun i ↦ loaBfgsOracle f p.1 p.2 γ i 1) = p.1 := by
      rw [hcol1]
      exact add_sub_cancel p.2.xPrev p.1
    have hy : (fun i : Fin n ↦
        (Matrix.of fun r (_ : Fin 1) ↦
          loaModel (loaWeightsEquivFin.symm (loaWeightsEquivFin θ))
            (loaBfgsOracle f p.1 p.2 γ) r) i 0) =
        loaModel θ (loaBfgsOracle f p.1 p.2 γ) := by
      ext i
      simp
    simp only [stateLoaStep_def, loaBfgsStep_def, loaBfgsStateLoa_oracle_apply,
      loaBfgsStateLoa_predModel_apply, loaBfgsStateLoa_update_apply,
      loaBfgsStateLoa_storage_apply]
    have hγ0 : (![γ] : Fin 1 → ℝ) 0 = γ := rfl
    rw [hγ0, hx_rec, hcol1, hy]
    refine Prod.ext ?_ rfl
    rw [neg_smul]
    exact (sub_eq_add_neg _ _).symm

/-- Iterate equivalence between `stateLoaIter (loaBfgsStateLoa n)` and `loaBfgsIter`. -/
theorem loaBfgsStateLoa_iter_eq {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    stateLoaIter (loaBfgsStateLoa n) f (loaWeightsEquivFin θ) ![γ] x₀ s₀ k =
      loaBfgsIter θ γ f x₀ s₀ k :=
  congrArg Prod.fst (loaBfgsStateLoa_pair_eq θ γ f x₀ s₀ k)

/-- At `θ = loaWeightsInit`, `stateLoaIter (loaBfgsStateLoa n)` reproduces vanilla `bfgsIter`. -/
theorem bfgsStateLoa_iter_eq {n : ℕ} (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : LoaBfgsState n)
    (k : ℕ) :
    stateLoaIter (loaBfgsStateLoa n) f (loaWeightsEquivFin loaWeightsInit) ![γ] x₀ s₀ k =
      bfgsIter γ f x₀ s₀ k := by
  rw [loaBfgsStateLoa_iter_eq,
    loaBfgsIter_eq_bfgsIter_of_isBfgsInit isBfgsInitWeights_loaWeightsInit]

end StateLoaRealization

/-! ### Smoothness Bridge and Spectral Quadratic Bounds -/

section SpectralBounds

/-- Bridge from `IsObjFn f` and global `L`-Lipschitzness of `gradient f` (with `0 ≤ L`) to
coordinate-free `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem hasLipschitzGrad_of_isObjFn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsObjFn f) (hL : 0 ≤ L)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine ⟨hL, fun x ↦ ?_, hlip⟩
  exact (hf.differentiableAt x).hasGradientAt.hasFDerivAt.congr_fderiv (by ext v; simp)

private lemma spectral_repr_mulVec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hB.eigenvectorBasis.repr (WithLp.toLp 2 (B *ᵥ g.ofLp)) i =
      hB.eigenvalues i * hB.eigenvectorBasis.repr g i := by
  let b := hB.eigenvectorBasis
  have h1 : b.repr (WithLp.toLp 2 (B *ᵥ g.ofLp)) i = ⟪b i, WithLp.toLp 2 (B *ᵥ g.ofLp)⟫_ℝ :=
    b.repr_apply_apply _ i
  have h2 : ⟪b i, WithLp.toLp 2 (B *ᵥ g.ofLp)⟫_ℝ = (B *ᵥ g.ofLp) ⬝ᵥ ⇑(b i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h3 : (B *ᵥ g.ofLp) ⬝ᵥ ⇑(b i) = (B *ᵥ ⇑(b i)) ⬝ᵥ g.ofLp := by
    rw [dotProduct_comm, hB.isSymm.dotProduct_mulVec_comm, dotProduct_comm]
  have h4 : (B *ᵥ ⇑(b i)) ⬝ᵥ g.ofLp = hB.eigenvalues i * (⇑(b i) ⬝ᵥ g.ofLp) := by
    rw [hB.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
  have h5 : ⇑(b i) ⬝ᵥ g.ofLp = b.repr g i := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [h1, h2, h3, h4, h5]

private lemma spectral_quad_identities {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) :
    let b := hB.eigenvectorBasis
    let Bg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B *ᵥ g.ofLp)
    ‖g‖ ^ 2 = ∑ i : Fin n, (b.repr g i) ^ 2 ∧
      ⟪g, Bg⟫_ℝ = ∑ i : Fin n, hB.eigenvalues i * (b.repr g i) ^ 2 ∧
      ‖Bg‖ ^ 2 = ∑ i : Fin n, (hB.eigenvalues i) ^ 2 * (b.repr g i) ^ 2 := by
  intro b Bg
  have hg : ‖g‖ ^ 2 = ∑ i : Fin n, (b.repr g i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  have hBg_norm : ‖Bg‖ ^ 2 = ∑ i : Fin n, (hB.eigenvalues i) ^ 2 * (b.repr g i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spectral_repr_mulVec hB g i, mul_pow]
  have hinner : ⟪g, Bg⟫_ℝ = ∑ i : Fin n, hB.eigenvalues i * (b.repr g i) ^ 2 := by
    rw [← b.repr.inner_map_map g Bg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spectral_repr_mulVec hB g i]
    ring
  exact ⟨hg, hinner, hBg_norm⟩

/-- Equivalence between uniform eigenvalue bounds `c ≤ λ_i(B) ≤ C` and Rayleigh quotient bounds
`c (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) ≤ C (v ⬝ᵥ v)`, valid for all `n : ℕ` (including `n = 0`). -/
theorem eigenvalues_mem_Icc_iff_rayleigh {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {c C : ℝ} :
    (∀ i : Fin n, c ≤ hB.eigenvalues i ∧ hB.eigenvalues i ≤ C) ↔
      ∀ v : Fin n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) ∧ v ⬝ᵥ (B *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
  constructor
  · intro hEig v
    let g : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    obtain ⟨hg, hinner, _⟩ := spectral_quad_identities hB g
    have hvv : v ⬝ᵥ v = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
        dotProduct_comm]
    have hvBv : v ⬝ᵥ (B *ᵥ v) = ⟪g, WithLp.toLp 2 (B *ᵥ g.ofLp)⟫_ℝ := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rw [hvv, hvBv, hg, hinner, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right (hEig i).1 (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (hEig i).2 (sq_nonneg _)
  · intro hRay i
    let v : Fin n → ℝ := ⇑(hB.eigenvectorBasis i)
    have hv1 : v ⬝ᵥ v = 1 := by
      have hnorm : ‖hB.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hB.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [← hnorm, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq, v]
    have hvBv : v ⬝ᵥ (B *ᵥ v) = hB.eigenvalues i := by
      rw [hB.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have h := hRay v
    rwa [hv1, mul_one, mul_one, hvBv] at h

/-- Bridge between uniform eigenvalue bounds `c ≤ λ_i(B) ≤ C` and the extremal eigenvalues
`minEigenvalue` and `maxEigenvalue` for nonzero dimension `[NeZero n]`. -/
theorem eigenvalues_mem_Icc_iff_min_max {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {c C : ℝ} :
    (∀ i : Fin n, c ≤ hB.eigenvalues i ∧ hB.eigenvalues i ≤ C) ↔
      c ≤ hB.isSymm.minEigenvalue ∧ hB.isSymm.maxEigenvalue ≤ C := by
  have hne : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [eigenvalues_mem_Icc_iff_rayleigh hB]
  constructor
  · intro hRay
    exact ⟨hB.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ (hRay v).1,
      hB.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ (hRay v).2⟩
  · rintro ⟨hmin, hmax⟩ v
    have hv : 0 ≤ v ⬝ᵥ v := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg v
    exact ⟨(mul_le_mul_of_nonneg_right hmin hv).trans (hB.isSymm.minEigenvalue_mul_dotProduct_le v),
      (hB.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v).trans
        (mul_le_mul_of_nonneg_right hmax hv)⟩

/-- Spectral quadratic descent bound for a positive semidefinite matrix `B` with eigenvalues at
most `C`: `⟪g, -γ • Bg⟫_ℝ + (L / 2) * ‖-γ • Bg‖ ^ 2 ≤ -γ * (1 - (L / 2) * γ * C) * ⟪g, Bg⟫_ℝ`.
-/
theorem spectral_qn_quad_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    {C L γ : ℝ} (hC : ∀ i : Fin n, hB.isHermitian.eigenvalues i ≤ C)
    (hL : 0 ≤ L) (hγ : 0 ≤ γ) (g : EuclideanSpace ℝ (Fin n)) :
    let Bg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B *ᵥ g.ofLp)
    ⟪g, -γ • Bg⟫_ℝ + (L / 2) * ‖-γ • Bg‖ ^ 2 ≤
      -γ * (1 - (L / 2) * γ * C) * ⟪g, Bg⟫_ℝ := by
  intro Bg
  have hHerm := hB.isHermitian
  obtain ⟨_, hinner, hBg_norm⟩ := spectral_quad_identities hHerm g
  have h1 : ⟪g, -γ • Bg⟫_ℝ = -γ * ⟪g, Bg⟫_ℝ := by
    rw [real_inner_smul_right]
  have h2 : ‖-γ • Bg‖ ^ 2 = γ ^ 2 * ‖Bg‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  rw [h1, h2, hinner, hBg_norm, ← mul_assoc (L / 2)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : 1 - (L / 2) * γ * C ≤ 1 - (L / 2) * γ * hHerm.eigenvalues i := by
    have hmul : (L / 2) * γ * hHerm.eigenvalues i ≤ (L / 2) * γ * C :=
      mul_le_mul_of_nonneg_left (hC i) (mul_nonneg (div_nonneg hL (by norm_num)) hγ)
    linarith
  have hnonneg : 0 ≤ γ * hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr g i) ^ 2 :=
    mul_nonneg (mul_nonneg hγ (hB.eigenvalues_nonneg i)) (sq_nonneg _)
  have hstep := mul_le_mul_of_nonneg_right hle hnonneg
  calc -γ * (hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr g i) ^ 2) +
        (L / 2) * γ ^ 2 * ((hHerm.eigenvalues i) ^ 2 * (hHerm.eigenvectorBasis.repr g i) ^ 2)
      = -((1 - (L / 2) * γ * hHerm.eigenvalues i) *
          (γ * hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr g i) ^ 2)) := by ring
    _ ≤ -((1 - (L / 2) * γ * C) *
          (γ * hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr g i) ^ 2)) := neg_le_neg hstep
    _ = -γ * (1 - (L / 2) * γ * C) *
          (hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr g i) ^ 2) := by ring

private lemma one_sub_half_mul_nonneg {L γ C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (hγ_le : L = 0 ∨ γ ≤ 2 / (C * L)) : 0 ≤ 1 - (L / 2) * γ * C := by
  rcases hγ_le with rfl | hle
  · norm_num
  · rcases hL.eq_or_lt with rfl | hLpos
    · norm_num
    · have hCL : 0 < C * L := mul_pos hC hLpos
      have hmul : γ * (C * L) ≤ 2 := (le_div_iff₀ hCL).mp hle
      linarith

private lemma one_sub_half_mul_pos {L γ C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (hγ_lt : L = 0 ∨ γ < 2 / (C * L)) : 0 < 1 - (L / 2) * γ * C := by
  rcases hγ_lt with rfl | hlt
  · norm_num
  · rcases hL.eq_or_lt with rfl | hLpos
    · norm_num
    · have hCL : 0 < C * L := mul_pos hC hLpos
      have hmul : γ * (C * L) < 2 := (lt_div_iff₀ hCL).mp hlt
      linarith

/-- One-step descent inequality for a general quasi-Newton step with positive semidefinite
preconditioner `B` having eigenvalues in `[c, C]` and `0 ≤ γ` with `L = 0 ∨ γ ≤ 2 / (C * L)`. -/
theorem qn_oneStep_descent_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {L c C γ : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hB : B.PosSemidef) (hc : 0 ≤ c) (hC : 0 < C)
    (hB_eig : ∀ i : Fin n, c ≤ hB.isHermitian.eigenvalues i ∧ hB.isHermitian.eigenvalues i ≤ C)
    (hγ : 0 ≤ γ) (hγ_le : L = 0 ∨ γ ≤ 2 / (C * L))
    (x : EuclideanSpace ℝ (Fin n)) :
    f (x - γ • WithLp.toLp 2 (B *ᵥ (gradient f x).ofLp)) ≤
      f x - γ * c * (1 - (L / 2) * γ * C) * ‖gradient f x‖ ^ 2 ∧
    f (x - γ • WithLp.toLp 2 (B *ᵥ (gradient f x).ofLp)) ≤ f x := by
  let g : EuclideanSpace ℝ (Fin n) := gradient f x
  let Bg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B *ᵥ g.ofLp)
  let y : EuclideanSpace ℝ (Fin n) := x - γ • Bg
  have hyx : y - x = -γ • Bg := by
    simp only [y, sub_sub_cancel_left, neg_smul]
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
  rw [hyx] at hdesc
  have hquad := spectral_qn_quad_le hB (fun i ↦ (hB_eig i).2) hsmooth.nonneg hγ g
  have hfactor : 0 ≤ 1 - (L / 2) * γ * C := one_sub_half_mul_nonneg hsmooth.nonneg hC hγ_le
  have hray : c * ‖g‖ ^ 2 ≤ ⟪g, Bg⟫_ℝ := by
    have hlow := ((eigenvalues_mem_Icc_iff_rayleigh hB.isHermitian).mp hB_eig g.ofLp).1
    have hgn : g.ofLp ⬝ᵥ g.ofLp = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
        dotProduct_comm]
    have hgBg : g.ofLp ⬝ᵥ (B *ᵥ g.ofLp) = ⟪g, Bg⟫_ℝ := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rwa [hgn, hgBg] at hlow
  have hscale : γ * (1 - (L / 2) * γ * C) * (c * ‖g‖ ^ 2) ≤
      γ * (1 - (L / 2) * γ * C) * ⟪g, Bg⟫_ℝ :=
    mul_le_mul_of_nonneg_left hray (mul_nonneg hγ hfactor)
  have hfirst : f y ≤ f x - γ * c * (1 - (L / 2) * γ * C) * ‖g‖ ^ 2 := by
    linarith
  have hnonneg : 0 ≤ γ * c * (1 - (L / 2) * γ * C) * ‖g‖ ^ 2 := by positivity
  exact ⟨hfirst, by linarith⟩

end SpectralBounds

/-! ### Convergence Theorems -/

section ConvergenceTheorems

/-- Objective-value monotonicity and convergence for general quasi-Newton sequences under
positive semidefinite preconditioners with eigenvalues bounded above by `C > 0` and step-size
`0 ≤ γ` with `L = 0 ∨ γ ≤ 2 / (C * L)` (including the boundary `γ = 2 / (C * L)`). -/
theorem qn_objective_converges_of_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {L C γ : ℝ}
    (hbdd : BddBelow (Set.range f))
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hC : 0 < C)
    (hB_psd : ∀ k : ℕ, (B k).PosSemidef)
    (hB_eig : ∀ k : ℕ, ∀ i : Fin n, (hB_psd k).isHermitian.eigenvalues i ≤ C)
    (hγ : 0 ≤ γ) (hγ_le : L = 0 ∨ γ ≤ 2 / (C * L))
    (hx_step : ∀ k : ℕ,
      x (k + 1) = x k - γ • WithLp.toLp 2 (B k *ᵥ (gradient f (x k)).ofLp)) :
    Antitone (fun k ↦ f (x k)) ∧
      ∃ fLim : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fLim) := by
  have hanti : Antitone (fun k ↦ f (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [hx_step k]
    exact (qn_oneStep_descent_le hsmooth (hB_psd k) le_rfl hC
      (fun i ↦ ⟨(hB_psd k).eigenvalues_nonneg i, hB_eig k i⟩) hγ hγ_le (x k)).2
  have hbdd_seq : BddBelow (Set.range fun k ↦ f (x k)) :=
    hbdd.mono (Set.range_comp_subset_range x f)
  exact ⟨hanti, ⨅ k, f (x k), tendsto_atTop_ciInf hanti hbdd_seq⟩

/-- Full convergence theorem for general quasi-Newton sequences with uniformly positive definite
preconditioners having eigenvalues in `[c, C]` (`0 < c`, `0 < C`) and strictly admissible
step-size `0 < γ` with `L = 0 ∨ γ < 2 / (C * L)`. -/
theorem qn_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {L c C γ : ℝ}
    (hbdd : BddBelow (Set.range f))
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hc : 0 < c) (hC : 0 < C)
    (hB_pd : ∀ k : ℕ, (B k).PosDef)
    (hB_eig : ∀ k : ℕ, ∀ i : Fin n,
      c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ C)
    (hγ : 0 < γ) (hγ_lt : L = 0 ∨ γ < 2 / (C * L))
    (hx_step : ∀ k : ℕ,
      x (k + 1) = x k - γ • WithLp.toLp 2 (B k *ᵥ (gradient f (x k)).ofLp)) :
    Antitone (fun k ↦ f (x k)) ∧
      (∃ fLim : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fLim)) ∧
      Summable (fun k ↦ ‖gradient f (x k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hγ_le : L = 0 ∨ γ ≤ 2 / (C * L) := hγ_lt.imp_right le_of_lt
  obtain ⟨hanti, hfLim⟩ := qn_objective_converges_of_le hbdd hsmooth hC
    (fun k ↦ (hB_pd k).posSemidef) (fun k i ↦ (hB_eig k i).2) hγ.le hγ_le hx_step
  set α : ℝ := γ * c * (1 - (L / 2) * γ * C)
  have hα_pos : 0 < α :=
    mul_pos (mul_pos hγ hc) (one_sub_half_mul_pos hsmooth.nonneg hC hγ_lt)
  have hstep_le : ∀ k : ℕ, α * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
    intro k
    have hd := (qn_oneStep_descent_le hsmooth (hB_pd k).posSemidef hc.le hC (hB_eig k)
      hγ.le hγ_le (x k)).1
    rw [← hx_step k] at hd
    dsimp only [α]
    linarith
  obtain ⟨m, hm⟩ := hbdd
  have hsum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, (α * ‖gradient f (x k)‖ ^ 2) ≤ f (x 0) - m := by
    intro K
    calc ∑ k ∈ Finset.range K, (α * ‖gradient f (x k)‖ ^ 2)
        ≤ ∑ k ∈ Finset.range K, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep_le k
      _ = f (x 0) - f (x K) := Finset.sum_range_sub' (fun k ↦ f (x k)) K
      _ ≤ f (x 0) - m := sub_le_sub_left (hm ⟨x K, rfl⟩) _
  have hsummable_α : Summable (fun k ↦ α * ‖gradient f (x k)‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ by positivity) hsum_le
  have hsummable : Summable (fun k ↦ ‖gradient f (x k)‖ ^ 2) := by
    have hinv := hsummable_α.mul_left α⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne'] using hinv
  have htend_sq : Tendsto (fun k ↦ ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have htend : Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact ⟨hanti, hfLim, hsummable, htend⟩

/-- Objective-value monotonicity and convergence for `LOA-BFGS` at any admissible step-size
`0 ≤ γ` with `L = 0 ∨ γ ≤ 2 / (C * L)`, including the critical upper boundary `γ = 2 / (C * L)`.
-/
theorem loaBfgs_objective_converges_of_le {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s₀ : LoaBfgsState n) {L C : ℝ}
    (hbdd : BddBelow (Set.range f))
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hC : 0 < C)
    (hB_psd : ∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k).PosSemidef)
    (hB_eig : ∀ k : ℕ, ∀ i : Fin n, (hB_psd k).isHermitian.eigenvalues i ≤ C)
    (hγ : 0 ≤ γ) (hγ_le : L = 0 ∨ γ ≤ 2 / (C * L)) :
    Antitone (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) ∧
      ∃ fLim : ℝ, Tendsto (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) atTop (𝓝 fLim) :=
  qn_objective_converges_of_le hbdd hsmooth hC hB_psd hB_eig hγ hγ_le
    (loaBfgsIter_succ θ γ f x₀ s₀)

/-- Full convergence theorem for `LOA-BFGS` under `BddBelow (Set.range f)` and
`TauCeti.HasLipschitzGrad L f (gradient f)` with uniformly positive definite matrices having
eigenvalues in `[c, C]` and strictly admissible step-size `0 < γ` with `L = 0 ∨ γ < 2 / (C * L)`.
-/
theorem loaBfgs_convergence {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s₀ : LoaBfgsState n) {L c C : ℝ}
    (hbdd : BddBelow (Set.range f))
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hc : 0 < c) (hC : 0 < C)
    (hB_pd : ∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k).PosDef)
    (hB_eig : ∀ k : ℕ, ∀ i : Fin n,
      c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ C)
    (hγ : 0 < γ) (hγ_lt : L = 0 ∨ γ < 2 / (C * L)) :
    Antitone (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) ∧
      (∃ fLim : ℝ, Tendsto (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) atTop (𝓝 fLim)) ∧
      Summable (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖) atTop (𝓝 0) :=
  qn_convergence hbdd hsmooth hc hC hB_pd hB_eig hγ hγ_lt (loaBfgsIter_succ θ γ f x₀ s₀)

/-- Main convergence theorem for `LOA-BFGS` on objectives `f` satisfying `IsObjFn f` and
`TauCeti.HasLipschitzGrad L f (gradient f)`, with uniformly positive definite inverse-Hessian
approximations having eigenvalues in `[c, C]` and strictly admissible step-size `0 < γ` with
`L = 0 ∨ γ < 2 / (C * L)`. -/
theorem thm_convergence {n : ℕ} (θ : LoaWeights) (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s₀ : LoaBfgsState n) {L c C : ℝ}
    (hf : IsObjFn f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hc : 0 < c) (hC : 0 < C)
    (hB_pd : ∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k).PosDef)
    (hB_eig : ∀ k : ℕ, ∀ i : Fin n,
      c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ C)
    (hγ : 0 < γ) (hγ_lt : L = 0 ∨ γ < 2 / (C * L)) :
    Antitone (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) ∧
      (∃ fLim : ℝ, Tendsto (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) atTop (𝓝 fLim)) ∧
      Summable (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖) atTop (𝓝 0) :=
  loaBfgs_convergence θ γ x₀ s₀ hf.bddBelow hsmooth hc hC hB_pd hB_eig hγ hγ_lt

/-- Convergence corollary for vanilla `BFGS` (`bfgsIter` and `bfgsMatrix`) under the same
assumptions as `thm_convergence`. -/
theorem bfgs_convergence {n : ℕ} (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s₀ : LoaBfgsState n) {L c C : ℝ}
    (hf : IsObjFn f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hc : 0 < c) (hC : 0 < C)
    (hB_pd : ∀ k : ℕ, (bfgsMatrix γ f x₀ s₀ k).PosDef)
    (hB_eig : ∀ k : ℕ, ∀ i : Fin n,
      c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ C)
    (hγ : 0 < γ) (hγ_lt : L = 0 ∨ γ < 2 / (C * L)) :
    Antitone (fun k ↦ f (bfgsIter γ f x₀ s₀ k)) ∧
      (∃ fLim : ℝ, Tendsto (fun k ↦ f (bfgsIter γ f x₀ s₀ k)) atTop (𝓝 fLim)) ∧
      Summable (fun k ↦ ‖gradient f (bfgsIter γ f x₀ s₀ k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖gradient f (bfgsIter γ f x₀ s₀ k)‖) atTop (𝓝 0) := by
  have hB_pd' : ∀ k : ℕ, (loaBfgsMatrix loaWeightsInit γ f x₀ s₀ k).PosDef := fun k ↦ by
    rw [loaBfgsMatrix_eq_bfgsMatrix_of_isBfgsInit isBfgsInitWeights_loaWeightsInit]
    exact hB_pd k
  have hB_eig' : ∀ k : ℕ, ∀ i : Fin n,
      c ≤ (hB_pd' k).isHermitian.eigenvalues i ∧
        (hB_pd' k).isHermitian.eigenvalues i ≤ C := by
    intro k i
    have heq := loaBfgsMatrix_eq_bfgsMatrix_of_isBfgsInit
      isBfgsInitWeights_loaWeightsInit γ f x₀ s₀ k
    simpa [heq] using hB_eig k i
  have h := thm_convergence loaWeightsInit γ x₀ s₀ hf hsmooth hc hC hB_pd' hB_eig' hγ hγ_lt
  simpa [loaBfgsIter_eq_bfgsIter_of_isBfgsInit isBfgsInitWeights_loaWeightsInit] using h

end ConvergenceTheorems

/-! ### Non-Vacuity Witness in `Fin 2` and Critical-Stepsize Counterexamples -/

section WitnessAndCounterexamples

private def finTwoNonDiagQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2

private noncomputable def finTwoNonDiagB : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 30 : ℝ) • Matrix.of ![ ![9, 1], ![1, 9] ]

private lemma isObjFn_finTwoNonDiagQuad : IsObjFn finTwoNonDiagQuad := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hL0 : ∀ y : EuclideanSpace ℝ (Fin 2), L0 y = y 0 := fun y ↦ by
    simp [L0, PiLp.inner_apply, Fin.sum_univ_two]
  have hL1 : ∀ y : EuclideanSpace ℝ (Fin 2), L1 y = y 1 := fun y ↦ by
    simp [L1, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change 0 ≤ x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · have hf_eq : finTwoNonDiagQuad = fun y ↦ L0 y ^ 2 + L0 y * L1 y + L1 y ^ 2 := by
      ext y
      simp [finTwoNonDiagQuad, hL0, hL1]
    rw [hf_eq]
    exact ((L0.contDiff.pow 2).add (L0.contDiff.mul L1.contDiff)).add (L1.contDiff.pow 2)

private lemma hasGradientAt_finTwoNonDiagQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt finTwoNonDiagQuad (WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1]) x := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hL0 : ∀ y : EuclideanSpace ℝ (Fin 2), L0 y = y 0 := fun y ↦ by
    simp [L0, PiLp.inner_apply, Fin.sum_univ_two]
  have hL1 : ∀ y : EuclideanSpace ℝ (Fin 2), L1 y = y 1 := fun y ↦ by
    simp [L1, PiLp.inner_apply, Fin.sum_univ_two]
  have hf_eq : finTwoNonDiagQuad = fun y ↦ L0 y ^ 2 + L0 y * L1 y + L1 y ^ 2 := by
    ext y
    simp [finTwoNonDiagQuad, hL0, hL1]
  rw [hf_eq, hasGradientAt_iff_hasFDerivAt]
  refine (((L0.hasFDerivAt.pow 2).add (L0.hasFDerivAt.mul L1.hasFDerivAt)).add
    (L1.hasFDerivAt.pow 2)).congr_fderiv ?_
  ext z
  simp [hL0, hL1, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma gradient_finTwoNonDiagQuad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient finTwoNonDiagQuad x = WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1] :=
  (hasGradientAt_finTwoNonDiagQuad x).gradient

private lemma hasLipschitzGrad_finTwoNonDiagQuad :
    TauCeti.HasLipschitzGrad 3 finTwoNonDiagQuad (gradient finTwoNonDiagQuad) := by
  refine hasLipschitzGrad_of_isObjFn isObjFn_finTwoNonDiagQuad (by norm_num) fun x y ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, gradient_finTwoNonDiagQuad, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]

private lemma hessianMatrix_finTwoNonDiagQuad (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix finTwoNonDiagQuad x = Matrix.of ![ ![2, 1], ![1, 2] ] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![2, 1], ![1, 2] ]
  have hgrad : gradient finTwoNonDiagQuad =
      ⇑(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A) := by
    ext y i
    fin_cases i <;>
      simp [A, gradient_finTwoNonDiagQuad, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_two]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix]
  ext v i
  have hfd : fderiv ℝ (gradient finTwoNonDiagQuad) x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A := by
    rw [hgrad]
    exact ContinuousLinearMap.fderiv _
  have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (T v).ofLp i) (TauCeti.fderiv_gradient finTwoNonDiagQuad x)
  rw [hfd] at h0
  change ((TauCeti.hessianOperator finTwoNonDiagQuad x) v).ofLp i = _
  rw [← h0]
  rfl

private lemma posDef_finTwoNonDiagB : finTwoNonDiagB.PosDef := by
  have hsym : finTwoNonDiagB.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [finTwoNonDiagB]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (finTwoNonDiagB *ᵥ v) =
      (4 / 15 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) + (1 / 30 : ℝ) * (v 0 + v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, finTwoNonDiagB,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  rw [hquad]
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  rcases hv01 with h0 | h1 <;> positivity

private lemma finTwoNonDiagB_rayleigh (v : Fin 2 → ℝ) :
    (4 / 15 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (finTwoNonDiagB *ᵥ v) ∧
      v ⬝ᵥ (finTwoNonDiagB *ᵥ v) ≤ (1 / 3 : ℝ) * (v ⬝ᵥ v) := by
  have hquad : v ⬝ᵥ (finTwoNonDiagB *ᵥ v) =
      (1 / 30 : ℝ) * (9 * v 0 ^ 2 + 2 * v 0 * v 1 + 9 * v 1 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, finTwoNonDiagB, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  rw [hquad, hvv]
  exact ⟨by nlinarith [sq_nonneg (v 0 + v 1)], by nlinarith [sq_nonneg (v 0 - v 1)]⟩

private lemma eigenvalues_eq_of_eq_finTwoNonDiagB {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.PosDef) (hBeq : B = finTwoNonDiagB) (i : Fin 2) :
    (4 / 15 : ℝ) ≤ hB.isHermitian.eigenvalues i ∧ hB.isHermitian.eigenvalues i ≤ 1 / 3 := by
  subst hBeq
  exact (eigenvalues_mem_Icc_iff_rayleigh hB.isHermitian).mpr finTwoNonDiagB_rayleigh i

private lemma min_max_eigenvalues_eq_of_eq_finTwoNonDiagB {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.PosDef) (hBeq : B = finTwoNonDiagB) :
    hB.isHermitian.isSymm.minEigenvalue = 4 / 15 ∧
      hB.isHermitian.isSymm.maxEigenvalue = 1 / 3 := by
  subst hBeq
  have hsym := hB.isHermitian.isSymm
  have hminmax := (eigenvalues_mem_Icc_iff_min_max hB.isHermitian).mp
    (eigenvalues_eq_of_eq_finTwoNonDiagB hB rfl)
  have hv1 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have he1 : finTwoNonDiagB *ᵥ ![1, -1] = (4 / 15 : ℝ) • ![1, -1] := by
    ext i
    fin_cases i <;>
      norm_num [finTwoNonDiagB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv2 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have he2 : finTwoNonDiagB *ᵥ ![1, 1] = (1 / 3 : ℝ) • ![1, 1] := by
    ext i
    fin_cases i <;>
      norm_num [finTwoNonDiagB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨le_antisymm (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv1 he1).1 hminmax.1,
    le_antisymm hminmax.2 (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv2 he2).2⟩

private lemma genBFGSUpdate_of_residual_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {dg d y : Fin n → ℝ} (hres : d - B *ᵥ dg = 0) :
    genBFGSUpdate B dg d y = B := by
  ext i j
  have hcoord : ∀ k : Fin n, d k - (B *ᵥ dg) k = 0 := fun k ↦ congrFun hres k
  simp [genBFGSUpdate_apply, hres, hcoord]

private lemma loaBfgsPair_finTwoNonDiag (γ : ℝ) (k : ℕ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let s₀ : LoaBfgsState 2 := loaBfgsInitState finTwoNonDiagQuad x₀ 0
    loaBfgsPair loaWeightsInit γ finTwoNonDiagQuad x₀ s₀ (k + 1) =
      (((1 - γ) ^ (k + 1)) • x₀,
        ⟨((1 - γ) ^ k) • x₀,
          gradient finTwoNonDiagQuad (((1 - γ) ^ k) • x₀),
          finTwoNonDiagB⟩) := by
  intro x₀ s₀
  have hgrad_smul : ∀ c : ℝ,
      gradient finTwoNonDiagQuad (c • x₀) = (3 * c) • x₀ := fun c ↦ by
    ext i
    fin_cases i <;>
      simp [gradient_finTwoNonDiagQuad, x₀] <;>
      ring
  have hB_x0 : finTwoNonDiagB *ᵥ x₀.ofLp = (1 / 3 : ℝ) • x₀.ofLp := by
    ext i
    fin_cases i <;>
      norm_num [finTwoNonDiagB, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  induction k with
  | zero =>
    have hgrad0 : gradient finTwoNonDiagQuad 0 = 0 := by
      ext i
      fin_cases i <;> simp [gradient_finTwoNonDiagQuad]
    have hgrad_x0 : gradient finTwoNonDiagQuad x₀ = (3 : ℝ) • x₀ := by
      simpa using hgrad_smul 1
    have hinit : initInvHess finTwoNonDiagQuad x₀ 0 =
        (4 / 15 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hinner : ⟪gradient finTwoNonDiagQuad x₀ - gradient finTwoNonDiagQuad 0, x₀ - 0⟫_ℝ =
          (6 : ℝ) := by
        rw [hgrad0, sub_zero, sub_zero, hgrad_x0, real_inner_smul_left,
          PiLp.inner_apply]
        norm_num [x₀, Fin.sum_univ_two]
      have hnorm : ‖gradient finTwoNonDiagQuad x₀ - gradient finTwoNonDiagQuad 0‖ ^ 2 =
          (18 : ℝ) := by
        rw [hgrad0, sub_zero, hgrad_x0, ← real_inner_self_eq_norm_sq,
          real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply]
        norm_num [x₀, Fin.sum_univ_two]
      rw [initInvHess_def, initBBGamma_def, hinner, hnorm]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hy0 : loaModel loaWeightsInit (loaBfgsOracle finTwoNonDiagQuad x₀ s₀ γ) =
        ![1, 1] := by
      ext i
      rw [loaModel_eq_col_one_of_isBfgsInit isBfgsInitWeights_loaWeightsInit,
        loaBfgsOracle_col_one]
      fin_cases i <;> simp [s₀, x₀]
    have hB0 : genBFGSUpdate ((4 / 15 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ![3, 3] ![1, 1] ![1, 1] = finTwoNonDiagB := by
      ext i j
      simp only [genBFGSUpdate_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_two, finTwoNonDiagB, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [loaBfgsPair_succ, loaBfgsPair_zero]
    rw [loaBfgsStep_def]
    dsimp only
    have hdg0 : (gradient finTwoNonDiagQuad x₀ - s₀.gradPrev).ofLp = ![3, 3] := by
      ext i
      fin_cases i <;> simp [s₀, hgrad0, gradient_finTwoNonDiagQuad, x₀] <;> norm_num
    have hd0 : (x₀ - s₀.xPrev).ofLp = ![1, 1] := by
      ext i
      fin_cases i <;> simp [s₀, x₀]
    have hs0_inv : s₀.invHess = (4 / 15 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hinit
    rw [hy0, hdg0, hd0, hs0_inv, hB0]
    refine Prod.ext ?_ ?_
    · rw [hgrad_x0]
      change x₀ - γ • WithLp.toLp 2 (finTwoNonDiagB *ᵥ ((3 : ℝ) • x₀.ofLp)) =
        ((1 - γ) ^ 1) • x₀
      rw [Matrix.mulVec_smul, hB_x0, smul_smul]
      ext i
      fin_cases i <;> simp [x₀]
    · simp [pow_zero]
  | succ k ih =>
    rw [loaBfgsPair_succ, ih]
    rw [loaBfgsStep_def]
    dsimp only
    set a := (1 - γ) ^ (k + 1)
    set b := (1 - γ) ^ k
    have hy : loaModel loaWeightsInit (loaBfgsOracle finTwoNonDiagQuad (a • x₀)
        ⟨b • x₀, gradient finTwoNonDiagQuad (b • x₀), finTwoNonDiagB⟩ γ) =
        (a • x₀ - b • x₀).ofLp := by
      ext i
      rw [loaModel_eq_col_one_of_isBfgsInit isBfgsInitWeights_loaWeightsInit,
        loaBfgsOracle_col_one]
    have hdg : (gradient finTwoNonDiagQuad (a • x₀) -
        gradient finTwoNonDiagQuad (b • x₀)).ofLp =
        (3 * (a - b)) • x₀.ofLp := by
      rw [hgrad_smul a, hgrad_smul b, ← sub_smul]
      ext i
      simp [mul_sub]
    have hd : (a • x₀ - b • x₀).ofLp = (a - b) • x₀.ofLp := by
      rw [← sub_smul]
      rfl
    have hres : (a • x₀ - b • x₀).ofLp - finTwoNonDiagB *ᵥ (gradient finTwoNonDiagQuad (a • x₀) -
        gradient finTwoNonDiagQuad (b • x₀)).ofLp = 0 := by
      rw [hd, hdg, Matrix.mulVec_smul, hB_x0, smul_smul]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have hBnext : genBFGSUpdate finTwoNonDiagB (gradient finTwoNonDiagQuad (a • x₀) -
        gradient finTwoNonDiagQuad (b • x₀)).ofLp (a • x₀ - b • x₀).ofLp
        (loaModel loaWeightsInit (loaBfgsOracle finTwoNonDiagQuad (a • x₀)
          ⟨b • x₀, gradient finTwoNonDiagQuad (b • x₀), finTwoNonDiagB⟩ γ)) =
        finTwoNonDiagB :=
      genBFGSUpdate_of_residual_eq_zero hres
    rw [hBnext]
    refine Prod.ext ?_ rfl
    rw [hgrad_smul a]
    change a • x₀ - γ • WithLp.toLp 2 (finTwoNonDiagB *ᵥ ((3 * a) • x₀.ofLp)) =
      ((1 - γ) ^ (k + 2)) • x₀
    rw [Matrix.mulVec_smul, hB_x0, smul_smul, WithLp.toLp_smul, WithLp.toLp_ofLp, smul_smul,
      ← sub_smul]
    congr 1
    dsimp only [a]
    ring

private lemma loaBfgsIter_finTwoNonDiag (γ : ℝ) (k : ℕ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let s₀ : LoaBfgsState 2 := loaBfgsInitState finTwoNonDiagQuad x₀ 0
    loaBfgsIter loaWeightsInit γ finTwoNonDiagQuad x₀ s₀ k = ((1 - γ) ^ k) • x₀ := by
  intro x₀ s₀
  cases k with
  | zero => simp [loaBfgsIter_zero]
  | succ k => exact congrArg Prod.fst (loaBfgsPair_finTwoNonDiag γ k)

private lemma loaBfgsMatrix_finTwoNonDiag (γ : ℝ) (k : ℕ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let s₀ : LoaBfgsState 2 := loaBfgsInitState finTwoNonDiagQuad x₀ 0
    loaBfgsMatrix loaWeightsInit γ finTwoNonDiagQuad x₀ s₀ k = finTwoNonDiagB := by
  intro x₀ s₀
  exact congrArg (fun p ↦ p.2.invHess) (loaBfgsPair_finTwoNonDiag γ k)

/-- Non-degenerate `Fin 2` non-vacuity witness for the main convergence theorem (`thm_convergence`),
with non-diagonal Hessian `[[2, 1], [1, 2]]` (`L = 3`), non-diagonal positive definite
approximations `B_k = (1 / 30) • [[9, 1], [1, 9]]` having distinct eigenvalues `c = 4 / 15` and
`C = 1 / 3`, step-size `γ = 1 / 2 < 2 / (C * L) = 2`, and explicit convergence of both `f(x_k)`
and `‖∇f(x_k)‖` to `0`. -/
theorem exists_finTwo_convergence_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : LoaWeights) (γ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (s₀ : LoaBfgsState 2) (L c C : ℝ)
      (hB_pd : ∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k).PosDef),
      L = 3 ∧ c = 4 / 15 ∧ C = 1 / 3 ∧ γ = 1 / 2 ∧ c < C ∧
        s₀ = loaBfgsInitState f x₀ 0 ∧
        IsObjFn f ∧
        TauCeti.HasLipschitzGrad L f (gradient f) ∧
        0 < c ∧ 0 < C ∧ 0 < γ ∧ γ < 2 / (C * L) ∧
        (hessianMatrix f 0) 0 1 ≠ 0 ∧
        (∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k) 0 1 ≠ 0) ∧
        (∀ k : ℕ, (hB_pd k).isHermitian.isSymm.minEigenvalue = c ∧
          (hB_pd k).isHermitian.isSymm.maxEigenvalue = C) ∧
        (∀ k : ℕ, ∀ i : Fin 2,
          c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
            (hB_pd k).isHermitian.eigenvalues i ≤ C) ∧
        Antitone (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) ∧
        Tendsto (fun k ↦ f (loaBfgsIter θ γ f x₀ s₀ k)) atTop (𝓝 0) ∧
        Summable (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖ ^ 2) ∧
        Tendsto (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖) atTop (𝓝 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let s₀ : LoaBfgsState 2 := loaBfgsInitState finTwoNonDiagQuad x₀ 0
  have hB_eq : ∀ k : ℕ, loaBfgsMatrix loaWeightsInit (1 / 2) finTwoNonDiagQuad x₀ s₀ k =
      finTwoNonDiagB := fun k ↦ loaBfgsMatrix_finTwoNonDiag (1 / 2) k
  have hB_pd : ∀ k : ℕ,
      (loaBfgsMatrix loaWeightsInit (1 / 2) finTwoNonDiagQuad x₀ s₀ k).PosDef := fun k ↦ by
    rw [hB_eq k]
    exact posDef_finTwoNonDiagB
  have hB_eig : ∀ k : ℕ, ∀ i : Fin 2,
      (4 / 15 : ℝ) ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ 1 / 3 :=
    fun k i ↦ eigenvalues_eq_of_eq_finTwoNonDiagB (hB_pd k) (hB_eq k) i
  have hB_minmax : ∀ k : ℕ,
      (hB_pd k).isHermitian.isSymm.minEigenvalue = 4 / 15 ∧
        (hB_pd k).isHermitian.isSymm.maxEigenvalue = 1 / 3 :=
    fun k ↦ min_max_eigenvalues_eq_of_eq_finTwoNonDiagB (hB_pd k) (hB_eq k)
  have hconv := thm_convergence loaWeightsInit (1 / 2) x₀ s₀
    isObjFn_finTwoNonDiagQuad hasLipschitzGrad_finTwoNonDiagQuad
    (by norm_num) (by norm_num) hB_pd hB_eig (by norm_num) (Or.inr (by norm_num))
  have hf_val : ∀ k : ℕ,
      finTwoNonDiagQuad (loaBfgsIter loaWeightsInit (1 / 2) finTwoNonDiagQuad x₀ s₀ k) =
        3 * ((1 / 4 : ℝ) ^ k) := by
    intro k
    rw [loaBfgsIter_finTwoNonDiag (1 / 2) k]
    have hpow : ((1 - (1 / 2 : ℝ)) ^ k) ^ 2 = (1 / 4) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    simp only [finTwoNonDiagQuad, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    linarith [hpow]
  have hf_tend : Tendsto
      (fun k ↦ finTwoNonDiagQuad (loaBfgsIter loaWeightsInit (1 / 2) finTwoNonDiagQuad x₀ s₀ k))
      atTop (𝓝 0) := by
    simp_rw [hf_val]
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    simpa using h0.const_mul (3 : ℝ)
  refine ⟨finTwoNonDiagQuad, loaWeightsInit, 1 / 2, x₀, s₀, 3, 4 / 15, 1 / 3, hB_pd,
    rfl, rfl, rfl, rfl, by norm_num, rfl, isObjFn_finTwoNonDiagQuad,
    hasLipschitzGrad_finTwoNonDiagQuad, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    ?_, hB_minmax, hB_eig, hconv.1, hf_tend, hconv.2.2.1, hconv.2.2.2⟩
  · rw [hessianMatrix_finTwoNonDiagQuad]
    norm_num
  · intro k
    rw [hB_eq k]
    norm_num [finTwoNonDiagB]

/-- Critical-stepsize counterexample in `Fin 2`: at `γ = 2 = 2 / (C * L)` on the non-diagonal
quadratic `finTwoNonDiagQuad`, all standing and local hypotheses of the convergence theorem hold
at the boundary `γ = 2 / (C * L)` (`IsObjFn`, `3`-Lipschitz gradient, `PosDef` non-diagonal
matrices `B_k` with eigenvalues in `[4 / 15, 1 / 3]`, `0 < γ`), yet `x_k = ((-1) ^ k) • x₀` and
`‖∇f(x_k)‖` does not converge to `0`. -/
theorem not_convergence_at_critical_stepsize :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : LoaWeights) (γ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (s₀ : LoaBfgsState 2) (L c C : ℝ)
      (hB_pd : ∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k).PosDef),
      L = 3 ∧ c = 4 / 15 ∧ C = 1 / 3 ∧ γ = 2 ∧ γ = 2 / (C * L) ∧
        s₀ = loaBfgsInitState f x₀ 0 ∧
        IsObjFn f ∧
        TauCeti.HasLipschitzGrad L f (gradient f) ∧
        0 < c ∧ 0 < C ∧ 0 < γ ∧
        (hessianMatrix f 0) 0 1 ≠ 0 ∧
        (∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k) 0 1 ≠ 0) ∧
        (∀ k : ℕ, ∀ i : Fin 2,
          c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
            (hB_pd k).isHermitian.eigenvalues i ≤ C) ∧
        (∀ k : ℕ, loaBfgsIter θ γ f x₀ s₀ k = ((-1 : ℝ) ^ k) • x₀) ∧
        ¬ Tendsto (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖) atTop (𝓝 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let s₀ : LoaBfgsState 2 := loaBfgsInitState finTwoNonDiagQuad x₀ 0
  have hB_eq : ∀ k : ℕ, loaBfgsMatrix loaWeightsInit 2 finTwoNonDiagQuad x₀ s₀ k =
      finTwoNonDiagB := fun k ↦ loaBfgsMatrix_finTwoNonDiag 2 k
  have hB_pd : ∀ k : ℕ,
      (loaBfgsMatrix loaWeightsInit 2 finTwoNonDiagQuad x₀ s₀ k).PosDef := fun k ↦ by
    rw [hB_eq k]
    exact posDef_finTwoNonDiagB
  have hB_eig : ∀ k : ℕ, ∀ i : Fin 2,
      (4 / 15 : ℝ) ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ 1 / 3 :=
    fun k i ↦ eigenvalues_eq_of_eq_finTwoNonDiagB (hB_pd k) (hB_eq k) i
  have hx_eq : ∀ k : ℕ,
      loaBfgsIter loaWeightsInit 2 finTwoNonDiagQuad x₀ s₀ k = ((-1 : ℝ) ^ k) • x₀ := by
    intro k
    simpa [show (1 - (2 : ℝ)) = -1 by norm_num] using loaBfgsIter_finTwoNonDiag 2 k
  have hnorm_sq : ∀ k : ℕ,
      ‖gradient finTwoNonDiagQuad (loaBfgsIter loaWeightsInit 2 finTwoNonDiagQuad x₀ s₀ k)‖ ^ 2 =
        18 := by
    intro k
    rw [hx_eq k, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [gradient_finTwoNonDiagQuad, PiLp.smul_apply, smul_eq_mul, x₀, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    linarith [hpow]
  have hnot_tend : ¬ Tendsto
      (fun k ↦ ‖gradient finTwoNonDiagQuad
        (loaBfgsIter loaWeightsInit 2 finTwoNonDiagQuad x₀ s₀ k)‖)
      atTop (𝓝 0) := by
    intro h
    have hsq : Tendsto (fun _ : ℕ ↦ (18 : ℝ)) atTop (𝓝 (0 ^ 2)) := (h.pow 2).congr hnorm_sq
    simp at hsq
  refine ⟨finTwoNonDiagQuad, loaWeightsInit, 2, x₀, s₀, 3, 4 / 15, 1 / 3, hB_pd,
    rfl, rfl, rfl, rfl, by norm_num, rfl, isObjFn_finTwoNonDiagQuad,
    hasLipschitzGrad_finTwoNonDiagQuad, by norm_num, by norm_num, by norm_num, ?_, ?_,
    hB_eig, hx_eq, hnot_tend⟩
  · rw [hessianMatrix_finTwoNonDiagQuad]
    norm_num
  · intro k
    rw [hB_eq k]
    norm_num [finTwoNonDiagB]

/-- Minimal `Fin 1` critical-stepsize counterexample at `γ = 2 = 2 / (C * L)`: for
`f(x) = (1 / 2) * ‖x‖ ^ 2`, `L = 1`, `c = C = 1`, `x₀ = ![1]`, `x_{-1} = 0`, we have
`loaBfgsMatrix = 1` at every step, `loaBfgsIter = ((-1) ^ k) • x₀`, `‖∇f(x_k)‖ = 1` for all `k`,
and `¬ Tendsto (fun k ↦ ‖∇f(x_k)‖) atTop (𝓝 0)`. -/
theorem not_convergence_at_critical_stepsize_finOne :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (θ : LoaWeights) (γ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (s₀ : LoaBfgsState 1) (L c C : ℝ)
      (hB_pd : ∀ k : ℕ, (loaBfgsMatrix θ γ f x₀ s₀ k).PosDef),
      L = 1 ∧ c = 1 ∧ C = 1 ∧ γ = 2 ∧ γ = 2 / (C * L) ∧
        s₀ = loaBfgsInitState f x₀ 0 ∧
        IsObjFn f ∧
        TauCeti.HasLipschitzGrad L f (gradient f) ∧
        0 < c ∧ 0 < C ∧ 0 < γ ∧
        (∀ k : ℕ, loaBfgsMatrix θ γ f x₀ s₀ k = 1) ∧
        (∀ k : ℕ, ∀ i : Fin 1,
          c ≤ (hB_pd k).isHermitian.eigenvalues i ∧
            (hB_pd k).isHermitian.eigenvalues i ≤ C) ∧
        (∀ k : ℕ, loaBfgsIter θ γ f x₀ s₀ k = ((-1 : ℝ) ^ k) • x₀) ∧
        (∀ k : ℕ, ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖ = 1) ∧
        ¬ Tendsto (fun k ↦ ‖gradient f (loaBfgsIter θ γ f x₀ s₀ k)‖) atTop (𝓝 0) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let s₀ : LoaBfgsState 1 := loaBfgsInitState f x₀ 0
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient f x = x := fun x ↦ by
    simpa [f] using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) 1 0 x
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) :=
    hasLipschitzGrad_of_isObjFn isObjFn_half_norm_sq zero_le_one fun x y ↦ by
      rw [hgrad x, hgrad y, one_mul]
  have hpair : ∀ k : ℕ,
      loaBfgsPair loaWeightsInit 2 f x₀ s₀ (k + 1) =
        (((-1 : ℝ) ^ (k + 1)) • x₀,
          ⟨((-1 : ℝ) ^ k) • x₀, ((-1 : ℝ) ^ k) • x₀, 1⟩) := by
    intro k
    induction k with
    | zero =>
      have hinit : initInvHess f x₀ 0 = (4 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        have hinner : ⟪gradient f x₀ - gradient f 0, x₀ - 0⟫_ℝ = 1 := by
          rw [hgrad, hgrad, sub_zero, PiLp.inner_apply]
          norm_num [x₀]
        have hnorm : ‖gradient f x₀ - gradient f 0‖ ^ 2 = 1 := by
          rw [hgrad, hgrad, sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          norm_num [x₀]
        rw [initInvHess_def, initBBGamma_def, hinner, hnorm]
        ext i j
        fin_cases i
        fin_cases j
        norm_num
      have hy0 : loaModel loaWeightsInit (loaBfgsOracle f x₀ s₀ 2) = ![1] := by
        ext i
        fin_cases i
        rw [loaModel_eq_col_one_of_isBfgsInit isBfgsInitWeights_loaWeightsInit,
          loaBfgsOracle_col_one]
        simp [s₀, x₀]
      have hB0 : genBFGSUpdate ((4 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ![1] ![1] ![1] = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp only [genBFGSUpdate_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
          Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        norm_num
      rw [loaBfgsPair_succ, loaBfgsPair_zero]
      rw [loaBfgsStep_def]
      dsimp only
      have hdg0 : (gradient f x₀ - s₀.gradPrev).ofLp = ![1] := by
        ext i
        fin_cases i
        simp [s₀, hgrad, x₀]
      have hd0 : (x₀ - s₀.xPrev).ofLp = ![1] := by
        ext i
        fin_cases i
        simp [s₀, x₀]
      have hs0_inv : s₀.invHess = (4 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := hinit
      rw [hy0, hdg0, hd0, hs0_inv, hB0, hgrad]
      refine Prod.ext ?_ (by simp)
      rw [Matrix.one_mulVec]
      ext i
      fin_cases i
      simp [x₀]
      norm_num
    | succ k ih =>
      rw [loaBfgsPair_succ, ih]
      rw [loaBfgsStep_def]
      dsimp only
      have hres : (((-1 : ℝ) ^ (k + 1)) • x₀ - ((-1 : ℝ) ^ k) • x₀).ofLp -
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (gradient f (((-1 : ℝ) ^ (k + 1)) • x₀) - ((-1 : ℝ) ^ k) • x₀).ofLp = 0 := by
        rw [hgrad, Matrix.one_mulVec, sub_self]
      have hBnext : genBFGSUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (gradient f (((-1 : ℝ) ^ (k + 1)) • x₀) - ((-1 : ℝ) ^ k) • x₀).ofLp
          (((-1 : ℝ) ^ (k + 1)) • x₀ - ((-1 : ℝ) ^ k) • x₀).ofLp
          (loaModel loaWeightsInit (loaBfgsOracle f (((-1 : ℝ) ^ (k + 1)) • x₀)
            ⟨((-1 : ℝ) ^ k) • x₀, ((-1 : ℝ) ^ k) • x₀, 1⟩ 2)) = 1 :=
        genBFGSUpdate_of_residual_eq_zero hres
      rw [hBnext, hgrad, Matrix.one_mulVec]
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
      ring
  have hx_eq : ∀ k : ℕ, loaBfgsIter loaWeightsInit 2 f x₀ s₀ k = ((-1 : ℝ) ^ k) • x₀ := by
    intro k
    cases k with
    | zero => simp [loaBfgsIter_zero]
    | succ k => exact congrArg Prod.fst (hpair k)
  have hB_eq : ∀ k : ℕ, loaBfgsMatrix loaWeightsInit 2 f x₀ s₀ k = 1 := by
    intro k
    exact congrArg (fun p ↦ p.2.invHess) (hpair k)
  have hB_pd : ∀ k : ℕ, (loaBfgsMatrix loaWeightsInit 2 f x₀ s₀ k).PosDef := fun k ↦ by
    rw [hB_eq k]
    exact Matrix.PosDef.one
  have hB_eig : ∀ k : ℕ, ∀ i : Fin 1,
      (1 : ℝ) ≤ (hB_pd k).isHermitian.eigenvalues i ∧
        (hB_pd k).isHermitian.eigenvalues i ≤ 1 := by
    intro k i
    have hRay : ∀ v : Fin 1 → ℝ,
        (1 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (loaBfgsMatrix loaWeightsInit 2 f x₀ s₀ k *ᵥ v) ∧
          v ⬝ᵥ (loaBfgsMatrix loaWeightsInit 2 f x₀ s₀ k *ᵥ v) ≤ (1 : ℝ) * (v ⬝ᵥ v) := by
      intro v
      rw [hB_eq k, Matrix.one_mulVec, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    exact (eigenvalues_mem_Icc_iff_rayleigh (hB_pd k).isHermitian).mpr hRay i
  have hx0_norm : ‖x₀‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq]
    simp [x₀]
  have hgrad_norm : ∀ k : ℕ, ‖gradient f (loaBfgsIter loaWeightsInit 2 f x₀ s₀ k)‖ = 1 := by
    intro k
    rw [hgrad, hx_eq k, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
      hx0_norm, mul_one]
  have hnot_tend : ¬ Tendsto
      (fun k ↦ ‖gradient f (loaBfgsIter loaWeightsInit 2 f x₀ s₀ k)‖) atTop (𝓝 0) := by
    intro h
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      h.congr hgrad_norm
    have h0 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
    norm_num at h0
  exact ⟨f, loaWeightsInit, 2, x₀, s₀, 1, 1, 1, hB_pd, rfl, rfl, rfl, rfl, by norm_num, rfl,
    isObjFn_half_norm_sq, hsmooth, one_pos, one_pos, by norm_num, hB_eq, hB_eig, hx_eq,
    hgrad_norm, hnot_tend⟩

end WitnessAndCounterexamples

end Papers.arxiv_2405_18222
