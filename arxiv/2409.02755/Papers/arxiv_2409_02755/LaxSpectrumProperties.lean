module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2409_02755.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of Eigenvalues of the Lax and Stability Spectra

This module establishes the discrete symmetries of the spatial Lax spectral problem for the
massive Thirring model (MTM), spectral multiplicity lower bounds on the real axis, a simplicity
criterion on the imaginary axis with an existential counterexample on the zero background, the
Laurent-polynomial factorization and Vieta relations for the characteristic function $P(\lambda)$,
and spectral stability criteria along the real, imaginary, and diagonal axes.

## Main declarations

- `isLaxSpectralSolution_neg`, `isLaxSpectralSolution_conj`, `isLaxSpectralSolution_neg_conj`,
  `isLaxSpectralSolution_inv`: fourfold discrete symmetries of the spatial Lax ODE system.
- `isInLaxSpectrum_neg`, `isInLaxSpectrum_conj`, `isInLaxSpectrum_neg_conj`,
  `isInLaxSpectrum_inv`: induced symmetries of the Lax spectrum.
- `LaxBoundedEigenspace`: the $\mathbb{C}$-submodule of globally bounded solutions to the
  spatial Lax spectral problem at parameter $\lambda \in \mathbb{C}$.
- `laxSpectrum_real_linearIndependent`, `laxSpectrum_real_not_simple`: multiplicity at least two
  for nonzero real Lax eigenvalues.
- `laxSpectrum_imag_simple_iff`, `cor2_existential_counterexample`: universal simplicity
  criterion for nonzero purely imaginary Lax eigenvalues and an existential counterexample on the
  zero background.
- `characteristicP_eq_factor`, `characteristicP_eq_zero_iff_roots`,
  `vieta_of_characteristicP_roots`: factorization of $P(\lambda)$ and Vieta relations.
- `prop_real`, `prop_imag_case1`, `prop_imag_case2`, `prop_imag_case3`, `prop_diag`: spectral
  stability conditions for $\Lambda^2 = -P(\lambda)$ on the real, imaginary, and diagonal loci.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_02755

open Complex

/-! ### Private Derivative and Complex-Algebra Helpers -/

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (starRingEnd ℂ ∘ f) (starRingEnd ℂ (deriv f x)) x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt

private lemma hasDerivAt_neg_conj_comp {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (-(starRingEnd ℂ ∘ f)) (-starRingEnd ℂ (deriv f x)) x :=
  (hasDerivAt_conj_comp hf).neg

private lemma isBoundedSpinor_conj_neg {p q : ℝ → ℂ} (hb : IsBoundedSpinor p q) :
    IsBoundedSpinor (starRingEnd ℂ ∘ q) (-(starRingEnd ℂ ∘ p)) := by
  rcases (isBoundedSpinor_def p q).mp hb with ⟨C, hC⟩
  exact ⟨C, fun x ↦ ⟨by simpa [Complex.norm_conj] using (hC x).2,
    by simpa [norm_neg, Complex.norm_conj] using (hC x).1⟩⟩

private lemma isBoundedSpinor_conj_pos {p q : ℝ → ℂ} (hb : IsBoundedSpinor p q) :
    IsBoundedSpinor (starRingEnd ℂ ∘ q) (starRingEnd ℂ ∘ p) := by
  rcases (isBoundedSpinor_def p q).mp hb with ⟨C, hC⟩
  exact ⟨C, fun x ↦ ⟨by simpa [Complex.norm_conj] using (hC x).2,
    by simpa [Complex.norm_conj] using (hC x).1⟩⟩

private lemma isBoundedSpinor_neg_snd {p q : ℝ → ℂ} (hb : IsBoundedSpinor p q) :
    IsBoundedSpinor p (-q) := by
  rcases (isBoundedSpinor_def p q).mp hb with ⟨C, hC⟩
  exact ⟨C, fun x ↦ ⟨(hC x).1, by simpa [norm_neg] using (hC x).2⟩⟩

private lemma isBoundedSpinor_swap_neg {p q : ℝ → ℂ} (hb : IsBoundedSpinor p q) :
    IsBoundedSpinor q (-p) := by
  rcases (isBoundedSpinor_def p q).mp hb with ⟨C, hC⟩
  exact ⟨C, fun x ↦ ⟨(hC x).2, by simpa [norm_neg] using (hC x).1⟩⟩

/-! ### Fourfold Symmetries of the Spatial Lax Spectral Problem -/

/-- Negation symmetry of the spatial Lax spectral problem: if `(p, q)` is a solution at
spectral parameter `\lambda`, then `(p, -q)` is a solution at `-\lambda`. -/
theorem isLaxSpectralSolution_neg {U V : ℝ → ℂ} {lam : ℂ} {p q : ℝ → ℂ}
    (h : IsLaxSpectralSolution U V lam p q) :
    IsLaxSpectralSolution U V (-lam) p (-q) := by
  intro x; rcases h x with ⟨hp, hq, hdp, hdq⟩
  refine ⟨hp, hq.neg, ?_, ?_⟩
  · rw [hdp]; simp only [laxMatrixL_00, laxMatrixL_01, Pi.neg_apply]; ring
  · rw [(hq.hasDerivAt.neg).deriv, hdq]
    simp only [laxMatrixL_10, laxMatrixL_11, Pi.neg_apply]; ring

/-- Conjugation symmetry of the spatial Lax spectral problem: if `(p, q)` is a solution at
spectral parameter `\lambda`, then `(\bar{q}, -\bar{p})` is a solution at `\bar{\lambda}`. -/
theorem isLaxSpectralSolution_conj {U V : ℝ → ℂ} {lam : ℂ} {p q : ℝ → ℂ}
    (h : IsLaxSpectralSolution U V lam p q) :
    IsLaxSpectralSolution U V (starRingEnd ℂ lam)
      (starRingEnd ℂ ∘ q) (-(starRingEnd ℂ ∘ p)) := by
  intro x; rcases h x with ⟨hp, hq, hdp, hdq⟩
  have hdq' := hasDerivAt_conj_comp hq
  have hdp' := hasDerivAt_neg_conj_comp hp
  refine ⟨hdq'.differentiableAt, hdp'.differentiableAt, ?_, ?_⟩
  · rw [hdq'.deriv]; have hc := congrArg (starRingEnd ℂ) hdq
    simp only [map_add, map_mul, map_sub, map_div₀, map_neg, map_pow, map_one, map_ofNat,
      Complex.conj_I, laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
      Function.comp_apply, Pi.neg_apply, Complex.conj_ofReal] at hc ⊢
    linear_combination hc
  · rw [hdp'.deriv]; have hc := congrArg (starRingEnd ℂ) hdp
    simp only [map_add, map_mul, map_sub, map_div₀, map_neg, map_pow, map_one, map_ofNat,
      Complex.conj_I, starRingEnd_self_apply, laxMatrixL_00, laxMatrixL_01, laxMatrixL_10,
      laxMatrixL_11, Function.comp_apply, Pi.neg_apply, Complex.conj_ofReal] at hc ⊢
    linear_combination -hc

/-- Combined negation-conjugation symmetry of the spatial Lax spectral problem: if `(p, q)` is a
solution at `\lambda`, then `(\bar{q}, \bar{p})` is a solution at `-\bar{\lambda}`. -/
theorem isLaxSpectralSolution_neg_conj {U V : ℝ → ℂ} {lam : ℂ} {p q : ℝ → ℂ}
    (h : IsLaxSpectralSolution U V lam p q) :
    IsLaxSpectralSolution U V (-starRingEnd ℂ lam)
      (starRingEnd ℂ ∘ q) (starRingEnd ℂ ∘ p) := by
  have h1 := isLaxSpectralSolution_neg (isLaxSpectralSolution_conj h)
  rwa [show -(-(starRingEnd ℂ ∘ p)) = starRingEnd ℂ ∘ p from neg_neg _] at h1

/-- Inversion symmetry of the spatial Lax spectral problem when `V = \bar{U}` and
`\lambda \neq 0`: if `(p, q)` is a solution at `\lambda`, then `(q, -p)` is a solution at
`\lambda^{-1}`. -/
theorem isLaxSpectralSolution_inv {U V : ℝ → ℂ} {lam : ℂ} {p q : ℝ → ℂ}
    (hV : V = starRingEnd ℂ ∘ U) (hlam : lam ≠ 0)
    (h : IsLaxSpectralSolution U V lam p q) :
    IsLaxSpectralSolution U V lam⁻¹ q (-p) := by
  intro x; rcases h x with ⟨hp, hq, hdp, hdq⟩
  have hVx : V x = starRingEnd ℂ (U x) := congrFun hV x
  have hnorm : Complex.normSq (U x) = Complex.normSq (V x) := by rw [hVx, Complex.normSq_conj]
  refine ⟨hq, hp.neg, ?_, ?_⟩
  · rw [hdq]; simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
      Pi.neg_apply, hnorm, hVx, starRingEnd_self_apply]; field_simp [hlam]; ring
  · rw [(hp.hasDerivAt.neg).deriv, hdp]
    simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
      Pi.neg_apply, hnorm, hVx, starRingEnd_self_apply]; field_simp [hlam]; ring

/-- Negation symmetry of the Lax spectrum: `\lambda \in \sigma_L \implies -\lambda \in
\sigma_L`. -/
theorem isInLaxSpectrum_neg {U V : ℝ → ℂ} {lam : ℂ} (h : IsInLaxSpectrum U V lam) :
    IsInLaxSpectrum U V (-lam) := by
  rcases h with ⟨hlam, p, q, hsol, hb, x0, hx0⟩
  exact ⟨neg_ne_zero.mpr hlam, p, -q, isLaxSpectralSolution_neg hsol,
    isBoundedSpinor_neg_snd hb, x0, by simpa [Pi.neg_apply, neg_ne_zero] using hx0⟩

/-- Conjugation symmetry of the Lax spectrum: `\lambda \in \sigma_L \implies \bar{\lambda} \in
\sigma_L`. -/
theorem isInLaxSpectrum_conj {U V : ℝ → ℂ} {lam : ℂ} (h : IsInLaxSpectrum U V lam) :
    IsInLaxSpectrum U V (starRingEnd ℂ lam) := by
  rcases h with ⟨hlam, p, q, hsol, hb, x0, hx0⟩
  exact ⟨(map_ne_zero (starRingEnd ℂ)).mpr hlam, starRingEnd ℂ ∘ q, -(starRingEnd ℂ ∘ p),
    isLaxSpectralSolution_conj hsol, isBoundedSpinor_conj_neg hb, x0,
    by simpa [Function.comp_apply, Pi.neg_apply, neg_ne_zero] using hx0.symm⟩

/-- Combined negation-conjugation symmetry of the Lax spectrum: `\lambda \in \sigma_L \implies
-\bar{\lambda} \in \sigma_L`. -/
theorem isInLaxSpectrum_neg_conj {U V : ℝ → ℂ} {lam : ℂ} (h : IsInLaxSpectrum U V lam) :
    IsInLaxSpectrum U V (-starRingEnd ℂ lam) :=
  isInLaxSpectrum_neg (isInLaxSpectrum_conj h)

/-- Inversion symmetry of the Lax spectrum when `V = \bar{U}`: `\lambda \in \sigma_L \implies
\lambda^{-1} \in \sigma_L`. -/
theorem isInLaxSpectrum_inv {U V : ℝ → ℂ} {lam : ℂ} (hV : V = starRingEnd ℂ ∘ U)
    (h : IsInLaxSpectrum U V lam) :
    IsInLaxSpectrum U V lam⁻¹ := by
  rcases h with ⟨hlam, p, q, hsol, hb, x0, hx0⟩
  exact ⟨inv_ne_zero hlam, q, -p, isLaxSpectralSolution_inv hV hlam hsol,
    isBoundedSpinor_swap_neg hb, x0, by simpa [Pi.neg_apply, neg_ne_zero] using hx0.symm⟩

/-! ### Bounded Lax Eigenspace, Real-Axis Multiplicity, and Imaginary-Axis Simplicity -/

/-- The `\mathbb{C}`-submodule of globally bounded solutions `(p, q)` to the spatial Lax
spectral problem at spectral parameter `\lambda \in \mathbb{C}`. -/
def LaxBoundedEigenspace (U V : ℝ → ℂ) (lam : ℂ) :
    Submodule ℂ ((ℝ → ℂ) × (ℝ → ℂ)) where
  carrier := {pq | IsLaxSpectralSolution U V lam pq.1 pq.2 ∧ IsBoundedSpinor pq.1 pq.2}
  zero_mem' := ⟨fun _ ↦ ⟨differentiableAt_const 0, differentiableAt_const 0,
    by simp [Prod.fst_zero, Prod.snd_zero], by simp [Prod.fst_zero, Prod.snd_zero]⟩,
    ⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩⟩
  add_mem' := by
    rintro ⟨p1, q1⟩ ⟨p2, q2⟩ ⟨hsol1, hb1⟩ ⟨hsol2, hb2⟩
    refine ⟨fun x ↦ ?_, ?_⟩
    · rcases hsol1 x with ⟨hp1, hq1, hdp1, hdq1⟩; rcases hsol2 x with ⟨hp2, hq2, hdp2, hdq2⟩
      refine ⟨hp1.add hp2, hq1.add hq2, ?_, ?_⟩
      · have hdp : deriv (fun t ↦ p1 t + p2 t) x = deriv p1 x + deriv p2 x :=
          (hp1.hasDerivAt.add hp2.hasDerivAt).deriv
        change deriv (fun t ↦ p1 t + p2 t) x = laxMatrixL (U x) (V x) lam 0 0 * (p1 x + p2 x) +
          laxMatrixL (U x) (V x) lam 0 1 * (q1 x + q2 x)
        rw [hdp, hdp1, hdp2]; ring
      · have hdq : deriv (fun t ↦ q1 t + q2 t) x = deriv q1 x + deriv q2 x :=
          (hq1.hasDerivAt.add hq2.hasDerivAt).deriv
        change deriv (fun t ↦ q1 t + q2 t) x = laxMatrixL (U x) (V x) lam 1 0 * (p1 x + p2 x) +
          laxMatrixL (U x) (V x) lam 1 1 * (q1 x + q2 x)
        rw [hdq, hdq1, hdq2]; ring
    · rcases hb1 with ⟨C1, hC1⟩; rcases hb2 with ⟨C2, hC2⟩
      exact ⟨C1 + C2, fun x ↦ ⟨(norm_add_le _ _).trans (add_le_add (hC1 x).1 (hC2 x).1),
        (norm_add_le _ _).trans (add_le_add (hC1 x).2 (hC2 x).2)⟩⟩
  smul_mem' := by
    rintro c ⟨p, q⟩ ⟨hsol, hb⟩
    refine ⟨fun x ↦ ?_, ?_⟩
    · rcases hsol x with ⟨hp, hq, hdp, hdq⟩
      refine ⟨hp.const_smul c, hq.const_smul c, ?_, ?_⟩
      · have hdp' : deriv (fun t ↦ c * p t) x = c * deriv p x :=
          (hp.hasDerivAt.const_smul c).deriv
        change deriv (fun t ↦ c * p t) x = laxMatrixL (U x) (V x) lam 0 0 * (c * p x) +
          laxMatrixL (U x) (V x) lam 0 1 * (c * q x)
        rw [hdp', hdp]; ring
      · have hdq' : deriv (fun t ↦ c * q t) x = c * deriv q x :=
          (hq.hasDerivAt.const_smul c).deriv
        change deriv (fun t ↦ c * q t) x = laxMatrixL (U x) (V x) lam 1 0 * (c * p x) +
          laxMatrixL (U x) (V x) lam 1 1 * (c * q x)
        rw [hdq', hdq]; ring
    · rcases hb with ⟨C, hC⟩
      exact ⟨‖c‖ * C, fun x ↦
        ⟨by simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using
          mul_le_mul_of_nonneg_left (hC x).1 (norm_nonneg c),
        by simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using
          mul_le_mul_of_nonneg_left (hC x).2 (norm_nonneg c)⟩⟩

theorem mem_laxBoundedEigenspace_iff {U V : ℝ → ℂ} {lam : ℂ} {pq : (ℝ → ℂ) × (ℝ → ℂ)} :
    pq ∈ LaxBoundedEigenspace U V lam ↔
      IsLaxSpectralSolution U V lam pq.1 pq.2 ∧ IsBoundedSpinor pq.1 pq.2 :=
  Iff.rfl

/-- On the nonzero real axis, any nontrivial bounded Lax eigenpair `(p, q)` and its conjugate
partner `(\bar{q}, -\bar{p})` are two `\mathbb{C}`-linearly independent bounded solutions of
the spatial Lax spectral problem. -/
theorem laxSpectrum_real_linearIndependent {U V : ℝ → ℂ} {lam : ℝ}
    {p q : ℝ → ℂ} (hsol : IsLaxSpectralSolution U V (lam : ℂ) p q)
    (hb : IsBoundedSpinor p q) (hx0 : ∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) :
    IsLaxSpectralSolution U V (lam : ℂ) (starRingEnd ℂ ∘ q) (-(starRingEnd ℂ ∘ p)) ∧
    IsBoundedSpinor (starRingEnd ℂ ∘ q) (-(starRingEnd ℂ ∘ p)) ∧
    LinearIndependent ℂ ![(p, q), (starRingEnd ℂ ∘ q, -(starRingEnd ℂ ∘ p))] := by
  refine ⟨by simpa using isLaxSpectralSolution_conj hsol, isBoundedSpinor_conj_neg hb, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  rcases hx0 with ⟨x0, hx0⟩
  have h1 : g 0 * p x0 + g 1 * starRingEnd ℂ (q x0) = 0 := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using congrFun (congrArg Prod.fst hg) x0
  have h2 : starRingEnd ℂ (g 0) * starRingEnd ℂ (q x0) - starRingEnd ℂ (g 1) * p x0 = 0 := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg] using
      congrArg (starRingEnd ℂ) (congrFun (congrArg Prod.snd hg) x0)
  have hnorm_sum : g 0 * starRingEnd ℂ (g 0) + g 1 * starRingEnd ℂ (g 1) = 0 := by
    rcases hx0 with hp_ne | hq_ne
    · exact (mul_eq_zero.mp (by linear_combination starRingEnd ℂ (g 0) * h1 - g 1 * h2 :
        (g 0 * starRingEnd ℂ (g 0) + g 1 * starRingEnd ℂ (g 1)) * p x0 = 0)).resolve_right hp_ne
    · exact (mul_eq_zero.mp (by linear_combination starRingEnd ℂ (g 1) * h1 + g 0 * h2 :
        (g 0 * starRingEnd ℂ (g 0) + g 1 * starRingEnd ℂ (g 1)) *
          starRingEnd ℂ (q x0) = 0)).resolve_right ((map_ne_zero (starRingEnd ℂ)).mpr hq_ne)
  have hre : Complex.normSq (g 0) + Complex.normSq (g 1) = 0 := by
    simpa [Complex.mul_conj] using congrArg Complex.re hnorm_sum
  rw [Fin.forall_fin_two]
  exact ⟨Complex.normSq_eq_zero.mp
      (le_antisymm (by linarith [Complex.normSq_nonneg (g 1)]) (Complex.normSq_nonneg (g 0))),
    Complex.normSq_eq_zero.mp
      (le_antisymm (by linarith [Complex.normSq_nonneg (g 0)]) (Complex.normSq_nonneg (g 1)))⟩

/-- Any finite-dimensional `\mathbb{C}`-subspace of `LaxBoundedEigenspace U V \lambda` for
`\lambda \in \mathbb{R}` containing a nontrivial solution `(p, q)` and its conjugate partner
has dimension at least `2`. -/
theorem laxSpectrum_real_subspace_finrank_ge_two {U V : ℝ → ℂ} {lam : ℝ}
    {p q : ℝ → ℂ} (hsol : IsLaxSpectralSolution U V (lam : ℂ) p q)
    (hb : IsBoundedSpinor p q) (hx0 : ∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0)
    (W : Submodule ℂ (LaxBoundedEigenspace U V (lam : ℂ))) [FiniteDimensional ℂ W]
    (hv1 : (⟨(p, q), ⟨hsol, hb⟩⟩ : LaxBoundedEigenspace U V (lam : ℂ)) ∈ W)
    (hv2 : (⟨(starRingEnd ℂ ∘ q, -(starRingEnd ℂ ∘ p)),
      ⟨(laxSpectrum_real_linearIndependent hsol hb hx0).1,
       (laxSpectrum_real_linearIndependent hsol hb hx0).2.1⟩⟩ :
      LaxBoundedEigenspace U V (lam : ℂ)) ∈ W) :
    2 ≤ Module.finrank ℂ W := by
  let v1 : W := ⟨⟨(p, q), ⟨hsol, hb⟩⟩, hv1⟩
  let v2 : W := ⟨⟨(starRingEnd ℂ ∘ q, -(starRingEnd ℂ ∘ p)),
    ⟨(laxSpectrum_real_linearIndependent hsol hb hx0).1,
     (laxSpectrum_real_linearIndependent hsol hb hx0).2.1⟩⟩, hv2⟩
  let f : W →ₗ[ℂ] (ℝ → ℂ) × (ℝ → ℂ) :=
    (LaxBoundedEigenspace U V (lam : ℂ)).subtype.comp W.subtype
  have hcomp : f ∘ ![v1, v2] = ![(p, q), (starRingEnd ℂ ∘ q, -(starRingEnd ℂ ∘ p))] := by
    ext i : 1; fin_cases i <;> rfl
  have hli : LinearIndependent ℂ ![v1, v2] := LinearIndependent.of_comp f
    (by rw [hcomp]; exact (laxSpectrum_real_linearIndependent hsol hb hx0).2.2)
  simpa using hli.fintype_card_le_finrank

/-- No nonzero real Lax eigenvalue is simple: `Module.finrank ℂ (LaxBoundedEigenspace U V
\lambda) \neq 1` whenever `\lambda \in \mathbb{R}` belongs to the Lax spectrum. -/
theorem laxSpectrum_real_not_simple {U V : ℝ → ℂ} {lam : ℝ}
    (hspec : IsInLaxSpectrum U V (lam : ℂ)) :
    Module.finrank ℂ (LaxBoundedEigenspace U V (lam : ℂ)) ≠ 1 := by
  intro hfin; rcases hspec with ⟨_, p, q, hsol, hb, hx0⟩
  have hfinite : FiniteDimensional ℂ (LaxBoundedEigenspace U V (lam : ℂ)) :=
    Module.finite_of_finrank_pos (by omega)
  have hge := laxSpectrum_real_subspace_finrank_ge_two hsol hb hx0 ⊤ trivial trivial
  rw [finrank_top] at hge; omega

private lemma conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z = z⁻¹ :=
  (Complex.inv_eq_conj (by simpa [Complex.normSq_eq_norm_sq] using hz)).symm

private lemma conj_quot_mul_unit {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hca : c - a ≠ 0) :
    starRingEnd ℂ ((a - b) / (c - a)) * b = c * ((a - b) / (c - a)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hca))
  simp only [map_div₀, map_sub, conj_eq_inv_of_norm_eq_one ha,
    conj_eq_inv_of_norm_eq_one hb, conj_eq_inv_of_norm_eq_one hc]
  field_simp [ha0, hb0, hc0, hca, hac]; ring

private lemma conj_I_quot_mul_unit {a c : ℂ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hca : c - a ≠ 0) :
    starRingEnd ℂ ((-I * (a + c)) / (c - a)) * c = c * ((-I * (a + c)) / (c - a)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hca))
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, map_add, map_sub,
    conj_eq_inv_of_norm_eq_one ha, conj_eq_inv_of_norm_eq_one hc]
  field_simp [ha0, hc0, hca, hac]; ring

private lemma collinear_of_conj_quot {p1 q1 p2 q2 : ℝ → ℂ} {c1 c2 denom rhs : ℂ}
    (hq1_ne : ∃ x1 : ℝ, q1 x1 ≠ 0) (hdenom : denom ≠ 0)
    (hc1 : ∀ x : ℝ, p1 x = c1 * starRingEnd ℂ (q1 x))
    (hc2 : ∀ x : ℝ, p2 x = c2 * starRingEnd ℂ (q2 x))
    (hrel : ∀ x : ℝ, denom * starRingEnd ℂ (q1 x) = rhs * starRingEnd ℂ (q2 x))
    (halg : starRingEnd ℂ (rhs / denom) * c2 = c1 * (rhs / denom)) :
    ∃ k : ℂ, (p2, q2) = k • (p1, q1) := by
  let alpha : ℂ := starRingEnd ℂ (rhs / denom)
  have hq12 : ∀ x : ℝ, q1 x = alpha * q2 x := fun x ↦ by
    have h := congrArg (starRingEnd ℂ) (hrel x)
    simp only [map_mul, starRingEnd_self_apply] at h
    have hcs : starRingEnd ℂ denom ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hdenom
    dsimp only [alpha]; rw [map_div₀]; apply mul_left_cancel₀ hcs
    calc starRingEnd ℂ denom * q1 x = starRingEnd ℂ rhs * q2 x := h
      _ = starRingEnd ℂ denom * ((starRingEnd ℂ rhs / starRingEnd ℂ denom) * q2 x) := by
          field_simp [hcs]
  have hp12 : ∀ x : ℝ, p1 x = alpha * p2 x := fun x ↦ by
    rw [hc1 x, hq12 x, map_mul, hc2 x]; dsimp only [alpha]; rw [starRingEnd_self_apply]
    linear_combination -starRingEnd ℂ (q2 x) * halg
  have halpha0 : alpha ≠ 0 := fun ha0 ↦ by
    rcases hq1_ne with ⟨x1, hx1⟩; have h := hq12 x1; rw [ha0, zero_mul] at h; exact hx1 h
  refine ⟨alpha⁻¹, Prod.ext ?_ ?_⟩ <;> ext x <;> simp [hp12, hq12, halpha0]

private lemma collinear_of_add_smul_eq_zero {p1 q1 p2 q2 : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ¬ ∃ x0 : ℝ, (p1 + c • p2) x0 ≠ 0 ∨ (q1 + c • q2) x0 ≠ 0) :
    ∃ k : ℂ, (p2, q2) = k • (p1, q1) := by
  refine ⟨-c⁻¹, Prod.ext ?_ ?_⟩ <;> ext x
  · have hx : p1 x + c * p2 x = 0 := by by_contra hne; exact h ⟨x, Or.inl hne⟩
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    calc p2 x = c⁻¹ * (p1 x + c * p2 x) - c⁻¹ * p1 x := by field_simp [hc]; ring
      _ = -c⁻¹ * p1 x := by rw [hx, mul_zero, zero_sub, neg_mul]
  · have hx : q1 x + c * q2 x = 0 := by by_contra hne; exact h ⟨x, Or.inr hne⟩
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    calc q2 x = c⁻¹ * (q1 x + c * q2 x) - c⁻¹ * q1 x := by field_simp [hc]; ring
      _ = -c⁻¹ * q1 x := by rw [hx, mul_zero, zero_sub, neg_mul]

private lemma exists_snd_ne_zero_of_eq_mul_conj {p q : ℝ → ℂ} {c : ℂ}
    (hpq : ∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) (hrel : ∀ x : ℝ, p x = c * starRingEnd ℂ (q x)) :
    ∃ x1 : ℝ, q x1 ≠ 0 := by
  rcases hpq with ⟨x0, hp0 | hq0⟩
  · exact ⟨x0, fun h ↦ hp0 (by rw [hrel x0, h, map_zero, mul_zero])⟩
  · exact ⟨x0, hq0⟩

private lemma spinor_collinear_of_unit_conj_relation
    {p1 q1 p2 q2 : ℝ → ℂ} (hp1q1 : ∃ x0 : ℝ, p1 x0 ≠ 0 ∨ q1 x0 ≠ 0)
    (hcrit : ∀ p q : ℝ → ℂ, (p = p1 ∧ q = q1) ∨ (p = p2 ∧ q = q2) ∨
      (p = p1 + p2 ∧ q = q1 + q2) ∨ (p = p1 + I • p2 ∧ q = q1 + I • q2) →
      (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) →
      ∃ c2 : ℂ, ‖c2‖ = 1 ∧ ∀ x : ℝ, p x = c2 * starRingEnd ℂ (q x)) :
    ∃ k : ℂ, (p2, q2) = k • (p1, q1) := by
  by_cases hp2q2 : ∃ x0 : ℝ, p2 x0 ≠ 0 ∨ q2 x0 ≠ 0
  · rcases hcrit p1 q1 (Or.inl ⟨rfl, rfl⟩) hp1q1 with ⟨c1, hc1_norm, hc1⟩
    rcases hcrit p2 q2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hp2q2 with ⟨c2, hc2_norm, hc2⟩
    have hq1_ne := exists_snd_ne_zero_of_eq_mul_conj hp1q1 hc1
    have hq2_ne := exists_snd_ne_zero_of_eq_mul_conj hp2q2 hc2
    by_cases hsum : ∃ x0 : ℝ, (p1 + p2) x0 ≠ 0 ∨ (q1 + q2) x0 ≠ 0
    · rcases hcrit (p1 + p2) (q1 + q2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hsum with
        ⟨u1, hu1_norm, hu1⟩
      have hrel1 : ∀ x : ℝ,
          (c1 - u1) * starRingEnd ℂ (q1 x) = (u1 - c2) * starRingEnd ℂ (q2 x) := fun x ↦ by
        have h := hu1 x; simp only [Pi.add_apply, map_add] at h
        rw [hc1 x, hc2 x] at h; linear_combination h
      by_cases hu1_eq : u1 = c1
      · have hc12 : c1 = c2 := by
          rcases hq2_ne with ⟨x2, hx2⟩; have h := hrel1 x2; rw [hu1_eq, sub_self, zero_mul] at h
          exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right
            ((map_ne_zero (starRingEnd ℂ)).mpr hx2))
        by_cases hisum : ∃ x0 : ℝ, (p1 + I • p2) x0 ≠ 0 ∨ (q1 + I • q2) x0 ≠ 0
        · rcases hcrit (p1 + I • p2) (q1 + I • q2)
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hisum with ⟨u2, hu2_norm, hu2⟩
          have hrel2 : ∀ x : ℝ, (c1 - u2) * starRingEnd ℂ (q1 x) =
              (-I * (u2 + c1)) * starRingEnd ℂ (q2 x) := fun x ↦ by
            have h := hu2 x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
              Complex.conj_I] at h
            rw [hc1 x, hc2 x, ← hc12] at h; linear_combination h
          by_cases hu2_eq : u2 = c1
          · exfalso; rcases hq2_ne with ⟨x2, hx2⟩
            have h := hrel2 x2; rw [hu2_eq, sub_self, zero_mul] at h
            have hc1_ne : c1 ≠ 0 := fun h0 ↦ by simp [h0] at hc1_norm
            have hmul_ne : -I * (c1 + c1) ≠ 0 := by
              rw [show c1 + c1 = 2 * c1 from by ring]
              exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero two_ne_zero hc1_ne)
            exact hx2 ((map_eq_zero (starRingEnd ℂ)).mp
              ((mul_eq_zero.mp h.symm).resolve_left hmul_ne))
          · have hcu2 : c1 - u2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu2_eq)
            exact collinear_of_conj_quot hq1_ne hcu2 hc1 (fun x ↦ by rw [hc2 x, ← hc12])
              hrel2 (conj_I_quot_mul_unit hu2_norm hc1_norm hcu2)
        · exact collinear_of_add_smul_eq_zero I_ne_zero hisum
      · have hcu1 : c1 - u1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1_eq)
        exact collinear_of_conj_quot hq1_ne hcu1 hc1 hc2 hrel1
          (conj_quot_mul_unit hu1_norm hc2_norm hc1_norm hcu1)
    · exact collinear_of_add_smul_eq_zero one_ne_zero (by simpa using hsum)
  · refine ⟨0, Prod.ext ?_ ?_⟩ <;> ext x
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, zero_mul]
      by_contra hne; exact hp2q2 ⟨x, Or.inl hne⟩
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, zero_mul]
      by_contra hne; exact hp2q2 ⟨x, Or.inr hne⟩

private lemma spinor_ne_zero_of_exists {U V : ℝ → ℂ} {lam : ℂ} {p q : ℝ → ℂ}
    (hmem : IsLaxSpectralSolution U V lam p q ∧ IsBoundedSpinor p q)
    (hx0 : ∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) :
    (⟨(p, q), hmem⟩ : LaxBoundedEigenspace U V lam) ≠ 0 := by
  intro h0
  rcases hx0 with ⟨x0, hp0 | hq0⟩
  · exact hp0 (congrFun (congrArg (fun v ↦ v.1.1) h0) x0)
  · exact hq0 (congrFun (congrArg (fun v ↦ v.1.2) h0) x0)

/-- Simplicity criterion on the imaginary axis: for `\lambda = i \beta \in \sigma_L`
(`\beta \in \mathbb{R} \setminus \{0\}`), the bounded Lax eigenspace has dimension `1` if and
only if every nontrivial bounded eigenpair `(p, q)` satisfies `p = c_2 \bar{q}` for some
`c_2 \in \mathbb{C}` with `\|c_2\| = 1`. -/
theorem laxSpectrum_imag_simple_iff {U V : ℝ → ℂ} {beta : ℝ}
    (hspec : IsInLaxSpectrum U V (I * (beta : ℂ))) :
    Module.finrank ℂ (LaxBoundedEigenspace U V (I * (beta : ℂ))) = 1 ↔
      ∀ p q : ℝ → ℂ,
        IsLaxSpectralSolution U V (I * (beta : ℂ)) p q →
        IsBoundedSpinor p q →
        (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) →
        ∃ c2 : ℂ, ‖c2‖ = 1 ∧ ∀ x : ℝ, p x = c2 * starRingEnd ℂ (q x) := by
  constructor
  · intro hfin p q hsol hb hx0
    have hconj_lam : -starRingEnd ℂ (I * (beta : ℂ)) = I * (beta : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hsol' : IsLaxSpectralSolution U V (I * (beta : ℂ))
        (starRingEnd ℂ ∘ q) (starRingEnd ℂ ∘ p) := by
      simpa [hconj_lam] using isLaxSpectralSolution_neg_conj hsol
    let v1 : LaxBoundedEigenspace U V (I * (beta : ℂ)) := ⟨(p, q), ⟨hsol, hb⟩⟩
    let v2 : LaxBoundedEigenspace U V (I * (beta : ℂ)) :=
      ⟨(starRingEnd ℂ ∘ q, starRingEnd ℂ ∘ p), ⟨hsol', isBoundedSpinor_conj_pos hb⟩⟩
    have hv1_ne : v1 ≠ 0 := spinor_ne_zero_of_exists ⟨hsol, hb⟩ hx0
    have hfinite : FiniteDimensional ℂ (LaxBoundedEigenspace U V (I * (beta : ℂ))) :=
      Module.finite_of_finrank_pos (by omega)
    rcases (finrank_eq_one_iff_of_ne_zero' v1 hv1_ne).mp hfin v2 with ⟨c, hc_eq⟩
    have hp_rel : ∀ x : ℝ, c * p x = starRingEnd ℂ (q x) := fun x ↦ by
      simpa [v1, v2] using congrFun (congrArg (fun v ↦ v.1.1) hc_eq) x
    have hq_rel : ∀ x : ℝ, c * q x = starRingEnd ℂ (p x) := fun x ↦ by
      simpa [v1, v2] using congrFun (congrArg (fun v ↦ v.1.2) hc_eq) x
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rcases hx0 with ⟨x0, hp0 | hq0⟩
      · have h := hq_rel x0; rw [h0, zero_mul] at h
        exact hp0 ((map_eq_zero (starRingEnd ℂ)).mp h.symm)
      · have h := hp_rel x0; rw [h0, zero_mul] at h
        exact hq0 ((map_eq_zero (starRingEnd ℂ)).mp h.symm)
    let c2 : ℂ := c⁻¹
    have hp_c2 : ∀ x : ℝ, p x = c2 * starRingEnd ℂ (q x) := fun x ↦ by
      rw [← hp_rel x, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rcases exists_snd_ne_zero_of_eq_mul_conj hx0 hp_c2 with ⟨x1, hx1⟩
    have hc2_mul : c2 * starRingEnd ℂ c2 = 1 := by
      have h1 := hq_rel x1; rw [hp_c2 x1, map_mul, starRingEnd_self_apply] at h1
      have h2 : q x1 = (c2 * starRingEnd ℂ c2) * q x1 := by
        calc q x1 = c2 * (c * q x1) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
          _ = c2 * (starRingEnd ℂ c2 * q x1) := by rw [h1]
          _ = (c2 * starRingEnd ℂ c2) * q x1 := by ring
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h2 :
        (1 - c2 * starRingEnd ℂ c2) * q x1 = 0)).resolve_right hx1)).symm
    have hc2_norm : ‖c2‖ = 1 := by
      have hnsq_real : Complex.normSq c2 = 1 := by
        exact_mod_cast (by simpa [Complex.mul_conj] using hc2_mul : (Complex.normSq c2 : ℂ) = 1)
      rw [Complex.norm_def, hnsq_real, Real.sqrt_one]
    exact ⟨c2, hc2_norm, hp_c2⟩
  · intro hcrit; rcases hspec with ⟨_, p1, q1, hsol1, hb1, hx01⟩
    let E := LaxBoundedEigenspace U V (I * (beta : ℂ))
    let v1 : E := ⟨(p1, q1), ⟨hsol1, hb1⟩⟩
    have hv1_ne : v1 ≠ 0 := spinor_ne_zero_of_exists ⟨hsol1, hb1⟩ hx01
    have hspan_all : ∀ w : E, ∃ c : ℂ, c • v1 = w := by
      rintro ⟨⟨p2, q2⟩, hsol2, hb2⟩
      have hv12 : ∀ p q : ℝ → ℂ,
          (p = p1 ∧ q = q1) ∨ (p = p2 ∧ q = q2) ∨
          (p = p1 + p2 ∧ q = q1 + q2) ∨ (p = p1 + I • p2 ∧ q = q1 + I • q2) →
          (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) →
          ∃ c2 : ℂ, ‖c2‖ = 1 ∧ ∀ x : ℝ, p x = c2 * starRingEnd ℂ (q x) := by
        rintro p q (⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩) hx <;> rw [hp, hq] at hx ⊢
        · exact hcrit p1 q1 hsol1 hb1 hx
        · exact hcrit p2 q2 hsol2 hb2 hx
        · have hmem := E.add_mem (x := (p1, q1)) (y := (p2, q2)) ⟨hsol1, hb1⟩ ⟨hsol2, hb2⟩
          exact hcrit (p1 + p2) (q1 + q2) hmem.1 hmem.2 hx
        · have hmem := E.add_mem (x := (p1, q1)) (y := I • (p2, q2))
            ⟨hsol1, hb1⟩ (E.smul_mem I ⟨hsol2, hb2⟩)
          exact hcrit (p1 + I • p2) (q1 + I • q2) hmem.1 hmem.2 hx
      rcases spinor_collinear_of_unit_conj_relation hx01 hv12 with ⟨k, hk⟩
      exact ⟨k, Subtype.ext hk.symm⟩
    exact finrank_eq_one v1 hv1_ne hspan_all

private lemma hasDerivAt_exp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  simpa [mul_comm, mul_one] using (hofReal.const_mul c).cexp

private lemma norm_exp_imag_mul (c : ℂ) (hc : c.re = 0) (x : ℝ) :
    ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
  rw [show c * (x : ℂ) = ((c.im * x : ℝ) : ℂ) * I from by apply Complex.ext <;> simp [hc],
    Complex.norm_exp_ofReal_mul_I]

private lemma ode_exp_const_solution {f : ℝ → ℂ} {k : ℂ}
    (hf : ∀ x : ℝ, DifferentiableAt ℝ f x ∧ deriv f x = k * f x) :
    ∀ x : ℝ, f x = f 0 * Complex.exp (k * (x : ℂ)) := by
  let h : ℝ → ℂ := fun x ↦ f x * Complex.exp (-k * (x : ℂ))
  have hderiv : ∀ x : ℝ, deriv h x = 0 := fun x ↦ by
    rcases hf x with ⟨hfx, hdfx⟩
    have hmul := (hfx.hasDerivAt.mul (hasDerivAt_exp_const_mul (-k) x)).deriv
    change deriv h x = deriv f x * Complex.exp (-k * (x : ℂ)) +
      f x * (-k * Complex.exp (-k * (x : ℂ))) at hmul
    rw [hmul, hdfx]; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun x ↦ (hf x).1.mul (hasDerivAt_exp_const_mul (-k) x).differentiableAt) hderiv
  intro x; have hx0 : h x = h 0 := hconst x 0
  simp only [h, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hx0
  calc f x = (f x * Complex.exp (-k * (x : ℂ))) * Complex.exp (k * (x : ℂ)) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = f 0 * Complex.exp (k * (x : ℂ)) := by rw [hx0]

/-- Existential counterexample showing why universal quantification over all eigenvectors is
essential in the imaginary-axis simplicity criterion: on `(U, V) = (0, 0)` at `\lambda = 2i`,
`(p(x), q(x)) = (e^{-i \frac{15}{16} x}, e^{i \frac{15}{16} x})` is a nontrivial bounded
eigenpair satisfying `p = c_2 \bar{q}` with `c_2 = 1`, yet the bounded eigenspace has
dimension `2`. -/
theorem cor2_existential_counterexample :
    let U : ℝ → ℂ := fun _ ↦ 0
    let V : ℝ → ℂ := fun _ ↦ 0
    let lam : ℂ := 2 * I
    let p : ℝ → ℂ := fun x ↦ Complex.exp (-I * ((15 / 16 : ℝ) : ℂ) * (x : ℂ))
    let q : ℝ → ℂ := fun x ↦ Complex.exp (I * ((15 / 16 : ℝ) : ℂ) * (x : ℂ))
    IsLaxSpectralSolution U V lam p q ∧
    IsBoundedSpinor p q ∧
    (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) ∧
    (∃ c2 : ℂ, ‖c2‖ = 1 ∧ ∀ x : ℝ, p x = c2 * starRingEnd ℂ (q x)) ∧
    Module.finrank ℂ (LaxBoundedEigenspace U V lam) = 2 := by
  intro U V lam p q
  let k : ℂ := -I * ((15 / 16 : ℝ) : ℂ)
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
  have hl00 : ∀ x : ℝ, laxMatrixL (U x) (V x) lam 0 0 = k := fun _ ↦ by
    simp only [U, V, lam, k, laxMatrixL_00, Complex.normSq_zero, Complex.ofReal_zero, sub_self,
      mul_zero, add_zero]
    field_simp [I_ne_zero]; rw [hI4, Complex.I_sq]; push_cast; ring
  have hl01 : ∀ x : ℝ, laxMatrixL (U x) (V x) lam 0 1 = 0 := fun _ ↦ by simp [U, V]
  have hl10 : ∀ x : ℝ, laxMatrixL (U x) (V x) lam 1 0 = 0 := fun _ ↦ by simp [U, V]
  have hl11 : ∀ x : ℝ, laxMatrixL (U x) (V x) lam 1 1 = -k := fun _ ↦ by
    simp only [U, V, lam, k, laxMatrixL_11, Complex.normSq_zero, Complex.ofReal_zero, sub_self,
      mul_zero, sub_zero]
    field_simp [I_ne_zero]; rw [hI4, Complex.I_sq]; push_cast; ring
  have hp_eq : p = fun x : ℝ ↦ Complex.exp (k * (x : ℂ)) := by ext x; simp [p, k, mul_assoc]
  have hq_eq : q = fun x : ℝ ↦ Complex.exp (-k * (x : ℂ)) := by ext x; simp [q, k, mul_assoc]
  have hsol_p0 : IsLaxSpectralSolution U V lam p 0 := fun x ↦ by
    rw [hp_eq]
    exact ⟨(hasDerivAt_exp_const_mul k x).differentiableAt, differentiableAt_const 0,
      by rw [(hasDerivAt_exp_const_mul k x).deriv, hl00 x, hl01 x]; simp,
      by rw [deriv_zero, Pi.zero_apply, hl10 x, hl11 x]; simp⟩
  have hsol_0q : IsLaxSpectralSolution U V lam 0 q := fun x ↦ by
    rw [hq_eq]
    exact ⟨differentiableAt_const 0, (hasDerivAt_exp_const_mul (-k) x).differentiableAt,
      by rw [deriv_zero, Pi.zero_apply, hl00 x, hl01 x]; simp,
      by rw [(hasDerivAt_exp_const_mul (-k) x).deriv, hl10 x, hl11 x]; simp⟩
  have hb_p0 : IsBoundedSpinor p 0 := ⟨1, fun x ↦
    ⟨by rw [hp_eq]; exact le_of_eq (norm_exp_imag_mul k (by simp [k]) x), by simp⟩⟩
  have hb_0q : IsBoundedSpinor 0 q := ⟨1, fun x ↦
    ⟨by simp, by rw [hq_eq]; exact le_of_eq (norm_exp_imag_mul (-k) (by simp [k]) x)⟩⟩
  have hsol_pq : IsLaxSpectralSolution U V lam p q := by
    simpa using ((LaxBoundedEigenspace U V lam).add_mem
      (x := (p, 0)) (y := (0, q)) ⟨hsol_p0, hb_p0⟩ ⟨hsol_0q, hb_0q⟩).1
  have hb_pq : IsBoundedSpinor p q := ⟨1, fun x ↦
    ⟨by rw [hp_eq]; exact le_of_eq (norm_exp_imag_mul k (by simp [k]) x),
     by rw [hq_eq]; exact le_of_eq (norm_exp_imag_mul (-k) (by simp [k]) x)⟩⟩
  have hc2 : ∃ c2 : ℂ, ‖c2‖ = 1 ∧ ∀ x : ℝ, p x = c2 * starRingEnd ℂ (q x) :=
    ⟨1, norm_one, fun x ↦ by
      simp only [p, q, one_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]⟩
  refine ⟨hsol_pq, hb_pq, ⟨0, Or.inl (by simp [p])⟩, hc2, ?_⟩
  let E := LaxBoundedEigenspace U V lam
  let e0 : E := ⟨(p, 0), ⟨hsol_p0, hb_p0⟩⟩
  let e1 : E := ⟨(0, q), ⟨hsol_0q, hb_0q⟩⟩
  have hli : LinearIndependent ℂ ![e0, e1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    rw [Fin.forall_fin_two]
    exact ⟨by simpa [e0, e1, p] using congrFun (congrArg (fun v ↦ v.1.1) hg) 0,
      by simpa [e0, e1, q] using congrFun (congrArg (fun v ↦ v.1.2) hg) 0⟩
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range ![e0, e1]) := by
    rintro ⟨⟨f, g⟩, hsol_fg, hb_fg⟩ _
    have hf_ode : ∀ x : ℝ, DifferentiableAt ℝ f x ∧ deriv f x = k * f x := fun x ↦ by
      rcases hsol_fg x with ⟨hf, _, hdf, _⟩
      rw [hl00 x, hl01 x, zero_mul, add_zero] at hdf; exact ⟨hf, hdf⟩
    have hg_ode : ∀ x : ℝ, DifferentiableAt ℝ g x ∧ deriv g x = -k * g x := fun x ↦ by
      rcases hsol_fg x with ⟨_, hg, _, hdg⟩
      rw [hl10 x, hl11 x, zero_mul, zero_add] at hdg; exact ⟨hg, hdg⟩
    rw [show (⟨(f, g), ⟨hsol_fg, hb_fg⟩⟩ : E) = f 0 • e0 + g 0 • e1 from by
      ext x <;> simp [e0, e1, hp_eq, hq_eq, ode_exp_const_solution hf_ode x,
        ode_exp_const_solution hg_ode x]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)

/-! ### Factorization of `P(\lambda)` and Vieta Relations -/

/-- Product factorization of `P(\lambda)` in terms of its eight roots
`\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}\}`. -/
theorem characteristicP_eq_factor {omega b : ℝ} {lam1 lam2 lam : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hlam : lam ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    characteristicP omega b lam =
      (1 / (4 * lam ^ 4)) * (lam ^ 2 - lam1 ^ 2) * (lam ^ 2 - lam1⁻¹ ^ 2) *
        (lam ^ 2 - lam2 ^ 2) * (lam ^ 2 - lam2⁻¹ ^ 2) := by
  rw [characteristicP_def]
  have hw : (omega : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2) / 4 := by
    linear_combination (1 / 4 : ℂ) * h1
  have hb : (b : ℂ) =
      (omega : ℂ) ^ 2 - (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) / 4 := by
    linear_combination -(1 / 4 : ℂ) * h2
  rw [hb, hw]; field_simp [hlam1, hlam2, hlam]; ring

/-- Root characterization of `P(\lambda)` on `\mathbb{C}^\times` under the Vieta relations. -/
theorem characteristicP_eq_zero_iff_roots {omega b : ℝ} {lam1 lam2 lam : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hlam : lam ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    characteristicP omega b lam = 0 ↔
      lam = lam1 ∨ lam = -lam1 ∨ lam = lam1⁻¹ ∨ lam = -lam1⁻¹ ∨
      lam = lam2 ∨ lam = -lam2 ∨ lam = lam2⁻¹ ∨ lam = -lam2⁻¹ := by
  rw [characteristicP_eq_factor hlam1 hlam2 hlam h1 h2]
  have hpref : (1 / (4 * lam ^ 4) : ℂ) ≠ 0 := by simp [hlam]
  simp only [mul_eq_zero, hpref, false_or, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]; tauto

/-- Converse Vieta relations: if `\lambda_1, \lambda_2 \in \mathbb{C}^\times` are roots of
`P(\lambda)` satisfying `\lambda_1^2 \neq \lambda_2^2` and `\lambda_1^2 \lambda_2^2 \neq 1`,
then `(b, \omega)` satisfies the Vieta system. -/
theorem vieta_of_characteristicP_roots {omega b : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (hr1 : characteristicP omega b lam1 = 0) (hr2 : characteristicP omega b lam2 = 0)
    (hne1 : lam1 ^ 2 ≠ lam2 ^ 2) (hne2 : lam1 ^ 2 * lam2 ^ 2 ≠ 1) :
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) := by
  rw [characteristicP_def] at hr1 hr2
  let S1 : ℂ := lam1 ^ 2 + lam1⁻¹ ^ 2
  let S2 : ℂ := lam2 ^ 2 + lam2⁻¹ ^ 2
  have hs1 : (S1 - 2 * (omega : ℂ)) ^ 2 = 4 * (b : ℂ) := by
    linear_combination 4 * (by simpa [S1, one_div, inv_pow] using hr1 :
      (1 / 4 : ℂ) * (S1 - 2 * (omega : ℂ)) ^ 2 - (b : ℂ) = 0)
  have hs2 : (S2 - 2 * (omega : ℂ)) ^ 2 = 4 * (b : ℂ) := by
    linear_combination 4 * (by simpa [S2, one_div, inv_pow] using hr2 :
      (1 / 4 : ℂ) * (S2 - 2 * (omega : ℂ)) ^ 2 - (b : ℂ) = 0)
  have hneS : S1 ≠ S2 := fun hS ↦ by
    have hprod : (lam1 ^ 2 - lam2 ^ 2) * (lam1 ^ 2 * lam2 ^ 2 - 1) = 0 := by
      calc (lam1 ^ 2 - lam2 ^ 2) * (lam1 ^ 2 * lam2 ^ 2 - 1)
          = lam1 ^ 2 * lam2 ^ 2 * (S1 - S2) := by
              dsimp only [S1, S2]; field_simp [hlam1, hlam2]; ring
        _ = 0 := by rw [hS, sub_self, mul_zero]
    rcases mul_eq_zero.mp hprod with h | h
    · exact hne1 (sub_eq_zero.mp h)
    · exact hne2 (sub_eq_zero.mp h)
  have hneg : S1 - 2 * (omega : ℂ) = -(S2 - 2 * (omega : ℂ)) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs2.symm)).resolve_left
      (fun h ↦ hneS (by linear_combination h))
  have h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 := by
    dsimp only [S1, S2] at hneg; linear_combination -hneg
  refine ⟨h1, ?_⟩; rw [← hs1]; dsimp only [S1]; linear_combination (lam1 ^ 2 + lam1⁻¹ ^ 2) * h1

/-! ### Stability-Axis Propositions -/

private lemma re_eq_zero_of_sq_eq_neg {z Lambda : ℂ}
    (hre : 0 ≤ z.re) (him : z.im = 0) (hLam : Lambda ^ 2 = -z) :
    Lambda.re = 0 := by
  have him_sq : (Lambda ^ 2).im = (-z).im := congrArg Complex.im hLam
  simp only [sq, Complex.mul_im, Complex.neg_im, him, neg_zero] at him_sq
  rcases mul_eq_zero.mp (by linarith : Lambda.re * Lambda.im = 0) with h | h
  · exact h
  · have hre_sq : (Lambda ^ 2).re = (-z).re := congrArg Complex.re hLam
    simp only [sq, Complex.mul_re, h, mul_zero, sub_zero, Complex.neg_re] at hre_sq
    exact mul_self_eq_zero.mp (by linarith [mul_self_nonneg Lambda.re])

private lemma stability_of_eq_ofReal_nonneg {z : ℂ} {val : ℝ}
    (hz : z = (val : ℂ)) (hval : 0 ≤ val) :
    0 ≤ z.re ∧ z.im = 0 ∧ ∀ Lambda : ℂ, Lambda ^ 2 = -z → Lambda.re = 0 := by
  have hre : 0 ≤ z.re := by rw [hz, Complex.ofReal_re]; exact hval
  have him : z.im = 0 := by rw [hz, Complex.ofReal_im]
  exact ⟨hre, him, fun Lambda hLam ↦ re_eq_zero_of_sq_eq_neg hre him hLam⟩

private lemma vieta_im_eq_zero_of_b_pos {omega b : ℝ} {lam1 lam2 : ℂ} (hb : 0 < b)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    (lam1 ^ 2 + lam1⁻¹ ^ 2).im = 0 ∧ (lam2 ^ 2 + lam2⁻¹ ^ 2).im = 0 := by
  let S1 : ℂ := lam1 ^ 2 + lam1⁻¹ ^ 2
  let S2 : ℂ := lam2 ^ 2 + lam2⁻¹ ^ 2
  let d : ℝ := 4 * Real.sqrt b
  have hsum : S1 + S2 = 4 * (omega : ℂ) := by dsimp only [S1, S2]; linear_combination -h1
  have hsq : (S1 - S2) ^ 2 = (d : ℂ) ^ 2 := by
    have hsb : (Real.sqrt b : ℂ) ^ 2 = (b : ℂ) := by exact_mod_cast Real.sq_sqrt hb.le
    calc (S1 - S2) ^ 2 = (S1 + S2) ^ 2 - 4 * (S1 * S2) := by ring
      _ = (4 * (omega : ℂ)) ^ 2 - 4 * (4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ)) := by
          rw [hsum]; dsimp only [S1, S2]; rw [← h2]
      _ = (d : ℂ) ^ 2 := by dsimp only [d]; rw [← hsb]; push_cast; ring
  have him_add : (S1 + S2).im = 0 := by rw [hsum]; simp
  have him_sub : (S1 - S2).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hd | hd <;> rw [hd] <;> simp
  exact ⟨by linarith [Complex.add_im S1 S2, Complex.sub_im S1 S2],
    by linarith [Complex.add_im S1 S2, Complex.sub_im S1 S2]⟩

private lemma inv_eq_conj_mul_normSq_inv {w : ℂ} (hw : w ≠ 0) :
    w⁻¹ = starRingEnd ℂ w * ((Complex.normSq w : ℝ)⁻¹ : ℂ) := by
  have hnsq : (Complex.normSq w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw).ne'
  apply mul_left_cancel₀ hw
  rw [mul_inv_cancel₀ hw, ← mul_assoc, Complex.mul_conj, mul_inv_cancel₀ hnsq]

private lemma re_add_inv_sq_lt_two_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0)
    (him : (w ^ 2 + w⁻¹ ^ 2).im = 0) :
    (w ^ 2 + w⁻¹ ^ 2).re < 2 := by
  by_contra hge; push Not at hge
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  let s : ℝ := (w ^ 2 + w⁻¹ ^ 2).re
  let t : ℝ := Real.sqrt (s - 2)
  have hsq : (w - w⁻¹) ^ 2 = (t : ℂ) ^ 2 := by
    have ht : (t : ℂ) ^ 2 = ((s - 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hge)
    have hS : w ^ 2 + w⁻¹ ^ 2 = (s : ℂ) :=
      Complex.ext rfl (him.trans (Complex.ofReal_im s).symm)
    calc (w - w⁻¹) ^ 2 = w ^ 2 + w⁻¹ ^ 2 - 2 := by field_simp [hw0]; ring
      _ = (t : ℂ) ^ 2 := by rw [hS, ht]; push_cast; ring
  have him_sub : (w - w⁻¹).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · have h1 := congrArg Complex.im h; rw [Complex.ofReal_im] at h1; exact h1
    · have h1 := congrArg Complex.im h
      rw [Complex.neg_im, Complex.ofReal_im, neg_zero] at h1; exact h1
  have him_pos : (w - w⁻¹).im = w.im * (1 + (Complex.normSq w)⁻¹) := by
    rw [inv_eq_conj_mul_normSq_inv hw0, ← Complex.ofReal_inv]
    set r : ℝ := (Complex.normSq w)⁻¹
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero]; ring
  rw [him_pos] at him_sub
  have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  exact hw ((mul_eq_zero.mp him_sub).resolve_right (by positivity))

private lemma normSq_eq_one_of_re_im_ne_zero {w : ℂ} (hre : w.re ≠ 0) (him : w.im ≠ 0)
    (hS : (w ^ 2 + w⁻¹ ^ 2).im = 0) :
    Complex.normSq w = 1 := by
  have hw0 : w ≠ 0 := fun h ↦ hre (by simp [h])
  rw [inv_eq_conj_mul_normSq_inv hw0, ← Complex.ofReal_inv] at hS
  set r : ℝ := (Complex.normSq w)⁻¹
  simp only [sq, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, mul_zero, sub_zero, Complex.add_im] at hS
  have hr_sq : r ^ 2 = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hS :
    2 * w.re * w.im * (1 - r ^ 2) = 0)).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero hre) him))).symm
  have hr_pos : 0 < r := inv_pos.mpr (Complex.normSq_pos.mpr hw0)
  exact inv_eq_one.mp ((sq_eq_one_iff.mp hr_sq).resolve_right (by linarith))

private lemma neg_two_le_re_add_inv_sq_of_normSq_eq_one {w : ℂ}
    (hnsq : Complex.normSq w = 1) :
    (w ^ 2 + w⁻¹ ^ 2).im = 0 ∧ -2 ≤ (w ^ 2 + w⁻¹ ^ 2).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hnsq
  have hinv : w⁻¹ = starRingEnd ℂ w := by rw [inv_eq_conj_mul_normSq_inv hw0, hnsq]; simp
  have hsum : w ^ 2 + w⁻¹ ^ 2 = ((2 * (w ^ 2).re : ℝ) : ℂ) := by
    rw [hinv, ← map_pow, Complex.add_conj]
  have hle : |(w ^ 2).re| ≤ 1 := by
    calc |(w ^ 2).re| ≤ ‖w ^ 2‖ := Complex.abs_re_le_norm (w ^ 2)
      _ = Complex.normSq w := by rw [norm_pow, Complex.normSq_eq_norm_sq]
      _ = 1 := hnsq
  exact ⟨by rw [hsum, Complex.ofReal_im],
    by rw [hsum, Complex.ofReal_re]; linarith [(abs_le.mp hle).1]⟩

private lemma real_quad_factor {w : ℂ} (r : ℝ) (hw0 : w ≠ 0)
    (him : (w ^ 2 + w⁻¹ ^ 2).im = 0) :
    ((r : ℂ) ^ 2 - w ^ 2) * ((r : ℂ) ^ 2 - w⁻¹ ^ 2) =
      ((r ^ 4 - (w ^ 2 + w⁻¹ ^ 2).re * r ^ 2 + 1 : ℝ) : ℂ) := by
  let s : ℝ := (w ^ 2 + w⁻¹ ^ 2).re
  have hS : w ^ 2 + w⁻¹ ^ 2 = (s : ℂ) := Complex.ext rfl (him.trans (Complex.ofReal_im s).symm)
  calc ((r : ℂ) ^ 2 - w ^ 2) * ((r : ℂ) ^ 2 - w⁻¹ ^ 2)
      = (r : ℂ) ^ 4 - (w ^ 2 + w⁻¹ ^ 2) * (r : ℂ) ^ 2 + 1 := by field_simp [hw0]; ring
    _ = ((r ^ 4 - s * r ^ 2 + 1 : ℝ) : ℂ) := by rw [hS]; push_cast; ring

private lemma real_quad_pos {r s : ℝ} (hr : r ≠ 0) (hs : s < 2) :
    0 < r ^ 4 - s * r ^ 2 + 1 := by
  have hsq : 0 ≤ (r ^ 2 - 1) ^ 2 := sq_nonneg _
  have hterm : 0 < (2 - s) * r ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hr)
  linarith

/-- Stability along the real Lax axis: if `\lambda_1, \lambda_2 \notin \mathbb{R}`, then
`P(r) > 0` for every `r \in \mathbb{R} \setminus \{0\}`, so `\Lambda^2 = -P(r)` implies
`\mathrm{Re}(\Lambda) = 0`. -/
theorem prop_real {omega b r : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1.im ≠ 0) (hlam2 : lam2.im ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hr : r ≠ 0) :
    0 < (characteristicP omega b (r : ℂ)).re ∧
    (characteristicP omega b (r : ℂ)).im = 0 ∧
    ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b (r : ℂ) → Lambda.re = 0 := by
  have hlam1_ne : lam1 ≠ 0 := fun h ↦ hlam1 (by simp [h])
  have hlam2_ne : lam2 ≠ 0 := fun h ↦ hlam2 (by simp [h])
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hP_real : characteristicP omega b (r : ℂ) =
      (((1 / 4 : ℝ) * (r ^ 2 + 1 / r ^ 2 - 2 * omega) ^ 2 - b : ℝ) : ℂ) := by
    rw [characteristicP_def]; push_cast; ring
  have him : (characteristicP omega b (r : ℂ)).im = 0 := by rw [hP_real, Complex.ofReal_im]
  have hre : 0 < (characteristicP omega b (r : ℂ)).re := by
    by_cases hb : b ≤ 0
    · have hnonneg : 0 ≤ (characteristicP omega b (r : ℂ)).re := by
        rw [hP_real, Complex.ofReal_re]
        linarith [show 0 ≤ (1 / 4 : ℝ) * (r ^ 2 + 1 / r ^ 2 - 2 * omega) ^ 2 from by positivity]
      have hne0 : characteristicP omega b (r : ℂ) ≠ 0 := fun hP ↦ by
        rw [characteristicP_eq_zero_iff_roots hlam1_ne hlam2_ne hrC h1 h2] at hP
        have him_inv : ∀ w : ℂ, w.im ≠ 0 → (w⁻¹).im ≠ 0 := fun w hw ↦ by
          have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
          rw [inv_eq_conj_mul_normSq_inv hw0, ← Complex.ofReal_inv]
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_add]
          exact mul_ne_zero (neg_ne_zero.mpr hw) (inv_pos.mpr (Complex.normSq_pos.mpr hw0)).ne'
        rcases hP with (h | h | h | h | h | h | h | h) <;>
          · have hi := congrArg Complex.im h
            simp only [Complex.ofReal_im, Complex.neg_im, zero_eq_neg] at hi
            first
              | exact hlam1 hi | exact hlam1 hi.symm
              | exact hlam2 hi | exact hlam2 hi.symm
              | exact him_inv lam1 hlam1 hi | exact him_inv lam1 hlam1 hi.symm
              | exact him_inv lam2 hlam2 hi | exact him_inv lam2 hlam2 hi.symm
      exact lt_of_le_of_ne hnonneg (fun h ↦ hne0 (Complex.ext h.symm him))
    · push Not at hb
      rcases vieta_im_eq_zero_of_b_pos hb h1 h2 with ⟨him1, him2⟩
      have hp1 := real_quad_pos hr (re_add_inv_sq_lt_two_of_im_ne_zero hlam1 him1)
      have hp2 := real_quad_pos hr (re_add_inv_sq_lt_two_of_im_ne_zero hlam2 him2)
      have hprod : characteristicP omega b (r : ℂ) =
          (((1 / (4 * r ^ 4)) * (r ^ 4 - (lam1 ^ 2 + lam1⁻¹ ^ 2).re * r ^ 2 + 1) *
            (r ^ 4 - (lam2 ^ 2 + lam2⁻¹ ^ 2).re * r ^ 2 + 1) : ℝ) : ℂ) := by
        rw [characteristicP_eq_factor hlam1_ne hlam2_ne hrC h1 h2,
          mul_assoc _ (_ - lam1 ^ 2), mul_assoc _ (_ - lam2 ^ 2),
          real_quad_factor r hlam1_ne him1, real_quad_factor r hlam2_ne him2]
        push_cast; ring
      rw [hprod, Complex.ofReal_re]; positivity
  exact ⟨hre, him, fun Lambda hLam ↦ re_eq_zero_of_sq_eq_neg hre.le him hLam⟩

private lemma characteristicP_imag_eq_ofReal {omega b beta r1 r2 : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hbeta : beta ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hf1 : ((beta : ℂ) ^ 2 + lam1 ^ 2) * ((beta : ℂ) ^ 2 + lam1⁻¹ ^ 2) = (r1 : ℂ))
    (hf2 : ((beta : ℂ) ^ 2 + lam2 ^ 2) * ((beta : ℂ) ^ 2 + lam2⁻¹ ^ 2) = (r2 : ℂ)) :
    characteristicP omega b (I * (beta : ℂ)) =
      (((1 / (4 * beta ^ 4)) * r1 * r2 : ℝ) : ℂ) := by
  have hlam : I * (beta : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hbeta)
  rw [characteristicP_eq_factor hlam1 hlam2 hlam h1 h2]
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
  calc (1 / (4 * (I * (beta : ℂ)) ^ 4)) *
        ((I * (beta : ℂ)) ^ 2 - lam1 ^ 2) * ((I * (beta : ℂ)) ^ 2 - lam1⁻¹ ^ 2) *
        ((I * (beta : ℂ)) ^ 2 - lam2 ^ 2) * ((I * (beta : ℂ)) ^ 2 - lam2⁻¹ ^ 2)
      = (1 / (4 * (beta : ℂ) ^ 4)) *
          (((beta : ℂ) ^ 2 + lam1 ^ 2) * ((beta : ℂ) ^ 2 + lam1⁻¹ ^ 2)) *
          (((beta : ℂ) ^ 2 + lam2 ^ 2) * ((beta : ℂ) ^ 2 + lam2⁻¹ ^ 2)) := by
        field_simp [hlam1, hlam2, hbeta, I_ne_zero]; rw [hI4, Complex.I_sq]; ring
    _ = (((1 / (4 * beta ^ 4)) * r1 * r2 : ℝ) : ℂ) := by rw [hf1, hf2]; push_cast; ring

private lemma imag_unit_circle_factor {w : ℂ} (beta : ℝ) (hnsq : Complex.normSq w = 1) :
    ((beta : ℂ) ^ 2 + w ^ 2) * ((beta : ℂ) ^ 2 + w⁻¹ ^ 2) =
      ((beta ^ 4 + (w ^ 2 + w⁻¹ ^ 2).re * beta ^ 2 + 1 : ℝ) : ℂ) ∧
    0 ≤ beta ^ 4 + (w ^ 2 + w⁻¹ ^ 2).re * beta ^ 2 + 1 := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hnsq
  rcases neg_two_le_re_add_inv_sq_of_normSq_eq_one hnsq with ⟨him, hge⟩
  let s : ℝ := (w ^ 2 + w⁻¹ ^ 2).re
  have hS : w ^ 2 + w⁻¹ ^ 2 = (s : ℂ) := Complex.ext rfl (him.trans (Complex.ofReal_im s).symm)
  refine ⟨?_, ?_⟩
  · calc ((beta : ℂ) ^ 2 + w ^ 2) * ((beta : ℂ) ^ 2 + w⁻¹ ^ 2)
        = (beta : ℂ) ^ 4 + (w ^ 2 + w⁻¹ ^ 2) * (beta : ℂ) ^ 2 + 1 := by field_simp [hw0]; ring
      _ = ((beta ^ 4 + s * beta ^ 2 + 1 : ℝ) : ℂ) := by rw [hS]; push_cast; ring
  · have hsq : 0 ≤ (beta ^ 2 - 1) ^ 2 := sq_nonneg _
    have hterm : 0 ≤ (s + 2) * beta ^ 2 := mul_nonneg (by linarith) (sq_nonneg beta)
    linarith

private lemma imag_pure_imag_factor (beta beta0 : ℝ) (hbeta0 : beta0 ≠ 0) :
    ((beta : ℂ) ^ 2 + (I * (beta0 : ℂ)) ^ 2) *
      ((beta : ℂ) ^ 2 + (I * (beta0 : ℂ))⁻¹ ^ 2) =
      (((beta ^ 2 - beta0 ^ 2) * (beta ^ 2 - beta0⁻¹ ^ 2) : ℝ) : ℂ) := by
  push_cast; field_simp [hbeta0, I_ne_zero]; rw [Complex.I_sq]; ring

/-- Stability along the imaginary Lax axis (Case 1): if `\lambda_1, \lambda_2 \in \mathbb{C}
\setminus (\mathbb{R} \cup i\mathbb{R})`, then `P(i\beta) \ge 0` for all `\beta \in \mathbb{R}
\setminus \{0\}`. -/
theorem prop_imag_case1 {omega b beta : ℝ} {lam1 lam2 : ℂ}
    (hlam1_re : lam1.re ≠ 0) (hlam1_im : lam1.im ≠ 0)
    (hlam2_re : lam2.re ≠ 0) (hlam2_im : lam2.im ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hbeta : beta ≠ 0) :
    0 ≤ (characteristicP omega b (I * (beta : ℂ))).re ∧
    (characteristicP omega b (I * (beta : ℂ))).im = 0 ∧
    ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b (I * (beta : ℂ)) → Lambda.re = 0 := by
  have hlam1_ne : lam1 ≠ 0 := fun h ↦ hlam1_re (by simp [h])
  have hlam2_ne : lam2 ≠ 0 := fun h ↦ hlam2_re (by simp [h])
  by_cases hb : b ≤ 0
  · have hP_real : characteristicP omega b (I * (beta : ℂ)) =
        (((1 / 4 : ℝ) * (beta ^ 2 + 1 / beta ^ 2 + 2 * omega) ^ 2 - b : ℝ) : ℂ) := by
      have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
      rw [characteristicP_def]; push_cast; field_simp [hbeta, I_ne_zero]
      rw [hI4, Complex.I_sq]; ring
    have hsq : 0 ≤ (1 / 4 : ℝ) * (beta ^ 2 + 1 / beta ^ 2 + 2 * omega) ^ 2 := by positivity
    exact stability_of_eq_ofReal_nonneg hP_real (by linarith)
  · push Not at hb
    rcases vieta_im_eq_zero_of_b_pos hb h1 h2 with ⟨him1, him2⟩
    rcases imag_unit_circle_factor beta
      (normSq_eq_one_of_re_im_ne_zero hlam1_re hlam1_im him1) with ⟨hf1, hp1⟩
    rcases imag_unit_circle_factor beta
      (normSq_eq_one_of_re_im_ne_zero hlam2_re hlam2_im him2) with ⟨hf2, hp2⟩
    exact stability_of_eq_ofReal_nonneg
      (characteristicP_imag_eq_ofReal hlam1_ne hlam2_ne hbeta h1 h2 hf1 hf2) (by positivity)

/-- Stability along the imaginary Lax axis (Case 2): if `\|\lambda_1\| = 1` and `\lambda_2 =
i\beta_2` with `\beta_2 \ge 1`, then `P(i\beta) \ge 0` whenever `|\beta| \ge \beta_2` or
`0 < |\beta| \le \beta_2^{-1}`. -/
theorem prop_imag_case2 {omega b beta beta2 : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : ‖lam1‖ = 1) (hlam2 : lam2 = I * (beta2 : ℂ)) (hbeta2 : 1 ≤ beta2)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hbeta : beta ≠ 0) (hrest : beta2 ≤ |beta| ∨ |beta| ≤ beta2⁻¹) :
    0 ≤ (characteristicP omega b (I * (beta : ℂ))).re ∧
    (characteristicP omega b (I * (beta : ℂ))).im = 0 ∧
    ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b (I * (beta : ℂ)) → Lambda.re = 0 := by
  have hnsq1 : Complex.normSq lam1 = 1 := by rw [Complex.normSq_eq_norm_sq, hlam1, one_pow]
  have hlam1_ne : lam1 ≠ 0 := fun h ↦ by simp [h] at hlam1
  have hbeta2_pos : 0 < beta2 := by linarith
  have hlam2_ne : lam2 ≠ 0 := by
    rw [hlam2]; exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hbeta2_pos.ne')
  rcases imag_unit_circle_factor beta hnsq1 with ⟨hf1, hp1⟩
  have hf2 : ((beta : ℂ) ^ 2 + lam2 ^ 2) * ((beta : ℂ) ^ 2 + lam2⁻¹ ^ 2) =
      (((beta ^ 2 - beta2 ^ 2) * (beta ^ 2 - beta2⁻¹ ^ 2) : ℝ) : ℂ) := by
    rw [hlam2]; exact imag_pure_imag_factor beta beta2 hbeta2_pos.ne'
  have hp2 : 0 ≤ (beta ^ 2 - beta2 ^ 2) * (beta ^ 2 - beta2⁻¹ ^ 2) := by
    have hinv_le : beta2⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbeta2
    have hinv_pos : 0 < beta2⁻¹ := inv_pos.mpr hbeta2_pos
    have hinv_sq : beta2⁻¹ ^ 2 ≤ beta2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rcases hrest with hge | hle
    · have h1_sq : beta2 ^ 2 ≤ beta ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) hge
      exact mul_nonneg (sub_nonneg.mpr h1_sq) (sub_nonneg.mpr (by linarith))
    · have h2_sq : beta ^ 2 ≤ beta2⁻¹ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg beta]) hle
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by linarith)) (sub_nonpos.mpr h2_sq)
  exact stability_of_eq_ofReal_nonneg
    (characteristicP_imag_eq_ofReal hlam1_ne hlam2_ne hbeta h1 h2 hf1 hf2) (by positivity)

/-- Stability along the imaginary Lax axis (Case 3): if `\lambda_1 = i\beta_1` and `\lambda_2 =
i\beta_2` with `\beta_1 \ge \beta_2 \ge 1`, then `P(i\beta) \ge 0` on `|\beta| \ge \beta_1`,
`\beta_2^{-1} \le |\beta| \le \beta_2`, and `0 < |\beta| \le \beta_1^{-1}`. -/
theorem prop_imag_case3 {omega b beta beta1 beta2 : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1 = I * (beta1 : ℂ)) (hlam2 : lam2 = I * (beta2 : ℂ))
    (hbeta2 : 1 ≤ beta2) (hbeta1 : beta2 ≤ beta1)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hbeta : beta ≠ 0)
    (hrest : beta1 ≤ |beta| ∨ (beta2⁻¹ ≤ |beta| ∧ |beta| ≤ beta2) ∨ |beta| ≤ beta1⁻¹) :
    0 ≤ (characteristicP omega b (I * (beta : ℂ))).re ∧
    (characteristicP omega b (I * (beta : ℂ))).im = 0 ∧
    ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b (I * (beta : ℂ)) → Lambda.re = 0 := by
  have hbeta2_pos : 0 < beta2 := by linarith
  have hbeta1_pos : 0 < beta1 := by linarith
  have hlam1_ne : lam1 ≠ 0 := by
    rw [hlam1]; exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hbeta1_pos.ne')
  have hlam2_ne : lam2 ≠ 0 := by
    rw [hlam2]; exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hbeta2_pos.ne')
  have hf1 : ((beta : ℂ) ^ 2 + lam1 ^ 2) * ((beta : ℂ) ^ 2 + lam1⁻¹ ^ 2) =
      (((beta ^ 2 - beta1 ^ 2) * (beta ^ 2 - beta1⁻¹ ^ 2) : ℝ) : ℂ) := by
    rw [hlam1]; exact imag_pure_imag_factor beta beta1 hbeta1_pos.ne'
  have hf2 : ((beta : ℂ) ^ 2 + lam2 ^ 2) * ((beta : ℂ) ^ 2 + lam2⁻¹ ^ 2) =
      (((beta ^ 2 - beta2 ^ 2) * (beta ^ 2 - beta2⁻¹ ^ 2) : ℝ) : ℂ) := by
    rw [hlam2]; exact imag_pure_imag_factor beta beta2 hbeta2_pos.ne'
  have hinv1_pos : 0 < beta1⁻¹ := inv_pos.mpr hbeta1_pos
  have hinv2_pos : 0 < beta2⁻¹ := inv_pos.mpr hbeta2_pos
  have hinv12 : beta1⁻¹ ≤ beta2⁻¹ := inv_anti₀ hbeta2_pos hbeta1
  have hinv2_1 : beta2⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbeta2
  have hsq12 : beta1⁻¹ ^ 2 ≤ beta2⁻¹ ^ 2 := sq_le_sq' (by linarith) hinv12
  have hsq_m : beta2⁻¹ ^ 2 ≤ beta2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hsq21 : beta2 ^ 2 ≤ beta1 ^ 2 := sq_le_sq' (by linarith) hbeta1
  have hp : 0 ≤ ((beta ^ 2 - beta1 ^ 2) * (beta ^ 2 - beta1⁻¹ ^ 2)) *
      ((beta ^ 2 - beta2 ^ 2) * (beta ^ 2 - beta2⁻¹ ^ 2)) := by
    rcases hrest with hge | ⟨hlo, hhi⟩ | hle
    · have hb1 : beta1 ^ 2 ≤ beta ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) hge
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr (by linarith)))
        (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (by linarith)))
    · have hlo_sq : beta2⁻¹ ^ 2 ≤ beta ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith) hlo
      have hhi_sq : beta ^ 2 ≤ beta2 ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg beta]) hhi
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (by linarith)) (sub_nonneg.mpr (by linarith)))
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi_sq) (sub_nonneg.mpr hlo_sq))
    · have hb1 : beta ^ 2 ≤ beta1⁻¹ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg beta]) hle
      exact mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by linarith)) (sub_nonpos.mpr hb1))
        (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (by linarith)) (sub_nonpos.mpr (by linarith)))
  exact stability_of_eq_ofReal_nonneg
    (characteristicP_imag_eq_ofReal hlam1_ne hlam2_ne hbeta h1 h2 hf1 hf2)
    (by rw [mul_assoc]; positivity)

private lemma exp_pi_div_four_sq :
    Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) ^ 2 = I := by
  have h2 : (I * ((Real.pi / 4 : ℝ) : ℂ)) + (I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (((Real.pi / 2 : ℝ) : ℂ)) * I := by push_cast; ring
  rw [sq, ← Complex.exp_add, h2, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_neg_pi_div_four_sq :
    Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) ^ 2 = -I := by
  have h2 : (-I * ((Real.pi / 4 : ℝ) : ℂ)) + (-I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (((-(Real.pi / 2) : ℝ) : ℂ)) * I := by push_cast; ring
  rw [sq, ← Complex.exp_add, h2, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- Stability along the diagonal Lax axes: if `\lambda_1 = \alpha_1 e^{i\pi/4}` and `\lambda_2
= \alpha_1 e^{-i\pi/4}` with `\alpha_1 > 1`, then `P(\pm \alpha e^{\pm i\pi/4}) \ge 0` for all
`\alpha \in [\alpha_1^{-1}, \alpha_1]`, so `\Lambda^2 = -P(\lambda)` implies
`\mathrm{Re}(\Lambda) = 0`. -/
theorem prop_diag {omega b alpha1 alpha s1 s2 : ℝ} {lam1 lam2 lam : ℂ}
    (halpha1 : 1 < alpha1)
    (hlam1 : lam1 = (alpha1 : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))
    (hlam2 : lam2 = (alpha1 : ℂ) * Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ)))
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (halpha : alpha1⁻¹ ≤ alpha ∧ alpha ≤ alpha1)
    (hlam : lam = (s1 : ℂ) * (alpha : ℂ) *
      Complex.exp ((s2 : ℂ) * I * ((Real.pi / 4 : ℝ) : ℂ))) :
    0 ≤ (characteristicP omega b lam).re ∧
    (characteristicP omega b lam).im = 0 ∧
    ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega b lam → Lambda.re = 0 := by
  have halpha1_pos : 0 < alpha1 := by linarith
  have halpha_pos : 0 < alpha := lt_of_lt_of_le (inv_pos.mpr halpha1_pos) halpha.1
  have hlam1_ne : lam1 ≠ 0 := by
    rw [hlam1]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr halpha1_pos.ne') (Complex.exp_ne_zero _)
  have hlam2_ne : lam2 ≠ 0 := by
    rw [hlam2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr halpha1_pos.ne') (Complex.exp_ne_zero _)
  have hlam_ne : lam ≠ 0 := by
    rw [hlam]
    exact mul_ne_zero (mul_ne_zero (by rcases hs1 with rfl | rfl <;> norm_num)
      (Complex.ofReal_ne_zero.mpr halpha_pos.ne')) (Complex.exp_ne_zero _)
  have hlam1_sq : lam1 ^ 2 = (alpha1 : ℂ) ^ 2 * I := by rw [hlam1, mul_pow, exp_pi_div_four_sq]
  have hlam2_sq : lam2 ^ 2 = (alpha1 : ℂ) ^ 2 * (-I) := by
    rw [hlam2, mul_pow, exp_neg_pi_div_four_sq]
  have hlam1_inv_sq : lam1⁻¹ ^ 2 = -((alpha1 : ℂ)⁻¹ ^ 2 * I) := by
    rw [inv_pow, hlam1_sq]; field_simp [halpha1_pos.ne', I_ne_zero]; rw [Complex.I_sq]; ring
  have hlam2_inv_sq : lam2⁻¹ ^ 2 = (alpha1 : ℂ)⁻¹ ^ 2 * I := by
    rw [inv_pow, hlam2_sq]; field_simp [halpha1_pos.ne', I_ne_zero]; rw [Complex.I_sq]
  have hs2_sq : (s2 : ℂ) ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have hlam_sq : lam ^ 2 = (s2 : ℂ) * (alpha : ℂ) ^ 2 * I := by
    rw [hlam]
    have hs1_sq : (s1 : ℂ) ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    rcases hs2 with rfl | rfl
    · simp only [Complex.ofReal_one, one_mul]
      rw [mul_pow, mul_pow, hs1_sq, one_mul, exp_pi_div_four_sq]
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
      have harg : -(I * ((Real.pi / 4 : ℝ) : ℂ)) = -I * ((Real.pi / 4 : ℝ) : ℂ) := by ring
      rw [mul_pow, mul_pow, hs1_sq, one_mul, harg, exp_neg_pi_div_four_sq]; ring
  have hlam4 : lam ^ 4 = -((alpha : ℂ) ^ 4) := by
    calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
      _ = (s2 : ℂ) ^ 2 * (alpha : ℂ) ^ 4 * I ^ 2 := by rw [hlam_sq]; ring
      _ = -((alpha : ℂ) ^ 4) := by rw [hs2_sq, Complex.I_sq]; ring
  have hprod : characteristicP omega b lam =
      (((-(1 / (4 * alpha ^ 4)) * (alpha ^ 4 - alpha1 ^ 4) *
        (alpha ^ 4 - alpha1⁻¹ ^ 4)) : ℝ) : ℂ) := by
    rw [characteristicP_eq_factor hlam1_ne hlam2_ne hlam_ne h1 h2,
      hlam4, hlam_sq, hlam1_sq, hlam1_inv_sq, hlam2_sq, hlam2_inv_sq]
    push_cast
    calc (1 / (4 * -((alpha : ℂ) ^ 4))) *
          ((s2 : ℂ) * (alpha : ℂ) ^ 2 * I - (alpha1 : ℂ) ^ 2 * I) *
          ((s2 : ℂ) * (alpha : ℂ) ^ 2 * I - -((alpha1 : ℂ)⁻¹ ^ 2 * I)) *
          ((s2 : ℂ) * (alpha : ℂ) ^ 2 * I - (alpha1 : ℂ) ^ 2 * -I) *
          ((s2 : ℂ) * (alpha : ℂ) ^ 2 * I - (alpha1 : ℂ)⁻¹ ^ 2 * I)
        = (1 / (4 * -((alpha : ℂ) ^ 4))) *
            (((s2 : ℂ) ^ 2 * (alpha : ℂ) ^ 4 * I ^ 2 - (alpha1 : ℂ) ^ 4 * I ^ 2) *
             ((s2 : ℂ) ^ 2 * (alpha : ℂ) ^ 4 * I ^ 2 - (alpha1 : ℂ)⁻¹ ^ 4 * I ^ 2)) := by ring
      _ = _ := by rw [hs2_sq, Complex.I_sq]; ring
  have hval : 0 ≤ -(1 / (4 * alpha ^ 4)) * (alpha ^ 4 - alpha1 ^ 4) *
      (alpha ^ 4 - alpha1⁻¹ ^ 4) := by
    have h4_hi : alpha ^ 4 ≤ alpha1 ^ 4 := pow_le_pow_left₀ halpha_pos.le halpha.2 4
    have h4_lo : alpha1⁻¹ ^ 4 ≤ alpha ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.mpr halpha1_pos.le) halpha.1 4
    have hfac : 0 ≤ -(alpha ^ 4 - alpha1 ^ 4) * (alpha ^ 4 - alpha1⁻¹ ^ 4) :=
      mul_nonneg (by linarith) (by linarith)
    have hpref : 0 ≤ 1 / (4 * alpha ^ 4) := by positivity
    nlinarith
  exact stability_of_eq_ofReal_nonneg hprod hval

end Papers.arxiv_2409_02755

end
