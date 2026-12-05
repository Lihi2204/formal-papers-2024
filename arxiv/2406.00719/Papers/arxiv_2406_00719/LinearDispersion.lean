module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00719.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Dispersion Relations and Modes of Linear Second-Order Hyperbolic Systems

Formalizes Section 2 of Heinrich Freistühler,
*Linear Degeneracy in a Class of Nonlinear Second-Order Hyperbolic Systems*
(`arXiv:2406.00719v1`), including the $C^2 \to C^1$ PDE solution reduction, Lemma 2.1
(`\label{qp}`), and a concrete constant-coefficient semi-strictly definitely hyperbolic system on
`Fin 2 → ℝ`.

## Main declarations

- `LinearSecondOrderSystem.secondOrder_implies_firstOrder`: every classical $C^2$ solution of
  $B^{00} U_{tt} + C^j U_{tx^j} + B^{jk} U_{x^j x^k} = 0$ lifts via
  $V = (U_t, U_{x^1}, \dots, U_{x^d})$ to a classical $C^1$ solution of $A^0 V_t + A^k V_{x^k} = 0$.
- `LinearSecondOrderSystem.firstOrderPencil_eq_fromBlocks`: block decomposition of
  $\xi_0 A^0 + A(\boldsymbol{\xi})$.
- `LinearSecondOrderSystem.firstOrderDispersionPoly_eq` and
  `LinearSecondOrderSystem.eval_firstOrderDispersionPoly_eq` (Lemma 2.1(i)):
  $q^{\boldsymbol{\xi}}(\xi_0) = \xi_0^{(d-1)n} p^{\boldsymbol{\xi}}(\xi_0)$.
- `LinearSecondOrderSystem.ker_firstOrderPencil_eq_liftedAmplitude` and
  `LinearSecondOrderSystem.isFirstOrderNonzeroMode_iff_dispersionRoot` (Lemma 2.1(ii)):
  classification of all non-zero modes $(\lambda, R) = (-\xi_0, \bar X(\xi_0, \boldsymbol{\xi}))$,
  together with `LinearSecondOrderSystem.finrank_liftedAmplitudeSpace`.
- `one_le_of_mem_sphere`, `LinearSecondOrderSystem.finrank_zeroModeSpace`,
  `LinearSecondOrderSystem.zeroModeSpace_ne_bot`, and
  `LinearSecondOrderSystem.isRoot_zero_firstOrderDispersionPoly` (Lemma 2.1(iii)):
  $\dim R_0(\boldsymbol{\xi}) = (d - 1)n$ via left-kernel duality.
- `sampleDiagSystem2D`, `isSemiStrictlyDefinitelyHyperbolic_sampleDiagSystem2D`:
  concrete $2 \times 2$ non-zero-$C^j$ constant-coefficient witness in $d = 2$.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`):
  - First-order PDE reformulation (`main.tex:198-236`), eqs. `\eqref{sos}`, `\eqref{fos}`,
    `\eqref{fosm}`, `\eqref{fosb}`: `LinearSecondOrderSystem.secondOrder_implies_firstOrder`.
  - Lemma `\label{qp}` (`main.tex:240-324`):
    - Part (i) (`\eqref{qp}`): `LinearSecondOrderSystem.firstOrderDispersionPoly_eq`,
      `LinearSecondOrderSystem.eval_firstOrderDispersionPoly_eq`.
    - Part (ii) (`\eqref{eqker}`):
      `LinearSecondOrderSystem.ker_firstOrderPencil_eq_liftedAmplitude`,
      `LinearSecondOrderSystem.isFirstOrderNonzeroMode_iff_dispersionRoot`,
      `LinearSecondOrderSystem.finrank_liftedAmplitudeSpace`.
    - Part (iii): `LinearSecondOrderSystem.finrank_zeroModeSpace`,
      `LinearSecondOrderSystem.zeroModeSpace_ne_bot`.
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial

section LinearPDEReduction

variable {d n : ℕ} (S : LinearSecondOrderSystem d n)

private lemma linear_fderiv_comp_dir_apply
    {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ} {p : ℝ × (Fin d → ℝ)}
    (hfU : ContDiffAt ℝ 2 U p) (e v : ℝ × (Fin d → ℝ)) (i : Fin n) :
    fderiv ℝ (fun q ↦ fderiv ℝ U q e i) p v = (fderiv ℝ (fderiv ℝ U) p v e) i := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
    hfU.fderiv_right_succ.differentiableAt one_ne_zero
  have hclm : DifferentiableAt ℝ (fun q ↦ fderiv ℝ U q e) p :=
    hdf.clm_apply (differentiableAt_const e)
  have hfd : fderiv ℝ (fun q ↦ fderiv ℝ U q e) p = (fderiv ℝ (fderiv ℝ U) p).flip e := by
    have h1 := fderiv_clm_apply hdf (differentiableAt_const e)
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h1
    exact h1
  rw [fderiv_apply hclm i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hfd]
  rfl

private lemma linear_A0_mulVec_inl (w : FirstOrderState d n) (i : Fin n) :
    S.A0.mulVec w (Sum.inl i) = S.B00.mulVec (fun l ↦ w (Sum.inl l)) i := by
  rw [S.A0_def]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma linear_A0_mulVec_inr (w : FirstOrderState d n) (j : Fin d) (i : Fin n) :
    S.A0.mulVec w (Sum.inr (j, i)) = w (Sum.inr (j, i)) := by
  rw [S.A0_def]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma linear_Ak_mulVec_inl (w : FirstOrderState d n) (k : Fin d) (i : Fin n) :
    (S.Ak k).mulVec w (Sum.inl i) =
      (S.C k).mulVec (fun l ↦ w (Sum.inl l)) i +
        ∑ j : Fin d, (S.B j k).mulVec (fun l ↦ w (Sum.inr (j, l))) i := by
  rw [S.Ak_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [S.AkTopRight_apply]

private lemma linear_Ak_mulVec_inr (w : FirstOrderState d n) (k j : Fin d) (i : Fin n) :
    (S.Ak k).mulVec w (Sum.inr (j, i)) =
      if j = k then -w (Sum.inl i) else 0 := by
  rw [S.Ak_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    negKroneckerBotLeft_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp [hjk]

/-- Every classical $C^2$ solution $U$ of $B^{00} U_{tt} + C^j U_{tx^j} + B^{jk} U_{x^j x^k} = 0$
lifts via $V = (U_t, U_{x^1}, \dots, U_{x^d})$ to a classical $C^1$ solution of the first-order
system $A^0 V_t + A^k V_{x^k} = 0$, using Schwarz symmetry of mixed second partial derivatives. -/
theorem LinearSecondOrderSystem.secondOrder_implies_firstOrder
    {D : Set (ℝ × (Fin d → ℝ))} {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ}
    (hU : S.SatisfiesSecondOrderLinear D U) :
    S.SatisfiesFirstOrderLinear D (linearLiftSolution U) ∧
      ∀ p ∈ D, ContDiffAt ℝ 1 (linearLiftSolution U) p := by
  rw [S.satisfiesSecondOrderLinear_iff] at hU
  rcases hU with ⟨hD, hp⟩
  have hcont : ∀ p ∈ D, ContDiffAt ℝ 1 (linearLiftSolution U) p := by
    intro p hpD
    have hfU : ContDiffAt ℝ 2 U p := (hp p hpD).1
    have hfdf : ContDiffAt ℝ 1 (fderiv ℝ U) p := hfU.fderiv_right_succ
    rw [contDiffAt_pi]
    intro a
    rcases a with i | ⟨j, i⟩
    · simp only [linearLiftSolution_inl]
      change ContDiffAt ℝ 1
        (fun q ↦ ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ U q (1, 0))) p
      exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff (n := 1)).contDiffAt.comp p
        (hfdf.clm_apply contDiffAt_const)
    · simp only [linearLiftSolution_inr]
      change ContDiffAt ℝ 1
        (fun q ↦ ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ U q (0, Pi.single j 1))) p
      exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff (n := 1)).contDiffAt.comp p
        (hfdf.clm_apply contDiffAt_const)
  rw [S.satisfiesFirstOrderLinear_iff]
  refine ⟨⟨hD, ?_⟩, hcont⟩
  intro p hpD
  rcases hp p hpD with ⟨hfU, hpde⟩
  have hdiffV : DifferentiableAt ℝ (linearLiftSolution U) p :=
    (hcont p hpD).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ U p := hfU.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
    hfU.fderiv_right_succ.differentiableAt one_ne_zero
  have hfd_inl : ∀ (v : ℝ × (Fin d → ℝ)) (i : Fin n),
      fderiv ℝ (linearLiftSolution U) p v (Sum.inl i) =
        fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p v i := by
    intro v i
    have h1 : fderiv ℝ (linearLiftSolution U) p v (Sum.inl i) =
        fderiv ℝ (fun q ↦ linearLiftSolution U q (Sum.inl i)) p v :=
      (congrArg (· v) (fderiv_apply hdiffV (Sum.inl i))).symm
    have h2 : fderiv ℝ (fun q ↦ linearLiftSolution U q (Sum.inl i)) p v =
        (fderiv ℝ (fderiv ℝ U) p v (1, 0)) i := by
      simpa only [linearLiftSolution_inl] using linear_fderiv_comp_dir_apply hfU (1, 0) v i
    have h3 : fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p v =
        fderiv ℝ (fderiv ℝ U) p v (1, 0) := by
      have h' := fderiv_clm_apply hdf (differentiableAt_const (1, 0))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']
      rfl
    rw [h1, h2, h3]
  have hfd_inr : ∀ (v : ℝ × (Fin d → ℝ)) (j : Fin d) (i : Fin n),
      fderiv ℝ (linearLiftSolution U) p v (Sum.inr (j, i)) =
        fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p v i := by
    intro v j i
    have h1 : fderiv ℝ (linearLiftSolution U) p v (Sum.inr (j, i)) =
        fderiv ℝ (fun q ↦ linearLiftSolution U q (Sum.inr (j, i))) p v :=
      (congrArg (· v) (fderiv_apply hdiffV (Sum.inr (j, i)))).symm
    have h2 : fderiv ℝ (fun q ↦ linearLiftSolution U q (Sum.inr (j, i))) p v =
        (fderiv ℝ (fderiv ℝ U) p v (0, Pi.single j 1)) i := by
      simpa only [linearLiftSolution_inr] using
        linear_fderiv_comp_dir_apply hfU (0, Pi.single j 1) v i
    have h3 : fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p v =
        fderiv ℝ (fderiv ℝ U) p v (0, Pi.single j 1) := by
      have h' := fderiv_clm_apply hdf (differentiableAt_const (0, Pi.single j 1))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']
      rfl
    rw [h1, h2, h3]
  have hsymm_mix : ∀ (j : Fin d) (i : Fin n),
      fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (0, Pi.single j 1) i =
        fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0) i := by
    intro j i
    have h1 : fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (0, Pi.single j 1) =
        fderiv ℝ (fderiv ℝ U) p (0, Pi.single j 1) (1, 0) := by
      have h' := fderiv_clm_apply hdf (differentiableAt_const (1, 0))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']; rfl
    have h2 : fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0) =
        fderiv ℝ (fderiv ℝ U) p (1, 0) (0, Pi.single j 1) := by
      have h' := fderiv_clm_apply hdf (differentiableAt_const (0, Pi.single j 1))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']; rfl
    rw [h1, h2, hsymm.eq (0, Pi.single j 1) (1, 0)]
  refine ⟨hdiffV, ?_⟩
  ext a
  rcases a with i | ⟨j, i⟩
  · have hpdei := congrFun hpde i
    rw [Pi.add_apply, Finset.sum_apply, linear_A0_mulVec_inl]
    simp_rw [linear_Ak_mulVec_inl]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hB00e :
        S.B00.mulVec (fun l ↦ fderiv ℝ (linearLiftSolution U) p (1, 0) (Sum.inl l)) i =
          S.B00.mulVec (fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (1, 0)) i := by
      congr 1; ext l; exact hfd_inl (1, 0) l
    have hCe :
        (∑ k : Fin d, (S.C k).mulVec
            (fun l ↦ fderiv ℝ (linearLiftSolution U) p (0, Pi.single k 1) (Sum.inl l)) i) =
          ∑ j : Fin d, (S.C j).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0)) i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext l; rw [hfd_inl (0, Pi.single j 1) l, hsymm_mix j l]
    have hBe :
        (∑ j : Fin d, ∑ k : Fin d, (S.B j k).mulVec
            (fun l ↦ fderiv ℝ (linearLiftSolution U) p (0, Pi.single k 1) (Sum.inr (j, l))) i) =
          ∑ j : Fin d, ∑ k : Fin d, (S.B j k).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (0, Pi.single k 1)) i := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ext l; exact hfd_inr (0, Pi.single k 1) j l
    rw [hB00e, hCe, hBe, ← add_assoc]
    simpa [Pi.add_apply, Finset.sum_apply] using hpdei
  · rw [Pi.add_apply, Finset.sum_apply, linear_A0_mulVec_inr]
    simp_rw [linear_Ak_mulVec_inr]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, hfd_inr (1, 0) j i, hfd_inl (0, Pi.single j 1) i,
        hsymm_mix j i, add_neg_cancel, Pi.zero_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj

end LinearPDEReduction

section BlockMatrixHelpers

variable {d n : ℕ} (S : LinearSecondOrderSystem d n)

/-- Top-right block of $\xi_0 A^0 + A(\boldsymbol{\xi})$: entry $(i, (j, l))$ is
$\sum_{k=1}^d \xi_k B^{jk}_{i,l}$. -/
def LinearSecondOrderSystem.dirTopRight (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin d × Fin n) ℝ :=
  Matrix.of fun i jl ↦ ∑ k : Fin d, ξ k * S.B jl.1 k i jl.2

@[simp]
lemma LinearSecondOrderSystem.dirTopRight_apply (ξ : EuclideanSpace ℝ (Fin d))
    (i : Fin n) (jl : Fin d × Fin n) :
    S.dirTopRight ξ i jl = ∑ k : Fin d, ξ k * S.B jl.1 k i jl.2 := by rfl

/-- Bottom-left block of $\xi_0 A^0 + A(\boldsymbol{\xi})$: entry $((j, i), l)$ is
$-\xi_j \delta_{i, l}$. -/
def dirBotLeft (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d × Fin n) (Fin n) ℝ :=
  Matrix.of fun ji l ↦ if ji.2 = l then -ξ ji.1 else 0

@[simp]
lemma dirBotLeft_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d))
    (ji : Fin d × Fin n) (l : Fin n) :
    dirBotLeft n ξ ji l = if ji.2 = l then -ξ ji.1 else 0 := by rfl

/-- Explicit $2 \times 2$ block decomposition of $\xi_0 A^0 + A(\boldsymbol{\xi})$. -/
lemma LinearSecondOrderSystem.firstOrderPencil_eq_fromBlocks
    (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    S.firstOrderPencil ξ₀ ξ =
      Matrix.fromBlocks (ξ₀ • S.B00 + S.CMat ξ) (S.dirTopRight ξ)
        (dirBotLeft n ξ) (ξ₀ • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ)) := by
  ext a b
  rw [S.firstOrderPencil_apply, S.firstOrderDirMat_apply, S.A0_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, S.Ak_def]
  rcases a with i | ⟨j, i⟩ <;> rcases b with l | ⟨j', l⟩
  · simp [Matrix.fromBlocks_apply₁₁, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.fromBlocks_apply₁₂]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, zero_add,
      dirBotLeft_apply, negKroneckerBotLeft_apply]
    by_cases hil : i = l
    · subst hil
      simp
    · simp [hil]
  · simp [Matrix.fromBlocks_apply₂₂]

end BlockMatrixHelpers

section Lemma21PartI

variable {d n : ℕ} (S : LinearSecondOrderSystem d n)

private lemma firstOrderPencil_schurComplement (ξ₀ : ℝ) (hξ₀ : ξ₀ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (ξ₀ • S.B00 + S.CMat ξ) -
        (S.dirTopRight ξ) * (ξ₀⁻¹ • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ)) *
          (dirBotLeft n ξ) =
      ξ₀⁻¹ • S.pencil ξ₀ ξ := by
  ext i l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    S.dirTopRight_apply, dirBotLeft_apply, S.pencil_apply, smul_eq_mul]
  have hprod :
      ∑ x : Fin d × Fin n,
          (∑ x_1 : Fin d × Fin n,
            (∑ k : Fin d, ξ k * S.B x_1.1 k i x_1.2) *
              (ξ₀⁻¹ * (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ) x_1 x)) *
            (if x.2 = l then -ξ x.1 else 0) =
        -(ξ₀⁻¹ * S.BMat ξ i l) := by
    have hinner : ∀ x : Fin d × Fin n,
        (∑ x_1 : Fin d × Fin n,
          (∑ k : Fin d, ξ k * S.B x_1.1 k i x_1.2) *
            (ξ₀⁻¹ * (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ) x_1 x)) =
          ξ₀⁻¹ * ∑ k : Fin d, ξ k * S.B x.1 k i x.2 := by
      intro x
      simp [Matrix.one_apply, mul_comm]
    simp_rw [hinner, Fintype.sum_prod_type]
    have hfin : ∀ j : Fin d,
        (∑ m : Fin n, (ξ₀⁻¹ * ∑ k : Fin d, ξ k * S.B j k i m) *
          (if m = l then -ξ j else 0)) =
          -(ξ₀⁻¹ * (ξ j * ∑ k : Fin d, ξ k * S.B j k i l)) := by
      intro j
      rw [Finset.sum_eq_single l]
      · simp; ring
      · intro m _ hm
        simp [hm]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    simp_rw [hfin, S.BMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hprod]
  field_simp [hξ₀]
  ring

/-- Schur complement determinant formula for $\xi_0 \neq 0$:
$\det(\xi_0 A^0 + A(\boldsymbol{\xi})) = \xi_0^{(d-1)n} \det B(\xi_0, \boldsymbol{\xi})$. -/
theorem LinearSecondOrderSystem.det_firstOrderPencil_of_ne_zero (hd : 1 ≤ d)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    (S.firstOrderPencil ξ₀ ξ).det = ξ₀ ^ ((d - 1) * n) * (S.pencil ξ₀ ξ).det := by
  rw [S.firstOrderPencil_eq_fromBlocks]
  let _invD : Invertible (ξ₀ • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ)) :=
    { invOf := ξ₀⁻¹ • 1
      invOf_mul_self := by
        ext a b
        simp [Matrix.one_apply, hξ₀]
      mul_invOf_self := by
        ext a b
        simp [Matrix.one_apply, hξ₀] }
  rw [Matrix.det_fromBlocks₂₂]
  have hinv : ⅟(ξ₀ • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ)) = ξ₀⁻¹ • 1 := rfl
  rw [hinv, firstOrderPencil_schurComplement S ξ₀ hξ₀ ξ]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_prod, Fintype.card_fin]
  have hdn : d * n = (d - 1) * n + n := by
    calc d * n = (d - 1 + 1) * n := by rw [Nat.sub_add_cancel hd]
      _ = (d - 1) * n + n := by rw [Nat.add_mul, one_mul]
  rw [hdn, pow_add]
  calc
    (ξ₀ ^ ((d - 1) * n) * ξ₀ ^ n) * ((ξ₀⁻¹) ^ n * (S.pencil ξ₀ ξ).det)
      = ξ₀ ^ ((d - 1) * n) * ((ξ₀ * ξ₀⁻¹) ^ n * (S.pencil ξ₀ ξ).det) := by
          rw [mul_pow]; ring
    _ = ξ₀ ^ ((d - 1) * n) * (S.pencil ξ₀ ξ).det := by
          rw [mul_inv_cancel₀ hξ₀, one_pow, one_mul]

/-- Polynomial dispersion identity relating the first-order and second-order pencils: as
polynomials in $\xi_0$, $q^{\boldsymbol{\xi}}(\xi_0) = \xi_0^{(d-1)n} p^{\boldsymbol{\xi}}(\xi_0)$
for every spatial dimension $d \ge 1$ and direction $\boldsymbol{\xi} \in \mathbb{R}^d$. -/
theorem LinearSecondOrderSystem.firstOrderDispersionPoly_eq (hd : 1 ≤ d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    S.firstOrderDispersionPoly ξ = Polynomial.X ^ ((d - 1) * n) * S.dispersionPoly ξ := by
  set p := S.firstOrderDispersionPoly ξ - Polynomial.X ^ ((d - 1) * n) * S.dispersionPoly ξ
  have hp_eval : ∀ k : ℕ, p.eval ((k : ℝ) + 1) = 0 := by
    intro k
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, LinearSecondOrderSystem.eval_firstOrderDispersionPoly,
      LinearSecondOrderSystem.eval_dispersionPoly]
    rw [S.det_firstOrderPencil_of_ne_zero hd hk ξ, sub_self]
  have hp_zero : p = 0 := by
    by_contra hne
    have hinj : Function.Injective (fun k : ℕ ↦ ((k : ℝ) + 1)) := by
      intro a b hab
      exact Nat.cast_injective (add_right_cancel hab)
    let Sset : Finset ℝ := (Finset.range (p.natDegree + 1)).image (fun k : ℕ ↦ (k : ℝ) + 1)
    have hsub : Sset ⊆ p.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp_eval k))
    have hcard : p.natDegree + 1 ≤ p.roots.card := by
      calc p.natDegree + 1
          = (Finset.range (p.natDegree + 1)).card := (Finset.card_range _).symm
        _ = Sset.card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
    exact Nat.not_lt.mpr hcard (Nat.lt_succ_of_le (Polynomial.card_roots' p))
  exact sub_eq_zero.mp hp_zero

/-- Pointwise evaluation of the first-order dispersion polynomial:
$q^{\boldsymbol{\xi}}(\xi_0) = \xi_0^{(d-1)n} p^{\boldsymbol{\xi}}(\xi_0)$ for all
$\xi_0 \in \mathbb{R}$ (including $\xi_0 = 0$) when $d \ge 1$. -/
theorem LinearSecondOrderSystem.eval_firstOrderDispersionPoly_eq (hd : 1 ≤ d)
    (ξ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (S.firstOrderDispersionPoly ξ).eval ξ₀ =
      ξ₀ ^ ((d - 1) * n) * (S.dispersionPoly ξ).eval ξ₀ := by
  rw [S.firstOrderDispersionPoly_eq hd ξ]
  simp

end Lemma21PartI

section Lemma21PartII

variable {d n : ℕ} (S : LinearSecondOrderSystem d n)

/-- When $\xi_0 \neq 0$, the amplitude lifting map $x \mapsto (\xi_0 x, \xi_1 x, \dots, \xi_d x)$
is injective. -/
lemma liftAmplitudeLin_injective {d n : ℕ} {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Function.Injective (liftAmplitudeLin (d := d) (n := n) ξ₀ ξ) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy (Sum.inl i)
  simp only [liftAmplitudeLin_inl] at hi
  exact mul_left_cancel₀ hξ₀ hi

/-- Explicit kernel characterization for $\xi_0 \neq 0$:
$\ker(\xi_0 A^0 + A(\boldsymbol{\xi})) = \bar X(\xi_0, \boldsymbol{\xi})$. -/
theorem LinearSecondOrderSystem.ker_firstOrderPencil_eq_liftedAmplitude
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (S.firstOrderPencil ξ₀ ξ).mulVecLin = S.liftedAmplitudeSpace ξ₀ ξ := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, S.mem_liftedAmplitudeSpace_iff]
  rw [S.firstOrderPencil_eq_fromBlocks]
  constructor
  · intro hv
    let x : Fin n → ℝ := fun i ↦ ξ₀⁻¹ * v (Sum.inl i)
    have hv_inr : ∀ (j : Fin d) (i : Fin n), v (Sum.inr (j, i)) = ξ j * x i := by
      intro j i
      have hrow := congrFun hv (Sum.inr (j, i))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, dirBotLeft_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Pi.zero_apply] at hrow
      have hleft : ∑ l : Fin n, (if i = l then -ξ j else 0) * v (Sum.inl l) =
          -ξ j * v (Sum.inl i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl
          simp [Ne.symm hl]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hright : ∑ jl : Fin d × Fin n,
          (ξ₀ * (if (j, i) = jl then (1 : ℝ) else 0)) * v (Sum.inr jl) =
          ξ₀ * v (Sum.inr (j, i)) := by
        rw [Finset.sum_eq_single (j, i)]
        · simp
        · intro jl _ hjl
          simp [Ne.symm hjl]
        · intro hji
          exact absurd (Finset.mem_univ (j, i)) hji
      rw [hleft, hright] at hrow
      have hmul : ξ₀ * v (Sum.inr (j, i)) = ξ j * v (Sum.inl i) := by linarith
      calc
        v (Sum.inr (j, i)) = ξ₀⁻¹ * (ξ₀ * v (Sum.inr (j, i))) := by field_simp [hξ₀]
        _ = ξ₀⁻¹ * (ξ j * v (Sum.inl i)) := by rw [hmul]
        _ = ξ j * x i := by simp only [x]; ring
    have hv_inl : ∀ i : Fin n, v (Sum.inl i) = ξ₀ * x i := by
      intro i
      simp only [x]
      field_simp [hξ₀]
    have hlift : liftAmplitudeLin ξ₀ ξ x = v := by
      ext a
      rcases a with i | ⟨j, i⟩
      · simp only [liftAmplitudeLin_inl]; exact (hv_inl i).symm
      · simp only [liftAmplitudeLin_inr]; exact (hv_inr j i).symm
    refine ⟨x, ?_, hlift⟩
    rw [S.mem_amplitudeSpace_iff]
    ext i
    have hrow := congrFun hv (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, S.dirTopRight_apply,
      smul_eq_mul, Pi.zero_apply] at hrow
    have h1 : (∑ l : Fin n, (ξ₀ * S.B00 i l + S.CMat ξ i l) * v (Sum.inl l)) =
        ((ξ₀ ^ 2 • S.B00 + ξ₀ • S.CMat ξ).mulVec x i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hv_inl l]
      ring
    have h2 : (∑ jl : Fin d × Fin n, (∑ k : Fin d, ξ k * S.B jl.1 k i jl.2) * v (Sum.inr jl)) =
        ((S.BMat ξ).mulVec x i) := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mulVec, dotProduct, S.BMat_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv_inr j l]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1, h2] at hrow
    simpa only [S.pencil_apply, Matrix.add_mulVec, Matrix.add_apply, Pi.add_apply,
      Pi.zero_apply] using hrow
  · rintro ⟨x, hx, rfl⟩
    rw [S.mem_amplitudeSpace_iff] at hx
    ext a
    rcases a with i | ⟨j, i⟩
    · have hxi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, S.dirTopRight_apply,
        liftAmplitudeLin_inl, smul_eq_mul, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      simp only [liftAmplitudeLin_inr]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have h12 :
          (∑ l : Fin n, (ξ₀ * S.B00 i l + S.CMat ξ i l) * (ξ₀ * x l)) +
            ∑ l : Fin n, ∑ j : Fin d, (∑ k : Fin d, ξ k * S.B j k i l) * (ξ j * x l) =
            (S.pencil ξ₀ ξ).mulVec x i := by
        simp only [S.pencil_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
          S.BMat_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsum_j :
            (∑ j : Fin d, (∑ k : Fin d, ξ k * S.B j k i l) * (ξ j * x l)) =
              (∑ j : Fin d, ∑ k : Fin d, (ξ j * ξ k) * S.B j k i l) * x l := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsum_j]
        ring
      rw [h12]
      exact hxi
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, dirBotLeft_apply, Matrix.smul_apply, Matrix.one_apply,
        liftAmplitudeLin_inl, smul_eq_mul, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      simp only [liftAmplitudeLin_inr]
      have hleft : (∑ l : Fin n, (if i = l then -ξ j else 0) * (ξ₀ * x l)) =
          -(ξ j * (ξ₀ * x i)) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl
          simp [Ne.symm hl]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hright : (∑ j' : Fin d, ∑ l : Fin n,
          (ξ₀ * (if (j, i) = (j', l) then (1 : ℝ) else 0)) * (ξ j' * x l)) =
          ξ₀ * (ξ j * x i) := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hl
            simp [Ne.symm hl]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [Ne.symm hj']
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hleft, hright]
      ring

/-- Under semi-strict definite hyperbolicity, the non-zero modes $(\lambda, R)$ of the first-order
system $A^0 V_t + A^k V_{x^k} = 0$ in direction $\boldsymbol{\xi} \in S^{d-1}$ are precisely
$(-\xi_0, \bar X(\xi_0, \boldsymbol{\xi}))$ with $\xi_0$ a zero of $p^{\boldsymbol{\xi}}$. -/
theorem LinearSecondOrderSystem.isFirstOrderNonzeroMode_iff_dispersionRoot
    (hS : S.IsSemiStrictlyDefinitelyHyperbolic)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (lam : ℝ) (R : Submodule ℝ (FirstOrderState d n)) :
    S.IsFirstOrderNonzeroMode ξ lam R ↔
      ∃ ξ₀ : ℝ, (S.dispersionPoly ξ).IsRoot ξ₀ ∧ lam = -ξ₀ ∧
        R = S.liftedAmplitudeSpace ξ₀ ξ := by
  rw [S.isFirstOrderNonzeroMode_iff]
  constructor
  · rintro ⟨hlam, hRne, hReq⟩
    have hxi0 : -lam ≠ 0 := neg_ne_zero.mpr hlam
    have hker : R = S.liftedAmplitudeSpace (-lam) ξ := by
      rw [hReq, ← S.firstOrderPencil_apply (-lam) ξ]
      exact S.ker_firstOrderPencil_eq_liftedAmplitude hxi0 ξ
    have hXne : S.amplitudeSpace (-lam) ξ ≠ ⊥ := by
      intro hbot
      apply hRne
      rw [hker, S.liftedAmplitudeSpace_def]
      dsimp only
      rw [hbot, Submodule.map_bot]
    obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXne
    rw [S.mem_amplitudeSpace_iff] at hxmem
    have hdet : (S.pencil (-lam) ξ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hxne, hxmem⟩
    have hroot : (S.dispersionPoly ξ).IsRoot (-lam) := by
      rw [Polynomial.IsRoot, S.eval_dispersionPoly]
      exact hdet
    exact ⟨-lam, hroot, (neg_neg lam).symm, hker⟩
  · rintro ⟨ξ₀, hroot, rfl, rfl⟩
    have hxi0 : ξ₀ ≠ 0 := hS.root_ne_zero hξ hroot
    have hlam : -ξ₀ ≠ 0 := neg_ne_zero.mpr hxi0
    have hdet : (S.pencil ξ₀ ξ).det = 0 := by
      rw [← S.eval_dispersionPoly]
      exact hroot
    obtain ⟨x, hxne, hxmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hxmem : x ∈ S.amplitudeSpace ξ₀ ξ := (S.mem_amplitudeSpace_iff).mpr hxmul
    have hRne : S.liftedAmplitudeSpace ξ₀ ξ ≠ ⊥ := by
      intro hbot
      have hmem : liftAmplitudeLin ξ₀ ξ x ∈ S.liftedAmplitudeSpace ξ₀ ξ :=
        S.mem_liftedAmplitudeSpace_iff.mpr ⟨x, hxmem, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hxne ((liftAmplitudeLin_injective hxi0 ξ) (by simpa using hmem))
    refine ⟨hlam, hRne, ?_⟩
    rw [neg_neg, ← S.firstOrderPencil_apply ξ₀ ξ]
    exact (S.ker_firstOrderPencil_eq_liftedAmplitude hxi0 ξ).symm

end Lemma21PartII

section Lemma21PartIII

variable {d n : ℕ} (S : LinearSecondOrderSystem d n)

/-- Kernel-dimension duality for any square real matrix:
$\dim \ker M = \dim \ker M^T$. -/
lemma finrank_ker_mulVecLin_eq_transpose {m : Type*} [Fintype m] (M : Matrix m m ℝ) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) := by
  classical
  have h1 : Module.finrank ℝ (LinearMap.range M.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card m := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = Fintype.card m := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range M.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
    let b := Pi.basisFun ℝ m
    have hM := Matrix.rank_eq_finrank_range_toLin M b b
    have hMT := Matrix.rank_eq_finrank_range_toLin Mᵀ b b
    have hlin : ∀ N : Matrix m m ℝ, Matrix.toLin b b N = N.mulVecLin := by
      intro N
      apply b.ext
      intro j
      rw [Matrix.toLin_self]
      ext i
      simp [b, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hlin M] at hM
    rw [hlin Mᵀ] at hMT
    rw [← hM, ← hMT, Matrix.rank_transpose]
  omega

/-- Weighted spatial sum linear map $(l_1, \dots, l_d) \mapsto \sum_{k=1}^d \xi_k l_k$. -/
private def spatialWeightedSumLin (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (Fin d → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun l i := ∑ j : Fin d, ξ j * l j i
  map_add' l₁ l₂ := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c l := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

private lemma spatialWeightedSumLin_surjective (n : ℕ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Function.Surjective (spatialWeightedSumLin n ξ) := by
  have hne : ξ ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hξ
    norm_num at hξ
  have hcoord : ∃ j₀ : Fin d, ξ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext j
    exact h j
  rcases hcoord with ⟨j₀, hj₀⟩
  intro y
  refine ⟨fun j i ↦ if j = j₀ then (ξ j₀)⁻¹ * y i else 0, ?_⟩
  ext i
  simp only [spatialWeightedSumLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ j₀) hmem

private lemma finrank_ker_spatialWeightedSumLin (hd : 1 ≤ d) (n : ℕ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Module.finrank ℝ (LinearMap.ker (spatialWeightedSumLin n ξ)) = (d - 1) * n := by
  have hsurj := spatialWeightedSumLin_surjective n hξ
  have hrange : LinearMap.range (spatialWeightedSumLin n ξ) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (spatialWeightedSumLin n ξ)
  rw [hrange, finrank_top] at hrk
  have hdom : Module.finrank ℝ (Fin d → Fin n → ℝ) = d * n := by
    rw [Module.finrank_pi_fintype]
    simp
  have hcod : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [hdom, hcod] at hrk
  have hdn : d * n = n + (d - 1) * n := by
    calc d * n = (1 + (d - 1)) * n := by rw [add_comm, Nat.sub_add_cancel hd]
      _ = n + (d - 1) * n := by rw [Nat.add_mul, one_mul]
  omega

/-- Embedding $(l_1, \dots, l_d) \mapsto (0, l_1, \dots, l_d)$ into `FirstOrderState d n`. -/
private def zeroPadStateLin (d n : ℕ) : (Fin d → Fin n → ℝ) →ₗ[ℝ] FirstOrderState d n where
  toFun l := Sum.elim 0 (Function.uncurry l)
  map_add' _ _ := by ext a; rcases a with i | ⟨j, i⟩ <;> simp
  map_smul' _ _ := by ext a; rcases a with i | ⟨j, i⟩ <;> simp

/-- Existence of a unit direction $\boldsymbol{\xi} \in S^{d-1}$ implies $d \ge 1$. -/
lemma one_le_of_mem_sphere {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : 1 ≤ d := by
  refine Nat.pos_of_ne_zero fun hd0 ↦ ?_
  subst hd0
  have h0 : ξ = 0 := by ext i; exact Fin.elim0 i
  rw [h0, Metric.mem_sphere, dist_self] at hξ
  norm_num at hξ

/-- Under semi-strict definite hyperbolicity, the zero-mode amplitude space
$R_0(\boldsymbol{\xi}) = \ker A(\boldsymbol{\xi})$ has dimension $(d - 1)n$ for every
$\boldsymbol{\xi} \in S^{d-1}$. -/
theorem LinearSecondOrderSystem.finrank_zeroModeSpace
    (hS : S.IsSemiStrictlyDefinitelyHyperbolic)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Module.finrank ℝ (S.zeroModeSpace ξ) = (d - 1) * n := by
  have hd : 1 ≤ d := one_le_of_mem_sphere hξ
  rw [S.zeroModeSpace_def, finrank_ker_mulVecLin_eq_transpose]
  have hA : S.firstOrderDirMat ξ = S.firstOrderPencil 0 ξ := by
    simp [LinearSecondOrderSystem.firstOrderPencil_apply]
  have hdetB : (S.BMat ξ)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hS.det_BMat_ne_zero hξ
  have hkerT : LinearMap.ker (S.firstOrderDirMat ξ)ᵀ.mulVecLin =
      (LinearMap.ker (spatialWeightedSumLin n ξ)).map (zeroPadStateLin d n) := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    rw [hA, S.firstOrderPencil_eq_fromBlocks]
    constructor
    · intro hv
      have hvinl : ∀ l : Fin n, v (Sum.inl l) = 0 := by
        let v₀ : Fin n → ℝ := fun l ↦ v (Sum.inl l)
        have hmul0 : (S.BMat ξ)ᵀ.mulVec v₀ = 0 := by
          ext i
          have hsum_j : ∑ j : Fin d, ξ j *
              ((fromBlocks ((0 : ℝ) • S.B00 + S.CMat ξ) (S.dirTopRight ξ)
                (dirBotLeft n ξ) ((0 : ℝ) • 1))ᵀ.mulVec v (Sum.inr (j, i))) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hrow := congrFun hv (Sum.inr (j, i))
            rw [hrow]
            simp
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
            smul_eq_mul, zero_mul, S.dirTopRight_apply, Finset.sum_const_zero, add_zero] at hsum_j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, S.BMat_apply,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, v₀]
          rw [← hsum_j]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        have hv₀ : v₀ = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetB hmul0
        intro l
        exact congrFun hv₀ l
      let lfun : Fin d → Fin n → ℝ := fun j i ↦ v (Sum.inr (j, i))
      have hlker : lfun ∈ LinearMap.ker (spatialWeightedSumLin n ξ) := by
        rw [LinearMap.mem_ker]
        ext i
        have hrow := congrFun hv (Sum.inl i)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, dirBotLeft_apply, hvinl, mul_zero,
          Finset.sum_const_zero, zero_add, Pi.zero_apply] at hrow
        rw [Fintype.sum_prod_type] at hrow
        have hsum : (∑ j : Fin d, ∑ x : Fin n,
            (if x = i then -ξ j else 0) * v (Sum.inr (j, x))) =
            -(∑ j : Fin d, ξ j * lfun j i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [lfun]
          · intro x _ hx
            simp [hx]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hsum] at hrow
        simp only [spatialWeightedSumLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        linarith
      refine ⟨lfun, hlker, ?_⟩
      ext a
      rcases a with i | ⟨j, i⟩
      · simp [zeroPadStateLin, hvinl i]
      · simp [zeroPadStateLin, lfun]
    · rintro ⟨lfun, hlker, rfl⟩
      rw [LinearMap.mem_ker] at hlker
      ext a
      rcases a with i | ⟨j, i⟩
      · have hi := congrFun hlker i
        simp only [spatialWeightedSumLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, dirBotLeft_apply, zeroPadStateLin,
          LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add]
        rw [Fintype.sum_prod_type]
        simp only [Function.uncurry_apply_pair]
        have hsum : (∑ j : Fin d, ∑ x : Fin n,
            (if x = i then -ξ j else 0) * lfun j x) = -(∑ j : Fin d, ξ j * lfun j i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hx
            simp [hx]
          · intro hi'
            exact absurd (Finset.mem_univ i) hi'
        rw [hsum, hi, neg_zero]
      · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          zeroPadStateLin]
  rw [hkerT]
  have hinj : Function.Injective (zeroPadStateLin d n) := by
    intro l₁ l₂ h
    ext j i
    have hi := congrFun h (Sum.inr (j, i))
    simpa [zeroPadStateLin] using hi
  rw [← (Submodule.equivMapOfInjective (zeroPadStateLin d n) hinj
      (LinearMap.ker (spatialWeightedSumLin n ξ))).finrank_eq]
  exact finrank_ker_spatialWeightedSumLin hd n hξ

/-- Dimension preservation under amplitude lifting: for any root $\xi_0$ of
$p^{\boldsymbol{\xi}}$, the lifted amplitude space $\bar X(\xi_0, \boldsymbol{\xi})$ has dimension
equal to the root multiplicity of $\xi_0$ in $p^{\boldsymbol{\xi}}$. -/
theorem LinearSecondOrderSystem.finrank_liftedAmplitudeSpace
    (hS : S.IsSemiStrictlyDefinitelyHyperbolic)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {ξ₀ : ℝ} (hr : (S.dispersionPoly ξ).IsRoot ξ₀) :
    Module.finrank ℝ (S.liftedAmplitudeSpace ξ₀ ξ) =
      (S.dispersionPoly ξ).rootMultiplicity ξ₀ := by
  have hxi0 : ξ₀ ≠ 0 := hS.root_ne_zero hξ hr
  rw [S.liftedAmplitudeSpace_def]
  rw [← (Submodule.equivMapOfInjective (liftAmplitudeLin ξ₀ ξ)
      (liftAmplitudeLin_injective hxi0 ξ) (S.amplitudeSpace ξ₀ ξ)).finrank_eq]
  exact hS.finrank_amplitudeSpace_eq hξ hr

/-- When $d \ge 2$ and $n \ge 1$, the zero-mode space $R_0(\boldsymbol{\xi})$ is nontrivial. -/
theorem LinearSecondOrderSystem.zeroModeSpace_ne_bot (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hS : S.IsSemiStrictlyDefinitelyHyperbolic)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    S.zeroModeSpace ξ ≠ ⊥ := by
  intro hbot
  have hdim := S.finrank_zeroModeSpace hS hξ
  rw [hbot, finrank_bot] at hdim
  have hpos : 0 < (d - 1) * n := Nat.mul_pos (Nat.sub_pos_of_lt hd) hn
  omega

/-- When $d \ge 2$ and $n \ge 1$, $\xi_0 = 0$ is a root of the first-order dispersion polynomial
$q^{\boldsymbol{\xi}}$. -/
theorem LinearSecondOrderSystem.isRoot_zero_firstOrderDispersionPoly (hd : 2 ≤ d) (hn : 1 ≤ n)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (S.firstOrderDispersionPoly ξ).IsRoot 0 := by
  rw [Polynomial.IsRoot, S.eval_firstOrderDispersionPoly_eq (by omega)]
  have hpos : 0 < (d - 1) * n := Nat.mul_pos (Nat.sub_pos_of_lt hd) hn
  simp [zero_pow (Nat.ne_of_gt hpos)]

end Lemma21PartIII

section DiagonalPolynomialHelpers

/-- Real quadratic polynomial $-a X^2 + b X + c$ used in diagonal hyperbolic pencils. -/
noncomputable def negQuadPoly (a b c : ℝ) : Polynomial ℝ :=
  -(Polynomial.C a * Polynomial.X ^ 2) + Polynomial.C b * Polynomial.X + Polynomial.C c

lemma negQuadPoly_def (a b c : ℝ) :
    negQuadPoly a b c =
      -(Polynomial.C a * Polynomial.X ^ 2) + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  rfl

@[simp]
lemma eval_negQuadPoly (a b c x : ℝ) :
    (negQuadPoly a b c).eval x = -(a * x ^ 2) + b * x + c := by
  simp [negQuadPoly]

/-- Factorization of $-a X^2 + b X + c$ over $\mathbb{R}$ when $a > 0$ and $c > 0$. -/
lemma negQuadPoly_eq_factor {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let s := √(b ^ 2 + 4 * a * c)
    let r₁ := (b + s) / (2 * a)
    let r₂ := (b - s) / (2 * a)
    negQuadPoly a b c =
      Polynomial.C (-a) *
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
  intro s r₁ r₂
  have hdisc : 0 ≤ b ^ 2 + 4 * a * c := by positivity
  have hs2 : s ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt hdisc
  have hsum : r₁ + r₂ = b / a := by
    simp only [r₁, r₂]
    field_simp [ha.ne']
    ring
  have hprod : r₁ * r₂ = -(c / a) := by
    simp only [r₁, r₂]
    field_simp [ha.ne']
    nlinarith [hs2]
  have ha0 : a ≠ 0 := ha.ne'
  rw [negQuadPoly_def]
  have hfac :
      Polynomial.C (-a) * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) =
        -(Polynomial.C a * Polynomial.X ^ 2) + Polynomial.C (a * (r₁ + r₂)) * Polynomial.X -
          Polynomial.C (a * (r₁ * r₂)) := by
    simp only [Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_add]
    ring
  rw [hfac, hsum, hprod, mul_div_cancel₀ _ ha0, mul_neg, mul_div_cancel₀ _ ha0, Polynomial.C_neg]
  ring

lemma negQuadPoly_ne_zero {a b c : ℝ} (hc : 0 < c) :
    negQuadPoly a b c ≠ 0 := by
  intro h0
  have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
  simp at hev
  linarith

lemma negQuadPoly_splits {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (negQuadPoly a b c).Splits := by
  rw [negQuadPoly_eq_factor ha hc]
  exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).C_mul _

lemma negQuadPoly_natDegree {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (negQuadPoly a b c).natDegree = 2 := by
  rw [negQuadPoly_eq_factor ha hc]
  have ha0 : (-a : ℝ) ≠ 0 := neg_ne_zero.mpr ha.ne'
  rw [Polynomial.natDegree_C_mul ha0, Polynomial.natDegree_mul
    (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

lemma negQuadPoly_roots {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (negQuadPoly a b c).roots =
      {(b + √(b ^ 2 + 4 * a * c)) / (2 * a), (b - √(b ^ 2 + 4 * a * c)) / (2 * a)} := by
  rw [negQuadPoly_eq_factor ha hc]
  have ha0 : (-a : ℝ) ≠ 0 := neg_ne_zero.mpr ha.ne'
  rw [Polynomial.roots_C_mul _ ha0, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

lemma negQuadPoly_roots_ne {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (b + √(b ^ 2 + 4 * a * c)) / (2 * a) ≠ (b - √(b ^ 2 + 4 * a * c)) / (2 * a) := by
  have hdisc : 0 < b ^ 2 + 4 * a * c := by positivity
  have hs : 0 < √(b ^ 2 + 4 * a * c) := Real.sqrt_pos.mpr hdisc
  intro h
  have h1 : b + √(b ^ 2 + 4 * a * c) = b - √(b ^ 2 + 4 * a * c) := by
    have := congrArg (· * (2 * a)) h
    field_simp [ha.ne'] at this
    linarith
  linarith

/-- Kernel dimension of any diagonal real matrix equals the number of vanishing diagonal
entries. -/
theorem finrank_ker_diagonal_mulVecLin {m : ℕ} (dvec : Fin m → ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.diagonal dvec).mulVecLin) =
      Fintype.card {i : Fin m // dvec i = 0} := by
  classical
  let e : LinearMap.ker (Matrix.diagonal dvec).mulVecLin ≃ₗ[ℝ]
      ({i : Fin m // dvec i = 0} → ℝ) :=
    { toFun := fun ⟨x, _⟩ i ↦ x i.1
      invFun := fun y ↦
        ⟨fun i ↦ if h : dvec i = 0 then y ⟨i, h⟩ else 0, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext i
          by_cases h : dvec i = 0
          · simp [Matrix.mulVec_diagonal, h]
          · simp [Matrix.mulVec_diagonal, h]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
        ext i
        by_cases h : dvec i = 0
        · simp [h]
        · have hi := congrFun hx i
          simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
          simp [h, (mul_eq_zero.mp hi).resolve_left h]
      right_inv := fun y ↦ by
        ext i
        simp [i.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]

end DiagonalPolynomialHelpers

section SampleWitness2D

/-- Concrete constant-coefficient $2 \times 2$ system in $d = 2$ with non-zero $C^1 = I_2$,
$B^{00} = -I_2$, and $B^{jk} = \delta_{jk}\,\mathrm{diag}(2, 12)$. -/
def sampleDiagSystem2D : LinearSecondOrderSystem 2 2 where
  B00 := -1
  C j := if j = 0 then 1 else 0
  B j k := if j = k then Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 12) else 0

private lemma sampleDiagSystem2D_BMat
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sampleDiagSystem2D.BMat ξ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 12) := by
  have hnorm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
  have hsq : ξ 0 ^ 2 + ξ 1 ^ 2 = 1 := by
    have hs := EuclideanSpace.norm_sq_eq ξ
    rw [hnorm, one_pow, Fin.sum_univ_two] at hs
    simpa [Real.norm_eq_abs, sq_abs] using hs.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleDiagSystem2D, LinearSecondOrderSystem.BMat_apply, Fin.sum_univ_two] <;>
    nlinarith [hsq]

private lemma sampleDiagSystem2D_dispersionPoly
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sampleDiagSystem2D.dispersionPoly ξ =
      negQuadPoly 1 (ξ 0) 2 * negQuadPoly 1 (ξ 0) 12 := by
  have hBMat := sampleDiagSystem2D_BMat hξ
  rw [LinearSecondOrderSystem.dispersionPoly_def]
  dsimp only
  have hpen : sampleDiagSystem2D.polyPencil ξ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then negQuadPoly 1 (ξ 0) 2
        else negQuadPoly 1 (ξ 0) 12) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearSecondOrderSystem.polyPencil_apply, hBMat]
    fin_cases i <;> fin_cases j <;>
      simp [sampleDiagSystem2D, LinearSecondOrderSystem.CMat_apply, negQuadPoly]
  rw [hpen, Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

/-- Concrete verification that `sampleDiagSystem2D` is semi-strictly definitely hyperbolic, with
constant root multiplicities `{1, 1, 1, 1}` on $S^1$. -/
theorem isSemiStrictlyDefinitelyHyperbolic_sampleDiagSystem2D :
    sampleDiagSystem2D.IsSemiStrictlyDefinitelyHyperbolic := by
  have hB00 : (-sampleDiagSystem2D.B00).PosDef := by
    have heq : -sampleDiagSystem2D.B00 = 1 := by simp [sampleDiagSystem2D]
    rw [heq]
    exact Matrix.PosDef.one
  have hroots : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ r₁ r₂ r₃ r₄ : ℝ,
        (sampleDiagSystem2D.dispersionPoly ξ).roots = {r₁, r₂, r₃, r₄} ∧
        ({r₁, r₂, r₃, r₄} : Multiset ℝ).Nodup := by
    intro ξ hξ
    rw [sampleDiagSystem2D_dispersionPoly hξ]
    have hq2 := negQuadPoly_ne_zero (a := 1) (b := ξ 0) (by norm_num : (0 : ℝ) < 2)
    have hq12 := negQuadPoly_ne_zero (a := 1) (b := ξ 0) (by norm_num : (0 : ℝ) < 12)
    let r₁ := (ξ 0 + √((ξ 0) ^ 2 + 4 * 1 * 2)) / (2 * 1)
    let r₂ := (ξ 0 - √((ξ 0) ^ 2 + 4 * 1 * 2)) / (2 * 1)
    let r₃ := (ξ 0 + √((ξ 0) ^ 2 + 4 * 1 * 12)) / (2 * 1)
    let r₄ := (ξ 0 - √((ξ 0) ^ 2 + 4 * 1 * 12)) / (2 * 1)
    have hmul : (negQuadPoly 1 (ξ 0) 2 * negQuadPoly 1 (ξ 0) 12).roots = {r₁, r₂, r₃, r₄} := by
      rw [Polynomial.roots_mul (mul_ne_zero hq2 hq12),
        negQuadPoly_roots zero_lt_one (by norm_num : (0 : ℝ) < 2),
        negQuadPoly_roots zero_lt_one (by norm_num : (0 : ℝ) < 12)]
      ext x
      simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
        Multiset.count_singleton, r₁, r₂, r₃, r₄]
      ring
    have hdisj : ∀ r s : ℝ,
        (negQuadPoly 1 (ξ 0) 2).IsRoot r → (negQuadPoly 1 (ξ 0) 12).IsRoot s → r ≠ s := by
      intro r s hr hs hrs
      subst hrs
      rw [Polynomial.IsRoot, eval_negQuadPoly] at hr hs
      linarith
    have hr1 : (negQuadPoly 1 (ξ 0) 2).IsRoot r₁ := by
      rw [← Polynomial.mem_roots hq2, negQuadPoly_roots zero_lt_one (by norm_num : (0 : ℝ) < 2)]
      simp [r₁]
    have hr2 : (negQuadPoly 1 (ξ 0) 2).IsRoot r₂ := by
      rw [← Polynomial.mem_roots hq2, negQuadPoly_roots zero_lt_one (by norm_num : (0 : ℝ) < 2)]
      simp [r₂]
    have hr3 : (negQuadPoly 1 (ξ 0) 12).IsRoot r₃ := by
      rw [← Polynomial.mem_roots hq12, negQuadPoly_roots zero_lt_one (by norm_num : (0 : ℝ) < 12)]
      simp [r₃]
    have hr4 : (negQuadPoly 1 (ξ 0) 12).IsRoot r₄ := by
      rw [← Polynomial.mem_roots hq12, negQuadPoly_roots zero_lt_one (by norm_num : (0 : ℝ) < 12)]
      simp [r₄]
    have h12 : r₁ ≠ r₂ :=
      negQuadPoly_roots_ne (a := 1) (b := ξ 0) (c := 2) zero_lt_one (by norm_num)
    have h34 : r₃ ≠ r₄ :=
      negQuadPoly_roots_ne (a := 1) (b := ξ 0) (c := 12) zero_lt_one (by norm_num)
    refine ⟨r₁, r₂, r₃, r₄, hmul, ?_⟩
    simp [Multiset.nodup_cons, h12, h34, hdisj r₁ r₃ hr1 hr3, hdisj r₁ r₄ hr1 hr4,
      hdisj r₂ r₃ hr2 hr3, hdisj r₂ r₄ hr2 hr4]
  rw [LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff]
  refine ⟨hB00, ?_, ?_, ?_⟩
  · intro ξ hξ
    rw [sampleDiagSystem2D_dispersionPoly hξ]
    have hq2 := negQuadPoly_ne_zero (a := 1) (b := ξ 0) (by norm_num : (0 : ℝ) < 2)
    have hq12 := negQuadPoly_ne_zero (a := 1) (b := ξ 0) (by norm_num : (0 : ℝ) < 12)
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_mul hq2 hq12,
        negQuadPoly_natDegree zero_lt_one (by norm_num : (0 : ℝ) < 2),
        negQuadPoly_natDegree zero_lt_one (by norm_num : (0 : ℝ) < 12)]
    · exact (negQuadPoly_splits zero_lt_one (by norm_num : (0 : ℝ) < 2)).mul
        (negQuadPoly_splits zero_lt_one (by norm_num : (0 : ℝ) < 12))
    · simp [Polynomial.eval_mul]
  · intro ξ hξ η hη
    rcases hroots ξ hξ with ⟨a₁, a₂, a₃, a₄, hrx, hnx⟩
    rcases hroots η hη with ⟨b₁, b₂, b₃, b₄, hry, hny⟩
    have hmult : ∀ (p : Polynomial ℝ) (u₁ u₂ u₃ u₄ : ℝ),
        p.roots = {u₁, u₂, u₃, u₄} → ({u₁, u₂, u₃, u₄} : Multiset ℝ).Nodup →
        polyRootMultiplicities p = {1, 1, 1, 1} := by
      intro p u₁ u₂ u₃ u₄ hr hn
      rw [polyRootMultiplicities_def]
      dsimp only
      rw [hr, Multiset.dedup_eq_self.mpr hn]
      have hmem : ∀ x ∈ ({u₁, u₂, u₃, u₄} : Multiset ℝ), p.rootMultiplicity x = 1 := by
        intro x hx
        rw [← Polynomial.count_roots, hr]
        exact Multiset.count_eq_one_of_mem hn hx
      rw [Multiset.map_congr rfl hmem]
      simp
    rw [hmult _ _ _ _ _ hrx hnx, hmult _ _ _ _ _ hry hny]
  · intro ξ hξ ξ₀ hroot
    rcases hroots ξ hξ with ⟨r₁, r₂, r₃, r₄, hrx, hnx⟩
    have hdp := sampleDiagSystem2D_dispersionPoly hξ
    have hp0 : sampleDiagSystem2D.dispersionPoly ξ ≠ 0 := by
      rw [hdp]
      exact mul_ne_zero (negQuadPoly_ne_zero (a := 1) (b := ξ 0) (by norm_num : (0 : ℝ) < 2))
        (negQuadPoly_ne_zero (a := 1) (b := ξ 0) (by norm_num : (0 : ℝ) < 12))
    have hmem : ξ₀ ∈ (sampleDiagSystem2D.dispersionPoly ξ).roots :=
      (Polynomial.mem_roots hp0).mpr hroot
    rw [hrx] at hmem
    have hm1 : (sampleDiagSystem2D.dispersionPoly ξ).rootMultiplicity ξ₀ = 1 := by
      rw [← Polynomial.count_roots, hrx]
      exact Multiset.count_eq_one_of_mem hnx hmem
    rw [hm1]
    have hBMat := sampleDiagSystem2D_BMat hξ
    let dvec : Fin 2 → ℝ := fun i ↦
      if i = 0 then (negQuadPoly 1 (ξ 0) 2).eval ξ₀ else (negQuadPoly 1 (ξ 0) 12).eval ξ₀
    have hpen : sampleDiagSystem2D.pencil ξ₀ ξ = Matrix.diagonal dvec := by
      refine Matrix.ext fun i j ↦ ?_
      rw [LinearSecondOrderSystem.pencil_apply, hBMat]
      fin_cases i <;> fin_cases j <;>
        simp [sampleDiagSystem2D, dvec, LinearSecondOrderSystem.CMat_apply] <;> ring
    rw [LinearSecondOrderSystem.amplitudeSpace_def]
    dsimp only
    rw [congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Module.finrank ℝ (LinearMap.ker M.mulVecLin))
      hpen, finrank_ker_diagonal_mulVecLin]
    have hroot' : (negQuadPoly 1 (ξ 0) 2).eval ξ₀ = 0 ∨
        (negQuadPoly 1 (ξ 0) 12).eval ξ₀ = 0 := by
      rw [Polynomial.IsRoot, hdp, Polynomial.eval_mul] at hroot
      exact mul_eq_zero.mp hroot
    rcases hroot' with h0 | h1
    · have h1 : dvec 1 ≠ 0 := by
        simp [dvec] at h0 ⊢
        linarith
      have hcard : {i : Fin 2 // dvec i = 0} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨0, by simp [dvec, h0]⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · rfl
            · exact absurd hi h1
          right_inv := fun i ↦ by fin_cases i; rfl }
      rw [Fintype.card_congr hcard, Fintype.card_fin]
    · have h0 : dvec 0 ≠ 0 := by
        simp [dvec] at h1 ⊢
        linarith
      have hcard : {i : Fin 2 // dvec i = 0} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨1, by simp [dvec, h1]⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · exact absurd hi h0
            · rfl
          right_inv := fun i ↦ by fin_cases i; rfl }
      rw [Fintype.card_congr hcard, Fintype.card_fin]

/-- Zero-mode dimension check on `sampleDiagSystem2D`: $\dim R_0(\boldsymbol{\xi}) = 2$. -/
theorem finrank_zeroModeSpace_sampleDiagSystem2D
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Module.finrank ℝ (sampleDiagSystem2D.zeroModeSpace ξ) = 2 := by
  simpa using sampleDiagSystem2D.finrank_zeroModeSpace
    isSemiStrictlyDefinitelyHyperbolic_sampleDiagSystem2D hξ

end SampleWitness2D

end Papers.arxiv_2406_00719
