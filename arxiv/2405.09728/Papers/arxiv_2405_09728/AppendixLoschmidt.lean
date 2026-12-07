/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v3),
   https://arxiv.org/abs/2405.09728v3, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.Examples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Generalized Loschmidt Echo and Experimental Detection of Hidden Zero Modes

This module formalizes Appendix B of Monkman and Sirker (`arXiv:2405.09728v3`), establishing:
1. Norm conservation under Hermitian time evolution versus non-conservation of `‖e^{-i t H} ψ‖`
   for non-Hermitian Hamiltonians in Eq. (301).
2. Constant unit Loschmidt echo `ℒ(t) = 1` for exact zero-energy eigenstates (and unimodular
   phase evolution for general eigenstates).
3. Duhamel persistence bounds and the linear-in-chain-length metastability window `0 ≤ t ≤ L / g`
   for normalized hidden zero mode sequences.
4. Quantitative Loschmidt echo plateau and decay comparisons for Example 1 (`h_0 = 1, h_1 = 2`,
   uniform initial state, and detuned hopping `h_1 = 2.2`) and the non-Hermitian SSH chain
   (`t_1 = -0.2, γ = 4/3`, uniform initial state, and detuned hopping `t_1 = -0.1`).

## Main declarations

* `Papers.arxiv_2405_09728.norm_timeEvolve_eq_of_isSelfAdjoint` and
  `Papers.arxiv_2405_09728.nonHermitian_norm_not_conserved_witness`: unitary norm conservation
  versus non-Hermitian norm growth.
* `Papers.arxiv_2405_09728.loschmidtEcho_of_eigenvector` and
  `Papers.arxiv_2405_09728.loschmidtEcho_eq_one_of_re_eigenvalue_zero`: exact eigenstate
  Loschmidt echo behavior.
* `Papers.arxiv_2405_09728.norm_timeEvolve_sub_le`,
  `Papers.arxiv_2405_09728.loschmidtEcho_close_one_of_norm_sub`, and
  `Papers.arxiv_2405_09728.loschmidtEcho_hiddenZeroMode_linear_timescale`: Duhamel perturbation
  bound and linear-in-`L` metastability timescale for hidden zero modes.
* `Papers.arxiv_2405_09728.example1_loschmidt_linear_plateau`,
  `Papers.arxiv_2405_09728.example1_uniform_state_not_hiddenZeroMode`,
  `Papers.arxiv_2405_09728.example1_detuned_not_hiddenZeroMode`,
  `Papers.arxiv_2405_09728.ssh_loschmidt_linear_plateau`,
  `Papers.arxiv_2405_09728.ssh_uniform_state_not_hiddenZeroMode`, and
  `Papers.arxiv_2405_09728.ssh_detuned_not_hiddenZeroMode`: Example 1 and SSH Loschmidt echo
  comparisons of Fig. 5.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v3`, `hidden_arxiv_v4.tex`):
Appendix B (lines 292–322), Eq. (301), and Fig. 5 (`supFig2upper.pdf`, `supFig2lower.pdf`).
All theorems proved here rely solely on standard Lean axioms.
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section GeneralEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma commute_op_timeEvolve (H : E →L[ℂ] E) (t : ℝ) (ψ : E) :
    H (timeEvolve H t ψ) = timeEvolve H t (H ψ) := by
  rw [timeEvolve_def, timeEvolve_def]
  have hcomm : Commute H (-(Complex.I * (t : ℂ)) • H) :=
    (Commute.refl H).smul_right _
  have hexp : Commute H (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) :=
    hcomm.exp_right
  exact congrFun (congrArg DFunLike.coe hexp) ψ

/-- Time derivative of `s ↦ e^{-i s H} ψ` is `-i H (e^{-i t H} ψ)`. -/
theorem hasDerivAt_timeEvolve (H : E →L[ℂ] E) (ψ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ timeEvolve H s ψ) (-(Complex.I : ℂ) • H (timeEvolve H t ψ)) t := by
  let A : E →L[ℂ] E := -(Complex.I : ℂ) • H
  have h1 : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp ((t : ℂ) • A)) (t : ℂ) :=
    hasDerivAt_exp_smul_const' A (t : ℂ)
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      ((1 : ℂ) • (A * NormedSpace.exp ((t : ℂ) • A))) t :=
    h1.scomp t Complex.ofRealCLM.hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) ψ)
      (((1 : ℂ) • (A * NormedSpace.exp ((t : ℂ) • A))) ψ) t :=
    ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have hfn : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) ψ) =
      fun s : ℝ ↦ timeEvolve H s ψ := by
    funext s
    rw [timeEvolve_def]
    congr 2
    simp only [A, smul_smul]
    ring_nf
  have hval : ((1 : ℂ) • (A * NormedSpace.exp ((t : ℂ) • A))) ψ =
      -(Complex.I : ℂ) • H (timeEvolve H t ψ) := by
    have hAt : (t : ℂ) • A = -(Complex.I * (t : ℂ)) • H := by
      simp only [A, smul_smul]; ring_nf
    rw [one_smul]
    change A (NormedSpace.exp ((t : ℂ) • A) ψ) = _
    rw [hAt]
    simp [A, timeEvolve_def]
  rwa [hfn, hval] at h3

private lemma hasDerivAt_timeEvolve_sub (H : E →L[ℂ] E) (ψ : E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ timeEvolve H (t - u) ψ)
      ((Complex.I : ℂ) • H (timeEvolve H (t - s) ψ)) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1 : ℝ) s := by
    simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
  have hcomp := (hasDerivAt_timeEvolve H ψ (t - s)).scomp s hsub
  convert hcomp using 1
  · rfl
  · rw [neg_one_smul, neg_smul, neg_neg]

private lemma const_of_hasDerivAt_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t₀ t₁ : ℝ) : f t₁ = f t₀ := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun s _ ↦ (hf s).hasDerivWithinAt) (fun _ _ ↦ by simp) convex_univ
    (Set.mem_univ t₀) (Set.mem_univ t₁)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Hermitian (self-adjoint) Hamiltonians preserve the squared norm `⟪ψ(t), ψ(t)⟫` for all
times `t : ℝ`. -/
theorem inner_timeEvolve_self_eq_of_isSelfAdjoint (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (t : ℝ) (ψ : E) :
    ⟪timeEvolve H t ψ, timeEvolve H t ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ ⟪timeEvolve H u ψ, timeEvolve H u ψ⟫_ℂ) 0 s := by
    intro s
    have hd := (hasDerivAt_timeEvolve H ψ s).inner ℂ (hasDerivAt_timeEvolve H ψ s)
    convert hd using 1
    have hadj : ⟪H (timeEvolve H s ψ), timeEvolve H s ψ⟫_ℂ =
        ⟪timeEvolve H s ψ, H (timeEvolve H s ψ)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hH.adjoint_eq]
    rw [inner_smul_left, inner_smul_right, hadj]
    simp only [map_neg, Complex.conj_I]
    ring
  have hconst := const_of_hasDerivAt_eq_zero hderiv 0 t
  simpa [timeEvolve_zero] using hconst

/-- Unitary norm conservation: if `H` is self-adjoint, then `‖e^{-i t H} ψ‖ = ‖ψ‖` for all
`t : ℝ`. -/
theorem norm_timeEvolve_eq_of_isSelfAdjoint (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (t : ℝ) (ψ : E) :
    ‖timeEvolve H t ψ‖ = ‖ψ‖ := by
  have hsq : ‖timeEvolve H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 := congrArg Complex.re (inner_timeEvolve_self_eq_of_isSelfAdjoint H hH t ψ)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    norm_cast at h1
  nlinarith [norm_nonneg (timeEvolve H t ψ), norm_nonneg ψ]

/-- For a self-adjoint Hamiltonian and normalized initial state `‖ψ‖ = 1`, the generalized
Loschmidt echo reduces to the standard overlap `⟪ψ, e^{-i t H} ψ⟫`. -/
theorem loschmidtEcho_of_isSelfAdjoint (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {ψ : E} (hψ : ‖ψ‖ = 1) (t : ℝ) :
    loschmidtEcho H ψ t = ⟪ψ, timeEvolve H t ψ⟫_ℂ := by
  rw [loschmidtEcho_def, norm_timeEvolve_eq_of_isSelfAdjoint H hH t ψ, hψ]
  simp

private lemma example1_twoSite_action :
    let H : EuclideanSpace ℂ (Fin 2 × Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 1) :=
      blockFiniteSection example1Symbol 1
    let e₀ : EuclideanSpace ℂ (Fin 2 × Fin 1) :=
      PiLp.single 2 ((0 : Fin 2), (0 : Fin 1)) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2 × Fin 1) :=
      PiLp.single 2 ((1 : Fin 2), (0 : Fin 1)) (1 : ℂ)
    H e₀ = e₀ ∧ H e₁ = e₁ + (2 : ℂ) • e₀ := by
  intro H e₀ e₁
  have hcoord0 : ∀ v : EuclideanSpace ℂ (Fin 2 × Fin 1),
      H v ((0 : Fin 2), (0 : Fin 1)) = v (0, 0) + 2 * v (1, 0) := by
    intro v
    rw [blockFiniteSection_apply_coord, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [blochFourierCoeff_example1Symbol]
  have hcoord1 : ∀ v : EuclideanSpace ℂ (Fin 2 × Fin 1),
      H v ((1 : Fin 2), (0 : Fin 1)) = v (1, 0) := by
    intro v
    rw [blockFiniteSection_apply_coord, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [blochFourierCoeff_example1Symbol]
  refine ⟨?_, ?_⟩
  · ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a]
    fin_cases r
    · change (H e₀).ofLp (0, 0) = e₀.ofLp (0, 0); rw [hcoord0]; simp [e₀]
    · change (H e₀).ofLp (1, 0) = e₀.ofLp (1, 0); rw [hcoord1]
  · ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a]
    fin_cases r
    · change (H e₁).ofLp (0, 0) = (e₁ + (2 : ℂ) • e₀).ofLp (0, 0); rw [hcoord0]; simp [e₀, e₁]
    · change (H e₁).ofLp (1, 0) = (e₁ + (2 : ℂ) • e₀).ofLp (1, 0); rw [hcoord1]; simp [e₀, e₁]

/-- Under non-Hermitian time evolution, the norm `‖e^{-i t H} ψ‖` is in general not conserved:
on the `2`-site finite section of `example1Symbol`, the localized state `|1, 0⟩` evolves at
`t = 1` to `e^{-i}(|1, 0⟩ - 2i |0, 0⟩)` of norm `√5 ≠ 1`. -/
theorem nonHermitian_norm_not_conserved_witness :
    ∃ (H : EuclideanSpace ℂ (Fin 2 × Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 1))
      (ψ : EuclideanSpace ℂ (Fin 2 × Fin 1)) (t : ℝ),
      ‖timeEvolve H t ψ‖ ≠ ‖ψ‖ := by
  let H : EuclideanSpace ℂ (Fin 2 × Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 1) :=
    blockFiniteSection example1Symbol 1
  let e₀ : EuclideanSpace ℂ (Fin 2 × Fin 1) :=
    PiLp.single 2 ((0 : Fin 2), (0 : Fin 1)) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2 × Fin 1) :=
    PiLp.single 2 ((1 : Fin 2), (0 : Fin 1)) (1 : ℂ)
  obtain ⟨hHe₀, hHe₁⟩ := example1_twoSite_action
  let γ : ℝ → EuclideanSpace ℂ (Fin 2 × Fin 1) := fun s ↦
    Complex.exp (-(Complex.I * (s : ℂ))) • (e₁ - (2 * Complex.I * (s : ℂ)) • e₀)
  have hγ_ode : ∀ s : ℝ, HasDerivAt γ (-(Complex.I : ℂ) • H (γ s)) s := by
    intro s
    have hsc : HasDerivAt (fun u : ℝ ↦ -(Complex.I * (u : ℂ))) (-(Complex.I : ℂ)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) (Complex.I * 1) s :=
        (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
      simpa using h1.fun_neg
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(Complex.I * (u : ℂ))))
        (-(Complex.I : ℂ) * Complex.exp (-(Complex.I * (s : ℂ)))) s :=
      (Complex.hasDerivAt_exp _).scomp s hsc
    have hlin : HasDerivAt (fun u : ℝ ↦ (2 * Complex.I * (u : ℂ)) • e₀)
        ((2 * Complex.I * (1 : ℂ)) • e₀) s :=
      ((Complex.ofRealCLM.hasDerivAt).const_mul (2 * Complex.I)).smul_const e₀
    have hvec : HasDerivAt (fun u : ℝ ↦ e₁ - (2 * Complex.I * (u : ℂ)) • e₀)
        (-((2 * Complex.I * (1 : ℂ)) • e₀)) s := by
      simpa using (hasDerivAt_const s e₁).fun_sub hlin
    have hprod := hexp.smul hvec
    have hHγ : H (γ s) = Complex.exp (-(Complex.I * (s : ℂ))) •
        (e₁ + (2 - 2 * Complex.I * (s : ℂ)) • e₀) := by
      have hHe₀' : H e₀ = e₀ := hHe₀
      have hHe₁' : H e₁ = e₁ + (2 : ℂ) • e₀ := hHe₁
      simp only [γ, map_smul, map_sub]
      rw [hHe₁', hHe₀']
      congr 1
      module
    have hderiv_eq : -(Complex.I : ℂ) • H (γ s) =
        Complex.exp (-(Complex.I * (s : ℂ))) • (-((2 * Complex.I * (1 : ℂ)) • e₀)) +
          (-(Complex.I : ℂ) * Complex.exp (-(Complex.I * (s : ℂ)))) •
            (e₁ - (2 * Complex.I * (s : ℂ)) • e₀) := by
      rw [hHγ]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_one, ← mul_assoc, neg_mul]
      have hc : -(Complex.I * Complex.exp (-(Complex.I * (s : ℂ))) * (2 -
        2 * Complex.I * (s : ℂ))) =
          -(Complex.exp (-(Complex.I * (s : ℂ))) * 2 * Complex.I) -
            -(Complex.I * Complex.exp (-(Complex.I * (s : ℂ))) * 2 * Complex.I * (s : ℂ)) := by
        ring
      rw [hc, sub_smul]
      module
    rwa [← hderiv_eq] at hprod
  have hode_const : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ timeEvolve H ((1 : ℝ) - u) (γ u)) 0 s := by
    intro s
    have hop : HasDerivAt
        (fun u : ℝ ↦ NormedSpace.exp (-(Complex.I * (((1 : ℝ) - u : ℝ) : ℂ)) • H))
        ((Complex.I : ℂ) • H *
          NormedSpace.exp (-(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H)) s := by
      let A : (EuclideanSpace ℂ (Fin 2 × Fin 1)) →L[ℂ] (EuclideanSpace ℂ (Fin 2 × Fin 1)) :=
        -(Complex.I : ℂ) • H
      have h1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
          (A * NormedSpace.exp ((((1 : ℝ) - s : ℝ) : ℂ) • A))
          (((1 : ℝ) - s : ℝ) : ℂ) :=
        hasDerivAt_exp_smul_const' A _
      have hsub : HasDerivAt (fun u : ℝ ↦ (((1 : ℝ) - u : ℝ) : ℂ)) (-1 : ℂ) s := by
        have hfn : (fun u : ℝ ↦ (((1 : ℝ) - u : ℝ) : ℂ)) = fun u : ℝ ↦ (1 : ℂ) - (u : ℂ) := by
          funext u; push_cast; rfl
        rw [hfn]
        simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub Complex.ofRealCLM.hasDerivAt
      have h2 := h1.scomp s hsub
      convert h2 using 1
      · funext u; congr 1; simp only [A, smul_smul]; ring_nf
      · have hAs : (((1 : ℝ) - s : ℝ) : ℂ) • A =
            -(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H := by
          simp only [A, smul_smul]; ring_nf
        rw [hAs]
        ext v
        simp [A]
    have hap := ((ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1))
      (EuclideanSpace ℂ (Fin 2 × Fin 1)) ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hop).clm_apply
      (hγ_ode s)
    have hderiv0 : ((Complex.I : ℂ) • H *
          NormedSpace.exp (-(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H)) (γ s) +
        (NormedSpace.exp (-(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H))
          (-(Complex.I : ℂ) • H (γ s)) = 0 := by
      change (Complex.I : ℂ) • H (NormedSpace.exp (-(Complex.I * (((1 : ℝ) -
        s : ℝ) : ℂ)) • H) (γ s)) +
        NormedSpace.exp (-(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H)
          (-(Complex.I : ℂ) • H (γ s)) = 0
      rw [show -(Complex.I : ℂ) • H (γ s) = -((Complex.I : ℂ) • H (γ s)) by rw [neg_smul],
        show NormedSpace.exp (-(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H)
          (-((Complex.I : ℂ) • H (γ s))) =
          -((Complex.I : ℂ) •
            NormedSpace.exp (-(Complex.I * (((1 : ℝ) - s : ℝ) : ℂ)) • H) (H (γ s))) by
              rw [map_neg, map_smul],
        ← timeEvolve_def, ← timeEvolve_def, commute_op_timeEvolve, add_neg_cancel]
    convert hap using 1
    · funext u; rw [timeEvolve_def]; rfl
    · rw [← hderiv0]; rfl
  have heq1 : timeEvolve H 1 e₁ = γ 1 := by
    have hc := const_of_hasDerivAt_eq_zero hode_const 0 1
    simpa [γ, timeEvolve_zero] using hc.symm
  refine ⟨H, e₁, 1, ?_⟩
  rw [heq1]
  have hne1 : ‖e₁‖ = 1 := by simp [e₁]
  have hnormγ : ‖γ 1‖ ^ 2 = 5 := by
    simp only [γ, Complex.ofReal_one, mul_one, norm_smul]
    have hexp1 : ‖Complex.exp (-Complex.I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-1 : ℝ)
    rw [hexp1, one_mul, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, PiLp.single_apply]
    norm_num
  intro hcontra
  rw [hcontra, hne1] at hnormγ
  norm_num at hnormγ

end GeneralEvolution

section Eigenstates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Time evolution of an exact eigenvector `H ψ = E₀ • ψ` is `e^{-i t E₀} ψ`. -/
theorem timeEvolve_of_eigenvector (H : E →L[ℂ] E) {ψ : E} {E₀ : ℂ}
    (heig : H ψ = E₀ • ψ) (t : ℝ) :
    timeEvolve H t ψ = Complex.exp (-(Complex.I * (t : ℂ)) * E₀) • ψ := by
  let γ : ℝ → E := fun s ↦ Complex.exp (-(Complex.I * (s : ℂ)) * E₀) • ψ
  have hγ : ∀ s : ℝ, HasDerivAt γ (-(Complex.I : ℂ) • H (γ s)) s := by
    intro s
    have hsc : HasDerivAt (fun u : ℝ ↦ -(Complex.I * (u : ℂ)) * E₀)
        (-(Complex.I : ℂ) * E₀) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) (Complex.I * 1) s :=
        (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
      have h2 := (h1.fun_neg).mul_const E₀
      simpa using h2
    have hexp := ((Complex.hasDerivAt_exp _).scomp s hsc).smul_const ψ
    have heq_rhs : -(Complex.I : ℂ) • H (γ s) =
        ((-(Complex.I : ℂ) * E₀) • Complex.exp (-(Complex.I * (s : ℂ)) * E₀)) • ψ := by
      dsimp only [γ]
      rw [map_smul, heig, smul_smul, smul_smul, smul_eq_mul]
      congr 1
      ring
    rwa [← heq_rhs] at hexp
  have hconst : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦
        (NormedSpace.exp (-(Complex.I * ((t - u : ℝ) : ℂ)) • H)) (γ u)) 0 s := by
    intro s
    let A : E →L[ℂ] E := -(Complex.I : ℂ) • H
    have h1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
        (A * NormedSpace.exp (((t - s : ℝ) : ℂ) • A)) ((t - s : ℝ) : ℂ) :=
      hasDerivAt_exp_smul_const' A _
    have hsub : HasDerivAt (fun u : ℝ ↦ ((t - u : ℝ) : ℂ)) (-1 : ℂ) s := by
      have hfn : (fun u : ℝ ↦ ((t - u : ℝ) : ℂ)) = fun u : ℝ ↦ (t : ℂ) - (u : ℂ) := by
        funext u; push_cast; rfl
      rw [hfn]
      simpa using (hasDerivAt_const s (t : ℂ)).fun_sub Complex.ofRealCLM.hasDerivAt
    have hop : HasDerivAt
        (fun u : ℝ ↦ NormedSpace.exp (-(Complex.I * ((t - u : ℝ) : ℂ)) • H))
        ((Complex.I : ℂ) • H *
          NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H)) s := by
      convert h1.scomp s hsub using 1
      · funext u; congr 1; simp only [A, smul_smul]; ring_nf
      · have hAs : ((t - s : ℝ) : ℂ) • A = -(Complex.I * ((t - s : ℝ) : ℂ)) • H := by
          simp only [A, smul_smul]; ring_nf
        rw [hAs]
        ext v
        simp [A]
    have hap := ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt
      s hop).clm_apply (hγ s)
    have hderiv0 : ((Complex.I : ℂ) • H * NormedSpace.exp (-(Complex.I * ((t -
      s : ℝ) : ℂ)) • H)) (γ s) +
        (NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H))
          (-(Complex.I : ℂ) • H (γ s)) = 0 := by
      change (Complex.I : ℂ) • H (NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H) (γ s)) +
        NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H)
          (-(Complex.I : ℂ) • H (γ s)) = 0
      rw [show -(Complex.I : ℂ) • H (γ s) = -((Complex.I : ℂ) • H (γ s)) by rw [neg_smul],
        show NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H) (-((Complex.I : ℂ) • H (γ s))) =
          -((Complex.I : ℂ) • NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H) (H (γ s))) by
            rw [map_neg, map_smul],
        ← timeEvolve_def, ← timeEvolve_def, commute_op_timeEvolve, add_neg_cancel]
    convert hap using 1
    · rfl
    · rw [← hderiv0]; rfl
  have heq := const_of_hasDerivAt_eq_zero hconst 0 t
  have heq0 : NormedSpace.exp (-(Complex.I * ((t - 0 : ℝ) : ℂ)) • H) (γ 0) = timeEvolve H t ψ := by
    simp [γ, timeEvolve_def]
  have heqt : NormedSpace.exp (-(Complex.I * ((t - t : ℝ) : ℂ)) • H) (γ t) = γ t := by
    simp [γ]
  change timeEvolve H t ψ = γ t
  rw [← heq0, ← heqt, heq]

/-- For a normalized eigenstate `H ψ = E₀ • ψ` (`‖ψ‖ = 1`), the generalized Loschmidt echo
has unit modulus `‖ℒ(t)‖ = 1` and oscillates purely with the real part of the eigenvalue:
`ℒ(t) = e^{-i Re(E₀) t}`. -/
theorem loschmidtEcho_of_eigenvector (H : E →L[ℂ] E) {ψ : E} {E₀ : ℂ}
    (heig : H ψ = E₀ • ψ) (hψ : ‖ψ‖ = 1) (t : ℝ) :
    loschmidtEcho H ψ t = Complex.exp (-Complex.I * (E₀.re : ℂ) * (t : ℂ)) ∧
      ‖loschmidtEcho H ψ t‖ = 1 := by
  rw [loschmidtEcho_def, timeEvolve_of_eigenvector H heig t, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hψ, norm_smul, hψ]
  simp only [mul_one]
  have hdecomp : -(Complex.I * (t : ℂ)) * E₀ =
      ((t * E₀.im : ℝ) : ℂ) + ((-E₀.re * t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  have hnorm : ‖Complex.exp (-(Complex.I * (t : ℂ)) * E₀)‖ = Real.exp (t * E₀.im) := by
    rw [hdecomp, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm, hdecomp, Complex.exp_add, Complex.ofReal_exp]
  simp only [map_one, one_pow, mul_one, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  refine ⟨?_, ?_⟩
  · congr 1
    push_cast
    ring
  · rw [Complex.norm_exp_ofReal_mul_I]

/-- Any normalized eigenstate with zero real energy (`Re(E₀) = 0`, in particular an exact zero
mode `E₀ = 0`) satisfies `ℒ(t) = 1` for all `t : ℝ`. -/
theorem loschmidtEcho_eq_one_of_re_eigenvalue_zero (H : E →L[ℂ] E) {ψ : E} {E₀ : ℂ}
    (heig : H ψ = E₀ • ψ) (hre : E₀.re = 0) (hψ : ‖ψ‖ = 1) (t : ℝ) :
    loschmidtEcho H ψ t = 1 := by
  rw [(loschmidtEcho_of_eigenvector H heig hψ t).1, hre]
  simp

/-- Exact zero-energy eigenstates `H ψ = 0` (`‖ψ‖ = 1`) satisfy `ℒ(t) = 1` for all `t : ℝ`. -/
theorem loschmidtEcho_eq_one_of_zero_eigenvector (H : E →L[ℂ] E) {ψ : E}
    (hzero : H ψ = 0) (hψ : ‖ψ‖ = 1) (t : ℝ) :
    loschmidtEcho H ψ t = 1 :=
  loschmidtEcho_eq_one_of_re_eigenvalue_zero H (E₀ := 0) (by simpa using hzero) rfl hψ t

end Eigenstates

section DuhamelPersistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Operator norm bound `‖e^{-i t H}‖ ≤ e^{t ‖H‖}` for `t ≥ 0`. -/
theorem norm_timeEvolve_op_le (H : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)‖ ≤ Real.exp (t * ‖H‖) := by
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hle := TauCeti.norm_exp_smul_le hone H (-(Complex.I * (t : ℂ)))
  have hnorm : ‖H‖ * ‖-(Complex.I * (t : ℂ))‖ = t * ‖H‖ := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_comm]
  rwa [hnorm] at hle

/-- Duhamel perturbation bound: for `t ≥ 0`, `‖e^{-i t H} v - v‖ ≤ ‖H v‖ * t * e^{t ‖H‖}`. -/
theorem norm_timeEvolve_sub_le (H : E →L[ℂ] E) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvolve H t v - v‖ ≤ ‖H v‖ * t * Real.exp (t * ‖H‖) := by
  let φ : ℝ → E := fun s ↦ timeEvolve H (t - s) v
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt φ ((Complex.I : ℂ) • H (timeEvolve H (t - s) v)) (Set.Icc 0 t) s :=
    fun s _ ↦ (hasDerivAt_timeEvolve_sub H v t s).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(Complex.I : ℂ) • H (timeEvolve H (t - s) v)‖ ≤ Real.exp (t * ‖H‖) * ‖H v‖ := by
    intro s hs
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have htst : t - s ≤ t := sub_le_self t hs.1
    rw [norm_smul, Complex.norm_I, one_mul, commute_op_timeEvolve, timeEvolve_def]
    calc
      ‖NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H) (H v)‖
          ≤ ‖NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • H)‖ * ‖H v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp ((t - s) * ‖H‖) * ‖H v‖ :=
        mul_le_mul_of_nonneg_right (norm_timeEvolve_op_le H hts0) (norm_nonneg _)
      _ ≤ Real.exp (t * ‖H‖) * ‖H v‖ :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htst (norm_nonneg _)))
          (norm_nonneg _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 t)
    (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  have hφ0 : φ 0 = timeEvolve H t v := by simp [φ]
  have hφt : φ t = v := by simp [φ]
  have hdist : ‖(0 : ℝ) - t‖ = t := by
    rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hφ0, hφt, hdist] at hmv
  calc
    ‖timeEvolve H t v - v‖ ≤ Real.exp (t * ‖H‖) * ‖H v‖ * t := hmv
    _ = ‖H v‖ * t * Real.exp (t * ‖H‖) := by ring

/-- If `‖v‖ = 1` and `‖e^{-i t H} v - v‖ ≤ δ < 1`, then the generalized Loschmidt echo is
close to `1`: `‖ℒ(t) - 1‖ ≤ 2 δ / (1 - δ)` and `|Re[ℒ(t)] - 1| ≤ 2 δ / (1 - δ)`. -/
theorem loschmidtEcho_close_one_of_norm_sub (H : E →L[ℂ] E) {v : E} (hv : ‖v‖ = 1)
    (t : ℝ) {δ : ℝ} (hδ1 : δ < 1) (hsub : ‖timeEvolve H t v - v‖ ≤ δ) :
    ‖loschmidtEcho H v t - 1‖ ≤ 2 * δ / (1 - δ) ∧
      |(loschmidtEcho H v t).re - 1| ≤ 2 * δ / (1 - δ) := by
  let w : E := timeEvolve H t v
  have hw_low : 1 - δ ≤ ‖w‖ := by
    have htri : ‖v‖ ≤ ‖w‖ + ‖w - v‖ := by
      calc ‖v‖ = ‖w + (v - w)‖ := by abel_nf
        _ ≤ ‖w‖ + ‖v - w‖ := norm_add_le _ _
        _ = ‖w‖ + ‖w - v‖ := by rw [norm_sub_rev]
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_abs : |‖w‖ - 1| ≤ δ := by
    have h1 : |‖w‖ - ‖v‖| ≤ ‖w - v‖ := abs_norm_sub_norm_le w v
    rw [hv] at h1
    exact h1.trans hsub
  have hinner : ‖⟪v, w⟫_ℂ - 1‖ ≤ δ := by
    have h1 : ⟪v, w⟫_ℂ - 1 = ⟪v, w - v⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    rw [h1]
    calc
      ‖⟪v, w - v⟫_ℂ‖ ≤ ‖v‖ * ‖w - v‖ := norm_inner_le_norm v (w - v)
      _ = ‖w - v‖ := by rw [hv, one_mul]
      _ ≤ δ := hsub
  have hdiff : loschmidtEcho H v t - 1 =
      ((⟪v, w⟫_ℂ - 1) + (1 - (‖w‖ : ℂ))) / (‖w‖ : ℂ) := by
    rw [loschmidtEcho_def]
    dsimp only [w]
    have hwne : (‖timeEvolve H t v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    field_simp [hwne]
    ring
  have hnorm_diff : ‖loschmidtEcho H v t - 1‖ ≤ 2 * δ / (1 - δ) := by
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos]
    have hnum : ‖(⟪v, w⟫_ℂ - 1) + (1 - (‖w‖ : ℂ))‖ ≤ 2 * δ := by
      have hreal : ‖(1 : ℂ) - (‖w‖ : ℂ)‖ ≤ δ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm]
        exact hw_abs
      linarith [norm_add_le (⟪v, w⟫_ℂ - 1) (1 - (‖w‖ : ℂ))]
    calc
      ‖(⟪v, w⟫_ℂ - 1) + (1 - (‖w‖ : ℂ))‖ / ‖w‖ ≤ (2 * δ) / ‖w‖ :=
        div_le_div_of_nonneg_right hnum hw_pos.le
      _ ≤ (2 * δ) / (1 - δ) := by
        have hδ0 : 0 ≤ 2 * δ := by linarith [norm_nonneg (timeEvolve H t v - v)]
        exact div_le_div_of_nonneg_left hδ0 (by linarith) hw_low
  refine ⟨hnorm_diff, ?_⟩
  have hre : (loschmidtEcho H v t).re - 1 = (loschmidtEcho H v t - 1).re := by simp
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans hnorm_diff

private lemma tendsto_nat_add_one_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * r ^ m) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h2 : Tendsto (fun m : ℕ ↦ r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hsum : (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) =
      fun m : ℕ ↦ (m : ℝ) * r ^ m + r ^ m := by
    ext m; ring
  rw [hsum]
  simpa using h1.add h2

/-- Linear-in-chain-length metastability timescale (Appendix B, lines 316–320):
if `‖H m‖ ≤ M`, `‖v m‖ = 1`, `‖H m (v m)‖ ≤ C * ρ ^ m` (`0 < ρ < 1`), and `0 < g` satisfies
`M / g < -Real.log ρ` (so `e^{M / g} ρ < 1`), then for every `ε > 0`, for all sufficiently large
`m`, the generalized Loschmidt echo satisfies `‖ℒ(t) - 1‖ < ε` and `|Re[ℒ(t)] - 1| < ε`
uniformly on the linear time window `0 ≤ t ≤ (m + 1) / g`. -/
theorem loschmidtEcho_hiddenZeroMode_linear_timescale
    {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℂ (F m)]
    [∀ m, CompleteSpace (F m)]
    (H : ∀ m, F m →L[ℂ] F m) (v : ∀ m, F m)
    {M C ρ g : ℝ} (_hM : 0 ≤ M) (hC : 0 ≤ C) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) (hg : 0 < g)
    (hHnorm : ∀ m, ‖H m‖ ≤ M) (hvnorm : ∀ m, ‖v m‖ = 1)
    (hleak : ∀ m, ‖H m (v m)‖ ≤ C * ρ ^ m)
    (hvel : M / g < -Real.log ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (m : ℕ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (((m : ℝ) + 1) / g),
      ‖loschmidtEcho (H m) (v m) t - 1‖ < ε ∧
        |(loschmidtEcho (H m) (v m) t).re - 1| < ε := by
  let r : ℝ := Real.exp (M / g) * ρ
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hlog : M / g + Real.log ρ < 0 := by linarith
    have hexp : Real.exp (M / g + Real.log ρ) < 1 := Real.exp_lt_one_iff.mpr hlog
    rwa [Real.exp_add, Real.exp_log hρ0] at hexp
  let K : ℝ := C * Real.exp (M / g) / g
  have hK0 : 0 ≤ K := by positivity
  let δ : ℕ → ℝ := fun m ↦ K * (((m : ℝ) + 1) * r ^ m)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_nat_add_one_mul_pow_zero hr0 hr1).const_mul K
  have hδ_lt1 : ∀ᶠ m in atTop, δ m < 1 :=
    (tendsto_order.mp hδ_tendsto).2 1 zero_lt_one
  have hδ_small : ∀ᶠ m in atTop, 2 * δ m < ε * (1 - δ m) := by
    have hlim : Tendsto (fun m ↦ 2 * δ m - ε * (1 - δ m)) atTop (𝓝 (-ε)) := by
      have h1 := (hδ_tendsto.const_mul 2).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_tendsto).const_mul ε)
      simpa using h1
    filter_upwards [(tendsto_order.mp hlim).2 0 (by linarith)] with m hm
    linarith
  filter_upwards [hδ_lt1, hδ_small] with m hm1 hmε t ht
  have hsub_le : ‖timeEvolve (H m) t (v m) - v m‖ ≤ δ m := by
    have hduh := norm_timeEvolve_sub_le (H m) (v m) ht.1
    have hexp_le : Real.exp (t * ‖H m‖) ≤ Real.exp ((((m : ℝ) + 1) / g) * M) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        t * ‖H m‖ ≤ (((m : ℝ) + 1) / g) * ‖H m‖ :=
          mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ (((m : ℝ) + 1) / g) * M :=
          mul_le_mul_of_nonneg_left (hHnorm m) (by positivity)
    have hprod : ‖H m (v m)‖ * t * Real.exp (t * ‖H m‖) ≤
        (C * ρ ^ m) * (((m : ℝ) + 1) / g) * Real.exp ((((m : ℝ) + 1) / g) * M) := by
      have h1 : ‖H m (v m)‖ * t ≤ (C * ρ ^ m) * (((m : ℝ) + 1) / g) :=
        mul_le_mul (hleak m) ht.2 ht.1 (by positivity)
      exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    have hrewrite : (C * ρ ^ m) * (((m : ℝ) + 1) / g) * Real.exp ((((m : ℝ) + 1) / g) * M) =
        δ m := by
      have hexp_split : Real.exp ((((m : ℝ) + 1) / g) * M) =
          Real.exp (M / g) * (Real.exp (M / g)) ^ m := by
        have harg : (((m : ℝ) + 1) / g) * M = M / g + (m : ℝ) * (M / g) := by ring
        rw [harg, Real.exp_add, Real.exp_nat_mul]
      simp only [δ, K, r, hexp_split, mul_pow]
      ring
    exact hduh.trans (hprod.trans_eq hrewrite)
  have hclose := loschmidtEcho_close_one_of_norm_sub (H m) (hvnorm m) t hm1 hsub_le
  have hfrac : 2 * δ m / (1 - δ m) < ε := (div_lt_iff₀ (by linarith)).mpr hmε
  exact ⟨hclose.1.trans_lt hfrac, hclose.2.trans_lt hfrac⟩

end DuhamelPersistence

section Example1Loschmidt

/-- Normalized truncated hidden zero mode of Example 1 (line 316). -/
def example1NormalizedVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) :=
  ‖example1TruncatedVec m‖⁻¹ • example1TruncatedVec m

theorem example1NormalizedVec_def (m : ℕ) :
    example1NormalizedVec m = ‖example1TruncatedVec m‖⁻¹ • example1TruncatedVec m := by
  simp only [example1NormalizedVec]

private lemma norm_example1TruncatedVec_ge (m : ℕ) :
    Real.sqrt 3 / 2 ≤ ‖example1TruncatedVec m‖ := by
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ ‖example1TruncatedVec m‖ ^ 2 := by
    rw [example1TruncatedVec_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
    have h4 : 1 / (4 : ℝ) ^ (m + 1) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m))
    linarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

private lemma norm_example1TruncatedVec_le_one (m : ℕ) :
    ‖example1TruncatedVec m‖ ≤ 1 := by
  have hsq : ‖example1TruncatedVec m‖ ^ 2 ≤ 1 ^ 2 := by
    rw [example1TruncatedVec_norm_sq]
    have : 0 ≤ 1 / (4 : ℝ) ^ (m + 1) := by positivity
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem norm_example1NormalizedVec (m : ℕ) : ‖example1NormalizedVec m‖ = 1 := by
  have hpos : 0 < ‖example1TruncatedVec m‖ :=
    lt_of_lt_of_le (by positivity) (norm_example1TruncatedVec_ge m)
  rw [example1NormalizedVec_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Uniform operator norm bound `‖H_m‖ ≤ 3` for the finite sections of Example 1. -/
theorem norm_blockFiniteSection_example1_le (m : ℕ) :
    ‖blockFiniteSection example1Symbol m‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hcoord : ∀ r : Fin (m + 1),
      blockFiniteSection example1Symbol m x (r, 0) =
        x (r, 0) + (if _ : (r : ℕ) < m then 2 * x (⟨(r : ℕ) + 1, by omega⟩, 0) else 0) := by
    intro r
    rw [blockFiniteSection_apply_coord]
    have hsum : (∑ c : Fin (m + 1), ∑ b : Fin 1,
        blochFourierCoeff example1Symbol ((c : ℤ) - (r : ℤ)) 0 b * x (c, b)) =
        ∑ c : Fin (m + 1),
          ((if c = r then x (r, 0) else 0) +
           (if (c : ℕ) = (r : ℕ) + 1 then 2 * x (c, 0) else 0)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fin.sum_univ_one, blochFourierCoeff_example1Symbol]
      by_cases hcr : c = r
      · subst hcr; simp
      · by_cases hcr1 : (c : ℕ) = (r : ℕ) + 1
        · have hsub1 : (c : ℤ) - (r : ℤ) = 1 := by omega
          have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := by omega
          simp [hcr, hcr1]
        · have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := by
            intro h; exact hcr (Fin.ext (by omega))
          have hsub1 : (c : ℤ) - (r : ℤ) ≠ 1 := by omega
          simp [hcr, hcr1, hsub0, hsub1]
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    · simp
    · by_cases hrm : (r : ℕ) < m
      · simp only [hrm, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1))]
        · simp
        · intro c _ hc
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hc
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hrm, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Fin.isLt c; omega
  let y : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) := WithLp.toLp 2 fun p ↦
    if _ : (p.1 : ℕ) < m then (2 : ℂ) * x (⟨(p.1 : ℕ) + 1, by omega⟩, p.2) else 0
  have heq : blockFiniteSection example1Symbol m x = x + y := by
    ext p; rcases p with ⟨r, a⟩; rw [Fin.eq_zero a, PiLp.add_apply, hcoord r]
  have hy_norm : ‖y‖ ≤ 2 * ‖x‖ := by
    have hsq : ‖y‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      have hterm : ∀ r : Fin (m + 1),
          ‖y.ofLp (r, 0)‖ ^ 2 ≤
            4 * (if h : (r : ℕ) < m then ‖x.ofLp (⟨(r : ℕ) + 1, by omega⟩, 0)‖ ^ 2 else 0) := by
        intro r
        by_cases hrm : (r : ℕ) < m
        · simp only [y, hrm, ↓reduceDIte, norm_mul, Complex.norm_ofNat]
          ring_nf; exact le_rfl
        · simp [y, hrm]
      calc
        ∑ r : Fin (m + 1), ‖y.ofLp (r, 0)‖ ^ 2
            ≤ ∑ r : Fin (m + 1),
              4 * (if h : (r : ℕ) < m then
                ‖x.ofLp (⟨(r : ℕ) + 1, by omega⟩, 0)‖ ^ 2 else 0) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
        _ = 4 * ∑ r : Fin (m + 1),
              (if h : (r : ℕ) < m then ‖x.ofLp (⟨(r : ℕ) + 1, by omega⟩, 0)‖ ^ 2 else 0) := by
          rw [← Finset.mul_sum]
        _ ≤ 4 * ∑ r : Fin (m + 1), ‖x.ofLp (r, 0)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hcongr_rhs : ∑ r : Fin (m + 1), ‖x.ofLp (r, 0)‖ ^ 2 =
              ∑ k ∈ Finset.range (m + 1),
                if h : k < m + 1 then ‖x.ofLp (⟨k, h⟩, 0)‖ ^ 2 else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [r.isLt]
          rw [Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ if h : k < m then ‖x.ofLp (⟨k + 1, by omega⟩, 0)‖ ^ 2 else 0) (m + 1),
            Finset.sum_range_succ, dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), add_zero,
            hcongr_rhs, Finset.sum_range_succ']
          have hshift : (∑ k ∈ Finset.range m,
              if h : k < m then ‖x.ofLp (⟨k + 1, by omega⟩, 0)‖ ^ 2 else 0) =
              ∑ k ∈ Finset.range m,
              if h : k + 1 < m + 1 then ‖x.ofLp (⟨k + 1, h⟩, 0)‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k < m := Finset.mem_range.mp hk
            simp [hkm]
          rw [hshift]
          have h0nn : 0 ≤ if h : 0 < m + 1 then ‖x.ofLp (⟨0, h⟩, 0)‖ ^ 2 else 0 := by
            split_ifs <;> positivity
          linarith
        _ = 2 ^ 2 * ∑ r : Fin (m + 1), ‖x.ofLp (r, 0)‖ ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc
    ‖blockFiniteSection example1Symbol m x‖ = ‖x + y‖ := by rw [heq]
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    _ ≤ ‖x‖ + 2 * ‖x‖ := by linarith
    _ = 3 * ‖x‖ := by ring

theorem norm_blockFiniteSection_example1NormalizedVec_le (m : ℕ) :
    ‖blockFiniteSection example1Symbol m (example1NormalizedVec m)‖ ≤
      (1 / 2 : ℝ) ^ m := by
  have hsm : blockFiniteSection example1Symbol m (example1NormalizedVec m) =
      ‖example1TruncatedVec m‖⁻¹ •
        blockFiniteSection example1Symbol m (example1TruncatedVec m) := by
    rw [example1NormalizedVec_def]
    change (blockFiniteSection example1Symbol m).restrictScalars ℝ
      (‖example1TruncatedVec m‖⁻¹ • example1TruncatedVec m) =
      ‖example1TruncatedVec m‖⁻¹ •
        (blockFiniteSection example1Symbol m).restrictScalars ℝ (example1TruncatedVec m)
    exact map_smul _ _ _
  have hpos : 0 < ‖example1TruncatedVec m‖ :=
    lt_of_lt_of_le (by positivity) (norm_example1TruncatedVec_ge m)
  rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    example1TruncatedVec_norm_image]
  have hinv : ‖example1TruncatedVec m‖⁻¹ ≤ 2 / Real.sqrt 3 := by
    have h1 := inv_anti₀ (by positivity) (norm_example1TruncatedVec_ge m)
    simpa [inv_div] using h1
  calc
    ‖example1TruncatedVec m‖⁻¹ * (Real.sqrt 3 / (2 : ℝ) ^ (m + 1))
        ≤ (2 / Real.sqrt 3) * (Real.sqrt 3 / (2 : ℝ) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [pow_succ, one_div, inv_pow]
      field_simp [hsq3]

/-- Example 1 linear-in-`L` Loschmidt echo plateau (Appendix B, line 316, Fig. 5 upper panel):
for any effective velocity `g > 3 / ln 2`, the normalized hidden zero mode `example1NormalizedVec`
maintains `Re[ℒ(t)] ≈ 1` uniformly on `0 ≤ t ≤ (m + 1) / g` for large chains. -/
theorem example1_loschmidt_linear_plateau {g : ℝ} (hg : 3 / Real.log 2 < g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (m : ℕ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (((m : ℝ) + 1) / g),
      ‖loschmidtEcho (blockFiniteSection example1Symbol m)
          (example1NormalizedVec m) t - 1‖ < ε ∧
        |(loschmidtEcho (blockFiniteSection example1Symbol m)
          (example1NormalizedVec m) t).re - 1| < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgpos : 0 < g := lt_trans (by positivity) hg
  have hvel : 3 / g < -Real.log (1 / 2 : ℝ) := by
    rw [one_div, Real.log_inv, neg_neg]
    exact (div_lt_iff₀ hgpos).mpr (by linarith [(div_lt_iff₀ hlog2).mp hg])
  exact loschmidtEcho_hiddenZeroMode_linear_timescale
    (fun m ↦ blockFiniteSection example1Symbol m) example1NormalizedVec
    (by norm_num) zero_le_one (by norm_num) (by norm_num) hgpos
    norm_blockFiniteSection_example1_le norm_example1NormalizedVec
    (fun m ↦ by simpa using norm_blockFiniteSection_example1NormalizedVec_le m)
    hvel hε

/-- Normalized uniform state `u_m(r, 0) = (m + 1)^{-1/2}` on the finite chain (line 316). -/
def example1UniformVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ)

theorem example1UniformVec_def (m : ℕ) :
    example1UniformVec m =
      WithLp.toLp 2 fun _ : Fin (m + 1) × Fin 1 ↦ (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
  simp only [example1UniformVec]

@[simp]
theorem example1UniformVec_apply (m : ℕ) (p : Fin (m + 1) × Fin 1) :
    example1UniformVec m p = (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
  simp only [example1UniformVec, WithLp.ofLp_toLp]

theorem norm_example1UniformVec (m : ℕ) : ‖example1UniformVec m‖ = 1 := by
  have hsq : ‖example1UniformVec m‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have hterm : ∀ r : Fin (m + 1),
        ∑ b : Fin 1, ‖(example1UniformVec m).ofLp (r, b)‖ ^ 2 = ((m : ℝ) + 1)⁻¹ := fun r ↦ by
      rw [Fin.sum_univ_one, example1UniformVec_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (example1UniformVec m)]

/-- The uniform state on Example 1 fails to be a hidden zero mode: `‖H_m u_m‖^2 ≥ 9 m / (m + 1)`
does not vanish as `m → ∞` (line 316, Fig. 5 upper panel). -/
theorem example1_uniform_state_not_hiddenZeroMode :
    ¬IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection example1Symbol m) example1UniformVec := by
  rw [isHiddenZeroModeSeq_iff]
  rintro ⟨_, _, hlim⟩
  have hlb : ∀ᶠ m in atTop, (2 : ℝ) ≤
    ‖blockFiniteSection example1Symbol m (example1UniformVec m)‖ := by
    rw [eventually_atTop]
    refine ⟨1, fun m hm ↦ ?_⟩
    have hsq : (2 : ℝ) ^ 2 ≤ ‖blockFiniteSection example1Symbol m (example1UniformVec m)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      have hterm : ∀ r : Fin (m + 1), (r : ℕ) < m →
          ‖(blockFiniteSection example1Symbol m (example1UniformVec m)).ofLp (r, 0)‖ ^ 2 =
            9 / ((m : ℝ) + 1) := by
        intro r hrm
        rw [blockFiniteSection_apply_coord]
        simp only [Fin.sum_univ_one, example1UniformVec_apply]
        rw [Fin.sum_univ_eq_sum_range
          (fun c : ℕ ↦ blochFourierCoeff example1Symbol ((c : ℤ) - (r : ℤ)) 0 0 *
            (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ)) (m + 1)]
        have hsum : (∑ c ∈ Finset.range (m + 1),
            blochFourierCoeff example1Symbol ((c : ℤ) - (r : ℤ)) 0 0 *
              (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ)) =
            (((3 * (Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ)) := by
          have hr_mem : (r : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Fin.isLt r)
          have hr1_mem : (r : ℕ) + 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hr_mem,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hr1_mem⟩)]
          have hzero_rest : ∑ c ∈ (Finset.range (m + 1)).erase (r : ℕ) |>.erase ((r : ℕ) + 1),
              blochFourierCoeff example1Symbol ((c : ℤ) - (r : ℤ)) 0 0 *
                (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℝ) : ℂ) = 0 := by
            refine Finset.sum_eq_zero fun c hc ↦ ?_
            have hc1 := (Finset.mem_erase.mp hc).1
            have hc0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            rw [blochFourierCoeff_example1Symbol_ne (by omega) (by omega)]
            simp
          rw [hzero_rest, add_zero,
            show ((r : ℕ) : ℤ) - (r : ℤ) = 0 by ring,
            show (((r : ℕ) + 1 : ℕ) : ℤ) - (r : ℤ) = 1 by push_cast; ring]
          simp only [blochFourierCoeff_example1Symbol_zero, blochFourierCoeff_example1Symbol_one,
            Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, one_mul]
          push_cast; ring
        rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
        ring
      have hge : (∑ r : Fin (m + 1),
          if (r : ℕ) < m then 9 / ((m : ℝ) + 1) else 0) ≤
          ∑ r : Fin (m + 1),
            ‖(blockFiniteSection example1Symbol m (example1UniformVec m)).ofLp (r, 0)‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hrm : (r : ℕ) < m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrm h), hterm r hrm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrm)]; exact sq_nonneg _
      have hsum_val : (∑ r : Fin (m + 1), if (r : ℕ) < m then 9 / ((m : ℝ) + 1) else 0) =
          9 * (m : ℝ) / ((m : ℝ) + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < m then 9 / ((m : ℝ) + 1) else 0) (m + 1),
          Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), add_zero]
        have hcongr : (∑ k ∈ Finset.range m, if k < m then 9 / ((m : ℝ) + 1) else 0) =
            ∑ _ ∈ Finset.range m, 9 / ((m : ℝ) + 1) :=
          Finset.sum_congr rfl fun k hk ↦
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h)
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hfrac : (2 : ℝ) ^ 2 ≤ 9 * (m : ℝ) / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  have hge2 : (2 : ℝ) ≤ (0 : ℝ) := ge_of_tendsto hlim hlb
  norm_num at hge2

/-- Detuned Example 1 symbol `h_det(k) = 1 + (11 / 5) e^{-ik}` (`h_0 = 1`, `h_1 = 2.2`, line 316,
Fig. 5 upper panel). -/
def example1DetunedSymbol : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ) :=
  ofMatrixContinuousMap (Matrix.of fun _ _ ↦ 1 + (11 / 5 : ℂ) • fourier (T := 1) (-1))

theorem example1DetunedSymbol_def :
    example1DetunedSymbol =
      ofMatrixContinuousMap (Matrix.of fun _ _ ↦ 1 + (11 / 5 : ℂ) • fourier (T := 1) (-1)) := by
  simp only [example1DetunedSymbol]

@[simp]
theorem example1DetunedSymbol_apply (t : UnitAddCircle) :
    example1DetunedSymbol t 0 0 = 1 + (11 / 5 : ℂ) * fourier (T := 1) (-1) t := by
  simp [example1DetunedSymbol]

private lemma blochFourierCoeff_example1DetunedSymbol (j : ℤ) :
    blochFourierCoeff example1DetunedSymbol j =
      if j = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ)
      else if j = 1 then (11 / 5 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      else 0 := by
  ext a b
  rw [Fin.eq_zero a, Fin.eq_zero b, blochFourierCoeff_entry]
  have hcont : (continuousMatrixEntry example1DetunedSymbol 0 0 : UnitAddCircle → ℂ) =
      ((1 : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) +
        (((11 / 5 : ℂ) • fourier (T := 1) (-1) : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) :=
    funext fun t ↦ by simp
  have h1 : ((1 : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) =
      (1 : ℂ) • (fourier (T := 1) 0 : UnitAddCircle → ℂ) :=
    funext fun t ↦ by simp
  have ha : Integrable ((1 : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (1 : C(UnitAddCircle, ℂ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (((11 / 5 : ℂ) • fourier (T := 1) (-1) : C(UnitAddCircle, ℂ)) :
      UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    (((11 / 5 : ℂ) • fourier (T :=
      1) (-1) : C(UnitAddCircle, ℂ)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hcont, congrFun (fourierCoeff.add ha hb) (-j), Pi.add_apply, h1]
  change fourierCoeff ((1 : ℂ) • (fourier (T := 1) 0 : UnitAddCircle → ℂ)) (-j) +
    fourierCoeff ((11 / 5 : ℂ) • (fourier (T := 1) (-1) : UnitAddCircle → ℂ)) (-j) = _
  rw [fourierCoeff.const_smul, fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite,
    fourierCoeff_fourier_eq_ite, smul_eq_mul, smul_eq_mul]
  by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1
  · subst hj0; exact absurd hj1 (by norm_num)
  · subst hj0; simp
  · subst hj1; simp
  · simp [hj0, hj1, show -j ≠ -1 from by omega]

/-- Under the detuned Example 1 Hamiltonian (`h_1 = 2.2`), the unperturbed hidden zero mode
`example1NormalizedVec` is no longer a hidden zero mode: `‖H_det,m v_m‖ ≥ 1 / 20` does not vanish
as `m → ∞` (line 316, Fig. 5 upper panel). -/
theorem example1_detuned_not_hiddenZeroMode :
    ¬IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection example1DetunedSymbol m)
      example1NormalizedVec := by
  rw [isHiddenZeroModeSeq_iff]
  rintro ⟨_, _, hlim⟩
  have hlb : ∀ᶠ m in atTop,
      (1 / 20 : ℝ) ≤ ‖blockFiniteSection example1DetunedSymbol m (example1NormalizedVec m)‖ := by
    rw [eventually_atTop]
    refine ⟨1, fun m hm ↦ ?_⟩
    have hcoord0 : blockFiniteSection example1DetunedSymbol m (example1NormalizedVec m) (0, 0) =
        ((‖example1TruncatedVec m‖⁻¹ * (-(Real.sqrt 3 / 20)) : ℝ) : ℂ) := by
      rw [blockFiniteSection_apply_coord]
      have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
        ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (m + 1))) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ c ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨1, by omega⟩,
          ∑ b : Fin 1,
            blochFourierCoeff example1DetunedSymbol ((c : ℤ) - ((0 : Fin (m + 1)) : ℤ)) 0 b *
              example1NormalizedVec m (c, b) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc1 : c ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hc).1
        have hc0 : c ≠ (0 : Fin (m + 1)) := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcn0 : (c : ℕ) ≠ 0 := fun h ↦ hc0 (Fin.ext h)
        have hcn1 : (c : ℕ) ≠ 1 := fun h ↦ hc1 (Fin.ext h)
        rw [Fin.sum_univ_one, blochFourierCoeff_example1DetunedSymbol]
        simp [hc0, show (c : ℤ) ≠ 1 by omega]
      rw [hrest, add_zero, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [example1NormalizedVec_def, Complex.real_smul, blochFourierCoeff_example1DetunedSymbol]
      ring
    have hnorm0 : (1 / 20 : ℝ) ≤
        ‖blockFiniteSection example1DetunedSymbol m (example1NormalizedVec m) (0, 0)‖ := by
      rw [hcoord0, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        show |-(Real.sqrt 3 / 20)| = Real.sqrt 3 / 20 by
          rw [abs_neg, abs_of_nonneg (by positivity)]]
      have hinv1 : (1 : ℝ) ≤ ‖example1TruncatedVec m‖⁻¹ :=
        (one_le_inv₀ (lt_of_lt_of_le (by positivity) (norm_example1TruncatedVec_ge m))).mpr
          (norm_example1TruncatedVec_le_one m)
      have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      calc
        (1 / 20 : ℝ) ≤ 1 * (Real.sqrt 3 / 20) := by linarith
        _ ≤ ‖example1TruncatedVec m‖⁻¹ * (Real.sqrt 3 / 20) :=
          mul_le_mul_of_nonneg_right hinv1 (by positivity)
    exact hnorm0.trans (PiLp.norm_apply_le _ (0, 0))
  have hge : (1 / 20 : ℝ) ≤ (0 : ℝ) := ge_of_tendsto hlim hlb
  norm_num at hge

end Example1Loschmidt

end Papers.arxiv_2405_09728

end
end

