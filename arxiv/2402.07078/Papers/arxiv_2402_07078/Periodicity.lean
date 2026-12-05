module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07078.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import PaperLib.NumberTheory.Divisor.SquarefreeCore
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Pair Periodicity Characterization and Eigenvalue Support Bounds

This module characterizes pair periodicity on finite simple graphs via the eigenvalue support of
the pair state and derives the quadratic degree bound and support-size bound for eigenvalues in
`(-2, 2)`, corresponding to Section 2 and the support-size bound used in
Section 4 (`[kim, Cor 3.4]`) of Hiranmoy Pal and Sarojini Mohapatra, *Quantum pair state transfer
on isomorphic branches* (`arXiv:2402.07078`), proved under standard Lean axioms.

## Main declarations

- **Spectral support & integrality**: `sum_spectralProj_pairEigenvalueSupport_mulVec`,
  `pairEigenvalueSupport_nonempty`, `isIntegral_int_of_mem_pairEigenvalueSupport`,
  `IsPairPeriodicAt.exp_sub_eq_one`, `IsPairPeriodicAt.ratio_mem_range_ratCast`,
  `mem_pairEigenvalueSupport_of_aeval_minpoly_eq_zero`.
- **Pair periodicity characterization**: `isPairPeriodic_iff_forall_int_or_quadratic`.
- **Degree & support-size corollaries**: `IsPairPeriodic.natDegree_minpoly_le_two`,
  `IsPairPeriodic.card_pairEigenvalueSupport_le_three_of_abs_lt_two`,
  `IsPairPeriodic.card_pairEigenvalueSupport_le_four_of_abs_lt_two`.
- **Concrete non-vacuity witness**: `isPairPeriodic_pathGraph_two`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`:
- `\label{2t_1}` (Theorem 1, lines 141–148): `isPairPeriodic_iff_forall_int_or_quadratic`.
- Line 403 (`[kim, Cor 3.4]`): `IsPairPeriodic.card_pairEigenvalueSupport_le_three_of_abs_lt_two`
  and `IsPairPeriodic.card_pairEigenvalueSupport_le_four_of_abs_lt_two`.

## Formalization notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_07078

/-! ### 1. Spectral Support Decomposition, Integrality, and Periodicity Ratios -/

section SpectralSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Resolution of the pair difference vector `pairDiffVec a b` across `pairEigenvalueSupport`. -/
theorem sum_spectralProj_pairEigenvalueSupport_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    ∑ θ ∈ pairEigenvalueSupport G a b, G.spectralProj θ *ᵥ (pairDiffVec a b : V → ℝ) =
      pairDiffVec a b := by
  calc
    ∑ θ ∈ pairEigenvalueSupport G a b, G.spectralProj θ *ᵥ (pairDiffVec a b : V → ℝ)
        = ∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ *ᵥ (pairDiffVec a b : V → ℝ) := by
          refine Finset.sum_subset (pairEigenvalueSupport_subset_spectrum G a b) fun θ _ hnot ↦ ?_
          exact not_ne_iff.mp ((mem_pairEigenvalueSupport_iff G a b θ).not.mp hnot)
    _ = (∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj θ) *ᵥ
          (pairDiffVec a b : V → ℝ) := by
          rw [G.spectrumMultiset_def, Matrix.sum_mulVec]
    _ = pairDiffVec a b := by rw [G.sum_spectralProj_eq_one, Matrix.one_mulVec]

/-- Any pair of distinct vertices has nonempty pair eigenvalue support. -/
theorem pairEigenvalueSupport_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) : (pairEigenvalueSupport G a b).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_spectralProj_pairEigenvalueSupport_mulVec G a b
  rw [h, Finset.sum_empty] at hsum
  exact pairDiffVec_ne_zero hab hsum.symm

omit [Fintype V] [DecidableEq V] in
private lemma adjMatrix_map {R S : Type*} [Semiring R] [Semiring S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) :
    (G.adjMatrix R).map f = G.adjMatrix S := by
  ext u v; simp [SimpleGraph.adjMatrix_apply, apply_ite f]

/-- Every eigenvalue in `pairEigenvalueSupport G a b` is an algebraic integer over `ℤ`. -/
theorem isIntegral_int_of_mem_pairEigenvalueSupport {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {θ : ℝ} (hθ : θ ∈ pairEigenvalueSupport G a b) : IsIntegral ℤ θ := by
  have hspec : θ ∈ ((G.adjMatrix ℝ).charpoly).roots := by
    have hs := pairEigenvalueSupport_subset_spectrum G a b hθ
    rwa [G.spectrumMultiset_def, Multiset.mem_toFinset] at hs
  have heval : ((G.adjMatrix ℝ).charpoly).eval θ = 0 :=
    (Polynomial.mem_roots (G.adjMatrix ℝ).charpoly_monic.ne_zero).mp hspec
  refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map,
    ← Matrix.charpoly_map (G.adjMatrix ℤ) (algebraMap ℤ ℝ), adjMatrix_map, heval]

/-- Pair periodicity at time `τ` implies `exp (i τ (θ₁ - θ₂)) = 1` on `pairEigenvalueSupport`. -/
theorem IsPairPeriodicAt.exp_sub_eq_one {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {τ : ℝ} (h : IsPairPeriodicAt G a b τ) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ pairEigenvalueSupport G a b) (h₂ : θ₂ ∈ pairEigenvalueSupport G a b) :
    Complex.exp (Complex.I * (τ : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 := by
  obtain ⟨_, _, γ, hmul⟩ := (isPairPeriodicAt_def G a b τ).mp h
  have hexp (θ : ℝ) (hθ : θ ∈ pairEigenvalueSupport G a b) :
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = γ := by
    have hproj := congrArg ((G.spectralProj θ).map Complex.ofRealHom *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, G.spectralProj_map_mul_quantumWalk, Matrix.smul_mulVec,
      Matrix.mulVec_smul, map_ofRealHom_mulVec_pairDiffVec] at hproj
    have hne : G.spectralProj θ *ᵥ (pairDiffVec a b : V → ℝ) ≠ 0 :=
      (mem_pairEigenvalueSupport_iff G a b θ).mp hθ
    obtain ⟨w, hw⟩ : ∃ w : V, (G.spectralProj θ *ᵥ (pairDiffVec a b : V → ℝ)) w ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hcoord := congrFun hproj w
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hw) hcoord
  have hγ_ne : γ ≠ 0 := by rw [← hexp θ₂ h₂]; exact Complex.exp_ne_zero _
  rw [show Complex.I * (τ : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ) =
      Complex.I * (τ : ℂ) * (θ₁ : ℂ) - Complex.I * (τ : ℂ) * (θ₂ : ℂ) by push_cast; ring,
    Complex.exp_sub, hexp θ₁ h₁, hexp θ₂ h₂, div_self hγ_ne]

/-- **Ratio condition for pair periodicity**: if `(a, b)` is pair periodic at time `τ`, then for
all `θ₁, θ₂, θ₃, θ₄ ∈ pairEigenvalueSupport G a b` with `θ₃ ≠ θ₄`, `(θ₁ - θ₂) / (θ₃ - θ₄)`
is rational. -/
theorem IsPairPeriodicAt.ratio_mem_range_ratCast {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {τ : ℝ} (h : IsPairPeriodicAt G a b τ) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h₁ : θ₁ ∈ pairEigenvalueSupport G a b) (h₂ : θ₂ ∈ pairEigenvalueSupport G a b)
    (h₃ : θ₃ ∈ pairEigenvalueSupport G a b) (h₄ : θ₄ ∈ pairEigenvalueSupport G a b)
    (hne : θ₃ ≠ θ₄) :
    (θ₁ - θ₂) / (θ₃ - θ₄) ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hτ : τ ≠ 0 := ((isPairPeriodicAt_def G a b τ).mp h).2.1
  have hreal {x y : ℝ} (hx : x ∈ pairEigenvalueSupport G a b)
      (hy : y ∈ pairEigenvalueSupport G a b) :
      ∃ k : ℤ, τ * (x - y) = (k : ℝ) * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (h.exp_sub_eq_one hx hy)
    exact ⟨k, by
      simpa [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.im hk⟩
  obtain ⟨n, hreal_n⟩ := hreal h₁ h₂
  obtain ⟨m, hreal_m⟩ := hreal h₃ h₄
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := fun hm0 ↦ sub_ne_zero.mpr hne
    ((mul_eq_zero.mp (by rw [hreal_m, hm0, zero_mul] : τ * (θ₃ - θ₄) = 0)).resolve_left hτ)
  refine ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [← mul_div_mul_right _ _ hpi_ne, ← hreal_n, ← hreal_m, mul_div_mul_left _ _ hτ]

end SpectralSupport

/-! ### 2. Rational Annihilator Polynomial, Conjugate Closure, and Vieta Moments -/

section AnnihilatorPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma aeval_adjMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) (P : R[X]) :
    Polynomial.aeval (G.adjMatrix S) (P.map f) =
      (Polynomial.aeval (G.adjMatrix R) P).map f := by
  have hring : f.mapMatrix.comp (algebraMap R (Matrix V V R)) =
      (algebraMap S (Matrix V V S)).comp f := by
    ext r i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite f]
  have hhom := Polynomial.hom_eval₂ P (algebraMap R (Matrix V V R)) f.mapMatrix (G.adjMatrix R)
  change (Polynomial.aeval (G.adjMatrix R) P).map f = _ at hhom
  rw [hhom, hring, ← Polynomial.eval₂_map, ← adjMatrix_map G f]
  rfl

private lemma map_mulVec_pairDiffVec {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (M : Matrix V V R) (a b : V) (v : V) :
    (M.map f *ᵥ (pairDiffVec a b : V → S)) v =
      f ((M *ᵥ (pairDiffVec a b : V → R)) v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, pairDiffVec_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_sub, apply_ite f, map_one, map_zero]

private lemma mulVec_aeval_adjMatrix_rat_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (P : ℚ[X]) :
    Polynomial.aeval (G.adjMatrix ℚ) P *ᵥ (pairDiffVec a b : V → ℚ) = 0 ↔
      ∀ θ ∈ pairEigenvalueSupport G a b, Polynomial.aeval θ P = 0 := by
  let ι := algebraMap ℚ ℝ
  let uR : V → ℝ := pairDiffVec a b
  have heq_real :
      Polynomial.aeval (G.adjMatrix ℚ) P *ᵥ (pairDiffVec a b : V → ℚ) = 0 ↔
        Polynomial.aeval (G.adjMatrix ℝ) (P.map ι) *ᵥ uR = 0 := by
    rw [aeval_adjMatrix_map G ι P]
    simp only [funext_iff, Pi.zero_apply]
    refine forall_congr' fun v ↦ ?_
    dsimp [uR]
    rw [map_mulVec_pairDiffVec]
    simp [ι]
  have hspec :
      Polynomial.aeval (G.adjMatrix ℝ) (P.map ι) *ᵥ uR =
        ∑ θ ∈ pairEigenvalueSupport G a b,
          Polynomial.aeval θ P • (G.spectralProj θ *ᵥ uR) := by
    rw [G.aeval_eq_sum_eval_smul_spectralProj (P.map ι), Matrix.sum_mulVec]
    simp_rw [ι, Matrix.smul_mulVec, Polynomial.eval_map_algebraMap, ← G.spectrumMultiset_def]
    symm
    refine Finset.sum_subset (pairEigenvalueSupport_subset_spectrum G a b) fun θ _ hnot ↦ ?_
    have h0 : G.spectralProj θ *ᵥ uR = 0 :=
      not_ne_iff.mp ((mem_pairEigenvalueSupport_iff G a b θ).not.mp hnot)
    rw [h0, smul_zero]
  rw [heq_real, hspec]
  refine ⟨fun hsum θ hθ ↦ ?_,
    fun hzero ↦ Finset.sum_eq_zero fun θ hθ ↦ by rw [hzero θ hθ, zero_smul]⟩
  have hproj := congrArg (G.spectralProj θ *ᵥ ·) hsum
  rw [Matrix.mulVec_sum, Matrix.mulVec_zero, Finset.sum_eq_single θ] at hproj
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, G.spectralProj_mul_self] at hproj
    have hne : G.spectralProj θ *ᵥ uR ≠ 0 := (mem_pairEigenvalueSupport_iff G a b θ).mp hθ
    exact (smul_eq_zero.mp hproj).resolve_right hne
  · intro η _ hne
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, G.spectralProj_mul_spectralProj_of_ne hne.symm,
      Matrix.zero_mulVec, smul_zero]
  · intro hnot; exact absurd hθ hnot

private lemma exists_monic_annihilator_rat (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    ∃ M : ℚ[X], M.Monic ∧
      M.map (algebraMap ℚ ℝ) =
        ∏ θ ∈ pairEigenvalueSupport G a b, (Polynomial.X - Polynomial.C θ) ∧
      ∀ θ ∈ pairEigenvalueSupport G a b, minpoly ℚ θ ∣ M := by
  classical
  let ι := algebraMap ℚ ℝ
  let S := pairEigenvalueSupport G a b
  let uQ : V → ℚ := pairDiffVec a b
  let uR : V → ℝ := pairDiffVec a b
  let I : Ideal ℚ[X] :=
    { carrier := {P : ℚ[X] | Polynomial.aeval (G.adjMatrix ℚ) P *ᵥ uQ = 0}
      zero_mem' := by simp
      add_mem' := fun {P Q} hP hQ ↦ by
        change Polynomial.aeval (G.adjMatrix ℚ) (P + Q) *ᵥ uQ = 0
        rw [map_add, Matrix.add_mulVec, hP, hQ, add_zero]
      smul_mem' := fun c {P} hP ↦ by
        change Polynomial.aeval (G.adjMatrix ℚ) (c • P) *ᵥ uQ = 0
        rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_zero] }
  have hchar : (G.adjMatrix ℚ).charpoly ∈ I := by
    change Polynomial.aeval (G.adjMatrix ℚ) (G.adjMatrix ℚ).charpoly *ᵥ uQ = 0
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec]
  let g : ℚ[X] := Submodule.IsPrincipal.generator I
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hmem : (G.adjMatrix ℚ).charpoly ∈ Ideal.span ({g} : Set ℚ[X]) := by
      rwa [Ideal.span_singleton_generator]
    rw [hg0, Set.singleton_zero, Ideal.span_zero, Ideal.mem_bot] at hmem
    exact (G.adjMatrix ℚ).charpoly_monic.ne_zero hmem
  let M : ℚ[X] := g * Polynomial.C g.leadingCoeff⁻¹
  have hM_monic : M.Monic := Polynomial.monic_mul_leadingCoeff_inv hg_ne
  have hM_ne : M ≠ 0 := hM_monic.ne_zero
  have hspan : Ideal.span ({M} : Set ℚ[X]) = I := by
    have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr
        (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)))
    rw [show M = g * Polynomial.C g.leadingCoeff⁻¹ from rfl, Ideal.span_singleton_mul_right_unit hu,
      Ideal.span_singleton_generator]
  have hM_mem : M ∈ I := hspan ▸ Ideal.subset_span (Set.mem_singleton M)
  have hM_roots : ∀ θ ∈ S, Polynomial.aeval θ M = 0 :=
    (mulVec_aeval_adjMatrix_rat_eq_zero_iff G a b M).mp hM_mem
  have hdvd_minpoly : ∀ θ ∈ S, minpoly ℚ θ ∣ M :=
    fun θ hθ ↦ minpoly.dvd ℚ θ (hM_roots θ hθ)
  let Q : ℝ[X] := ∏ θ ∈ S, (Polynomial.X - Polynomial.C θ)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hM_map_ne : M.map ι ≠ 0 := (hM_monic.map ι).ne_zero
  have hQ_dvd : Q ∣ M.map ι := by
    have hle : S.val ≤ (M.map ι).roots := by
      refine (Multiset.le_iff_subset S.nodup).mpr fun θ hθ ↦ ?_
      rw [Polynomial.mem_roots hM_map_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact hM_roots θ (Finset.mem_def.mpr hθ)
    rw [show Q = (S.val.map fun θ ↦ Polynomial.X - Polynomial.C θ).prod from
      (Finset.prod_map_val S _).symm]
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hM_map_ne S.val).mpr hle
  let d : ℕ := M.natDegree
  let w : Fin d → (V → ℚ) := fun k ↦ (G.adjMatrix ℚ ^ (k : ℕ)) *ᵥ uQ
  have hw_li : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P : ℚ[X] := ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
    have hP_mem : P ∈ I := by
      change Polynomial.aeval (G.adjMatrix ℚ) P *ᵥ uQ = 0
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Matrix.sum_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul]
      simpa only [Matrix.one_mul, Matrix.smul_mulVec, w] using hc
    have hM_dvd_P : M ∣ P := by
      rwa [← Ideal.mem_span_singleton, hspan]
    have hP_deg : P.degree < (d : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k _ ↦ ?_
      calc (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).degree
          ≤ (Polynomial.C (c k)).degree + (Polynomial.X ^ (k : ℕ)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (k : ℕ) := add_le_add Polynomial.degree_C_le
            (by rw [Polynomial.degree_X_pow])
        _ < (d : WithBot ℕ) := by simp
    have hM_deg : M.degree = (d : WithBot ℕ) := Polynomial.degree_eq_natDegree hM_ne
    have hP_zero : P = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hM_dvd_P (hM_deg ▸ hP_deg)
    intro k
    have hcoeff := congrArg (Polynomial.lcoeff ℚ (k : ℕ)) hP_zero
    rw [map_sum, map_zero] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] at hcoeff
    simpa using hcoeff
  let T : (Fin d → ℚ) →ₗ[ℚ] (V → ℚ) := Fintype.linearCombination ℚ w
  have hT_inj : Function.Injective T := LinearIndependent.fintypeLinearCombination_injective hw_li
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hT_inj)
  let v : Fin d → (V → ℝ) := fun k ↦ (G.adjMatrix ℝ ^ (k : ℕ)) *ᵥ uR
  have hv_cast (k : Fin d) (x : V) : v k x = ((w k x : ℚ) : ℝ) := by
    have hpow : (G.adjMatrix ℝ) ^ (k : ℕ) = ((G.adjMatrix ℚ) ^ (k : ℕ)).map ι := by
      rw [← adjMatrix_map G ι, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
    change ((G.adjMatrix ℝ ^ (k : ℕ)) *ᵥ uR) x = ι (w k x)
    rw [hpow, map_mulVec_pairDiffVec]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    let b : Fin d → V → ℚ := fun i x ↦ L (Pi.single x (1 : ℚ)) i
    have hLw (j i : Fin d) : ∑ x : V, b i x * w j x = if j = i then 1 else 0 := by
      have hdecomp : w j = ∑ x : V, w j x • (Pi.single x (1 : ℚ) : V → ℚ) := by
        ext y; simp [Finset.sum_apply, Pi.single_apply]
      have hL_eval : L (w j) i = if j = i then 1 else 0 := by
        have h1 := congrArg (fun f : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) ↦ f (Pi.single j 1) i) hL
        have hT_single : T (Pi.single j 1) = w j := by simp [T, Fintype.linearCombination_apply]
        rw [LinearMap.comp_apply, LinearMap.id_apply, hT_single] at h1
        by_cases hji : j = i
        · subst hji; simpa [Pi.single_apply] using h1
        · simpa [Pi.single_apply, hji, Ne.symm hji] using h1
      calc ∑ x : V, b i x * w j x
          = ∑ x : V, w j x * L (Pi.single x 1) i := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
        _ = L (∑ x : V, w j x • (Pi.single x (1 : ℚ) : V → ℚ)) i := by
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = L (w j) i := by rw [← hdecomp]
        _ = if j = i then 1 else 0 := hL_eval
    have hsum_zero : ∑ x : V, (b k x : ℝ) * (∑ j : Fin d, c j • v j) x = 0 := by
      rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum_zero
    rw [Finset.sum_comm] at hsum_zero
    have hterm (j : Fin d) :
        ∑ x : V, (b k x : ℝ) * (c j * v j x) = c j * (if j = k then 1 else 0) := by
      calc ∑ x : V, (b k x : ℝ) * (c j * v j x)
          = c j * ∑ x : V, (b k x : ℝ) * (w j x : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hv_cast]; ring
        _ = c j * ((∑ x : V, b k x * w j x : ℚ) : ℝ) := by push_cast; rfl
        _ = c j * (if j = k then 1 else 0) := by rw [hLw]; split_ifs <;> simp
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hsum_zero
    exact hsum_zero
  let W : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (Set.range fun θ : S ↦ G.spectralProj θ.1 *ᵥ uR)
  have hv_mem : Set.range v ⊆ (W : Set (V → ℝ)) := by
    rintro _ ⟨k, rfl⟩
    change (G.adjMatrix ℝ ^ (k : ℕ)) *ᵥ uR ∈ W
    rw [← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow (k : ℕ), Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec]
    have hsub :
        ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, θ ^ (k : ℕ) • (G.spectralProj θ *ᵥ uR) =
          ∑ θ ∈ S, θ ^ (k : ℕ) • (G.spectralProj θ *ᵥ uR) := by
      symm; refine Finset.sum_subset ?_ fun θ _ hnot ↦ ?_
      · rw [← G.spectrumMultiset_def]; exact pairEigenvalueSupport_subset_spectrum G a b
      · have h0 : G.spectralProj θ *ᵥ uR = 0 :=
          not_ne_iff.mp ((mem_pairEigenvalueSupport_iff G a b θ).not.mp hnot)
        rw [h0, smul_zero]
    rw [hsub]
    refine Submodule.sum_mem W fun θ hθ ↦ Submodule.smul_mem W _ ?_
    exact Submodule.subset_span ⟨⟨θ, hθ⟩, rfl⟩
  have hd_le : d ≤ S.card := by
    have h1 : d = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Module.finrank ℝ W :=
      Submodule.finrank_mono (Submodule.span_le.mpr hv_mem)
    have h3 : Module.finrank ℝ W ≤ Fintype.card S :=
      finrank_range_le_card (fun θ : S ↦ G.spectralProj θ.1 *ᵥ uR)
    simpa [Fintype.card_coe] using (h1.trans_le h2).trans h3
  have hQ_eq : M.map ι = Q := by
    obtain ⟨R, hR⟩ := hQ_dvd
    have hQR_monic : (Q * R).Monic := by rw [← hR]; exact hM_monic.map ι
    have hRM : R.Monic := hQ_monic.of_mul_monic_left hQR_monic
    have hdeg_add : (M.map ι).natDegree = Q.natDegree + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul hQ_monic.ne_zero hRM.ne_zero]
    have hdeg_M : (M.map ι).natDegree = d := hM_monic.natDegree_map ι
    have hdeg_Q : Q.natDegree = S.card := by
      rw [Polynomial.natDegree_prod _ _ (fun θ _ ↦ Polynomial.X_sub_C_ne_zero θ)]
      simp
    have hR0 : R.natDegree = 0 := by omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hRM hR0, mul_one] at hR
    exact hR
  exact ⟨M, hM_monic, hQ_eq, hdvd_minpoly⟩

/-- Every real root of the rational minimal polynomial of an eigenvalue in
`pairEigenvalueSupport G a b` also belongs to `pairEigenvalueSupport G a b`. -/
theorem mem_pairEigenvalueSupport_of_aeval_minpoly_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {θ θ' : ℝ} (hθ : θ ∈ pairEigenvalueSupport G a b)
    (hroot : Polynomial.aeval θ' (minpoly ℚ θ) = 0) :
    θ' ∈ pairEigenvalueSupport G a b := by
  obtain ⟨M, _, hM_map, hdvd⟩ := exists_monic_annihilator_rat G a b
  have hM_root : Polynomial.aeval θ' M = 0 :=
    Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (hdvd θ hθ) hroot
  have hQ_root :
      (∏ η ∈ pairEigenvalueSupport G a b, (Polynomial.X - Polynomial.C η)).eval θ' = 0 := by
    rw [← hM_map, Polynomial.eval_map_algebraMap, hM_root]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hQ_root
  obtain ⟨η, hη, hzero⟩ := hQ_root
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
  rwa [hzero]

private lemma prod_X_sub_C_coeff_sub_one {R : Type*} [CommRing R] [IsDomain R] (S : Finset R)
    (hS : 1 ≤ S.card) :
    (∏ θ ∈ S, (Polynomial.X - Polynomial.C θ)).coeff (S.card - 1) = -∑ θ ∈ S, θ := by
  classical
  induction S using Finset.induction with
  | empty => simp at hS
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
      Finset.sum_insert ha]
    rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
    · obtain rfl := Finset.card_eq_zero.mp hT0; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hTpos.ne'
      have hmon : (∏ θ ∈ T, (Polynomial.X - Polynomial.C θ)).Monic :=
        Polynomial.monic_prod_X_sub_C _ _
      have hdeg : (∏ θ ∈ T, (Polynomial.X - Polynomial.C θ)).natDegree = T.card := by
        rw [Polynomial.natDegree_prod _ _ (fun θ _ ↦ Polynomial.X_sub_C_ne_zero θ)]
        simp
      have hlead : (∏ θ ∈ T, (Polynomial.X - Polynomial.C θ)).coeff T.card = 1 :=
        hdeg ▸ hmon.leadingCoeff
      have hih := ih hTpos
      rw [hm] at hlead hih ⊢
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hlead]
      simp only [Nat.succ_sub_one] at hih
      rw [hih]
      ring

private lemma two_mul_prod_X_sub_C_coeff_sub_two {R : Type*} [CommRing R] [IsDomain R]
    (S : Finset R) (hS : 2 ≤ S.card) :
    2 * (∏ θ ∈ S, (Polynomial.X - Polynomial.C θ)).coeff (S.card - 2) =
      (∑ θ ∈ S, θ) ^ 2 - ∑ θ ∈ S, θ ^ 2 := by
  classical
  induction S using Finset.induction with
  | empty => simp at hS
  | insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hS
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
      Finset.sum_insert ha]
    have hT1 : 1 ≤ T.card := by omega
    rw [show T.card + 1 - 2 = T.card - 1 by omega]
    rcases eq_or_lt_of_le hT1 with hTeq1 | hTgt1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hTeq1.symm
      simp only [Finset.prod_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
      ring
    · have hsub : (T.card - 1) = (T.card - 2) + 1 := by omega
      rw [sub_mul, Polynomial.coeff_sub, hsub, Polynomial.coeff_X_mul, ← hsub,
        Polynomial.coeff_C_mul, prod_X_sub_C_coeff_sub_one T hT1]
      have h2 := ih hTgt1
      linear_combination h2

private lemma sum_and_sum_sq_mem_range_ratCast (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (hcard : 1 ≤ (pairEigenvalueSupport G a b).card) :
    (∑ θ ∈ pairEigenvalueSupport G a b, θ) ∈ Set.range ((↑) : ℚ → ℝ) ∧
      (∑ θ ∈ pairEigenvalueSupport G a b, θ ^ 2) ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨M, _, hM_map, _⟩ := exists_monic_annihilator_rat G a b
  let S := pairEigenvalueSupport G a b
  have hs1 : ∑ θ ∈ S, θ = ((-M.coeff (S.card - 1) : ℚ) : ℝ) := by
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (S.card - 1)) hM_map
    rw [Polynomial.coeff_map, prod_X_sub_C_coeff_sub_one S hcard] at hcoeff
    change (M.coeff (S.card - 1) : ℝ) = -∑ θ ∈ S, θ at hcoeff
    push_cast; linarith
  refine ⟨⟨-M.coeff (S.card - 1), hs1.symm⟩, ?_⟩
  rcases eq_or_lt_of_le hcard with h1 | hgt1
  · obtain ⟨θ₀, hθ₀⟩ := Finset.card_eq_one.mp h1.symm
    have hsum1 : ∑ θ ∈ S, θ = θ₀ := by simp [S, hθ₀]
    have hsum2 : ∑ θ ∈ S, θ ^ 2 = θ₀ ^ 2 := by simp [S, hθ₀]
    refine ⟨(-M.coeff (S.card - 1)) ^ 2, ?_⟩
    push_cast; rw [hsum2, ← hsum1, hs1]; push_cast; rfl
  · have hs2_coeff := congrArg (fun p : ℝ[X] ↦ p.coeff (S.card - 2)) hM_map
    rw [Polynomial.coeff_map] at hs2_coeff
    change (M.coeff (S.card - 2) : ℝ) = _ at hs2_coeff
    have hvieta := two_mul_prod_X_sub_C_coeff_sub_two S hgt1
    rw [← hs2_coeff] at hvieta
    have hs1' : -((M.coeff (S.card - 1) : ℚ) : ℝ) = ∑ θ ∈ S, θ := by simpa using hs1.symm
    refine ⟨(-M.coeff (S.card - 1)) ^ 2 - 2 * M.coeff (S.card - 2), ?_⟩
    push_cast; rw [hs1']; linarith

end AnnihilatorPolynomial

/-! ### 3. Algebraic Integer Helpers and Pair Periodicity Characterization -/

section PeriodicityCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma int_of_isIntegral_int_of_eq_ratCast {θ : ℝ} (hint : IsIntegral ℤ θ) {q : ℚ}
    (hq : θ = (q : ℝ)) : ∃ m : ℤ, θ = (m : ℝ) := by
  have : IsIntegrallyClosed ℤ :=
    (Polynomial.isIntegrallyClosed_iff' (R := ℤ) (K := ℚ)).mpr fun p hp ↦
      Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive
  have hint_q : IsIntegral ℤ q := by
    refine ⟨minpoly ℤ θ, minpoly.monic hint, ?_⟩
    have haev : Polynomial.eval₂ (algebraMap ℤ ℝ) (q : ℝ) (minpoly ℤ θ) = 0 := by
      rw [← hq]; exact minpoly.aeval ℤ θ
    apply (algebraMap ℚ ℝ).injective
    have hhom := Polynomial.hom_eval₂ (minpoly ℤ θ) (algebraMap ℤ ℚ) (algebraMap ℚ ℝ) q
    have hcomp : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ :=
      IsScalarTower.algebraMap_eq ℤ ℚ ℝ
    rw [hcomp] at hhom
    rw [map_zero, hhom]
    simpa using haev
  obtain ⟨m, hm⟩ := (isIntegrallyClosed_iff (R := ℤ) (K := ℚ)).mp inferInstance hint_q
  exact ⟨m, by rw [hq, ← hm]; rfl⟩

private lemma irrational_sqrt_of_one_lt_of_squarefree {Δ : ℕ} (hΔ : 1 < Δ) (hsq : Squarefree Δ) :
    Irrational (Real.sqrt (Δ : ℝ)) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨k, rfl⟩
  have hk : k * k ∣ k * k := dvd_rfl
  have hunit := hsq k hk
  rw [Nat.isUnit_iff] at hunit
  subst hunit; omega

private lemma quadratic_minpoly_int_relations {θ : ℝ} (hint : IsIntegral ℤ θ) {Δ : ℕ}
    (hΔ : 1 < Δ) (hsq : Squarefree Δ) {μ w : ℚ} (hw : w ≠ 0)
    (hθ : θ = (μ : ℝ) + (w : ℝ) * Real.sqrt (Δ : ℝ)) :
    minpoly ℚ θ = (Polynomial.X - Polynomial.C μ) ^ 2 - Polynomial.C (w ^ 2 * (Δ : ℚ)) ∧
      ∃ c d : ℤ, (c : ℚ) = 2 * μ ∧ (d : ℚ) = 2 * w ∧ 4 ∣ c ^ 2 - d ^ 2 * (Δ : ℤ) := by
  have : IsIntegrallyClosed ℤ :=
    (Polynomial.isIntegrallyClosed_iff' (R := ℤ) (K := ℚ)).mpr fun p hp ↦
      Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive
  let P : ℚ[X] := (Polynomial.X - Polynomial.C μ) ^ 2 - Polynomial.C (w ^ 2 * (Δ : ℚ))
  have hXμ_mon : (Polynomial.X - Polynomial.C μ).Monic := Polynomial.monic_X_sub_C μ
  have hsq_mon : ((Polynomial.X - Polynomial.C μ) ^ 2).Monic := hXμ_mon.pow 2
  have hsq_deg : ((Polynomial.X - Polynomial.C μ) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hC_deg :
      (Polynomial.C (w ^ 2 * (Δ : ℚ))).natDegree <
        ((Polynomial.X - Polynomial.C μ) ^ 2).natDegree := by
    rw [hsq_deg, Polynomial.natDegree_C]; norm_num
  have hC_deg' :
      (Polynomial.C (w ^ 2 * (Δ : ℚ))).degree < ((Polynomial.X - Polynomial.C μ) ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hsq_mon.ne_zero, hsq_deg]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have hP_mon : P.Monic := hsq_mon.sub_of_left hC_deg'
  have hP_deg : P.natDegree = 2 := by
    dsimp [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hC_deg, hsq_deg]
  have hP_aeval : Polynomial.aeval θ P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hθ]
    have hmul : (((μ : ℚ) : ℝ) + (w : ℝ) * Real.sqrt (Δ : ℝ) - ((μ : ℚ) : ℝ)) ^ 2 =
        (w : ℝ) ^ 2 * (Δ : ℝ) := by
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using sub_eq_zero.mpr hmul
  have hirr_sqrt := irrational_sqrt_of_one_lt_of_squarefree hΔ hsq
  have hP_no_root : ∀ x : ℚ, ¬ P.IsRoot x := fun x hx ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, sub_eq_zero] at hx
    have hreal : ((x : ℝ) - (μ : ℝ)) ^ 2 = ((w : ℝ) * Real.sqrt (Δ : ℝ)) ^ 2 := by
      have hx' := congrArg ((↑) : ℚ → ℝ) hx
      push_cast at hx'
      rw [hx', mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
    have hw_r : (w : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hreal with hpos | hneg
    · refine hirr_sqrt ⟨(x - μ) / w, ?_⟩
      push_cast; rw [div_eq_iff hw_r]; linarith
    · refine hirr_sqrt ⟨-(x - μ) / w, ?_⟩
      push_cast; rw [div_eq_iff hw_r]; linarith
  have hP_irr : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hP_deg]) hP_no_root
  have hmin : minpoly ℚ θ = P := (minpoly.eq_of_irreducible_of_monic hP_irr hP_aeval hP_mon).symm
  have htower : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hP_expand : P = Polynomial.X ^ 2 - Polynomial.C (2 * μ) * Polynomial.X +
      Polynomial.C (μ ^ 2 - w ^ 2 * (Δ : ℚ)) := by
    dsimp [P]
    simp only [map_sub, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  have hcoeff1 : ((minpoly ℤ θ).coeff 1 : ℚ) = -(2 * μ) := by
    have h := congrArg (fun p : ℚ[X] ↦ p.coeff 1) (hmin.symm.trans htower)
    rw [hP_expand, Polynomial.coeff_map, eq_intCast] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    linarith
  have hcoeff0 : ((minpoly ℤ θ).coeff 0 : ℚ) = μ ^ 2 - w ^ 2 * (Δ : ℚ) := by
    have h := congrArg (fun p : ℚ[X] ↦ p.coeff 0) (hmin.symm.trans htower)
    rw [hP_expand, Polynomial.coeff_map, eq_intCast] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    linarith
  let c : ℤ := -(minpoly ℤ θ).coeff 1
  have hc : (c : ℚ) = 2 * μ := by
    dsimp [c]; linarith
  let k : ℤ := c ^ 2 - 4 * (minpoly ℤ θ).coeff 0
  have hk : (2 * w) ^ 2 * (Δ : ℚ) = (k : ℚ) := by
    dsimp [k]; push_cast; rw [hc, hcoeff0]; ring
  let r : ℚ := 2 * w
  have hr_eq : (r.num : ℤ) ^ 2 * (Δ : ℤ) = k * (r.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc (r.num : ℚ) ^ 2 * (Δ : ℚ)
        = (r * (r.den : ℚ)) ^ 2 * (Δ : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (r ^ 2 * (Δ : ℚ)) * (r.den : ℚ) ^ 2 := by ring
      _ = (k : ℚ) * (r.den : ℚ) ^ 2 := by rw [hk]
  have hden_dvd_nat : r.den ^ 2 ∣ r.num.natAbs ^ 2 * Δ := by
    have hdvd_int : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * (Δ : ℤ) := ⟨k, by linarith⟩
    have hdvd_abs := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hdvd_abs
  have hden_dvd_Δ : r.den ^ 2 ∣ Δ :=
    (r.reduced.symm.pow 2 2).dvd_of_dvd_mul_left hden_dvd_nat
  have hden_one : r.den = 1 :=
    Nat.isUnit_iff.mp (hsq r.den (by simpa [sq] using hden_dvd_Δ))
  have hr_int : r = (r.num : ℚ) := by
    rw [← Rat.num_div_den r, hden_one]; simp
  refine ⟨hmin, c, r.num, hc, hr_int.symm, ?_⟩
  refine ⟨(minpoly ℤ θ).coeff 0, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast; rw [hc, ← hr_int, hcoeff0]; change (2 * μ) ^ 2 - (2 * w) ^ 2 * (Δ : ℚ) = _; ring

/-- **Theorem 1**: For distinct vertices `a ≠ b` in a finite simple graph `G`,
the pair `(a, b)` is periodic if and only if either all eigenvalues in `pairEigenvalueSupport G a b`
are integers, or there exist a square-free integer `Δ > 1` and an integer `c` such that every
eigenvalue in `pairEigenvalueSupport G a b` has the form `(c + d * √Δ) / 2` for some `d : ℤ`. -/
theorem isPairPeriodic_iff_forall_int_or_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) :
    IsPairPeriodic G a b ↔
      (∀ θ ∈ pairEigenvalueSupport G a b, ∃ m : ℤ, θ = (m : ℝ)) ∨
      (∃ Δ : ℕ, 1 < Δ ∧ Squarefree Δ ∧ ∃ c : ℤ,
        ∀ θ ∈ pairEigenvalueSupport G a b,
          ∃ d : ℤ, θ = ((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2) := by
  constructor
  · intro hper
    obtain ⟨τ, hτ⟩ := (isPairPeriodic_def G a b).mp hper
    let S := pairEigenvalueSupport G a b
    have hS_ne : S.Nonempty := pairEigenvalueSupport_nonempty G hab
    have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
    obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := sum_and_sum_sq_mem_range_ratCast G a b hcard_pos
    rcases eq_or_lt_of_le hcard_pos with hcard1 | hcard2
    · obtain ⟨θ₀, hθ₀⟩ := Finset.card_eq_one.mp hcard1.symm
      have hθ₀_rat : θ₀ = (s₁ : ℝ) := by
        simpa [S, hθ₀] using hs₁.symm
      obtain ⟨m₀, hm₀⟩ := int_of_isIntegral_int_of_eq_ratCast
        (isIntegral_int_of_mem_pairEigenvalueSupport (by simp [S, hθ₀] : θ₀ ∈ S)) hθ₀_rat
      left
      intro θ hθ
      rw [show θ = θ₀ by simpa [S, hθ₀] using hθ]
      exact ⟨m₀, hm₀⟩
    · obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hne⟩ := Finset.one_lt_card.mp hcard2
      let β : ℝ := θ₂ - θ₁
      have hβ_ne : β ≠ 0 := sub_ne_zero.mpr hne.symm
      have hratio (θ : ℝ) (hθ : θ ∈ S) : ∃ t : ℚ, θ - θ₁ = (t : ℝ) * β := by
        obtain ⟨t, ht⟩ := hτ.ratio_mem_range_ratCast hθ hθ₁ hθ₂ hθ₁ hne.symm
        exact ⟨t, by dsimp [β]; rw [ht, div_mul_cancel₀ _ hβ_ne]⟩
      choose t ht using fun θ : S ↦ hratio θ.1 θ.2
      let μ : ℚ := s₁ / (S.card : ℚ)
      have hcard_ne : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let t_avg : ℚ := (∑ θ : S, t θ) / (S.card : ℚ)
      let r : S → ℚ := fun θ ↦ t θ - t_avg
      have hμ_diff : (μ : ℝ) - θ₁ = (t_avg : ℝ) * β := by
        have hsum_t : ∑ θ : S, (θ.1 - θ₁) = (∑ θ : S, (t θ : ℝ)) * β := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun θ _ ↦ ht θ
        have hsum_s : ∑ θ : S, θ.1 = (s₁ : ℝ) := by
          simpa [S] using (Finset.sum_coe_sort S id).trans hs₁.symm
        have hsum_eq : ∑ θ : S, (θ.1 - θ₁) = (s₁ : ℝ) - (S.card : ℝ) * θ₁ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul, hsum_s]
        have hcard_r : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hμ_cast : (μ : ℝ) = (s₁ : ℝ) / (S.card : ℝ) := by simp [μ]
        have ht_avg_cast : (t_avg : ℝ) = (∑ θ : S, (t θ : ℝ)) / (S.card : ℝ) := by simp [t_avg]
        apply mul_right_cancel₀ hcard_r
        rw [hμ_cast, ht_avg_cast, sub_mul, div_mul_cancel₀ _ hcard_r, mul_right_comm,
          div_mul_cancel₀ _ hcard_r]
        linarith [hsum_eq, hsum_t]
      have hr_rel (θ : S) : θ.1 - (μ : ℝ) = (r θ : ℝ) * β := by
        dsimp [r]; push_cast
        calc θ.1 - (μ : ℝ) = (θ.1 - θ₁) - ((μ : ℝ) - θ₁) := by ring
          _ = (t θ : ℝ) * β - (t_avg : ℝ) * β := by rw [ht θ, hμ_diff]
          _ = ((t θ : ℝ) - (t_avg : ℝ)) * β := by ring
      let θ₁' : S := ⟨θ₁, hθ₁⟩
      let θ₂' : S := ⟨θ₂, hθ₂⟩
      have hr_diff_one : r θ₂' - r θ₁' = 1 := by
        apply Rat.cast_injective (α := ℝ)
        apply mul_right_cancel₀ hβ_ne
        push_cast
        calc ((r θ₂' : ℝ) - (r θ₁' : ℝ)) * β = (θ₂ - (μ : ℝ)) - (θ₁ - (μ : ℝ)) := by
              rw [sub_mul, ← hr_rel θ₂', ← hr_rel θ₁']
          _ = 1 * β := by dsimp [β]; ring
      let sum_r2 : ℚ := ∑ θ : S, r θ ^ 2
      have hsum_r2_pos : 0 < sum_r2 := by
        have hne_or : r θ₁' ≠ 0 ∨ r θ₂' ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rw [hboth.1, hboth.2, sub_zero] at hr_diff_one
          exact one_ne_zero hr_diff_one.symm
        have hpair_pos : 0 < r θ₁' ^ 2 + r θ₂' ^ 2 := by
          rcases hne_or with h1 | h2
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
        have hle : r θ₁' ^ 2 + r θ₂' ^ 2 ≤ sum_r2 := by
          have hsub : ({θ₁', θ₂'} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
          have hne_sub : θ₁' ≠ θ₂' := fun heq ↦ hne (congrArg Subtype.val heq)
          have hle' : ∑ θ ∈ ({θ₁', θ₂'} : Finset S), r θ ^ 2 ≤ sum_r2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
          rwa [Finset.sum_pair hne_sub] at hle'
        exact lt_of_lt_of_le hpair_pos hle
      let q : ℚ := (s₂ - 2 * μ * s₁ + (S.card : ℚ) * μ ^ 2) / sum_r2
      have hβ2_eq : β ^ 2 = (q : ℝ) := by
        have hsum_s1 : ∑ θ : S, θ.1 = (s₁ : ℝ) := by
          simpa [S] using (Finset.sum_coe_sort S id).trans hs₁.symm
        have hsum_s2 : ∑ θ : S, θ.1 ^ 2 = (s₂ : ℝ) := by
          simpa [S] using (Finset.sum_coe_sort S (fun x ↦ x ^ 2)).trans hs₂.symm
        have h1 : ∑ θ : S, (θ.1 - (μ : ℝ)) ^ 2 =
            (s₂ : ℝ) - 2 * (μ : ℝ) * (s₁ : ℝ) + (S.card : ℝ) * (μ : ℝ) ^ 2 := by
          have hsq_exp (θ : S) : (θ.1 - (μ : ℝ)) ^ 2 = θ.1 ^ 2 - 2 * (μ : ℝ) * θ.1 + (μ : ℝ) ^ 2 :=
            by ring
          simp_rw [hsq_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hsum_s1, hsum_s2]
        have h2 : ∑ θ : S, (θ.1 - (μ : ℝ)) ^ 2 = (sum_r2 : ℝ) * β ^ 2 := by
          simp_rw [hr_rel, mul_pow, ← Finset.sum_mul]
          dsimp [sum_r2]; push_cast; rfl
        have hsum_r2_r : (sum_r2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hsum_r2_pos.ne'
        have hq_cast : (q : ℝ) = ((s₂ : ℝ) - 2 * (μ : ℝ) * (s₁ : ℝ) + (S.card : ℝ) * (μ : ℝ) ^ 2) /
            (sum_r2 : ℝ) := by
          dsimp [q]; push_cast; rfl
        rw [hq_cast, ← h1, h2, mul_div_cancel_left₀ _ hsum_r2_r]
      have hq_pos : 0 < q := by
        exact_mod_cast (hβ2_eq ▸ sq_pos_of_ne_zero hβ_ne : (0 : ℝ) < (q : ℝ))
      have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
      let N : ℕ := q.num.natAbs * q.den
      have hN_pos : 0 < N :=
        mul_pos (Int.natAbs_pos.mpr hq_num_pos.ne') (Nat.pos_of_ne_zero q.den_nz)
      let b : ℕ := PaperLib.Nat.sqfreeRoot N
      let Δ : ℕ := PaperLib.Nat.sqfreeCore N
      have hb_pos : 0 < b := PaperLib.Nat.sqfreeRoot_pos hN_pos
      have hΔ_pos : 0 < Δ := PaperLib.Nat.sqfreeCore_pos N
      have hΔ_sqf : Squarefree Δ := PaperLib.Nat.squarefree_sqfreeCore N
      have hq_fact : q = ((b : ℚ) / (q.den : ℚ)) ^ 2 * (Δ : ℚ) := by
        have hN_eq : (N : ℚ) = (b : ℚ) ^ 2 * (Δ : ℚ) := by
          exact_mod_cast (PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore N).symm
        have hq_num_abs : (q.num.natAbs : ℚ) = (q.num : ℚ) :=
          congrArg Int.cast (Int.natAbs_of_nonneg hq_num_pos.le)
        have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
          _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by rw [hq_num_abs]
          _ = (N : ℚ) / (q.den : ℚ) ^ 2 := by dsimp [N]; push_cast; field_simp [hden_ne]
          _ = ((b : ℚ) / (q.den : ℚ)) ^ 2 * (Δ : ℚ) := by rw [hN_eq]; ring
      let q_rat : ℚ := (b : ℚ) / (q.den : ℚ)
      have hβ_sq : β ^ 2 = ((q_rat : ℝ) * Real.sqrt (Δ : ℝ)) ^ 2 := by
        have hq_real : (q : ℝ) = (q_rat : ℝ) ^ 2 * (Δ : ℝ) := by
          have h := congrArg ((↑) : ℚ → ℝ) hq_fact
          simpa [q_rat, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using h
        rw [hβ2_eq, hq_real, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
      have hε : ∃ ε₀ : ℚ, ε₀ ≠ 0 ∧ β = (ε₀ : ℝ) * Real.sqrt (Δ : ℝ) := by
        have hb_rat_ne : q_rat ≠ 0 :=
          div_ne_zero (Nat.cast_ne_zero.mpr hb_pos.ne') (Nat.cast_ne_zero.mpr q.den_nz)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ_sq with hpos | hneg
        · exact ⟨q_rat, hb_rat_ne, hpos⟩
        · exact ⟨-q_rat, neg_ne_zero.mpr hb_rat_ne, by push_cast; simpa [neg_mul] using hneg⟩
      obtain ⟨ε₀, hε₀_ne, hβ_eq⟩ := hε
      let w : S → ℚ := fun θ ↦ r θ * ε₀
      have hw_eq (θ : S) : θ.1 = (μ : ℝ) + (w θ : ℝ) * Real.sqrt (Δ : ℝ) := by
        rw [← sub_eq_iff_eq_add', hr_rel θ, hβ_eq]
        dsimp [w]; push_cast; ring
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hΔ_pos) with hΔ1 | hΔ_gt1
      · left
        intro θ hθ
        have hθ_rat : θ = ((μ + w ⟨θ, hθ⟩ : ℚ) : ℝ) := by
          have h1 := hw_eq ⟨θ, hθ⟩
          rw [← hΔ1] at h1
          simpa using h1
        exact int_of_isIntegral_int_of_eq_ratCast (isIntegral_int_of_mem_pairEigenvalueSupport hθ)
          hθ_rat
      · right
        have hθ_nz : ∃ θ₀ : S, w θ₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          have h1 := hall θ₁'
          have h2 := hall θ₂'
          have hr1 : r θ₁' = 0 := (mul_eq_zero.mp h1).resolve_right hε₀_ne
          have hr2 : r θ₂' = 0 := (mul_eq_zero.mp h2).resolve_right hε₀_ne
          rw [hr2, hr1, sub_zero] at hr_diff_one
          exact one_ne_zero hr_diff_one.symm
        obtain ⟨θ₀, hw₀⟩ := hθ_nz
        obtain ⟨_, c, d₀, hc, _, _⟩ := quadratic_minpoly_int_relations
          (isIntegral_int_of_mem_pairEigenvalueSupport θ₀.2) hΔ_gt1 hΔ_sqf hw₀ (hw_eq θ₀)
        refine ⟨Δ, hΔ_gt1, hΔ_sqf, c, fun θ hθ ↦ ?_⟩
        by_cases hwz : w ⟨θ, hθ⟩ = 0
        · refine ⟨0, ?_⟩
          have h1 := hw_eq ⟨θ, hθ⟩
          dsimp only at h1
          rw [hwz, Rat.cast_zero, zero_mul, add_zero] at h1
          have hμc : (μ : ℝ) = (c : ℝ) / 2 := by
            have hc' := congrArg ((↑) : ℚ → ℝ) hc
            push_cast at hc'; linarith
          rw [h1, hμc]; simp
        · obtain ⟨_, c', d, hc', hd, _⟩ := quadratic_minpoly_int_relations
            (isIntegral_int_of_mem_pairEigenvalueSupport hθ) hΔ_gt1 hΔ_sqf hwz (hw_eq ⟨θ, hθ⟩)
          refine ⟨d, ?_⟩
          have h1 := hw_eq ⟨θ, hθ⟩
          dsimp only at h1
          have hμc : (μ : ℝ) = (c : ℝ) / 2 := by
            have hc' := congrArg ((↑) : ℚ → ℝ) hc
            push_cast at hc'; linarith
          have hwd : (w ⟨θ, hθ⟩ : ℝ) = (d : ℝ) / 2 := by
            have hd' := congrArg ((↑) : ℚ → ℝ) hd
            push_cast at hd'; linarith
          rw [h1, hμc, hwd]; ring
  · have hsum_c :
        ∑ θ ∈ pairEigenvalueSupport G a b,
          ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (pairDiffVec a b : V → ℂ)) =
          (pairDiffVec a b : V → ℂ) := by
      have h0 := quantumWalk_mulVec_pairDiffVec_eq_sum_pairEigenvalueSupport G 0 a b
      simpa [G.quantumWalk_zero, Matrix.one_mulVec] using h0.symm
    rintro (hint | ⟨Δ, hΔ_gt1, _, c, hquad⟩)
    · rw [isPairPeriodic_def]
      refine ⟨2 * Real.pi, ?_⟩
      rw [isPairPeriodicAt_def]
      refine ⟨hab, mul_ne_zero two_ne_zero Real.pi_ne_zero, 1, ?_⟩
      rw [quantumWalk_mulVec_pairDiffVec_eq_sum_pairEigenvalueSupport]
      have hterm (θ : ℝ) (hθ : θ ∈ pairEigenvalueSupport G a b) :
          Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (θ : ℂ)) = 1 := by
        obtain ⟨m, rfl⟩ := hint θ hθ
        push_cast
        rw [show Complex.I * (2 * ↑Real.pi) * (m : ℂ) =
            (m : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      calc ∑ θ ∈ pairEigenvalueSupport G a b,
            Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (θ : ℂ)) •
              ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (pairDiffVec a b : V → ℂ))
          = ∑ θ ∈ pairEigenvalueSupport G a b,
              ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (pairDiffVec a b : V → ℂ)) :=
            Finset.sum_congr rfl fun θ hθ ↦ by rw [hterm θ hθ, one_smul]
        _ = (1 : ℂ) • (pairDiffVec a b : V → ℂ) := by rw [one_smul, hsum_c]
    · have hsqrt_pos : 0 < Real.sqrt (Δ : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      let τ : ℝ := 4 * Real.pi / Real.sqrt (Δ : ℝ)
      let γ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (c : ℝ) / Real.sqrt (Δ : ℝ) : ℝ) : ℂ))
      have hτ_ne : τ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hsqrt_pos.ne'
      rw [isPairPeriodic_def]
      refine ⟨τ, ?_⟩
      rw [isPairPeriodicAt_def]
      refine ⟨hab, hτ_ne, γ, ?_⟩
      rw [quantumWalk_mulVec_pairDiffVec_eq_sum_pairEigenvalueSupport]
      have hterm (θ : ℝ) (hθ : θ ∈ pairEigenvalueSupport G a b) :
          Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = γ := by
        obtain ⟨d, rfl⟩ := hquad θ hθ
        have hmul_r : τ * (((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2) =
            2 * Real.pi * (c : ℝ) / Real.sqrt (Δ : ℝ) + (d : ℝ) * (2 * Real.pi) := by
          dsimp [τ]; field_simp [hsqrt_pos.ne']; ring
        have hmul_c :
            Complex.I * (τ : ℂ) * ((((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2 : ℝ) : ℂ) =
            Complex.I * ((2 * Real.pi * (c : ℝ) / Real.sqrt (Δ : ℝ) : ℝ) : ℂ) +
              (d : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          rw [mul_assoc, ← Complex.ofReal_mul, hmul_r, Complex.ofReal_add, mul_add]
          congr 1
          push_cast; ring
        rw [hmul_c, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I d, mul_one]
      calc ∑ θ ∈ pairEigenvalueSupport G a b,
            Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) •
              ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (pairDiffVec a b : V → ℂ))
          = ∑ θ ∈ pairEigenvalueSupport G a b,
              γ • ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (pairDiffVec a b : V → ℂ)) :=
            Finset.sum_congr rfl fun θ hθ ↦ by rw [hterm θ hθ]
        _ = γ • (pairDiffVec a b : V → ℂ) := by rw [← Finset.smul_sum, hsum_c]

end PeriodicityCharacterization

/-! ### 4. Quadratic Degree Bound, Support-Size Bound in `(-2, 2)`, and Concrete Witness -/

section Corollaries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `(a, b)` is pair periodic in `G`, every eigenvalue in `pairEigenvalueSupport G a b` has
rational minimal polynomial of degree at most `2`. -/
theorem IsPairPeriodic.natDegree_minpoly_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (h : IsPairPeriodic G a b) {θ : ℝ} (hθ : θ ∈ pairEigenvalueSupport G a b) :
    (minpoly ℚ θ).natDegree ≤ 2 := by
  obtain ⟨τ, hτ⟩ := (isPairPeriodic_def G a b).mp h
  have hab : a ≠ b := ((isPairPeriodicAt_def G a b τ).mp hτ).1
  rcases (isPairPeriodic_iff_forall_int_or_quadratic G hab).mp
    ((isPairPeriodic_def G a b).mpr ⟨τ, hτ⟩) with hint | ⟨Δ, _, _, c, hquad⟩
  · obtain ⟨m, rfl⟩ := hint θ hθ
    let P : ℚ[X] := Polynomial.X - Polynomial.C (m : ℚ)
    have hdvd : minpoly ℚ ((m : ℤ) : ℝ) ∣ P := by
      refine minpoly.dvd ℚ ((m : ℤ) : ℝ) ?_
      simp [P]
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero (m : ℚ))
    have hdeg : P.natDegree = 1 := Polynomial.natDegree_X_sub_C (m : ℚ)
    omega
  · obtain ⟨d, rfl⟩ := hquad θ hθ
    let P : ℚ[X] :=
      (Polynomial.X - Polynomial.C ((c : ℚ) / 2)) ^ 2 - Polynomial.C (((d : ℚ) / 2) ^ 2 * (Δ : ℚ))
    have hsq_mon : ((Polynomial.X - Polynomial.C ((c : ℚ) / 2)) ^ 2).Monic :=
      (Polynomial.monic_X_sub_C _).pow 2
    have hsq_deg : ((Polynomial.X - Polynomial.C ((c : ℚ) / 2)) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hdeg_lt :
        (Polynomial.C (((d : ℚ) / 2) ^ 2 * (Δ : ℚ))).degree <
          ((Polynomial.X - Polynomial.C ((c : ℚ) / 2)) ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree hsq_mon.ne_zero, hsq_deg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    have hnatdeg_lt :
        (Polynomial.C (((d : ℚ) / 2) ^ 2 * (Δ : ℚ))).natDegree <
          ((Polynomial.X - Polynomial.C ((c : ℚ) / 2)) ^ 2).natDegree := by
      rw [hsq_deg, Polynomial.natDegree_C]; norm_num
    have hP_mon : P.Monic := hsq_mon.sub_of_left hdeg_lt
    have hP_deg : P.natDegree = 2 := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnatdeg_lt, hsq_deg]
    have hP_aeval : Polynomial.aeval (((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2) P = 0 := by
      have halg (r : ℚ) : algebraMap ℚ ℝ r = (r : ℝ) := by simp
      simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, halg]
      push_cast
      have hdiff : ((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2 - (c : ℝ) / 2 =
          ((d : ℝ) / 2) * Real.sqrt (Δ : ℝ) := by ring
      rw [hdiff, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
      ring
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hP_aeval) hP_mon.ne_zero
    omega

/-- If `(a, b)` is pair periodic in `G` and every eigenvalue in `pairEigenvalueSupport G a b`
lies in `(-2, 2)`, then `pairEigenvalueSupport G a b` has at most `3` elements. -/
theorem IsPairPeriodic.card_pairEigenvalueSupport_le_three_of_abs_lt_two
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (h : IsPairPeriodic G a b)
    (habs : ∀ θ ∈ pairEigenvalueSupport G a b, |θ| < 2) :
    (pairEigenvalueSupport G a b).card ≤ 3 := by
  classical
  obtain ⟨τ, hτ⟩ := (isPairPeriodic_def G a b).mp h
  have hab : a ≠ b := ((isPairPeriodicAt_def G a b τ).mp hτ).1
  let S := pairEigenvalueSupport G a b
  rcases (isPairPeriodic_iff_forall_int_or_quadratic G hab).mp
    ((isPairPeriodic_def G a b).mpr ⟨τ, hτ⟩) with hint | ⟨Δ, hΔ_gt1, hΔ_sqf, c, hquad⟩
  · have hsub : S ⊆ ({-1, 0, 1} : Finset ℝ) := by
      intro θ hθ
      obtain ⟨m, rfl⟩ := hint θ hθ
      have hm_abs : |(m : ℝ)| < 2 := habs (m : ℝ) hθ
      have hm_int : -2 < m ∧ m < 2 := by
        rw [abs_lt] at hm_abs
        exact ⟨by exact_mod_cast hm_abs.1, by exact_mod_cast hm_abs.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp
    have hle := Finset.card_le_card hsub
    have hcard3 : ({-1, 0, 1} : Finset ℝ).card ≤ 3 := by
      exact (Finset.card_insert_le _ _).trans (by
        exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact hle.trans hcard3
  · have hstep (θ : ℝ) (hθ : θ ∈ S) {d : ℤ}
        (hd : θ = ((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2) :
        4 ∣ c ^ 2 - d ^ 2 * (Δ : ℤ) ∧ (-2 ≤ d ∧ d ≤ 2) := by
      by_cases hdz : d = 0
      · subst hdz
        have hθ_rat : θ = (((c : ℚ) / 2 : ℚ) : ℝ) := by
          rw [hd]; push_cast; ring
        obtain ⟨m, hm⟩ := int_of_isIntegral_int_of_eq_ratCast
          (isIntegral_int_of_mem_pairEigenvalueSupport hθ) hθ_rat
        have hc2 : c = 2 * m := by
          apply Int.cast_injective (α := ℝ)
          have h1 : (((c : ℚ) / 2 : ℚ) : ℝ) = (m : ℝ) := hθ_rat.symm.trans hm
          push_cast at h1 ⊢; linarith
        refine ⟨⟨m ^ 2, ?_⟩, by omega⟩
        rw [hc2]; ring
      · have hθ_eq : θ = ((c : ℚ) / 2 : ℚ) + ((d : ℚ) / 2 : ℚ) * Real.sqrt (Δ : ℝ) := by
          rw [hd]; push_cast; ring
        have hwd : ((d : ℚ) / 2 : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hdz) two_ne_zero
        obtain ⟨hmin, c', d', hc', hd', h4dvd⟩ := quadratic_minpoly_int_relations
          (isIntegral_int_of_mem_pairEigenvalueSupport hθ) hΔ_gt1 hΔ_sqf hwd hθ_eq
        have hcc' : c = c' := by
          apply Int.cast_injective (α := ℚ)
          have hc1 : (c' : ℚ) = (c : ℚ) := by linarith
          exact hc1.symm
        have hdd' : d = d' := by
          apply Int.cast_injective (α := ℚ)
          have hd1 : (d' : ℚ) = (d : ℚ) := by linarith
          exact hd1.symm
        let θ' : ℝ := ((c : ℝ) - (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2
        have hconj_root : Polynomial.aeval θ' (minpoly ℚ θ) = 0 := by
          have halg (r : ℚ) : algebraMap ℚ ℝ r = (r : ℝ) := by simp
          rw [hmin]
          simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, halg]
          push_cast
          have hdiff : θ' - (c : ℝ) / 2 = -((d : ℝ) / 2) * Real.sqrt (Δ : ℝ) := by
            dsimp [θ']; ring
          rw [hdiff, mul_pow, neg_pow_two, Real.sq_sqrt (Nat.cast_nonneg Δ)]
          ring
        have hθ' : θ' ∈ S := mem_pairEigenvalueSupport_of_aeval_minpoly_eq_zero hθ hconj_root
        have h1 : |((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2| < 2 := hd ▸ habs θ hθ
        have h2 : |((c : ℝ) - (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2| < 2 := habs θ' hθ'
        have hsum_abs : |(d : ℝ) * Real.sqrt (Δ : ℝ)| < 4 := by
          have htri := abs_add_le (((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2)
            (-(((c : ℝ) - (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2))
          rw [abs_neg] at htri
          have heq : ((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2 +
              (-(((c : ℝ) - (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2)) =
              (d : ℝ) * Real.sqrt (Δ : ℝ) := by ring
          rw [heq] at htri
          linarith
        have hsq_lt : (d : ℝ) ^ 2 * (Δ : ℝ) < 16 := by
          have hsq1 : ((d : ℝ) * Real.sqrt (Δ : ℝ)) ^ 2 < 4 ^ 2 := by
            nlinarith [sq_abs ((d : ℝ) * Real.sqrt (Δ : ℝ)),
              abs_nonneg ((d : ℝ) * Real.sqrt (Δ : ℝ))]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at hsq1
          linarith
        have hsq_int : d ^ 2 * (Δ : ℤ) < 16 := by exact_mod_cast hsq_lt
        have hd2_lt : 2 * d ^ 2 < 16 := by
          have hΔ2 : (2 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ_gt1
          nlinarith [sq_nonneg d]
        have hd_bound : -2 ≤ d ∧ d ≤ 2 := by
          constructor <;> nlinarith
        exact ⟨hcc' ▸ hdd' ▸ h4dvd, hd_bound⟩
    let φ : ℤ → ℝ := fun d ↦ ((c : ℝ) + (d : ℝ) * Real.sqrt (Δ : ℝ)) / 2
    by_cases h2c : (2 : ℤ) ∣ c
    · have hsub : S ⊆ ({-2, 0, 2} : Finset ℤ).image φ := by
        intro θ hθ
        obtain ⟨d, hd⟩ := hquad θ hθ
        obtain ⟨h4, hd_lo, hd_hi⟩ := hstep θ hθ hd
        have hd_cases : d = -2 ∨ d = 0 ∨ d = 2 := by
          by_contra hnot
          have hd_odd : d = -1 ∨ d = 1 := by omega
          have hd_sq : d ^ 2 = 1 := by rcases hd_odd with rfl | rfl <;> norm_num
          obtain ⟨m, rfl⟩ := h2c
          have h4Δ : (4 : ℤ) ∣ (Δ : ℤ) := by
            have h4' : (4 : ℤ) ∣ (2 * m) ^ 2 - ((2 * m) ^ 2 - d ^ 2 * (Δ : ℤ)) :=
              dvd_sub ⟨m ^ 2, by ring⟩ h4
            have heq : (2 * m) ^ 2 - ((2 * m) ^ 2 - d ^ 2 * (Δ : ℤ)) = (Δ : ℤ) := by
              rw [hd_sq]; ring
            rwa [heq] at h4'
          have h4Δ_nat : 2 * 2 ∣ Δ := by
            have := Int.natAbs_dvd_natAbs.mpr h4Δ
            simpa using this
          have h2u : IsUnit 2 := hΔ_sqf 2 h4Δ_nat
          norm_num at h2u
        refine Finset.mem_image.mpr ⟨d, ?_, by simpa [φ] using hd.symm⟩
        rcases hd_cases with rfl | rfl | rfl <;> simp
      have hcard_le : (({-2, 0, 2} : Finset ℤ).image φ).card ≤ 3 := by
        refine Finset.card_image_le.trans ?_
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
      exact (Finset.card_le_card hsub).trans hcard_le
    · have hsub : S ⊆ ({-1, 1} : Finset ℤ).image φ := by
        intro θ hθ
        obtain ⟨d, hd⟩ := hquad θ hθ
        obtain ⟨h4, hd_lo, hd_hi⟩ := hstep θ hθ hd
        have hd_cases : d = -1 ∨ d = 1 := by
          by_contra hnot
          have hd_even : d = -2 ∨ d = 0 ∨ d = 2 := by omega
          have h2d_sq : (4 : ℤ) ∣ d ^ 2 := by
            rcases hd_even with rfl | rfl | rfl <;> norm_num
          have h4c2 : (4 : ℤ) ∣ c ^ 2 := by
            have hadd := dvd_add h4 (dvd_mul_of_dvd_left h2d_sq (Δ : ℤ))
            simpa using hadd
          have h2c : (2 : ℤ) ∣ c := by
            have hc_mod : c % 2 = 0 ∨ c % 2 = 1 := Int.emod_two_eq_zero_or_one c
            rcases hc_mod with h0 | h1
            · exact Int.dvd_of_emod_eq_zero h0
            · exfalso
              obtain ⟨k, hk⟩ := h4c2
              have h1' : (c - 1) % 2 = 0 := by omega
              obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h1'
              have hsq_eq : 4 * (m * m + m) + 1 = 4 * k := by
                linear_combination hk - (2 * m + 1 + c) * hm
              omega
          exact ‹¬ (2 : ℤ) ∣ c› h2c
        refine Finset.mem_image.mpr ⟨d, ?_, by simpa [φ] using hd.symm⟩
        rcases hd_cases with rfl | rfl <;> simp
      have hcard_le : (({-1, 1} : Finset ℤ).image φ).card ≤ 3 := by
        refine Finset.card_image_le.trans ?_
        exact (Finset.card_insert_le _ _).trans (by simp)
      exact (Finset.card_le_card hsub).trans hcard_le

/-- If `(a, b)` is pair periodic in `G` and every eigenvalue in `pairEigenvalueSupport G a b`
lies in `(-2, 2)`, then `pairEigenvalueSupport G a b` has at most `4` elements. -/
theorem IsPairPeriodic.card_pairEigenvalueSupport_le_four_of_abs_lt_two
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (h : IsPairPeriodic G a b)
    (habs : ∀ θ ∈ pairEigenvalueSupport G a b, |θ| < 2) :
    (pairEigenvalueSupport G a b).card ≤ 4 :=
  (h.card_pairEigenvalueSupport_le_three_of_abs_lt_two habs).trans (by norm_num)

/-- Concrete non-vacuity witness: `pathGraph 2` is pair periodic at `(0, 1)` with all eigenvalues
in `(-2, 2)` and support size at most `3`. -/
theorem isPairPeriodic_pathGraph_two :
    IsPairPeriodic (SimpleGraph.pathGraph 2) 0 1 ∧
      ∀ θ ∈ pairEigenvalueSupport (SimpleGraph.pathGraph 2) 0 1, |θ| < 2 := by
  have hchar : ((SimpleGraph.pathGraph 2).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, Fin.val_zero, Fin.val_one]
    norm_num; ring
  have hmem (θ : ℝ) (hθ : θ ∈ pairEigenvalueSupport (SimpleGraph.pathGraph 2) 0 1) :
      θ = 1 ∨ θ = -1 := by
    have hs := pairEigenvalueSupport_subset_spectrum (SimpleGraph.pathGraph 2) 0 1 hθ
    rw [(SimpleGraph.pathGraph 2).spectrumMultiset_def, Multiset.mem_toFinset, hchar,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (Polynomial.X_sub_C_ne_zero (-1))), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      at hs
    simpa using hs
  refine ⟨(isPairPeriodic_iff_forall_int_or_quadratic (SimpleGraph.pathGraph 2)
      (by decide : (0 : Fin 2) ≠ 1)).mpr (Or.inl fun θ hθ ↦ ?_), fun θ hθ ↦ ?_⟩
  · rcases hmem θ hθ with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  · rcases hmem θ hθ with rfl | rfl <;> norm_num

end Corollaries

end Papers.arxiv_2402_07078
