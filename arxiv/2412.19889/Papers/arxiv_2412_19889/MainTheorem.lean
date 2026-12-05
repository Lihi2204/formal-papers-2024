module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Diaz, Esmeralda Mainar, "Cauchy-type
   identities through collocation matrices", arXiv:2412.19889, https://arxiv.org/abs/2412.19889.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2412_19889.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Main Collocation Cauchy-Type Identity, Remarks, and Parity Reductions

This module proves Theorem 1 (`\label{Theorem}`, `\eqref{Cor}`) of Diaz–Mainar (`arXiv:2412.19889`)
under the repaired analyticity hypothesis (that `g` equals its Maclaurin series on the open ball
of radius `R`), establishes the analyticity and `(-R / a_max, R / a_max)` variants, proves the
permutation and `a ↔ x` swap symmetries from the Remarks, and derives the general even/odd
partition parity reductions.

## Main declarations

* `cauchyTypeIdentity_det_of_hasFPowerSeriesOnBall`: determinant identity for `colLen 0 ≤ n`.
* `cauchyTypeIdentity_of_hasFPowerSeriesOnBall`: full `\eqref{Cor}` sum over all `YoungDiagram`s.
* `cauchyTypeIdentity_of_analyticOn`: analytic-on-ball formulation using `ConvergenceOnBall`.
* `cauchyTypeIdentity_of_real_interval`: real `x_k ∈ (-R / a_max, R / a_max)` formulation.
* `collocation_rhs_perm_left`, `collocation_rhs_perm_right`, `collocation_rhs_swap`: symmetries.
* `cauchyTypeIdentity_of_even`, `cauchyTypeIdentity_of_odd`: even/odd parity reductions.

## Source correspondence

* Theorem 1 (`\label{Theorem}`, `\label{Cor}`): `main.tex`,
  lines 102–165 (with analyticity repair at line 102; see `Errata.lean` for L102).
* Remarks (permutation and exchange symmetries): lines 167–176.
* Even/odd partition parity remarks (`P_{n,even}`, `P_{n,odd}`): lines 241–246.
-/

public section

namespace Papers.arxiv_2412_19889

open scoped BigOperators Nat Matrix

section StepHelpers

private theorem hasSum_and_summable_of_hasFPowerSeriesOnBall {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    {y : 𝕜} (hy : y ∈ Metric.eball (0 : 𝕜) R) :
    HasSum (fun k : ℕ ↦ c k * y ^ k) (g y) ∧ Summable (fun k : ℕ ↦ ‖c k * y ^ k‖) := by
  have h1 : HasSum (fun k : ℕ ↦ c k * y ^ k) (g y) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hg.hasSum hy
  have hy_rad : y ∈ Metric.eball (0 : 𝕜) (FormalMultilinearSeries.ofScalars 𝕜 c).radius :=
    Metric.eball_subset_eball hg.r_le hy
  have h2 : Summable (fun k : ℕ ↦ ‖c k * y ^ k‖) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      (FormalMultilinearSeries.ofScalars 𝕜 c).summable_norm_apply hy_rad
  exact ⟨h1, h2⟩

private theorem step1_matrix_hasSum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (a x : Fin n → 𝕜) (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun k : Fin n → ℕ ↦
        (∏ l : Fin n, c (k l) * a l ^ (k l)) * (Matrix.of fun i j : Fin n ↦ x i ^ (k j)).det)
      (collocationMatrix g a x).det ∧
    Summable
      (fun k : Fin n → ℕ ↦
        ‖(∏ l : Fin n, c (k l) * a l ^ (k l)) *
          (Matrix.of fun i j : Fin n ↦ x i ^ (k j)).det‖) := by
  let F : Equiv.Perm (Fin n) → (Fin n → ℕ) → 𝕜 := fun σ k ↦
    Equiv.Perm.sign σ • ∏ l : Fin n, c (k l) * (a l * x (σ l)) ^ (k l)
  have hσ_has : ∀ σ : Equiv.Perm (Fin n),
      HasSum (F σ) (Equiv.Perm.sign σ • ∏ l : Fin n, g (a l * x (σ l))) := by
    intro σ
    have hentry := fun l : Fin n ↦
      hasSum_and_summable_of_hasFPowerSeriesOnBall hg (hax (σ l) l)
    have hp := TauCeti.hasSum_prod_of_summable_norm (fun l ↦ (hentry l).1) (fun l ↦ (hentry l).2)
    simpa [F, Units.smul_def, zsmul_eq_mul] using hp.const_smul (Equiv.Perm.sign σ)
  have hσ_norm : ∀ σ : Equiv.Perm (Fin n), Summable fun k : Fin n → ℕ ↦ ‖F σ k‖ := by
    intro σ
    have hentry := fun l : Fin n ↦
      hasSum_and_summable_of_hasFPowerSeriesOnBall hg (hax (σ l) l)
    have hsn := TauCeti.summable_norm_prod_of_summable_norm (fun l ↦ (hentry l).2)
    refine hsn.congr fun k ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [F, hσ, Units.smul_def, zsmul_eq_mul]
  have hsum_σ : HasSum (fun k : Fin n → ℕ ↦ ∑ σ : Equiv.Perm (Fin n), F σ k)
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ l : Fin n, g (a l * x (σ l))) :=
    hasSum_sum fun σ _ ↦ hσ_has σ
  have hnorm_σ : Summable fun k : Fin n → ℕ ↦ ‖∑ σ : Equiv.Perm (Fin n), F σ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_sum_le _ _) (summable_sum fun σ _ ↦ hσ_norm σ)
  have hdet_lhs : ∀ k : Fin n → ℕ,
      (∑ σ : Equiv.Perm (Fin n), F σ k) =
        (∏ l : Fin n, c (k l) * a l ^ (k l)) * (Matrix.of fun i j : Fin n ↦ x i ^ (k j)).det := by
    intro k
    have hperm_prod : ∀ σ : Equiv.Perm (Fin n),
        (∏ l : Fin n, c (k l) * (a l * x (σ l)) ^ (k l)) =
          (∏ l : Fin n, c (k l) * a l ^ (k l)) * ∏ l : Fin n, x (σ l) ^ (k l) := by
      intro σ
      calc (∏ l : Fin n, c (k l) * (a l * x (σ l)) ^ (k l))
          = ∏ l : Fin n, ((c (k l) * a l ^ (k l)) * x (σ l) ^ (k l)) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            rw [mul_pow, mul_assoc]
        _ = (∏ l : Fin n, c (k l) * a l ^ (k l)) * ∏ l : Fin n, x (σ l) ^ (k l) :=
            Finset.prod_mul_distrib
    calc (∑ σ : Equiv.Perm (Fin n), F σ k)
        = ∑ σ : Equiv.Perm (Fin n),
            (∏ l : Fin n, c (k l) * a l ^ (k l)) *
              (Equiv.Perm.sign σ • ∏ l : Fin n, x (σ l) ^ (k l)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [F, hperm_prod, Units.smul_def, zsmul_eq_mul]
          ring
      _ = (∏ l : Fin n, c (k l) * a l ^ (k l)) *
            ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ l : Fin n, x (σ l) ^ (k l) := by
          rw [← Finset.mul_sum]
      _ = (∏ l : Fin n, c (k l) * a l ^ (k l)) *
            (Matrix.of fun i j : Fin n ↦ x i ^ (k j)).det := by
          congr 1
          rw [Matrix.det_apply]
          rfl
  have hdet_rhs :
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ l : Fin n, g (a l * x (σ l))) =
        (collocationMatrix g a x).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp
  refine ⟨?_, ?_⟩
  · simpa only [hdet_lhs, hdet_rhs] using hsum_σ
  · simpa only [hdet_lhs] using hnorm_σ

private theorem hasSum_collapse_right {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {α β : Type*} [Fintype β] {f : α → β → E} {s : E}
    (hsum : HasSum (fun p : α × β ↦ f p.1 p.2) s)
    (hnorm : Summable fun p : α × β ↦ ‖f p.1 p.2‖) :
    HasSum (fun a : α ↦ ∑ b : β, f a b) s ∧ Summable (fun a : α ↦ ‖∑ b : β, f a b‖) := by
  have hsumm : Summable fun p : α × β ↦ f p.1 p.2 := Summable.of_norm hnorm
  have hswap_sum : Summable fun p : β × α ↦ f p.2 p.1 :=
    (Equiv.prodComm β α).summable_iff.mpr hsumm
  have hb_sum : ∀ b : β, Summable fun a : α ↦ f a b := fun b ↦
    hswap_sum.comp_injective (show Function.Injective (fun a : α ↦ (b, a)) from
      fun _ _ h ↦ congrArg Prod.snd h)
  have hsum_a : HasSum (fun a : α ↦ ∑ b : β, f a b) (∑ b : β, ∑' a : α, f a b) :=
    hasSum_sum fun b _ ↦ (hb_sum b).hasSum
  have heq_sum : (∑ b : β, ∑' a : α, f a b) = s := by
    calc (∑ b : β, ∑' a : α, f a b)
        = ∑' b : β, ∑' a : α, f a b := (tsum_fintype _).symm
      _ = ∑' p : β × α, f p.2 p.1 := (hswap_sum.tsum_prod' hb_sum).symm
      _ = ∑' p : α × β, f p.1 p.2 :=
          Equiv.tsum_eq (Equiv.prodComm β α) (fun p : α × β ↦ f p.1 p.2)
      _ = s := hsum.tsum_eq
  have hnorm_a : Summable fun a : α ↦ ‖∑ b : β, f a b‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ norm_sum_le _ _) ?_
    refine summable_sum fun b _ ↦ ?_
    exact hnorm.comp_injective (show Function.Injective (fun a : α ↦ (a, b)) from
      fun _ _ h ↦ congrArg Prod.fst h)
  exact ⟨heq_sum ▸ hsum_a, hnorm_a⟩

private theorem step34_perm_collapse {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} (c : ℕ → 𝕜)
    (a x : Fin n → 𝕜) (η : Fin n → ℕ) :
    (∑ σ : Equiv.Perm (Fin n),
        (∏ l : Fin n, c (η (σ l)) * a l ^ (η (σ l))) *
          (Matrix.of fun i j : Fin n ↦ x i ^ (η (σ j))).det) =
      (∏ l : Fin n, c (η l)) * (Matrix.of fun i j : Fin n ↦ a i ^ (η j)).det *
        (Matrix.of fun i j : Fin n ↦ x i ^ (η j)).det := by
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ l : Fin n, c (η (σ l)) * a l ^ (η (σ l))) *
        (Matrix.of fun i j : Fin n ↦ x i ^ (η (σ j))).det =
        ((∏ l : Fin n, c (η l)) * (Equiv.Perm.sign σ • ∏ l : Fin n, a l ^ (η (σ l)))) *
          (Matrix.of fun i j : Fin n ↦ x i ^ (η j)).det := by
    intro σ
    have hc : (∏ l : Fin n, c (η (σ l))) = ∏ l : Fin n, c (η l) :=
      Equiv.prod_comp σ (fun l ↦ c (η l))
    have hprod : (∏ l : Fin n, c (η (σ l)) * a l ^ (η (σ l))) =
        (∏ l : Fin n, c (η l)) * ∏ l : Fin n, a l ^ (η (σ l)) := by
      rw [Finset.prod_mul_distrib, hc]
    have hsub : (Matrix.of fun i j : Fin n ↦ x i ^ (η (σ j))) =
        (Matrix.of fun i j : Fin n ↦ x i ^ (η j)).submatrix id σ := by
      ext i j
      simp
    rw [hprod, hsub, Matrix.det_permute']
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hdetA : (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ l : Fin n, a l ^ (η (σ l))) =
      (Matrix.of fun i j : Fin n ↦ a i ^ (η j)).det := by
    calc (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ l : Fin n, a l ^ (η (σ l)))
        = (Matrix.of fun i j : Fin n ↦ a i ^ (η j))ᵀ.det := by
          rw [Matrix.det_apply]
          rfl
      _ = (Matrix.of fun i j : Fin n ↦ a i ^ (η j)).det := Matrix.det_transpose _
  rw [hdetA]

private theorem partition_term_rewrite {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (a x : Fin n → 𝕜) (μ : {μ : YoungDiagram // μ.colLen 0 ≤ n}) :
    (∏ l : Fin n, c (μ.1.betaNumber n l)) *
        (Matrix.of fun i j : Fin n ↦ a i ^ μ.1.betaNumber n j).det *
        (Matrix.of fun i j : Fin n ↦ x i ^ μ.1.betaNumber n j).det =
      (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
        vandermondeDet a * vandermondeDet x := by
  have hc_term : ∀ l : Fin n, c (μ.1.betaNumber n l) =
      iteratedDeriv (μ.1.betaNumber n l) g 0 / ((μ.1.betaNumber n l)! : 𝕜) := by
    intro l
    have h := iteratedDeriv_zero_of_hasFPowerSeriesOnBall hg (μ.1.betaNumber n l)
    have hfac : ((μ.1.betaNumber n l)! : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    exact eq_div_of_mul_eq hfac (by rw [mul_comm, ← h])
  have hc_prod : (∏ l : Fin n, c (μ.1.betaNumber n l)) =
      collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜) := by
    rw [collocationCoeff_def, hookFactorial_def, Nat.cast_prod, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ hc_term l
  have ha_det : (Matrix.of fun i j : Fin n ↦ a i ^ μ.1.betaNumber n j).det =
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) * vandermondeDet a := by
    rw [← alternant_eval_eq_det, diagramSchurPoly_eval_mul_vandermondeDet μ.2]
  have hx_det : (Matrix.of fun i j : Fin n ↦ x i ^ μ.1.betaNumber n j).det =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1) * vandermondeDet x := by
    rw [← alternant_eval_eq_det, diagramSchurPoly_eval_mul_vandermondeDet μ.2]
  rw [hc_prod, ha_det, hx_det]
  ring

private theorem step2_strictAnti_hasSum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (a x : Fin n → 𝕜) (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun η : {η : Fin n → ℕ // StrictAnti η} ↦
        (∏ l : Fin n, c (η.1 l)) * (Matrix.of fun i j : Fin n ↦ a i ^ (η.1 j)).det *
          (Matrix.of fun i j : Fin n ↦ x i ^ (η.1 j)).det)
      (collocationMatrix g a x).det ∧
    Summable
      (fun η : {η : Fin n → ℕ // StrictAnti η} ↦
        ‖(∏ l : Fin n, c (η.1 l)) * (Matrix.of fun i j : Fin n ↦ a i ^ (η.1 j)).det *
          (Matrix.of fun i j : Fin n ↦ x i ^ (η.1 j)).det‖) := by
  obtain ⟨h1_sum, h1_norm⟩ := step1_matrix_hasSum hg a x hax
  let Fk : (Fin n → ℕ) → 𝕜 := fun k ↦
    (∏ l : Fin n, c (k l) * a l ^ (k l)) * (Matrix.of fun i j : Fin n ↦ x i ^ (k j)).det
  have hsupp : Function.support Fk ⊆ {k : Fin n → ℕ | Function.Injective k} := by
    intro k hk
    by_contra hninj
    change ¬Function.Injective k at hninj
    rw [Function.not_injective_iff] at hninj
    obtain ⟨l, m, hlm_eq, hlm_ne⟩ := hninj
    have hdet0 : (Matrix.of fun i j : Fin n ↦ x i ^ (k j)).det = 0 :=
      Matrix.det_zero_of_column_eq hlm_ne fun i ↦ by simp [hlm_eq]
    exact hk (by simp [Fk, hdet0])
  have hsub_sum : HasSum (Fk ∘ (Subtype.val : {k : Fin n → ℕ // Function.Injective k} → _))
      (collocationMatrix g a x).det :=
    (hasSum_subtype_iff_of_support_subset (f := Fk)
      (s := {k : Fin n → ℕ | Function.Injective k}) hsupp).mpr h1_sum
  have hsub_norm : Summable (fun k : {k : Fin n → ℕ // Function.Injective k} ↦ ‖Fk k.1‖) :=
    h1_norm.subtype _
  have he_sum : HasSum
      ((Fk ∘ (Subtype.val : {k : Fin n → ℕ // Function.Injective k} → _)) ∘
        ⇑(injectiveTupleEquiv n).symm)
      (collocationMatrix g a x).det :=
    ((injectiveTupleEquiv n).symm.hasSum_iff
      (f := Fk ∘ (Subtype.val : {k : Fin n → ℕ // Function.Injective k} → _))).mpr hsub_sum
  have he_norm : Summable
      ((fun k : {k : Fin n → ℕ // Function.Injective k} ↦ ‖Fk k.1‖) ∘
        ⇑(injectiveTupleEquiv n).symm) :=
    ((injectiveTupleEquiv n).symm.summable_iff
      (f := fun k : {k : Fin n → ℕ // Function.Injective k} ↦ ‖Fk k.1‖)).mpr hsub_norm
  let fpair : {η : Fin n → ℕ // StrictAnti η} → Equiv.Perm (Fin n) → 𝕜 :=
    fun η σ ↦ Fk ((injectiveTupleEquiv n).symm (η, σ)).1
  have he_sum' : HasSum (fun p : {η : Fin n → ℕ // StrictAnti η} × Equiv.Perm (Fin n) ↦
      fpair p.1 p.2) (collocationMatrix g a x).det := he_sum
  have he_norm' : Summable (fun p : {η : Fin n → ℕ // StrictAnti η} × Equiv.Perm (Fin n) ↦
      ‖fpair p.1 p.2‖) := he_norm
  obtain ⟨hη_sum, hη_norm⟩ := hasSum_collapse_right (f := fpair) he_sum' he_norm'
  have hη_eq : ∀ η : {η : Fin n → ℕ // StrictAnti η},
      (∏ l : Fin n, c (η.1 l)) * (Matrix.of fun i j : Fin n ↦ a i ^ (η.1 j)).det *
          (Matrix.of fun i j : Fin n ↦ x i ^ (η.1 j)).det =
        (∑ σ : Equiv.Perm (Fin n), fpair η σ) := by
    intro η
    simp only [fpair, Fk, injectiveTupleEquiv_symm_apply, Function.comp_apply]
    exact (step34_perm_collapse c a x η.1).symm
  exact ⟨hη_sum.congr_fun hη_eq, hη_norm.congr fun η ↦ congrArg norm (hη_eq η).symm⟩

end StepHelpers

section MainTheorem

/-- Determinant form of Theorem 1 (`\label{Theorem}`) of Diaz–Mainar (`arXiv:2412.19889`), summed
over Young diagrams with at most `n` rows, under the analyticity hypothesis that `g` is given by
its Maclaurin power series on `Metric.eball 0 R`. -/
theorem cauchyTypeIdentity_det_of_hasFPowerSeriesOnBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (a x : Fin n → 𝕜) (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} ↦
        (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          vandermondeDet a * vandermondeDet x)
      (collocationMatrix g a x).det ∧
    Summable
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} ↦
        ‖(collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          vandermondeDet a * vandermondeDet x‖) := by
  obtain ⟨hη_sum, hη_norm⟩ := step2_strictAnti_hasSum hg a x hax
  let Fη : {η : Fin n → ℕ // StrictAnti η} → 𝕜 := fun η ↦
    (∏ l : Fin n, c (η.1 l)) * (Matrix.of fun i j : Fin n ↦ a i ^ (η.1 j)).det *
      (Matrix.of fun i j : Fin n ↦ x i ^ (η.1 j)).det
  have hp_sum : HasSum (Fη ∘ partitionBetaEquiv n) (collocationMatrix g a x).det :=
    (partitionBetaEquiv n).hasSum_iff.mpr hη_sum
  have hp_norm : Summable (fun μ ↦ ‖(Fη ∘ partitionBetaEquiv n) μ‖) :=
    (partitionBetaEquiv n).summable_iff.mpr hη_norm
  have hp_eq : ∀ μ : {μ : YoungDiagram // μ.colLen 0 ≤ n},
      (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          vandermondeDet a * vandermondeDet x =
        (Fη ∘ partitionBetaEquiv n) μ := by
    intro μ
    have hβ : (partitionBetaEquiv n μ).1 = fun j : Fin n ↦ μ.1.betaNumber n j :=
      funext (partitionBetaEquiv_apply n μ)
    rw [Function.comp_apply]
    dsimp only [Fη]
    rw [hβ]
    exact (partition_term_rewrite hg a x μ).symm
  exact ⟨hp_sum.congr_fun hp_eq, hp_norm.congr fun μ ↦ congrArg norm (hp_eq μ).symm⟩

/-- Determinant form of Theorem 1 summed over all `YoungDiagram`s (Remark (6), line 162:
diagrams with `μ.colLen 0 > n` have vanishing Schur polynomial). -/
theorem cauchyTypeIdentity_det_all_of_hasFPowerSeriesOnBall {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜}
    {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (a x : Fin n → 𝕜) (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) *
          vandermondeDet a * vandermondeDet x)
      (collocationMatrix g a x).det := by
  let F : YoungDiagram → 𝕜 := fun μ ↦
    (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) *
      vandermondeDet a * vandermondeDet x
  have hmain := (cauchyTypeIdentity_det_of_hasFPowerSeriesOnBall hg a x hax).1
  have hsub : HasSum (F ∘ Subtype.val) (collocationMatrix g a x).det := hmain
  change HasSum F (collocationMatrix g a x).det
  refine (hasSum_subtype_iff_of_support_subset (f := F)
    (s := {μ : YoungDiagram | μ.colLen 0 ≤ n}) ?_).mp hsub
  intro μ hμ
  by_contra hle
  have hgt : n < μ.colLen 0 := Nat.lt_of_not_le hle
  have h0 : TauCeti.diagramSchurPoly n 𝕜 μ = 0 := diagramSchurPoly_eq_zero_of_colLen_gt hgt
  exact hμ (by simp [F, h0])

/-- Theorem 1 (`\label{Theorem}`, `\eqref{Cor}`) of Diaz–Mainar (`arXiv:2412.19889`), restricted
to Young diagrams with `μ.colLen 0 ≤ n`. -/
theorem cauchyTypeIdentity_restricted_of_hasFPowerSeriesOnBall {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜}
    {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    {a x : Fin n → 𝕜} (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} ↦
        (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  have hdet := (cauchyTypeIdentity_det_of_hasFPowerSeriesOnBall hg a x hax).1
  have hva : vandermondeDet a ≠ 0 := (vandermondeDet_ne_zero_iff a).mpr ha
  have hvx : vandermondeDet x ≠ 0 := (vandermondeDet_ne_zero_iff x).mpr hx
  have hvax : vandermondeDet x * vandermondeDet a ≠ 0 := mul_ne_zero hvx hva
  have hdiv := hdet.div_const (vandermondeDet x * vandermondeDet a)
  refine hdiv.congr_fun fun μ ↦ ?_
  rw [mul_assoc _ (vandermondeDet a) (vandermondeDet x),
    mul_comm (vandermondeDet a) (vandermondeDet x)]
  exact (mul_div_cancel_right₀ _ hvax).symm

/-- Theorem 1 (`\label{Theorem}`, `\eqref{Cor}`) of Diaz–Mainar (`arXiv:2412.19889`): full
Cauchy-type identity summed over all `YoungDiagram`s under the Maclaurin power-series hypothesis. -/
theorem cauchyTypeIdentity_of_hasFPowerSeriesOnBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    {a x : Fin n → 𝕜} (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  let F : YoungDiagram → 𝕜 := fun μ ↦
    (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ)
  have hres := cauchyTypeIdentity_restricted_of_hasFPowerSeriesOnBall hg ha hx hax
  have hsub : HasSum (F ∘ Subtype.val)
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := hres
  change HasSum F ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a))
  refine (hasSum_subtype_iff_of_support_subset (f := F)
    (s := {μ : YoungDiagram | μ.colLen 0 ≤ n}) ?_).mp hsub
  intro μ hμ
  by_contra hle
  have h0 : TauCeti.diagramSchurPoly n 𝕜 μ = 0 :=
    diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hle)
  exact hμ (by simp [F, h0])

/-- Repaired Theorem 1 over `ℝ` or `ℂ` directly from `AnalyticOn 𝕜 g (Metric.eball 0 R)` and
`R ≤ radius` (using `AnalyticOn.hasFPowerSeriesOnSubball`). -/
theorem cauchyTypeIdentity_of_analyticOn {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {g : 𝕜 → 𝕜}
    {R : ENNReal} (hR_pos : 0 < R) (hg : AnalyticOn 𝕜 g (Metric.eball (0 : 𝕜) R))
    (hR_rad : R ≤ (FormalMultilinearSeries.ofScalars 𝕜
      (fun k ↦ iteratedDeriv k g 0 / (k ! : 𝕜))).radius)
    {a x : Fin n → 𝕜} (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) :=
  cauchyTypeIdentity_of_hasFPowerSeriesOnBall (hg.hasFPowerSeriesOnSubball hR_pos hR_rad)
    ha hx hax

/-- Sufficient interval condition from Theorem 1 (line 107): if `|a_j| ≤ aMax` (`0 < aMax`) and
each `x_i ∈ (-R / aMax, R / aMax)`, then every product `a_j * x_i` lies in `Metric.eball 0 R`. -/
theorem mem_eball_of_real_interval {n : ℕ} {a x : Fin n → ℝ} {R aMax : ℝ}
    (haMax : 0 < aMax) (ha_le : ∀ j : Fin n, |a j| ≤ aMax)
    (hx_mem : ∀ i : Fin n, x i ∈ Set.Ioo (-(R / aMax)) (R / aMax)) (i j : Fin n) :
    a j * x i ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal R) := by
  have hxabs : |x i| < R / aMax := abs_lt.mpr (hx_mem i)
  have hprod : |a j * x i| < R := by
    calc |a j * x i| = |a j| * |x i| := abs_mul _ _
      _ ≤ aMax * |x i| := mul_le_mul_of_nonneg_right (ha_le j) (abs_nonneg _)
      _ < aMax * (R / aMax) := mul_lt_mul_of_pos_left hxabs haMax
      _ = R := mul_div_cancel₀ R haMax.ne'
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)]
  exact hprod

/-- Real-interval specialization of Theorem 1 matching `x_k ∈ (-R / a_max, R / a_max)` in
`main.tex` line 107. -/
theorem cauchyTypeIdentity_of_real_interval {n : ℕ} {g : ℝ → ℝ} {c : ℕ → ℝ} {R aMax : ℝ}
    {a x : Fin n → ℝ} (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c)
      0 (ENNReal.ofReal R))
    (haMax : 0 < aMax) (ha_le : ∀ j : Fin n, |a j| ≤ aMax)
    (ha : Function.Injective a) (hx : Function.Injective x)
    (hx_mem : ∀ i : Fin n, x i ∈ Set.Ioo (-(R / aMax)) (R / aMax)) :
    HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff n g μ / (hookFactorial n μ : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) :=
  cauchyTypeIdentity_of_hasFPowerSeriesOnBall hg ha hx
    (mem_eball_of_real_interval haMax ha_le hx_mem)

end MainTheorem

section RemarksAndParity

/-- Remark (line 169): permuting `a` leaves every summand on the LHS of `\eqref{Cor}` invariant. -/
theorem collocation_lhs_term_perm_left {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (coeff : YoungDiagram → 𝕜) (a x : Fin n → 𝕜) (σ : Equiv.Perm (Fin n)) (μ : YoungDiagram) :
    coeff μ * MvPolynomial.eval (a ∘ σ) (TauCeti.diagramSchurPoly n 𝕜 μ) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) =
      coeff μ * MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) := by
  rw [diagramSchurPoly_eval_comp_perm]

/-- Remark (line 169): permuting `x` leaves every summand on the LHS of `\eqref{Cor}` invariant. -/
theorem collocation_lhs_term_perm_right {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (coeff : YoungDiagram → 𝕜) (a x : Fin n → 𝕜) (σ : Equiv.Perm (Fin n)) (μ : YoungDiagram) :
    coeff μ * MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
        MvPolynomial.eval (x ∘ σ) (TauCeti.diagramSchurPoly n 𝕜 μ) =
      coeff μ * MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) := by
  rw [diagramSchurPoly_eval_comp_perm]

/-- Remark (line 169): permuting `a` leaves the RHS quotient of `\eqref{Cor}` invariant. -/
theorem collocation_rhs_perm_left {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : 𝕜 → 𝕜)
    (a x : Fin n → 𝕜) (σ : Equiv.Perm (Fin n)) :
    (collocationMatrix g (a ∘ σ) x).det / (vandermondeDet x * vandermondeDet (a ∘ σ)) =
      (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) := by
  rw [collocationMatrix_comp_left, Matrix.det_permute', vandermondeDet_comp_perm]
  simp only [Units.smul_def, zsmul_eq_mul]
  have hs : ((Equiv.Perm.sign σ : ℤ) : 𝕜) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc (((Equiv.Perm.sign σ : ℤ) : 𝕜) * (collocationMatrix g a x).det) /
        (vandermondeDet x * (((Equiv.Perm.sign σ : ℤ) : 𝕜) * vandermondeDet a))
      = (((Equiv.Perm.sign σ : ℤ) : 𝕜) * (collocationMatrix g a x).det) /
          (((Equiv.Perm.sign σ : ℤ) : 𝕜) * (vandermondeDet x * vandermondeDet a)) := by
        ring
    _ = (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) :=
        mul_div_mul_left _ _ hs

/-- Remark (line 169): permuting `x` leaves the RHS quotient of `\eqref{Cor}` invariant. -/
theorem collocation_rhs_perm_right {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : 𝕜 → 𝕜)
    (a x : Fin n → 𝕜) (σ : Equiv.Perm (Fin n)) :
    (collocationMatrix g a (x ∘ σ)).det / (vandermondeDet (x ∘ σ) * vandermondeDet a) =
      (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) := by
  rw [collocationMatrix_comp_right, Matrix.det_permute, vandermondeDet_comp_perm]
  simp only [Units.smul_def, zsmul_eq_mul]
  have hs : ((Equiv.Perm.sign σ : ℤ) : 𝕜) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc (((Equiv.Perm.sign σ : ℤ) : 𝕜) * (collocationMatrix g a x).det) /
        ((((Equiv.Perm.sign σ : ℤ) : 𝕜) * vandermondeDet x) * vandermondeDet a)
      = (((Equiv.Perm.sign σ : ℤ) : 𝕜) * (collocationMatrix g a x).det) /
          (((Equiv.Perm.sign σ : ℤ) : 𝕜) * (vandermondeDet x * vandermondeDet a)) := by
        ring
    _ = (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) :=
        mul_div_mul_left _ _ hs

/-- Remark (line 169): exchanging `a ↔ x` swaps the Schur factors on each LHS term. -/
theorem collocation_lhs_term_swap {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (coeff : YoungDiagram → 𝕜) (a x : Fin n → 𝕜) (μ : YoungDiagram) :
    coeff μ * MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) *
        MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) =
      coeff μ * MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ) := by
  ring

/-- Remark (line 169): exchanging `a ↔ x` transposes `collocationMatrix`, preserving the RHS. -/
theorem collocation_rhs_swap {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : 𝕜 → 𝕜)
    (a x : Fin n → 𝕜) :
    (collocationMatrix g x a).det / (vandermondeDet a * vandermondeDet x) =
      (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) := by
  rw [← Matrix.det_transpose (collocationMatrix g x a), collocationMatrix_transpose,
    mul_comm (vandermondeDet a) (vandermondeDet x)]

/-- Lines 241–246: if `g` is even, `collocationCoeff n g μ = 0` whenever `μ ∉ evenPartitions n`. -/
theorem collocationCoeff_eq_zero_of_even {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n : ℕ} {g : 𝕜 → 𝕜} (hg : Function.Even g) {μ : YoungDiagram} (hμ : μ ∉ evenPartitions n) :
    collocationCoeff n g μ = 0 := by
  rw [mem_evenPartitions_iff, not_forall] at hμ
  obtain ⟨l, hl⟩ := hμ
  rw [collocationCoeff_def]
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    (iteratedDeriv_zero_eq_zero_of_even hg (Nat.not_even_iff_odd.mp hl))

/-- Lines 241–246: if `g` is odd, `collocationCoeff n g μ = 0` whenever `μ ∉ oddPartitions n`. -/
theorem collocationCoeff_eq_zero_of_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n : ℕ} {g : 𝕜 → 𝕜} (hg : Function.Odd g) {μ : YoungDiagram} (hμ : μ ∉ oddPartitions n) :
    collocationCoeff n g μ = 0 := by
  rw [mem_oddPartitions_iff, not_forall] at hμ
  obtain ⟨l, hl⟩ := hμ
  rw [collocationCoeff_def]
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    (iteratedDeriv_zero_eq_zero_of_odd hg (Nat.not_odd_iff_even.mp hl))

/-- Lines 241–246: when `g` is even, `\eqref{Cor}` restricts to `evenPartitions n`. -/
theorem cauchyTypeIdentity_of_even {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg_ps : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (hg_even : Function.Even g)
    {a x : Fin n → 𝕜} (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : evenPartitions n ↦
        (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  let F : YoungDiagram → 𝕜 := fun μ ↦
    (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ)
  have hfull := cauchyTypeIdentity_of_hasFPowerSeriesOnBall hg_ps ha hx hax
  change HasSum (F ∘ Subtype.val)
    ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a))
  refine (hasSum_subtype_iff_of_support_subset (f := F) (s := evenPartitions n) ?_).mpr hfull
  intro μ hμ
  by_contra hnot
  exact hμ (by simp [F, collocationCoeff_eq_zero_of_even hg_even hnot])

/-- Lines 241–246: when `g` is odd, `\eqref{Cor}` restricts to `oddPartitions n`. -/
theorem cauchyTypeIdentity_of_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {n : ℕ} {g : 𝕜 → 𝕜} {c : ℕ → 𝕜} {R : ENNReal}
    (hg_ps : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R)
    (hg_odd : Function.Odd g)
    {a x : Fin n → 𝕜} (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : 𝕜) R) :
    HasSum
      (fun μ : oddPartitions n ↦
        (collocationCoeff n g μ.1 / (hookFactorial n μ.1 : 𝕜)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ.1))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  let F : YoungDiagram → 𝕜 := fun μ ↦
    (collocationCoeff n g μ / (hookFactorial n μ : 𝕜)) *
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ)
  have hfull := cauchyTypeIdentity_of_hasFPowerSeriesOnBall hg_ps ha hx hax
  change HasSum (F ∘ Subtype.val)
    ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a))
  refine (hasSum_subtype_iff_of_support_subset (f := F) (s := oddPartitions n) ?_).mpr hfull
  intro μ hμ
  by_contra hnot
  exact hμ (by simp [F, collocationCoeff_eq_zero_of_odd hg_odd hnot])

end RemarksAndParity

end Papers.arxiv_2412_19889
