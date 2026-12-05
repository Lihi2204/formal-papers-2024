module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2405_15545.Assumptions

/-!
# Minibatch Sampling Strategies and Exact Variance Identities for Freya PAGE

Formal minibatch sampling distributions (`Sampling`, `NiceSampling`) and their unbiasedness and
exact variance identities used by Freya PAGE and Freya SGD: uniform sampling with replacement,
uniform nice sampling (bridged directly to `ProbabilityTheory.miniBatchAvg`), and importance
sampling proportional to component smoothness constants.

## Main declarations

* **Uniform with replacement**: `Papers.arxiv_2405_15545.Sampling`,
  `Papers.arxiv_2405_15545.uniformWithReplacementSampling`,
  `Papers.arxiv_2405_15545.uniformWithReplacement_unbiased`,
  `Papers.arxiv_2405_15545.uniformWithReplacement_variance_eq`,
  `Papers.arxiv_2405_15545.uniformWithReplacement_sq_norm_eq`.
* **Nice sampling**: `Papers.arxiv_2405_15545.NiceSampling`,
  `Papers.arxiv_2405_15545.uniformNiceSampling`,
  `Papers.arxiv_2405_15545.niceSampling_unbiased`,
  `Papers.arxiv_2405_15545.niceSampling_variance_eq`,
  `Papers.arxiv_2405_15545.niceSampling_variance_eq_zero_of_one`.
* **Importance sampling**: `Papers.arxiv_2405_15545.importanceWeight`,
  `Papers.arxiv_2405_15545.importanceSampling`,
  `Papers.arxiv_2405_15545.importanceAvg`,
  `Papers.arxiv_2405_15545.sum_importanceWeight_eq_one`,
  `Papers.arxiv_2405_15545.importanceSampling_unbiased`,
  `Papers.arxiv_2405_15545.importanceSampling_variance_le`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545`):

* `\label{def:sampling}`: `Sampling`, `uniformWithReplacementSampling`, `NiceSampling`.
* Section `\label{sec:nice}`: `uniformNiceSampling`, `niceSampling_unbiased`,
  `niceSampling_variance_eq`.
* Section `\label{sec:importance}`: `importanceWeight`, `importanceSampling`, `importanceAvg`,
  `importanceSampling_unbiased`, `importanceSampling_variance_le`.

## Formalization Notes

In `neurips_2024.tex`, Section `\label{sec:importance}` writes
the importance-sampling probability denominator as `∑_{i=1}^n L_j` rather than `∑_{j=1}^m L_j`;
formal definitions here normalize over all `m` data samples (`Fin m`).
-/

public section

open Finset
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

section Sampling

/-- A sampling strategy returning an `S`-tuple (multiset with multiplicity) of indices from
`Fin m`, represented as a probability mass function on `Fin S → Fin m`. -/
abbrev Sampling (m S : ℕ) := PMF (Fin S → Fin m)

/-- Uniform sampling with replacement of `S` i.i.d. indices from `Fin m` (`0 < m`). -/
noncomputable def uniformWithReplacementSampling (m S : ℕ) (hm : 0 < m) : Sampling m S :=
  PMF.ofFintype (fun _ : Fin S → Fin m ↦ ((Fintype.card (Fin S → Fin m) : ℝ≥0∞))⁻¹) (by
    have hcard_pos : 0 < Fintype.card (Fin S → Fin m) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact pow_pos hm S
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hcard_pos.ne') (ENNReal.natCast_ne_top _)])

/-- Evaluation of `uniformWithReplacementSampling` at any index tuple `σ`. -/
@[simp, grind =]
theorem uniformWithReplacementSampling_apply (m S : ℕ) (hm : 0 < m) (σ : Fin S → Fin m) :
    uniformWithReplacementSampling m S hm σ = ((Fintype.card (Fin S → Fin m) : ℝ≥0∞))⁻¹ := by rfl

private lemma prod_fin_split {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∏ x : α, f x = f a * ∏ s : {s : α // s ≠ a}, f s.1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase a) (fun s ↦ by simp) f

private lemma sum_pi_prod_single {m S : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {q : Fin m → ℝ} (hq : ∑ i : Fin m, q i = 1) (r : Fin S) (g : Fin m → M) :
    ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) • g (σ r) = ∑ i : Fin m, q i • g i := by
  classical
  let e : (Fin S → Fin m) ≃ Fin m × ({s : Fin S // s ≠ r} → Fin m) :=
    Equiv.piSplitAt r (fun _ ↦ Fin m)
  have he : ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) • g (σ r) =
      ∑ p : Fin m × ({s : Fin S // s ≠ r} → Fin m),
        (q p.1 * ∏ s : {s : Fin S // s ≠ r}, q (p.2 s)) • g p.1 := by
    refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
    rw [prod_fin_split r (fun s ↦ q (σ s))]; rfl
  rw [he, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrest : ∑ τ : {s : Fin S // s ≠ r} → Fin m, ∏ s : {s : Fin S // s ≠ r}, q (τ s) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {s : Fin S // s ≠ r}) (j : Fin m) ↦ q j)]; simp [hq]
  rw [show ∑ τ : {s : Fin S // s ≠ r} → Fin m,
        (q i * ∏ s : {s : Fin S // s ≠ r}, q (τ s)) • g i =
      (q i * ∑ τ : {s : Fin S // s ≠ r} → Fin m, ∏ s : {s : Fin S // s ≠ r}, q (τ s)) • g i by
    rw [Finset.mul_sum, Finset.sum_smul], hrest, mul_one]

private lemma sum_pi_prod_pair_ne {m S : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {q : Fin m → ℝ} (hq : ∑ i : Fin m, q i = 1) {r₁ r₂ : Fin S} (hne : r₁ ≠ r₂)
    (g : Fin m → Fin m → M) :
    ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) • g (σ r₁) (σ r₂) =
      ∑ i : Fin m, ∑ j : Fin m, (q i * q j) • g i j := by
  classical
  let e₁ : (Fin S → Fin m) ≃ Fin m × ({s : Fin S // s ≠ r₁} → Fin m) :=
    Equiv.piSplitAt r₁ (fun _ ↦ Fin m)
  let r₂' : {s : Fin S // s ≠ r₁} := ⟨r₂, hne.symm⟩
  let e₂ : ({s : Fin S // s ≠ r₁} → Fin m) ≃
      Fin m × ({t : {s : Fin S // s ≠ r₁} // t ≠ r₂'} → Fin m) :=
    Equiv.piSplitAt r₂' (fun _ ↦ Fin m)
  have h1 : ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) • g (σ r₁) (σ r₂) =
      ∑ p : Fin m × ({s : Fin S // s ≠ r₁} → Fin m),
        (q p.1 * ∏ s : {s : Fin S // s ≠ r₁}, q (p.2 s)) • g p.1 (p.2 r₂') := by
    refine Fintype.sum_equiv e₁ _ _ fun σ ↦ ?_
    rw [prod_fin_split r₁ (fun s ↦ q (σ s))]; rfl
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : ∑ τ : {s : Fin S // s ≠ r₁} → Fin m,
      (q i * ∏ s : {s : Fin S // s ≠ r₁}, q (τ s)) • g i (τ r₂') =
      ∑ p : Fin m × ({t : {s : Fin S // s ≠ r₁} // t ≠ r₂'} → Fin m),
        (q i * (q p.1 * ∏ t : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'}, q (p.2 t))) • g i p.1 := by
    refine Fintype.sum_equiv e₂ _ _ fun τ ↦ ?_
    rw [prod_fin_split r₂' (fun s ↦ q (τ s))]; rfl
  rw [h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrest : ∑ ρ : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'} → Fin m,
      ∏ t : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'}, q (ρ t) = 1 := by
    rw [← Fintype.prod_sum
      (fun (_ : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'}) (k : Fin m) ↦ q k)]; simp [hq]
  have hfac : ∑ ρ : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'} → Fin m,
      (q i * (q j * ∏ t : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'}, q (ρ t))) • g i j =
      (q i * q j * ∑ ρ : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'} → Fin m,
        ∏ t : {t : {s : Fin S // s ≠ r₁} // t ≠ r₂'}, q (ρ t)) • g i j := by
    rw [Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun ρ _ ↦ by congr 1; ring
  rw [hfac, hrest, mul_one]

private lemma prod_avg_variance_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m S : ℕ} (hS : 0 < S) {q : Fin m → ℝ} (hq : ∑ i : Fin m, q i = 1) {u : Fin m → E}
    (hu : ∑ i : Fin m, q i • u i = 0) :
    ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) * ‖(S : ℝ)⁻¹ • ∑ r : Fin S, u (σ r)‖ ^ 2 =
      (S : ℝ)⁻¹ * ∑ i : Fin m, q i * ‖u i‖ ^ 2 := by
  classical
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hpull : ∑ σ : Fin S → Fin m,
      (∏ s : Fin S, q (σ s)) * ‖(S : ℝ)⁻¹ • ∑ r : Fin S, u (σ r)‖ ^ 2 =
      ((S : ℝ)⁻¹) ^ 2 *
        ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) * ‖∑ r : Fin S, u (σ r)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS_pos.le), mul_pow]; ring
  rw [hpull]
  have hexp : ∀ σ : Fin S → Fin m,
      (∏ s : Fin S, q (σ s)) * ‖∑ r : Fin S, u (σ r)‖ ^ 2 =
        ∑ r₁ : Fin S, ∑ r₂ : Fin S, (∏ s : Fin S, q (σ s)) * ⟪u (σ r₁), u (σ r₂)⟫ := by
    intro σ
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₁ _ ↦ by rw [inner_sum, Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ r₁ : Fin S,
      ∑ σ : Fin S → Fin m, ∑ r₂ : Fin S, (∏ s : Fin S, q (σ s)) * ⟪u (σ r₁), u (σ r₂)⟫ =
        ∑ r₂ : Fin S, ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) * ⟪u (σ r₁), u (σ r₂)⟫ :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  have hpair : ∀ r₁ r₂ : Fin S,
      ∑ σ : Fin S → Fin m, (∏ s : Fin S, q (σ s)) * ⟪u (σ r₁), u (σ r₂)⟫ =
        if r₁ = r₂ then ∑ i : Fin m, q i * ‖u i‖ ^ 2 else 0 := by
    intro r₁ r₂
    split_ifs with heq
    · subst heq
      simp_rw [real_inner_self_eq_norm_sq, ← smul_eq_mul]
      exact sum_pi_prod_single hq r₁ (fun i ↦ ‖u i‖ ^ 2)
    · simp_rw [← smul_eq_mul]
      rw [sum_pi_prod_pair_ne hq heq (fun i j ↦ ⟪u i, u j⟫)]
      calc ∑ i : Fin m, ∑ j : Fin m, (q i * q j) • ⟪u i, u j⟫
          = ∑ i : Fin m, ∑ j : Fin m, ⟪q i • u i, q j • u j⟫ :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [real_inner_smul_left, real_inner_smul_right, smul_eq_mul, mul_assoc]
        _ = ⟪∑ i : Fin m, q i • u i, ∑ j : Fin m, q j • u j⟫ := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm
        _ = 0 := by rw [hu, inner_zero_left]
  simp_rw [hpair, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hS_pos.ne']

section UniformWithReplacementIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unbiasedness of uniform sampling with replacement (`0 < m`, `0 < S`). -/
theorem uniformWithReplacement_unbiased {m S : ℕ} (hm : 0 < m) (hS : 0 < S) (v : Fin m → E) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ •
        ∑ σ : Fin S → Fin m, (S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r)) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, v i := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hq : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  have hcard : ((Fintype.card (Fin S → Fin m) : ℝ))⁻¹ = ∏ _s : Fin S, (m : ℝ)⁻¹ := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hpull : (∏ _s : Fin S, (m : ℝ)⁻¹) •
      ∑ σ : Fin S → Fin m, (S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r) =
      (S : ℝ)⁻¹ • ∑ r : Fin S, ∑ σ : Fin S → Fin m, (∏ _s : Fin S, (m : ℝ)⁻¹) • v (σ r) := by
    calc (∏ _s : Fin S, (m : ℝ)⁻¹) •
          ∑ σ : Fin S → Fin m, (S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r)
        = ∑ σ : Fin S → Fin m,
            (S : ℝ)⁻¹ • ∑ r : Fin S, (∏ _s : Fin S, (m : ℝ)⁻¹) • v (σ r) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [smul_comm, Finset.smul_sum]
      _ = (S : ℝ)⁻¹ • ∑ r : Fin S, ∑ σ : Fin S → Fin m,
            (∏ _s : Fin S, (m : ℝ)⁻¹) • v (σ r) := by
          simp_rw [← Finset.smul_sum]; rw [Finset.sum_comm]
  rw [hcard, hpull]
  have hterm : ∀ r : Fin S,
      ∑ σ : Fin S → Fin m, (∏ _s : Fin S, (m : ℝ)⁻¹) • v (σ r) = (m : ℝ)⁻¹ • ∑ i : Fin m, v i :=
    fun r ↦ by rw [sum_pi_prod_single hq r v, ← Finset.smul_sum]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hS_pos.ne',
    one_smul]

/-- Exact variance identity for uniform sampling with replacement (`0 < m`, `0 < S`). -/
theorem uniformWithReplacement_variance_eq {m S : ℕ} (hm : 0 < m) (hS : 0 < S) (v : Fin m → E) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ *
        ∑ σ : Fin S → Fin m,
          ‖(S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r) - (m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2) =
      (S : ℝ)⁻¹ *
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i - (m : ℝ)⁻¹ • ∑ j : Fin m, v j‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hq : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  set vbar : E := (m : ℝ)⁻¹ • ∑ j : Fin m, v j
  set w : Fin m → E := fun i ↦ v i - vbar
  have hw_mean : ∑ i : Fin m, (m : ℝ)⁻¹ • w i = 0 := by
    rw [← Finset.smul_sum]
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      vbar, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul,
      sub_self, smul_zero]
  have hdiff : ∀ σ : Fin S → Fin m,
      (S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r) - vbar = (S : ℝ)⁻¹ • ∑ r : Fin S, w (σ r) := fun σ ↦ by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul]
  have hcard : ((Fintype.card (Fin S → Fin m) : ℝ))⁻¹ = ∏ _s : Fin S, (m : ℝ)⁻¹ := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hcard, Finset.mul_sum]
  simp_rw [hdiff]
  rw [prod_avg_variance_eq hS hq hw_mean, ← Finset.mul_sum]

/-- Exact second-moment identity for uniform sampling with replacement (`0 < m`, `0 < S`). -/
theorem uniformWithReplacement_sq_norm_eq {m S : ℕ} (hm : 0 < m) (hS : 0 < S) (v : Fin m → E) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ *
        ∑ σ : Fin S → Fin m, ‖(S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r)‖ ^ 2) =
      (1 - (S : ℝ)⁻¹) * ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2 +
        (S : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin S → Fin m) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact_mod_cast pow_pos hm S
  set N : ℝ := (Fintype.card (Fin S → Fin m) : ℝ)
  set vbar : E := (m : ℝ)⁻¹ • ∑ i : Fin m, v i
  set u : (Fin S → Fin m) → E := fun σ ↦ (S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r)
  have hsum_u : ∑ σ : Fin S → Fin m, u σ = N • vbar := by
    have hunb := uniformWithReplacement_unbiased hm hS v
    change N⁻¹ • ∑ σ : Fin S → Fin m, u σ = vbar at hunb
    rw [← hunb, smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul]
  have hvar_u : N⁻¹ * ∑ σ : Fin S → Fin m, ‖u σ - vbar‖ ^ 2 =
      N⁻¹ * ∑ σ : Fin S → Fin m, ‖u σ‖ ^ 2 - ‖vbar‖ ^ 2 := by
    have hexp : ∑ σ : Fin S → Fin m, ‖u σ - vbar‖ ^ 2 =
        (∑ σ : Fin S → Fin m, ‖u σ‖ ^ 2) - N * ‖vbar‖ ^ 2 := by
      calc ∑ σ : Fin S → Fin m, ‖u σ - vbar‖ ^ 2
          = ∑ σ : Fin S → Fin m, (‖u σ‖ ^ 2 - 2 * ⟪u σ, vbar⟫ + ‖vbar‖ ^ 2) :=
            Finset.sum_congr rfl fun σ _ ↦ norm_sub_sq_real (u σ) vbar
        _ = (∑ σ : Fin S → Fin m, ‖u σ‖ ^ 2) - 2 * ⟪∑ σ : Fin S → Fin m, u σ, vbar⟫ +
              N * ‖vbar‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (∑ σ : Fin S → Fin m, ‖u σ‖ ^ 2) - N * ‖vbar‖ ^ 2 := by
            rw [hsum_u, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    rw [hexp, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have hpop_avg : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i - vbar‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2 - ‖vbar‖ ^ 2 := by
    rw [PaperLib.Optimization.sum_norm_sub_avg_sq v, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hvar := uniformWithReplacement_variance_eq hm hS v
  change N⁻¹ * ∑ σ : Fin S → Fin m, ‖u σ - vbar‖ ^ 2 =
    (S : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i - vbar‖ ^ 2) at hvar
  rw [hvar_u, hpop_avg] at hvar
  linarith

end UniformWithReplacementIdentities

/-- A nice sampling strategy returning a subset of `Fin m` of exact cardinality `S`. -/
abbrev NiceSampling (m S : ℕ) := PMF {s : Finset (Fin m) // s.card = S}

/-- Uniform nice sampling over all `S`-element subsets of `Fin m` (`S ≤ m`). -/
noncomputable def uniformNiceSampling (m S : ℕ) (hSm : S ≤ m) : NiceSampling m S :=
  PMF.ofFintype
    (fun _ : {s : Finset (Fin m) // s.card = S} ↦
      ((Fintype.card {s : Finset (Fin m) // s.card = S} : ℝ≥0∞))⁻¹)
    (by
      have hne : Nonempty {s : Finset (Fin m) // s.card = S} := by
        obtain ⟨s, hs⟩ := Finset.powersetCard_nonempty.2
          (show S ≤ (Finset.univ : Finset (Fin m)).card by simpa using hSm)
        exact ⟨⟨s, (Finset.mem_powersetCard.1 hs).2⟩⟩
      have hcard_pos : 0 < Fintype.card {s : Finset (Fin m) // s.card = S} := Fintype.card_pos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hcard_pos.ne') (ENNReal.natCast_ne_top _)])

/-- Evaluation of `uniformNiceSampling` at any `S`-subset `s`. -/
@[simp, grind =]
theorem uniformNiceSampling_apply (m S : ℕ) (hSm : S ≤ m)
    (s : {s : Finset (Fin m) // s.card = S}) :
    uniformNiceSampling m S hSm s =
      ((Fintype.card {s : Finset (Fin m) // s.card = S} : ℝ≥0∞))⁻¹ := by rfl

section NiceSamplingIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unbiasedness of uniform nice sampling (`0 < S ≤ m`), via `ProbabilityTheory.miniBatchAvg`. -/
theorem niceSampling_unbiased {m S : ℕ} (hS : 0 < S) (hSm : S ≤ m) (v : Fin m → E) :
    ((Nat.choose m S : ℝ)⁻¹ •
        ∑ s ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)),
          (S : ℝ)⁻¹ • ∑ i ∈ s, v i) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, v i := by
  have hunb := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin m))) (b := S) hS (by simpa using hSm) v
  rw [ProbabilityTheory.miniBatchAvg_def v Finset.univ] at hunb
  simp only [Finset.card_univ, Fintype.card_fin] at hunb
  rw [← hunb]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.1 hs).2]

/-- Exact finite-population variance identity for uniform nice sampling (`2 ≤ m`, `0 < S ≤ m`). -/
theorem niceSampling_variance_eq {m S : ℕ} (hm : 2 ≤ m) (hS : 0 < S) (hSm : S ≤ m)
    (v : Fin m → E) :
    ((Nat.choose m S : ℝ)⁻¹ *
        ∑ s ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)),
          ‖(S : ℝ)⁻¹ • ∑ i ∈ s, v i - (m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2) =
      (((m : ℝ) - S) / (((m : ℝ) - 1) * S)) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i - (m : ℝ)⁻¹ • ∑ j : Fin m, v j‖ ^ 2) := by
  have hvar := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    (S := (Finset.univ : Finset (Fin m))) (b := S) hS (by simpa using hSm) (by simpa using hm) v
  rw [ProbabilityTheory.miniBatchAvg_def v Finset.univ] at hvar
  simp only [Finset.card_univ, Fintype.card_fin] at hvar
  rw [← hvar]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.1 hs).2]

/-- For `m = 1` and `S = 1`, uniform nice sampling has zero variance. -/
theorem niceSampling_variance_eq_zero_of_one (v : Fin 1 → E) :
    ((Nat.choose 1 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)),
          ‖(1 : ℝ)⁻¹ • ∑ i ∈ s, v i - (1 : ℝ)⁻¹ • ∑ i : Fin 1, v i‖ ^ 2) = 0 := by
  have hpc : Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)) = {Finset.univ} := by
    simpa [Finset.card_univ] using Finset.powersetCard_self (Finset.univ : Finset (Fin 1))
  rw [hpc, Finset.sum_singleton]; simp

end NiceSamplingIdentities

section ImportanceSampling

/-- Product importance-sampling weight `∏ r : Fin S, L (σ r) / ∑ j, L j` for `σ : Fin S → Fin m`. -/
noncomputable def importanceWeight {m S : ℕ} (L : Fin m → ℝ) (σ : Fin S → Fin m) : ℝ :=
  ∏ r : Fin S, (L (σ r) / ∑ j : Fin m, L j)

/-- Defining formula for `importanceWeight`. -/
theorem importanceWeight_def {m S : ℕ} (L : Fin m → ℝ) (σ : Fin S → Fin m) :
    importanceWeight L σ = ∏ r : Fin S, (L (σ r) / ∑ j : Fin m, L j) := by rfl

/-- Nonnegativity of `importanceWeight L σ` when all weights `L i` are nonnegative. -/
theorem importanceWeight_nonneg {m S : ℕ} {L : Fin m → ℝ} (hL : ∀ i : Fin m, 0 ≤ L i)
    (σ : Fin S → Fin m) : 0 ≤ importanceWeight L σ :=
  Finset.prod_nonneg fun r _ ↦ div_nonneg (hL (σ r)) (Finset.sum_nonneg fun j _ ↦ hL j)

/-- The importance-sampling product weights sum to `1` whenever `0 < ∑ j, L j`. -/
theorem sum_importanceWeight_eq_one_of_nonneg {m S : ℕ} {L : Fin m → ℝ}
    (hL_sum : 0 < ∑ j : Fin m, L j) :
    ∑ σ : Fin S → Fin m, importanceWeight L σ = 1 := by
  have hsingle : ∑ i : Fin m, (L i / ∑ j : Fin m, L j) = 1 := by
    rw [← Finset.sum_div, div_self hL_sum.ne']
  rw [show ∑ σ : Fin S → Fin m, importanceWeight L σ =
      ∏ _r : Fin S, ∑ i : Fin m, (L i / ∑ j : Fin m, L j) from
    (Fintype.prod_sum (fun (_ : Fin S) (i : Fin m) ↦ L i / ∑ j : Fin m, L j)).symm]
  simp [hsingle]

/-- The importance-sampling product weights sum to `1` over all `σ : Fin S → Fin m`. -/
theorem sum_importanceWeight_eq_one {m S : ℕ} (hm : 0 < m) {L : Fin m → ℝ}
    (hL : ∀ i : Fin m, 0 < L i) :
    ∑ σ : Fin S → Fin m, importanceWeight L σ = 1 :=
  sum_importanceWeight_eq_one_of_nonneg
    (Finset.sum_pos (fun j _ ↦ hL j) (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩))

/-- Importance sampling as a `Sampling m S` for nonnegative `L` with positive total weight. -/
noncomputable def importanceSamplingOfNonneg {m S : ℕ} (L : Fin m → ℝ)
    (hL_nn : ∀ i : Fin m, 0 ≤ L i) (hL_sum : 0 < ∑ j : Fin m, L j) : Sampling m S :=
  PMF.ofFintype (fun σ : Fin S → Fin m ↦ ENNReal.ofReal (importanceWeight L σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ importanceWeight_nonneg hL_nn σ),
      sum_importanceWeight_eq_one_of_nonneg hL_sum, ENNReal.ofReal_one])

/-- Importance sampling as a `Sampling m S` with i.i.d. draws proportional to `L i`. -/
noncomputable def importanceSampling {m S : ℕ} (hm : 0 < m) (L : Fin m → ℝ)
    (hL : ∀ i : Fin m, 0 < L i) : Sampling m S :=
  importanceSamplingOfNonneg L (fun i ↦ (hL i).le)
    (Finset.sum_pos (fun j _ ↦ hL j) (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩))

/-- Evaluation of `importanceSampling` at any index tuple `σ`. -/
@[simp, grind =]
theorem importanceSampling_apply {m S : ℕ} (hm : 0 < m) (L : Fin m → ℝ)
    (hL : ∀ i : Fin m, 0 < L i) (σ : Fin S → Fin m) :
    importanceSampling hm L hL σ = ENNReal.ofReal (importanceWeight L σ) := by rfl

section ImportanceIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unbiased importance-weighted minibatch estimator
`(S : ℝ)⁻¹ • ∑ r : Fin S, (avgSmoothConst L / L (σ r)) • v (σ r)`. -/
noncomputable def importanceAvg {m S : ℕ} (L : Fin m → ℝ) (v : Fin m → E)
    (σ : Fin S → Fin m) : E :=
  (S : ℝ)⁻¹ • ∑ r : Fin S, (avgSmoothConst L / L (σ r)) • v (σ r)

/-- Defining formula for `importanceAvg`. -/
theorem importanceAvg_def {m S : ℕ} (L : Fin m → ℝ) (v : Fin m → E) (σ : Fin S → Fin m) :
    importanceAvg L v σ = (S : ℝ)⁻¹ • ∑ r : Fin S, (avgSmoothConst L / L (σ r)) • v (σ r) := by rfl

/-- Unbiasedness of importance sampling when `0 ≤ L i`, `0 < ∑ j, L j`, and `L i = 0 → v i = 0`. -/
theorem importanceSampling_unbiased_of_nonneg {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {L : Fin m → ℝ}
    (hL_nn : ∀ i : Fin m, 0 ≤ L i) (hL_sum : 0 < ∑ j : Fin m, L j) (v : Fin m → E)
    (hv0 : ∀ i : Fin m, L i = 0 → v i = 0) :
    ∑ σ : Fin S → Fin m, importanceWeight L σ • importanceAvg L v σ =
      (m : ℝ)⁻¹ • ∑ i : Fin m, v i := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hq : ∑ i : Fin m, (L i / ∑ j : Fin m, L j) = 1 := by
    rw [← Finset.sum_div, div_self hL_sum.ne']
  have hpull : ∑ σ : Fin S → Fin m, importanceWeight L σ • importanceAvg L v σ =
      (S : ℝ)⁻¹ • ∑ r : Fin S, ∑ σ : Fin S → Fin m,
        importanceWeight L σ • ((avgSmoothConst L / L (σ r)) • v (σ r)) := by
    calc ∑ σ : Fin S → Fin m, importanceWeight L σ • importanceAvg L v σ
        = ∑ σ : Fin S → Fin m,
            (S : ℝ)⁻¹ • ∑ r : Fin S,
              importanceWeight L σ • ((avgSmoothConst L / L (σ r)) • v (σ r)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [importanceAvg_def, smul_comm, Finset.smul_sum]
      _ = (S : ℝ)⁻¹ • ∑ r : Fin S, ∑ σ : Fin S → Fin m,
            importanceWeight L σ • ((avgSmoothConst L / L (σ r)) • v (σ r)) := by
          rw [← Finset.smul_sum, Finset.sum_comm]
  rw [hpull]
  have hterm : ∀ r : Fin S,
      ∑ σ : Fin S → Fin m, importanceWeight L σ • ((avgSmoothConst L / L (σ r)) • v (σ r)) =
        (m : ℝ)⁻¹ • ∑ i : Fin m, v i := fun r ↦ by
    rw [show ∑ σ : Fin S → Fin m, importanceWeight L σ • ((avgSmoothConst L / L (σ r)) • v (σ r)) =
        ∑ i : Fin m, (L i / ∑ j : Fin m, L j) • ((avgSmoothConst L / L i) • v i) from
      sum_pi_prod_single hq r (fun i ↦ (avgSmoothConst L / L i) • v i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hL_nn i).eq_or_lt with h0 | hpos
    · rw [← h0, hv0 i h0.symm]; simp
    · rw [smul_smul, avgSmoothConst_def]; congr 1
      field_simp [hpos.ne', hL_sum.ne', hm_pos.ne']
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hS_pos.ne',
    one_smul]

/-- Unbiasedness of importance sampling (`0 < m`, `0 < S`, `∀ i, 0 < L i`). -/
theorem importanceSampling_unbiased {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {L : Fin m → ℝ}
    (hL : ∀ i : Fin m, 0 < L i) (v : Fin m → E) :
    ∑ σ : Fin S → Fin m, importanceWeight L σ • importanceAvg L v σ =
      (m : ℝ)⁻¹ • ∑ i : Fin m, v i :=
  importanceSampling_unbiased_of_nonneg hm hS (fun i ↦ (hL i).le)
    (Finset.sum_pos (fun j _ ↦ hL j) (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩)) v
    (fun i h0 ↦ absurd h0 (hL i).ne')

/-- Variance upper bound for importance sampling when `0 ≤ L i` and `0 < ∑ j, L j`. -/
theorem importanceSampling_variance_le_of_nonneg {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    {L : Fin m → ℝ} (hL_nn : ∀ i : Fin m, 0 ≤ L i) (hL_sum : 0 < ∑ j : Fin m, L j)
    {v : Fin m → E} {R : ℝ} (hv : ∀ i : Fin m, ‖v i‖ ≤ L i * R) :
    ∑ σ : Fin S → Fin m,
        importanceWeight L σ * ‖importanceAvg L v σ - (m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2 ≤
      (avgSmoothConst L) ^ 2 / (S : ℝ) * R ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  set q : Fin m → ℝ := fun i ↦ L i / ∑ j : Fin m, L j
  have hq : ∑ i : Fin m, q i = 1 := by simp only [q, ← Finset.sum_div, div_self hL_sum.ne']
  set vbar : E := (m : ℝ)⁻¹ • ∑ i : Fin m, v i
  set u : Fin m → E := fun i ↦ (avgSmoothConst L / L i) • v i - vbar
  have hfirst : ∑ i : Fin m, q i • ((avgSmoothConst L / L i) • v i) = vbar := by
    rw [show vbar = ∑ i : Fin m, (m : ℝ)⁻¹ • v i by rw [← Finset.smul_sum]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hL_nn i).eq_or_lt with h0 | hpos
    · have hv0 : v i = 0 := norm_le_zero_iff.1 ((hv i).trans_eq (by rw [← h0, zero_mul]))
      simp [q, ← h0, hv0]
    · rw [smul_smul, avgSmoothConst_def]; congr 1; simp only [q]
      field_simp [hpos.ne', hL_sum.ne', hm_pos.ne']
  have hu_mean : ∑ i : Fin m, q i • u i = 0 := by
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq, one_smul, hfirst,
      sub_self]
  have hdiff : ∀ σ : Fin S → Fin m,
      importanceAvg L v σ - vbar = (S : ℝ)⁻¹ • ∑ r : Fin S, u (σ r) := fun σ ↦ by
    simp only [importanceAvg_def, u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hS_pos.ne', one_smul]
  have hvar_eq : ∑ σ : Fin S → Fin m, importanceWeight L σ * ‖importanceAvg L v σ - vbar‖ ^ 2 =
      (S : ℝ)⁻¹ * ∑ i : Fin m, q i * ‖u i‖ ^ 2 := by
    simp_rw [hdiff]; exact prod_avg_variance_eq hS hq hu_mean
  have hdrop : ∑ i : Fin m, q i * ‖u i‖ ^ 2 ≤
      ∑ i : Fin m, q i * ‖(avgSmoothConst L / L i) • v i‖ ^ 2 := by
    have hcross : ∑ i : Fin m, q i * ⟪(avgSmoothConst L / L i) • v i, vbar⟫ = ‖vbar‖ ^ 2 := by
      calc ∑ i : Fin m, q i * ⟪(avgSmoothConst L / L i) • v i, vbar⟫
          = ⟪∑ i : Fin m, q i • ((avgSmoothConst L / L i) • v i), vbar⟫ := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        _ = ‖vbar‖ ^ 2 := by rw [hfirst, real_inner_self_eq_norm_sq]
    have hexp : ∑ i : Fin m, q i * ‖u i‖ ^ 2 =
        (∑ i : Fin m, q i * ‖(avgSmoothConst L / L i) • v i‖ ^ 2) - ‖vbar‖ ^ 2 := by
      calc ∑ i : Fin m, q i * ‖u i‖ ^ 2
          = ∑ i : Fin m, q i * (‖(avgSmoothConst L / L i) • v i‖ ^ 2 -
                2 * ⟪(avgSmoothConst L / L i) • v i, vbar⟫ + ‖vbar‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_sq_real]
        _ = (∑ i : Fin m, q i * ‖(avgSmoothConst L / L i) • v i‖ ^ 2) -
              2 * (∑ i : Fin m, q i * ⟪(avgSmoothConst L / L i) • v i, vbar⟫) +
              (∑ i : Fin m, q i) * ‖vbar‖ ^ 2 := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_mul]
            congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin m, q i * ‖(avgSmoothConst L / L i) • v i‖ ^ 2) - ‖vbar‖ ^ 2 := by
            rw [hcross, hq, one_mul]; ring
    linarith [sq_nonneg ‖vbar‖]
  have hpoint : ∑ i : Fin m, q i * ‖(avgSmoothConst L / L i) • v i‖ ^ 2 ≤
      (avgSmoothConst L) ^ 2 * R ^ 2 := by
    have havg_nn : 0 ≤ avgSmoothConst L := avgSmoothConst_nonneg hL_nn
    calc ∑ i : Fin m, q i * ‖(avgSmoothConst L / L i) • v i‖ ^ 2
        ≤ ∑ i : Fin m, q i * ((avgSmoothConst L) ^ 2 * R ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases (hL_nn i).eq_or_lt with h0 | hpos
          · simp [q, ← h0]
          · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hL_nn i) hL_sum.le)
            have hnorm : ‖(avgSmoothConst L / L i) • v i‖ ≤ avgSmoothConst L * R := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg havg_nn hpos.le)]
              calc avgSmoothConst L / L i * ‖v i‖
                  ≤ avgSmoothConst L / L i * (L i * R) :=
                    mul_le_mul_of_nonneg_left (hv i) (div_nonneg havg_nn hpos.le)
                _ = avgSmoothConst L * R := by field_simp [hpos.ne']
            simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (avgSmoothConst L) ^ 2 * R ^ 2 := by rw [← Finset.sum_mul, hq, one_mul]
  rw [hvar_eq]
  calc (S : ℝ)⁻¹ * ∑ i : Fin m, q i * ‖u i‖ ^ 2
      ≤ (S : ℝ)⁻¹ * ((avgSmoothConst L) ^ 2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left (hdrop.trans hpoint) (inv_nonneg.2 hS_pos.le)
    _ = (avgSmoothConst L) ^ 2 / (S : ℝ) * R ^ 2 := by ring

/-- Variance upper bound for importance sampling: if `‖v i‖ ≤ L i * R`, then the variance of
`importanceAvg L v` is at most `(avgSmoothConst L) ^ 2 / S * R ^ 2`. -/
theorem importanceSampling_variance_le {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {L : Fin m → ℝ}
    (hL : ∀ i : Fin m, 0 < L i) {v : Fin m → E} {R : ℝ}
    (hv : ∀ i : Fin m, ‖v i‖ ≤ L i * R) :
    ∑ σ : Fin S → Fin m,
        importanceWeight L σ * ‖importanceAvg L v σ - (m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2 ≤
      (avgSmoothConst L) ^ 2 / (S : ℝ) * R ^ 2 :=
  importanceSampling_variance_le_of_nonneg hm hS (fun i ↦ (hL i).le)
    (Finset.sum_pos (fun j _ ↦ hL j) (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩)) hv

end ImportanceIdentities
end ImportanceSampling
end Sampling
end Papers.arxiv_2405_15545
