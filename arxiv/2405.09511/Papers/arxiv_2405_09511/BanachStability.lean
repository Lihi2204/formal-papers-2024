module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09511.Defs
public import Papers.arxiv_2405_09511.ExchangeableBernoulli

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Mean-Square Stability of Derandomized Bagging in Banach Spaces

This module formalizes Section 5.1 and Appendix B.1 of Soloff, Barber, and Willett
(`arXiv:2405.09511`):

1. **Finite-dimensional linear approximation (`asm:banach_finite_approx`)**:
   `HasFiniteLinearApprox W K R ρ` requiring `diam(W) ≤ R` and uniform `ρ`-approximation of
   differences `w - w'` by `ℓ₁`-bounded combinations of `K` unit vectors in a Banach space.
2. **Bag cardinality conditioning & empirical inclusion rate**:
   `bagIndicator`, `bagCard`, `bagMean`, permutation symmetrization on cardinality fibers
   `setIntegral_bagIndicator_card_eq`, and empirical inclusion variance
   `integral_bagMean_sub_sq_le`.
3. **Banach-space derandomized bagging stability (`thm:banach`)**:
   `thm_banach` combining Hahn–Banach norming functionals, leave-one-out centering,
   permutation symmetry conditioning on bag cardinality, `lem_Bernoulli_exch`, discrete concave
   Jensen, and the quadratic stability bound.

## Main declarations

- `Papers.«arxiv-2405.09511».HasFiniteLinearApprox`
- `Papers.«arxiv-2405.09511».derandomizedBaggedAlgorithm`
- `Papers.«arxiv-2405.09511».bagIndicator`, `Papers.«arxiv-2405.09511».bagCard`,
  `Papers.«arxiv-2405.09511».bagMean`
- `Papers.«arxiv-2405.09511».thm_banach`

## Source correspondence

- `src/body.tex`:
  - `\label{asm:banach_finite_approx}`: `HasFiniteLinearApprox`.
  - `\label{thm:banach}`: `thm_banach`.
- `src/appendix.tex`:
  - Section B.1 proof of `thm:banach`: `thm_banach` and supporting lemmas.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09511

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Finite-Dimensional Linear Approximation (`asm:banach_finite_approx`) -/

section BanachApprox

/-- Finite-dimensional linear approximation condition (`asm:banach_finite_approx`). -/
def HasFiniteLinearApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (K : ℕ) (R ρ : ℝ) : Prop :=
  0 < R ∧ 0 ≤ ρ ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ R) ∧
    ∃ v : Fin K → E, (∀ j, ‖v j‖ = 1) ∧
      ∀ w ∈ W, ∀ w' ∈ W, ∃ t : Fin K → ℝ, (∑ j, |t j| ≤ R) ∧ ‖(w - w') - ∑ j, t j • v j‖ ≤ ρ

/-- Unfolding formula for `HasFiniteLinearApprox`. -/
lemma hasFiniteLinearApprox_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (K : ℕ) (R ρ : ℝ) :
    HasFiniteLinearApprox W K R ρ ↔
      0 < R ∧ 0 ≤ ρ ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ R) ∧
        ∃ v : Fin K → E, (∀ j, ‖v j‖ = 1) ∧
          ∀ w ∈ W, ∀ w' ∈ W, ∃ t : Fin K → ℝ, (∑ j, |t j| ≤ R) ∧ ‖(w - w') - ∑ j, t j • v j‖ ≤ ρ :=
  Iff.rfl

@[simp]
lemma hasFiniteLinearApprox_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (K : ℕ) (R ρ : ℝ) :
    HasFiniteLinearApprox W K R ρ ↔
      0 < R ∧ 0 ≤ ρ ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ R) ∧
        ∃ v : Fin K → E, (∀ j, ‖v j‖ = 1) ∧
          ∀ w ∈ W, ∀ w' ∈ W, ∃ t : Fin K → ℝ, (∑ j, |t j| ≤ R) ∧ ‖(w - w') - ∑ j, t j • v j‖ ≤ ρ :=
  Iff.rfl

/-- Derandomized bagged estimator packaged as a seed-independent `RandomizedAlgorithm`. -/
noncomputable def derandomizedBaggedAlgorithm {𝒵 E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E)
    (Q : ∀ n : ℕ, Measure (Bag (n + 1))) : RandomizedAlgorithm 𝒵 E :=
  DeterministicAlgorithm.toRandomized fun m D ↦
    match m with
    | 0 => 0
    | k + 1 => derandomizedBaggedEstimate A (Q k) D

@[simp]
lemma derandomizedBaggedAlgorithm_run_zero {𝒵 E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E)
    (Q : ∀ n : ℕ, Measure (Bag (n + 1))) (D : Fin 0 → 𝒵) (ξ : ℝ) :
    (derandomizedBaggedAlgorithm A Q).run 0 D ξ = 0 :=
  rfl

@[simp]
lemma derandomizedBaggedAlgorithm_run_succ {𝒵 E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E)
    (Q : ∀ n : ℕ, Measure (Bag (n + 1))) (k : ℕ) (D : Fin (k + 1) → 𝒵) (ξ : ℝ) :
    (derandomizedBaggedAlgorithm A Q).run (k + 1) D ξ =
      derandomizedBaggedEstimate A (Q k) D :=
  rfl

end BanachApprox

/-! ### 2. Bag Cardinality Conditioning and Main Banach-Space Theorem (`thm:banach`) -/

section BanachMain

/-- Binary inclusion indicator vector `r ↦ (𝟏{i ∈ r})_{i : Fin m}` of a resampling bag. -/
def bagIndicator {m : ℕ} (r : Bag m) : Fin m → ℝ :=
  fun i ↦ if i ∈ r then 1 else 0

/-- Number of distinct dataset indices `i : Fin m` included in bag `r`. -/
def bagCard {m : ℕ} (r : Bag m) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i ∈ r).card

/-- Empirical inclusion fraction `p̂^r = m⁻¹ ∑ i, 𝟏{i ∈ r}`. -/
noncomputable def bagMean {m : ℕ} (r : Bag m) : ℝ :=
  (bagCard r : ℝ) / (m : ℝ)

/-- Every bag in `Bag m` contains at most `m` distinct indices. -/
lemma bagCard_le {m : ℕ} (r : Bag m) : bagCard r ≤ m := by
  simpa [bagCard] using (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i ↦ i ∈ r))

/-- Relabeling a bag by a permutation preserves the number of distinct included indices. -/
lemma bagCard_map {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Bag m) :
    bagCard (r.map σ) = bagCard r := by
  refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bag.mem_map] at hi ⊢
    rcases hi with ⟨j, hj, rfl⟩; simpa using hj
  · intro _ _ _ _ h; exact σ.symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bag.mem_map] at hj ⊢
    exact ⟨σ j, ⟨j, hj, rfl⟩, by simp⟩

/-- Empirical inclusion fraction `bagMean r` equals `m⁻¹ ∑ i, bagIndicator r i`. -/
lemma bagMean_eq_sum {m : ℕ} (r : Bag m) :
    bagMean r = ((m : ℝ))⁻¹ * ∑ i : Fin m, bagIndicator r i := by
  simp [bagMean, bagCard, bagIndicator, div_eq_inv_mul]

/-- Any bag indicator with cardinality `k ≤ m` is a coordinate permutation of
`canonicalBinaryVec m k`. -/
lemma exists_perm_bagIndicator_eq {m k : ℕ} (hk : k ≤ m) (r : Bag m) (hr : bagCard r = k) :
    ∃ τ : Equiv.Perm (Fin m), ∀ i : Fin m, bagIndicator r i = canonicalBinaryVec m k (τ i) := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i ∈ r
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < k
  have hAB : A.card = B.card := hr.trans (card_fin_lt hk).symm
  have hAcBc : Aᶜ.card = Bᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hAB]
  let e₁ : {x : Fin m // x ∈ A} ≃ {x : Fin m // x ∈ B} := Finset.equivOfCardEq hAB
  let e₂ : {x : Fin m // x ∉ A} ≃ {x : Fin m // x ∉ B} :=
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm).trans
      ((Finset.equivOfCardEq hAcBc).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))
  let τ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (fun x : Fin m ↦ x ∈ A)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun x : Fin m ↦ x ∈ B)))
  refine ⟨τ, fun i ↦ ?_⟩
  by_cases hi : i ∈ A
  · have hsymm : (Equiv.sumCompl (fun x : Fin m ↦ x ∈ A)).symm i = Sum.inl ⟨i, hi⟩ := by
      simp [Equiv.sumCompl, hi]
    have hτ : τ i ∈ B := by
      have : τ i = (e₁ ⟨i, hi⟩).1 := by simp [τ, hsymm]
      rw [this]; exact (e₁ ⟨i, hi⟩).2
    have hir : i ∈ r := (Finset.mem_filter.mp hi).2
    have hτk : (τ i).val < k := (Finset.mem_filter.mp hτ).2
    simp [bagIndicator, canonicalBinaryVec_apply, hir, hτk]
  · have hsymm : (Equiv.sumCompl (fun x : Fin m ↦ x ∈ A)).symm i = Sum.inr ⟨i, hi⟩ := by
      simp [Equiv.sumCompl, hi]
    have hτ : τ i ∉ B := by
      have : τ i = (e₂ ⟨i, hi⟩).1 := by simp [τ, hsymm]
      rw [this]; exact (e₂ ⟨i, hi⟩).2
    have hir : i ∉ r := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hτk : ¬ (τ i).val < k := fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [bagIndicator, canonicalBinaryVec_apply, hir, hτk]

/-- Conditional expectation on the fiber `{r | bagCard r = k}` under a permutation-symmetric
resampling measure equals the uniform permutation average over `canonicalBinaryVec m k`. -/
lemma setIntegral_bagIndicator_card_eq {m k : ℕ} (hk : k ≤ m) {Q : Measure (Bag m)}
    [IsFiniteMeasure Q] (hsymm : ∀ σ : Equiv.Perm (Fin m), Q.map (Bag.map σ) = Q)
    (g : (Fin m → ℝ) → ℝ) :
    ∫ r in {r : Bag m | bagCard r = k}, g (bagIndicator r) ∂Q =
      Q.real {r : Bag m | bagCard r = k} *
        ((m.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin m), g (fun i ↦ canonicalBinaryVec m k (σ i))) := by
  let S : Set (Bag m) := {r : Bag m | bagCard r = k}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hint_perm : ∀ σ : Equiv.Perm (Fin m),
      ∫ r in S, g (bagIndicator r) ∂Q = ∫ r in S, g (bagIndicator (r.map σ)) ∂Q := by
    intro σ
    have hpre : (Bag.map σ) ⁻¹' S = S := by ext r; simp [S, bagCard_map]
    calc ∫ r in S, g (bagIndicator r) ∂Q
        = ∫ r in S, g (bagIndicator r) ∂(Q.map (Bag.map σ)) := by rw [hsymm σ]
      _ = ∫ r in (Bag.map σ) ⁻¹' S, g (bagIndicator (r.map σ)) ∂Q := by
          rw [setIntegral_map hS_meas (measurable_of_countable _).aestronglyMeasurable
            (measurable_of_countable _).aemeasurable]
      _ = ∫ r in S, g (bagIndicator (r.map σ)) ∂Q := by rw [hpre]
  have hint_bnd : ∀ (h : Bag m → ℝ) (C : ℝ), (∀ r, ‖h r‖ ≤ C) → IntegrableOn h S Q :=
    fun h C hC ↦ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ hC)).integrableOn
  have hperm_bnd : ∀ (σ : Equiv.Perm (Fin m)) (r : Bag m),
      ‖g (bagIndicator (r.map σ))‖ ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun x : Fin m → Bool ↦ ‖g fun i ↦ if x i then 1 else 0‖ := by
    intro σ r
    let x : Fin m → Bool := fun i ↦ decide (i ∈ r.map σ)
    have hx : (fun i ↦ if x i then (1 : ℝ) else 0) = bagIndicator (r.map σ) := by
      funext i
      by_cases hi : i ∈ r.map σ
      · simp only [x, bagIndicator, hi, decide_true, ↓reduceIte]
      · simp only [x, bagIndicator, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hx]
    exact Finset.le_sup' (fun y : Fin m → Bool ↦ ‖g fun i ↦ if y i then 1 else 0‖)
      (Finset.mem_univ x)
  have havg :
      ∫ r in S, g (bagIndicator r) ∂Q =
        ∫ r in S,
          ((m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), g (bagIndicator (r.map σ))) ∂Q := by
    have hsum_int :
        ∑ σ : Equiv.Perm (Fin m), ∫ r in S, g (bagIndicator r) ∂Q =
          ∫ r in S, ∑ σ : Equiv.Perm (Fin m), g (bagIndicator (r.map σ)) ∂Q := by
      rw [integral_finset_sum' (μ := Q.restrict S)
        (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (f := fun σ r ↦ g (bagIndicator (r.map σ))) fun σ _ ↦ hint_bnd _ _ (hperm_bnd σ)]
      exact Finset.sum_congr rfl fun σ _ ↦ hint_perm σ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hsum_int
    have hfact_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    calc ∫ r in S, g (bagIndicator r) ∂Q
        = (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * ∫ r in S, g (bagIndicator r) ∂Q) := by
          field_simp [hfact_ne]
      _ = (m.factorial : ℝ)⁻¹ *
            ∫ r in S, ∑ σ : Equiv.Perm (Fin m), g (bagIndicator (r.map σ)) ∂Q := by rw [hsum_int]
      _ = ∫ r in S,
            ((m.factorial : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin m), g (bagIndicator (r.map σ))) ∂Q := by
          rw [← integral_const_mul]
  rw [havg]
  have hcongr : Set.EqOn
      (fun r : Bag m ↦ (m.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin m), g (bagIndicator (r.map σ)))
      (fun _ : Bag m ↦ (m.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin m), g (fun i ↦ canonicalBinaryVec m k (σ i))) S := by
    intro r hr
    dsimp only
    obtain ⟨τ, hτ⟩ := exists_perm_bagIndicator_eq hk r hr
    congr 1
    refine Finset.sum_bij (fun σ _ ↦ τ * σ.symm) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective (mul_left_cancel h))
      (fun π _ ↦ ⟨(τ.symm * π).symm, Finset.mem_univ _, by ext i; simp⟩)
      fun σ _ ↦ ?_
    congr 1; funext i
    have hmem : i ∈ r.map σ ↔ σ.symm i ∈ r := by
      simp only [Bag.mem_map]
      exact ⟨fun ⟨j, hj, hσ⟩ ↦ by subst hσ; simpa using hj, fun h ↦ ⟨σ.symm i, h, by simp⟩⟩
    have hbi : bagIndicator (r.map σ) i = bagIndicator r (σ.symm i) := by simp [bagIndicator, hmem]
    rw [hbi, hτ (σ.symm i), Equiv.Perm.mul_apply]
  rw [setIntegral_congr_fun hS_meas hcongr, setIntegral_const, smul_eq_mul]

/-- Variance bound `Var(p̂^r) ≤ p (1 - p) / (n + 2)` under nonpositive pairwise inclusion
covariance. -/
lemma integral_bagMean_sub_sq_le {n : ℕ}
    {Q_full : Measure (Bag (n + 2))} {Q_loo : Measure (Bag (n + 1))}
    (hQ : IsValidResamplingPair Q_full Q_loo) :
    ∫ r : Bag (n + 2), (bagMean r - inclusionProb Q_full) ^ 2 ∂Q_full ≤
      inclusionProb Q_full * (1 - inclusionProb Q_full) / ((n + 2 : ℕ) : ℝ) := by
  let _ := hQ.isProb_full
  let m : ℕ := n + 2
  set p : ℝ := inclusionProb Q_full
  let X : Fin m → Bag m → ℝ := fun i r ↦ bagIndicator r i - p
  have hint_bnd : ∀ (h : Bag m → ℝ) (C : ℝ), (∀ r, ‖h r‖ ≤ C) → Integrable h Q_full :=
    fun h C hC ↦ Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ hC)
  have hbi_bnd : ∀ (i : Fin m) (r : Bag m), ‖bagIndicator r i‖ ≤ 1 := fun i r ↦ by
    by_cases hi : i ∈ r <;> simp [bagIndicator, hi]
  have hX_bnd : ∀ (i : Fin m) (r : Bag m), ‖X i r‖ ≤ 1 + |p| := fun i r ↦
    (norm_sub_le _ _).trans (by
      have hp : ‖p‖ = |p| := Real.norm_eq_abs p
      linarith [hbi_bnd i r])
  have hmean_i : ∀ i : Fin m, ∫ r : Bag m, bagIndicator r i ∂Q_full = p := fun i ↦ by
    have hid_ind : (fun r : Bag m ↦ bagIndicator r i) =
        {r : Bag m | i ∈ r}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext r; by_cases hi : i ∈ r <;> simp [bagIndicator, hi]
    rw [hid_ind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
      mul_one, hQ.measureReal_mem_eq_inclusionProb i]
  have hX_sq : ∀ i : Fin m, ∫ r : Bag m, X i r ^ 2 ∂Q_full = p * (1 - p) := fun i ↦ by
    have hid : (fun r : Bag m ↦ X i r ^ 2) = fun r ↦ (1 - 2 * p) * bagIndicator r i + p ^ 2 := by
      funext r
      by_cases hi : i ∈ r
      · simp [X, bagIndicator, hi]; ring
      · simp [X, bagIndicator, hi]
    rw [hid, integral_add ((hint_bnd _ 1 (hbi_bnd i)).const_mul _) (integrable_const _),
      integral_const_mul, hmean_i i, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hX_cov : ∀ i j : Fin m, i ≠ j → ∫ r : Bag m, X i r * X j r ∂Q_full ≤ 0 := by
    intro i j hij
    let Sij : Set (Bag m) := {r : Bag m | i ∈ r} ∩ {r : Bag m | j ∈ r}
    have hid : ∀ r : Bag m, X i r * X j r =
        (Sij.indicator (fun _ ↦ (1 : ℝ)) r -
          p * bagIndicator r i - p * bagIndicator r j) + p ^ 2 := by
      intro r
      by_cases hi : i ∈ r
      · by_cases hj : j ∈ r
        · simp [X, Sij, bagIndicator, hi, hj]; ring
        · simp [X, Sij, bagIndicator, hi, hj]; ring
      · by_cases hj : j ∈ r
        · simp [X, Sij, bagIndicator, hi, hj]; ring
        · simp [X, Sij, bagIndicator, hi, hj]; ring
    have h1 : Integrable (fun r : Bag m ↦ Sij.indicator (fun _ ↦ (1 : ℝ)) r) Q_full :=
      hint_bnd _ 1 fun r ↦ by by_cases hr : r ∈ Sij <;> simp [hr]
    have h2 : Integrable (fun r : Bag m ↦ p * bagIndicator r i) Q_full :=
      (hint_bnd _ 1 (hbi_bnd i)).const_mul p
    have h3 : Integrable (fun r : Bag m ↦ p * bagIndicator r j) Q_full :=
      (hint_bnd _ 1 (hbi_bnd j)).const_mul p
    have h_eq_fn : (fun r : Bag m ↦ X i r * X j r) =
        fun r ↦ Sij.indicator (fun _ ↦ (1 : ℝ)) r - p * bagIndicator r i -
          p * bagIndicator r j + p ^ 2 := funext hid
    rw [h_eq_fn,
      integral_add (f := fun r ↦ Sij.indicator (fun _ ↦ (1 : ℝ)) r - p * bagIndicator r i -
        p * bagIndicator r j) (g := fun _ ↦ p ^ 2) ((h1.sub h2).sub h3) (integrable_const _),
      integral_sub (f := fun r ↦ Sij.indicator (fun _ ↦ (1 : ℝ)) r - p * bagIndicator r i)
        (g := fun r ↦ p * bagIndicator r j) (h1.sub h2) h3,
      integral_sub (f := fun r ↦ Sij.indicator (fun _ ↦ (1 : ℝ)) r)
        (g := fun r ↦ p * bagIndicator r i) h1 h2,
      integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      integral_const_mul, integral_const_mul, hmean_i i, hmean_i j,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcov := hQ.nonpos_cov i j hij; linarith
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hdiff : ∀ r : Bag m, bagMean r - p = ((m : ℝ))⁻¹ * ∑ i : Fin m, X i r := fun r ↦ by
    rw [bagMean_eq_sum]
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]; field_simp [hm_ne]
  have hexpand : ∀ r : Bag m,
      (∑ i : Fin m, X i r) ^ 2 =
        ∑ i : Fin m, X i r ^ 2 + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, X i r * X j r := by
    intro r
    calc (∑ i : Fin m, X i r) ^ 2
        = (∑ j : Fin m, X j r) * (∑ i : Fin m, X i r) := sq _
      _ = ∑ i : Fin m, (∑ j : Fin m, X j r) * X i r := Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, (X i r ^ 2 + ∑ j ∈ Finset.univ.erase i, X j r * X i r) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ X j r) (Finset.mem_univ i),
            add_mul, Finset.sum_mul, sq]
      _ = ∑ i : Fin m, X i r ^ 2 + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, X i r * X j r := by
          rw [Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hXsq_int : ∀ i : Fin m, Integrable (fun r : Bag m ↦ X i r ^ 2) Q_full := fun i ↦
    hint_bnd _ ((1 + |p|) ^ 2) fun r ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hX_bnd i r) 2
  have hXmul_int : ∀ i j : Fin m, Integrable (fun r : Bag m ↦ X i r * X j r) Q_full :=
    fun i j ↦ hint_bnd _ ((1 + |p|) * (1 + |p|)) fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hX_bnd i r) (hX_bnd j r) (abs_nonneg _) (by positivity)
  calc ∫ r : Bag m, (bagMean r - p) ^ 2 ∂Q_full
      = (((m : ℝ))⁻¹) ^ 2 * ∫ r : Bag m, (∑ i : Fin m, X i r) ^ 2 ∂Q_full := by
        have hfun : (fun r : Bag m ↦ (bagMean r - p) ^ 2) =
            fun r ↦ (((m : ℝ))⁻¹) ^ 2 * (∑ i : Fin m, X i r) ^ 2 := by
          funext r; rw [hdiff, mul_pow]
        rw [hfun, integral_const_mul]
    _ = (((m : ℝ))⁻¹) ^ 2 *
          (∑ i : Fin m, ∫ r : Bag m, X i r ^ 2 ∂Q_full +
            ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∫ r : Bag m, X i r * X j r ∂Q_full) := by
        simp_rw [hexpand]
        rw [integral_add (integrable_finset_sum' _ _ fun i _ ↦ hXsq_int i)
            (integrable_finset_sum' _ _ fun i _ ↦
              integrable_finset_sum' _ _ fun j _ ↦ hXmul_int i j),
          integral_finset_sum' _ _ fun i _ ↦ hXsq_int i,
          integral_finset_sum' _ _ fun i _ ↦
            integrable_finset_sum' _ _ fun j _ ↦ hXmul_int i j]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ integral_finset_sum' _ _ fun j _ ↦ hXmul_int i j
    _ ≤ (((m : ℝ))⁻¹) ^ 2 * (∑ _ : Fin m, p * (1 - p) + 0) := by
        have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hX_sq i).le
        have hsum2 :
            ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∫ r : Bag m, X i r * X j r ∂Q_full ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
            hX_cov i j (Finset.ne_of_mem_erase hj).symm
        gcongr
    _ = p * (1 - p) / (m : ℝ) := by
        rw [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_ne]

/-- Concavity of `t ↦ √(c₀ * (t * (1 - t) + c₁))` on `[0, 1]` for `c₀, c₁ ≥ 0`. -/
lemma concaveOn_sqrt_quad {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ Real.sqrt (c₀ * (t * (1 - t) + c₁))) := by
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hqx : 0 ≤ c₀ * (x * (1 - x) + c₁) :=
    mul_nonneg hc₀ (add_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hc₁)
  have hqy : 0 ≤ c₀ * (y * (1 - y) + c₁) :=
    mul_nonneg hc₀ (add_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) hc₁)
  have hquad :
      a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁)) ≤
        c₀ * ((a * x + b * y) * (1 - (a * x + b * y)) + c₁) := by
    have hdiff :
        c₀ * ((a * x + b * y) * (1 - (a * x + b * y)) + c₁) -
          (a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁))) =
        c₀ * (a * b * (x - y) ^ 2) +
          c₀ * ((1 - (a + b)) * (a * x ^ 2 + b * y ^ 2 + c₁)) := by ring
    rw [← sub_nonneg, hdiff, hab, sub_self, zero_mul, mul_zero, add_zero]; positivity
  have hsq :
      (a * Real.sqrt (c₀ * (x * (1 - x) + c₁)) + b * Real.sqrt (c₀ * (y * (1 - y) + c₁))) ^ 2 ≤
        a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁)) := by
    set u := Real.sqrt (c₀ * (x * (1 - x) + c₁))
    set v := Real.sqrt (c₀ * (y * (1 - y) + c₁))
    have hu2 : u ^ 2 = c₀ * (x * (1 - x) + c₁) := Real.sq_sqrt hqx
    have hv2 : v ^ 2 = c₀ * (y * (1 - y) + c₁) := Real.sq_sqrt hqy
    have hdiff2 :
        a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁)) - (a * u + b * v) ^ 2 =
          a * b * (u - v) ^ 2 +
            (1 - (a + b)) * (a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁))) := by
      calc a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁)) - (a * u + b * v) ^ 2
          = a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 := by rw [hu2, hv2]
        _ = a * b * (u - v) ^ 2 + (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
        _ = a * b * (u - v) ^ 2 +
              (1 - (a + b)) *
                (a * (c₀ * (x * (1 - x) + c₁)) + b * (c₀ * (y * (1 - y) + c₁))) := by rw [hu2, hv2]
    rw [← sub_nonneg, hdiff2, hab, sub_self, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  exact Real.le_sqrt_of_sq_le (hsq.trans hquad)

/-- Quadratic bound `S² ≤ S * A + A² / 3` implies `S² ≤ 1.6 * A²` for `S, A ≥ 0`. -/
lemma sq_le_one_six_of_quad {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hquad : S ^ 2 ≤ S * A + A ^ 2 / 3) : S ^ 2 ≤ (1.6 : ℝ) * A ^ 2 := by
  have hcomp : (S - A / 2) ^ 2 ≤ (7 / 12 : ℝ) * A ^ 2 := by nlinarith
  have hsqrt7 : Real.sqrt (7 / 12 : ℝ) ≤ 764 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
  have hsub : S - A / 2 ≤ A * (764 / 1000 : ℝ) := by
    calc S - A / 2 ≤ Real.sqrt ((7 / 12 : ℝ) * A ^ 2) := Real.le_sqrt_of_sq_le hcomp
      _ = Real.sqrt (7 / 12 : ℝ) * A := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hA]
      _ ≤ A * (764 / 1000 : ℝ) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsqrt7 hA
  have hS_le : S ≤ A * (1264 / 1000 : ℝ) := by linarith
  calc S ^ 2 ≤ (A * (1264 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ hS hS_le 2
    _ = ((1264 / 1000 : ℝ) ^ 2) * A ^ 2 := by ring
    _ ≤ (1.6 : ℝ) * A ^ 2 := by gcongr; norm_num

private lemma derandomizedBaggedEstimate_mem_and_diff_le {𝒵 B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] (A : RandomizedAlgorithm 𝒵 B) {W : Set B}
    (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {R : ℝ} (hdiam : ∀ w ∈ W, ∀ w' ∈ W, ‖w - w'‖ ≤ R)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n)) (D : Fin (n + 2) → 𝒵) :
    (∀ r : Bag (n + 2), bagConditionalMean A D r ∈ W) ∧
    Integrable (bagConditionalMean A D) (Q (n + 1)) ∧
    derandomizedBaggedEstimate A (Q (n + 1)) D ∈ W ∧
    (∀ i : Fin (n + 2),
      ‖derandomizedBaggedEstimate A (Q (n + 1)) D -
        derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)‖ ≤ inclusionProb (Q (n + 1)) * R) := by
  let _ := hQ.isProb_loo
  let _ := hQ.isProb_full
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hrun_int : ∀ (k : ℕ) (D' : Fin k → 𝒵), Integrable (A.run k D') seedMeasure := by
    intro k D'
    refine Integrable.of_bound (A.measurable_run k D').aestronglyMeasurable (R + ‖w₀‖)
      (ae_of_all _ fun ξ ↦ ?_)
    calc ‖A.run k D' ξ‖ = ‖(A.run k D' ξ - w₀) + w₀‖ := by abel_nf
      _ ≤ ‖A.run k D' ξ - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hAW k D' ξ) w₀ hw₀]
  have hw_r_mem : ∀ r : Bag (n + 2), bagConditionalMean A D r ∈ W := fun r ↦ by
    rw [bagConditionalMean_def]
    exact hW_conv.integral_mem hW_closed
      (ae_of_all _ fun ξ ↦ hAW r.length (subsampleDataset D r) ξ)
      (hrun_int r.length (subsampleDataset D r))
  have hw_r_int : Integrable (bagConditionalMean A D) (Q (n + 1)) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (R + ‖w₀‖)
      (ae_of_all _ fun r ↦ ?_)
    calc ‖bagConditionalMean A D r‖ = ‖(bagConditionalMean A D r - w₀) + w₀‖ := by abel_nf
      _ ≤ ‖bagConditionalMean A D r - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hw_r_mem r) w₀ hw₀]
  set wHat : B := derandomizedBaggedEstimate A (Q (n + 1)) D
  have hwHat_mem : wHat ∈ W := by
    dsimp [wHat]; rw [derandomizedBaggedEstimate_def]
    exact hW_conv.integral_mem hW_closed (ae_of_all _ hw_r_mem) hw_r_int
  refine ⟨hw_r_mem, hw_r_int, hwHat_mem, fun i ↦ ?_⟩
  set wLoo : B := derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)
  have hwLoo_mem : wLoo ∈ W := by
    have hmem0 : ∀ r₀ : Bag (n + 1), bagConditionalMean A (leaveOneOut D i) r₀ ∈ W := fun r₀ ↦ by
      rw [bagConditionalMean_def]
      exact hW_conv.integral_mem hW_closed
        (ae_of_all _ fun ξ ↦ hAW r₀.length (subsampleDataset (leaveOneOut D i) r₀) ξ)
        (hrun_int r₀.length (subsampleDataset (leaveOneOut D i) r₀))
    dsimp [wLoo]; rw [derandomizedBaggedEstimate_def]
    refine hW_conv.integral_mem hW_closed (ae_of_all _ hmem0)
      (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (R + ‖w₀‖)
        (ae_of_all _ fun r₀ ↦ ?_))
    calc ‖bagConditionalMean A (leaveOneOut D i) r₀‖
        = ‖(bagConditionalMean A (leaveOneOut D i) r₀ - w₀) + w₀‖ := by abel_nf
      _ ≤ ‖bagConditionalMean A (leaveOneOut D i) r₀ - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hmem0 r₀) w₀ hw₀]
  set p : ℝ := inclusionProb (Q (n + 1))
  have hp_nonneg : 0 ≤ p := hQ.inclusionProb_nonneg
  have h1p_pos : 0 < 1 - p := hQ.one_sub_inclusionProb_pos
  let Si : Set (Bag (n + 2)) := {r | i ∈ r}
  let Sci : Set (Bag (n + 2)) := {r | i ∉ r}
  have hSci_eq : Sci = Siᶜ := by ext r; simp [Si, Sci]
  have hdecomp :
      ∫ r in Si, bagConditionalMean A D r ∂(Q (n + 1)) +
        ∫ r in Sci, bagConditionalMean A D r ∂(Q (n + 1)) = wHat := by
    rw [hSci_eq, integral_add_compl MeasurableSet.of_discrete hw_r_int,
      ← derandomizedBaggedEstimate_def]
  have hloo_eq : wLoo = (1 - p)⁻¹ • ∫ r in Sci, bagConditionalMean A D r ∂(Q (n + 1)) :=
    hQ.derandomizedBaggedEstimate_leaveOneOut_eq A D i
  by_cases hp0 : p = 0
  · have hSi_meas0 : (Q (n + 1)) Si = 0 := by
      have hr : (Q (n + 1)).real Si = 0 := by
        rw [hQ.measureReal_mem_eq_inclusionProb i]
        exact hp0
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr
    have hSi_int0 : ∫ r in Si, bagConditionalMean A D r ∂(Q (n + 1)) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hSi_meas0, integral_zero_measure]
    rw [hSi_int0, zero_add] at hdecomp
    rw [hloo_eq, hdecomp, hp0, sub_zero, inv_one, one_smul, sub_self, norm_zero, zero_mul]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
    have hSi_ne0 : (Q (n + 1)) Si ≠ 0 := fun h0 ↦ hp0 <| by
      have hr : (Q (n + 1)).real Si = 0 := by simp [measureReal_def, h0]
      rwa [hQ.measureReal_mem_eq_inclusionProb i] at hr
    let wi : B := ⨍ r in Si, bagConditionalMean A D r ∂(Q (n + 1))
    have hwi_mem : wi ∈ W := hW_conv.set_average_mem hW_closed hSi_ne0 (measure_ne_top _ _)
      (ae_of_all _ hw_r_mem) hw_r_int.integrableOn
    have hSi_int : ∫ r in Si, bagConditionalMean A D r ∂(Q (n + 1)) = p • wi := by
      dsimp [wi]
      rw [setAverage_eq, measureReal_def, ← measureReal_def,
        hQ.measureReal_mem_eq_inclusionProb i, smul_smul,
        mul_inv_cancel₀ hp_pos.ne', one_smul]
    have hSci_int : ∫ r in Sci, bagConditionalMean A D r ∂(Q (n + 1)) = (1 - p) • wLoo := by
      rw [hloo_eq, smul_smul, mul_inv_cancel₀ h1p_pos.ne', one_smul]
    have hdiff_id : wHat - wLoo = p • (wi - wLoo) := by
      have hwHat_comb : wHat = p • wi + (1 - p) • wLoo := by rw [← hdecomp, hSi_int, hSci_int]
      rw [hwHat_comb, sub_smul, one_smul, smul_sub]; abel
    rw [hdiff_id, norm_smul, Real.norm_of_nonneg hp_nonneg]
    exact mul_le_mul_of_nonneg_left (hdiam wi hwi_mem wLoo hwLoo_mem) hp_nonneg

private lemma banach_expected_sup_bound (hBarber : BarberExchangeableBernsteinBound)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n))
    (K : ℕ) (hK : 1 ≤ K) {R : ℝ}
    (d : Fin (n + 2) → ℝ) (hd_nonneg : ∀ i, 0 ≤ d i)
    (hd_le : ∀ i, d i ≤ inclusionProb (Q (n + 1)) * R)
    (a : Fin (n + 2) → Fin K → ℝ) (ha_le : ∀ i j, |a i j| ≤ 1) :
    let m : ℕ := n + 2
    let p : ℝ := inclusionProb (Q (n + 1))
    let S : ℝ := Real.sqrt (∑ i : Fin m, d i ^ 2)
    ∫ r : Bag m,
      (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - p)|) ∂(Q (n + 1)) ≤
      S * Real.sqrt
          (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
        (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K) +
        Real.sqrt (p * (1 - p)) * S := by
  intro m p S
  let _ := hQ.isProb_full
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h2K : 1 ≤ 2 * K := by omega
  have hneK : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hne2K : Nonempty (Fin (2 * K)) := ⟨⟨0, by omega⟩⟩
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ i : Fin m, d i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hp_nonneg : 0 ≤ p := hQ.inclusionProb_nonneg
  have h1p_pos : 0 < 1 - p := hQ.one_sub_inclusionProb_pos
  have hsum_d_le : ∑ i : Fin m, d i ≤ Real.sqrt (m : ℝ) * S := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← hS_sq] at hcs
    calc ∑ i : Fin m, d i ≤ Real.sqrt ((m : ℝ) * S ^ 2) := Real.le_sqrt_of_sq_le hcs
      _ = Real.sqrt (m : ℝ) * S := by rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hS_nonneg]
  have hint_bag : ∀ (h : Bag m → ℝ) (C : ℝ), (∀ r, ‖h r‖ ≤ C) → Integrable h (Q (n + 1)) :=
    fun h C hC ↦ Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ hC)
  have hsup_u_intbl : ∀ (u : Bag m → ℝ) (Cu : ℝ), (∀ r, |u r| ≤ Cu) →
      Integrable (fun r : Bag m ↦ ⨆ j : Fin K, |∑ i : Fin m, d i * a i j * u r|) (Q (n + 1)) := by
    intro u Cu hu
    refine hint_bag _ ((∑ i : Fin m, d i) * Cu) fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_trans (abs_nonneg _)
        (le_ciSup (f := fun j : Fin K ↦ |∑ i : Fin m, d i * a i j * u r|)
          (Set.toFinite _).bddAbove (⟨0, by omega⟩ : Fin K)))]
    refine ciSup_le fun j ↦ ?_
    rw [← Finset.sum_mul, abs_mul]
    refine mul_le_mul ?_ (hu r) (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦ hd_nonneg i)
    calc |∑ i : Fin m, d i * a i j| ≤ ∑ i : Fin m, |d i * a i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, d i := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hd_nonneg i)]
          exact (mul_le_mul_of_nonneg_left (ha_le i j) (hd_nonneg i)).trans (mul_one _).le
  have hbi_le1 : ∀ (r : Bag m) (i : Fin m), |bagIndicator r i| ≤ 1 := fun r i ↦ by
    unfold bagIndicator; split_ifs <;> norm_num
  have hbm_bounds : ∀ r : Bag m, 0 ≤ bagMean r ∧ bagMean r ≤ 1 := fun r ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
     (div_le_one hm_pos).mpr (by exact_mod_cast bagCard_le r)⟩
  let c2S : Fin (2 * K) → Fin m → ℝ := fun idx i ↦
    if h : idx.val < K then d i * a i ⟨idx.val, h⟩
    else -(d i * a i ⟨idx.val - K, by omega⟩)
  have hC2_bound : ∀ idx : Fin (2 * K), ∑ i : Fin m, c2S idx i ^ 2 ≤ S ^ 2 := by
    intro idx; rw [hS_sq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp [c2S]; split_ifs with h
    · have hf : a i ⟨idx.val, h⟩ ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha_le i ⟨idx.val, h⟩)
      nlinarith [sq_nonneg (d i)]
    · have hf : a i ⟨idx.val - K, by omega⟩ ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha_le i ⟨idx.val - K, by omega⟩)
      nlinarith [sq_nonneg (d i)]
  have hCInf_bound : ∀ (idx : Fin (2 * K)) (i : Fin m), |c2S idx i| ≤ p * R := by
    intro idx i; dsimp [c2S]; split_ifs with h
    · rw [abs_mul, abs_of_nonneg (hd_nonneg i)]
      exact ((mul_le_mul_of_nonneg_left (ha_le i ⟨idx.val, h⟩) (hd_nonneg i)).trans
        (mul_one _).le).trans (hd_le i)
    · rw [abs_neg, abs_mul, abs_of_nonneg (hd_nonneg i)]
      exact ((mul_le_mul_of_nonneg_left (ha_le i ⟨idx.val - K, by omega⟩)
        (hd_nonneg i)).trans (mul_one _).le).trans (hd_le i)
  have habs_eq_sup : ∀ u : Fin m → ℝ,
      (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * u i|) =
        ⨆ idx : Fin (2 * K), ∑ i : Fin m, c2S idx i * u i := by
    intro u
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun idx ↦ ?_)
    · rcases le_total 0 (∑ i : Fin m, d i * a i j * u i) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        let idx : Fin (2 * K) := ⟨j.val, by omega⟩
        have hid : ∑ i : Fin m, c2S idx i * u i = ∑ i : Fin m, d i * a i j * u i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [c2S, idx]
        rw [← hid]
        exact le_ciSup (f := fun idx' : Fin (2 * K) ↦ ∑ i : Fin m, c2S idx' i * u i)
          (Set.toFinite _).bddAbove idx
      · rw [abs_of_nonpos hneg]
        let idx : Fin (2 * K) := ⟨j.val + K, by omega⟩
        have hid : ∑ i : Fin m, c2S idx i * u i = -(∑ i : Fin m, d i * a i j * u i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnot : ¬ idx.val < K := by dsimp [idx]; omega
          simp [c2S, idx, hnot, neg_mul]
        rw [← hid]
        exact le_ciSup (f := fun idx' : Fin (2 * K) ↦ ∑ i : Fin m, c2S idx' i * u i)
          (Set.toFinite _).bddAbove idx
    · dsimp [c2S]; split_ifs with h
      · exact (le_abs_self _).trans
          (le_ciSup (f := fun j : Fin K ↦ |∑ i : Fin m, d i * a i j * u i|)
            (Set.toFinite _).bddAbove (⟨idx.val, h⟩ : Fin K))
      · have hneg : ∑ i : Fin m, -(d i * a i ⟨idx.val - K, by omega⟩) * u i =
            -(∑ i : Fin m, d i * a i ⟨idx.val - K, by omega⟩ * u i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hneg]
        exact (neg_le_abs _).trans
          (le_ciSup (f := fun j : Fin K ↦ |∑ i : Fin m, d i * a i j * u i|)
            (Set.toFinite _).bddAbove (⟨idx.val - K, by omega⟩ : Fin K))
  let g_vec : (Fin m → ℝ) → ℝ := fun b ↦
    ⨆ idx : Fin (2 * K), ∑ i : Fin m, c2S idx i * (b i - ((m : ℝ))⁻¹ * ∑ i' : Fin m, b i')
  have hfun_eq :
      (fun r : Bag m ↦
        ⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r)|) =
      fun r ↦ g_vec (bagIndicator r) := by
    funext r; rw [habs_eq_sup]; dsimp [g_vec]; simp_rw [bagMean_eq_sum]
  have hsup_indbm_int :
      Integrable (fun r : Bag m ↦
        ⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r)|) (Q (n + 1)) := by
    refine hint_bag _ ((∑ i : Fin m, d i) * 2) fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_trans (abs_nonneg _)
        (le_ciSup (f := fun j : Fin K ↦ |∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r)|)
          (Set.toFinite _).bddAbove (⟨0, by omega⟩ : Fin K)))]
    refine ciSup_le fun j ↦ ?_
    calc |∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r)|
        ≤ ∑ i : Fin m, |d i * a i j * (bagIndicator r i - bagMean r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, d i * 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hd_nonneg i)]
          have hb : |bagIndicator r i - bagMean r| ≤ 2 :=
            (abs_sub _ _).trans
              (by rw [abs_of_nonneg (hbm_bounds r).1]; linarith [hbi_le1 r i, (hbm_bounds r).2])
          calc d i * |a i j| * |bagIndicator r i - bagMean r|
              ≤ d i * 1 * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ha_le i j) (hd_nonneg i)) hb
                  (abs_nonneg _) (mul_nonneg (hd_nonneg i) zero_le_one)
            _ = d i * 2 := by ring
      _ = (∑ i : Fin m, d i) * 2 := by rw [← Finset.sum_mul]
  let Sk : ℕ → Set (Bag m) := fun k ↦ {r : Bag m | bagCard r = k}
  have hpart_univ : (Set.univ : Set (Bag m)) = ⋃ k ∈ Finset.range (m + 1), Sk k := by
    ext r
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_range, Sk, Set.mem_ofPred_eq, true_iff]
    exact ⟨bagCard r, Nat.lt_succ_of_le (bagCard_le r), rfl⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint Sk := fun k₁ _ k₂ _ hk12 ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hk12 (h1.symm.trans h2)
  have hw_nonneg : ∀ k ∈ Finset.range (m + 1), 0 ≤ (Q (n + 1)).real (Sk k) :=
    fun _ _ ↦ measureReal_nonneg
  have hw_sum : ∑ k ∈ Finset.range (m + 1), (Q (n + 1)).real (Sk k) = 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
      ← hpart_univ, probReal_univ]
  have hp_avg : ∑ k ∈ Finset.range (m + 1), (Q (n + 1)).real (Sk k) * ((k : ℝ) / (m : ℝ)) = p := by
    have hmean_int : ∫ r : Bag m, bagMean r ∂(Q (n + 1)) = p := by
      simp_rw [bagMean_eq_sum]
      rw [integral_const_mul, integral_finset_sum' _ _ fun i _ ↦
        hint_bag _ 1 fun r ↦ by rw [Real.norm_eq_abs]; exact hbi_le1 r i]
      have hi_eq : ∀ i : Fin m, ∫ r : Bag m, bagIndicator r i ∂(Q (n + 1)) = p := fun i ↦ by
        have hid_ind : (fun r : Bag m ↦ bagIndicator r i) =
            {r : Bag m | i ∈ r}.indicator (fun _ ↦ (1 : ℝ)) := by
          funext r; by_cases hi : i ∈ r <;> simp [bagIndicator, hi]
        rw [hid_ind, integral_indicator MeasurableSet.of_discrete, setIntegral_const,
          smul_eq_mul, mul_one, hQ.measureReal_mem_eq_inclusionProb i]
      simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    have hbm_intbl : Integrable (bagMean (m := m)) (Q (n + 1)) :=
      hint_bag _ 1 fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbm_bounds r).1]; exact (hbm_bounds r).2
    rw [← hmean_int, ← setIntegral_univ, hpart_univ,
      integral_biUnion_finset (Finset.range (m + 1)) (fun _ _ ↦ MeasurableSet.of_discrete)
        hdisj (fun _ _ ↦ hbm_intbl.integrableOn)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcon : Set.EqOn (bagMean (m := m)) (fun _ ↦ (k : ℝ) / (m : ℝ)) (Sk k) := fun r hr ↦ by
      have hcard : bagCard r = k := hr; simp [bagMean, hcard]
    rw [setIntegral_congr_fun MeasurableSet.of_discrete hcon, setIntegral_const, smul_eq_mul]
  have hcentered_bound :
      ∫ r : Bag m,
        (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r)|) ∂(Q (n + 1)) ≤
      S * Real.sqrt
          (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
        (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K) := by
    have hg_intbl : Integrable (fun r : Bag m ↦ g_vec (bagIndicator r)) (Q (n + 1)) := by
      rwa [← hfun_eq]
    rw [hfun_eq, ← setIntegral_univ, hpart_univ,
      integral_biUnion_finset (Finset.range (m + 1)) (fun _ _ ↦ MeasurableSet.of_discrete)
        hdisj (fun _ _ ↦ hg_intbl.integrableOn)]
    have hterm_k : ∀ k ∈ Finset.range (m + 1),
        ∫ r in Sk k, g_vec (bagIndicator r) ∂(Q (n + 1)) ≤
          (Q (n + 1)).real (Sk k) *
            (S * Real.sqrt
                (2 * (1 + etaParam m) *
                  (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) + 4 * etaParam m) *
                  Real.log (2 * K)) +
              (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K)) := by
      intro k hk_mem
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      rw [setIntegral_bagIndicator_card_eq hk_le hQ.symm g_vec]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have hvec_mean : ∀ σ : Equiv.Perm (Fin m),
          ((m : ℝ))⁻¹ * ∑ i' : Fin m, canonicalBinaryVec m k (σ i') =
            (k : ℝ) / (m : ℝ) := fun σ ↦ by
        rw [Equiv.sum_comp σ (fun i' ↦ canonicalBinaryVec m k i')]
        simp [canonicalBinaryVec_apply, card_fin_lt hk_le, div_eq_inv_mul, mul_comm]
      have hg_rew :
          (m.factorial : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin m), g_vec (fun i ↦ canonicalBinaryVec m k (σ i)) =
          (m.factorial : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin m),
              ⨆ idx : Fin (2 * K),
                ∑ i : Fin m, c2S idx i * (canonicalBinaryVec m k (σ i) - (k : ℝ) / (m : ℝ)) := by
        congr 2; ext σ; dsimp [g_vec]
        have hm := hvec_mean σ
        simp only [canonicalBinaryVec_apply] at hm
        rw [hm]
      rw [hg_rew]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        lem_Bernoulli_exch hBarber hm2 hk_le h2K c2S hS_nonneg hC2_bound hCInf_bound
    have hlog2K_nonneg : 0 ≤ Real.log (2 * K) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * K))
    have hconc := concaveOn_sqrt_quad
      (c₀ := 2 * (1 + etaParam m) * Real.log (2 * K)) (c₁ := 4 * etaParam m)
      (mul_nonneg (by linarith [etaParam_pos hm2]) hlog2K_nonneg)
      (by linarith [etaParam_pos hm2])
    have hjen := hconc.le_map_sum hw_nonneg hw_sum fun k hk_mem ↦
      ⟨div_nonneg (Nat.cast_nonneg k) hm_pos.le,
       (div_le_one hm_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem))⟩
    simp only [smul_eq_mul] at hjen
    rw [hp_avg] at hjen
    calc ∑ k ∈ Finset.range (m + 1), ∫ r in Sk k, g_vec (bagIndicator r) ∂(Q (n + 1))
        ≤ ∑ k ∈ Finset.range (m + 1),
            (Q (n + 1)).real (Sk k) *
              (S * Real.sqrt
                  (2 * (1 + etaParam m) *
                    (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) + 4 * etaParam m) *
                    Real.log (2 * K)) +
                (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K)) :=
          Finset.sum_le_sum hterm_k
      _ = S * ∑ k ∈ Finset.range (m + 1),
              (Q (n + 1)).real (Sk k) *
                Real.sqrt
                  (2 * (1 + etaParam m) *
                    (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) + 4 * etaParam m) *
                    Real.log (2 * K)) +
            (∑ k ∈ Finset.range (m + 1), (Q (n + 1)).real (Sk k)) *
              ((2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          · rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ S * Real.sqrt
              (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
            (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K) := by
          rw [hw_sum, one_mul]
          have hjen' :
              ∑ k ∈ Finset.range (m + 1),
                (Q (n + 1)).real (Sk k) *
                  Real.sqrt
                    (2 * (1 + etaParam m) *
                      (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) + 4 * etaParam m) *
                      Real.log (2 * K)) ≤
              Real.sqrt
                (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) := by
            have h_eq1 :
                (fun k : ℕ ↦ (Q (n + 1)).real (Sk k) *
                  Real.sqrt
                    (2 * (1 + etaParam m) *
                      (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) + 4 * etaParam m) *
                      Real.log (2 * K))) =
                fun k : ℕ ↦ (Q (n + 1)).real (Sk k) *
                  Real.sqrt
                    (2 * (1 + etaParam m) * Real.log (2 * K) *
                      (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ)) + 4 * etaParam m)) := by
              funext k; congr 2; ring
            have h_eq2 :
                2 * (1 + etaParam m) * Real.log (2 * K) * (p * (1 - p) + 4 * etaParam m) =
                  2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K) := by
              ring
            rw [h_eq1, ← h_eq2]
            exact hjen
          gcongr
  have hmean_intbl : Integrable (fun r : Bag m ↦ |bagMean r - p|) (Q (n + 1)) :=
    hint_bag _ (1 + |p|) fun r ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (hbm_bounds r).1]; linarith [(hbm_bounds r).2])
  have hmean_term_bound :
      ∫ r : Bag m, (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagMean r - p)|) ∂(Q (n + 1)) ≤
        Real.sqrt (p * (1 - p)) * S := by
    have hpt : ∀ r : Bag m,
        (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagMean r - p)|) ≤
          (∑ i : Fin m, d i) * |bagMean r - p| := fun r ↦ ciSup_le fun j ↦ by
      rw [← Finset.sum_mul, abs_mul]; gcongr
      calc |∑ i : Fin m, d i * a i j| ≤ ∑ i : Fin m, |d i * a i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, d i := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hd_nonneg i)]
            exact (mul_le_mul_of_nonneg_left (ha_le i j) (hd_nonneg i)).trans (mul_one _).le
    have hvar := integral_bagMean_sub_sq_le hQ
    have hL1_le_L2 :
        ∫ r : Bag m, |bagMean r - p| ∂(Q (n + 1)) ≤ Real.sqrt (p * (1 - p) / (m : ℝ)) := by
      set μ : ℝ := ∫ r : Bag m, |bagMean r - p| ∂(Q (n + 1))
      have hsq_nonneg : 0 ≤ ∫ r : Bag m, (|bagMean r - p| - μ) ^ 2 ∂(Q (n + 1)) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_μ :
          ∫ r : Bag m, (|bagMean r - p| - μ) ^ 2 ∂(Q (n + 1)) =
            ∫ r : Bag m, (bagMean r - p) ^ 2 ∂(Q (n + 1)) - μ ^ 2 := by
        have hid : (fun r : Bag m ↦ (|bagMean r - p| - μ) ^ 2) =
            ((fun r ↦ (bagMean r - p) ^ 2) - (fun r ↦ 2 * μ * |bagMean r - p|)) +
              (fun _ ↦ μ ^ 2) := by
          funext r
          have hsq : |bagMean r - p| ^ 2 = (bagMean r - p) ^ 2 := sq_abs _
          dsimp
          rw [sub_sq, hsq]
          ring
        have hsq_int : Integrable (fun r : Bag m ↦ (bagMean r - p) ^ 2) (Q (n + 1)) :=
          hint_bag _ ((1 + |p|) ^ 2) fun r ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            have habs : |bagMean r - p| ≤ 1 + |p| :=
              (abs_sub _ _).trans
                (by rw [abs_of_nonneg (hbm_bounds r).1]; linarith [(hbm_bounds r).2])
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [hid]
        change ∫ r : Bag m, ((bagMean r - p) ^ 2 - 2 * μ * |bagMean r - p| + μ ^ 2) ∂(Q (n + 1)) = _
        rw [integral_add (f := fun r ↦ (bagMean r - p) ^ 2 - 2 * μ * |bagMean r - p|)
            (g := fun _ ↦ μ ^ 2) (hsq_int.sub (hmean_intbl.const_mul (2 * μ)))
            (integrable_const _),
          integral_sub hsq_int (hmean_intbl.const_mul (2 * μ)), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
        dsimp [μ]
        ring
      exact Real.le_sqrt_of_sq_le (by linarith)
    calc ∫ r : Bag m, (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagMean r - p)|) ∂(Q (n + 1))
        ≤ ∫ r : Bag m, (∑ i : Fin m, d i) * |bagMean r - p| ∂(Q (n + 1)) :=
          integral_mono (hsup_u_intbl _ (1 + |p|) fun r ↦
            (abs_sub _ _).trans
              (by rw [abs_of_nonneg (hbm_bounds r).1]; linarith [(hbm_bounds r).2]))
            (hmean_intbl.const_mul _) hpt
      _ = (∑ i : Fin m, d i) * ∫ r : Bag m, |bagMean r - p| ∂(Q (n + 1)) := integral_const_mul _ _
      _ ≤ (Real.sqrt (m : ℝ) * S) * Real.sqrt (p * (1 - p) / (m : ℝ)) := by gcongr
      _ = Real.sqrt (p * (1 - p)) * S := by
          rw [Real.sqrt_div (mul_nonneg hp_nonneg h1p_pos.le)]
          have hsqrt_m_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          field_simp [hsqrt_m_ne]
  have hsup_indp_int :
      Integrable (fun r : Bag m ↦
        ⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - p)|) (Q (n + 1)) := by
    refine hint_bag _ ((∑ i : Fin m, d i) * (1 + |p|)) fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_trans (abs_nonneg _)
        (le_ciSup (f := fun j : Fin K ↦ |∑ i : Fin m, d i * a i j * (bagIndicator r i - p)|)
          (Set.toFinite _).bddAbove (⟨0, by omega⟩ : Fin K)))]
    refine ciSup_le fun j ↦ ?_
    calc |∑ i : Fin m, d i * a i j * (bagIndicator r i - p)|
        ≤ ∑ i : Fin m, |d i * a i j * (bagIndicator r i - p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, d i * (1 + |p|) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hd_nonneg i)]
          have hb : |bagIndicator r i - p| ≤ 1 + |p| :=
            (abs_sub _ _).trans (by linarith [hbi_le1 r i])
          calc d i * |a i j| * |bagIndicator r i - p|
              ≤ d i * 1 * (1 + |p|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ha_le i j) (hd_nonneg i)) hb
                  (abs_nonneg _) (mul_nonneg (hd_nonneg i) zero_le_one)
            _ = d i * (1 + |p|) := by ring
      _ = (∑ i : Fin m, d i) * (1 + |p|) := by rw [← Finset.sum_mul]
  have hsup_bm_int := hsup_u_intbl (fun r ↦ bagMean r - p) (1 + |p|) fun r ↦
    (abs_sub _ _).trans (by rw [abs_of_nonneg (hbm_bounds r).1]; linarith [(hbm_bounds r).2])
  have hsup_tri :
      ∫ r : Bag m,
        (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - p)|) ∂(Q (n + 1)) ≤
      ∫ r : Bag m,
        (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r)|) ∂(Q (n + 1)) +
      ∫ r : Bag m,
        (⨆ j : Fin K, |∑ i : Fin m, d i * a i j * (bagMean r - p)|) ∂(Q (n + 1)) := by
    rw [← integral_add hsup_indbm_int hsup_bm_int]
    refine integral_mono hsup_indp_int (hsup_indbm_int.add hsup_bm_int) fun r ↦ ciSup_le fun j ↦ ?_
    have hsum_split :
        ∑ i : Fin m, d i * a i j * (bagIndicator r i - p) =
          ∑ i : Fin m, d i * a i j * (bagIndicator r i - bagMean r) +
            ∑ i : Fin m, d i * a i j * (bagMean r - p) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_split]
    exact (abs_add_le _ _).trans (add_le_add
      (le_ciSup (f := fun j' : Fin K ↦ |∑ i : Fin m, d i * a i j' * (bagIndicator r i - bagMean r)|)
        (Set.toFinite _).bddAbove j)
      (le_ciSup (f := fun j' : Fin K ↦ |∑ i : Fin m, d i * a i j' * (bagMean r - p)|)
        (Set.toFinite _).bddAbove j))
  exact hsup_tri.trans (add_le_add hcentered_bound hmean_term_bound)

/-- Main Banach-space stability theorem (`thm:banach`): under `HasFiniteLinearApprox W K R ρ`
(`1 ≤ K`) on a nonempty closed convex subset `W` of a separable Banach space `B`, derandomized
bagging with a valid resampling pair `(𝒬_{n+2}, 𝒬_{n+1})` satisfies mean-square stability at
sample size `n + 2`. -/
theorem thm_banach (hBarber : BarberExchangeableBernsteinBound)
    {𝒵 B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (A : RandomizedAlgorithm 𝒵 B) {W : Set B}
    (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {K : ℕ} (hK : 1 ≤ K) {R ρ : ℝ} (happrox : HasFiniteLinearApprox W K R ρ)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n)) :
    let p : ℝ := inclusionProb (Q (n + 1))
    HasMeanSquareStability (derandomizedBaggedAlgorithm A Q) (n + 1)
      ((1.6 : ℝ) *
        (R * Real.sqrt
            ((2 * (1 + etaParam (n + 2)) * Real.log (2 * K) / ((n + 2 : ℕ) : ℝ)) *
              (p / (1 - p) + 4 * etaParam (n + 2) / (1 - p) ^ 2)) +
          R * Real.sqrt ((1 / ((n + 2 : ℕ) : ℝ)) * (p / (1 - p))) +
          2 * ρ * p) ^ 2) := by
  intro p D
  let _ := hQ.isProb_full
  let m : ℕ := n + 2
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rcases happrox with ⟨hR_pos, hρ_nonneg, hdiam, v, hv_norm, hv_approx⟩
  obtain ⟨hw_r_mem, hw_r_int, hwHat_mem, hw_diff_le⟩ :=
    derandomizedBaggedEstimate_mem_and_diff_le A hW_ne hW_closed hW_conv hAW hdiam n hQ D
  obtain ⟨w₀, hw₀⟩ := hW_ne
  set wHat : B := derandomizedBaggedEstimate A (Q (n + 1)) D
  set wLoo : Fin m → B := fun i ↦ derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)
  have hp_nonneg : 0 ≤ p := hQ.inclusionProb_nonneg
  have h1p_pos : 0 < 1 - p := hQ.one_sub_inclusionProb_pos
  have h1p_ne : 1 - p ≠ 0 := h1p_pos.ne'
  have hex_dual : ∀ i : Fin m,
      ∃ g : StrongDual ℝ B, ‖g‖ ≤ 1 ∧ g (wHat - wLoo i) = ‖wHat - wLoo i‖ :=
    fun i ↦ exists_dual_vector'' (𝕜 := ℝ) (wHat - wLoo i)
  choose fHat hfHat_norm hfHat_val using hex_dual
  choose t_r ht_r_l1 ht_r_err using fun r : Bag m ↦
    hv_approx (bagConditionalMean A D r) (hw_r_mem r) wHat hwHat_mem
  let d : Fin m → ℝ := fun i ↦ ‖wHat - wLoo i‖
  have hd_nonneg : ∀ i : Fin m, 0 ≤ d i := fun _ ↦ norm_nonneg _
  set S : ℝ := Real.sqrt (∑ i : Fin m, d i ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ i : Fin m, d i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_d_le : ∑ i : Fin m, d i ≤ Real.sqrt (m : ℝ) * S := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← hS_sq] at hcs
    calc ∑ i : Fin m, d i ≤ Real.sqrt ((m : ℝ) * S ^ 2) := Real.le_sqrt_of_sq_le hcs
      _ = Real.sqrt (m : ℝ) * S := by rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hS_nonneg]
  have hfHat_v_le : ∀ (i : Fin m) (j : Fin K), |fHat i (v j)| ≤ 1 := fun i j ↦ by
    calc |fHat i (v j)| = ‖fHat i (v j)‖ := Real.norm_eq_abs _
      _ ≤ ‖fHat i‖ * ‖v j‖ := (fHat i).le_opNorm (v j)
      _ ≤ 1 * 1 := mul_le_mul (hfHat_norm i) (hv_norm j).le (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hint_bag : ∀ (h : Bag m → ℝ) (C : ℝ), (∀ r, ‖h r‖ ≤ C) → Integrable h (Q (n + 1)) :=
    fun h C hC ↦ Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ hC)
  have hterm_int : ∀ i : Fin m,
      Integrable (fun r : Bag m ↦
        d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p)) (Q (n + 1)) := by
    intro i; refine hint_bag _ (d i * (1 * (2 * R)) * (1 + |p|)) fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hd_nonneg i)]
    have h1 : |fHat i (bagConditionalMean A D r - wHat)| ≤ 1 * (2 * R) := by
      rw [← Real.norm_eq_abs]
      refine ((fHat i).le_opNorm _).trans (mul_le_mul (hfHat_norm i) ?_ (norm_nonneg _) zero_le_one)
      calc ‖bagConditionalMean A D r - wHat‖
          ≤ ‖bagConditionalMean A D r - w₀‖ + ‖w₀ - wHat‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖bagConditionalMean A D r - w₀‖ + ‖wHat - w₀‖ := by rw [norm_sub_rev w₀ wHat]
        _ ≤ R + R := add_le_add (hdiam _ (hw_r_mem r) w₀ hw₀) (hdiam _ hwHat_mem w₀ hw₀)
        _ = 2 * R := by ring
    have h2 : |bagIndicator r i - p| ≤ 1 + |p| := (abs_sub _ _).trans
      (by by_cases hi : i ∈ r <;> simp [bagIndicator, hi])
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (hd_nonneg i)) h2 (abs_nonneg _) (by positivity)
  have h_identity_sum :
      S ^ 2 = (1 - p)⁻¹ *
        ∫ r : Bag m,
          ∑ i : Fin m, d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p) ∂
            (Q (n + 1)) := by
    rw [hS_sq]
    have hterm_i : ∀ i : Fin m,
        d i ^ 2 = (1 - p)⁻¹ *
          ∫ r : Bag m,
            d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p) ∂
              (Q (n + 1)) := by
      intro i
      have hloo := hQ.derandomizedBaggedEstimate_sub_leaveOneOut A D i hw_r_int
      have happly := congrArg (fHat i) hloo
      have hint_smul : Integrable
          (fun r : Bag (n + 2) ↦
            ((if i ∈ r then (1 : ℝ) else 0) - p) • (bagConditionalMean A D r - wHat))
          (Q (n + 1)) := by
        refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
          ((1 + |p|) * (2 * R)) (ae_of_all _ fun r ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |((if i ∈ r then (1 : ℝ) else 0) - p)| ≤ 1 + |p| :=
          (abs_sub _ _).trans (by by_cases hi : i ∈ r <;> simp [hi])
        have h2 : ‖bagConditionalMean A D r - wHat‖ ≤ 2 * R := by
          calc ‖bagConditionalMean A D r - wHat‖
              ≤ ‖bagConditionalMean A D r - w₀‖ + ‖w₀ - wHat‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖bagConditionalMean A D r - w₀‖ + ‖wHat - w₀‖ := by rw [norm_sub_rev w₀ wHat]
            _ ≤ R + R := add_le_add (hdiam _ (hw_r_mem r) w₀ hw₀) (hdiam _ hwHat_mem w₀ hw₀)
            _ = 2 * R := by ring
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      rw [hfHat_val i] at happly
      have happly' :
          d i =
            (1 - p)⁻¹ *
              ∫ r : Bag m,
                (bagIndicator r i - p) * fHat i (bagConditionalMean A D r - wHat) ∂
                  (Q (n + 1)) := by
        change ‖wHat - wLoo i‖ = _
        have hcomm := ContinuousLinearMap.integral_comp_comm (fHat i) hint_smul
        rw [happly, map_smul, ← hcomm, smul_eq_mul]
        simp only [m, p, wHat, bagIndicator, map_smul, smul_eq_mul]
      calc d i ^ 2 = d i * d i := sq _
        _ = d i * ((1 - p)⁻¹ *
              ∫ r : Bag m,
                (bagIndicator r i - p) * fHat i (bagConditionalMean A D r - wHat) ∂
                  (Q (n + 1))) := by rw [happly']
        _ = (1 - p)⁻¹ *
              ∫ r : Bag m,
                d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p) ∂
                  (Q (n + 1)) := by
            rw [← mul_assoc, mul_comm (d i), mul_assoc, ← integral_const_mul]
            congr 2; funext r; ring
    simp_rw [hterm_i, ← Finset.mul_sum, ← integral_finset_sum' _ _ fun i _ ↦ hterm_int i]
  have hfHat_err_le : ∀ (r : Bag m) (i : Fin m),
      |fHat i (bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j * fHat i (v j)| ≤ ρ := by
    intro r i
    have hlin : fHat i (bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j * fHat i (v j) =
        fHat i ((bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j • v j) := by
      simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    rw [hlin]
    calc ‖fHat i ((bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j • v j)‖
        ≤ ‖fHat i‖ * ‖(bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j • v j‖ :=
          (fHat i).le_opNorm _
      _ ≤ 1 * ρ := mul_le_mul (hfHat_norm i) (ht_r_err r) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have hpointwise_approx : ∀ r : Bag m,
      ∑ i : Fin m, d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p) ≤
        R * (⨆ j : Fin K, |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|) +
          ρ * ∑ i : Fin m, d i * |bagIndicator r i - p| := by
    intro r
    have hsplit :
        ∑ i : Fin m, d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p) =
          ∑ j : Fin K, t_r r j * (∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)) +
            ∑ i : Fin m,
              d i * (fHat i (bagConditionalMean A D r - wHat) -
                ∑ j : Fin K, t_r r j * fHat i (v j)) *
                (bagIndicator r i - p) := by
      have hswap :
          ∑ j : Fin K, t_r r j * (∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)) =
            ∑ i : Fin m, d i * (∑ j : Fin K, t_r r j * fHat i (v j)) * (bagIndicator r i - p) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hswap, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    have hneK : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    have hfirst :
        ∑ j : Fin K, t_r r j * (∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)) ≤
          R * (⨆ j : Fin K, |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|) := by
      calc ∑ j : Fin K, t_r r j * (∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p))
          ≤ ∑ j : Fin K,
              |t_r r j| * |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)| :=
            Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ∑ j : Fin K, |t_r r j| *
              (⨆ j' : Fin K, |∑ i : Fin m, d i * fHat i (v j') * (bagIndicator r i - p)|) := by
            gcongr with j _
            exact le_ciSup
              (f := fun j' : Fin K ↦ |∑ i : Fin m, d i * fHat i (v j') * (bagIndicator r i - p)|)
              (Set.toFinite _).bddAbove j
        _ = (∑ j : Fin K, |t_r r j|) *
              (⨆ j' : Fin K, |∑ i : Fin m, d i * fHat i (v j') * (bagIndicator r i - p)|) := by
            rw [← Finset.sum_mul]
        _ ≤ R * (⨆ j' : Fin K, |∑ i : Fin m, d i * fHat i (v j') * (bagIndicator r i - p)|) := by
            gcongr
            · exact le_trans (abs_nonneg _)
                (le_ciSup
                  (f := fun j' : Fin K ↦
                    |∑ i : Fin m, d i * fHat i (v j') * (bagIndicator r i - p)|)
                  (Set.toFinite _).bddAbove (⟨0, by omega⟩ : Fin K))
            · exact ht_r_l1 r
    have hsecond :
        ∑ i : Fin m,
          d i * (fHat i (bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j * fHat i (v j)) *
            (bagIndicator r i - p) ≤
          ρ * ∑ i : Fin m, d i * |bagIndicator r i - p| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hd_nonneg i)]
      calc d i * |fHat i (bagConditionalMean A D r - wHat) - ∑ j : Fin K, t_r r j * fHat i (v j)| *
            |bagIndicator r i - p|
          ≤ d i * ρ * |bagIndicator r i - p| := by gcongr; exact hfHat_err_le r i
        _ = ρ * (d i * |bagIndicator r i - p|) := by ring
    linarith
  have habs_ind_intbl : ∀ i : Fin m,
      Integrable (fun r : Bag m ↦ |bagIndicator r i - p|) (Q (n + 1)) := fun i ↦
    hint_bag _ (1 + |p|) fun r ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by by_cases hi : i ∈ r <;> simp [bagIndicator, hi])
  have h_abs_ind_int : ∀ i : Fin m,
      ∫ r : Bag m, |bagIndicator r i - p| ∂(Q (n + 1)) = 2 * p * (1 - p) := fun i ↦ by
    let Si : Set (Bag m) := {r : Bag m | i ∈ r}
    let Sci : Set (Bag m) := {r : Bag m | i ∉ r}
    have hSci_eq : Sci = Siᶜ := by ext r; simp [Si, Sci]
    rw [← integral_add_compl MeasurableSet.of_discrete (habs_ind_intbl i)]
    · have h1 : ∫ r in Si, |bagIndicator r i - p| ∂(Q (n + 1)) = p * (1 - p) := by
        have hcon : Set.EqOn (fun r : Bag m ↦ |bagIndicator r i - p|) (fun _ ↦ 1 - p) Si :=
          fun r hr ↦ by
          have hir : i ∈ r := hr; simp [bagIndicator, hir, abs_of_nonneg h1p_pos.le]
        rw [setIntegral_congr_fun MeasurableSet.of_discrete hcon, setIntegral_const, smul_eq_mul,
          hQ.measureReal_mem_eq_inclusionProb i]
      have h2 : ∫ r in Siᶜ, |bagIndicator r i - p| ∂(Q (n + 1)) = (1 - p) * p := by
        have hcon : Set.EqOn (fun r : Bag m ↦ |bagIndicator r i - p|) (fun _ ↦ p) Siᶜ :=
          fun r hr ↦ by
          have hir : i ∉ r := hr; simp [bagIndicator, hir, abs_of_nonneg hp_nonneg]
        rw [setIntegral_congr_fun MeasurableSet.of_discrete hcon, setIntegral_const, smul_eq_mul,
          ← hSci_eq, hQ.measureReal_notMem_eq_one_sub_inclusionProb i]
      rw [h1, h2]; ring
  have hsup_indp_int :
      Integrable (fun r : Bag m ↦
        ⨆ j : Fin K, |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|) (Q (n + 1)) := by
    refine hint_bag _ ((∑ i : Fin m, d i) * (1 + |p|)) fun r ↦ ?_
    have hneK : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_trans (abs_nonneg _)
        (le_ciSup (f := fun j : Fin K ↦ |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|)
          (Set.toFinite _).bddAbove (⟨0, by omega⟩ : Fin K)))]
    refine ciSup_le fun j ↦ ?_
    calc |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|
        ≤ ∑ i : Fin m, |d i * fHat i (v j) * (bagIndicator r i - p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, d i * (1 + |p|) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hd_nonneg i)]
          have hb : |bagIndicator r i - p| ≤ 1 + |p| := (abs_sub _ _).trans
            (by by_cases hi : i ∈ r <;> simp [bagIndicator, hi])
          calc d i * |fHat i (v j)| * |bagIndicator r i - p|
              ≤ d i * 1 * (1 + |p|) := by gcongr; exact hfHat_v_le i j
            _ = d i * (1 + |p|) := by ring
      _ = (∑ i : Fin m, d i) * (1 + |p|) := by rw [← Finset.sum_mul]
  have hS_quad_raw :
      S ^ 2 ≤
        (1 - p)⁻¹ *
          (R *
              (S * Real.sqrt
                  (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
                (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K) +
                Real.sqrt (p * (1 - p)) * S) +
            ρ * (Real.sqrt (m : ℝ) * S * (2 * p * (1 - p)))) := by
    rw [h_identity_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1p_pos.le)
    have hsum_abs_int :
        Integrable (fun r : Bag m ↦ ∑ i : Fin m, d i * |bagIndicator r i - p|) (Q (n + 1)) :=
      integrable_finset_sum' _ _ fun i _ ↦ (habs_ind_intbl i).const_mul (d i)
    calc ∫ r : Bag m,
          ∑ i : Fin m, d i * fHat i (bagConditionalMean A D r - wHat) * (bagIndicator r i - p) ∂
            (Q (n + 1))
        ≤ ∫ r : Bag m,
            (R * (⨆ j : Fin K, |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|) +
              ρ * ∑ i : Fin m, d i * |bagIndicator r i - p|) ∂(Q (n + 1)) :=
          integral_mono (integrable_finset_sum' _ _ fun i _ ↦ hterm_int i)
            ((hsup_indp_int.const_mul R).add (hsum_abs_int.const_mul ρ)) hpointwise_approx
      _ = R * ∫ r : Bag m,
              (⨆ j : Fin K, |∑ i : Fin m, d i * fHat i (v j) * (bagIndicator r i - p)|) ∂
                (Q (n + 1)) +
            ρ * ∑ i : Fin m, d i * ∫ r : Bag m, |bagIndicator r i - p| ∂(Q (n + 1)) := by
          rw [integral_add (hsup_indp_int.const_mul R) (hsum_abs_int.const_mul ρ),
            integral_const_mul, integral_const_mul,
            integral_finset_sum' _ _ fun i _ ↦ (habs_ind_intbl i).const_mul (d i)]
          congr 2; refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      _ ≤ R *
              (S * Real.sqrt
                  (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
                (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K) +
                Real.sqrt (p * (1 - p)) * S) +
            ρ * (Real.sqrt (m : ℝ) * S * (2 * p * (1 - p))) := by
          have := banach_expected_sup_bound hBarber n hQ K hK d hd_nonneg hw_diff_le
            (fun i j ↦ fHat i (v j)) hfHat_v_le
          simp_rw [h_abs_ind_int, ← Finset.sum_mul]; gcongr
  set A_sum : ℝ :=
    R * (Real.sqrt
        (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) * Real.log (2 * K)) +
      Real.sqrt (p / (1 - p))) + 2 * ρ * Real.sqrt (m : ℝ) * p
  set B_sum : ℝ := R ^ 2 * (p / (1 - p)) * ((2 / 3) * (1 + etaParam m) * Real.log (2 * K))
  have h1p_div_sqrt : ∀ {x : ℝ}, 0 ≤ x → (1 - p)⁻¹ * Real.sqrt x = Real.sqrt (x / (1 - p) ^ 2) :=
    fun {x} hx ↦ by
      rw [div_eq_inv_mul, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq h1p_pos.le]
  have h1p_sqrt_1 : (1 - p)⁻¹ * Real.sqrt (p * (1 - p)) = Real.sqrt (p / (1 - p)) := by
    rw [h1p_div_sqrt (mul_nonneg hp_nonneg h1p_pos.le)]; congr 1; field_simp [h1p_ne]
  have hlog2K_nonneg : 0 ≤ Real.log (2 * K) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * K))
  have hη_pos : 0 < etaParam m := etaParam_pos hm2
  have h1p_sqrt_2 :
      (1 - p)⁻¹ *
          Real.sqrt (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) =
        Real.sqrt
          (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
            Real.log (2 * K)) := by
    rw [h1p_div_sqrt (by positivity)]; congr 1; field_simp [h1p_ne]
  have hS_quad : S ^ 2 ≤ S * A_sum + B_sum := by
    refine hS_quad_raw.trans_eq ?_; dsimp [A_sum, B_sum]
    have hdist :
        (1 - p)⁻¹ *
            (R *
                (S * Real.sqrt
                    (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
                  (2 * (p * R) / 3) * (1 + etaParam m) * Real.log (2 * K) +
                  Real.sqrt (p * (1 - p)) * S) +
              ρ * (Real.sqrt (m : ℝ) * S * (2 * p * (1 - p)))) =
          S * (R * ((1 - p)⁻¹ * Real.sqrt
                (2 * (1 + etaParam m) * (p * (1 - p) + 4 * etaParam m) * Real.log (2 * K)) +
              (1 - p)⁻¹ * Real.sqrt (p * (1 - p))) +
              ρ * Real.sqrt (m : ℝ) * (2 * p * ((1 - p)⁻¹ * (1 - p)))) +
            R ^ 2 * (p * (1 - p)⁻¹) * ((2 / 3) * (1 + etaParam m) * Real.log (2 * K)) := by ring
    rw [hdist, h1p_sqrt_1, h1p_sqrt_2, inv_mul_cancel₀ h1p_ne, mul_one, ← div_eq_mul_inv]; ring
  have hA_nonneg : 0 ≤ A_sum := by dsimp [A_sum]; positivity
  have hB_le : B_sum ≤ A_sum ^ 2 / 3 := by
    have hrad_nonneg :
        0 ≤ 2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
          Real.log (2 * K) := by positivity
    have hA_ge :
        R * Real.sqrt
            (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
              Real.log (2 * K)) ≤ A_sum := by
      dsimp [A_sum]
      have h1 : 0 ≤ R * Real.sqrt (p / (1 - p)) := by positivity
      have h2 : 0 ≤ 2 * ρ * Real.sqrt (m : ℝ) * p := by positivity
      linarith
    have hA_sq_ge :
        R ^ 2 *
            (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
              Real.log (2 * K)) ≤ A_sum ^ 2 := by
      calc R ^ 2 *
              (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
                Real.log (2 * K))
          = (R * Real.sqrt
              (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
                Real.log (2 * K))) ^ 2 := by rw [mul_pow, Real.sq_sqrt hrad_nonneg]
        _ ≤ A_sum ^ 2 := pow_le_pow_left₀ (by positivity) hA_ge 2
    have hdrop :
        3 * B_sum ≤
          R ^ 2 *
            (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
              Real.log (2 * K)) := by
      dsimp [B_sum]
      have hnonneg_extra : 0 ≤ 4 * etaParam m / (1 - p) ^ 2 := by positivity
      calc 3 * (R ^ 2 * (p / (1 - p)) * ((2 / 3) * (1 + etaParam m) * Real.log (2 * K)))
          = R ^ 2 * (2 * (1 + etaParam m) * (p / (1 - p)) * Real.log (2 * K)) := by ring
        _ ≤ R ^ 2 *
              (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
                Real.log (2 * K)) := by gcongr; linarith
    linarith
  have hS_final : S ^ 2 ≤ (1.6 : ℝ) * A_sum ^ 2 :=
    sq_le_one_six_of_quad hS_nonneg hA_nonneg (hS_quad.trans (add_le_add_right hB_le _))
  have hms_lhs :
      ((n + 1 + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1 + 1),
          ∫ ξ,
            dist ((derandomizedBaggedAlgorithm A Q).run (n + 1 + 1) D ξ)
              ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 ∂
              seedMeasure =
      S ^ 2 / (m : ℝ) := by
    have hrun1 : ∀ (i : Fin (n + 1 + 1)) (ξ : ℝ),
        dist ((derandomizedBaggedAlgorithm A Q).run (n + 1 + 1) D ξ)
          ((derandomizedBaggedAlgorithm A Q).run (n + 1) (leaveOneOut D i) ξ) ^ 2 =
        d i ^ 2 := fun i ξ ↦ by
      change dist (derandomizedBaggedEstimate A (Q (n + 1)) D)
          (derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)) ^ 2 =
        ‖wHat - wLoo i‖ ^ 2
      rw [dist_eq_norm]
    simp_rw [hrun1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hS_sq]; ring
  rw [show _ = S ^ 2 / (m : ℝ) from hms_lhs]
  have hA_div_m :
      A_sum / Real.sqrt (m : ℝ) =
        R * Real.sqrt
            ((2 * (1 + etaParam m) * Real.log (2 * K) / (m : ℝ)) *
              (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2)) +
          R * Real.sqrt ((1 / (m : ℝ)) * (p / (1 - p))) +
          2 * ρ * p := by
    have hsqrt_m_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have h1 :
        Real.sqrt
            (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
              Real.log (2 * K)) /
          Real.sqrt (m : ℝ) =
        Real.sqrt
          ((2 * (1 + etaParam m) * Real.log (2 * K) / (m : ℝ)) *
            (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2)) := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hm_ne, h1p_ne]
    have h2 :
        Real.sqrt (p / (1 - p)) / Real.sqrt (m : ℝ) =
          Real.sqrt ((1 / (m : ℝ)) * (p / (1 - p))) := by
      rw [← Real.sqrt_div (div_nonneg hp_nonneg h1p_pos.le)]; congr 1; field_simp [hm_ne, h1p_ne]
    calc A_sum / Real.sqrt (m : ℝ)
        = R * (Real.sqrt
              (2 * (1 + etaParam m) * (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2) *
                Real.log (2 * K)) /
            Real.sqrt (m : ℝ)) +
          R * (Real.sqrt (p / (1 - p)) / Real.sqrt (m : ℝ)) +
          (2 * ρ * Real.sqrt (m : ℝ) * p) / Real.sqrt (m : ℝ) := by dsimp [A_sum]; ring
      _ = R * Real.sqrt
              ((2 * (1 + etaParam m) * Real.log (2 * K) / (m : ℝ)) *
                (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2)) +
            R * Real.sqrt ((1 / (m : ℝ)) * (p / (1 - p))) +
            2 * ρ * p := by rw [h1, h2]; congr 1; field_simp [hsqrt_m_ne]
  calc S ^ 2 / (m : ℝ) ≤ ((1.6 : ℝ) * A_sum ^ 2) / (m : ℝ) := by gcongr
    _ = (1.6 : ℝ) * (A_sum / Real.sqrt (m : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hm_pos.le]; ring
    _ = (1.6 : ℝ) *
          (R * Real.sqrt
              ((2 * (1 + etaParam m) * Real.log (2 * K) / (m : ℝ)) *
                (p / (1 - p) + 4 * etaParam m / (1 - p) ^ 2)) +
            R * Real.sqrt ((1 / (m : ℝ)) * (p / (1 - p))) +
            2 * ρ * p) ^ 2 := by rw [hA_div_m]

end BanachMain

end Papers.arxiv_2405_09511
