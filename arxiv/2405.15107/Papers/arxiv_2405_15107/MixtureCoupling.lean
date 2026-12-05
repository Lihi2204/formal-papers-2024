module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2405_15107.Defs

/-!
# Adversarial Algorithm Overrides and Mixture-Measure Couplings

Adversarial base algorithm $\mathcal{A}_1$, measurable piecewise overrides, and two-component
mixture couplings for Yuetian Luo and Rina Foygel Barber, *Is Algorithmic Stability Testable? A
Unified Framework under Computational Constraints* (`arXiv:2405.15107v1`):
1. `adversarialBaseAlg` and `overrideAlg`: permutation-invariant base algorithm $\mathcal{A}_1$
   forcing leave-one-out prediction perturbations strictly above $\epsilon$, and measurable
   piecewise overrides preserving symmetry and determinism.
2. `mixtureMeasure` and `coupledMixtureMeasure`: two-component mixture distributions
   $P' = c Q + (1 - c) P$, product-measure monotonicity bounds on `testPower`, and `Bool`-coupled
   i.i.d. sampling isolating the all-`false` event and its complement.

## Main declarations

- `adversarialBaseAlg`, `adversarialBaseAlg_isSymmetric`, `adversarialBaseAlg_isDeterministic`,
  `adversarialBaseAlg_predDiff_gt_eps`, `overrideAlg`, `overrideAlg_isSymmetric`,
  `overrideAlg_isDeterministic`.
- `mixtureMeasure`, `isProbabilityMeasure_mixtureMeasure`,
  `testPower_le_inv_pow_mul_testPower_mixture`,
  `testPower_le_inv_pow_mul_testPower_mixture_of_map_fst`.
- `coupledMixtureMeasure`, `isProbabilityMeasure_coupledMixtureMeasure`,
  `pi_coupledMixtureMeasure_map_snd`, `pi_coupledMixtureMeasure_allFalse`,
  `pi_coupledMixtureMeasure_anyTrue`, `pi_coupledMixtureMeasure_anyTrue_castSucc`,
  `pi_coupledMixtureMeasure_restrict_allFalse_map_snd`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Appendix B–D and G (lines 652–676, 703–725, 749–752, 925–939): `adversarialBaseAlg`,
  `overrideAlg`, `mixtureMeasure`, `coupledMixtureMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

private lemma probMeasure_subsingleton_eq {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hs, measure_univ, measure_univ]

private lemma measure_map_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : ℝ≥0∞) (μ : Measure α) {f : α → β} (hf : Measurable f) :
    (a • μ).map f = a • (μ.map f) := by
  ext s hs
  simp [Measure.map_apply hf hs]

private lemma measure_map_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    (μ + ν).map f = μ.map f + ν.map f := by
  ext s hs
  simp [Measure.map_apply hf hs]

private lemma nnreal_smul_prod_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : ℝ≥0) (μ : Measure α) (ν : Measure β) [SigmaFinite ν] :
    (a • μ).prod (b • ν) = (a * b) • (μ.prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs, ENNReal.smul_def, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_apply, smul_eq_mul,
    lintegral_const_mul _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs,
    ENNReal.coe_mul, mul_assoc]

private lemma measure_prod_restrict_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] {E : Set α} (hE : MeasurableSet E) :
    (μ.prod ν).restrict (E ×ˢ Set.univ) = (μ.restrict E).prod ν := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.prod_apply (hs.inter (hE.prod MeasurableSet.univ)),
    Measure.prod_apply hs, ← lintegral_indicator hE]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E
  · have hpre : Prod.mk x ⁻¹' (s ∩ (E ×ˢ Set.univ)) = Prod.mk x ⁻¹' s := by
      ext y; simp [hx]
    rw [hpre, Set.indicator_of_mem hx]
  · have hpre : Prod.mk x ⁻¹' (s ∩ (E ×ˢ Set.univ)) = ∅ := by
      ext y; simp [hx]
    rw [hpre, measure_empty, Set.indicator_of_notMem hx]

private lemma pi_eval_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) (i : Fin n) {s : Set α} (hs : μ s = 0) :
    (Measure.pi (fun _ : Fin n ↦ μ)) {w : Fin n → α | w i ∈ s} = 0 := by
  have heq : {w : Fin n → α | w i ∈ s} =
      Set.univ.pi (Function.update (fun _ : Fin n ↦ Set.univ) i s) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hji : j = i
    · subst hji; simpa using h
    · simp [hji]
  rw [heq, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self, hs]

/-! ### 1. Adversarial Base Algorithm and Piecewise Overrides -/

section AdversarialAlgorithms

private theorem measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf a (Finset.mem_singleton_self a)
      · have heq : (fun ω ↦ (insert a s).sup' hs (fun i ↦ f i ω)) =
            fun ω ↦ max (f a ω) (s.sup' hs' (fun i ↦ f i ω)) := by
          ext ω; exact Finset.sup'_insert hs' (f := fun i ↦ f i ω)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a s)).max
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Adversarial base algorithm $\mathcal{A}_1$ that adds $1 + \epsilon$ to the maximum prediction
of $\mathcal{A}$ across all leave-one-out permutations of a nonempty training sample. -/
noncomputable def adversarialBaseAlg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) : Algorithm X Y where
  run
    | 0, _, _, _ => 0
    | k + 1, D, ξ, x =>
        1 + ε + Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Equiv.Perm (Fin (k + 1)) ↦ A.run k (fun i : Fin k ↦ D (σ i.castSucc)) ξ x)
  measurable_run
    | 0 => measurable_const
    | k + 1 => by
        refine measurable_const.add (measurable_finset_sup' Finset.univ_nonempty fun σ _ ↦ ?_)
        let g : (Fin (k + 1) → X × Y) × Set.Icc (0 : ℝ) 1 × X → (Fin k → X × Y) :=
          fun p i ↦ p.1 (σ i.castSucc)
        have hg : Measurable g := Measurable.of_eval fun i : Fin k ↦
          (measurable_pi_apply (σ i.castSucc)).comp measurable_fst
        exact (A.measurable_run k).comp (hg.prodMk measurable_snd)

@[simp] theorem adversarialBaseAlg_run_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) (D : Fin 0 → X × Y) (ξ : Set.Icc (0 : ℝ) 1) (x : X) :
    (adversarialBaseAlg A ε).run 0 D ξ x = 0 := rfl

@[simp] theorem adversarialBaseAlg_run_succ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) (k : ℕ) (D : Fin (k + 1) → X × Y)
    (ξ : Set.Icc (0 : ℝ) 1) (x : X) :
    (adversarialBaseAlg A ε).run (k + 1) D ξ x =
      1 + ε + Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin (k + 1)) ↦ A.run k (fun i : Fin k ↦ D (σ i.castSucc)) ξ x) := rfl

/-- The adversarial base algorithm $\mathcal{A}_1$ is symmetric in the training sample for any
underlying algorithm $\mathcal{A}$. -/
theorem adversarialBaseAlg_isSymmetric {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) : (adversarialBaseAlg A ε).IsSymmetric := by
  intro m D τ ξ
  rcases m with _ | k
  · rfl
  · funext x
    simp only [adversarialBaseAlg_run_succ, Function.comp_apply]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      exact Finset.le_sup'
        (fun σ' : Equiv.Perm (Fin (k + 1)) ↦ A.run k (fun i : Fin k ↦ D (σ' i.castSucc)) ξ x)
        (Finset.mem_univ (τ * σ))
    · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      have hrew : (fun i : Fin k ↦ D (σ i.castSucc)) =
          fun i : Fin k ↦ D (τ ((τ⁻¹ * σ) i.castSucc)) := by
        funext i; simp [Equiv.Perm.mul_apply]
      rw [hrew]
      exact Finset.le_sup'
        (fun σ' : Equiv.Perm (Fin (k + 1)) ↦ A.run k (fun i : Fin k ↦ D (τ (σ' i.castSucc))) ξ x)
        (Finset.mem_univ (τ⁻¹ * σ))

/-- If $\mathcal{A}$ is deterministic, then $\mathcal{A}_1$ is also deterministic. -/
theorem adversarialBaseAlg_isDeterministic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Algorithm X Y} (hA : A.IsDeterministic) (ε : ℝ) :
    (adversarialBaseAlg A ε).IsDeterministic := by
  intro m D ξ₁ ξ₂
  rcases m with _ | k
  · rfl
  · funext x
    simp only [adversarialBaseAlg_run_succ]
    congr 2
    funext σ
    exact congrFun (hA k (fun i : Fin k ↦ D (σ i.castSucc)) ξ₁ ξ₂) x

/-- Whenever an algorithm $\mathcal{A}'$ agrees with $\mathcal{A}$ on the $(n - 1)$-prefix of
$D$, evaluating $\mathcal{A}_1$ on the $n$-prefix produces a prediction difference strictly
greater than $\epsilon$. -/
theorem adversarialBaseAlg_predDiff_gt_eps {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) {D : Fin (n + 1) → X × Y}
    {ξ : Set.Icc (0 : ℝ) 1} {x : X} {A' : Algorithm X Y}
    (hagree : A'.run (n - 1) (trainPrefixPred hn D) ξ x =
      A.run (n - 1) (trainPrefixPred hn D) ξ x) :
    ε < |(adversarialBaseAlg A ε).run n (trainPrefixN n D) ξ x -
      A'.run (n - 1) (trainPrefixPred hn D) ξ x| := by
  rcases n with _ | k
  · omega
  · have hprefix : (fun i : Fin k ↦
        trainPrefixN (k + 1) D ((1 : Equiv.Perm (Fin (k + 1))) i.castSucc)) =
        trainPrefixPred hn D := by
      funext i
      simp only [trainPrefixN_def, trainPrefixPred_def, Equiv.Perm.one_apply]
      congr 1
    have hsup : A.run k (trainPrefixPred hn D) ξ x ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Equiv.Perm (Fin (k + 1)) ↦
            A.run k (fun i : Fin k ↦ trainPrefixN (k + 1) D (σ i.castSucc)) ξ x) := by
      rw [← hprefix]
      exact Finset.le_sup'
        (fun σ : Equiv.Perm (Fin (k + 1)) ↦
          A.run k (fun i : Fin k ↦ trainPrefixN (k + 1) D (σ i.castSucc)) ξ x)
        (Finset.mem_univ (1 : Equiv.Perm (Fin (k + 1))))
    have hrun : 1 + ε + A'.run ((k + 1) - 1) (trainPrefixPred hn D) ξ x ≤
        (adversarialBaseAlg A ε).run (k + 1) (trainPrefixN (k + 1) D) ξ x := by
      rw [adversarialBaseAlg_run_succ]
      have hagree' : A'.run ((k + 1) - 1) (trainPrefixPred hn D) ξ x =
          A.run k (trainPrefixPred hn D) ξ x := hagree
      rw [hagree']
      linarith
    have hdiff : ε < (adversarialBaseAlg A ε).run (k + 1) (trainPrefixN (k + 1) D) ξ x -
        A'.run ((k + 1) - 1) (trainPrefixPred hn D) ξ x := by
      linarith
    exact lt_of_lt_of_le hdiff (le_abs_self _)

/-- Piecewise override of algorithm `A` by `B` on `(m, D, ξ, x)` satisfying `cond m D ξ x`. -/
noncomputable def overrideAlg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A B : Algorithm X Y)
    (cond : (m : ℕ) → (Fin m → X × Y) → Set.Icc (0 : ℝ) 1 → X → Prop)
    (hcond : ∀ m,
      MeasurableSet {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | cond m p.1 p.2.1 p.2.2}) :
    Algorithm X Y where
  run m D ξ x := by
    classical
    exact if cond m D ξ x then B.run m D ξ x else A.run m D ξ x
  measurable_run m := by
    classical
    exact (B.measurable_run m).ite (hcond m) (A.measurable_run m)

theorem overrideAlg_run_of_pos {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A B : Algorithm X Y)
    (cond : (m : ℕ) → (Fin m → X × Y) → Set.Icc (0 : ℝ) 1 → X → Prop)
    (hcond : ∀ m,
      MeasurableSet {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | cond m p.1 p.2.1 p.2.2})
    {m : ℕ} {D : Fin m → X × Y} {ξ : Set.Icc (0 : ℝ) 1} {x : X} (h : cond m D ξ x) :
    (overrideAlg A B cond hcond).run m D ξ x = B.run m D ξ x := by
  classical
  dsimp only [overrideAlg]
  split_ifs
  rfl

theorem overrideAlg_run_of_neg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A B : Algorithm X Y)
    (cond : (m : ℕ) → (Fin m → X × Y) → Set.Icc (0 : ℝ) 1 → X → Prop)
    (hcond : ∀ m,
      MeasurableSet {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | cond m p.1 p.2.1 p.2.2})
    {m : ℕ} {D : Fin m → X × Y} {ξ : Set.Icc (0 : ℝ) 1} {x : X} (h : ¬ cond m D ξ x) :
    (overrideAlg A B cond hcond).run m D ξ x = A.run m D ξ x := by
  classical
  dsimp only [overrideAlg]
  split_ifs
  rfl

/-- `overrideAlg A B cond hcond` is symmetric whenever `A` and `B` are symmetric and `cond` is
invariant under training-set permutations. -/
theorem overrideAlg_isSymmetric {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A B : Algorithm X Y} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {cond : (m : ℕ) → (Fin m → X × Y) → Set.Icc (0 : ℝ) 1 → X → Prop}
    (hcond : ∀ m,
      MeasurableSet {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | cond m p.1 p.2.1 p.2.2})
    (hperm : ∀ m D (σ : Equiv.Perm (Fin m)) ξ x, cond m (D ∘ σ) ξ x ↔ cond m D ξ x) :
    (overrideAlg A B cond hcond).IsSymmetric := by
  intro m D σ ξ
  funext x
  by_cases h : cond m D ξ x
  · rw [overrideAlg_run_of_pos _ _ _ _ ((hperm m D σ ξ x).mpr h),
      overrideAlg_run_of_pos _ _ _ _ h]
    exact congrFun (hB m D σ ξ) x
  · rw [overrideAlg_run_of_neg _ _ _ _ (mt (hperm m D σ ξ x).mp h),
      overrideAlg_run_of_neg _ _ _ _ h]
    exact congrFun (hA m D σ ξ) x

/-- `overrideAlg A B cond hcond` is deterministic whenever `A` and `B` are deterministic and
`cond` does not depend on the seed $\xi$. -/
theorem overrideAlg_isDeterministic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A B : Algorithm X Y} (hA : A.IsDeterministic) (hB : B.IsDeterministic)
    {cond : (m : ℕ) → (Fin m → X × Y) → Set.Icc (0 : ℝ) 1 → X → Prop}
    (hcond : ∀ m,
      MeasurableSet {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X | cond m p.1 p.2.1 p.2.2})
    (hdet : ∀ m D ξ₁ ξ₂ x, cond m D ξ₁ x ↔ cond m D ξ₂ x) :
    (overrideAlg A B cond hcond).IsDeterministic := by
  intro m D ξ₁ ξ₂
  funext x
  by_cases h : cond m D ξ₁ x
  · rw [overrideAlg_run_of_pos _ _ _ _ h,
      overrideAlg_run_of_pos _ _ _ _ ((hdet m D ξ₁ ξ₂ x).mp h)]
    exact congrFun (hB m D ξ₁ ξ₂) x
  · rw [overrideAlg_run_of_neg _ _ _ _ h,
      overrideAlg_run_of_neg _ _ _ _ (mt (hdet m D ξ₁ ξ₂ x).mpr h)]
    exact congrFun (hA m D ξ₁ ξ₂) x

end AdversarialAlgorithms

/-! ### 2. Mixture Distributions, Monotonicity, and `Bool`-Coupled Sampling -/

section Mixtures

/-- Two-component mixture distribution $P' = c Q + (1 - c) P$. -/
noncomputable def mixtureMeasure {Z : Type*} [MeasurableSpace Z]
    (c : ℝ) (Q P : Measure Z) : Measure Z :=
  ENNReal.ofReal c • Q + ENNReal.ofReal (1 - c) • P

theorem mixtureMeasure_def {Z : Type*} [MeasurableSpace Z] (c : ℝ) (Q P : Measure Z) :
    mixtureMeasure c Q P = ENNReal.ofReal c • Q + ENNReal.ofReal (1 - c) • P := rfl

/-- For $c \in [0, 1]$ and probability measures $Q, P$, `mixtureMeasure c Q P` is a probability
measure. -/
theorem isProbabilityMeasure_mixtureMeasure {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    IsProbabilityMeasure (mixtureMeasure c Q P) where
  measure_univ := by
    rw [mixtureMeasure_def]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hc.1 (sub_nonneg.mpr hc.2), add_sub_cancel, ENNReal.ofReal_one]

/-- First-coordinate marginal of `mixtureMeasure c Q P` on a product space. -/
theorem mixtureMeasure_map_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ) (Q P : Measure (X × Y)) :
    (mixtureMeasure c Q P).map Prod.fst =
      mixtureMeasure c (Q.map Prod.fst) (P.map Prod.fst) := by
  rw [mixtureMeasure_def, measure_map_add _ _ measurable_fst,
    measure_map_smul _ _ measurable_fst, measure_map_smul _ _ measurable_fst, mixtureMeasure_def]

/-- If $Q$ and $P$ share the same first-coordinate marginal, then `mixtureMeasure c Q P` also
preserves that marginal for every $c \in [0, 1]$. -/
theorem mixtureMeasure_map_fst_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) {Q P : Measure (X × Y)}
    (hfst : Q.map Prod.fst = P.map Prod.fst) :
    (mixtureMeasure c Q P).map Prod.fst = P.map Prod.fst := by
  rw [mixtureMeasure_map_fst, hfst, mixtureMeasure_def, ← add_smul,
    ← ENNReal.ofReal_add hc.1 (sub_nonneg.mpr hc.2), add_sub_cancel, ENNReal.ofReal_one, one_smul]

/-- Monotonicity of product measures under componentwise measure inequalities. -/
theorem measure_prod_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} [SigmaFinite μ₂] [SigmaFinite ν₂]
    (h₁ : μ₁ ≤ ν₁) (h₂ : μ₂ ≤ ν₂) : μ₁.prod μ₂ ≤ ν₁.prod ν₂ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.prod_apply hs, Measure.prod_apply hs]
  refine (lintegral_mono fun x ↦ h₂ (Prod.mk x ⁻¹' s)).trans ?_
  exact lintegral_mono' h₁ le_rfl

/-- Monotonicity of i.i.d. finite product measures `Measure.pi (fun _ : Fin m ↦ P)` in `P`. -/
theorem measure_pi_const_mono {α : Type*} [MeasurableSpace α] (m : ℕ)
    {P P' : Measure α} [SigmaFinite P] [SigmaFinite P'] (h : P ≤ P') :
    Measure.pi (fun _ : Fin m ↦ P) ≤ Measure.pi (fun _ : Fin m ↦ P') := by
  induction m with
  | zero =>
      rw [Measure.le_iff]
      intro s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
        rw [hs, Measure.pi_univ, Measure.pi_univ]
        simp
  | succ m ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
      have hmp : (Measure.pi (fun _ : Fin (m + 1) ↦ P)).map e =
          P.prod (Measure.pi (fun _ : Fin m ↦ P)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0).map_eq
      have hmp' : (Measure.pi (fun _ : Fin (m + 1) ↦ P')).map e =
          P'.prod (Measure.pi (fun _ : Fin m ↦ P')) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P') 0).map_eq
      rw [Measure.le_iff]
      intro s _
      have heq : ∀ μ : Measure (Fin (m + 1) → α), μ s = (μ.map e) (e.symm ⁻¹' s) := by
        intro μ
        rw [e.map_apply, ← Set.preimage_comp]
        congr 1
        ext x
        simp
      rw [heq _, heq _, hmp, hmp']
      exact measure_prod_mono h ih (e.symm ⁻¹' s)

/-- Pulling a nonnegative scalar factor `c : ℝ≥0` out of an $m$-fold i.i.d. product measure. -/
theorem nnreal_pow_smul_measure_pi {α : Type*} [MeasurableSpace α] (m : ℕ)
    (c : ℝ≥0) (P : Measure α) [SigmaFinite P] :
    (c ^ m) • Measure.pi (fun _ : Fin m ↦ P) = Measure.pi (fun _ : Fin m ↦ (c • P)) := by
  refine (Measure.pi_eq (μ := fun _ : Fin m ↦ (c • P)) fun s _ ↦ ?_).symm
  simp only [smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]

/-- If `c • P ≤ P'`, then `c ^ m • Measure.pi P ≤ Measure.pi P'`. -/
theorem nnreal_pow_smul_measure_pi_le {α : Type*} [MeasurableSpace α] (m : ℕ)
    {c : ℝ≥0} {P P' : Measure α} [SigmaFinite P] [SigmaFinite P'] (h : c • P ≤ P') :
    (c ^ m) • Measure.pi (fun _ : Fin m ↦ P) ≤ Measure.pi (fun _ : Fin m ↦ P') := by
  rw [nnreal_pow_smul_measure_pi]
  exact measure_pi_const_mono m h

private lemma testPower_le_of_nnreal_testMeasure_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {P P' : Measure (X × Y)} [IsProbabilityMeasure P']
    {q : ℝ≥0} (hq : 0 < q) (k N_ℓ N_u : ℕ)
    (hle : (q ^ k) • testMeasure P N_ℓ N_u ≤ testMeasure P' N_ℓ N_u) :
    testPower T A P N_ℓ N_u ≤ ((q : ℝ) ^ k)⁻¹ * testPower T A P' N_ℓ N_u := by
  have hmeas := hle {ω | T.output A ω = true}
  have hreal : (q : ℝ) ^ k * testPower T A P N_ℓ N_u ≤ testPower T A P' N_ℓ N_u := by
    rw [testPower_def, testPower_def, Measure.real_def, Measure.real_def]
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) hmeas
    simpa [ENNReal.smul_def, ENNReal.toReal_mul] using htr
  exact (le_inv_mul_iff₀ (pow_pos hq k)).mpr hreal

/-- Likelihood-ratio bound comparing `testPower` under $P$ to `testPower` under the mixture
$P' = c Q + (1 - c) P$, with exponent $N_\ell + N_u$. -/
theorem testPower_le_inv_pow_mul_testPower_mixture {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (Q P : Measure (X × Y))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      ((1 - c) ^ (N_ℓ + N_u))⁻¹ * testPower T A (mixtureMeasure c Q P) N_ℓ N_u := by
  have hP' : IsProbabilityMeasure (mixtureMeasure c Q P) :=
    isProbabilityMeasure_mixtureMeasure ⟨hc0, hc1.le⟩ Q P
  let q : ℝ≥0 := ⟨1 - c, sub_nonneg.mpr hc1.le⟩
  have hq : 0 < q := sub_pos.mpr hc1
  have hq_eq : (q : ℝ≥0∞) = ENNReal.ofReal (1 - c) := (ENNReal.ofReal_eq_coe_nnreal _).symm
  have hle : q • P ≤ mixtureMeasure c Q P := by
    rw [mixtureMeasure_def, ENNReal.smul_def, hq_eq]
    exact le_add_of_nonneg_left (Measure.zero_le _)
  have hle_fst : q • (P.map Prod.fst) ≤ (mixtureMeasure c Q P).map Prod.fst := by
    rw [ENNReal.smul_def, ← measure_map_smul _ _ measurable_fst, ← ENNReal.smul_def]
    exact Measure.map_mono hle measurable_fst
  let μ_rand := unitUniform.prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniform))
  have h2' : (q ^ N_u) • ((Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)).prod μ_rand) ≤
      (Measure.pi (fun _ : Fin N_u ↦ (mixtureMeasure c Q P).map Prod.fst)).prod μ_rand := by
    have heq := nnreal_smul_prod_smul (q ^ N_u) 1
      (Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)) μ_rand
    rw [mul_one, one_smul] at heq
    rw [← heq]
    exact measure_prod_mono (nnreal_pow_smul_measure_pi_le N_u hle_fst) le_rfl
  have htm : (q ^ (N_ℓ + N_u)) • testMeasure P N_ℓ N_u ≤
      testMeasure (mixtureMeasure c Q P) N_ℓ N_u := by
    rw [testMeasure_def, testMeasure_def, pow_add, ← nnreal_smul_prod_smul]
    exact measure_prod_mono (nnreal_pow_smul_measure_pi_le N_ℓ hle) h2'
  exact testPower_le_of_nnreal_testMeasure_le T A hq (N_ℓ + N_u) N_ℓ N_u htm

/-- Likelihood-ratio bound comparing `testPower` under $P$ to `testPower` under
$P' = c Q + (1 - c) P$ when $Q$ and $P$ have the same first-coordinate marginal, tightening the
exponent to $N_\ell$. -/
theorem testPower_le_inv_pow_mul_testPower_mixture_of_map_fst {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {Q P : Measure (X × Y)}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfst : Q.map Prod.fst = P.map Prod.fst) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      ((1 - c) ^ N_ℓ)⁻¹ * testPower T A (mixtureMeasure c Q P) N_ℓ N_u := by
  have hP' : IsProbabilityMeasure (mixtureMeasure c Q P) :=
    isProbabilityMeasure_mixtureMeasure ⟨hc0, hc1.le⟩ Q P
  let q : ℝ≥0 := ⟨1 - c, sub_nonneg.mpr hc1.le⟩
  have hq : 0 < q := sub_pos.mpr hc1
  have hq_eq : (q : ℝ≥0∞) = ENNReal.ofReal (1 - c) := (ENNReal.ofReal_eq_coe_nnreal _).symm
  have hle : q • P ≤ mixtureMeasure c Q P := by
    rw [mixtureMeasure_def, ENNReal.smul_def, hq_eq]
    exact le_add_of_nonneg_left (Measure.zero_le _)
  let μ_rand := unitUniform.prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniform))
  have htm : (q ^ N_ℓ) • testMeasure P N_ℓ N_u ≤
      testMeasure (mixtureMeasure c Q P) N_ℓ N_u := by
    rw [testMeasure_def, testMeasure_def, mixtureMeasure_map_fst_eq ⟨hc0, hc1.le⟩ hfst]
    have heq := nnreal_smul_prod_smul (q ^ N_ℓ) 1
      (Measure.pi (fun _ : Fin N_ℓ ↦ P))
      ((Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)).prod μ_rand)
    rw [mul_one, one_smul] at heq
    rw [← heq]
    exact measure_prod_mono (nnreal_pow_smul_measure_pi_le N_ℓ hle) le_rfl
  exact testPower_le_of_nnreal_testMeasure_le T A hq N_ℓ N_ℓ N_u htm

/-- Coupled `Bool × Z` mixture measure recording which mixture component generated each draw. -/
noncomputable def coupledMixtureMeasure {Z : Type*} [MeasurableSpace Z]
    (c : ℝ) (Q P : Measure Z) : Measure (Bool × Z) :=
  ENNReal.ofReal c • (Measure.dirac true).prod Q +
    ENNReal.ofReal (1 - c) • (Measure.dirac false).prod P

theorem coupledMixtureMeasure_def {Z : Type*} [MeasurableSpace Z] (c : ℝ) (Q P : Measure Z) :
    coupledMixtureMeasure c Q P =
      ENNReal.ofReal c • (Measure.dirac true).prod Q +
        ENNReal.ofReal (1 - c) • (Measure.dirac false).prod P := rfl

/-- For $c \in [0, 1]$ and probability measures $Q, P$, `coupledMixtureMeasure c Q P` is a
probability measure. -/
theorem isProbabilityMeasure_coupledMixtureMeasure {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    IsProbabilityMeasure (coupledMixtureMeasure c Q P) where
  measure_univ := by
    rw [coupledMixtureMeasure_def, ← Set.univ_prod_univ]
    simp only [add_apply, smul_apply, Measure.prod_prod, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hc.1 (sub_nonneg.mpr hc.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Measure of a `{true} ×ˢ s` rectangle under `coupledMixtureMeasure c Q P`. -/
theorem coupledMixtureMeasure_apply_true_prod {Z : Type*} [MeasurableSpace Z]
    (c : ℝ) (Q P : Measure Z) [SFinite Q] [SFinite P] (s : Set Z) :
    coupledMixtureMeasure c Q P ({true} ×ˢ s) = ENNReal.ofReal c * Q s := by
  rw [coupledMixtureMeasure_def]
  simp

/-- Measure of a `{false} ×ˢ s` rectangle under `coupledMixtureMeasure c Q P`. -/
theorem coupledMixtureMeasure_apply_false_prod {Z : Type*} [MeasurableSpace Z]
    (c : ℝ) (Q P : Measure Z) [SFinite Q] [SFinite P] (s : Set Z) :
    coupledMixtureMeasure c Q P ({false} ×ˢ s) = ENNReal.ofReal (1 - c) * P s := by
  rw [coupledMixtureMeasure_def]
  simp

/-- Marginalizing `coupledMixtureMeasure c Q P` onto `Z` yields `mixtureMeasure c Q P`. -/
theorem coupledMixtureMeasure_map_snd {Z : Type*} [MeasurableSpace Z]
    (c : ℝ) (Q P : Measure Z) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    (coupledMixtureMeasure c Q P).map Prod.snd = mixtureMeasure c Q P := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, coupledMixtureMeasure_def, mixtureMeasure_def]
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set Bool) ×ˢ s := by ext ⟨b, z⟩; simp
  rw [hpre]
  simp

/-- Marginalizing the $m$-fold i.i.d. product of `coupledMixtureMeasure c Q P` onto `Fin m → Z`
gives the $m$-fold i.i.d. product of `mixtureMeasure c Q P`. -/
theorem pi_coupledMixtureMeasure_map_snd {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ coupledMixtureMeasure c Q P)).map (fun w i ↦ (w i).2) =
      Measure.pi (fun _ : Fin m ↦ mixtureMeasure c Q P) := by
  have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
    isProbabilityMeasure_coupledMixtureMeasure hc Q P
  have hmix : IsProbabilityMeasure (mixtureMeasure c Q P) :=
    isProbabilityMeasure_mixtureMeasure hc Q P
  have hmeas : Measurable (fun w : Fin m → Bool × Z ↦ fun i : Fin m ↦ (w i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  refine (Measure.pi_eq (μ := fun _ : Fin m ↦ mixtureMeasure c Q P) fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : Fin m → Bool × Z ↦ fun i : Fin m ↦ (w i).2) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i ↦ Prod.snd ⁻¹' (s i)) := by ext w; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply measurable_snd (hs i), coupledMixtureMeasure_map_snd]

/-- The all-`false` event under $m$ i.i.d. draws from `coupledMixtureMeasure c Q P` has measure
`ENNReal.ofReal ((1 - c) ^ m)`. -/
theorem pi_coupledMixtureMeasure_allFalse {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ coupledMixtureMeasure c Q P))
      {w : Fin m → Bool × Z | ∀ i : Fin m, (w i).1 = false} =
      ENNReal.ofReal ((1 - c) ^ m) := by
  have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
    isProbabilityMeasure_coupledMixtureMeasure hc Q P
  have heq : {w : Fin m → Bool × Z | ∀ i : Fin m, (w i).1 = false} =
      Set.univ.pi (fun _ : Fin m ↦ ({false} : Set Bool) ×ˢ Set.univ) := by ext w; simp
  rw [heq, Measure.pi_pi]
  simp only [coupledMixtureMeasure_apply_false_prod, measure_univ, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hc.2)]

/-- The event that at least one of $m$ i.i.d. draws comes from component `true` has measure
`ENNReal.ofReal (1 - (1 - c) ^ m)`. -/
theorem pi_coupledMixtureMeasure_anyTrue {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ coupledMixtureMeasure c Q P))
      {w : Fin m → Bool × Z | ∃ i : Fin m, (w i).1 = true} =
      ENNReal.ofReal (1 - (1 - c) ^ m) := by
  have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
    isProbabilityMeasure_coupledMixtureMeasure hc Q P
  have hmeas : MeasurableSet {w : Fin m → Bool × Z | ∃ i : Fin m, (w i).1 = true} := by
    have heq : {w : Fin m → Bool × Z | ∃ i : Fin m, (w i).1 = true} =
        ⋃ i : Fin m, (fun w : Fin m → Bool × Z ↦ (w i).1) ⁻¹' {true} := by ext w; simp
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true)
  have hcompl : {w : Fin m → Bool × Z | ∃ i : Fin m, (w i).1 = true}ᶜ =
      {w : Fin m → Bool × Z | ∀ i : Fin m, (w i).1 = false} := by ext w; simp
  rw [← compl_compl {w : Fin m → Bool × Z | ∃ i : Fin m, (w i).1 = true},
    measure_compl hmeas.compl (measure_ne_top _ _), measure_univ, hcompl,
    pi_coupledMixtureMeasure_allFalse hc Q P m,
    ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hc.2) m)]

/-- On $n + 1$ i.i.d. draws from `coupledMixtureMeasure c Q P`, the event that at least one of
the first $n$ draws comes from `true` has measure `ENNReal.ofReal (1 - (1 - c) ^ n)`. -/
theorem pi_coupledMixtureMeasure_anyTrue_castSucc {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ coupledMixtureMeasure c Q P))
      {w : Fin (n + 1) → Bool × Z | ∃ i : Fin n, (w i.castSucc).1 = true} =
      ENNReal.ofReal (1 - (1 - c) ^ n) := by
  have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
    isProbabilityMeasure_coupledMixtureMeasure hc Q P
  have hmeas : MeasurableSet
      {w : Fin (n + 1) → Bool × Z | ∃ i : Fin n, (w i.castSucc).1 = true} := by
    have heq : {w : Fin (n + 1) → Bool × Z | ∃ i : Fin n, (w i.castSucc).1 = true} =
        ⋃ i : Fin n, (fun w : Fin (n + 1) → Bool × Z ↦ (w i.castSucc).1) ⁻¹' {true} := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      (measurable_fst.comp (measurable_pi_apply i.castSucc)) (measurableSet_singleton true)
  have hcompl : {w : Fin (n + 1) → Bool × Z | ∃ i : Fin n, (w i.castSucc).1 = true}ᶜ =
      Set.univ.pi (Fin.lastCases Set.univ fun _ : Fin n ↦ ({false} : Set Bool) ×ˢ Set.univ) := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Bool.not_eq_true, Set.mem_pi,
      Set.mem_univ, forall_true_left]
    refine ⟨fun h j ↦ Fin.lastCases (by simp) (fun i ↦ by simp [h i]) j,
      fun h i ↦ by simpa using h i.castSucc⟩
  rw [← compl_compl {w : Fin (n + 1) → Bool × Z | ∃ i : Fin n, (w i.castSucc).1 = true},
    measure_compl hmeas.compl (measure_ne_top _ _), measure_univ, hcompl, Measure.pi_pi,
    Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, coupledMixtureMeasure_apply_false_prod,
    measure_univ, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hc.2), ← ENNReal.ofReal_one,
    ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hc.2) n)]

/-- Restricting the $m$-fold i.i.d. product of `coupledMixtureMeasure c Q P` to the all-`false`
event and projecting onto `Fin m → Z` yields `ENNReal.ofReal ((1 - c) ^ m) • Measure.pi P`. -/
theorem pi_coupledMixtureMeasure_restrict_allFalse_map_snd {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (Q P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (m : ℕ) :
    ((Measure.pi (fun _ : Fin m ↦ coupledMixtureMeasure c Q P)).restrict
        {w : Fin m → Bool × Z | ∀ i : Fin m, (w i).1 = false}).map (fun w i ↦ (w i).2) =
      ENNReal.ofReal ((1 - c) ^ m) • Measure.pi (fun _ : Fin m ↦ P) := by
  have hcoup : IsProbabilityMeasure (coupledMixtureMeasure c Q P) :=
    isProbabilityMeasure_coupledMixtureMeasure hc Q P
  have hmeas : Measurable (fun w : Fin m → Bool × Z ↦ fun i : Fin m ↦ (w i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let q : ℝ≥0 := ⟨1 - c, sub_nonneg.mpr hc.2⟩
  have hq : ENNReal.ofReal (1 - c) = (q : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
  have hpow : ENNReal.ofReal ((1 - c) ^ m) • Measure.pi (fun _ : Fin m ↦ P) =
      Measure.pi (fun _ : Fin m ↦ (q • P)) := by
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr hc.2), hq, ← ENNReal.coe_pow, ← ENNReal.smul_def,
      nnreal_pow_smul_measure_pi]
  rw [hpow]
  refine (Measure.pi_eq (μ := fun _ : Fin m ↦ (q • P)) fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    Measure.restrict_apply ((MeasurableSet.univ_pi hs).preimage hmeas)]
  have hinter : ((fun w : Fin m → Bool × Z ↦ fun i : Fin m ↦ (w i).2) ⁻¹' (Set.univ.pi s)) ∩
      {w : Fin m → Bool × Z | ∀ i : Fin m, (w i).1 = false} =
      Set.univ.pi (fun i : Fin m ↦ ({false} : Set Bool) ×ˢ s i) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun ⟨h2, h1⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
  rw [hinter, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coupledMixtureMeasure_apply_false_prod, hq]
  rfl

end Mixtures

end Papers.arxiv_2405_15107
