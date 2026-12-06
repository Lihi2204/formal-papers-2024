module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.KlAmbiguity
public import Papers.arxiv_2405_01718.PredeterminedAmbiguity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Compactness of Ambiguity Sets and History-Dependent Policy Spaces

Real-coordinate embeddings of Markov decision process transition kernels (`kernelToReal`) and
history-dependent randomized policies (`policyToReal`) into canonical $\mathbb{R}$-valued product
spaces (without introducing orphan global `TopologicalSpace` instances), together with Tychonoff
compactness proofs for `rnKernelAmbiguitySet`, `klKernelAmbiguitySet`,
`posKlKernelAmbiguitySet`, `MDP.HistoryPolicy`, and admissible history-dependent policies
`{π | MDP.IsAdmissibleHistoryPolicy avail π}` used in Section 3 of Xinyi Ni and Lifeng Lai,
*Robust Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk*
(`arXiv:2405.01718v1`).

## Main declarations

* `kernelToReal`, `kernelToReal_injective`,
  `isCompact_range_kernelToReal`,
  `isCompact_image_rnKernelAmbiguitySet`,
  `isCompact_image_klKernelAmbiguitySet`,
  `isCompact_image_posKlKernelAmbiguitySet`.
* `policyToReal`, `policyToReal_injective`,
  `isCompact_range_policyToReal`,
  `isCompact_image_admissibleHistoryPolicy`,
  `nonempty_admissibleHistoryPolicy`.

## Source correspondence

* Section 3: compact ambiguity and policy feasible sets in
  `\eqref{eq:ori_prob}`, `\eqref{eq:dual_prob}`, `\eqref{eq:single_max}`, `\eqref{eq:rn_prob}`,
  and `\eqref{eq:kl_prob}`.
-/

public section

open Filter MeasureTheory Set InformationTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

universe u

section CompactEmbeddings

private lemma continuous_finset_sum_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Real-coordinate embedding of transition kernels `Q : S → A → PMF S` into the canonical
product space `S × A × S → ℝ`. -/
noncomputable def kernelToReal {S A : Type*} (Q : S → A → PMF S) : S × A × S → ℝ :=
  fun p ↦ (Q p.1 p.2.1 p.2.2).toReal

lemma kernelToReal_def {S A : Type*} (Q : S → A → PMF S) :
    kernelToReal Q = fun p ↦ (Q p.1 p.2.1 p.2.2).toReal := by rfl

@[simp, grind =] lemma kernelToReal_apply {S A : Type*} (Q : S → A → PMF S) (x : S) (a : A)
    (x' : S) : kernelToReal Q (x, a, x') = (Q x a x').toReal := by rfl

/-- `kernelToReal` is injective. -/
theorem kernelToReal_injective {S A : Type*} :
    Function.Injective (kernelToReal (S := S) (A := A)) := by
  intro Q₁ Q₂ h
  ext x a x'
  have hx := congrFun h (x, a, x')
  simp only [kernelToReal_apply] at hx
  exact (ENNReal.toReal_eq_toReal_iff' ((Q₁ x a).apply_ne_top x')
    ((Q₂ x a).apply_ne_top x')).mp hx

/-- Compactness of the set of all transition kernels `S → A → PMF S` under `kernelToReal`. -/
theorem isCompact_range_kernelToReal {S A : Type*} [Finite S] :
    IsCompact (Set.range (kernelToReal (S := S) (A := A))) := by
  let _ : Fintype S := Fintype.ofFinite S
  have hrange : Set.range (kernelToReal (S := S) (A := A)) =
      (⋂ p : S × A × S, {f : S × A × S → ℝ | 0 ≤ f p}) ∩
        (⋂ pa : S × A, {f : S × A × S → ℝ | ∑ x' : S, f (pa.1, pa.2, x') = 1}) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨fun x a x' ↦ ENNReal.toReal_nonneg, fun x a ↦ ?_⟩
      simpa only [kernelToReal_apply, PMF.toProbDist_apply] using
        (Q x a).isProbDist_toProbDist.sum_eq_one
    · rintro ⟨hnn, hsum⟩
      have hprob : ∀ x a, IsProbDist (fun x' ↦ f (x, a, x')) :=
        fun x a ↦ ⟨fun x' ↦ hnn x a x', hsum x a⟩
      refine ⟨fun x a ↦ (hprob x a).toPMF, ?_⟩
      ext ⟨x, a, x'⟩
      rw [kernelToReal_apply]
      exact (hprob x a).toReal_toPMF_apply x'
  rw [hrange]
  refine (isCompact_univ_pi fun _ : S × A × S ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ((isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_iInter fun pa ↦ isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro f ⟨hf_nn, hf_sum⟩ ⟨x, a, x'⟩ _
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall] at hf_nn hf_sum
  refine ⟨hf_nn x a x', ?_⟩
  calc f (x, a, x')
      ≤ ∑ y' : S, f (x, a, y') :=
        Finset.single_le_sum (fun y' _ ↦ hf_nn x a y') (Finset.mem_univ x')
    _ = 1 := hf_sum x a

/-- Compactness of the Radon–Nikodym kernel ambiguity set `rnKernelAmbiguitySet P K` under
`kernelToReal`. -/
theorem isCompact_image_rnKernelAmbiguitySet {S A : Type*} [Finite S]
    (P : S → A → PMF S) (K : S → A → ℝ) :
    IsCompact (kernelToReal '' rnKernelAmbiguitySet P K) := by
  have heq : kernelToReal '' rnKernelAmbiguitySet P K =
      Set.range (kernelToReal (S := S) (A := A)) ∩
        ⋂ p : S × A × S, {f : S × A × S → ℝ | f p ≤ K p.1 p.2.1 * (P p.1 p.2.1 p.2.2).toReal} := by
    ext f
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_iInter,
      Set.mem_ofPred_eq, mem_rnKernelAmbiguitySet_iff, Prod.forall]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨⟨Q, rfl⟩, fun x a x' ↦ hQ x a x'⟩
    · rintro ⟨⟨Q, rfl⟩, hle⟩
      exact ⟨Q, fun x a x' ↦ hle x a x', rfl⟩
  rw [heq]
  exact isCompact_range_kernelToReal.inter_right
    (isClosed_iInter fun _ ↦ isClosed_le (continuous_apply _) continuous_const)

private lemma mul_log_div_eq_sub {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    q * Real.log (q / p) = q * Real.log q - q * Real.log p := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp
  · rw [Real.log_div hq_pos.ne' hp.ne', mul_sub]

/-- Compactness of the KL transition-kernel ambiguity set `klKernelAmbiguitySet P K` under
`kernelToReal`. -/
theorem isCompact_image_klKernelAmbiguitySet {S A : Type*} [Finite S]
    (P : S → A → PMF S) (K : S → A → ℝ) :
    IsCompact (kernelToReal '' klKernelAmbiguitySet P K) := by
  let _ : Fintype S := Fintype.ofFinite S
  let acSet : Set (S × A × S → ℝ) :=
    ⋂ p : S × A × S, if P p.1 p.2.1 p.2.2 = 0 then {f | f p = 0} else Set.univ
  let klSet : Set (S × A × S → ℝ) :=
    ⋂ pa : S × A, {f : S × A × S → ℝ |
      (∑ x' : S, if P pa.1 pa.2 x' = 0 then 0 else
        f (pa.1, pa.2, x') * Real.log (f (pa.1, pa.2, x')) -
          f (pa.1, pa.2, x') * Real.log (P pa.1 pa.2 x').toReal) ≤ K pa.1 pa.2}
  have heq : kernelToReal '' klKernelAmbiguitySet P K =
      Set.range (kernelToReal (S := S) (A := A)) ∩ acSet ∩ klSet := by
    ext f
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, acSet, klSet, Set.mem_iInter,
      mem_klKernelAmbiguitySet_iff_fintype, Prod.forall]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨⟨⟨Q, rfl⟩, fun x a x' ↦ ?_⟩, fun x a ↦ ?_⟩
      · split_ifs with hp0
        · simp [kernelToReal_apply, (hQ x a).1 x' hp0]
        · exact Set.mem_univ _
      · dsimp only [Set.mem_ofPred_eq]
        have hsum : (∑ x' : S, if P x a x' = 0 then 0 else
            (Q x a x').toReal * Real.log (Q x a x').toReal -
              (Q x a x').toReal * Real.log (P x a x').toReal) =
            ∑ x' : S, (Q x a x').toReal *
              Real.log ((Q x a x').toReal / (P x a x').toReal) := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          split_ifs with hp0
          · simp [(hQ x a).1 x' hp0]
          · exact (mul_log_div_eq_sub ENNReal.toReal_nonneg
              (ENNReal.toReal_pos hp0 ((P x a).apply_ne_top x'))).symm
        exact hsum ▸ (hQ x a).2
    · rintro ⟨⟨⟨Q, rfl⟩, hac⟩, hkl⟩
      refine ⟨Q, fun x a ↦ ?_, rfl⟩
      have hac' : ∀ x', P x a x' = 0 → Q x a x' = 0 := fun x' hp0 ↦ by
        have h := hac x a x'
        simp only [hp0, ↓reduceIte, Set.mem_ofPred_eq, kernelToReal_apply] at h
        exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right ((Q x a).apply_ne_top x')
      refine ⟨hac', ?_⟩
      have hsum : (∑ x' : S, (Q x a x').toReal *
            Real.log ((Q x a x').toReal / (P x a x').toReal)) =
          ∑ x' : S, if P x a x' = 0 then 0 else
            (Q x a x').toReal * Real.log (Q x a x').toReal -
              (Q x a x').toReal * Real.log (P x a x').toReal := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        split_ifs with hp0
        · simp [hac' x' hp0]
        · exact mul_log_div_eq_sub ENNReal.toReal_nonneg
            (ENNReal.toReal_pos hp0 ((P x a).apply_ne_top x'))
      exact hsum ▸ hkl x a
  rw [heq]
  have hac_closed : IsClosed acSet := isClosed_iInter fun p ↦ by
    split_ifs
    · exact isClosed_eq (continuous_apply p) continuous_const
    · exact isClosed_univ
  have hterm_cont : ∀ (pa : S × A) (x' : S), Continuous fun f : S × A × S → ℝ ↦
      if P pa.1 pa.2 x' = 0 then (0 : ℝ) else
        f (pa.1, pa.2, x') * Real.log (f (pa.1, pa.2, x')) -
          f (pa.1, pa.2, x') * Real.log (P pa.1 pa.2 x').toReal := fun pa x' ↦ by
    by_cases hp0 : P pa.1 pa.2 x' = 0
    · simp only [hp0, ↓reduceIte]; exact continuous_const
    · simp only [hp0, ↓reduceIte]
      exact (Real.continuous_mul_log.comp (continuous_apply (pa.1, pa.2, x'))).sub
        ((continuous_apply (pa.1, pa.2, x')).mul continuous_const)
  have hkl_closed : IsClosed klSet := isClosed_iInter fun pa ↦ isClosed_le
    (continuous_finset_sum_local Finset.univ fun x' _ ↦ hterm_cont pa x') continuous_const
  exact (isCompact_range_kernelToReal.inter_right hac_closed).inter_right hkl_closed

/-- Compactness of `posKlKernelAmbiguitySet P K` under `kernelToReal`. -/
theorem isCompact_image_posKlKernelAmbiguitySet {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (K : S → A → ℝ) :
    IsCompact (kernelToReal '' posKlKernelAmbiguitySet P K) := by
  let acSet : Set (S × A × S → ℝ) :=
    ⋂ p : S × A × S, if P p.1 p.2.1 p.2.2 = 0 then {f | f p = 0} else Set.univ
  let posKlSet : Set (S × A × S → ℝ) :=
    ⋂ pa : S × A, {f : S × A × S → ℝ |
      (∑ x' : S, if P pa.1 pa.2 x' = 0 then 0 else
        max (f (pa.1, pa.2, x') * Real.log (f (pa.1, pa.2, x')) -
          f (pa.1, pa.2, x') * Real.log (P pa.1 pa.2 x').toReal) 0) ≤ K pa.1 pa.2}
  have hterm_eq : ∀ {q p : ℝ}, 0 ≤ q → 0 < p →
      q * max (Real.log (q / p)) 0 = max (q * Real.log q - q * Real.log p) 0 := fun hq hp ↦ by
    rw [mul_max_of_nonneg _ _ hq, mul_zero, mul_log_div_eq_sub hq hp]
  have heq : kernelToReal '' posKlKernelAmbiguitySet P K =
      Set.range (kernelToReal (S := S) (A := A)) ∩ acSet ∩ posKlSet := by
    ext f
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, acSet, posKlSet, Set.mem_iInter,
      mem_posKlKernelAmbiguitySet_iff, Prod.forall]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨⟨⟨Q, rfl⟩, fun x a x' ↦ ?_⟩, fun x a ↦ ?_⟩
      · split_ifs with hp0
        · simp [kernelToReal_apply, (hQ x a).1 x' hp0]
        · exact Set.mem_univ _
      · dsimp only [Set.mem_ofPred_eq]
        have hsum : (∑ x' : S, if P x a x' = 0 then 0 else
            max ((Q x a x').toReal * Real.log (Q x a x').toReal -
              (Q x a x').toReal * Real.log (P x a x').toReal) 0) =
            ∑ x' : S, (Q x a x').toReal *
              max (Real.log ((Q x a x').toReal / (P x a x').toReal)) 0 := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          split_ifs with hp0
          · simp [(hQ x a).1 x' hp0]
          · exact (hterm_eq ENNReal.toReal_nonneg
              (ENNReal.toReal_pos hp0 ((P x a).apply_ne_top x'))).symm
        exact hsum ▸ (hQ x a).2
    · rintro ⟨⟨⟨Q, rfl⟩, hac⟩, hkl⟩
      refine ⟨Q, fun x a ↦ ?_, rfl⟩
      have hac' : ∀ x', P x a x' = 0 → Q x a x' = 0 := fun x' hp0 ↦ by
        have h := hac x a x'
        simp only [hp0, ↓reduceIte, Set.mem_ofPred_eq, kernelToReal_apply] at h
        exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right ((Q x a).apply_ne_top x')
      refine ⟨hac', ?_⟩
      have hsum : (∑ x' : S, (Q x a x').toReal *
            max (Real.log ((Q x a x').toReal / (P x a x').toReal)) 0) =
          ∑ x' : S, if P x a x' = 0 then 0 else
            max ((Q x a x').toReal * Real.log (Q x a x').toReal -
              (Q x a x').toReal * Real.log (P x a x').toReal) 0 := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        split_ifs with hp0
        · simp [hac' x' hp0]
        · exact hterm_eq ENNReal.toReal_nonneg
            (ENNReal.toReal_pos hp0 ((P x a).apply_ne_top x'))
      exact hsum ▸ hkl x a
  rw [heq]
  have hac_closed : IsClosed acSet := isClosed_iInter fun p ↦ by
    split_ifs
    · exact isClosed_eq (continuous_apply p) continuous_const
    · exact isClosed_univ
  have hterm_cont : ∀ (pa : S × A) (x' : S), Continuous fun f : S × A × S → ℝ ↦
      if P pa.1 pa.2 x' = 0 then (0 : ℝ) else
        max (f (pa.1, pa.2, x') * Real.log (f (pa.1, pa.2, x')) -
          f (pa.1, pa.2, x') * Real.log (P pa.1 pa.2 x').toReal) 0 := fun pa x' ↦ by
    by_cases hp0 : P pa.1 pa.2 x' = 0
    · simp only [hp0, ↓reduceIte]; exact continuous_const
    · simp only [hp0, ↓reduceIte]
      exact ((Real.continuous_mul_log.comp (continuous_apply (pa.1, pa.2, x'))).sub
        ((continuous_apply (pa.1, pa.2, x')).mul continuous_const)).max continuous_const
  have hkl_closed : IsClosed posKlSet := isClosed_iInter fun pa ↦ isClosed_le
    (continuous_finset_sum_local Finset.univ fun x' _ ↦ hterm_cont pa x') continuous_const
  exact (isCompact_range_kernelToReal.inter_right hac_closed).inter_right hkl_closed

/-- Real-coordinate embedding of history-dependent randomized policies `π : MDP.HistoryPolicy S A`
into the canonical product space `(p : Σ t : ℕ, MDP.History S A t × A) → ℝ`. -/
noncomputable def policyToReal {S A : Type u} (π : MDP.HistoryPolicy S A) :
    (Σ t : ℕ, MDP.History S A t × A) → ℝ :=
  fun p ↦ (π p.1 p.2.1 p.2.2).toReal

lemma policyToReal_def {S A : Type u} (π : MDP.HistoryPolicy S A) :
    policyToReal π = fun p ↦ (π p.1 p.2.1 p.2.2).toReal := by rfl

@[simp, grind =] lemma policyToReal_apply {S A : Type u} (π : MDP.HistoryPolicy S A) (t : ℕ)
    (h : MDP.History S A t) (a : A) : policyToReal π ⟨t, h, a⟩ = (π t h a).toReal := by rfl

/-- `policyToReal` is injective. -/
theorem policyToReal_injective {S A : Type u} :
    Function.Injective (policyToReal (S := S) (A := A)) := by
  intro π₁ π₂ h
  ext t hist a
  have hp := congrFun h ⟨t, hist, a⟩
  simp only [policyToReal_apply] at hp
  exact (ENNReal.toReal_eq_toReal_iff' ((π₁ t hist).apply_ne_top a)
    ((π₂ t hist).apply_ne_top a)).mp hp

/-- Compactness of the set of all history-dependent policies `MDP.HistoryPolicy S A` under
`policyToReal`. -/
theorem isCompact_range_policyToReal {S A : Type u} [Finite S] [Finite A] :
    IsCompact (Set.range (policyToReal (S := S) (A := A))) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype A := Fintype.ofFinite A
  have hrange : Set.range (policyToReal (S := S) (A := A)) =
      (⋂ p : Σ t : ℕ, MDP.History S A t × A, {g | 0 ≤ g p}) ∩
        (⋂ th : Σ t : ℕ, MDP.History S A t, {g | ∑ a : A, g ⟨th.1, th.2, a⟩ = 1}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Sigma.forall,
      Prod.forall]
    constructor
    · rintro ⟨π, rfl⟩
      refine ⟨fun t h a ↦ ENNReal.toReal_nonneg, fun t h ↦ ?_⟩
      simpa only [policyToReal_apply, PMF.toProbDist_apply] using
        (π t h).isProbDist_toProbDist.sum_eq_one
    · rintro ⟨hnn, hsum⟩
      have hprob : ∀ (t : ℕ) (h : MDP.History S A t), IsProbDist (fun a ↦ g ⟨t, h, a⟩) :=
        fun t h ↦ ⟨fun a ↦ hnn t h a, hsum t h⟩
      refine ⟨fun t h ↦ (hprob t h).toPMF, ?_⟩
      ext ⟨t, h, a⟩
      rw [policyToReal_apply]
      exact (hprob t h).toReal_toPMF_apply a
  rw [hrange]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ((isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_iInter fun th ↦ isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro g ⟨hg_nn, hg_sum⟩ ⟨t, h, a⟩ _
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Sigma.forall, Prod.forall] at hg_nn hg_sum
  refine ⟨hg_nn t h a, ?_⟩
  calc g ⟨t, h, a⟩
      ≤ ∑ a' : A, g ⟨t, h, a'⟩ := Finset.single_le_sum (fun a' _ ↦ hg_nn t h a') (Finset.mem_univ a)
    _ = 1 := hg_sum t h

/-- Compactness of the set of admissible history-dependent policies
`{π | MDP.IsAdmissibleHistoryPolicy avail π}` under `policyToReal`. -/
theorem isCompact_image_admissibleHistoryPolicy {S A : Type u} [Finite S] [Finite A]
    (avail : S → Set A) :
    IsCompact
      (policyToReal '' {π : MDP.HistoryPolicy S A | MDP.IsAdmissibleHistoryPolicy avail π}) := by
  classical
  let admSet : Set ((Σ t : ℕ, MDP.History S A t × A) → ℝ) :=
    ⋂ p : Σ t : ℕ, MDP.History S A t × A,
      if p.2.2 ∈ avail p.2.1.lastState then Set.univ else {g | g p = 0}
  have heq : policyToReal ''
      {π : MDP.HistoryPolicy S A | MDP.IsAdmissibleHistoryPolicy avail π} =
      Set.range (policyToReal (S := S) (A := A)) ∩ admSet := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_range,
      MDP.isAdmissibleHistoryPolicy_iff, admSet, Set.mem_iInter, Sigma.forall, Prod.forall]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨⟨π, rfl⟩, fun t h a ↦ ?_⟩
      split_ifs with ha
      · exact Set.mem_univ _
      · dsimp only [Set.mem_ofPred_eq]; rw [policyToReal_apply]
        by_contra hne
        have hpos : 0 < π t h a := pos_iff_ne_zero.mpr fun h0 ↦ hne (by simp [h0])
        exact ha (hπ t h a hpos)
    · rintro ⟨⟨π, rfl⟩, hadm⟩
      refine ⟨π, fun t h a hpos ↦ ?_, rfl⟩
      by_contra ha
      have h0 := hadm t h a
      simp only [ha, ↓reduceIte, Set.mem_ofPred_eq, policyToReal_apply] at h0
      have hπ0 : π t h a = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right ((π t h).apply_ne_top a)
      exact hpos.ne' hπ0
  rw [heq]
  exact isCompact_range_policyToReal.inter_right (isClosed_iInter fun p ↦ by
    split_ifs
    · exact isClosed_univ
    · exact isClosed_eq (continuous_apply p) continuous_const)

/-- Nonemptiness of admissible history-dependent policies whenever every state has at least one
available action. -/
theorem nonempty_admissibleHistoryPolicy {S A : Type u} (avail : S → Set A)
    (havail : ∀ x, (avail x).Nonempty) :
    {π : MDP.HistoryPolicy S A | MDP.IsAdmissibleHistoryPolicy avail π}.Nonempty := by
  choose a₀ ha₀ using havail
  refine ⟨fun _ h ↦ PMF.pure (a₀ h.lastState), ?_⟩
  rw [Set.mem_ofPred_eq, MDP.isAdmissibleHistoryPolicy_iff]
  intro t h a hpos
  rw [PMF.pure_apply] at hpos
  by_cases ha : a = a₀ h.lastState
  · exact ha ▸ ha₀ h.lastState
  · simp [ha] at hpos

end CompactEmbeddings

end Papers.arxiv_2405_01718
