module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.Defs
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Conditional Uniform Convergence and Expected Conditional Error for ERM Learners

High-probability and in-expectation bounds on the conditional generalization error
$\mathrm{err}_{P_R}(\widehat{f}_S)$ of an Empirical Risk Minimizer $\widehat{f}$ trained on an
i.i.d. sample $S \sim P^n$ from the full distribution $P$ and evaluated on the conditional
distribution $P_R = \mathrm{cond}\,P\,R$ over a measurable region $R \subseteq \mathcal{X}$ with
$P(R) \ne 0$, proved under standard Lean axioms:

1. **Subset conditioning and product decomposition on hit-set events**: partitioning
   $\mathcal{X}^n$ by the index set $I = \{i \in [n] \mid S_i \in R\} \subseteq \mathrm{Fin}\,n$,
   factoring the restricted product measure $P^n|_{E_I}$ via `Measure.restrict_pi_pi` and
   `MeasurableEquiv.piEquivPiSubtypeProd` into $P(R)^{|I|} P_R^{|I|} \otimes (P|_{R^c})^{I^c}$,
   and applying realizable VC uniform convergence fiberwise in the off-region coordinates
   $v : I^c \to \mathcal{X}$ without assuming permutation invariance of the ERM learner.
2. **Multiplicative Chernoff lower tail for region hit counts**: bounding the probability that
   fewer than $P(R) n / 2$ sample points fall into $R$ by $\exp(-P(R) n / 8)$.
3. **High-probability conditional uniform convergence**: showing that with probability at least
   $1 - \delta$ over $S \sim P^n$,
   $$\mathrm{err}_{P_R}(\widehat{f}_S) \le
     8 \max\!\left\{\frac{d\,\mathrm{truncLog}(e P(R) n / d)}{P(R) n},\,
     \frac{\mathrm{truncLog}(4 / \delta)}{P(R) n}\right\}.$$
4. **Expected conditional error bound**: integrating the fiberwise conditional VC tail via the
   layer-cake representation on $[0, 1]$ and combining with the Chernoff bound to establish
   $$\mathbb{E}_{S \sim P^n}\!\left[\mathrm{err}_{P_R}(\widehat{f}_S)\right] \le
     20\,\frac{d\,\mathrm{truncLog}(e P(R) n / d)}{P(R) n}$$
   for all $d \in \mathbb{N}$ and $n \ge 1$.

## Main declarations

- `Papers.arxiv_2403_08831.conditional_uniform_convergence_gt`,
  `Papers.arxiv_2403_08831.conditional_uniform_convergence`,
  `Papers.arxiv_2403_08831.conditional_uniform_convergence_of_hasVCDimFun`: high-probability
  conditional uniform convergence for ERM learners under `cond P R`.
- `Papers.arxiv_2403_08831.expected_pacError_cond_le`,
  `Papers.arxiv_2403_08831.expected_pacError_cond_le_of_hasVCDimFun`: expected conditional PAC
  error bound for ERM learners under `cond P R`.

## Source correspondence

- `\label{conduniform}` (`highprobbound5.tex:115-124`, `appendixA3.tex:119-146`):
  `conditional_uniform_convergence_gt`, `conditional_uniform_convergence`,
  `conditional_uniform_convergence_of_hasVCDimFun`.
- `\label{lem:expected_uniform_conditional}` (`expectationbound.tex:46-53`,
  `appendixA3.tex:20-66`): `expected_pacError_cond_le`,
  `expected_pacError_cond_le_of_hasVCDimFun`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Hit-Set Partition and Product Measure Factorization -/

section HitSetFactorization

variable {X : Type*}

/-- Event $E_I := \{S \in \mathcal{X}^n \mid \forall i,\, S_i \in R \iff i \in I\}$ that sample
$S$ hits $R$ at precisely the coordinate subset $I \subseteq \mathrm{Fin}\,n$. -/
private def hitSetEvent (R : Set X) {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → X) :=
  Set.univ.pi fun i : Fin n ↦ if i ∈ I then R else Rᶜ

private lemma mem_hitSetEvent_iff {R : Set X} {n : ℕ} {I : Finset (Fin n)} {S : Fin n → X} :
    S ∈ hitSetEvent R I ↔ ∀ i : Fin n, S i ∈ R ↔ i ∈ I := by
  simp only [hitSetEvent, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact forall_congr' fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]

private lemma pairwiseDisjoint_hitSetEvent (R : Set X) (n : ℕ) :
    (↑(Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      (hitSetEvent R (n := n)) := by
  intro I₁ _ I₂ _ hne
  refine Set.disjoint_left.mpr fun S hS₁ hS₂ ↦ hne (Finset.ext fun i ↦ ?_)
  exact (mem_hitSetEvent_iff.mp hS₁ i).symm.trans (mem_hitSetEvent_iff.mp hS₂ i)

private lemma biUnion_hitSetEvent_univ (R : Set X) (n : ℕ) :
    (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), hitSetEvent R I) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun S ↦ Set.mem_iUnion₂.mpr
    ⟨Finset.univ.filter (fun i : Fin n ↦ S i ∈ R), Finset.mem_univ _,
      mem_hitSetEvent_iff.mpr fun i ↦ by simp⟩

private lemma sum_indicator_eq_card_of_mem_hitSetEvent {R : Set X} {n : ℕ} {I : Finset (Fin n)}
    {S : Fin n → X} (hS : S ∈ hitSetEvent R I) :
    (∑ i : Fin n, R.indicator (1 : X → ℝ) (S i)) = (I.card : ℝ) := by
  have hmem := mem_hitSetEvent_iff.mp hS
  have hterm : ∀ i : Fin n, R.indicator (1 : X → ℝ) (S i) = if i ∈ I then 1 else 0 := fun i ↦ by
    by_cases hi : i ∈ I
    · simp [hi, Set.indicator_of_mem ((hmem i).mpr hi)]
    · simp [hi, Set.indicator_of_notMem (fun h ↦ hi ((hmem i).mp h))]
  simp_rw [hterm]; simp

variable [MeasurableSpace X]

private lemma measurableSet_hitSetEvent {R : Set X} (hR : MeasurableSet R) {n : ℕ}
    (I : Finset (Fin n)) : MeasurableSet (hitSetEvent R I) :=
  MeasurableSet.univ_pi fun i ↦ by by_cases hi : i ∈ I <;> simp [hi, hR, hR.compl]

/-- Measurable equivalence assembling an in-region sample $u : \mathrm{Fin}\,|I| \to \mathcal{X}$
(indexed in increasing order via `I.orderIsoOfFin rfl`) and an out-of-region sample
$v : \{j : \mathrm{Fin}\,n // j \notin I\} \to \mathcal{X}$ into a sample in $\mathcal{X}^n$. -/
private def mergeSampleEquiv {n : ℕ} (I : Finset (Fin n)) :
    ((Fin I.card → X) × ({j : Fin n // j ∉ I} → X)) ≃ᵐ (Fin n → X) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ I} ↦ X)
    (I.orderIsoOfFin rfl).toEquiv).prodCongr
      (MeasurableEquiv.refl ({j : Fin n // j ∉ I} → X))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ X) (· ∈ I)).symm

private lemma mergeSampleEquiv_apply_orderIso {n : ℕ} (I : Finset (Fin n))
    (u : Fin I.card → X) (v : {j : Fin n // j ∉ I} → X) (i : Fin I.card) :
    mergeSampleEquiv I (u, v) (I.orderIsoOfFin rfl i : Fin n) = u i := by
  let k : {j : Fin n // j ∈ I} := I.orderIsoOfFin rfl i
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ X) (· ∈ I)).symm
    (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin n // j ∈ I} ↦ X)
      (I.orderIsoOfFin rfl).toEquiv u, v) k.1 = u i
  have h1 : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ X) (· ∈ I)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin n // j ∈ I} ↦ X)
        (I.orderIsoOfFin rfl).toEquiv u, v) k.1 =
      (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin n // j ∈ I} ↦ X)
        (I.orderIsoOfFin rfl).toEquiv u) k := by
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, k.2]
  rw [h1]; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, k]

private lemma measure_pi_smul (Q : Measure X) [IsFiniteMeasure Q] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (m : ℕ) : (Measure.pi fun _ : Fin m ↦ c • Q) = (c ^ m) • Measure.pi fun _ : Fin m ↦ Q := by
  have : IsFiniteMeasure (c • Q) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top Q _)⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const, Finset.card_univ]

private lemma restrict_eq_measure_smul_cond (P : Measure X) [IsProbabilityMeasure P] {R : Set X}
    (hR : MeasurableSet R) : P.restrict R = P R • cond P R := by
  ext t ht
  rw [Measure.restrict_apply ht, smul_apply, smul_eq_mul, mul_comm,
    cond_mul_eq_inter hR t P, Set.inter_comm]

/-- Under $P^n$ restricted to `hitSetEvent R I`, `mergeSampleEquiv I` pushes forward the product
measure $((P(R)^{|I|} \cdot P_R^{|I|}) \otimes (P|_{R^c})^{I^c})$. -/
private lemma measurePreserving_mergeSampleEquiv (P : Measure X) [IsProbabilityMeasure P]
    {R : Set X} (hR : MeasurableSet R) (hPR : P.real R ≠ 0) {n : ℕ} (I : Finset (Fin n)) :
    MeasurePreserving (mergeSampleEquiv (X := X) I)
      (((P R ^ I.card) • iidSampleMeasure (cond P R) I.card).prod
        (Measure.pi fun _ : {j : Fin n // j ∉ I} ↦ P.restrict Rᶜ))
      ((iidSampleMeasure P n).restrict (hitSetEvent R I)) := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  have hpi_smul : (P R ^ I.card) • iidSampleMeasure (cond P R) I.card =
      Measure.pi fun _ : Fin I.card ↦ P.restrict R := by
    rw [iidSampleMeasure_def, restrict_eq_measure_smul_cond P hR,
      measure_pi_smul (cond P R) (P R) (measure_ne_top P R) I.card]
  have hrest : (iidSampleMeasure P n).restrict (hitSetEvent R I) =
      Measure.pi fun i : Fin n ↦ P.restrict (if i ∈ I then R else Rᶜ) := by
    rw [iidSampleMeasure_def, hitSetEvent, Measure.restrict_pi_pi]
  rw [hpi_smul, hrest]
  have hleft : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ I} ↦ X)
        (I.orderIsoOfFin rfl).toEquiv)
      (Measure.pi fun _ : Fin I.card ↦ P.restrict R)
      (Measure.pi fun i : {i : Fin n // i ∈ I} ↦
        P.restrict (if (i : Fin n) ∈ I then R else Rᶜ)) := by
    have heq : (Measure.pi fun i : {i : Fin n // i ∈ I} ↦
        P.restrict (if (i : Fin n) ∈ I then R else Rᶜ)) =
        (Measure.pi fun _ : {i : Fin n // i ∈ I} ↦ P.restrict R) := by
      congr 1; ext i; simp [i.2]
    rw [heq]
    exact measurePreserving_piCongrLeft (μ := fun _ : {i : Fin n // i ∈ I} ↦ P.restrict R)
      (I.orderIsoOfFin rfl).toEquiv
  have hright : MeasurePreserving (MeasurableEquiv.refl ({j : Fin n // j ∉ I} → X))
      (Measure.pi fun _ : {j : Fin n // j ∉ I} ↦ P.restrict Rᶜ)
      (Measure.pi fun j : {j : Fin n // j ∉ I} ↦
        P.restrict (if (j : Fin n) ∈ I then R else Rᶜ)) := by
    have heq : (Measure.pi fun j : {j : Fin n // j ∉ I} ↦
        P.restrict (if (j : Fin n) ∈ I then R else Rᶜ)) =
        (Measure.pi fun _ : {j : Fin n // j ∉ I} ↦ P.restrict Rᶜ) := by
      congr 1; ext j; simp [j.2]
    rw [heq]; exact MeasurePreserving.id _
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ X) (· ∈ I)).symm
      ((Measure.pi fun i : {i : Fin n // i ∈ I} ↦
          P.restrict (if (i : Fin n) ∈ I then R else Rᶜ)).prod
        (Measure.pi fun j : {j : Fin n // j ∉ I} ↦
          P.restrict (if (j : Fin n) ∈ I then R else Rᶜ)))
      (Measure.pi fun i : Fin n ↦ P.restrict (if i ∈ I then R else Rᶜ)) := by
    convert (measurePreserving_piEquivPiSubtypeProd
      (μ := fun i : Fin n ↦ P.restrict (if i ∈ I then R else Rᶜ)) (· ∈ I)).symm
  exact hsplit.comp (hleft.prod hright)

/-- Fiberwise conditional realizable VC bound: for a fixed hit-set $I$ with $|I| \ge 1$ and any
fixed off-region sample $v : I^c \to \mathcal{X}$, the mistake set of
$\widehat{f}_{\mathrm{mergeSampleEquiv}\,I\,(u, v)}$ is consistent with $u : \mathrm{Fin}\,|I| \to
\mathcal{X}$ and belongs to the symmetric-difference mistake family of $\mathcal{F}$, so its error
under $P_R$ obeys the `truncLog` VC tail bound uniformly in $v$. -/
private lemma fiber_measureReal_pacError_cond_gt_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hPR : P.real R ≠ 0)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ}
    (I : Finset (Fin n)) (hm : 1 ≤ I.card) (v : {j : Fin n // j ∉ I} → X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (iidSampleMeasure (cond P R) I.card).real {u : Fin I.card → X |
      4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card)
        (truncLog (2 / δ) / I.card) <
          pacError (cond P R) f_star
            (learnedFun f_hat f_star (mergeSampleEquiv I (u, v)))} ≤ δ := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  rw [iidSampleMeasure_def]
  let G : (Fin I.card → X) → Set X := fun u ↦
    {x : X | learnedFun f_hat f_star (mergeSampleEquiv I (u, v)) x ≠ f_star x}
  have hG_mem : ∀ u, G u ∈ (fun C ↦ symmDiff C (toTrueSet f_star)) '' toSetFamily ℱ := fun u ↦
    ⟨toTrueSet (learnedFun f_hat f_star (mergeSampleEquiv I (u, v))),
      mem_toSetFamily_iff.mpr ⟨_, herm.learned_mem hf _, rfl⟩, symmDiff_toTrueSet_eq _ _⟩
  have hG_disj : ∀ u (i : Fin I.card), u i ∉ G u := fun u i hmem ↦ by
    have hcons := herm.learned_consistent hf (mergeSampleEquiv I (u, v))
      (I.orderIsoOfFin rfl i : Fin n)
    rw [mergeSampleEquiv_apply_orderIso] at hcons
    exact hmem hcons
  have hG_meas : MeasurableSet {p : (Fin I.card → X) × X | p.2 ∈ G p.1} :=
    (herm.measurableSet_mistake_prod hf n).preimage
      (((mergeSampleEquiv I).measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
        measurable_snd)
  simpa [G, pacError_def] using
    (hvc.hasVCDimLe_mistakeFamily f_star).measureReal_consistentSet_error_gt_truncLog
      (cond P R) hm hG_mem hG_disj hG_meas hδ0 hδ1

/-- Multiplicative law-of-total-probability bridge on `hitSetEvent R I`: any uniform fiberwise
tail bound $P_R^{|I|}(\{u \mid \mathrm{merge}(u, v) \in A\}) \le \eta$ integrates over $v$ to
$P^n(A \cap E_I) \le \eta P^n(E_I)$. -/
private lemma measureReal_inter_hitSetEvent_le_mul (P : Measure X) [IsProbabilityMeasure P]
    {R : Set X} (hR : MeasurableSet R) (hPR : P.real R ≠ 0) {n : ℕ}
    (I : Finset (Fin n)) {A : Set (Fin n → X)} (hA : MeasurableSet A)
    {η : ℝ} (hη : 0 ≤ η)
    (hfiber : ∀ v : {j : Fin n // j ∉ I} → X,
      (iidSampleMeasure (cond P R) I.card).real
        {u : Fin I.card → X | mergeSampleEquiv I (u, v) ∈ A} ≤ η) :
    (iidSampleMeasure P n).real (A ∩ hitSetEvent R I) ≤
      η * (iidSampleMeasure P n).real (hitSetEvent R I) := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let μI := iidSampleMeasure (cond P R) I.card
  let νI : Measure ({j : Fin n // j ∉ I} → X) :=
    Measure.pi fun _ : {j : Fin n // j ∉ I} ↦ P.restrict Rᶜ
  have : IsFiniteMeasure ((P R ^ I.card) • μI) := ⟨by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.pow_lt_top (measure_lt_top P R)⟩
  have hmp := measurePreserving_mergeSampleEquiv P hR hPR I
  have hpre_meas : MeasurableSet (mergeSampleEquiv I ⁻¹' A) :=
    hA.preimage (mergeSampleEquiv I).measurable
  have huniv_eq : (iidSampleMeasure P n) (hitSetEvent R I) = P R ^ I.card * νI Set.univ := by
    have h1 := hmp.measure_preimage
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin n → X))).nullMeasurableSet
    rw [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← Set.univ_prod_univ, Measure.prod_prod, smul_apply, smul_eq_mul, measure_univ,
      mul_one] at h1
    exact h1.symm
  have hinter_le : (iidSampleMeasure P n) (A ∩ hitSetEvent R I) ≤
      ENNReal.ofReal η * (iidSampleMeasure P n) (hitSetEvent R I) := by
    have h1 := hmp.measure_preimage hA.nullMeasurableSet
    rw [Measure.restrict_apply hA] at h1
    rw [← h1, Measure.prod_apply_symm hpre_meas]
    have hslice : ∀ v : {j : Fin n // j ∉ I} → X,
        ((P R ^ I.card • μI) ((fun u ↦ (u, v)) ⁻¹' (mergeSampleEquiv I ⁻¹' A))) ≤
          P R ^ I.card * ENNReal.ofReal η := fun v ↦ by
      rw [smul_apply, smul_eq_mul]
      refine mul_le_mul_right ?_ _
      change μI {u : Fin I.card → X | mergeSampleEquiv I (u, v) ∈ A} ≤ ENNReal.ofReal η
      rw [← ENNReal.ofReal_toReal (measure_ne_top μI _)]
      exact ENNReal.ofReal_le_ofReal (hfiber v)
    calc ∫⁻ v, ((P R ^ I.card • μI) ((fun u ↦ (u, v)) ⁻¹' (mergeSampleEquiv I ⁻¹' A))) ∂νI
        ≤ ∫⁻ _, P R ^ I.card * ENNReal.ofReal η ∂νI := lintegral_mono hslice
      _ = (P R ^ I.card * ENNReal.ofReal η) * νI Set.univ := by simp
      _ = ENNReal.ofReal η * (P R ^ I.card * νI Set.univ) := by
          rw [mul_comm (P R ^ I.card), mul_assoc]
      _ = ENNReal.ofReal η * (iidSampleMeasure P n) (hitSetEvent R I) := by rw [huniv_eq]
  have hfin_rhs : ENNReal.ofReal η * (iidSampleMeasure P n) (hitSetEvent R I) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have htr := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin_rhs).mpr hinter_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] at htr

/-- Integral bridge on `hitSetEvent R I`: any uniform fiberwise expectation bound
$\int g(\mathrm{merge}(u, v))\,dP_R^{|I|}(u) \le K$ for a measurable $[0, 1]$-valued function $g$
integrates over $v$ to $\int_{E_I} g\,dP^n \le K P^n(E_I)$. -/
private lemma setIntegral_hitSetEvent_le_mul (P : Measure X) [IsProbabilityMeasure P]
    {R : Set X} (hR : MeasurableSet R) (hPR : P.real R ≠ 0) {n : ℕ} (I : Finset (Fin n))
    {g : (Fin n → X) → ℝ} (hg_meas : Measurable g)
    (hg0 : ∀ S, 0 ≤ g S) (hg1 : ∀ S, g S ≤ 1) {K : ℝ}
    (hfiber : ∀ v : {j : Fin n // j ∉ I} → X,
      ∫ u, g (mergeSampleEquiv I (u, v)) ∂(iidSampleMeasure (cond P R) I.card) ≤ K) :
    ∫ S in hitSetEvent R I, g S ∂(iidSampleMeasure P n) ≤
      K * (iidSampleMeasure P n).real (hitSetEvent R I) := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let μI := iidSampleMeasure (cond P R) I.card
  let νI : Measure ({j : Fin n // j ∉ I} → X) :=
    Measure.pi fun _ : {j : Fin n // j ∉ I} ↦ P.restrict Rᶜ
  have : IsFiniteMeasure ((P R ^ I.card) • μI) := ⟨by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.pow_lt_top (measure_lt_top P R)⟩
  have hmp := measurePreserving_mergeSampleEquiv P hR hPR I
  have huniv_eq : (iidSampleMeasure P n).real (hitSetEvent R I) =
      (P R ^ I.card).toReal * νI.real Set.univ := by
    have h1 := hmp.measure_preimage
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin n → X))).nullMeasurableSet
    rw [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← Set.univ_prod_univ, Measure.prod_prod, smul_apply, smul_eq_mul, measure_univ,
      mul_one] at h1
    rw [Measure.real, ← h1, ENNReal.toReal_mul, Measure.real]
  have hcomp_meas : Measurable (fun p : (Fin I.card → X) × ({j : Fin n // j ∉ I} → X) ↦
      g (mergeSampleEquiv I p)) := hg_meas.comp (mergeSampleEquiv I).measurable
  have hint_prod : Integrable (fun p ↦ g (mergeSampleEquiv I p))
      (((P R ^ I.card) • μI).prod νI) :=
    Integrable.of_mem_Icc 0 1 hcomp_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨hg0 _, hg1 _⟩)
  rw [← hmp.integral_comp' (g := g), integral_prod_symm _ hint_prod]
  have hinner : ∀ v : {j : Fin n // j ∉ I} → X,
      ∫ u, g (mergeSampleEquiv I (u, v)) ∂((P R ^ I.card) • μI) ≤
        (P R ^ I.card).toReal * K := fun v ↦ by
    rw [integral_smul_measure, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hfiber v) ENNReal.toReal_nonneg
  calc ∫ v, (∫ u, g (mergeSampleEquiv I (u, v)) ∂((P R ^ I.card) • μI)) ∂νI
      ≤ ∫ _, (P R ^ I.card).toReal * K ∂νI :=
        integral_mono hint_prod.integral_prod_right (integrable_const _) hinner
    _ = K * ((P R ^ I.card).toReal * νI.real Set.univ) := by
        rw [integral_const, smul_eq_mul]; ring
    _ = K * (iidSampleMeasure P n).real (hitSetEvent R I) := by rw [huniv_eq]

end HitSetFactorization

/-! ### 2. Chernoff Bound for Sample Region Hit Counts and Monotonicity Glue -/

section ChernoffAndGlue

variable {X : Type*} [MeasurableSpace X]

/-- Multiplicative Chernoff bound for the lower tail of the number of sample points falling into a
measurable region $R$: the union of `hitSetEvent R I` over all $|I| < P(R) n / 2$ has probability
at most $\exp(-P(R) n / 8)$ under $P^n$. -/
private lemma sum_measureReal_hitSetEvent_lt_half_le_exp (P : Measure X) [IsProbabilityMeasure P]
    {R : Set X} (hR : MeasurableSet R) (n : ℕ) :
    (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun I ↦ (I.card : ℝ) < P.real R * n / 2),
      (iidSampleMeasure P n).real (hitSetEvent R I)) ≤ Real.exp (-(P.real R * n) / 8) := by
  let badI := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun I ↦ (I.card : ℝ) < P.real R * n / 2)
  have hdisj : (↑badI : Set (Finset (Fin n))).PairwiseDisjoint (hitSetEvent R (n := n)) :=
    (pairwiseDisjoint_hitSetEvent R n).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  rw [← measureReal_biUnion_finset hdisj (fun I _ ↦ measurableSet_hitSetEvent hR I)]
  let Y : Fin n → (Fin n → X) → ℝ := fun i S ↦ R.indicator (1 : X → ℝ) (S i)
  have hind : iIndepFun Y (iidSampleMeasure P n) := by
    rw [iidSampleMeasure_def]
    exact iIndepFun_pi fun _ ↦ (measurable_one.indicator hR).aemeasurable
  have hY_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (Y i) (iidSampleMeasure P n) :=
    fun i _ ↦ ((measurable_one.indicator hR).comp (measurable_pi_apply i)).aemeasurable
  have hY_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ S ∂(iidSampleMeasure P n), Y i S ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    Filter.Eventually.of_forall fun S ↦ by by_cases hSi : S i ∈ R <;> simp [Y, hSi]
  have hexp_sum : (∑ i ∈ (Finset.univ : Finset (Fin n)), (iidSampleMeasure P n)[Y i]) =
      P.real R * n := by
    have hterm : ∀ i : Fin n, (iidSampleMeasure P n)[Y i] = P.real R := fun i ↦ by
      have hmp : MeasurePreserving (fun S : Fin n → X ↦ S i) (iidSampleMeasure P n) P := by
        rw [iidSampleMeasure_def]; exact measurePreserving_eval (fun _ : Fin n ↦ P) i
      have hY_eq : Y i = ((fun S : Fin n → X ↦ S i) ⁻¹' R).indicator (1 : (Fin n → X) → ℝ) := by
        ext S; by_cases hSi : S i ∈ R <;> simp [Y, hSi]
      rw [hY_eq, integral_indicator_one (hR.preimage (measurable_pi_apply i)), Measure.real,
        hmp.measure_preimage hR.nullMeasurableSet, ← Measure.real]
    simp_rw [hterm]; simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have hsub : (⋃ I ∈ badI, hitSetEvent R I) ⊆ {S : Fin n → X | (∑ i ∈ Finset.univ, Y i S) ≤
      (1 - (1 / 2 : ℝ)) * (∑ i ∈ Finset.univ, (iidSampleMeasure P n)[Y i])} := fun S hS ↦ by
    obtain ⟨I, hI_mem, hSI⟩ := Set.mem_iUnion₂.mp hS
    have hlt : (I.card : ℝ) < P.real R * n / 2 := (Finset.mem_filter.mp hI_mem).2
    simp only [Set.mem_ofPred_eq, Y]
    rw [sum_indicator_eq_card_of_mem_hitSetEvent hSI, hexp_sum]; linarith
  refine (measureReal_mono hsub).trans
    ((hind.measureReal_sum_le_one_sub_mul_le_exp hY_meas hY_01 (by norm_num)).trans ?_)
  rw [hexp_sum]; exact Real.exp_le_exp.mpr (by ring_nf; linarith)

/-- Law of total probability over `hitSetEvent R I` combined with the lower-tail Chernoff bound:
if $w(I) \le c P^n(E_I)$ when $|I| \ge P(R) n / 2$ and $w(I) \le P^n(E_I)$ otherwise, then
$\sum_I w(I) \le c + \exp(-P(R) n / 8)$. -/
private lemma sum_hitSetEvent_le_add_exp (P : Measure X) [IsProbabilityMeasure P]
    {R : Set X} (hR : MeasurableSet R) (n : ℕ) {w : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ I : Finset (Fin n), P.real R * n / 2 ≤ (I.card : ℝ) →
      w I ≤ c * (iidSampleMeasure P n).real (hitSetEvent R I))
    (hbad : ∀ I : Finset (Fin n), (I.card : ℝ) < P.real R * n / 2 →
      w I ≤ (iidSampleMeasure P n).real (hitSetEvent R I)) :
    (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))), w I) ≤
      c + Real.exp (-(P.real R * n) / 8) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
    (fun I : Finset (Fin n) ↦ P.real R * n / 2 ≤ (I.card : ℝ))]
  have h1 : (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun I ↦ P.real R * n / 2 ≤ (I.card : ℝ)), w I) ≤ c := by
    calc (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun I ↦ P.real R * n / 2 ≤ (I.card : ℝ)), w I)
        ≤ c * ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun I ↦ P.real R * n / 2 ≤ (I.card : ℝ)),
            (iidSampleMeasure P n).real (hitSetEvent R I) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun I hI ↦ hgood I (Finset.mem_filter.mp hI).2
      _ ≤ c * ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))),
            (iidSampleMeasure P n).real (hitSetEvent R I) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ measureReal_nonneg) hc
      _ = c := by
          rw [← measureReal_biUnion_finset (pairwiseDisjoint_hitSetEvent R n)
            (fun I _ ↦ measurableSet_hitSetEvent hR I),
            biUnion_hitSetEvent_univ, probReal_univ, mul_one]
  have h2 : (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun I ↦ ¬(P.real R * n / 2 ≤ (I.card : ℝ))), w I) ≤ Real.exp (-(P.real R * n) / 8) := by
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter
        (fun I ↦ ¬(P.real R * n / 2 ≤ (I.card : ℝ))) =
        (Finset.univ : Finset (Finset (Fin n))).filter
          (fun I ↦ (I.card : ℝ) < P.real R * n / 2) := by ext I; simp [not_le]
    rw [hfilt]
    exact (Finset.sum_le_sum fun I hI ↦ hbad I (Finset.mem_filter.mp hI).2).trans
      (sum_measureReal_hitSetEvent_lt_half_le_exp P hR n)
  exact add_le_add h1 h2

/-- Monotonicity of the VC complexity term: for $0 < L / 2 \le m$,
$\frac{d\,\mathrm{truncLog}(2 e m / d)}{m} \le \frac{2 d\,\mathrm{truncLog}(e L / d)}{L}$ for
every $d \in \mathbb{N}$ (including $d = 0$). -/
private lemma mul_truncLog_two_exp_div_le {d : ℕ} {L m : ℝ} (hL : 0 < L) (hm : L / 2 ≤ m) :
    (d : ℝ) * truncLog (2 * Real.exp 1 * m / d) / m ≤
      2 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hL) hm
    have hant := antitoneOn_truncLog_two_mul_exp_mul_div
      (div_pos (half_pos hL) hd : (L / 2) / d ∈ Set.Ioi (0 : ℝ))
      (div_pos hm_pos hd : m / d ∈ Set.Ioi (0 : ℝ))
      (div_le_div_of_nonneg_right hm hd.le)
    have h1 : (d : ℝ) * truncLog (2 * Real.exp 1 * m / d) / m =
        truncLog (2 * Real.exp 1 * (m / d)) / (m / d) := by
      rw [show 2 * Real.exp 1 * m / d = 2 * Real.exp 1 * (m / d) by ring]
      field_simp [hd.ne', hm_pos.ne']
    have h2 : 2 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) =
        truncLog (2 * Real.exp 1 * ((L / 2) / d)) / ((L / 2) / d) := by
      rw [show Real.exp 1 * L / d = 2 * Real.exp 1 * ((L / 2) / d) by ring]
      field_simp [hd.ne', hL.ne']
    rwa [h1, h2]

end ChernoffAndGlue

/-! ### 3. High-Probability Conditional Uniform Convergence -/

section HighProbConditional

variable {X : Type*} [MeasurableSpace X]

/-- Tail-probability form of conditional uniform convergence for ERM learners: for any class
$\mathcal{F}$ with `HasVCDimFunLe ℱ d`, probability measure $P$, target $f^\star \in \mathcal{F}$,
measurable region $R$ with $P(R) \ne 0$, ERM algorithm $\widehat{f}$, $n \ge 1$, and
$\delta \in (0, 1/2]$,
$$P^n\!\left(\left\{S : \mathrm{err}_{P_R}(\widehat{f}_S) >
  8 \max\!\left(\frac{d\,\mathrm{truncLog}(e P(R) n / d)}{P(R) n},\,
  \frac{\mathrm{truncLog}(4 / \delta)}{P(R) n}\right)\right\}\right) \le \delta.$$ -/
theorem conditional_uniform_convergence_gt {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (iidSampleMeasure P n).real {S : Fin n → X |
      8 * max ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n))
        (truncLog (4 / δ) / (P.real R * n)) <
          pacError (cond P R) f_star (learnedFun f_hat f_star S)} ≤ δ := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  have hL_pos : 0 < P.real R * n :=
    mul_pos (measureReal_nonneg.lt_of_ne' hPR) (Nat.cast_pos.mpr (by omega))
  set L : ℝ := P.real R * n
  rw [show Real.exp 1 * P.real R * n = Real.exp 1 * L by dsimp [L]; ring]
  set B : ℝ := 8 * max ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) (truncLog (4 / δ) / L)
  set Bad : Set (Fin n → X) :=
    {S : Fin n → X | B < pacError (cond P R) f_star (learnedFun f_hat f_star S)}
  by_cases hcase : L ≤ 8 * truncLog (4 / δ)
  · have hB_ge_one : 1 ≤ B := by
      have h1 : 1 ≤ 8 * (truncLog (4 / δ) / L) := by
        rw [show 8 * (truncLog (4 / δ) / L) = (8 * truncLog (4 / δ)) / L by ring,
          le_div_iff₀ hL_pos]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hBad_empty : Bad = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun S (hS : B < _) ↦
      not_lt_of_ge ((pacError_le_one (cond P R) f_star _).trans hB_ge_one) hS
    rw [hBad_empty, measureReal_empty]; exact hδ0.le
  · push Not at hcase
    have hBad_meas : MeasurableSet Bad :=
      measurableSet_lt measurable_const (herm.measurable_pacError (cond P R) hf n)
    have hpart : Bad = ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), Bad ∩ hitSetEvent R I := by
      rw [← Set.inter_iUnion₂, biUnion_hitSetEvent_univ, Set.inter_univ]
    have hdisj_all :
        (↑(Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
          (fun I ↦ Bad ∩ hitSetEvent R I) := fun I₁ h₁ I₂ h₂ hne ↦
      (pairwiseDisjoint_hitSetEvent R n h₁ h₂ hne).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [hpart, measureReal_biUnion_finset hdisj_all
      (fun I _ ↦ hBad_meas.inter (measurableSet_hitSetEvent hR I))]
    have hsum := sum_hitSetEvent_le_add_exp P hR n (c := δ / 2) (by linarith)
      (fun I hm_le ↦ by
        have hm1 : 1 ≤ I.card := by
          have : (1 : ℝ) < (I.card : ℝ) := by linarith [two_le_truncLog (4 / δ)]
          exact_mod_cast this.le
        refine measureReal_inter_hitSetEvent_le_mul P hR hPR I hBad_meas (by linarith) fun v ↦ ?_
        have hvc_v := fiber_measureReal_pacError_cond_gt_le hvc P hf hPR herm I hm1 v
          (δ := δ / 2) (by linarith) (by linarith)
        have hB_le : 4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card)
            (truncLog (2 / (δ / 2)) / I.card) ≤ B := by
          rw [show (2 : ℝ) / (δ / 2) = 4 / δ by field_simp [hδ0.ne']; norm_num]
          have hb1 : 4 * ((d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card) ≤
              8 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) := by
            linarith [mul_truncLog_two_exp_div_le (d := d) hL_pos hm_le]
          have hb2 : 4 * (truncLog (4 / δ) / I.card) ≤ 8 * (truncLog (4 / δ) / L) := by
            have hdiv :=
              div_le_div_of_nonneg_left (truncLog_pos (4 / δ)).le (half_pos hL_pos) hm_le
            have halg : 4 * (truncLog (4 / δ) / (L / 2)) = 8 * (truncLog (4 / δ) / L) := by ring
            linarith
          simp only [B, mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num),
            mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 8 by norm_num)]
          exact max_le_max hb1 hb2
        have hsub_u : {u : Fin I.card → X | mergeSampleEquiv I (u, v) ∈ Bad} ⊆
            {u : Fin I.card → X |
              4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card)
                (truncLog (2 / (δ / 2)) / I.card) <
                  pacError (cond P R) f_star
                    (learnedFun f_hat f_star (mergeSampleEquiv I (u, v)))} :=
          fun _ hu ↦ lt_of_le_of_lt hB_le hu
        exact (measureReal_mono hsub_u).trans hvc_v)
      (fun _ _ ↦ measureReal_mono Set.inter_subset_right)
    have hexp_le : Real.exp (-(P.real R * n) / 8) ≤ δ / 2 := by
      have h4δ_pos : 0 < 4 / δ := div_pos (by norm_num) hδ0
      calc Real.exp (-(P.real R * n) / 8)
          ≤ Real.exp (-Real.log (4 / δ)) :=
            Real.exp_le_exp.mpr (by dsimp [L] at hcase; linarith [log_le_truncLog (4 / δ)])
        _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h4δ_pos]
        _ = δ / 4 := by field_simp [hδ0.ne']
        _ ≤ δ / 2 := by linarith
    linarith

/-- **Conditional Uniform Convergence for ERM Learners**: for any Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`, probability
measure $P$, target $f^\star \in \mathcal{F}$, measurable region $R \subseteq \mathcal{X}$ with
$P(R) \ne 0$, ERM algorithm $\widehat{f}$, sample size $n \ge 1$, and $\delta \in (0, 1/2]$, with
probability at least $1 - \delta$ over $S \sim P^n$,
$$\mathrm{err}_{P_R}(\widehat{f}_S) \le
  8 \max\!\left(\frac{d\,\mathrm{truncLog}(e P(R) n / d)}{P(R) n},\,
  \frac{\mathrm{truncLog}(4 / \delta)}{P(R) n}\right).$$ -/
theorem conditional_uniform_convergence {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
      pacError (cond P R) f_star (learnedFun f_hat f_star S) ≤
        8 * max ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n))
          (truncLog (4 / δ) / (P.real R * n))} := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let B := 8 * max ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n))
    (truncLog (4 / δ) / (P.real R * n))
  have hmeas : MeasurableSet
      {S : Fin n → X | pacError (cond P R) f_star (learnedFun f_hat f_star S) ≤ B} :=
    measurableSet_le (herm.measurable_pacError (cond P R) hf n) measurable_const
  have hcompl :
      {S : Fin n → X | pacError (cond P R) f_star (learnedFun f_hat f_star S) ≤ B}ᶜ =
        {S : Fin n → X | B < pacError (cond P R) f_star (learnedFun f_hat f_star S)} := by
    ext S; simp [not_le]
  have hgt := conditional_uniform_convergence_gt hvc P hf hR hPR herm hn hδ0 hδ1
  rw [← hcompl, probReal_compl_eq_one_sub hmeas] at hgt
  linarith

/-- High-probability conditional uniform convergence for a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem conditional_uniform_convergence_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
      pacError (cond P R) f_star (learnedFun f_hat f_star S) ≤
        8 * max ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n))
          (truncLog (4 / δ) / (P.real R * n))} :=
  conditional_uniform_convergence hvc.hasVCDimFunLe P hf hR hPR herm hn hδ0 hδ1

end HighProbConditional

/-! ### 4. Expected Conditional Generalization Error -/

section ExpectedConditional

variable {X : Type*} [MeasurableSpace X]

/-- Layer-cake tail integration on a fixed hit-set fiber: for $d \ge 1$ and $m = |I| \ge 1$,
integrating the fiberwise conditional VC tail with $\delta(x) = 2^{1 - m x / 4}$ over
$x \in [4 d\,\mathrm{truncLog}(2 e m / d) / m,\, 1]$ yields
$$\mathbb{E}_{u \sim P_R^m}\!\left[\mathrm{err}_{P_R}(\widehat{f}_{\mathrm{merge}(u, v)})\right]
  \le \frac{6 d\,\mathrm{truncLog}(2 e m / d)}{m}.$$ -/
private lemma fiber_integral_pacError_cond_le {ℱ : Set (X → Bool)} {d : ℕ} (hd : 1 ≤ d)
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X)
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hPR : P.real R ≠ 0)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ}
    (I : Finset (Fin n)) (hm : 1 ≤ I.card) (v : {j : Fin n // j ∉ I} → X) :
    ∫ u, pacError (cond P R) f_star (learnedFun f_hat f_star (mergeSampleEquiv I (u, v)))
      ∂(iidSampleMeasure (cond P R) I.card) ≤
        6 * (d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let m : ℕ := I.card
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let μI := iidSampleMeasure (cond P R) m
  let g : (Fin m → X) → ℝ := fun u ↦
    pacError (cond P R) f_star (learnedFun f_hat f_star (mergeSampleEquiv I (u, v)))
  let T : ℝ := (d : ℝ) * truncLog (2 * Real.exp 1 * m / d)
  have hT_ge_two : 2 ≤ T := by nlinarith [two_le_truncLog (2 * Real.exp 1 * m / d)]
  let a : ℝ := 4 * T / m
  have ha_pos : 0 < a := div_pos (by linarith) hm_pos
  have hg_meas : Measurable g :=
    (herm.measurable_pacError (cond P R) hf n).comp
      ((mergeSampleEquiv I).measurable.comp (measurable_id.prodMk measurable_const))
  have hg0 : ∀ u, 0 ≤ g u := fun _ ↦ pacError_nonneg _ _ _
  have hg1 : ∀ u, g u ≤ 1 := fun _ ↦ pacError_le_one (cond P R) _ _
  have hg_int : Integrable g μI := Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable
    (Filter.Eventually.of_forall fun u ↦ ⟨hg0 u, hg1 u⟩)
  by_cases ha1 : 1 ≤ a
  · have hint_le_one : ∫ u, g u ∂μI ≤ 1 :=
      (integral_mono hg_int (integrable_const 1) hg1).trans_eq (by simp)
    have ha_le : a ≤ 6 * (d : ℝ) * truncLog (2 * Real.exp 1 * m / d) / m := by
      simpa [a, T, mul_assoc] using
        div_le_div_of_nonneg_right (show 4 * T ≤ 6 * T by linarith) hm_pos.le
    exact hint_le_one.trans (ha1.trans ha_le)
  · push Not at ha1
    rw [hg_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hg0)]
    let φ : ℝ → ℝ := fun x ↦ μI.real {u : Fin m → X | x < g u}
    have hφ_zero : ∀ x : ℝ, 1 < x → φ x = 0 := fun x hx ↦ by
      have hempty : {u : Fin m → X | x < g u} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun u (hu : x < g u) ↦ not_lt_of_ge (hg1 u) (hx.trans hu)
      simp [φ, hempty]
    have hφ_anti : Antitone φ := fun _ _ hxy ↦
      measureReal_mono fun _ hu ↦ lt_of_le_of_lt hxy hu
    have hφ_int_Ioc : IntegrableOn φ (Set.Ioc 0 1) volume :=
      Integrable.of_mem_Icc 0 1 hφ_anti.measurable.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), φ x = ∫ x in Set.Ioc 0 1, φ x := by
      have heq0 : EqOn φ (fun _ ↦ (0 : ℝ)) (Set.Ioi 1) := fun x hx ↦ hφ_zero x hx
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hφ_int_Ioc
          (integrableOn_zero.congr_fun heq0.symm measurableSet_Ioi),
        setIntegral_congr_fun measurableSet_Ioi heq0]
      simp
    have hdisj_a : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_gt hx2.1
    rw [hIoi_eq, ← Set.Ioc_union_Ioc_eq_Ioc ha_pos.le ha1.le,
      setIntegral_union hdisj_a measurableSet_Ioc
        (hφ_int_Ioc.mono_set (Set.Ioc_subset_Ioc_right ha1.le))
        (hφ_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left ha_pos.le))]
    have hleft_le : ∫ x in Set.Ioc (0 : ℝ) a, φ x ≤ a :=
      (setIntegral_mono_on (hφ_int_Ioc.mono_set (Set.Ioc_subset_Ioc_right ha1.le)) (by simp)
        measurableSet_Ioc fun _ _ ↦ measureReal_le_one).trans_eq
        (by simp [Real.volume_real_Ioc_of_le ha_pos.le])
    let c : ℝ := (m : ℝ) * Real.log 2 / 4
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc_pos : 0 < c := div_pos (mul_pos hm_pos hlog2_pos) (by norm_num)
    have htail_pt : ∀ x ∈ Set.Ioc a 1, φ x ≤ 2 * Real.exp (-c * x) := fun x hx ↦ by
      have hax : a ≤ x := hx.1.le
      have hmx_ge : 2 ≤ (m : ℝ) * x / 4 := by
        have hma : (m : ℝ) * a / 4 = T := by dsimp [a]; field_simp [hm_pos.ne']
        have hle := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hax hm_pos.le)
          (show (0 : ℝ) ≤ 4 by norm_num)
        linarith
      let δx : ℝ := (2 : ℝ) ^ (1 - (m : ℝ) * x / 4)
      have hδx_pos : 0 < δx := Real.rpow_pos_of_pos (by norm_num) _
      have hδx_le : δx ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith : 1 - (m : ℝ) * x / 4 ≤ -1)).trans_eq (by norm_num)
      have h2div : 2 / δx = (2 : ℝ) ^ ((m : ℝ) * x / 4) := by
        calc 2 / δx = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (1 - (m : ℝ) * x / 4) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 - (1 - (m : ℝ) * x / 4)) :=
            (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = (2 : ℝ) ^ ((m : ℝ) * x / 4) := by congr 1; ring
      have h4_le : 4 ≤ 2 / δx := by
        rw [h2div]
        exact (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num).trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmx_ge)
      have hmax_eq : 4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * m / d) / m)
          (truncLog (2 / δx) / m) = x := by
        rw [truncLog_eq_logb_of_four_le h4_le, h2div, Real.logb_rpow (by norm_num) (by norm_num),
          mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num),
          show 4 * ((m : ℝ) * x / 4 / m) = x by field_simp [hm_pos.ne'],
          show 4 * ((d : ℝ) * truncLog (2 * Real.exp 1 * m / d) / m) = a by dsimp [a, T]; ring,
          max_eq_right hax]
      have hvc_x := fiber_measureReal_pacError_cond_gt_le hvc P hf hPR herm I hm v hδx_pos hδx_le
      rw [hmax_eq] at hvc_x
      refine hvc_x.trans_eq ?_
      dsimp [δx]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * (1 - (m : ℝ) * x / 4) = Real.log 2 + (-c * x) by dsimp [c]; ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hright_le : ∫ x in Set.Ioc a 1, φ x ≤ 2 * T / m := by
      have hexp_cont : Continuous (fun x : ℝ ↦ 2 * Real.exp (-c * x)) := by fun_prop
      have hmono := setIntegral_mono_on
        (hφ_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left ha_pos.le))
        hexp_cont.integrableOn_Ioc measurableSet_Ioc htail_pt
      let F : ℝ → ℝ := fun x ↦ -(2 / c) * Real.exp (-c * x)
      have hderiv : ∀ x ∈ Set.uIcc a 1, HasDerivAt F (2 * Real.exp (-c * x)) x := fun x _ ↦ by
        have hd1 : HasDerivAt (fun y : ℝ ↦ -c * y) (-c) x := by
          simpa using (hasDerivAt_id x).const_mul (-c)
        convert hd1.exp.const_mul (-(2 / c)) using 1; field_simp [hc_pos.ne']
      have hftc : ∫ x in Set.Ioc a 1, 2 * Real.exp (-c * x) = F 1 - F a := by
        rw [← intervalIntegral.integral_of_le ha1.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hexp_cont.intervalIntegrable a 1)
      have hsub_le : F 1 - F a ≤ (2 / c) * Real.exp (-c * a) := by
        dsimp [F]
        have : 0 ≤ (2 / c) * Real.exp (-c * 1) :=
          mul_nonneg (div_nonneg (by norm_num) hc_pos.le) (Real.exp_pos _).le
        linarith
      have hca_le : Real.exp (-c * a) ≤ 1 / 4 := by
        rw [show -c * a = -T * Real.log 2 by dsimp [c, a]; field_simp [hm_pos.ne']]
        calc Real.exp (-T * Real.log 2)
            ≤ Real.exp (-2 * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith [hlog2_pos])
          _ = (2 : ℝ) ^ (-2 : ℝ) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
          _ = 1 / 4 := by norm_num
      have h2c_bound : (2 / c) * (1 / 4) ≤ 2 * T / m := by
        have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
          have hlt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
          rw [Real.exp_neg] at hlt
          nlinarith [Real.exp_pos (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
        have hinv_le : 1 / Real.log 2 ≤ T := by
          have : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
          linarith
        rw [show (2 / c) * (1 / 4) = (2 / m) * (1 / Real.log 2) by
          dsimp [c]; field_simp [hm_pos.ne', hlog2_pos.ne']]
        exact (mul_le_mul_of_nonneg_left hinv_le (div_nonneg (by norm_num) hm_pos.le)).trans_eq
          (by ring)
      calc ∫ x in Set.Ioc a 1, φ x
          ≤ F 1 - F a := hmono.trans_eq hftc
        _ ≤ (2 / c) * (1 / 4) :=
            hsub_le.trans (mul_le_mul_of_nonneg_left hca_le (div_nonneg (by norm_num) hc_pos.le))
        _ ≤ 2 * T / m := h2c_bound
    calc (∫ x in Set.Ioc (0 : ℝ) a, φ x) + ∫ x in Set.Ioc a 1, φ x
        ≤ a + 2 * T / m := add_le_add hleft_le hright_le
      _ = 6 * (d : ℝ) * truncLog (2 * Real.exp 1 * m / d) / m := by dsimp [a, T]; ring

/-- **Expected Conditional Generalization Error Bound for ERM Learners**: for any Boolean function
class $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`,
probability measure $P$, target $f^\star \in \mathcal{F}$, measurable region
$R \subseteq \mathcal{X}$ with $P(R) \ne 0$, ERM algorithm $\widehat{f}$, and $n \ge 1$,
$$\mathbb{E}_{S \sim P^n}\!\left[\mathrm{err}_{P_R}(\widehat{f}_S)\right] \le
  20\,\frac{d\,\mathrm{truncLog}(e P(R) n / d)}{P(R) n}.$$ -/
theorem expected_pacError_cond_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n) :
    ∫ S, pacError (cond P R) f_star (learnedFun f_hat f_star S) ∂(iidSampleMeasure P n) ≤
      20 * ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n)) := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : ∀ S : Fin n → X,
        pacError (cond P R) f_star (learnedFun f_hat f_star S) = 0 := fun S ↦ by
      rw [hvc.eq_of_zero (herm.learned_mem hf S) hf, pacError_self]
    simp [hzero]
  · have hd1 : 1 ≤ d := hd_pos
    have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
    have hL_pos : 0 < P.real R * n :=
      mul_pos (measureReal_nonneg.lt_of_ne' hPR) (Nat.cast_pos.mpr (by omega))
    set L : ℝ := P.real R * n
    rw [show Real.exp 1 * P.real R * n = Real.exp 1 * L by dsimp [L]; ring]
    let Φ : (Fin n → X) → ℝ := fun S ↦ pacError (cond P R) f_star (learnedFun f_hat f_star S)
    have hΦ_meas : Measurable Φ := herm.measurable_pacError (cond P R) hf n
    have hΦ0 : ∀ S, 0 ≤ Φ S := fun _ ↦ pacError_nonneg _ _ _
    have hΦ1 : ∀ S, Φ S ≤ 1 := fun _ ↦ pacError_le_one (cond P R) _ _
    have hΦ_int : Integrable Φ (iidSampleMeasure P n) :=
      Integrable.of_mem_Icc 0 1 hΦ_meas.aemeasurable
        (Filter.Eventually.of_forall fun S ↦ ⟨hΦ0 S, hΦ1 S⟩)
    by_cases hsmall : L ≤ 4 * (d : ℝ)
    · have hlhs : ∫ S, Φ S ∂(iidSampleMeasure P n) ≤ 1 :=
        (integral_mono hΦ_int (integrable_const 1) hΦ1).trans_eq (by simp)
      have hrhs : 1 ≤ 20 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) := by
        rw [show 20 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) =
            (20 * (d : ℝ) * truncLog (Real.exp 1 * L / d)) / L by ring, le_div_iff₀ hL_pos]
        nlinarith [two_le_truncLog (Real.exp 1 * L / d)]
      exact hlhs.trans hrhs
    · push Not at hsmall
      rw [← setIntegral_univ, ← biUnion_hitSetEvent_univ R n,
        integral_biUnion_finset (Finset.univ : Finset (Finset (Fin n)))
          (fun I _ ↦ measurableSet_hitSetEvent hR I)
          (pairwiseDisjoint_hitSetEvent R n) (fun _ _ ↦ hΦ_int.integrableOn)]
      let K : ℝ := 12 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L)
      have hK_nn : 0 ≤ K := mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg d) (truncLog_pos _).le) hL_pos.le)
      have hsum := sum_hitSetEvent_le_add_exp P hR n hK_nn
        (fun I hm_le ↦ by
          have hm1 : 1 ≤ I.card := by
            have : (1 : ℝ) < (I.card : ℝ) := by linarith
            exact_mod_cast this.le
          refine setIntegral_hitSetEvent_le_mul P hR hPR I hΦ_meas hΦ0 hΦ1 fun v ↦ ?_
          have hfib := fiber_integral_pacError_cond_le hd1 hvc P hf hPR herm I hm1 v
          have hmono := mul_truncLog_two_exp_div_le (d := d) hL_pos hm_le
          refine hfib.trans ?_
          dsimp [K]
          rw [show 6 * (d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card =
              6 * ((d : ℝ) * truncLog (2 * Real.exp 1 * I.card / d) / I.card) by ring]
          linarith)
        (fun _ _ ↦ (setIntegral_mono hΦ_int.integrableOn (integrable_const 1).integrableOn
          hΦ1).trans_eq (by simp))
      have hexp_le : Real.exp (-(P.real R * n) / 8) ≤
          4 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) := by
        have h1 : L / 8 ≤ Real.exp (L / 8) := by linarith [Real.add_one_le_exp (L / 8)]
        have hinv : Real.exp (-(P.real R * n) / 8) ≤ 8 / L := by
          rw [show -(P.real R * n) / 8 = -(L / 8) by dsimp [L]; ring, Real.exp_neg]
          exact (inv_anti₀ (by linarith) h1).trans_eq (by ring)
        have h8 : 8 / L ≤ 4 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) := by
          rw [show 4 * ((d : ℝ) * truncLog (Real.exp 1 * L / d) / L) =
            (4 * ((d : ℝ) * truncLog (Real.exp 1 * L / d))) / L by ring]
          exact div_le_div_of_nonneg_right
            (by nlinarith [two_le_truncLog (Real.exp 1 * L / d)]) hL_pos.le
        exact hinv.trans h8
      have hnn : 0 ≤ (d : ℝ) * truncLog (Real.exp 1 * L / d) / L :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg d) (truncLog_pos _).le) hL_pos.le
      dsimp [K] at hsum; linarith

/-- Expected conditional generalization error bound for a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem expected_pacError_cond_le_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n) :
    ∫ S, pacError (cond P R) f_star (learnedFun f_hat f_star S) ∂(iidSampleMeasure P n) ≤
      20 * ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n)) :=
  expected_pacError_cond_le hvc.hasVCDimFunLe P hf hR hPR herm hn

end ExpectedConditional

end Papers.arxiv_2403_08831
