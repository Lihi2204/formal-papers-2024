module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu
   Ye, Yisen Wang, Stefanie Jegelka, "Understanding the Role of Equivariance in Self-supervised
   Learning", arXiv:2411.06508 (v1), https://arxiv.org/abs/2411.06508. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.PredictiveInformation
public import PaperLib.Probability.GraphicalModel.Faithfulness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.InformationTheory.Entropy.MarkovChain

/-!
# Causal Explaining-Away Model of Equivariant Self-Supervised Learning (`arXiv:2411.06508v1`)

Formalization of Section 3 Proposition 1 (`\label{prop:uselss-equivariance}`), the 7-vertex causal
directed acyclic graph in Section 4.1 Figure 2 (`\label{fig:causal}`), Appendix A.2 Lemma 2
(`\label{lemma:pgm}`), Section 4.1 Lemma 1 (`\label{thm:explaining-away}` and Eq. (2)
`\label{eq:MI-inequality}`), Section 4.1 Theorem 1 (`\label{thm:representation-mi-inequality}`),
the synergy design principles in Section 4.2 (`\label{sec:principles}`), and the
$\mathcal{V}$-information explaining-away theorem in Appendix C.2 Theorem 5
(`\label{thm:explaining-away-v}`) of Wang et al., *"Understanding the Role of Equivariance in
Self-supervised Learning"* (`arXiv:2411.06508v1`, <https://arxiv.org/abs/2411.06508>).

All declarations are proved under standard Lean axioms.

## Main declarations

- Direct concatenation and useless equivariance: `Papers.«arxiv-2411.06508».directConcat`,
  `Papers.«arxiv-2411.06508».dcProjectionEncoder`, `Papers.«arxiv-2411.06508».dcPrefixProjection`,
  `Papers.«arxiv-2411.06508».dcProjectionEncoder_directConcat`,
  `Papers.«arxiv-2411.06508».prob_classifier_eq_le_sup_of_indepFun`,
  `Papers.«arxiv-2411.06508».prob_classifier_eq_inv_card_of_indepFun_uniform`,
  `Papers.«arxiv-2411.06508».useless_equivariance_directConcat`,
  `Papers.«arxiv-2411.06508».toReal_mutualInfoRV_dcProjectionEncoder_emb`,
  `Papers.«arxiv-2411.06508».condEntropyRVReal_aug_directConcat_eq_zero`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_aug_directConcat_eq_zero`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_eq_zero_of_class_det`,
  `Papers.«arxiv-2411.06508».exists_useless_equivariance_witness`
- E-SSL 7-vertex causal graph and d-separation: `Papers.«arxiv-2411.06508».ESSLNode`,
  `Papers.«arxiv-2411.06508».esslCausalGraph`,
  `Papers.«arxiv-2411.06508».isAcyclic_esslCausalGraph`,
  `Papers.«arxiv-2411.06508».dSeparated_esslCausalGraph_augVar_classVar_empty`,
  `Papers.«arxiv-2411.06508».not_dSeparated_esslCausalGraph_augVar_classVar_augInput`,
  `Papers.«arxiv-2411.06508».not_dSeparated_esslCausalGraph_augVar_classVar_repr`,
  `Papers.«arxiv-2411.06508».not_dSeparated_esslCausalGraph_augVar_styleVar_augInput`,
  `Papers.«arxiv-2411.06508».not_dSeparated_esslCausalGraph_augVar_intrinsicEqVar_augInput`,
  `Papers.«arxiv-2411.06508».not_dSeparated_esslCausalGraph_intrinsicEqVar_classVar_augInput`
- Almost-everywhere faithfulness and explaining-away in E-SSL:
  `Papers.«arxiv-2411.06508».configCondIndep_singleton_empty_iff_indepFun`,
  `Papers.«arxiv-2411.06508».configCondIndep_singleton_iff_condMutualInfoRVReal_eq_zero`,
  `Papers.«arxiv-2411.06508».not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos`,
  `Papers.«arxiv-2411.06508».volume_isOpenSimplexProd_esslCausalGraph_pos`,
  `Papers.«arxiv-2411.06508».volume_not_isFaithful_esslCausalGraph_eq_zero`,
  `Papers.«arxiv-2411.06508».ae_isFaithful_esslCausalGraph`,
  `Papers.«arxiv-2411.06508».explaining_away_essl_ae`
- Class features improve equivariant prediction:
  `Papers.«arxiv-2411.06508».condEntropyRVReal_append_injective`,
  `Papers.«arxiv-2411.06508».toReal_mutualInfoRV_append_injective`,
  `Papers.«arxiv-2411.06508».toReal_mutualInfoRV_lt_append_of_pos`,
  `Papers.«arxiv-2411.06508».toReal_mutualInfoRV_le_append_right`,
  `Papers.«arxiv-2411.06508».toReal_mutualInfoRV_class_append_injective`,
  `Papers.«arxiv-2411.06508».class_features_improve_equivariant_prediction_ae`,
  `Papers.«arxiv-2411.06508».class_features_improve_equivariant_prediction_equiv_ae`
- $\mathcal{V}$-information explaining-away and restricted-family counterexample:
  `Papers.«arxiv-2411.06508».explaining_away_vInfo_univ_ae`,
  `Papers.«arxiv-2411.06508».condPredictiveInfoReal_constPredictiveFamily`,
  `Papers.«arxiv-2411.06508».exists_counterexample_explaining_away_vInfo_const`

## Source correspondence

- Section 3, Proposition 1 (`\label{prop:uselss-equivariance}`, `main.tex` lines 131–134, 407–410):
  `directConcat`, `dcProjectionEncoder`, `dcProjectionEncoder_directConcat`,
  `prob_classifier_eq_le_sup_of_indepFun`, `prob_classifier_eq_inv_card_of_indepFun_uniform`,
  `useless_equivariance_directConcat`, `toReal_mutualInfoRV_dcProjectionEncoder_emb`,
  `exists_useless_equivariance_witness`
- Section 4.2, Principles I–III (`\label{sec:principles}`, `main.tex` lines 257–282):
  `condEntropyRVReal_aug_directConcat_eq_zero`, `condMutualInfoRVReal_aug_directConcat_eq_zero`,
  `pos_condEntropyRVReal_of_pos_synergy`, `condEntropyRVReal_prod_class_eq_of_class_det`,
  `condMutualInfoRVReal_eq_zero_of_class_det`,
  `not_dSeparated_esslCausalGraph_augVar_styleVar_augInput`
- Section 4.1, Figure 2 (`\label{fig:causal}`, `main.tex` lines 168–188) and Footnote 2 (`main.tex`
  line 203): `ESSLNode`, `esslCausalGraph`, `isAcyclic_esslCausalGraph`,
  `dSeparated_esslCausalGraph_augVar_classVar_empty`,
  `not_dSeparated_esslCausalGraph_augVar_classVar_augInput`,
  `not_dSeparated_esslCausalGraph_augVar_classVar_repr`,
  `not_dSeparated_esslCausalGraph_augVar_intrinsicEqVar_augInput`,
  `not_dSeparated_esslCausalGraph_intrinsicEqVar_classVar_augInput`
- Appendix A.2, Lemma 2 (`\label{lemma:pgm}`, `main.tex` lines 417–423, via
  `ProbabilityTheory.ae_isFaithful_cptOfParam` and
  `ProbabilityTheory.volume_not_isFaithfulBayesianNetwork_eq_zero`):
  `volume_not_isFaithful_esslCausalGraph_eq_zero`, `ae_isFaithful_esslCausalGraph`
- Section 4.1, Lemma 1 (`\label{thm:explaining-away}`) and Eq. (2) (`\label{eq:MI-inequality}`,
  `main.tex` lines 191–202, 412–425):
  `configCondIndep_singleton_iff_condMutualInfoRVReal_eq_zero`,
  `not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos`,
  `volume_isOpenSimplexProd_esslCausalGraph_pos`, `explaining_away_essl_ae`
- Section 4.1, Theorem 1 (`\label{thm:representation-mi-inequality}`, `main.tex` lines 205–208,
  427–437): `condEntropyRVReal_append_injective`, `toReal_mutualInfoRV_append_injective`,
  `toReal_mutualInfoRV_lt_append_of_pos`, `toReal_mutualInfoRV_le_append_right`,
  `class_features_improve_equivariant_prediction_ae`,
  `class_features_improve_equivariant_prediction_equiv_ae`
- Appendix C.2, Theorem 5 (`\label{thm:explaining-away-v}`, `main.tex` lines 688–695):
  `explaining_away_vInfo_univ_ae`, `condPredictiveInfoReal_constPredictiveFamily`,
  `exists_counterexample_explaining_away_vInfo_const`
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Function InformationTheory MeasureTheory ProbabilityTheory Relation Set
  TauCeti.Probability WithLp

namespace Papers.arxiv_2411_06508

/-! ### 1. Direct Concatenation, Useless Equivariance, and Synergy Principles -/

section DirectConcatenation

/-- Direct concatenation $[\bar{x}, a] \in \mathbb{R}^{d + d'}$ of a raw input vector
`xBar : EuclideanSpace ℝ (Fin d)` and an augmentation vector `a : EuclideanSpace ℝ (Fin d')`. -/
def directConcat {d d' : ℕ} (xBar : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d')) : EuclideanSpace ℝ (Fin (d + d')) :=
  toLp 2 (Fin.append (ofLp xBar) (ofLp a))

lemma directConcat_def {d d' : ℕ} (xBar : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d')) :
    directConcat xBar a = toLp 2 (Fin.append (ofLp xBar) (ofLp a)) := by rfl

@[simp] lemma directConcat_castAdd {d d' : ℕ} (xBar : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d')) (i : Fin d) :
    directConcat xBar a (Fin.castAdd d' i) = xBar i := Fin.append_left (ofLp xBar) (ofLp a) i

@[simp] lemma directConcat_natAdd {d d' : ℕ} (xBar : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d')) (i : Fin d') :
    directConcat xBar a (Fin.natAdd d i) = a i := Fin.append_right (ofLp xBar) (ofLp a) i

/-- Direct concatenation is jointly injective in both arguments. -/
@[simp] theorem directConcat_inj {d d' : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {a₁ a₂ : EuclideanSpace ℝ (Fin d')} :
    directConcat x₁ a₁ = directConcat x₂ a₂ ↔ x₁ = x₂ ∧ a₁ = a₂ := by
  refine ⟨fun h ↦ ⟨PiLp.ext fun i ↦ ?_, PiLp.ext fun j ↦ ?_⟩, fun ⟨hx, ha⟩ ↦ hx ▸ ha ▸ rfl⟩
  · simpa only [directConcat_castAdd] using congrArg (fun v ↦ v (Fin.castAdd d' i)) h
  · simpa only [directConcat_natAdd] using congrArg (fun v ↦ v (Fin.natAdd d j)) h

/-- Continuity of `directConcat` on the product Euclidean space. -/
theorem continuous_directConcat (d d' : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
      directConcat p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst
  · simp only [Fin.append_right]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d' ↦ ℝ) j).comp continuous_snd

/-- Measurability of `directConcat` on the product Euclidean space. -/
theorem measurable_directConcat (d d' : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
      directConcat p.1 p.2 := (continuous_directConcat d d').measurable

/-- Continuous linear encoder $f : \mathbb{R}^{d + d'} \to \mathbb{R}^{d'}$ projecting onto the
last $d'$ coordinates $f(x)_i = x_{d + i}$. -/
def dcProjectionEncoder (d d' : ℕ) :
    EuclideanSpace ℝ (Fin (d + d')) →L[ℝ] EuclideanSpace ℝ (Fin d') :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d' ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d' ↦
      PiLp.proj (p := 2) (β := fun _ : Fin (d + d') ↦ ℝ) (Fin.natAdd d i))

lemma dcProjectionEncoder_def (d d' : ℕ) :
    dcProjectionEncoder d d' =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d' ↦ ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d' ↦
          PiLp.proj (p := 2) (β := fun _ : Fin (d + d') ↦ ℝ) (Fin.natAdd d i)) := by rfl

@[simp] lemma dcProjectionEncoder_apply_coord (d d' : ℕ) (x : EuclideanSpace ℝ (Fin (d + d')))
    (i : Fin d') : dcProjectionEncoder d d' x i = x (Fin.natAdd d i) := by rfl

/-- Applying `dcProjectionEncoder d d'` to `directConcat xBar a` recovers `a` exactly. -/
@[simp] theorem dcProjectionEncoder_directConcat {d d' : ℕ} (xBar : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d')) : dcProjectionEncoder d d' (directConcat xBar a) = a :=
  PiLp.ext fun i ↦ directConcat_natAdd xBar a i

/-- Continuous linear projection onto the first $d$ coordinates of $\mathbb{R}^{d + d'}$. -/
def dcPrefixProjection (d d' : ℕ) :
    EuclideanSpace ℝ (Fin (d + d')) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦
      PiLp.proj (p := 2) (β := fun _ : Fin (d + d') ↦ ℝ) (Fin.castAdd d' i))

lemma dcPrefixProjection_def (d d' : ℕ) :
    dcPrefixProjection d d' =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d ↦
          PiLp.proj (p := 2) (β := fun _ : Fin (d + d') ↦ ℝ) (Fin.castAdd d' i)) := by rfl

@[simp] lemma dcPrefixProjection_apply_coord (d d' : ℕ) (x : EuclideanSpace ℝ (Fin (d + d')))
    (i : Fin d) : dcPrefixProjection d d' x i = x (Fin.castAdd d' i) := by rfl

/-- Applying `dcPrefixProjection d d'` to `directConcat xBar a` recovers `xBar` exactly. -/
@[simp] theorem dcPrefixProjection_directConcat {d d' : ℕ} (xBar : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d')) : dcPrefixProjection d d' (directConcat xBar a) = xBar :=
  PiLp.ext fun i ↦ directConcat_castAdd xBar a i

private lemma exists_measurable_leftInverse_of_injective {α β : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
    (hf : Function.Injective f) : ∃ g : β → α, Measurable g ∧ ∀ a : α, g (f a) = a := by
  classical
  let a₀ : α := Classical.arbitrary α
  let g : β → α := fun y ↦ if h : ∃ a : α, f a = y then Classical.choose h else a₀
  have hgf : ∀ a : α, g (f a) = a := fun a ↦ by
    dsimp only [g]; split_ifs with hex
    exacts [hf (Classical.choose_spec hex), (hex ⟨a, rfl⟩).elim]
  have hsub : ∀ s : Set α, a₀ ∉ s → g ⁻¹' s ⊆ Set.range f := fun s ha₀ y hy ↦ by
    rw [Set.mem_preimage] at hy; dsimp only [g] at hy; split_ifs at hy with hex
    exacts [hex, (ha₀ hy).elim]
  refine ⟨g, fun s _ ↦ ?_, hgf⟩
  by_cases ha₀ : a₀ ∈ s
  · rw [← MeasurableSet.compl_iff, ← Set.preimage_compl]
    exact ((Set.finite_range f).subset (hsub sᶜ (by simp [ha₀]))).countable.measurableSet
  · exact ((Set.finite_range f).subset (hsub s ha₀)).countable.measurableSet

private lemma prob_classifier_eq_sum_mul_of_indepFun {Ω β αC : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Fintype αC] [MeasurableSpace αC] [MeasurableSingletonClass αC]
    {Z : Ω → β} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hC : Measurable C) (hind : Z ⟂ᵢ[P] C) (g : β → αC) (hg : Measurable g) :
    P.real {ω | g (Z ω) = C ω} =
      ∑ c : αC, P.real ((g ∘ Z) ⁻¹' {c}) * P.real (C ⁻¹' {c}) ∧
      ∑ c : αC, P.real ((g ∘ Z) ⁻¹' {c}) = 1 := by
  classical
  set Y : Ω → αC := g ∘ Z
  have hY : Measurable Y := hg.comp hZ
  have hindY : Y ⟂ᵢ[P] C := hind.comp hg measurable_id
  have hunion : {ω | g (Z ω) = C ω} = ⋃ c ∈ (Finset.univ : Finset αC), Y ⁻¹' {c} ∩ C ⁻¹' {c} := by
    ext ω; simp [Y, eq_comm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset αC) : Set αC)
      fun c ↦ Y ⁻¹' {c} ∩ C ⁻¹' {c} :=
    fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  have hsumY : ∑ c : αC, P.real (Y ⁻¹' {c}) = 1 := by
    have hu : (⋃ c ∈ (Finset.univ : Finset αC), Y ⁻¹' {c}) = Set.univ := by ext ω; simp
    have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset αC) : Set αC) fun c ↦ Y ⁻¹' {c} :=
      fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← measureReal_biUnion_finset hd fun c _ ↦ hY (measurableSet_singleton c), hu, probReal_univ]
  refine ⟨?_, hsumY⟩
  rw [hunion, measureReal_biUnion_finset hdisj fun c _ ↦
    (hY (measurableSet_singleton c)).inter (hC (measurableSet_singleton c))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.real, IndepFun.measure_inter_preimage_eq_mul hindY {c} {c}
    (measurableSet_singleton c) (measurableSet_singleton c), ENNReal.toReal_mul]; rfl

/-- If `Z` and `C` are independent under `P`, then for every measurable classifier `g`, the
classification accuracy `P.real {ω | g (Z ω) = C ω}` is bounded above by the largest single-class
prior probability. -/
theorem prob_classifier_eq_le_sup_of_indepFun {Ω β αC : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Fintype αC] [Nonempty αC] [MeasurableSpace αC]
    [MeasurableSingletonClass αC] {Z : Ω → β} {C : Ω → αC} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : Measurable Z) (hC : Measurable C) (hind : Z ⟂ᵢ[P] C)
    (g : β → αC) (hg : Measurable g) :
    P.real {ω | g (Z ω) = C ω} ≤
      Finset.univ.sup' Finset.univ_nonempty (fun c ↦ P.real (C ⁻¹' {c})) := by
  obtain ⟨heq, hsum⟩ := prob_classifier_eq_sum_mul_of_indepFun hZ hC hind g hg
  set M := Finset.univ.sup' Finset.univ_nonempty (fun c ↦ P.real (C ⁻¹' {c}))
  rw [heq]
  calc
    ∑ c : αC, P.real ((g ∘ Z) ⁻¹' {c}) * P.real (C ⁻¹' {c})
      ≤ ∑ c : αC, P.real ((g ∘ Z) ⁻¹' {c}) * M :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun c' ↦ P.real (C ⁻¹' {c'})) (Finset.mem_univ c)) measureReal_nonneg
    _ = (∑ c : αC, P.real ((g ∘ Z) ⁻¹' {c})) * M := (Finset.sum_mul _ _ M).symm
    _ = M := by rw [hsum, one_mul]

/-- If `Z` and `C` are independent under `P` and `C` is uniformly distributed on `αC`, then every
measurable classifier `g` achieves exact random-guessing accuracy `1 / Fintype.card αC`. -/
theorem prob_classifier_eq_inv_card_of_indepFun_uniform {Ω β αC : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Fintype αC] [MeasurableSpace αC] [MeasurableSingletonClass αC]
    {Z : Ω → β} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hC : Measurable C) (hind : Z ⟂ᵢ[P] C)
    (hunif : ∀ c : αC, P.real (C ⁻¹' {c}) = 1 / (Fintype.card αC : ℝ))
    (g : β → αC) (hg : Measurable g) :
    P.real {ω | g (Z ω) = C ω} = 1 / (Fintype.card αC : ℝ) := by
  obtain ⟨heq, hsum⟩ := prob_classifier_eq_sum_mul_of_indepFun hZ hC hind g hg
  rw [heq, Finset.sum_congr rfl fun c _ ↦ by rw [hunif c], ← Finset.sum_mul, hsum, one_mul]

/-- **Useless equivariance under direct concatenation**: when `(XBar, C)` is independent of the
augmentation `A` in `ℝ^{d'}` and `X = [XBar, A]` is formed by `directConcat`, the continuous
linear encoder `f = dcProjectionEncoder d d'` recovers `A` identically (`f (X ω) = A ω`), carries
zero mutual information with `C`, and restricts every measurable downstream classifier `g` to
majority-prior guessing (and exact `1 / |αC|` random guessing when `C` is uniform). -/
theorem useless_equivariance_directConcat {Ω αC : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    [Fintype αC] [Nonempty αC] [MeasurableSpace αC] [MeasurableSingletonClass αC]
    {XBar : Ω → EuclideanSpace ℝ (Fin d)} {A : Ω → EuclideanSpace ℝ (Fin d')}
    {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P] (hA : Measurable A) (hC : Measurable C)
    (hind : (fun ω ↦ (XBar ω, C ω)) ⟂ᵢ[P] A) :
    ∃ f : EuclideanSpace ℝ (Fin (d + d')) →L[ℝ] EuclideanSpace ℝ (Fin d'),
      let Z : Ω → EuclideanSpace ℝ (Fin d') := fun ω ↦ f (directConcat (XBar ω) (A ω))
      (∀ ω, Z ω = A ω) ∧ Z ⟂ᵢ[P] C ∧ mutualInfoRV C Z P = 0 ∧
      (∀ g : EuclideanSpace ℝ (Fin d') → αC, Measurable g →
        P.real {ω | g (Z ω) = C ω} ≤
          Finset.univ.sup' Finset.univ_nonempty (fun c ↦ P.real (C ⁻¹' {c}))) ∧
      ((∀ c : αC, P.real (C ⁻¹' {c}) = 1 / (Fintype.card αC : ℝ)) →
        ∀ g : EuclideanSpace ℝ (Fin d') → αC, Measurable g →
          P.real {ω | g (Z ω) = C ω} = 1 / (Fintype.card αC : ℝ)) := by
  refine ⟨dcProjectionEncoder d d', ?_⟩
  have hZA : (fun ω ↦ dcProjectionEncoder d d' (directConcat (XBar ω) (A ω))) = A :=
    funext fun ω ↦ dcProjectionEncoder_directConcat (XBar ω) (A ω)
  have hAC : A ⟂ᵢ[P] C := (hind.comp measurable_snd measurable_id).symm
  refine ⟨fun ω ↦ dcProjectionEncoder_directConcat (XBar ω) (A ω), ?_, ?_, ?_, ?_⟩
  · rw [hZA]; exact hAC
  · rw [hZA, mutualInfoRV_eq_zero_iff_indepFun hC.aemeasurable hA.aemeasurable]; exact hAC.symm
  · intro g hg; simp only [dcProjectionEncoder_directConcat]
    exact prob_classifier_eq_le_sup_of_indepFun hA hC hAC g hg
  · intro hunif g hg; simp only [dcProjectionEncoder_directConcat]
    exact prob_classifier_eq_inv_card_of_indepFun_uniform hA hC hAC hunif g hg

/-- When a finite discrete augmentation `A₀ : Ω → αA` is embedded injectively into `ℝ^{d'}`, the
linear encoder `dcProjectionEncoder d d'` applied to `directConcat (XBar ω) (emb (A₀ ω))` attains
maximal mutual information `(mutualInfoRV A₀ Z P).toReal = shannonEntropyRVReal A₀ P`. -/
theorem toReal_mutualInfoRV_dcProjectionEncoder_emb {Ω αA : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    [Fintype αA] [MeasurableSpace αA] [MeasurableSingletonClass αA]
    (XBar : Ω → EuclideanSpace ℝ (Fin d)) {A₀ : Ω → αA} {emb : αA → EuclideanSpace ℝ (Fin d')}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hA₀ : AEMeasurable A₀ P) (hemb_inj : Function.Injective emb) (hemb_meas : Measurable emb) :
    (mutualInfoRV A₀
        (fun ω ↦ dcProjectionEncoder d d' (directConcat (XBar ω) (emb (A₀ ω)))) P).toReal =
      shannonEntropyRVReal A₀ P := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty αA := ⟨A₀ (Classical.arbitrary Ω)⟩
  obtain ⟨ret, hret_meas, hret_inv⟩ := exists_measurable_leftInverse_of_injective hemb_inj
  set Z : Ω → EuclideanSpace ℝ (Fin d') :=
    fun ω ↦ dcProjectionEncoder d d' (directConcat (XBar ω) (emb (A₀ ω)))
  have hZ_eq : Z = emb ∘ A₀ := funext fun ω ↦ dcProjectionEncoder_directConcat (XBar ω) (emb (A₀ ω))
  have hZ_meas : AEMeasurable Z P :=
    (hemb_meas.comp_aemeasurable hA₀).congr (Filter.EventuallyEq.of_eq hZ_eq.symm)
  have hA₀_eq : ret ∘ Z = A₀ := funext fun ω ↦ by simp [hZ_eq, hret_inv]
  have hle₁ : mutualInfoRV A₀ Z P ≤ mutualInfoRV A₀ A₀ P := by
    rw [hZ_eq]; exact mutualInfoRV_comp_le hA₀ hA₀ measurable_id hemb_meas
  have hle₂ : mutualInfoRV (id ∘ A₀) (ret ∘ Z) P ≤ mutualInfoRV A₀ Z P :=
    mutualInfoRV_comp_le hA₀ hZ_meas measurable_id hret_meas
  rw [show id ∘ A₀ = A₀ from rfl, hA₀_eq] at hle₂
  rw [le_antisymm hle₁ hle₂, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hA₀ hA₀,
    show condEntropyRVReal A₀ A₀ P = condEntropyRVReal (id ∘ A₀) A₀ P from rfl,
    condEntropyRVReal_comp_self (measurable_id : Measurable (id : αA → αA)) hA₀, sub_zero]

/-- **Synergy Principle I (lossless transformations have zero conditional uncertainty)**: for
discrete direct concatenation `(XBar ω, A₀ ω)`, `H(A₀ | X) = 0`. -/
theorem condEntropyRVReal_aug_directConcat_eq_zero {Ω αX αA : Type*} [MeasurableSpace Ω]
    [Fintype αX] [Fintype αA] [MeasurableSpace αX] [MeasurableSingletonClass αX]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    {XBar : Ω → αX} {A₀ : Ω → αA} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXBar : AEMeasurable XBar P) (hA₀ : AEMeasurable A₀ P) :
    condEntropyRVReal A₀ (fun ω ↦ (XBar ω, A₀ ω)) P = 0 := by
  have hnn := condEntropyRVReal_nonneg A₀ (fun ω ↦ (XBar ω, A₀ ω)) P
  have hle : condEntropyRVReal A₀ (fun ω ↦ (XBar ω, A₀ ω)) P ≤
      condEntropyRVReal A₀ (Prod.snd ∘ fun ω ↦ (XBar ω, A₀ ω)) P :=
    condEntropyRVReal_le_comp_right hA₀ (hXBar.prodMk hA₀)
      (measurable_snd : Measurable (Prod.snd : αX × αA → αA))
  have heq : (Prod.snd : αX × αA → αA) ∘ (fun ω ↦ (XBar ω, A₀ ω)) = A₀ := rfl
  rw [heq, show condEntropyRVReal A₀ A₀ P = condEntropyRVReal (id ∘ A₀) A₀ P from rfl,
    condEntropyRVReal_comp_self (measurable_id : Measurable (id : αA → αA)) hA₀] at hle
  linarith

/-- **Synergy Principle I (lossless transformations eliminate explaining-away)**: for discrete
direct concatenation `X ω = (XBar ω, A₀ ω)`, the explaining-away synergy `I(A₀; C | X)` vanishes
identically. -/
theorem condMutualInfoRVReal_aug_directConcat_eq_zero {Ω αX αA αC : Type*} [MeasurableSpace Ω]
    [Fintype αX] [Fintype αA] [Fintype αC] [MeasurableSpace αX] [MeasurableSingletonClass αX]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    {XBar : Ω → αX} {A₀ : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXBar : AEMeasurable XBar P) (hA₀ : AEMeasurable A₀ P) (hC : AEMeasurable C P) :
    condMutualInfoRVReal A₀ C (fun ω ↦ (XBar ω, A₀ ω)) P = 0 := by
  have hnonneg := condMutualInfoRVReal_nonneg hA₀ hC (hXBar.prodMk hA₀)
  have hsub := condMutualInfoRVReal_eq_cond_sub hA₀ hC (hXBar.prodMk hA₀)
  have h0 := condEntropyRVReal_aug_directConcat_eq_zero hXBar hA₀
  have hle := condEntropyRVReal_nonneg A₀ (fun ω ↦ (C ω, XBar ω, A₀ ω)) P
  linarith

/-- Contrapositive of Principle I: strictly positive synergy $I(A; C \mid X) > 0$ forces strictly
positive conditional augmentation uncertainty $H(A \mid X) > 0$ (the transformation must be
lossy). -/
theorem pos_condEntropyRVReal_of_pos_synergy {Ω αA αC αX : Type*} [MeasurableSpace Ω]
    [Fintype αA] [Fintype αC] [Fintype αX] [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αX] [MeasurableSingletonClass αX]
    {A : Ω → αA} {C : Ω → αC} {X : Ω → αX} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hC : AEMeasurable C P) (hX : AEMeasurable X P)
    (hpos : 0 < condMutualInfoRVReal A C X P) : 0 < condEntropyRVReal A X P := by
  have hsub := condMutualInfoRVReal_eq_cond_sub hA hC hX
  have hnn := condEntropyRVReal_nonneg A (fun ω ↦ (C ω, X ω)) P
  linarith

/-- **Synergy Principle II (class irrelevance under noisy direct concatenation)**: whenever `C` is
measurably determined by `X` (`C = π ∘ X`, such as `X ω = (C ω, ANoisy ω)` even when `ANoisy` adds
noise to `A` so `H(A | X) > 0`), conditioning further on `C` does not reduce uncertainty:
`H(A | X, C) = H(A | X)`. -/
theorem condEntropyRVReal_prod_class_eq_of_class_det {Ω αA αC αX : Type*} [MeasurableSpace Ω]
    [Fintype αA] [Fintype αC] [Fintype αX] [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αX] [MeasurableSingletonClass αX]
    {A : Ω → αA} {X : Ω → αX} {P : Measure Ω} [IsProbabilityMeasure P]
    {π : αX → αC} (hπ : Measurable π) (hA : AEMeasurable A P) (hX : AEMeasurable X P) :
    condEntropyRVReal A (fun ω ↦ (X ω, π (X ω))) P = condEntropyRVReal A X P := by
  have hfst : Measurable (Prod.fst : αX × αC → αX) := measurable_fst
  refine le_antisymm ?_ ?_
  · have hcomp : X = Prod.fst ∘ fun ω ↦ (X ω, π (X ω)) := rfl
    conv_rhs => rw [hcomp]
    exact condEntropyRVReal_le_comp_right hA (hX.prodMk (hπ.comp_aemeasurable hX)) hfst
  · have hcomp : (fun ω ↦ (X ω, π (X ω))) = (fun x ↦ (x, π x)) ∘ X := rfl
    rw [hcomp]; exact condEntropyRVReal_le_comp_right hA hX (measurable_id.prodMk hπ)

/-- **Synergy Principle II (zero synergy when class is decoupled)**: whenever `C = π ∘ X` (for
instance `X ω = (C ω, ANoisy ω)`), `I(A; C | X) = 0` regardless of `H(A | X)`. -/
theorem condMutualInfoRVReal_eq_zero_of_class_det {Ω αA αC αX : Type*} [MeasurableSpace Ω]
    [Fintype αA] [Fintype αC] [Fintype αX] [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αX] [MeasurableSingletonClass αX]
    {A : Ω → αA} {X : Ω → αX} {P : Measure Ω} [IsProbabilityMeasure P]
    {π : αX → αC} (hπ : Measurable π) (hA : AEMeasurable A P) (hX : AEMeasurable X P) :
    condMutualInfoRVReal A (π ∘ X) X P = 0 := by
  rw [condMutualInfoRVReal_comm hA (hπ.comp_aemeasurable hX) hX]
  have hnn := condMutualInfoRVReal_nonneg (hπ.comp_aemeasurable hX) hA hX
  have hsub := condMutualInfoRVReal_eq_cond_sub (hπ.comp_aemeasurable hX) hA hX
  have h0 := condEntropyRVReal_comp_self hπ hX
  have hle := condEntropyRVReal_nonneg (π ∘ X) (fun ω ↦ (A ω, X ω)) P
  linarith

/-- Non-vacuity witness for useless equivariance on `EuclideanSpace ℝ (Fin 1)` and
`EuclideanSpace ℝ (Fin 2)`: uniform binary class `C` and independent uniform binary augmentation
`A₀` embedded in `ℝ¹` satisfy `0 < H(A₀)`, maximal equivariance `I(A₀; Z) = H(A₀) = ln 2 > 0`,
`I(C; Z) = 0`, and exact `1 / 2` classification accuracy for every measurable classifier `g`. -/
theorem exists_useless_equivariance_witness :
    ∃ (P : Measure (Fin 2 × Fin 2)) (XBar : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1))
      (A₀ : Fin 2 × Fin 2 → Fin 2) (emb : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ Function.Injective emb ∧ Measurable emb ∧
      ((fun ω ↦ (XBar ω, ω.1)) ⟂ᵢ[P] (emb ∘ A₀)) ∧
      let Z := fun ω ↦ dcProjectionEncoder 1 1 (directConcat (XBar ω) (emb (A₀ ω)))
      0 < shannonEntropyRVReal A₀ P ∧
      (mutualInfoRV A₀ Z P).toReal = shannonEntropyRVReal A₀ P ∧
      mutualInfoRV Prod.fst Z P = 0 ∧
      ∀ g : EuclideanSpace ℝ (Fin 1) → Fin 2, Measurable g →
        P.real {ω | g (Z ω) = ω.1} = 1 / 2 := by
  let μ : Measure (Fin 2) := (PMF.uniformFintype (Fin 2)).toMeasure
  let P : Measure (Fin 2 × Fin 2) := μ.prod μ
  let emb : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ toLp 2 fun _ ↦ (k.val : ℝ)
  let XBar : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ emb ω.1
  let A₀ : Fin 2 × Fin 2 → Fin 2 := Prod.snd
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦
    Fin.ext (Nat.cast_injective (congrArg (fun v ↦ v 0) h))
  have hemb_meas : Measurable emb := Measurable.of_discrete
  have hind_fst_snd : (Prod.fst : Fin 2 × Fin 2 → Fin 2) ⟂ᵢ[P] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change P.map id = P.fst.prod P.snd; rw [Measure.map_id, Measure.fst_prod, Measure.snd_prod]
  have hind : (fun ω : Fin 2 × Fin 2 ↦ (XBar ω, ω.1)) ⟂ᵢ[P] (emb ∘ A₀) :=
    hind_fst_snd.comp (hemb_meas.prodMk measurable_id) hemb_meas
  have hunif : ∀ c : Fin 2, P.real (Prod.fst ⁻¹' {c}) = 1 / (Fintype.card (Fin 2) : ℝ) := fun c ↦ by
    have hPc : P (Prod.fst ⁻¹' {c}) = μ {c} := by
      rw [← Measure.fst_apply (measurableSet_singleton c), Measure.fst_prod]
    rw [Fintype.card_fin, Nat.cast_ofNat, Measure.real, hPc,
      PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c), PMF.uniformFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hH : shannonEntropyRVReal A₀ P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, show P.map A₀ = μ from Measure.snd_prod,
      shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
      Fintype.card_fin, Nat.cast_ofNat]
  have hZeq : (fun ω ↦ dcProjectionEncoder 1 1 (directConcat (XBar ω) (emb (A₀ ω)))) = emb ∘ A₀ :=
    funext fun _ ↦ dcProjectionEncoder_directConcat _ _
  have hind_CA : Prod.fst ⟂ᵢ[P] (emb ∘ A₀) := hind_fst_snd.comp measurable_id hemb_meas
  refine ⟨P, XBar, A₀, emb, inferInstance, hemb_inj, hemb_meas, hind, hH ▸ Real.log_pos one_lt_two,
    toReal_mutualInfoRV_dcProjectionEncoder_emb XBar measurable_snd.aemeasurable hemb_inj
      hemb_meas, ?_, fun g hg ↦ ?_⟩
  · rw [hZeq, mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      (hemb_meas.comp measurable_snd).aemeasurable]; exact hind_CA
  · simp only [dcProjectionEncoder_directConcat]
    have hcard2 : (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) = 1 / 2 := by norm_num
    rw [← hcard2]
    exact prob_classifier_eq_inv_card_of_indepFun_uniform
      (hemb_meas.comp measurable_snd) measurable_fst hind_CA.symm hunif g hg

end DirectConcatenation

/-! ### 2. The 7-Vertex E-SSL Causal Directed Acyclic Graph and d-Separation -/

section ESSLCausalGraph

/-- The 7 random-variable vertices of the equivariant self-supervised learning causal graph. -/
inductive ESSLNode : Type
  /-- Semantic class variable $C$. -/
  | classVar
  /-- Style variable $S$ irrelevant to semantics and targeted equivariance. -/
  | styleVar
  /-- Intrinsic equivariance variable $\bar{A}$. -/
  | intrinsicEqVar
  /-- Raw unaugmented input $\bar{X}$. -/
  | rawInput
  /-- Independently sampled augmentation variable $A$. -/
  | augVar
  /-- Transformed (augmented) input $X$. -/
  | augInput
  /-- Learned feature representation $Z$. -/
  | repr
  deriving DecidableEq, Repr

/-- Explicit bijection between `ESSLNode` and `Fin 7` in topological order. -/
def esslNodeEquivFin7 : ESSLNode ≃ Fin 7 where
  toFun
    | .classVar => 0 | .styleVar => 1 | .intrinsicEqVar => 2 | .rawInput => 3
    | .augVar => 4 | .augInput => 5 | .repr => 6
  invFun
    | ⟨0, _⟩ => .classVar | ⟨1, _⟩ => .styleVar | ⟨2, _⟩ => .intrinsicEqVar
    | ⟨3, _⟩ => .rawInput | ⟨4, _⟩ => .augVar | ⟨5, _⟩ => .augInput | ⟨6, _⟩ => .repr
  left_inv u := by cases u <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Finite enumeration of the 7 vertices of `ESSLNode`. -/
instance instFintypeESSLNode : Fintype ESSLNode := Fintype.ofEquiv (Fin 7) esslNodeEquivFin7.symm

/-- Default vertex (`classVar`) of `ESSLNode`. -/
instance instInhabitedESSLNode : Inhabited ESSLNode := ⟨.classVar⟩

/-- `ESSLNode` has exactly `7` vertices. -/
@[simp] theorem card_esslNode : Fintype.card ESSLNode = 7 := by
  rw [Fintype.card_congr esslNodeEquivFin7, Fintype.card_fin]

/-- The 7-vertex, 6-edge causal directed graph of E-SSL:
$C \to \bar{X}$, $S \to \bar{X}$, $\bar{A} \to \bar{X}$, $\bar{X} \to X$, $A \to X$, and
$X \to Z$. -/
def esslCausalGraph : Digraph ESSLNode where
  Adj u v :=
    ((u = .classVar ∨ u = .styleVar ∨ u = .intrinsicEqVar) ∧ v = .rawInput) ∨
    ((u = .rawInput ∨ u = .augVar) ∧ v = .augInput) ∨ (u = .augInput ∧ v = .repr)

lemma esslCausalGraph_def :
    esslCausalGraph = ⟨fun u v ↦
      ((u = .classVar ∨ u = .styleVar ∨ u = .intrinsicEqVar) ∧ v = .rawInput) ∨
      ((u = .rawInput ∨ u = .augVar) ∧ v = .augInput) ∨ (u = .augInput ∧ v = .repr)⟩ := by rfl

@[simp] theorem esslCausalGraph_adj {u v : ESSLNode} :
    esslCausalGraph.Adj u v ↔
      ((u = .classVar ∨ u = .styleVar ∨ u = .intrinsicEqVar) ∧ v = .rawInput) ∨
      ((u = .rawInput ∨ u = .augVar) ∧ v = .augInput) ∨ (u = .augInput ∧ v = .repr) := .rfl

private lemma rank_lt_of_adj {u v : ESSLNode} (h : esslCausalGraph.Adj u v) :
    (esslNodeEquivFin7 u).val < (esslNodeEquivFin7 v).val := by
  cases u <;> cases v <;> simp [esslNodeEquivFin7] at h ⊢

private lemma rank_lt_of_transGen {u v : ESSLNode} (h : TransGen esslCausalGraph.Adj u v) :
    (esslNodeEquivFin7 u).val < (esslNodeEquivFin7 v).val := by
  induction h with
  | single hadj => exact rank_lt_of_adj hadj
  | tail _ hadj ih => exact ih.trans (rank_lt_of_adj hadj)

private lemma rank_le_of_reflTransGen {u v : ESSLNode} (h : ReflTransGen esslCausalGraph.Adj u v) :
    (esslNodeEquivFin7 u).val ≤ (esslNodeEquivFin7 v).val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (rank_lt_of_adj hadj).le

/-- The E-SSL causal graph `esslCausalGraph` is acyclic. -/
theorem isAcyclic_esslCausalGraph : esslCausalGraph.IsAcyclic :=
  fun _ hvv ↦ Nat.lt_irrefl _ (rank_lt_of_transGen hvv)

/-- The augmentation node `.augVar` is a source in `esslCausalGraph` (`inNeighborSet = ∅`). -/
@[simp] theorem inNeighborSet_esslCausalGraph_augVar :
    esslCausalGraph.inNeighborSet .augVar = ∅ := by ext u; simp [Digraph.mem_inNeighborSet_iff]

/-- In `esslCausalGraph`, `.augVar` is d-separated given `∅` from `{.classVar, .styleVar,
.intrinsicEqVar, .rawInput}`. -/
theorem dSeparated_esslCausalGraph_augVar_sources :
    esslCausalGraph.DSeparated {.augVar} {.classVar, .styleVar, .intrinsicEqVar, .rawInput} ∅ := by
  have hlocal := isAcyclic_esslCausalGraph.dSeparated_singleton_nonDescendants .augVar
  rw [inNeighborSet_esslCausalGraph_augVar, Set.sdiff_empty] at hlocal
  refine hlocal.mono_right fun w hw ↦ ?_
  rw [Digraph.mem_nonDescendants_iff]
  intro hreach
  have hle := rank_le_of_reflTransGen hreach
  rcases hw with rfl | rfl | rfl | rfl <;> simp [esslNodeEquivFin7] at hle

/-- Marginal d-separation of augmentation `A` and class `C` in `esslCausalGraph`. -/
theorem dSeparated_esslCausalGraph_augVar_classVar_empty :
    esslCausalGraph.DSeparated {.augVar} {.classVar} ∅ :=
  dSeparated_esslCausalGraph_augVar_sources.mono_right (by simp)

/-- Marginal d-separation of augmentation `A` and style `S` in `esslCausalGraph`. -/
theorem dSeparated_esslCausalGraph_augVar_styleVar_empty :
    esslCausalGraph.DSeparated {.augVar} {.styleVar} ∅ :=
  dSeparated_esslCausalGraph_augVar_sources.mono_right (by simp)

/-- Marginal d-separation of augmentation `A` and intrinsic equivariance $\bar{A}$ in
`esslCausalGraph`. -/
theorem dSeparated_esslCausalGraph_augVar_intrinsicEqVar_empty :
    esslCausalGraph.DSeparated {.augVar} {.intrinsicEqVar} ∅ :=
  dSeparated_esslCausalGraph_augVar_sources.mono_right (by simp)

/-- Marginal d-separation of augmentation `A` and raw input $\bar{X}$ in `esslCausalGraph`. -/
theorem dSeparated_esslCausalGraph_augVar_rawInput_empty :
    esslCausalGraph.DSeparated {.augVar} {.rawInput} ∅ :=
  dSeparated_esslCausalGraph_augVar_sources.mono_right (by simp)

private lemma skelAdj_fwd {u v : ESSLNode} (h : esslCausalGraph.Adj u v) :
    esslCausalGraph.toSimpleGraphInclusive.Adj u v :=
  ⟨isAcyclic_esslCausalGraph.isLoopless.ne_of_adj h, .inl h⟩

private lemma skelAdj_bwd {u v : ESSLNode} (h : esslCausalGraph.Adj v u) :
    esslCausalGraph.toSimpleGraphInclusive.Adj u v :=
  ⟨(isAcyclic_esslCausalGraph.isLoopless.ne_of_adj h).symm, .inr h⟩

private lemma not_dSeparated_augVar_of_rawInput_parent {u : ESSLNode}
    (hu : esslCausalGraph.Adj u .rawInput) (hu_ne_aug : u ≠ .augVar)
    (hu_ne_augIn : u ≠ .augInput) {S : Set ESSLNode}
    (haug_not : .augVar ∉ S) (hu_not : u ∉ S) (hraw_not : .rawInput ∉ S)
    (hanc : .augInput ∈ esslCausalGraph.ancestralClosure S) :
    ¬ esslCausalGraph.DSeparated {.augVar} {u} S := by
  have e₁ : esslCausalGraph.toSimpleGraphInclusive.Adj .augVar .augInput := skelAdj_fwd (by simp)
  have e₂ : esslCausalGraph.toSimpleGraphInclusive.Adj .augInput .rawInput := skelAdj_bwd (by simp)
  have e₃ : esslCausalGraph.toSimpleGraphInclusive.Adj .rawInput u := skelAdj_bwd hu
  let p : esslCausalGraph.toSimpleGraphInclusive.Walk .augVar u :=
    .cons e₁ (.cons e₂ (.cons e₃ .nil))
  intro hsep
  refine hsep (Set.mem_singleton _) (Set.mem_singleton _) p ⟨⟨haug_not, hu_not, ?_⟩, ?_⟩
  · intro k hk; change k + 1 < 3 at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine ⟨fun _ ↦ hanc, fun hnc ↦ (hnc ?_).elim⟩; dsimp [p]; simp
    · refine ⟨fun hc ↦ ?_, fun _ ↦ by dsimp [p]; exact hraw_not⟩
      dsimp [p] at hc; have hbad : esslCausalGraph.Adj .augInput .rawInput := hc.1; simp at hbad
  · rw [SimpleGraph.Walk.isPath_def]
    change ([ESSLNode.augVar, .augInput, .rawInput, u] : List ESSLNode).Nodup
    have hu_ne_raw : u ≠ .rawInput := isAcyclic_esslCausalGraph.isLoopless.ne_of_adj hu
    simp [hu_ne_aug.symm, hu_ne_augIn.symm, hu_ne_raw.symm]

/-- Conditioning on the augmented input `X` (`.augInput`) activates the collider trail
`A → X ← X̄ ← C`, so `{.augVar}` and `{.classVar}` are not d-separated given `{.augInput}`. -/
theorem not_dSeparated_esslCausalGraph_augVar_classVar_augInput :
    ¬ esslCausalGraph.DSeparated {.augVar} {.classVar} {.augInput} :=
  not_dSeparated_augVar_of_rawInput_parent (by simp) (by decide) (by decide)
    (by simp) (by simp) (by simp) ⟨.augInput, Set.mem_singleton _, .refl⟩

/-- Conditioning on the representation `Z` (`.repr`), a descendant of the collider `X`, activates
`A → X ← X̄ ← C`, so `{.augVar}` and `{.classVar}` are not d-separated given `{.repr}`. -/
theorem not_dSeparated_esslCausalGraph_augVar_classVar_repr :
    ¬ esslCausalGraph.DSeparated {.augVar} {.classVar} {.repr} :=
  not_dSeparated_augVar_of_rawInput_parent (by simp) (by decide) (by decide)
    (by simp) (by simp) (by simp) ⟨.repr, Set.mem_singleton _, .single (by simp)⟩

/-- **Synergy Principle III (style shortcut)**: conditioning on `X` activates `A → X ← X̄ ← S`, so
`{.augVar}` and `{.styleVar}` are not d-separated given `{.augInput}`. -/
theorem not_dSeparated_esslCausalGraph_augVar_styleVar_augInput :
    ¬ esslCausalGraph.DSeparated {.augVar} {.styleVar} {.augInput} :=
  not_dSeparated_augVar_of_rawInput_parent (by simp) (by decide) (by decide)
    (by simp) (by simp) (by simp) ⟨.augInput, Set.mem_singleton _, .refl⟩

/-- Conditioning on `Z` (`.repr`) also leaves `{.augVar}` and `{.styleVar}` d-connected. -/
theorem not_dSeparated_esslCausalGraph_augVar_styleVar_repr :
    ¬ esslCausalGraph.DSeparated {.augVar} {.styleVar} {.repr} :=
  not_dSeparated_augVar_of_rawInput_parent (by simp) (by decide) (by decide)
    (by simp) (by simp) (by simp) ⟨.repr, Set.mem_singleton _, .single (by simp)⟩

/-- Conditioning on `X` (`.augInput`) activates `A → X ← X̄ ← Ā`, so `{.augVar}` and
`{.intrinsicEqVar}` are not d-separated given `{.augInput}`. -/
theorem not_dSeparated_esslCausalGraph_augVar_intrinsicEqVar_augInput :
    ¬ esslCausalGraph.DSeparated {.augVar} {.intrinsicEqVar} {.augInput} :=
  not_dSeparated_augVar_of_rawInput_parent (by simp) (by decide) (by decide)
    (by simp) (by simp) (by simp) ⟨.augInput, Set.mem_singleton _, .refl⟩

/-- Conditioning on `Z` (`.repr`) activates `A → X ← X̄ ← Ā`, so `{.augVar}` and
`{.intrinsicEqVar}` are not d-separated given `{.repr}`. -/
theorem not_dSeparated_esslCausalGraph_augVar_intrinsicEqVar_repr :
    ¬ esslCausalGraph.DSeparated {.augVar} {.intrinsicEqVar} {.repr} :=
  not_dSeparated_augVar_of_rawInput_parent (by simp) (by decide) (by decide)
    (by simp) (by simp) (by simp) ⟨.repr, Set.mem_singleton _, .single (by simp)⟩

private lemma not_dSeparated_intrinsicEqVar_classVar_of_anc {S : Set ESSLNode}
    (hi_not : .intrinsicEqVar ∉ S) (hc_not : .classVar ∉ S)
    (hanc : .rawInput ∈ esslCausalGraph.ancestralClosure S) :
    ¬ esslCausalGraph.DSeparated {.intrinsicEqVar} {.classVar} S := by
  have e₁ : esslCausalGraph.toSimpleGraphInclusive.Adj .intrinsicEqVar .rawInput :=
    skelAdj_fwd (by simp)
  have e₂ : esslCausalGraph.toSimpleGraphInclusive.Adj .rawInput .classVar := skelAdj_bwd (by simp)
  let p : esslCausalGraph.toSimpleGraphInclusive.Walk .intrinsicEqVar .classVar :=
    .cons e₁ (.cons e₂ .nil)
  intro hsep
  refine hsep (Set.mem_singleton _) (Set.mem_singleton _) p ⟨⟨hi_not, hc_not, ?_⟩, ?_⟩
  · intro k hk; change k + 1 < 2 at hk; obtain rfl : k = 0 := by omega
    refine ⟨fun _ ↦ by dsimp [p]; exact hanc, fun hnc ↦ (hnc ?_).elim⟩; dsimp [p]; simp
  · rw [SimpleGraph.Walk.isPath_def]
    change ([ESSLNode.intrinsicEqVar, .rawInput, .classVar] : List ESSLNode).Nodup; decide

/-- Conditioning on raw input $\bar{X}$ activates the collider
$\bar{A} \to \bar{X} \leftarrow C$. -/
theorem not_dSeparated_esslCausalGraph_intrinsicEqVar_classVar_rawInput :
    ¬ esslCausalGraph.DSeparated {.intrinsicEqVar} {.classVar} {.rawInput} :=
  not_dSeparated_intrinsicEqVar_classVar_of_anc (by simp) (by simp)
    ⟨.rawInput, Set.mem_singleton _, .refl⟩

/-- Conditioning on augmented input $X$ (a child of $\bar{X}$) activates the collider
$\bar{A} \to \bar{X} \leftarrow C$. -/
theorem not_dSeparated_esslCausalGraph_intrinsicEqVar_classVar_augInput :
    ¬ esslCausalGraph.DSeparated {.intrinsicEqVar} {.classVar} {.augInput} :=
  not_dSeparated_intrinsicEqVar_classVar_of_anc (by simp) (by simp)
    ⟨.augInput, Set.mem_singleton _, .single (by simp)⟩

/-- Conditioning on representation $Z$ (a descendant of $\bar{X}$) activates the collider
$\bar{A} \to \bar{X} \leftarrow C$. -/
theorem not_dSeparated_esslCausalGraph_intrinsicEqVar_classVar_repr :
    ¬ esslCausalGraph.DSeparated {.intrinsicEqVar} {.classVar} {.repr} :=
  not_dSeparated_intrinsicEqVar_classVar_of_anc (by simp) (by simp)
    ⟨.repr, Set.mem_singleton _,
      TransGen.to_reflTransGen (TransGen.head (by simp : esslCausalGraph.Adj .rawInput .augInput)
        (TransGen.single (by simp)))⟩

end ESSLCausalGraph

/-! ### 3. Almost-Everywhere Faithfulness and Explaining-Away in E-SSL -/

section ExplainingAway

private lemma condEntropyRVReal_prod_swap_right {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P =
      condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P := by
  let eSwap : Z × Y ≃ᵐ Y × Z := ⟨Equiv.prodComm Z Y, measurable_swap, measurable_swap⟩
  have h : (fun ω ↦ (V ω, W ω)) = ⇑eSwap ∘ fun ω ↦ (W ω, V ω) := rfl
  rw [h]; exact condEntropyRVReal_comp_equiv_right eSwap hU (hW.prodMk hV)

private lemma blockSigma_singleton_coord {V : Type*} {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] (u : V) :
    blockSigma (fun v (x : ∀ w, α w) ↦ x v) ({u} : Set V) =
      MeasurableSpace.comap (fun x : ∀ w, α w ↦ x u) inferInstance := by
  refine le_antisymm (blockSigma_le_iff.mpr ?_)
    (measurable_blockSigma_of_mem (Z := fun v (x : ∀ w, α w) ↦ x v)
      (Set.mem_singleton u)).comap_le
  rintro j rfl; exact comap_measurable _

private lemma blockSigma_empty_coord {V : Type*} {α : V → Type*} [∀ v, MeasurableSpace (α v)] :
    blockSigma (fun v (x : ∀ w, α w) ↦ x v) (∅ : Set V) =
      MeasurableSpace.comap (fun _ : ∀ w, α w ↦ ()) inferInstance := by
  refine le_antisymm (blockSigma_le_iff.mpr fun _ h ↦ h.elim) ?_
  rintro _ ⟨s, -, rfl⟩
  by_cases hs : () ∈ s
  · rw [show s = Set.univ by ext u; cases u; simp [hs], Set.preimage_univ]
    exact @MeasurableSet.univ _ (blockSigma (fun v (x : ∀ w, α w) ↦ x v) ∅)
  · rw [show s = ∅ by ext u; cases u; simp [hs], Set.preimage_empty]
    exact @MeasurableSet.empty _ (blockSigma (fun v (x : ∀ w, α w) ↦ x v) ∅)

/-- Marginal `configCondIndep hp {u} {v} ∅` is equivalent to measure-theoretic independence
`(fun x ↦ x u) ⟂ᵢ[hp.toPMF.toMeasure] (fun x ↦ x v)` on discrete finite configuration spaces. -/
theorem configCondIndep_singleton_empty_iff_indepFun {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, DiscreteMeasurableSpace (α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (u v : V) :
    configCondIndep hp {u} {v} ∅ ↔
      (fun x : ∀ w, α w ↦ x u) ⟂ᵢ[hp.toPMF.toMeasure] (fun x : ∀ w, α w ↦ x v) := by
  set P : Measure (∀ w, α w) := hp.toPMF.toMeasure
  have hu : Measurable fun x : ∀ w, α w ↦ x u := measurable_pi_apply u
  have hv : Measurable fun x : ∀ w, α w ↦ x v := measurable_pi_apply v
  rw [configCondIndep_iff_blockCondIndep, blockCondIndep_iff,
    blockSigma_singleton_coord u, blockSigma_singleton_coord v, blockSigma_empty_coord,
    subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero hu hv measurable_const,
    condMutualInfoRVReal_eq_cond_sub hu.aemeasurable hv.aemeasurable aemeasurable_const,
    condEntropyRVReal_const_right () hu.aemeasurable]
  let ePUnit : α v ≃ᵐ α v × Unit :=
    ⟨(Equiv.prodPUnit (α v)).symm, measurable_id.prodMk measurable_const,
      (measurable_fst : Measurable (Prod.fst : α v × Unit → α v))⟩
  have hpunit : (fun x : ∀ w, α w ↦ (x v, ())) = ⇑ePUnit ∘ fun x : ∀ w, α w ↦ x v := rfl
  rw [hpunit, condEntropyRVReal_comp_equiv_right ePUnit hu.aemeasurable hv.aemeasurable,
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hu.aemeasurable hv.aemeasurable,
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype (fun x ↦ x u) (fun x ↦ x v) P),
    mutualInfoRV_eq_zero_iff_indepFun hu.aemeasurable hv.aemeasurable]

/-- Singleton `configCondIndep hp {u} {v} {w}` is equivalent to vanishing conditional mutual
information `condMutualInfoRVReal (fun x ↦ x u) (fun x ↦ x v) (fun x ↦ x w) P = 0`. -/
theorem configCondIndep_singleton_iff_condMutualInfoRVReal_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, DiscreteMeasurableSpace (α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (u v w : V) :
    configCondIndep hp {u} {v} {w} ↔
      condMutualInfoRVReal (fun x ↦ x u) (fun x ↦ x v) (fun x ↦ x w) hp.toPMF.toMeasure = 0 := by
  rw [configCondIndep_iff_blockCondIndep, blockCondIndep_iff,
    blockSigma_singleton_coord u, blockSigma_singleton_coord v, blockSigma_singleton_coord w]
  exact subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero
    (measurable_pi_apply u) (measurable_pi_apply v) (measurable_pi_apply w)

/-- Failure of singleton conditional independence `¬ configCondIndep hp {u} {v} {w}` is equivalent
to strictly positive conditional mutual information `0 < condMutualInfoRVReal ...`. -/
theorem not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos {V : Type*} [Fintype V]
    [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, DiscreteMeasurableSpace (α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (u v w : V) :
    ¬ configCondIndep hp {u} {v} {w} ↔
      0 < condMutualInfoRVReal (fun x ↦ x u) (fun x ↦ x v) (fun x ↦ x w) hp.toPMF.toMeasure := by
  rw [configCondIndep_singleton_iff_condMutualInfoRVReal_eq_zero]
  have hnn := condMutualInfoRVReal_nonneg (measurable_pi_apply u).aemeasurable
    (measurable_pi_apply v).aemeasurable (measurable_pi_apply w).aemeasurable
    (P := hp.toPMF.toMeasure)
  exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), fun hpos ↦ hpos.ne'⟩

/-- The open product of conditional probability table simplices over `esslCausalGraph` has strictly
positive Lebesgue measure, confirming that almost-everywhere claims on the CPT simplex space are
non-vacuous. -/
theorem volume_isOpenSimplexProd_esslCausalGraph_pos {α : ESSLNode → Type*}
    [∀ v, Fintype (α v)] (a₀ : ∀ v, α v) : 0 < volume (isOpenSimplexProd esslCausalGraph a₀) :=
  volume_isOpenSimplexProd_pos esslCausalGraph a₀

/-- **Koller–Friedman faithfulness nullity on the E-SSL causal graph**: when every variable in
`esslCausalGraph` has at least `2` states, the set of CPT parameterizations inducing an unfaithful
Bayesian network distribution has Lebesgue measure zero. -/
theorem volume_not_isFaithful_esslCausalGraph_eq_zero {α : ESSLNode → Type*}
    [∀ v, Fintype (α v)] (hcard : ∀ v, 2 ≤ Fintype.card (α v)) (a₀ : ∀ v, α v) :
    volume {θ : cptParamIdx esslCausalGraph α a₀ → ℝ |
      ∃ (hK : IsCondProbTableFamily esslCausalGraph (cptOfParam esslCausalGraph a₀ θ)),
        ¬ IsFaithfulBayesianNetwork esslCausalGraph
          (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ))
          (@isProbDist_bayesianJointDist _ _ _ _
            (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
            _ _ _ isAcyclic_esslCausalGraph hK)} = 0 :=
  volume_not_isFaithfulBayesianNetwork_eq_zero hcard isAcyclic_esslCausalGraph a₀

/-- **Almost-everywhere faithfulness on the open CPT simplex of `esslCausalGraph`**: for almost
every `θ` in `isOpenSimplexProd esslCausalGraph a₀`, `cptOfParam esslCausalGraph a₀ θ` is a valid
CPT family inducing a strictly positive probability distribution faithful to `esslCausalGraph`. -/
theorem ae_isFaithful_esslCausalGraph {α : ESSLNode → Type*} [∀ v, Fintype (α v)]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) (a₀ : ∀ v, α v) :
    ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd esslCausalGraph a₀),
      ∃ (hp : IsProbDist (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ))),
        (∀ x : ∀ v, α v,
          0 < bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ) x) ∧
        IsFaithfulBayesianNetwork esslCausalGraph
          (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ)) hp := by
  have hmem : ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd esslCausalGraph a₀),
      θ ∈ isOpenSimplexProd esslCausalGraph a₀ :=
    ae_restrict_mem (isOpen_isOpenSimplexProd esslCausalGraph a₀).measurableSet
  filter_upwards [hmem, ae_isFaithful_cptOfParam hcard isAcyclic_esslCausalGraph a₀] with θ hθ hf
  have hK := mem_isOpenSimplexProd_imp_isCondProbTableFamily hθ
  exact ⟨@isProbDist_bayesianJointDist _ _ _ _
      (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
      _ _ _ isAcyclic_esslCausalGraph hK,
    bayesianJointDist_pos_of_mem_isOpenSimplexProd hθ, hf hK⟩

/-- **Explaining-away in E-SSL**: for almost every CPT parameterization `θ` in the open simplex
`isOpenSimplexProd esslCausalGraph a₀`, under the induced Bayesian joint law `P`:
1. $A \perp C$ marginally,
2. $A \not\perp C \mid X$ and $A \not\perp C \mid Z$,
3. $I(A; C \mid X) > 0$ and $I(A; C \mid Z) > 0$,
4. $H(A \mid Z, C) < H(A \mid Z)$ (synergy uncertainty reduction), and
5. $I(A; S \mid X) > 0$ (style shortcut synergy). -/
theorem explaining_away_essl_ae {α : ESSLNode → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) (a₀ : ∀ v, α v) :
    ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd esslCausalGraph a₀),
      ∃ hp : IsProbDist (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ)),
        let P : Measure (∀ v, α v) := hp.toPMF.toMeasure
        (fun x ↦ x .augVar) ⟂ᵢ[P] (fun x ↦ x .classVar) ∧
        ¬ configCondIndep hp {.augVar} {.classVar} {.augInput} ∧
        ¬ configCondIndep hp {.augVar} {.classVar} {.repr} ∧
        0 < condMutualInfoRVReal (fun x ↦ x .augVar) (fun x ↦ x .classVar)
              (fun x ↦ x .augInput) P ∧
        0 < condMutualInfoRVReal (fun x ↦ x .augVar) (fun x ↦ x .classVar)
              (fun x ↦ x .repr) P ∧
        condEntropyRVReal (fun x ↦ x .augVar) (fun x ↦ (x .repr, x .classVar)) P <
          condEntropyRVReal (fun x ↦ x .augVar) (fun x ↦ x .repr) P ∧
        0 < condMutualInfoRVReal (fun x ↦ x .augVar) (fun x ↦ x .styleVar)
              (fun x ↦ x .augInput) P := by
  filter_upwards [ae_isFaithful_esslCausalGraph hcard a₀] with θ hθ
  rcases hθ with ⟨hp, -, hfaith⟩
  have hf := isFaithfulBayesianNetwork_iff.mp hfaith
  set P : Measure (∀ v, α v) := hp.toPMF.toMeasure
  have hind_AC : configCondIndep hp {.augVar} {.classVar} ∅ :=
    (hf (by simp) (by simp) (by simp)).mpr dSeparated_esslCausalGraph_augVar_classVar_empty
  have hnot_ACX : ¬ configCondIndep hp {.augVar} {.classVar} {.augInput} :=
    fun hci ↦ not_dSeparated_esslCausalGraph_augVar_classVar_augInput
      ((hf (by simp) (by simp) (by simp)).mp hci)
  have hnot_ACZ : ¬ configCondIndep hp {.augVar} {.classVar} {.repr} :=
    fun hci ↦ not_dSeparated_esslCausalGraph_augVar_classVar_repr
      ((hf (by simp) (by simp) (by simp)).mp hci)
  have hnot_ASX : ¬ configCondIndep hp {.augVar} {.styleVar} {.augInput} :=
    fun hci ↦ not_dSeparated_esslCausalGraph_augVar_styleVar_augInput
      ((hf (by simp) (by simp) (by simp)).mp hci)
  have hpos_ACX := (not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos hp _ _ _).mp hnot_ACX
  have hpos_ACZ := (not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos hp _ _ _).mp hnot_ACZ
  have hpos_ASX := (not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos hp _ _ _).mp hnot_ASX
  have hA := (measurable_pi_apply (a := ESSLNode.augVar)).aemeasurable (μ := P)
  have hC := (measurable_pi_apply (a := ESSLNode.classVar)).aemeasurable (μ := P)
  have hZ := (measurable_pi_apply (a := ESSLNode.repr)).aemeasurable (μ := P)
  have hswap := condEntropyRVReal_prod_swap_right hA hZ hC
  have hdrop := condMutualInfoRVReal_eq_cond_sub hA hC hZ
  exact ⟨hp, (configCondIndep_singleton_empty_iff_indepFun hp _ _).mp hind_AC,
    hnot_ACX, hnot_ACZ, hpos_ACX, hpos_ACZ, by linarith, hpos_ASX⟩

end ExplainingAway

/-! ### 4. Class Features Strictly Improve Equivariant Prediction -/

section ClassFeaturesImproveEquivariance

/-- Appending an injective class encoding `φ (C ω)` to a representation `Z ω` preserves conditional
entropy: `H(A | Z, φ(C)) = H(A | Z, C)`. -/
theorem condEntropyRVReal_append_injective {Ω αA αC αZ αZC : Type*} [MeasurableSpace Ω]
    [Fintype αA] [Fintype αC] [Fintype αZ] [Fintype αZC]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
    [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    {A : Ω → αA} {C : Ω → αC} {Z : Ω → αZ} {φ : αC → αZC} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hC : AEMeasurable C P) (hZ : AEMeasurable Z P)
    (hφ_inj : Function.Injective φ) (hφ_meas : Measurable φ) :
    condEntropyRVReal A (fun ω ↦ (Z ω, φ (C ω))) P =
      condEntropyRVReal A (fun ω ↦ (Z ω, C ω)) P := by
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty αC := ⟨C (Classical.arbitrary Ω)⟩
  obtain ⟨ψ, hψ_meas, hψ_inv⟩ := exists_measurable_leftInverse_of_injective hφ_inj
  have hφC : AEMeasurable (fun ω ↦ φ (C ω)) P := hφ_meas.comp_aemeasurable hC
  have hidZ : Measurable (id : αZ → αZ) := measurable_id
  refine le_antisymm ?_ ?_
  · have hcomp : (fun ω ↦ (Z ω, C ω)) = (Prod.map id ψ) ∘ fun ω ↦ (Z ω, φ (C ω)) :=
      funext fun ω ↦ Prod.ext rfl (hψ_inv (C ω)).symm
    conv_rhs => rw [hcomp]
    exact condEntropyRVReal_le_comp_right hA (hZ.prodMk hφC) (hidZ.prodMap hψ_meas)
  · have hcomp : (fun ω ↦ (Z ω, φ (C ω))) = (Prod.map id φ) ∘ fun ω ↦ (Z ω, C ω) := rfl
    rw [hcomp]; exact condEntropyRVReal_le_comp_right hA (hZ.prodMk hC) (hidZ.prodMap hφ_meas)

/-- Exact mutual-information gain identity for appending an injective class feature `φ (C ω)` to
`Z ω`: `I(A; (Z, φ(C))) = I(A; Z) + I(A; C | Z)`. -/
theorem toReal_mutualInfoRV_append_injective {Ω αA αC αZ αZC : Type*} [MeasurableSpace Ω]
    [Fintype αA] [Fintype αC] [Fintype αZ] [Finite αZC]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
    [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    {A : Ω → αA} {C : Ω → αC} {Z : Ω → αZ} {φ : αC → αZC} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hC : AEMeasurable C P) (hZ : AEMeasurable Z P)
    (hφ_inj : Function.Injective φ) (hφ_meas : Measurable φ) :
    (mutualInfoRV A (fun ω ↦ (Z ω, φ (C ω))) P).toReal =
      (mutualInfoRV A Z P).toReal + condMutualInfoRVReal A C Z P := by
  let _ : Fintype αZC := Fintype.ofFinite αZC
  have hφC : AEMeasurable (fun ω ↦ φ (C ω)) P := hφ_meas.comp_aemeasurable hC
  have hswap := condEntropyRVReal_prod_swap_right hA hZ hC
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hA (hZ.prodMk hφC),
    condEntropyRVReal_append_injective hA hC hZ hφ_inj hφ_meas, hswap,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hA hZ, condMutualInfoRVReal_eq_cond_sub hA hC hZ]
  ring

/-- Whenever `0 < I(A; C | Z)`, appending an injective class feature `φ (C ω)` to `Z ω` strictly
increases equivariant mutual information: `I(A; Z) < I(A; (Z, φ(C)))`. -/
theorem toReal_mutualInfoRV_lt_append_of_pos {Ω αA αC αZ αZC : Type*} [MeasurableSpace Ω]
    [Fintype αA] [Fintype αC] [Fintype αZ] [Finite αZC]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
    [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    {A : Ω → αA} {C : Ω → αC} {Z : Ω → αZ} {φ : αC → αZC} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hC : AEMeasurable C P) (hZ : AEMeasurable Z P)
    (hφ_inj : Function.Injective φ) (hφ_meas : Measurable φ)
    (hpos : 0 < condMutualInfoRVReal A C Z P) :
    (mutualInfoRV A Z P).toReal < (mutualInfoRV A (fun ω ↦ (Z ω, φ (C ω))) P).toReal := by
  rw [toReal_mutualInfoRV_append_injective hA hC hZ hφ_inj hφ_meas]; linarith

/-- Appending any auxiliary feature `ZC` to `Z` monotonically increases mutual information with
`C` in `ℝ≥0∞`: `I(C; Z) ≤ I(C; (Z, ZC))`. -/
theorem mutualInfoRV_le_append_right {Ω αC αZ αZC : Type*} [MeasurableSpace Ω]
    [MeasurableSpace αC] [MeasurableSpace αZ] [MeasurableSpace αZC]
    {C : Ω → αC} {Z : Ω → αZ} {ZC : Ω → αZC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) (hZC : AEMeasurable ZC P) :
    mutualInfoRV C Z P ≤ mutualInfoRV C (fun ω ↦ (Z ω, ZC ω)) P :=
  mutualInfoRV_comp_le hC (hZ.prodMk hZC) measurable_id
    (measurable_fst : Measurable (Prod.fst : αZ × αZC → αZ))

/-- Real-valued monotonicity `I(C; Z) ≤ I(C; (Z, ZC))` on finite alphabets. -/
theorem toReal_mutualInfoRV_le_append_right {Ω αC αZ αZC : Type*} [MeasurableSpace Ω]
    [Finite αC] [Finite αZ] [Finite αZC] [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
    [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    {C : Ω → αC} {Z : Ω → αZ} {ZC : Ω → αZC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) (hZC : AEMeasurable ZC P) :
    (mutualInfoRV C Z P).toReal ≤ (mutualInfoRV C (fun ω ↦ (Z ω, ZC ω)) P).toReal :=
  ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype C _ P)
    (mutualInfoRV_le_append_right hC hZ hZC)

/-- Appending an injective class encoding `φ (C ω)` achieves full class mutual information
`I(C; (Z, φ(C))) = H(C)`. -/
theorem toReal_mutualInfoRV_class_append_injective {Ω αC αZ αZC : Type*} [MeasurableSpace Ω]
    [Fintype αC] [Finite αZ] [Finite αZC] [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
    [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    {C : Ω → αC} {Z : Ω → αZ} {φ : αC → αZC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P)
    (hφ_inj : Function.Injective φ) (hφ_meas : Measurable φ) :
    (mutualInfoRV C (fun ω ↦ (Z ω, φ (C ω))) P).toReal = shannonEntropyRVReal C P := by
  let _ : Fintype αZ := Fintype.ofFinite αZ
  let _ : Fintype αZC := Fintype.ofFinite αZC
  have hφC : AEMeasurable (fun ω ↦ φ (C ω)) P := hφ_meas.comp_aemeasurable hC
  have hnn := condEntropyRVReal_nonneg C (fun ω ↦ (Z ω, C ω)) P
  have hle : condEntropyRVReal C (fun ω ↦ (Z ω, C ω)) P ≤
      condEntropyRVReal C (Prod.snd ∘ fun ω ↦ (Z ω, C ω)) P :=
    condEntropyRVReal_le_comp_right hC (hZ.prodMk hC)
      (measurable_snd : Measurable (Prod.snd : αZ × αC → αC))
  have heq : (Prod.snd : αZ × αC → αC) ∘ (fun ω ↦ (Z ω, C ω)) = C := rfl
  rw [heq, show condEntropyRVReal C C P = condEntropyRVReal (id ∘ C) C P from rfl,
    condEntropyRVReal_comp_self (measurable_id : Measurable (id : αC → αC)) hC] at hle
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hC (hZ.prodMk hφC),
    condEntropyRVReal_append_injective hC hC hZ hφ_inj hφ_meas]
  linarith

/-- **Class features improve equivariant prediction (almost surely over `esslCausalGraph`)**: for
any injective class representation `φ : α .classVar → αZC`, for almost every CPT parameterization
`θ` in `isOpenSimplexProd esslCausalGraph a₀`, appending `Z_C = φ(C)` to `Z` strictly increases
equivariant mutual information `I(A; [Z, Z_C]) > I(A; Z)` while simultaneously satisfying
`I(C; [Z, Z_C]) ≥ I(C; Z)`. -/
theorem class_features_improve_equivariant_prediction_ae {α : ESSLNode → Type*} {αZC : Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    [Finite αZC] [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) (a₀ : ∀ v, α v)
    {φ : α .classVar → αZC} (hφ : Function.Injective φ) :
    ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd esslCausalGraph a₀),
      ∃ hp : IsProbDist (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ)),
        let P : Measure (∀ v, α v) := hp.toPMF.toMeasure
        (mutualInfoRV (fun x ↦ x .augVar) (fun x ↦ x .repr) P).toReal <
          (mutualInfoRV (fun x ↦ x .augVar) (fun x ↦ (x .repr, φ (x .classVar))) P).toReal ∧
        (mutualInfoRV (fun x ↦ x .classVar) (fun x ↦ x .repr) P).toReal ≤
          (mutualInfoRV (fun x ↦ x .classVar) (fun x ↦ (x .repr, φ (x .classVar))) P).toReal := by
  filter_upwards [explaining_away_essl_ae hcard a₀] with θ hθ
  rcases hθ with ⟨hp, -, -, -, -, hpos_ACZ, -, -⟩
  set P : Measure (∀ v, α v) := hp.toPMF.toMeasure
  have hA := (measurable_pi_apply (a := ESSLNode.augVar)).aemeasurable (μ := P)
  have hC := (measurable_pi_apply (a := ESSLNode.classVar)).aemeasurable (μ := P)
  have hZ := (measurable_pi_apply (a := ESSLNode.repr)).aemeasurable (μ := P)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  exact ⟨hp, toReal_mutualInfoRV_lt_append_of_pos hA hC hZ hφ hφ_meas hpos_ACZ,
    toReal_mutualInfoRV_le_append_right hC hZ (hφ_meas.comp_aemeasurable hC)⟩

/-- Invertible-mapping specialization (`φ : α .classVar ≃ αZC`) of
`class_features_improve_equivariant_prediction_ae`. -/
theorem class_features_improve_equivariant_prediction_equiv_ae {α : ESSLNode → Type*} {αZC : Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    [MeasurableSpace αZC] [MeasurableSingletonClass αZC]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) (a₀ : ∀ v, α v) (φ : α .classVar ≃ αZC) :
    ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd esslCausalGraph a₀),
      ∃ hp : IsProbDist (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ)),
        let P : Measure (∀ v, α v) := hp.toPMF.toMeasure
        (mutualInfoRV (fun x ↦ x .augVar) (fun x ↦ x .repr) P).toReal <
          (mutualInfoRV (fun x ↦ x .augVar) (fun x ↦ (x .repr, φ (x .classVar))) P).toReal ∧
        (mutualInfoRV (fun x ↦ x .classVar) (fun x ↦ x .repr) P).toReal ≤
          (mutualInfoRV (fun x ↦ x .classVar) (fun x ↦ (x .repr, φ (x .classVar))) P).toReal := by
  have _ : Finite αZC := Finite.of_equiv (α .classVar) φ
  exact class_features_improve_equivariant_prediction_ae hcard a₀ φ.injective

end ClassFeaturesImproveEquivariance

/-! ### 5. Conditional $\mathcal{V}$-Information Explaining-Away and Expressiveness Boundary -/

section VInfoExplainingAway

/-- **Explaining-away in E-SSL for universal predictive $\mathcal{V}$-information**: under the
universal predictive family `Set.univ` ($\mathcal{V} = \Omega$), for almost every CPT
parameterization `θ` in `isOpenSimplexProd esslCausalGraph a₀`, $A \not\perp C \mid X$,
$A \not\perp C \mid Z$, $I_{\Omega}(C \to A \mid X) > 0$, and $I_{\Omega}(C \to A \mid Z) > 0$. -/
theorem explaining_away_vInfo_univ_ae {α : ESSLNode → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) (a₀ : ∀ v, α v) :
    ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd esslCausalGraph a₀),
      ∃ hp : IsProbDist (bayesianJointDist esslCausalGraph (cptOfParam esslCausalGraph a₀ θ)),
        let P : Measure (∀ v, α v) := hp.toPMF.toMeasure
        ¬ configCondIndep hp {.augVar} {.classVar} {.augInput} ∧
        ¬ configCondIndep hp {.augVar} {.classVar} {.repr} ∧
        0 < condPredictiveInfoReal Set.univ (fun x ↦ x .classVar) (fun x ↦ x .augVar)
              (fun x ↦ x .augInput) P ∧
        0 < condPredictiveInfoReal Set.univ (fun x ↦ x .classVar) (fun x ↦ x .augVar)
              (fun x ↦ x .repr) P := by
  filter_upwards [explaining_away_essl_ae hcard a₀] with θ hθ
  rcases hθ with ⟨hp, -, hnot_ACX, hnot_ACZ, hpos_ACX, hpos_ACZ, -, -⟩
  set P : Measure (∀ v, α v) := hp.toPMF.toMeasure
  have hA := (measurable_pi_apply (a := ESSLNode.augVar)).aemeasurable (μ := P)
  have hC := (measurable_pi_apply (a := ESSLNode.classVar)).aemeasurable (μ := P)
  have hX := (measurable_pi_apply (a := ESSLNode.augInput)).aemeasurable (μ := P)
  have hZ := (measurable_pi_apply (a := ESSLNode.repr)).aemeasurable (μ := P)
  refine ⟨hp, hnot_ACX, hnot_ACZ, ?_, ?_⟩
  · rw [condPredictiveInfoReal_univ_eq_condMutualInfoRVReal hC hA hX,
      condMutualInfoRVReal_comm hC hA hX]; exact hpos_ACX
  · rw [condPredictiveInfoReal_univ_eq_condMutualInfoRVReal hC hA hZ,
      condMutualInfoRVReal_comm hC hA hZ]; exact hpos_ACZ

/-- Restricting `constPredictiveFamily` via `ignoreFstFamily` when the ignored coordinate type `α`
is nonempty recovers `constPredictiveFamily`. -/
@[simp] theorem ignoreFstFamily_constPredictiveFamily {α β γ : Type*} [Nonempty α] :
    ignoreFstFamily (constPredictiveFamily : Set (Option (α × γ) → PMF β)) =
      constPredictiveFamily := by
  ext g; simp only [mem_ignoreFstFamily_iff, mem_constPredictiveFamily_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, funext fun o ↦ ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩
  · cases o with
    | none => exact (liftSndPredictor_none (α := α) g).symm.trans (congrFun hp none)
    | some w =>
      exact (liftSndPredictor_some g (Classical.arbitrary α, w)).symm.trans
        (congrFun hp (some (Classical.arbitrary α, w)))
  · funext o; cases o <;> simp [hp]

private lemma marginalPredictiveEntropy_constPredictiveFamily_congr {Ω α₁ α₂ β : Type*}
    [MeasurableSpace Ω] (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy (constPredictiveFamily : Set (Option α₁ → PMF β)) Y P =
      marginalPredictiveEntropy (constPredictiveFamily : Set (Option α₂ → PMF β)) Y P := by
  refine le_antisymm ?_ ?_
  · rw [marginalPredictiveEntropy_def (constPredictiveFamily : Set (Option α₂ → PMF β))]
    refine le_iInf₂ fun f hf ↦ ?_
    obtain ⟨p, rfl⟩ := (mem_constPredictiveFamily_iff f).mp hf
    exact marginalPredictiveEntropy_le_lintegral ((mem_constPredictiveFamily_iff _).mpr ⟨p, rfl⟩)
      Y P
  · rw [marginalPredictiveEntropy_def (constPredictiveFamily : Set (Option α₁ → PMF β))]
    refine le_iInf₂ fun f hf ↦ ?_
    obtain ⟨p, rfl⟩ := (mem_constPredictiveFamily_iff f).mp hf
    exact marginalPredictiveEntropy_le_lintegral ((mem_constPredictiveFamily_iff _).mpr ⟨p, rfl⟩)
      Y P

/-- Conditional predictive $\mathcal{V}$-information under `constPredictiveFamily` vanishes
identically in `ℝ≥0∞`. -/
@[simp] theorem condPredictiveInfo_constPredictiveFamily {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Nonempty α] (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    condPredictiveInfo (constPredictiveFamily : Set (Option (α × γ) → PMF β)) X Y W P = 0 := by
  rw [condPredictiveInfo_def, ignoreFstFamily_constPredictiveFamily,
    condPredictiveEntropyGiven_def, condPredictiveEntropy_constPredictiveFamily,
    condPredictiveEntropy_constPredictiveFamily,
    marginalPredictiveEntropy_constPredictiveFamily_congr (α₁ := γ) (α₂ := α × γ), tsub_self]

/-- Real-valued conditional predictive $\mathcal{V}$-information under `constPredictiveFamily`
vanishes identically. -/
@[simp] theorem condPredictiveInfoReal_constPredictiveFamily {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Nonempty α] (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    condPredictiveInfoReal (constPredictiveFamily : Set (Option (α × γ) → PMF β)) X Y W P = 0 := by
  rw [condPredictiveInfoReal_def, ignoreFstFamily_constPredictiveFamily,
    condPredictiveEntropyReal_def, condPredictiveEntropyGivenReal_def,
    condPredictiveEntropyGiven_def, condPredictiveEntropy_constPredictiveFamily,
    condPredictiveEntropy_constPredictiveFamily,
    marginalPredictiveEntropy_constPredictiveFamily_congr (α₁ := γ) (α₂ := α × γ), sub_self]

/-- **Counterexample to unquantified $\mathcal{V}$-information explaining-away for restricted
predictive families**: on `esslCausalGraph` with binary variables `ESSLNode → Bool`, there exists a
strictly positive CPT family `K` whose induced distribution is faithful to `esslCausalGraph` (so
$A \perp C$, $A \not\perp C \mid X$, $A \not\perp C \mid Z$, $I(A; C \mid X) > 0$, and
$I(A; C \mid Z) > 0$), together with a nonempty valid predictive family `V`
(`constPredictiveFamily`) for which $I_{\mathcal{V}}(C \to A \mid X) = 0$ and
$I_{\mathcal{V}}(C \to A \mid Z) = 0$. -/
theorem exists_counterexample_explaining_away_vInfo_const :
    ∃ (K : ∀ v : ESSLNode, (∀ _ : esslCausalGraph.inNeighborSet v, Bool) → Bool → ℝ)
      (hK : IsCondProbTableFamily (α := fun _ ↦ Bool) esslCausalGraph K)
      (V : Set (Option (Bool × Bool) → PMF Bool)),
      let p := bayesianJointDist (α := fun _ ↦ Bool) esslCausalGraph K
      let hp : IsProbDist p := isProbDist_bayesianJointDist isAcyclic_esslCausalGraph hK
      let P : Measure (ESSLNode → Bool) := hp.toPMF.toMeasure
      (∀ v u a, 0 < K v u a) ∧ IsFaithfulBayesianNetwork esslCausalGraph p hp ∧
      IsPredictiveFamily V ∧ V.Nonempty ∧
      ¬ configCondIndep hp {.augVar} {.classVar} {.augInput} ∧
      ¬ configCondIndep hp {.augVar} {.classVar} {.repr} ∧
      0 < condMutualInfoRVReal (fun x ↦ x .augVar) (fun x ↦ x .classVar)
            (fun x ↦ x .augInput) P ∧
      0 < condMutualInfoRVReal (fun x ↦ x .augVar) (fun x ↦ x .classVar)
            (fun x ↦ x .repr) P ∧
      condPredictiveInfoReal V (fun x ↦ x .classVar) (fun x ↦ x .augVar)
        (fun x ↦ x .augInput) P = 0 ∧
      condPredictiveInfoReal V (fun x ↦ x .classVar) (fun x ↦ x .augVar)
        (fun x ↦ x .repr) P = 0 := by
  have hcard : ∀ _ : ESSLNode, 2 ≤ Fintype.card Bool := fun _ ↦ by simp
  obtain ⟨K, hK, hKpos, hfaith⟩ :=
    exists_isFaithfulBayesianNetwork (α := fun _ : ESSLNode ↦ Bool) hcard isAcyclic_esslCausalGraph
  have hf := isFaithfulBayesianNetwork_iff.mp hfaith
  let hp : IsProbDist (bayesianJointDist (α := fun _ ↦ Bool) esslCausalGraph K) :=
    isProbDist_bayesianJointDist isAcyclic_esslCausalGraph hK
  have hnot_ACX : ¬ configCondIndep hp {.augVar} {.classVar} {.augInput} :=
    fun hci ↦ not_dSeparated_esslCausalGraph_augVar_classVar_augInput
      ((hf (by simp) (by simp) (by simp)).mp hci)
  have hnot_ACZ : ¬ configCondIndep hp {.augVar} {.classVar} {.repr} :=
    fun hci ↦ not_dSeparated_esslCausalGraph_augVar_classVar_repr
      ((hf (by simp) (by simp) (by simp)).mp hci)
  exact ⟨K, hK, constPredictiveFamily, hKpos, hfaith, isPredictiveFamily_const,
    constPredictiveFamily_nonempty, hnot_ACX, hnot_ACZ,
    (not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos hp _ _ _).mp hnot_ACX,
    (not_configCondIndep_singleton_iff_condMutualInfoRVReal_pos hp _ _ _).mp hnot_ACZ,
    condPredictiveInfoReal_constPredictiveFamily _ _ _ _,
    condPredictiveInfoReal_constPredictiveFamily _ _ _ _⟩

end VInfoExplainingAway

end Papers.arxiv_2411_06508

end
