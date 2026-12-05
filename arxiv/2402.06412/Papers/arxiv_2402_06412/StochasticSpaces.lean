module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.StochasticExecution

/-!
# Infinite-Product Probability Space Realizations for `MARINA-P` and `M3`

This module constructs the canonical infinite-product probability spaces (`Measure.infinitePi`)
realizing independent across-iteration Bernoulli coins and single-step compressor copies for
`MARINA-P` and `M3` under standard Lean axioms, preserving unbiasedness, correlation,
independence, `K`-sparsity, worker-equality, and exact-average properties.

## Main declarations

* `Papers.arxiv_2402_06412.exists_marinaP_probSpace_full`,
  `Papers.arxiv_2402_06412.exists_marinaP_probSpace`,
  `Papers.arxiv_2402_06412.exists_m3_probSpace` — across-iteration infinite-product probability
  space constructions.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{alg:marinap}`,
  `\label{ass:independent}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### Infinite-product probability space realizations -/

private instance instMeasurableSpaceULift {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (ULift α) :=
  MeasurableSpace.comap ULift.down inferInstance

private lemma measurable_uliftDown {α : Type*} [MeasurableSpace α] :
    Measurable (ULift.down : ULift α → α) :=
  measurable_iff_comap_le.mpr le_rfl

private lemma measurable_uliftUp {α : Type*} [MeasurableSpace α] :
    Measurable (ULift.up : α → ULift α) := by
  rintro _ ⟨s, hs, rfl⟩
  exact hs

private lemma isProbabilityMeasure_map_of_measurable {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → Ω'}
    (hφ : Measurable φ) : IsProbabilityMeasure (Measure.map φ P) :=
  ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private noncomputable def uliftBernoulli.{u} (p : Set.Icc (0 : ℝ) 1) : Measure (ULift.{u} Bool) :=
  Measure.map ULift.up (ProbabilityTheory.bernoulliMeasure true false p)

private instance instIsProbabilityMeasureULiftBernoulli.{u} (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (uliftBernoulli.{u} p) :=
  isProbabilityMeasure_map_of_measurable measurable_uliftUp

private lemma uliftBernoulli_real_true.{u} (p : Set.Icc (0 : ℝ) 1) :
    (uliftBernoulli.{u} p).real {b : ULift.{u} Bool | b.down = true} = (p : ℝ) := by
  have hmSet : MeasurableSet (ULift.down ⁻¹' ({true} : Set Bool)) :=
    measurable_uliftDown (measurableSet_singleton true)
  change (uliftBernoulli.{u} p).real (ULift.down ⁻¹' ({true} : Set Bool)) = (p : ℝ)
  rw [uliftBernoulli, Measure.real, Measure.map_apply measurable_uliftUp hmSet]
  have hpre : ULift.up ⁻¹' (ULift.down ⁻¹' ({true} : Set Bool)) = {true} := by ext b; simp
  rw [hpre]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
    (measurableSet_singleton true) (by simp) (by simp)

private lemma isUnbiasedCompressor_of_map {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {φ : Ω → Ω₀} (hφ : Measurable φ)
    (hmap : Measure.map φ P = P₀) {d : ℕ} {ω : ℝ} {C₀ : Compressor Ω₀ d}
    (hC₀ : IsUnbiasedCompressor P₀ ω C₀) :
    IsUnbiasedCompressor P ω (fun s x ↦ C₀ (φ s) x) := by
  rcases isUnbiasedCompressor_iff.mp hC₀ with ⟨hω0, hprop⟩
  refine isUnbiasedCompressor_iff.mpr ⟨hω0, fun x ↦ ?_⟩
  rcases hprop x with ⟨hL2, hint, hvar⟩
  refine ⟨?_, ?_, ?_⟩
  · change MemLp ((fun y ↦ C₀ y x) ∘ φ) 2 P
    rw [← memLp_map_measure_iff (by rw [hmap]; exact hL2.aestronglyMeasurable) hφ.aemeasurable,
      hmap]; exact hL2
  · rw [← integral_map (f := fun y ↦ C₀ y x) hφ.aemeasurable
      (by rw [hmap]; exact hL2.aestronglyMeasurable), hmap]; exact hint
  · rw [← integral_map (f := fun y ↦ ‖C₀ y x - x‖ ^ 2) hφ.aemeasurable
      (by rw [hmap]; exact ((hL2.sub (memLp_const x)).integrable_norm_pow
        (by norm_num)).aestronglyMeasurable), hmap]; exact hvar

private lemma isCorrelatedCompressorFamily_of_map {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {φ : Ω → Ω₀} (hφ : Measurable φ)
    (hmap : Measure.map φ P = P₀) {n d : ℕ} {θ : ℝ} {C₀ : Fin n → Compressor Ω₀ d}
    (hC₀ : IsCorrelatedCompressorFamily P₀ θ C₀) :
    IsCorrelatedCompressorFamily P θ (fun i s x ↦ C₀ i (φ s) x) := by
  rcases isCorrelatedCompressorFamily_iff.mp hC₀ with ⟨hθ0, hunb, hvar⟩
  refine isCorrelatedCompressorFamily_iff.mpr ⟨hθ0, fun i x ↦ ?_, fun x ↦ ?_⟩
  · rcases hunb i x with ⟨hint_i, heq_i⟩
    refine ⟨?_, ?_⟩
    · change Integrable ((fun y ↦ C₀ i y x) ∘ φ) P
      rw [← integrable_map_measure (by rw [hmap]; exact hint_i.aestronglyMeasurable)
        hφ.aemeasurable, hmap]; exact hint_i
    · rw [← integral_map (f := fun y ↦ C₀ i y x) hφ.aemeasurable
        (by rw [hmap]; exact hint_i.aestronglyMeasurable), hmap]; exact heq_i
  · rcases hvar x with ⟨hint_v, hle_v⟩
    refine ⟨?_, ?_⟩
    · change Integrable ((fun y ↦ ‖avgVec (fun i ↦ C₀ i y x) - x‖ ^ 2) ∘ φ) P
      rw [← integrable_map_measure (by rw [hmap]; exact hint_v.aestronglyMeasurable)
        hφ.aemeasurable, hmap]; exact hint_v
    · rw [← integral_map (f := fun y ↦ ‖avgVec (fun i ↦ C₀ i y x) - x‖ ^ 2) hφ.aemeasurable
        (by rw [hmap]; exact hint_v.aestronglyMeasurable), hmap]; exact hle_v

private lemma areIndependentCompressors_of_map {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {φ : Ω → Ω₀} (hφ : Measurable φ)
    (hmap : Measure.map φ P = P₀) {n d : ℕ} {C₀ : Fin n → Compressor Ω₀ d}
    (hC₀_meas : ∀ i, Measurable (Function.uncurry (C₀ i)))
    (hC₀ : AreIndependentCompressors P₀ C₀) :
    AreIndependentCompressors P (fun i s x ↦ C₀ i (φ s) x) := by
  refine areIndependentCompressors_iff.mpr fun x ↦ ?_
  have hf_meas : ∀ i : Fin n, Measurable (fun y : Ω₀ ↦ C₀ i y (x i)) := fun i ↦
    (hC₀_meas i).comp (measurable_id.prodMk measurable_const)
  have h1 : ProbabilityTheory.iIndepFun (fun i y ↦ C₀ i y (x i)) (Measure.map φ P) := by
    rw [hmap]; exact areIndependentCompressors_iff.mp hC₀ x
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h1 ⊢
  intro S sets hsets
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun y ↦ C₀ i y (x i)) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf_meas i (hsets i hi)
  have hlhs : (Measure.map φ P) (⋂ i ∈ S, (fun y ↦ C₀ i y (x i)) ⁻¹' sets i) =
      P (⋂ i ∈ S, (fun s ↦ C₀ i (φ s) (x i)) ⁻¹' sets i) := by
    rw [Measure.map_apply hφ hmeas_inter]
    congr 1; ext s; simp
  have hrhs : (∏ i ∈ S, (Measure.map φ P) ((fun y ↦ C₀ i y (x i)) ⁻¹' sets i)) =
      ∏ i ∈ S, P ((fun s ↦ C₀ i (φ s) (x i)) ⁻¹' sets i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Measure.map_apply hφ (hf_meas i (hsets i hi))]
    rfl
  rw [← hlhs, ← hrhs]
  exact h1 S hsets

private lemma iIndep_blockSigma_of_disjoint {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Z : ∀ i, Ω → β i} (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_meas : ∀ i, Measurable (Z i)) {S : κ → Set ι} (hS : Pairwise (Function.onFun Disjoint S)) :
    ProbabilityTheory.iIndep (fun k ↦ TauCeti.Probability.blockSigma Z (S k)) P := by
  classical
  let F : ∀ k : κ, Ω → (∀ i : S k, β i) := fun k ω i ↦ Z i ω
  have hblock : ∀ k, TauCeti.Probability.blockSigma Z (S k) =
      MeasurableSpace.comap (F k) inferInstance := fun k ↦
    TauCeti.Probability.blockSigma_eq_comap_restrict Z (S k)
  suffices hF : ProbabilityTheory.iIndepFun F P by
    simp_rw [hblock]; exact hF
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J sets hsets
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have hdisj : Disjoint (S a) (⋃ k ∈ J, S k) := by
      rw [Set.disjoint_iUnion_right]; intro k; rw [Set.disjoint_iUnion_right]; intro hk
      exact hS (fun h ↦ ha (h ▸ hk))
    have hFa : @Measurable Ω _ (TauCeti.Probability.blockSigma Z (S a)) _ (F a) := by
      rw [hblock a]; exact Measurable.of_comap_le le_rfl
    have hFJ : @Measurable Ω _ (TauCeti.Probability.blockSigma Z (⋃ k ∈ J, S k)) _
        (fun ω (k : J) ↦ F k.1 ω) := by
      refine @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z (⋃ k ∈ J, S k)) _ _
        fun k ↦ ?_
      have hFk : @Measurable Ω _ (TauCeti.Probability.blockSigma Z (S k.1)) _ (F k.1) := by
        rw [hblock k.1]; exact Measurable.of_comap_le le_rfl
      exact hFk.mono (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem k.2)) le_rfl
    have hind_step := TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hZ_indep.precomp Subtype.val_injective) (fun i _ ↦ hZ_meas i) hdisj hFa hFJ
    have hprod_meas : MeasurableSet (Set.univ.pi fun k : J ↦ sets k.1) :=
      MeasurableSet.univ_pi fun k ↦ hsets k.1 (Finset.mem_insert_of_mem k.2)
    have hmul := hind_step.measure_inter_preimage_eq_mul
      (sets a) (Set.univ.pi fun k : J ↦ sets k.1)
      (hsets a (Finset.mem_insert_self a J)) hprod_meas
    have hinter : (⋂ k ∈ insert a J, F k ⁻¹' sets k) =
        F a ⁻¹' sets a ∩ (fun ω (k : J) ↦ F k.1 ω) ⁻¹' (Set.univ.pi fun k : J ↦ sets k.1) := by
      ext ω; simp [Finset.mem_insert]
    have hpreJ : (fun ω (k : J) ↦ F k.1 ω) ⁻¹' (Set.univ.pi fun k : J ↦ sets k.1) =
        ⋂ k ∈ J, F k ⁻¹' sets k := by ext ω; simp
    rw [hinter, hmul, hpreJ, Finset.prod_insert ha,
      ih fun k hk ↦ hsets k (Finset.mem_insert_of_mem hk)]

private abbrev marinaPIdxSpace.{u} (Ω₀ : Type u) : ℕ ⊕ ℕ → Type u
  | Sum.inl _ => ULift.{u} Bool
  | Sum.inr _ => Ω₀

private instance instMeasurableSpaceMarinaPIdx.{u} {Ω₀ : Type u} [MeasurableSpace Ω₀]
    (k : ℕ ⊕ ℕ) : MeasurableSpace (marinaPIdxSpace Ω₀ k) :=
  match k with
  | Sum.inl _ => instMeasurableSpaceULift
  | Sum.inr _ => ‹MeasurableSpace Ω₀›

private noncomputable def marinaPMeasure.{u} {Ω₀ : Type u} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (pUnit : Set.Icc (0 : ℝ) 1) :
    ∀ k, Measure (marinaPIdxSpace Ω₀ k)
  | Sum.inl _ => uliftBernoulli.{u} pUnit
  | Sum.inr _ => P₀

private instance instIsProbabilityMeasureMarinaPMeasure.{u} {Ω₀ : Type u} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (pUnit : Set.Icc (0 : ℝ) 1)
    (k : ℕ ⊕ ℕ) : IsProbabilityMeasure (marinaPMeasure.{u} P₀ pUnit k) :=
  match k with
  | Sum.inl _ => instIsProbabilityMeasureULiftBernoulli pUnit
  | Sum.inr _ => ‹IsProbabilityMeasure P₀›

/-- Existence of an infinite-product probability space `(Ω, P)` carrying i.i.d. across-iteration
`Bernoulli(p)` coins and copies of any single-step compressor family `(Ω₀, P₀, C₀)` satisfying
`IsMarinaPRandomness`, `IsUnbiasedCompressor`, `IsCorrelatedCompressorFamily`, and transferring
`AreIndependentCompressors`, `IsSparseCompressor`, worker equality, and exact averaging. -/
theorem exists_marinaP_probSpace_full.{u} {Ω₀ : Type u} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {n d : ℕ} {p ω_P θ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {C₀ : Fin n → Compressor Ω₀ d}
    (hC₀_meas : ∀ i, Measurable (Function.uncurry (C₀ i)))
    (hC₀_unb : ∀ i, IsUnbiasedCompressor P₀ ω_P (C₀ i))
    (hC₀_corr : IsCorrelatedCompressorFamily P₀ θ C₀) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p c C ∧
      (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P θ (C t)) ∧
      (AreIndependentCompressors P₀ C₀ → ∀ t, AreIndependentCompressors P (C t)) ∧
      (∀ K, (∀ i, IsSparseCompressor K (C₀ i)) → ∀ t i, IsSparseCompressor K (C t i)) ∧
      ((∀ i j, C₀ i = C₀ j) → ∀ t i j, C t i = C t j) ∧
      ((∀ s₀ x, avgVec (fun i ↦ C₀ i s₀ x) = x) → ∀ t s x, avgVec (fun i ↦ C t i s x) = x) := by
  let pUnit : Set.Icc (0 : ℝ) 1 := ⟨p, hp0.le, hp1⟩
  let μ := marinaPMeasure.{u} P₀ pUnit
  let Ω := ∀ k, marinaPIdxSpace Ω₀ k
  let P : Measure Ω := Measure.infinitePi μ
  let eval : ∀ k, Ω → marinaPIdxSpace Ω₀ k := fun k s ↦ s k
  have heval_meas : ∀ k, Measurable (eval k) := fun k ↦ measurable_pi_apply k
  have heval_indep : ProbabilityTheory.iIndepFun eval P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi μ
  let c : ℕ → Ω → Bool := fun t s ↦ (s (Sum.inl t)).down
  let C : ℕ → Fin n → Compressor Ω d := fun t i s x ↦ C₀ i (s (Sum.inr t)) x
  let ℱ : ℕ → MeasurableSpace Ω := fun t ↦
    TauCeti.Probability.blockSigma eval ((Sum.inl '' Set.Iio t) ∪ (Sum.inr '' Set.Iio t))
  let mCoin : ℕ → MeasurableSpace Ω := fun t ↦ TauCeti.Probability.blockSigma eval {Sum.inl t}
  let mComp : ℕ → MeasurableSpace Ω := fun t ↦ TauCeti.Probability.blockSigma eval {Sum.inr t}
  have hmap_r : ∀ t, Measure.map (eval (Sum.inr t)) P = P₀ := fun t ↦ by
    simpa [μ, marinaPMeasure] using Measure.infinitePi_map_eval μ (Sum.inr t)
  refine ⟨Ω, inferInstance, P, inferInstance, c, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMarinaPRandomness_iff]
    refine ⟨ℱ, mCoin, mComp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ℱ]
    · intro t
      exact ⟨TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
        TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
        TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k⟩
    · intro t
      refine ⟨TauCeti.Probability.blockSigma_mono ?_,
        TauCeti.Probability.blockSigma_mono ?_,
        TauCeti.Probability.blockSigma_mono ?_⟩
      · rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
        · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro _ rfl; exact Or.inl ⟨t, Nat.lt_succ_self t, rfl⟩
      · rintro _ rfl; exact Or.inr ⟨t, Nat.lt_succ_self t, rfl⟩
    · intro t
      let S : Fin 3 → Set (ℕ ⊕ ℕ) :=
        ![(Sum.inl '' Set.Iio t) ∪ (Sum.inr '' Set.Iio t), {Sum.inl t}, {Sum.inr t}]
      have hS : Pairwise (Function.onFun Disjoint S) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [S, Function.onFun, Set.disjoint_left] <;> omega
      have hind3 := iIndep_blockSigma_of_disjoint heval_indep heval_meas hS
      convert hind3 using 1; ext a; fin_cases a <;> rfl
    · intro t
      have hev : @Measurable Ω (ULift.{u} Bool) (mCoin t) _ (eval (Sum.inl t)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (Sum.inl t))
      have hm_c : @Measurable Ω Bool (mCoin t) _ (c t) := measurable_uliftDown.comp hev
      have hprob : P.real {s | c t s = true} = p := by
        have hmap_l : Measure.map (eval (Sum.inl t)) P = uliftBernoulli.{u} pUnit := by
          simpa [μ, marinaPMeasure] using Measure.infinitePi_map_eval μ (Sum.inl t)
        have hmSet : MeasurableSet {b : ULift.{u} Bool | b.down = true} :=
          measurable_uliftDown (measurableSet_singleton true)
        change P.real {s | c t s = true} = (pUnit : ℝ)
        rw [← uliftBernoulli_real_true.{u} pUnit, ← hmap_l]
        simp only [Measure.real, Measure.map_apply (heval_meas (Sum.inl t)) hmSet]
        rfl
      exact isBernoulliCoin_iff.mpr
        ⟨TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k, hm_c, hp0, hp1, hprob⟩
    · intro t i
      have hev : @Measurable Ω Ω₀ (mComp t) _ (eval (Sum.inr t)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (Sum.inr t))
      exact (hC₀_meas i).comp (hev.comp measurable_fst |>.prodMk measurable_snd)
  · intro t i
    exact isUnbiasedCompressor_of_map (heval_meas (Sum.inr t)) (hmap_r t) (hC₀_unb i)
  · intro t
    exact isCorrelatedCompressorFamily_of_map (heval_meas (Sum.inr t)) (hmap_r t) hC₀_corr
  · intro hind₀ t
    exact areIndependentCompressors_of_map (heval_meas (Sum.inr t)) (hmap_r t) hC₀_meas hind₀
  · exact fun K hK t i ↦ isSparseCompressor_iff.mpr fun s x ↦
      (isSparseCompressor_iff.mp (hK i)) (s (Sum.inr t)) x
  · exact fun hEq t i j ↦
      funext fun s ↦ funext fun x ↦ congrFun (congrFun (hEq i j) _) _
  · exact fun hAvg t s x ↦ hAvg (s (Sum.inr t)) x

/-- Existence of an infinite-product probability space `(Ω, P)` for `MARINA-P`. -/
theorem exists_marinaP_probSpace.{u} {Ω₀ : Type u} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {n d : ℕ} {p ω_P θ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {C₀ : Fin n → Compressor Ω₀ d}
    (hC₀_meas : ∀ i, Measurable (Function.uncurry (C₀ i)))
    (hC₀_unb : ∀ i, IsUnbiasedCompressor P₀ ω_P (C₀ i))
    (hC₀_corr : IsCorrelatedCompressorFamily P₀ θ C₀) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p c C ∧
      (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P θ (C t)) := by
  obtain ⟨Ω, mΩ, P, hP, c, C, h1, h2, h3, _, _, _, _⟩ :=
    exists_marinaP_probSpace_full P₀ hp0 hp1 hC₀_meas hC₀_unb hC₀_corr
  exact ⟨Ω, mΩ, P, hP, c, C, h1, h2, h3⟩

private abbrev m3IdxSpace.{u, v} (Ω_C : Type u) (Ω_Q : Type v) (n : ℕ) :
    ℕ × (Fin 3 ⊕ Fin n) → Type (max u v)
  | (_, Sum.inl 0) => ULift.{max u v} Bool
  | (_, Sum.inl 1) => ULift.{v} Ω_C
  | (_, Sum.inl 2) => ULift.{max u v} Bool
  | (_, Sum.inr _) => ULift.{u} Ω_Q

private instance instMeasurableSpaceM3Idx.{u, v} {Ω_C : Type u} {Ω_Q : Type v}
    [MeasurableSpace Ω_C] [MeasurableSpace Ω_Q] {n : ℕ}
    (k : ℕ × (Fin 3 ⊕ Fin n)) : MeasurableSpace (m3IdxSpace Ω_C Ω_Q n k) :=
  match k with
  | (_, Sum.inl 0) => instMeasurableSpaceULift
  | (_, Sum.inl 1) => instMeasurableSpaceULift
  | (_, Sum.inl 2) => instMeasurableSpaceULift
  | (_, Sum.inr _) => instMeasurableSpaceULift

private noncomputable def m3Measure.{u, v} {Ω_C : Type u} {Ω_Q : Type v}
    [MeasurableSpace Ω_C] [MeasurableSpace Ω_Q] {n : ℕ}
    (P_C : Measure Ω_C) (P_Q : Measure Ω_Q) (pPUnit pDUnit : Set.Icc (0 : ℝ) 1) :
    ∀ k, Measure (m3IdxSpace Ω_C Ω_Q n k)
  | (_, Sum.inl 0) => uliftBernoulli.{max u v} pPUnit
  | (_, Sum.inl 1) => Measure.map ULift.up P_C
  | (_, Sum.inl 2) => uliftBernoulli.{max u v} pDUnit
  | (_, Sum.inr _) => Measure.map ULift.up P_Q

private instance instIsProbabilityMeasureM3Measure.{u, v} {Ω_C : Type u} {Ω_Q : Type v}
    [MeasurableSpace Ω_C] [MeasurableSpace Ω_Q] {n : ℕ}
    (P_C : Measure Ω_C) [IsProbabilityMeasure P_C]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (pPUnit pDUnit : Set.Icc (0 : ℝ) 1)
    (k : ℕ × (Fin 3 ⊕ Fin n)) : IsProbabilityMeasure (m3Measure.{u, v} P_C P_Q pPUnit pDUnit k) :=
  match k with
  | (_, Sum.inl 0) => instIsProbabilityMeasureULiftBernoulli pPUnit
  | (_, Sum.inl 1) => isProbabilityMeasure_map_of_measurable measurable_uliftUp
  | (_, Sum.inl 2) => instIsProbabilityMeasureULiftBernoulli pDUnit
  | (_, Sum.inr _) => isProbabilityMeasure_map_of_measurable measurable_uliftUp

/-- Existence of an infinite-product probability space `(Ω, P)` carrying i.i.d. across-iteration
`Bernoulli(pP)` and `Bernoulli(pD)` coins, primal correlated compressors `C t`, and mutually
independent dual worker compressors `Q t` satisfying `IsM3Randomness`, `K`-sparsity, worker
equality, and exact-average transfers. -/
theorem exists_m3_probSpace.{u, v} {Ω_C : Type u} {Ω_Q : Type v}
    [MeasurableSpace Ω_C] [MeasurableSpace Ω_Q]
    (P_C : Measure Ω_C) [IsProbabilityMeasure P_C]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q]
    {n d : ℕ} {pP pD ω_P ω_D θ : ℝ} (hpP0 : 0 < pP) (hpP1 : pP ≤ 1)
    (hpD0 : 0 < pD) (hpD1 : pD ≤ 1)
    {C₀ : Fin n → Compressor Ω_C d} {Q₀ : Fin n → Compressor Ω_Q d}
    (hC₀_meas : ∀ i, Measurable (Function.uncurry (C₀ i)))
    (hQ₀_meas : ∀ i, Measurable (Function.uncurry (Q₀ i)))
    (hC₀_unb : ∀ i, IsUnbiasedCompressor P_C ω_P (C₀ i))
    (hC₀_corr : IsCorrelatedCompressorFamily P_C θ C₀)
    (hQ₀_unb : ∀ i, IsUnbiasedCompressor P_Q ω_D (Q₀ i)) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d),
      IsM3Randomness P pP pD cP cD C Q ∧
      (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P θ (C t)) ∧
      (∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) ∧
      (∀ t, AreIndependentCompressors P (Q t)) ∧
      (∀ K, (∀ i, IsSparseCompressor K (C₀ i)) → ∀ t i, IsSparseCompressor K (C t i)) ∧
      ((∀ i j, C₀ i = C₀ j) → ∀ t i j, C t i = C t j) ∧
      ((∀ s₀ x, avgVec (fun i ↦ C₀ i s₀ x) = x) → ∀ t s x, avgVec (fun i ↦ C t i s x) = x) ∧
      (∀ K, (∀ i, IsSparseCompressor K (Q₀ i)) → ∀ t i, IsSparseCompressor K (Q t i)) := by
  let Idx := ℕ × (Fin 3 ⊕ Fin n)
  let pPUnit : Set.Icc (0 : ℝ) 1 := ⟨pP, hpP0.le, hpP1⟩
  let pDUnit : Set.Icc (0 : ℝ) 1 := ⟨pD, hpD0.le, hpD1⟩
  let μ := m3Measure.{u, v} (n := n) P_C P_Q pPUnit pDUnit
  let Ω := ∀ k, m3IdxSpace Ω_C Ω_Q n k
  let P : Measure Ω := Measure.infinitePi μ
  let eval : ∀ k, Ω → m3IdxSpace Ω_C Ω_Q n k := fun k s ↦ s k
  have heval_meas : ∀ k, Measurable (eval k) := fun k ↦ measurable_pi_apply k
  have heval_indep : ProbabilityTheory.iIndepFun eval P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi μ
  let cP : ℕ → Ω → Bool := fun t s ↦ (s (t, Sum.inl 0)).down
  let cD : ℕ → Ω → Bool := fun t s ↦ (s (t, Sum.inl 2)).down
  let C : ℕ → Fin n → Compressor Ω d := fun t i s x ↦ C₀ i (s (t, Sum.inl 1)).down x
  let Q : ℕ → Fin n → Compressor Ω d := fun t i s x ↦ Q₀ i (s (t, Sum.inr i)).down x
  let ℱ : ℕ → MeasurableSpace Ω := fun t ↦
    TauCeti.Probability.blockSigma eval (Set.Iio t ×ˢ Set.univ)
  let mCP : ℕ → MeasurableSpace Ω := fun t ↦ TauCeti.Probability.blockSigma eval {(t, Sum.inl 0)}
  let mC : ℕ → MeasurableSpace Ω := fun t ↦ TauCeti.Probability.blockSigma eval {(t, Sum.inl 1)}
  let mCD : ℕ → MeasurableSpace Ω := fun t ↦ TauCeti.Probability.blockSigma eval {(t, Sum.inl 2)}
  let mQ : ℕ → Fin n → MeasurableSpace Ω := fun t i ↦
    TauCeti.Probability.blockSigma eval {(t, Sum.inr i)}
  have hmap_C : ∀ t, Measure.map (fun s : Ω ↦ (eval (t, Sum.inl 1) s).down) P = P_C := by
    intro t
    have h1 : Measure.map (eval (t, Sum.inl 1)) P = Measure.map ULift.up P_C := by
      simpa [μ, m3Measure] using Measure.infinitePi_map_eval μ (t, Sum.inl 1)
    change Measure.map (ULift.down ∘ eval (t, Sum.inl 1)) P = P_C
    rw [← Measure.map_map measurable_uliftDown (heval_meas (t, Sum.inl 1)), h1,
      Measure.map_map measurable_uliftDown measurable_uliftUp]
    exact Measure.map_id
  have hmap_Q : ∀ t i, Measure.map (fun s : Ω ↦ (eval (t, Sum.inr i) s).down) P = P_Q := by
    intro t i
    have h1 : Measure.map (eval (t, Sum.inr i)) P = Measure.map ULift.up P_Q := by
      simpa [μ, m3Measure] using Measure.infinitePi_map_eval μ (t, Sum.inr i)
    change Measure.map (ULift.down ∘ eval (t, Sum.inr i)) P = P_Q
    rw [← Measure.map_map measurable_uliftDown (heval_meas (t, Sum.inr i)), h1,
      Measure.map_map measurable_uliftDown measurable_uliftUp]
    exact Measure.map_id
  refine ⟨Ω, inferInstance, P, inferInstance, cP, cD, C, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isM3Randomness_iff]
    refine ⟨ℱ, mCP, mC, mCD, mQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ℱ]
    · intro t
      exact ⟨TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
        TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
        TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
        TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
        fun i ↦ TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k⟩
    · intro t
      refine ⟨TauCeti.Probability.blockSigma_mono (fun k hk ↦ ⟨Nat.lt_succ_of_lt hk.1, trivial⟩),
        TauCeti.Probability.blockSigma_mono ?_,
        TauCeti.Probability.blockSigma_mono ?_,
        TauCeti.Probability.blockSigma_mono ?_,
        fun i ↦ TauCeti.Probability.blockSigma_mono ?_⟩
      · rintro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨Nat.lt_succ_self t, trivial⟩
      · rintro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨Nat.lt_succ_self t, trivial⟩
      · rintro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨Nat.lt_succ_self t, trivial⟩
      · rintro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨Nat.lt_succ_self t, trivial⟩
    · intro t
      let S : Fin 4 ⊕ Fin n → Set Idx := Sum.elim
        ![Set.Iio t ×ˢ Set.univ, {(t, Sum.inl 0)}, {(t, Sum.inl 1)}, {(t, Sum.inl 2)}]
        (fun i ↦ {(t, Sum.inr i)})
      have hS : Pairwise (Function.onFun Disjoint S) := by
        intro a b hab
        rcases a with a | i <;> rcases b with b | j
        · fin_cases a <;> fin_cases b <;>
            simp_all [S, Function.onFun, Set.disjoint_left] <;> omega
        · fin_cases a <;> simp [S, Function.onFun]
        · fin_cases b <;> simp [S, Function.onFun]
        · simp only [S, Sum.elim_inr, Function.onFun, Set.disjoint_singleton]
          exact fun h ↦ hab (congrArg Sum.inr (Sum.inr.inj (Prod.mk.inj h).2))
      have hind_all := iIndep_blockSigma_of_disjoint heval_indep heval_meas hS
      convert hind_all using 1
      ext u; rcases u with a | i
      · fin_cases a <;> rfl
      · rfl
    · intro t
      have hev0 : @Measurable Ω (ULift.{max u v} Bool) (mCP t) _ (eval (t, Sum.inl 0)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (t, Sum.inl 0))
      have hev2 : @Measurable Ω (ULift.{max u v} Bool) (mCD t) _ (eval (t, Sum.inl 2)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (t, Sum.inl 2))
      have hmSet : MeasurableSet {b : ULift.{max u v} Bool | b.down = true} :=
        measurable_uliftDown (measurableSet_singleton true)
      refine ⟨isBernoulliCoin_iff.mpr ⟨TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
          measurable_uliftDown.comp hev0, hpP0, hpP1, ?_⟩,
        isBernoulliCoin_iff.mpr ⟨TauCeti.Probability.blockSigma_le _ fun k _ ↦ heval_meas k,
          measurable_uliftDown.comp hev2, hpD0, hpD1, ?_⟩⟩
      · have hmap0 : Measure.map (eval (t, Sum.inl 0)) P = uliftBernoulli.{max u v} pPUnit := by
          simpa [μ, m3Measure] using Measure.infinitePi_map_eval μ (t, Sum.inl 0)
        change P.real {s | cP t s = true} = (pPUnit : ℝ)
        rw [← uliftBernoulli_real_true.{max u v} pPUnit, ← hmap0]
        simp only [Measure.real, Measure.map_apply (heval_meas (t, Sum.inl 0)) hmSet]
        rfl
      · have hmap2 : Measure.map (eval (t, Sum.inl 2)) P = uliftBernoulli.{max u v} pDUnit := by
          simpa [μ, m3Measure] using Measure.infinitePi_map_eval μ (t, Sum.inl 2)
        change P.real {s | cD t s = true} = (pDUnit : ℝ)
        rw [← uliftBernoulli_real_true.{max u v} pDUnit, ← hmap2]
        simp only [Measure.real, Measure.map_apply (heval_meas (t, Sum.inl 2)) hmSet]
        rfl
    · intro t i
      have hev : @Measurable Ω (ULift.{v} Ω_C) (mC t) _ (eval (t, Sum.inl 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (t, Sum.inl 1))
      exact (hC₀_meas i).comp
        ((measurable_uliftDown.comp hev).comp measurable_fst |>.prodMk measurable_snd)
    · intro t i
      have hev : @Measurable Ω (ULift.{u} Ω_Q) (mQ t i) _ (eval (t, Sum.inr i)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (t, Sum.inr i))
      exact (hQ₀_meas i).comp
        ((measurable_uliftDown.comp hev).comp measurable_fst |>.prodMk measurable_snd)
  · intro t i
    exact isUnbiasedCompressor_of_map (measurable_uliftDown.comp (heval_meas (t, Sum.inl 1)))
      (hmap_C t) (hC₀_unb i)
  · intro t
    exact isCorrelatedCompressorFamily_of_map
      (measurable_uliftDown.comp (heval_meas (t, Sum.inl 1)))
      (hmap_C t) hC₀_corr
  · intro t i
    exact isUnbiasedCompressor_of_map (measurable_uliftDown.comp (heval_meas (t, Sum.inr i)))
      (hmap_Q t i) (hQ₀_unb i)
  · intro t
    refine areIndependentCompressors_iff.mpr fun x ↦ ?_
    have hinj : Function.Injective (fun i : Fin n ↦ ((t, Sum.inr i) : Idx)) :=
      fun i j h ↦ Sum.inr.inj (Prod.mk.inj h).2
    have hind_eval := heval_indep.precomp hinj
    exact hind_eval.comp
      (fun i (y : ULift.{u} Ω_Q) ↦ Q₀ i y.down (x i))
      (fun i ↦ (hQ₀_meas i).comp (measurable_uliftDown.prodMk measurable_const))
  · exact fun K hK t i ↦ isSparseCompressor_iff.mpr fun s x ↦
      (isSparseCompressor_iff.mp (hK i)) (s (t, Sum.inl 1)).down x
  · exact fun hEq t i j ↦
      funext fun s ↦ funext fun x ↦ congrFun (congrFun (hEq i j) _) _
  · exact fun hAvg t s x ↦ hAvg (s (t, Sum.inl 1)).down x
  · exact fun K hK t i ↦ isSparseCompressor_iff.mpr fun s x ↦
      (isSparseCompressor_iff.mp (hK i)) (s (t, Sum.inr i)).down x

end Papers.arxiv_2402_06412
