module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.StochasticSchedule
public import Papers.arxiv_2411_00979.UniformSubsetMeasure

/-!
# Product-Measure Lifting of `IsRemSampling` for Subset Output (`arXiv:2411.00979`)

Lifts `IsRemSampling` along `Prod.fst` onto `Ω × Finset ℕ` equipped with
`μ.prod (unifSubsetMeasure K r)` via `comapFiltration`, verifies independence of `Prod.snd`
(`indep_comap_snd_fst`), and establishes the combined constant-step-size subset sampling setup
`unifSubset_const_setup`.

## Main declarations

- `comapFiltration`, `comapFiltration_apply`, `isRemSampling_prod_unifSubset`: pullback
  filtration and product-measure lifting of `IsRemSampling` to `Ω × Finset ℕ`.
- `indep_comap_snd_fst`, `ae_prod_snd_unifSubset`, `remA_const_eq`, `ceil_div_pos`,
  `unifSubset_const_setup`, `remX_prod_fst`: product independence, a.e. subset bounds,
  constant-step weight expectations, and iterate projection compatibility.

## Source correspondence (`arXiv:2411.00979v2`)

Read against `main.tex` (lines 558–566, 949, 965–967).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section UniformSubsetRealization

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit mΩ E in
/-- Pullback filtration along a measurable map `f : α → Ω`. -/
@[expose] def comapFiltration {Ω α : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
    (ℱ : Filtration ℕ mΩ) {f : α → Ω} (hf : @Measurable α Ω mα mΩ f) : Filtration ℕ mα where
  seq k := (ℱ k).comap f
  mono' _ _ hij := MeasurableSpace.comap_mono (ℱ.mono hij)
  le' k := (MeasurableSpace.comap_mono (ℱ.le k)).trans (@Measurable.comap_le α Ω mα mΩ f hf)

omit mΩ E in
@[simp] theorem comapFiltration_apply {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} (ℱ : Filtration ℕ mΩ) {f : α → Ω}
    (hf : @Measurable α Ω mα mΩ f) (k : ℕ) :
    (comapFiltration ℱ hf) k = (ℱ k).comap f := rfl

omit mΩ E in
private lemma indep_comap_fst {Ω' α : Type*} [mΩ' : MeasurableSpace Ω'] [mα : MeasurableSpace α]
    {μ : Measure Ω'} {ν : Measure α} [IsProbabilityMeasure ν]
    {m₁ m₂ : MeasurableSpace Ω'} (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ')
    (hind : @Indep Ω' m₁ m₂ mΩ' μ) :
    @Indep (Ω' × α) (m₁.comap (Prod.fst : Ω' × α → Ω')) (m₂.comap Prod.fst)
      (@Prod.instMeasurableSpace Ω' α mΩ' mα) (@Measure.prod Ω' α mΩ' mα μ ν) := by
  rw [Indep_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have hlaw : ∀ {S : Set Ω'}, @MeasurableSet Ω' mΩ' S →
      (@Measure.prod Ω' α mΩ' mα μ ν) ((Prod.fst : Ω' × α → Ω') ⁻¹' S) = μ S := fun {S} _ ↦ by
    rw [show (Prod.fst : Ω' × α → Ω') ⁻¹' S = S ×ˢ (Set.univ : Set α) by ext ⟨_, _⟩; simp,
      @Measure.prod_prod Ω' α mΩ' mα μ ν, measure_univ, mul_one]
  rw [← Set.preimage_inter, hlaw ((hm₁ A hA).inter (hm₂ B hB)), hlaw (hm₁ A hA), hlaw (hm₂ B hB)]
  exact ((Indep_iff _ _ _).mp hind) _ _ hA hB

/-- Product-measure lifting of `IsRemSampling` from `Ω` onto `Ω × Finset ℕ` with
`unifSubsetMeasure`. -/
theorem isRemSampling_prod_unifSubset {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {K r : ℕ} (hrK : r ≤ K) :
    IsRemSampling (μ.prod (unifSubsetMeasure K r)) (comapFiltration ℱ measurable_fst)
      (comapFiltration ℱp measurable_fst) p q (fun k ωs ↦ J k ωs.1) (fun k ωs ↦ J' k ωs.1) := by
  have := hs.isProbabilityMeasure
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  have hprob : IsProbabilityMeasure (μ.prod (unifSubsetMeasure K r)) := inferInstance
  have hlaw_fst : ∀ {A : Set Ω} (_ : MeasurableSet A),
      (μ.prod (unifSubsetMeasure K r)) (Prod.fst ⁻¹' A) = μ A := fun {A} _ ↦ by
    rw [show Prod.fst ⁻¹' A = A ×ˢ Set.univ by ext ⟨_, _⟩; simp, Measure.prod_prod,
      measure_univ, mul_one]
  have hreal_fst : ∀ {A : Set Ω} (hA : MeasurableSet A),
      (μ.prod (unifSubsetMeasure K r)).real (Prod.fst ⁻¹' A) = μ.real A := fun hA ↦ by
    simp only [Measure.real, hlaw_fst hA]
  refine isRemSampling_iff.mpr ⟨hprob, fun k ↦ MeasurableSpace.comap_mono (hs.le_plus k),
    fun k ↦ MeasurableSpace.comap_mono (hs.plus_le k), fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_⟩
  · rw [comapFiltration_apply]
    exact (hs.measurable_J k).comp (comap_measurable Prod.fst)
  · rw [comapFiltration_apply]
    exact (hs.measurable_J' k).comp (comap_measurable Prod.fst)
  · rw [comapFiltration_apply, show MeasurableSpace.comap (fun ωs : Ω × Finset ℕ ↦ J k ωs.1)
        inferInstance = (MeasurableSpace.comap (J k) inferInstance).comap Prod.fst from
      (MeasurableSpace.comap_comp (f := J k) (g := Prod.fst)).symm]
    exact indep_comap_fst ((hs.measurable_J k).comap_le.trans (ℱp.le k)) (ℱ.le k) (hs.indep_J k)
  · rw [comapFiltration_apply, show MeasurableSpace.comap (fun ωs : Ω × Finset ℕ ↦ J' k ωs.1)
        inferInstance = (MeasurableSpace.comap (J' k) inferInstance).comap Prod.fst from
      (MeasurableSpace.comap_comp (f := J' k) (g := Prod.fst)).symm]
    exact indep_comap_fst ((hs.measurable_J' k).comap_le.trans (ℱ.le (k + 1))) (ℱp.le k)
      (hs.indep_J' k)
  · rw [show (fun ωs : Ω × Finset ℕ ↦ J k ωs.1) ⁻¹' {j} = Prod.fst ⁻¹' (J k ⁻¹' {j}) from rfl,
      hreal_fst (((hs.measurable_J k).mono (ℱp.le k) le_rfl) (measurableSet_singleton j)),
      hs.law_J k j]
  · rw [show (fun ωs : Ω × Finset ℕ ↦ J' k ωs.1) ⁻¹' {j} = Prod.fst ⁻¹' (J' k ⁻¹' {j}) from rfl,
      hreal_fst (((hs.measurable_J' k).mono (ℱ.le (k + 1)) le_rfl) (measurableSet_singleton j)),
      hs.law_J' k j]

omit E in
/-- Independence of the second coordinate `Prod.snd` from any sub-`σ`-algebra pulled back along
`Prod.fst` on `μ.prod (unifSubsetMeasure K r)`. -/
lemma indep_comap_snd_fst {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K r : ℕ} (hrK : r ≤ K) (m' : MeasurableSpace Ω) :
    @Indep (Ω × Finset ℕ)
      (MeasurableSpace.comap (Prod.snd : Ω × Finset ℕ → Finset ℕ) inferInstance)
      (m'.comap Prod.fst) (@Prod.instMeasurableSpace Ω (Finset ℕ) mΩ inferInstance)
      (@Measure.prod Ω (Finset ℕ) mΩ inferInstance μ (unifSubsetMeasure K r)) := by
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  rw [Indep_iff]
  rintro _ _ ⟨B, _, rfl⟩ ⟨A, _, rfl⟩
  have h_fst : ∀ S : Set Ω,
      (Prod.fst : Ω × Finset ℕ → Ω) ⁻¹' S = S ×ˢ (Set.univ : Set (Finset ℕ)) :=
    fun _ ↦ by ext ⟨_, _⟩; simp
  have h_snd : ∀ T : Set (Finset ℕ),
      (Prod.snd : Ω × Finset ℕ → Finset ℕ) ⁻¹' T = (Set.univ : Set Ω) ×ˢ T :=
    fun _ ↦ by ext ⟨_, _⟩; simp
  rw [h_snd B, h_fst A, Set.prod_inter_prod, Set.univ_inter, Set.inter_univ,
    @Measure.prod_prod Ω (Finset ℕ) mΩ inferInstance μ (unifSubsetMeasure K r),
    @Measure.prod_prod Ω (Finset ℕ) mΩ inferInstance μ (unifSubsetMeasure K r),
    @Measure.prod_prod Ω (Finset ℕ) mΩ inferInstance μ (unifSubsetMeasure K r),
    measure_univ, measure_univ, one_mul, mul_one, mul_comm]

/-- Almost every pair under `μ.prod (unifSubsetMeasure K r)` has second coordinate in
`Finset.powersetCard r (Finset.Icc 1 K)`. -/
lemma ae_prod_snd_unifSubset {μ : Measure Ω} {K r : ℕ} (hrK : r ≤ K) :
    ∀ᵐ ωs : Ω × Finset ℕ ∂(μ.prod (unifSubsetMeasure K r)),
      ωs.2 ∈ Finset.powersetCard r (Finset.Icc 1 K) := by
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  rw [ae_iff]
  have hpre : {ωs : Ω × Finset ℕ | ¬ ωs.2 ∈ Finset.powersetCard r (Finset.Icc 1 K)} =
      Set.univ ×ˢ {s : Finset ℕ | ¬ s ∈ Finset.powersetCard r (Finset.Icc 1 K)} := by
    ext ⟨_, _⟩; simp
  rw [hpre, Measure.prod_prod, (ae_iff.mp ae_mem_powersetCard_unifSubset), mul_zero]

omit mΩ in
/-- Cumulative sum `remA a K` for a constant step-size sequence `a i = c` (`1 ≤ i`). -/
lemma remA_const_eq (c : ℝ) (a : ℕ → ℝ) (ha_eq : ∀ i, 1 ≤ i → a i = c) (K : ℕ) :
    remA a K = (K : ℝ) * c := by
  induction K with
  | zero => simp
  | succ K ih => rw [remA_succ, ih, ha_eq (K + 1) (by omega)]; push_cast; ring

private lemma subset_measure_setup {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K)
    (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha_eq : ∀ i ∈ Finset.Icc 1 K, a i = c) :
    (∀ᵐ ωs : Ω × Finset ℕ ∂(μ.prod (unifSubsetMeasure K r)),
        ωs.2 ⊆ Finset.Icc 1 K) ∧
      (∀ᵐ ωs : Ω × Finset ℕ ∂(μ.prod (unifSubsetMeasure K r)),
        (ωs.2).Nonempty) ∧
      (∀ i ∈ Finset.Icc 1 K,
        ∫ ωs : Ω × Finset ℕ, subsetWeight Prod.snd i ωs ∂(μ.prod (unifSubsetMeasure K r)) =
          a i / remA a K) := by
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  have hAK : remA a K = (K : ℝ) * c := by
    have hsum : ∑ i ∈ Finset.Icc 1 K, a i = remA a K := by
      clear hc ha_eq hrK this; induction K with
      | zero => simp
      | succ K ih =>
        have hi : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hi, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), remA_succ, ih]; ring
    rw [← hsum, Finset.sum_congr rfl ha_eq, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
  have hae_P := ae_prod_snd_unifSubset (μ := μ) hrK
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · filter_upwards [hae_P] with ωs hmem; exact (Finset.mem_powersetCard.mp hmem).1
  · filter_upwards [hae_P] with ωs hmem
    exact Finset.card_pos.mp ((Finset.mem_powersetCard.mp hmem).2 ▸ hr)
  · have hae : (fun ωs : Ω × Finset ℕ ↦ subsetWeight Prod.snd i ωs) =ᵐ[
        μ.prod (unifSubsetMeasure K r)]
        Set.indicator (Set.univ ×ˢ { s : Finset ℕ | i ∈ s }) (fun _ ↦ (r : ℝ)⁻¹) := by
      filter_upwards [hae_P] with ωs hmem
      have hcard := (Finset.mem_powersetCard.mp hmem).2
      by_cases his : i ∈ ωs.2 <;> simp [subsetWeight_apply, his, hcard]
    have hm : MeasurableSet ((Set.univ : Set Ω) ×ˢ { s : Finset ℕ | i ∈ s }) :=
      MeasurableSet.univ.prod MeasurableSet.of_discrete
    have hreal_prod :
        (μ.prod (unifSubsetMeasure K r)).real (Set.univ ×ˢ { s : Finset ℕ | i ∈ s }) =
          (unifSubsetMeasure K r).real { s | i ∈ s } := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, one_mul]
    rw [integral_congr_ae hae, integral_indicator_const _ hm, smul_eq_mul, hreal_prod,
      unifSubsetMeasure_real_mem hr hrK hi, ha_eq i hi, hAK]
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hK_ne : (K : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; exact_mod_cast by omega
    field_simp [hr_ne, hK_ne, hc.ne']

omit mΩ E in
/-- Positivity of the subset size `min K ⌈K / m⌉` when `1 ≤ K` and `m ≠ 0`. -/
lemma ceil_div_pos {K m : ℕ} [NeZero m] (hK : 1 ≤ K) :
    1 ≤ min K (Nat.ceil ((K : ℝ) / m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega : 0 < K)
  exact le_min hK (Nat.one_le_ceil_iff.mpr (div_pos hK_pos hm_pos))

omit E in
/-- Combined product-measure setup for `r = min K ⌈K / m⌉` under constant step sizes. -/
lemma unifSubset_const_setup {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ha_eq : ∀ i ∈ Finset.Icc 1 K, a i = c) :
    let r := min K (Nat.ceil ((K : ℝ) / m))
    r ≤ K ∧
      (∀ᵐ ωs : Ω × Finset ℕ ∂(μ.prod (unifSubsetMeasure K r)), ωs.2 ⊆ Finset.Icc 1 K) ∧
      (∀ᵐ ωs : Ω × Finset ℕ ∂(μ.prod (unifSubsetMeasure K r)), (ωs.2).Nonempty) ∧
      (∀ i ∈ Finset.Icc 1 K,
        ∫ ωs : Ω × Finset ℕ, subsetWeight Prod.snd i ωs ∂(μ.prod (unifSubsetMeasure K r)) =
          a i / remA a K) := by
  intro r
  have := hs.isProbabilityMeasure
  have hr : 1 ≤ r := ceil_div_pos (m := m) hK
  have hrK : r ≤ K := min_le_left _ _
  exact ⟨hrK, subset_measure_setup (μ := μ) hr hrK a c hc ha_eq⟩

omit mΩ in
/-- Projection compatibility of `remX` along `Prod.fst` on `Ω × Finset ℕ`. -/
lemma remX_prod_fst {m : ℕ} (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ)
    (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m) (i : ℕ) (ωs : Ω × Finset ℕ) :
    remX domG Fcomp g ψ x₀ p a (fun k ωs ↦ J k ωs.1) (fun k ωs ↦ J' k ωs.1) i ωs =
      remX domG Fcomp g ψ x₀ p a J J' i ωs.1 := by
  rw [remX_apply, remX_apply]

end UniformSubsetRealization

end Papers.arxiv_2411_00979
