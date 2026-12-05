module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13419.IndependenceBridge
public import Papers.arxiv_2411_13419.StoppedFiltration

import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2411_13419.ProbabilisticLemmas
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Existence of an Infinite Fire under Positive Spreading Delays

Probabilistic instantiation of `IsIndepForestFire` on `ForestFireSample`, adaptability of the
successive record maxima `recordMax` to the stopped spatial filtration `recordFiltration`, and
almost-sure existence of an infinite fire under positive initial spreading delays.

## Main declarations

* `hasLaw_sampleXi_forestFireMeasure`, `hasLaw_sampleTheta_forestFireMeasure`,
  `hasLaw_sampleDelta_forestFireMeasure`, `iIndepFun_driverCoord_forestFireMeasure`,
  `isIndepForestFire_forestFireMeasure`, `isIndepForestFire_const_theta`,
  `isIndepForestFire_zero_theta`, `isIndepForestFire_const_delta`, `isIndepForestFire_zero_delta`
* `siteFireCount_recordFireIdx_succ_eq_zero`, `measurable_recordFireIdx`, `measurable_recordMax`,
  `siteFireCount_recordFireIdx_eq_zero_of_recordMax_eq_coe`, `recordMax_eq_coe_congr`,
  `measurableSet_recordMax_eq_coe_recordSpatialSigma`, `recordFiltration`
* `exists_pos_linear_lower_bound_delta`, `exists_pos_le_condExp_recordMax_succ_eq_top`,
  `ae_exists_recordMax_eq_top`, `ae_exists_fireReach_eq_top`, `ae_firstInfFire_lt_top`,
  `measure_firstInfFire_lt_top_eq_one`, `measureReal_firstInfFire_lt_top_eq_one`,
  `ae_firstInfFire_lt_top_exp_sample`

## Source correspondence

* `revision1__1_.tex` (lines 76–90, driving independence):
  `iIndepFun_driverCoord_forestFireMeasure`, `isIndepForestFire_forestFireMeasure`,
  `isIndepForestFire_const_theta`, `isIndepForestFire_const_delta`.
* `revision1__1_.tex`, `\label{lem:lem}` (lines 145–178):
  `exists_pos_linear_lower_bound_delta`.
* `revision1__1_.tex`, `\label{t:infirexists}`, `\label{eqstar}`
  (lines 140–142, 180–212): `recordFiltration`, `exists_pos_le_condExp_recordMax_succ_eq_top`,
  `ae_exists_fireReach_eq_top`, `ae_firstInfFire_lt_top`, `measure_firstInfFire_lt_top_eq_one`,
  `measureReal_firstInfFire_lt_top_eq_one`, `ae_firstInfFire_lt_top_exp_sample`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

/-! ### 1. Canonical Sample Space & Constant-Driver Specializations -/

private lemma hasLaw_forestFireMeasure_proj (r : ℝ) (μθ μΔ : ℕ → ℕ → Measure ℝ)
    (ν : ℕ × ℕ → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    {f : ForestFireSample → ℝ} {proj : ForestFireSample → (ℕ × ℕ → ℝ)}
    (q : ℕ × ℕ) (hf : f = (fun g ↦ g q) ∘ proj) (hproj : Measurable proj)
    (hmap : (forestFireMeasure r μθ μΔ).map proj = Measure.infinitePi ν) :
    HasLaw f (ν q) (forestFireMeasure r μθ μΔ) := by
  refine ⟨hf ▸ ((measurable_pi_apply q).comp hproj).aemeasurable, ?_⟩
  rw [hf, ← Measure.map_map (measurable_pi_apply q) hproj, hmap, Measure.infinitePi_map_eval]

/-- Under `forestFireMeasure r μθ μΔ` (`r > 0`), `sampleXi · x i` has law `expMeasure r`. -/
theorem hasLaw_sampleXi_forestFireMeasure {r : ℝ} (hr : 0 < r) (μθ μΔ : ℕ → ℕ → Measure ℝ)
    [∀ x i, IsProbabilityMeasure (μθ x i)] [∀ x i, IsProbabilityMeasure (μΔ x i)] (x i : ℕ) :
    HasLaw (fun ω ↦ sampleXi ω x i) (expMeasure r) (forestFireMeasure r μθ μΔ) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact hasLaw_forestFireMeasure_proj r μθ μΔ (fun _ ↦ expMeasure r) (x, i)
    (by ext; simp) measurable_fst (by rw [forestFireMeasure_def, Measure.map_fst_prod,
      measure_univ, one_smul])

/-- Under `forestFireMeasure r μθ μΔ` (`r > 0`), `sampleTheta · x i` has law `μθ x i`. -/
theorem hasLaw_sampleTheta_forestFireMeasure {r : ℝ} (hr : 0 < r) (μθ μΔ : ℕ → ℕ → Measure ℝ)
    [∀ x i, IsProbabilityMeasure (μθ x i)] [∀ x i, IsProbabilityMeasure (μΔ x i)] (x i : ℕ) :
    HasLaw (fun ω ↦ sampleTheta ω x i) (μθ x i) (forestFireMeasure r μθ μΔ) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact hasLaw_forestFireMeasure_proj r μθ μΔ (fun p ↦ μθ p.1 p.2) (x, i) (by ext; simp)
    (measurable_fst.comp measurable_snd) (by rw [forestFireMeasure_def,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul])

/-- Under `forestFireMeasure r μθ μΔ` (`r > 0`), `sampleDelta · x i` has law `μΔ x i`. -/
theorem hasLaw_sampleDelta_forestFireMeasure {r : ℝ} (hr : 0 < r) (μθ μΔ : ℕ → ℕ → Measure ℝ)
    [∀ x i, IsProbabilityMeasure (μθ x i)] [∀ x i, IsProbabilityMeasure (μΔ x i)] (x i : ℕ) :
    HasLaw (fun ω ↦ sampleDelta ω x i) (μΔ x i) (forestFireMeasure r μθ μΔ) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact hasLaw_forestFireMeasure_proj r μθ μΔ (fun p ↦ μΔ p.1 p.2) (x, i) (by ext; simp)
    (measurable_snd.comp measurable_snd) (by rw [forestFireMeasure_def,
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul])

/-- Under `forestFireMeasure r μθ μΔ` (`r > 0`), `driverCoord sampleXi sampleTheta sampleDelta`
is mutually independent. -/
theorem iIndepFun_driverCoord_forestFireMeasure {r : ℝ} (hr : 0 < r)
    (μθ μΔ : ℕ → ℕ → Measure ℝ)
    [∀ x i, IsProbabilityMeasure (μθ x i)] [∀ x i, IsProbabilityMeasure (μΔ x i)] :
    iIndepFun (driverCoord sampleXi sampleTheta sampleDelta) (forestFireMeasure r μθ μΔ) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (forestFireMeasure r μθ μΔ) := forestFireMeasure_def r μθ μΔ ▸
    inferInstance
  have hc3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets; classical
  let emb (c : Fin 3) : (ℕ × ℕ) ↪ Fin 3 × ℕ × ℕ := ⟨fun q ↦ (c, q), fun _ _ h ↦ by simpa using h⟩
  let Sc (c : Fin 3) : Finset (ℕ × ℕ) := S.preimage (emb c) (emb c).injective.injOn
  have hmem_Sc : ∀ c q, q ∈ Sc c ↔ (c, q) ∈ S := fun _ _ ↦ Finset.mem_preimage
  let Ec (c : Fin 3) : Set (ℕ × ℕ → ℝ) := Set.pi (↑(Sc c) : Set (ℕ × ℕ)) fun q ↦ sets (c, q)
  have hinter_eq : (⋂ p ∈ S, driverCoord sampleXi sampleTheta sampleDelta p ⁻¹' sets p) =
      Ec 0 ×ˢ (Ec 1 ×ˢ Ec 2) := by
    ext ⟨ω₀, ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Ec, Set.mem_pi, Finset.mem_coe,
      hmem_Sc]
    refine ⟨fun h ↦ ⟨fun ⟨x, i⟩ hq ↦ by simpa using h (0, x, i) hq,
        fun ⟨x, i⟩ hq ↦ by simpa using h (1, x, i) hq,
        fun ⟨x, i⟩ hq ↦ by simpa using h (2, x, i) hq⟩, fun ⟨h0, h1, h2⟩ ⟨c, x, i⟩ hp ↦ ?_⟩
    rcases hc3 c with rfl | rfl | rfl
    exacts [by simpa using h0 (x, i) hp, by simpa using h1 (x, i) hp, by simpa using h2 (x, i) hp]
  have hMc : ∀ (c : Fin 3) (f : ℕ → ℕ → ForestFireSample → ℝ)
      (ν : ℕ × ℕ → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)],
      (∀ x i ω, driverCoord sampleXi sampleTheta sampleDelta (c, x, i) ω = f x i ω) →
      (∀ x i, HasLaw (f x i) (ν (x, i)) (forestFireMeasure r μθ μΔ)) →
      Measure.infinitePi ν (Ec c) = ∏ q ∈ Sc c, (forestFireMeasure r μθ μΔ)
        (driverCoord sampleXi sampleTheta sampleDelta (c, q) ⁻¹' sets (c, q)) := by
    intro c f ν _ hcf hlaw
    rw [Measure.infinitePi_pi _ fun q hq ↦ hsets (c, q) ((hmem_Sc c q).mp hq)]
    refine Finset.prod_congr rfl fun ⟨x, i⟩ hq ↦ ?_
    rw [show driverCoord sampleXi sampleTheta sampleDelta (c, x, i) = f x i from
      funext (hcf x i), ← Measure.map_apply_of_aemeasurable (hlaw x i).aemeasurable
      (hsets (c, x, i) ((hmem_Sc c (x, i)).mp hq)), (hlaw x i).map_eq]
  have hS_decomp : S = (Sc 0).map (emb 0) ∪ ((Sc 1).map (emb 1) ∪ (Sc 2).map (emb 2)) := by
    ext ⟨c, q⟩; simp only [Finset.mem_union, Finset.mem_map, hmem_Sc]
    refine ⟨fun hp ↦ ?_, fun h ↦ by
      rcases h with ⟨_, hq, heq⟩ | ⟨_, hq, heq⟩ | ⟨_, hq, heq⟩ <;> exact heq ▸ hq⟩
    rcases hc3 c with rfl | rfl | rfl
    exacts [Or.inl ⟨q, hp, rfl⟩, Or.inr (Or.inl ⟨q, hp, rfl⟩), Or.inr (Or.inr ⟨q, hp, rfl⟩)]
  have hdisj {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
      Disjoint ((Sc c₁).map (emb c₁)) ((Sc c₂).map (emb c₂)) :=
    Finset.disjoint_left.mpr fun _ hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hp2
      exact hne (Prod.mk.inj h).1.symm
  conv_lhs =>
    rw [hinter_eq, forestFireMeasure_def, Measure.prod_prod, Measure.prod_prod,
      hMc 0 (fun x i ω ↦ sampleXi ω x i) _ (by simp) (hasLaw_sampleXi_forestFireMeasure hr μθ μΔ),
      hMc 1 (fun x i ω ↦ sampleTheta ω x i) _ (by simp)
        (hasLaw_sampleTheta_forestFireMeasure hr μθ μΔ),
      hMc 2 (fun x i ω ↦ sampleDelta ω x i) _ (by simp)
        (hasLaw_sampleDelta_forestFireMeasure hr μθ μΔ)]
  conv_rhs => rw [hS_decomp]
  rw [Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj (by decide), hdisj (by decide)⟩),
    Finset.prod_union (hdisj (by decide)), Finset.prod_map, Finset.prod_map, Finset.prod_map]; rfl

/-- Canonical product-measure witness for `IsIndepForestFire` at regrowth rate `1`. -/
theorem isIndepForestFire_forestFireMeasure (μθ μΔ : ℕ → ℕ → Measure ℝ)
    [∀ x i, IsProbabilityMeasure (μθ x i)] [∀ x i, IsProbabilityMeasure (μΔ x i)]
    (hθ : ∀ x i, ∀ᵐ t ∂(μθ x i), 0 ≤ t) (hΔ : ∀ x i, ∀ᵐ t ∂(μΔ x i), 0 ≤ t) :
    IsIndepForestFire (forestFireMeasure 1 μθ μΔ) sampleXi sampleTheta sampleDelta where
  toIsForestFireProcess := isForestFireProcess_forestFireMeasure one_pos μθ μΔ hθ hΔ
  indep_driver := iIndepFun_driverCoord_forestFireMeasure one_pos μθ μΔ
  hasLaw_xi x i := hasLaw_sampleXi_forestFireMeasure one_pos μθ μΔ x i

private lemma iIndepFun_driverCoord_replace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (c₀ : Fin 3) (v : ℝ) {ξ' θ' Δ' : Ω → ℕ → ℕ → ℝ}
    (heq : ∀ c x i ω, (if c = c₀ then v else driverCoord ξ θ Δ (c, x, i) ω) =
      driverCoord ξ' θ' Δ' (c, x, i) ω) :
    iIndepFun (driverCoord ξ' θ' Δ') P := by
  let g : Fin 3 × ℕ × ℕ → ℝ → ℝ := fun p u ↦ if p.1 = c₀ then v else u
  have hg : ∀ p, Measurable (g p) := fun p ↦ by
    dsimp only [g]; split_ifs; exacts [measurable_const, measurable_id]
  exact (show (fun p ω ↦ g p (driverCoord ξ θ Δ p ω)) = driverCoord ξ' θ' Δ' from
    funext fun ⟨c, x, i⟩ ↦ funext fun ω ↦ heq c x i ω) ▸ h.indep_driver.comp g hg

/-- Replacing burning durations `θ` with `θ₀ ≥ 0` preserves `IsIndepForestFire`. -/
theorem isIndepForestFire_const_theta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) :
    IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) Δ :=
  isIndepForestFire_of_iIndepFun h.measurable_xi (fun _ _ ↦ measurable_const) h.measurable_delta
    (iIndepFun_driverCoord_replace h 1 θ₀ (ξ' := ξ) (θ' := fun _ _ _ ↦ θ₀) (Δ' := Δ)
      fun c _ _ _ ↦ by
        rcases ((by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c) with rfl | rfl | rfl <;> simp)
    h.hasLaw_xi (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ hθ₀) h.ae_delta_nonneg

/-- Replacing burning durations `θ` with `0` preserves `IsIndepForestFire`. -/
theorem isIndepForestFire_zero_theta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) : IsIndepForestFire P ξ 0 Δ :=
  isIndepForestFire_const_theta h le_rfl

/-- Replacing spreading delays `Δ` with `a ≥ 0` preserves `IsIndepForestFire`. -/
theorem isIndepForestFire_const_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) {a : ℝ} (ha : 0 ≤ a) :
    IsIndepForestFire P ξ θ (fun _ _ _ ↦ a) :=
  isIndepForestFire_of_iIndepFun h.measurable_xi h.measurable_theta (fun _ _ ↦ measurable_const)
    (iIndepFun_driverCoord_replace h 2 a (ξ' := ξ) (θ' := θ) (Δ' := fun _ _ _ ↦ a)
      fun c _ _ _ ↦ by
        rcases ((by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c) with rfl | rfl | rfl <;> simp)
    h.hasLaw_xi h.ae_theta_nonneg (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ ha)

/-- Replacing spreading delays `Δ` with `0` preserves `IsIndepForestFire`. -/
theorem isIndepForestFire_zero_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) : IsIndepForestFire P ξ θ 0 :=
  isIndepForestFire_const_delta h le_rfl

/-! ### 2. Record-Maximum First-Hit Locality and Stopped Spatial Filtration -/

/-- Every site `x` strictly beyond `recordMax ξ θ Δ k` and within `recordMax ξ θ Δ (k + 1)` is
burnt for the first time by origin fire `recordFireIdx ξ θ Δ (k + 1)`. -/
theorem siteFireCount_recordFireIdx_succ_eq_zero {ξ θ Δ : ℕ → ℕ → ℝ} {k x : ℕ}
    (hgt : recordMax ξ θ Δ k < (x : ℕ∞)) (hle : (x : ℕ∞) ≤ recordMax ξ θ Δ (k + 1)) :
    siteFireCount ξ θ Δ x (recordFireIdx ξ θ Δ (k + 1)) = 0 ∧
      fireReaches ξ θ Δ x (recordFireIdx ξ θ Δ (k + 1)) := by
  refine ⟨?_, (coe_le_fireReach_iff ξ θ Δ x _).mp (recordMax_def ξ θ Δ (k + 1) ▸ hle)⟩
  classical
  rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun q hq hreach ↦ (not_le_of_gt
    ((fireReach_le_recordMax_of_lt_succ (Finset.mem_range.mp hq)).trans_lt hgt))
    ((coe_le_fireReach_iff ξ θ Δ x q).mpr hreach)

private lemma recordFireIdx_succ_of_exists {ξ θ Δ : ℕ → ℕ → ℝ} {k : ℕ}
    (hex : ∃ r, recordFireIdx ξ θ Δ k < r ∧
      fireReach ξ θ Δ (recordFireIdx ξ θ Δ k) < fireReach ξ θ Δ r) :
    recordFireIdx ξ θ Δ (k + 1) = @Nat.find _ (Classical.decPred _) hex := by
  rw [recordFireIdx_succ]; dsimp only; split_ifs; rfl

private lemma recordFireIdx_succ_of_not_exists {ξ θ Δ : ℕ → ℕ → ℝ} {k : ℕ}
    (hno : ¬ ∃ r, recordFireIdx ξ θ Δ k < r ∧
      fireReach ξ θ Δ (recordFireIdx ξ θ Δ k) < fireReach ξ θ Δ r) :
    recordFireIdx ξ θ Δ (k + 1) = recordFireIdx ξ θ Δ k := by
  rw [recordFireIdx_succ]; dsimp only; split_ifs; rfl

/-- Whenever `recordMax ξ θ Δ k = (m : ℕ∞)`, origin fire `recordFireIdx ξ θ Δ k` is the first fire
to reach site `m` and fails to reach `m + 1`. -/
theorem siteFireCount_recordFireIdx_eq_zero_of_recordMax_eq_coe {ξ θ Δ : ℕ → ℕ → ℝ} {k m : ℕ}
    (hm : recordMax ξ θ Δ k = (m : ℕ∞)) :
    siteFireCount ξ θ Δ m (recordFireIdx ξ θ Δ k) = 0 ∧
      fireReaches ξ θ Δ m (recordFireIdx ξ θ Δ k) ∧
      ¬ fireReaches ξ θ Δ (m + 1) (recordFireIdx ξ θ Δ k) := by
  induction k with
  | zero =>
    obtain ⟨hrm, hnr⟩ := (fireReach_eq_coe_iff ξ θ Δ 0 m).mp (recordMax_zero ξ θ Δ ▸ hm)
    simp [hrm, hnr]
  | succ k ih =>
    rcases lt_or_eq_of_le (hm ▸ recordMax_le_succ ξ θ Δ k) with hlt | heq
    · exact ⟨(siteFireCount_recordFireIdx_succ_eq_zero hlt hm.symm.le).1,
        (fireReach_eq_coe_iff ξ θ Δ _ m).mp (recordMax_def ξ θ Δ (k + 1) ▸ hm)⟩
    · have hno : ¬ ∃ r, recordFireIdx ξ θ Δ k < r ∧
          fireReach ξ θ Δ (recordFireIdx ξ θ Δ k) < fireReach ξ θ Δ r := fun hex ↦ by
        have hspec : fireReach ξ θ Δ (recordFireIdx ξ θ Δ k) <
            fireReach ξ θ Δ (recordFireIdx ξ θ Δ (k + 1)) :=
          recordFireIdx_succ_of_exists hex ▸ (@Nat.find_spec _ (Classical.decPred _) hex).2
        rw [← recordMax_def, ← recordMax_def, heq, hm] at hspec; exact lt_irrefl _ hspec
      rw [recordFireIdx_succ_of_not_exists hno]; exact ih heq

private lemma fireReach_lt_iff_exists {ξ θ Δ : ℕ → ℕ → ℝ} (q r : ℕ) :
    fireReach ξ θ Δ q < fireReach ξ θ Δ r ↔
      ∃ x : ℕ, ¬ fireReaches ξ θ Δ (x + 1) q ∧ fireReaches ξ θ Δ (x + 1) r := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hnq, hr⟩ ↦ (((fireReach_le_coe_iff ξ θ Δ q x).mpr hnq).trans_lt
      (by exact_mod_cast Nat.lt_succ_self x)).trans_le ((coe_le_fireReach_iff ξ θ Δ _ r).mpr hr)⟩
  obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact ⟨x, (fireReach_le_coe_iff ξ θ Δ q x).mp hx.symm.le, not_not.mp fun hnr ↦
    (not_le_of_gt (hx ▸ hlt)) ((fireReach_le_coe_iff ξ θ Δ r x).mpr hnr)⟩

/-- Joint measurability of `ω ↦ recordFireIdx (ξ ω) (θ ω) (Δ ω) k`. -/
theorem measurable_recordFireIdx {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (k : ℕ) :
    Measurable fun ω ↦ recordFireIdx (ξ ω) (θ ω) (Δ ω) k := by
  let QSet (p r : ℕ) : Set Ω :=
    {_ω | p < r} ∩ {ω | fireReach (ξ ω) (θ ω) (Δ ω) p < fireReach (ξ ω) (θ ω) (Δ ω) r}
  have hQ_meas : ∀ p r, MeasurableSet (QSet p r) := fun p r ↦ by
    refine (MeasurableSet.const (p < r)).inter ?_
    rw [show {ω | fireReach (ξ ω) (θ ω) (Δ ω) p < fireReach (ξ ω) (θ ω) (Δ ω) r} =
        ⋃ x : ℕ, {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) p}ᶜ ∩
          {ω | fireReaches (ξ ω) (θ ω) (Δ ω) (x + 1) r} by ext ω; simp [fireReach_lt_iff_exists]]
    exact MeasurableSet.iUnion fun x ↦ (measurableSet_fireReaches hξ hθ hΔ (x + 1) p).compl.inter
      (measurableSet_fireReaches hξ hθ hΔ (x + 1) r)
  induction k with
  | zero =>
    exact (show (fun ω ↦ recordFireIdx (ξ ω) (θ ω) (Δ ω) 0) = fun _ ↦ 0 by ext ω; simp) ▸
      measurable_const
  | succ k ih =>
    refine measurable_to_countable' fun n ↦ ?_
    let stepSet (p : ℕ) : Set Ω :=
      (QSet p n ∩ ⋂ q ∈ Finset.range n, (QSet p q)ᶜ) ∪ ({_ω | p = n} ∩ ⋂ r : ℕ, (QSet p r)ᶜ)
    have hpre : (fun ω ↦ recordFireIdx (ξ ω) (θ ω) (Δ ω) (k + 1)) ⁻¹' {n} =
        ⋃ p : ℕ, {ω | recordFireIdx (ξ ω) (θ ω) (Δ ω) k = p} ∩ stepSet p := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hn ↦ ?_, ?_⟩
      · set p := recordFireIdx (ξ ω) (θ ω) (Δ ω) k
        refine ⟨p, rfl, ?_⟩
        by_cases hex : ∃ r, ω ∈ QSet p r
        · have hn_eq := (recordFireIdx_succ_of_exists hex).symm.trans hn
          exact Or.inl ⟨hn_eq ▸ @Nat.find_spec _ (Classical.decPred _) hex,
            Set.mem_iInter₂.mpr fun q hq ↦ @Nat.find_min _ (Classical.decPred _) hex _
              (hn_eq.symm ▸ Finset.mem_range.mp hq)⟩
        · exact Or.inr ⟨(recordFireIdx_succ_of_not_exists hex).symm.trans hn,
            Set.mem_iInter.mpr fun r hQr ↦ hex ⟨r, hQr⟩⟩
      · rintro ⟨p, hp, (⟨hQn, hmin_n⟩ | ⟨rfl, hnone⟩)⟩
        · have hex : ∃ r, ω ∈ QSet (recordFireIdx (ξ ω) (θ ω) (Δ ω) k) r := ⟨n, hp ▸ hQn⟩
          rw [recordFireIdx_succ_of_exists hex]
          exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex _ (hp ▸ hQn))
            (not_lt.mp fun hlt ↦ Set.mem_iInter₂.mp hmin_n _ (Finset.mem_range.mpr hlt)
              (hp ▸ @Nat.find_spec _ (Classical.decPred _) hex))
        · have hno : ¬ ∃ r, ω ∈ QSet (recordFireIdx (ξ ω) (θ ω) (Δ ω) k) r :=
            fun ⟨r, hr⟩ ↦ Set.mem_iInter.mp hnone r (hp ▸ hr)
          rw [recordFireIdx_succ_of_not_exists hno, hp]
    rw [hpre]
    exact MeasurableSet.iUnion fun p ↦ (measurableSet_eq_fun ih measurable_const).inter
      (((hQ_meas p n).inter (Finset.measurableSet_biInter _ fun q _ ↦ (hQ_meas p q).compl)).union
        ((MeasurableSet.const (p = n)).inter (MeasurableSet.iInter fun r ↦ (hQ_meas p r).compl)))

/-- Joint measurability of `ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) k` into `ℕ∞`. -/
theorem measurable_recordMax {Ω : Type*} [MeasurableSpace Ω] {ξ θ Δ : Ω → ℕ → ℕ → ℝ}
    (hξ : ∀ x i, Measurable fun ω ↦ ξ ω x i) (hθ : ∀ x i, Measurable fun ω ↦ θ ω x i)
    (hΔ : ∀ x i, Measurable fun ω ↦ Δ ω x i) (k : ℕ) :
    Measurable fun ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) k := by
  refine measurable_to_countable' fun a ↦ ?_
  rw [show (fun ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) k) ⁻¹' {a} =
      ⋃ n : ℕ, {ω | recordFireIdx (ξ ω) (θ ω) (Δ ω) k = n} ∩
        {ω | fireReach (ξ ω) (θ ω) (Δ ω) n = a} by ext ω; simp [recordMax_def]]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_eq_fun (measurable_recordFireIdx hξ hθ hΔ k) measurable_const).inter
      (measurableSet_eq_fun (measurable_fireReach hξ hθ hΔ n) measurable_const)

private lemma recordFireIdx_and_recordMax_congr_of_le_coe {ξ₁ θ₁ Δ₁ ξ₂ θ₂ Δ₂ : ℕ → ℕ → ℝ}
    {k m : ℕ} (hξ : ∀ y ≤ m, ∀ i, ξ₁ y i = ξ₂ y i) (hθ : ∀ y ≤ m, ∀ i, θ₁ y i = θ₂ y i)
    (hΔ : ∀ y ≤ m, ∀ i, Δ₁ y i = Δ₂ y i) (hξ0 : ξ₁ (m + 1) 0 = ξ₂ (m + 1) 0)
    (hm₁ : recordMax ξ₁ θ₁ Δ₁ k ≤ (m : ℕ∞)) :
    ∀ j ≤ k, recordFireIdx ξ₁ θ₁ Δ₁ j = recordFireIdx ξ₂ θ₂ Δ₂ j ∧
      recordMax ξ₁ θ₁ Δ₁ j = recordMax ξ₂ θ₂ Δ₂ j := by
  have hex_nat : ∀ {a : ℕ∞}, a ≤ (m : ℕ∞) → ∃ N : ℕ, (N : ℕ∞) = a := fun h ↦
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top m) h)
  have hreach_le : ∀ y ≤ m, ∀ r, fireReaches ξ₁ θ₁ Δ₁ y r ↔ fireReaches ξ₂ θ₂ Δ₂ y r :=
    fun y hy r ↦ ((fireReaches_and_arrival_congr (x := m) (k := r)
      (fun z hz i _ ↦ hξ z hz i) (fun z hz i _ ↦ hθ z hz i) (fun z hz i _ ↦ hΔ z hz i)).1
      y hy r le_rfl).1
  obtain ⟨hnone_iff, hstep, _⟩ := firstHit_succ_congr hξ hθ hΔ hξ0
  have hmono₁ : Monotone (recordMax ξ₁ θ₁ Δ₁) := monotone_nat_of_le_succ (recordMax_le_succ _ _ _)
  have hmax_of_idx : ∀ j, recordFireIdx ξ₁ θ₁ Δ₁ j = recordFireIdx ξ₂ θ₂ Δ₂ j →
      recordMax ξ₁ θ₁ Δ₁ j ≤ (m : ℕ∞) →
      (∀ q < recordFireIdx ξ₁ θ₁ Δ₁ j, ¬ fireReaches ξ₁ θ₁ Δ₁ (m + 1) q) →
      recordMax ξ₁ θ₁ Δ₁ j = recordMax ξ₂ θ₂ Δ₂ j := by
    intro j hidx hj_le hnone
    obtain ⟨N, hN⟩ := hex_nat hj_le
    have hNm : N ≤ m := Nat.cast_le.mp (hN ▸ hj_le)
    have hp₁ : fireReach ξ₁ θ₁ Δ₁ (recordFireIdx ξ₁ θ₁ Δ₁ j) = (N : ℕ∞) :=
      (recordMax_def ξ₁ θ₁ Δ₁ j).symm.trans hN.symm
    obtain ⟨hrN, hnrN1⟩ := (fireReach_eq_coe_iff ξ₁ θ₁ Δ₁ _ N).mp hp₁
    have hp₂ : fireReach ξ₂ θ₂ Δ₂ (recordFireIdx ξ₁ θ₁ Δ₁ j) = (N : ℕ∞) := by
      refine (fireReach_eq_coe_iff ξ₂ θ₂ Δ₂ _ N).mpr ⟨(hreach_le N hNm _).mp hrN, ?_⟩
      rcases lt_or_eq_of_le hNm with hlt | rfl
      exacts [fun h ↦ hnrN1 ((hreach_le (N + 1) hlt _).mpr h),
        fun h ↦ hnrN1 ((hstep _ hnone).1.mpr h)]
    rw [recordMax_def, recordMax_def, ← hidx, hp₁, hp₂]
  intro j hjk; induction j with
  | zero =>
    exact ⟨by simp, hmax_of_idx 0 (by simp) ((hmono₁ (Nat.zero_le k)).trans hm₁) (by simp)⟩
  | succ j ih =>
    obtain ⟨hidx_j, hmax_j⟩ := ih (Nat.le_of_succ_le hjk)
    set p := recordFireIdx ξ₁ θ₁ Δ₁ j
    have hj_le : recordMax ξ₁ θ₁ Δ₁ j ≤ (m : ℕ∞) := (hmono₁ (Nat.le_of_succ_le hjk)).trans hm₁
    have hj1_le : recordMax ξ₁ θ₁ Δ₁ (j + 1) ≤ (m : ℕ∞) := (hmono₁ hjk).trans hm₁
    obtain ⟨N, hN⟩ := hex_nat hj_le
    have hp₁ : fireReach ξ₁ θ₁ Δ₁ p = (N : ℕ∞) := (recordMax_def ξ₁ θ₁ Δ₁ j).symm.trans hN.symm
    have hp₂ : fireReach ξ₂ θ₂ Δ₂ p = (N : ℕ∞) := by
      rw [hidx_j, ← recordMax_def, ← hmax_j]; exact hN.symm
    rcases lt_or_eq_of_le (Nat.cast_le.mp (hN ▸ hj_le)) with hlt_m | rfl
    · have hpred_iff : ∀ r, (p < r ∧ fireReach ξ₁ θ₁ Δ₁ p < fireReach ξ₁ θ₁ Δ₁ r) ↔
          (recordFireIdx ξ₂ θ₂ Δ₂ j < r ∧
            fireReach ξ₂ θ₂ Δ₂ (recordFireIdx ξ₂ θ₂ Δ₂ j) < fireReach ξ₂ θ₂ Δ₂ r) := fun r ↦ by
        rw [← hidx_j, hp₁, hp₂]; refine and_congr_right' ?_
        rw [← not_le, fireReach_le_coe_iff, not_not, ← not_le, fireReach_le_coe_iff, not_not,
          hreach_le (N + 1) hlt_m r]
      have hidx_succ : recordFireIdx ξ₁ θ₁ Δ₁ (j + 1) = recordFireIdx ξ₂ θ₂ Δ₂ (j + 1) := by
        by_cases hex₁ : ∃ r, p < r ∧ fireReach ξ₁ θ₁ Δ₁ p < fireReach ξ₁ θ₁ Δ₁ r
        · have hex₂ := hex₁.imp fun r hr ↦ (hpred_iff r).mp hr
          rw [recordFireIdx_succ_of_exists hex₁, recordFireIdx_succ_of_exists hex₂]
          exact le_antisymm
            (@Nat.find_min' _ (Classical.decPred _) hex₁ _
              ((hpred_iff _).mpr (@Nat.find_spec _ (Classical.decPred _) hex₂)))
            (@Nat.find_min' _ (Classical.decPred _) hex₂ _
              ((hpred_iff _).mp (@Nat.find_spec _ (Classical.decPred _) hex₁)))
        · have hex₂ : ¬ ∃ r, recordFireIdx ξ₂ θ₂ Δ₂ j < r ∧
              fireReach ξ₂ θ₂ Δ₂ (recordFireIdx ξ₂ θ₂ Δ₂ j) < fireReach ξ₂ θ₂ Δ₂ r :=
            fun h ↦ hex₁ (h.imp fun r hr ↦ (hpred_iff r).mpr hr)
          exact (recordFireIdx_succ_of_not_exists hex₁).trans
            (hidx_j.trans (recordFireIdx_succ_of_not_exists hex₂).symm)
      exact ⟨hidx_succ, hmax_of_idx (j + 1) hidx_succ hj1_le fun q hq ↦
        (fireReach_le_coe_iff ξ₁ θ₁ Δ₁ q m).mp
          ((fireReach_le_recordMax_of_lt_succ hq).trans hj_le)⟩
    · have hj1_eq := le_antisymm hj1_le (hN ▸ recordMax_le_succ ξ₁ θ₁ Δ₁ j)
      have hno₁ : ¬ ∃ r, p < r ∧ fireReach ξ₁ θ₁ Δ₁ p < fireReach ξ₁ θ₁ Δ₁ r := fun hex ↦ by
        have hspec : fireReach ξ₁ θ₁ Δ₁ p < fireReach ξ₁ θ₁ Δ₁ (recordFireIdx ξ₁ θ₁ Δ₁ (j + 1)) :=
          recordFireIdx_succ_of_exists hex ▸ (@Nat.find_spec _ (Classical.decPred _) hex).2
        rw [← recordMax_def, ← recordMax_def, ← hN, hj1_eq] at hspec; exact lt_irrefl _ hspec
      have hall_none₁ : ∀ r, ¬ fireReaches ξ₁ θ₁ Δ₁ (N + 1) r := fun r ↦
        (fireReach_le_coe_iff ξ₁ θ₁ Δ₁ r N).mp <|
          if hrp : r ≤ p then (fireReach_le_recordMax_of_le hrp).trans hj_le
          else hp₁ ▸ not_lt.mp fun hlt_r ↦ hno₁ ⟨r, Nat.lt_of_not_ge hrp, hlt_r⟩
      have hno₂ : ¬ ∃ r, recordFireIdx ξ₂ θ₂ Δ₂ j < r ∧
          fireReach ξ₂ θ₂ Δ₂ (recordFireIdx ξ₂ θ₂ Δ₂ j) < fireReach ξ₂ θ₂ Δ₂ r := by
        rintro ⟨r, _, hlt_r⟩; rw [← hidx_j, hp₂] at hlt_r
        exact (not_le_of_gt hlt_r) ((fireReach_le_coe_iff ξ₂ θ₂ Δ₂ r N).mpr
          ((hnone_iff (r + 1)).mp (fun q _ ↦ hall_none₁ q) r (Nat.lt_succ_self r)))
      have hidx₁ := recordFireIdx_succ_of_not_exists hno₁
      have hidx₂ := (recordFireIdx_succ_of_not_exists hno₂).trans hidx_j.symm
      exact ⟨hidx₁.trans hidx₂.symm, by rw [recordMax_def, recordMax_def, hidx₁, hidx₂, hp₁, hp₂]⟩

/-- **First-hit spatial locality of `{recordMax = m}`**: if two driving triples agree on sites
`y ≤ m` and `ξ₁ (m + 1) 0 = ξ₂ (m + 1) 0`, then `recordMax₁ k = m ↔ recordMax₂ k = m`. -/
theorem recordMax_eq_coe_congr {ξ₁ θ₁ Δ₁ ξ₂ θ₂ Δ₂ : ℕ → ℕ → ℝ} {k m : ℕ}
    (hξ : ∀ y ≤ m, ∀ i, ξ₁ y i = ξ₂ y i) (hθ : ∀ y ≤ m, ∀ i, θ₁ y i = θ₂ y i)
    (hΔ : ∀ y ≤ m, ∀ i, Δ₁ y i = Δ₂ y i) (hξ0 : ξ₁ (m + 1) 0 = ξ₂ (m + 1) 0) :
    recordMax ξ₁ θ₁ Δ₁ k = (m : ℕ∞) ↔ recordMax ξ₂ θ₂ Δ₂ k = (m : ℕ∞) :=
  ⟨fun h ↦ (recordFireIdx_and_recordMax_congr_of_le_coe
      hξ hθ hΔ hξ0 h.le k le_rfl).2.symm.trans h,
   fun h ↦ (recordFireIdx_and_recordMax_congr_of_le_coe (fun y hy i ↦ (hξ y hy i).symm)
     (fun y hy i ↦ (hθ y hy i).symm) (fun y hy i ↦ (hΔ y hy i).symm)
     hξ0.symm h.le k le_rfl).2.symm.trans h⟩

private noncomputable def reconstructRecordSpatial (c : Fin 3) (S : Set (Fin 3 × ℕ × ℕ))
    (z : S → ℝ) (y i : ℕ) : ℝ := by
  classical exact if h : (c, y, i) ∈ S then z ⟨(c, y, i), h⟩ else 0

private lemma measurable_reconstructRecordSpatial (c : Fin 3) (S : Set (Fin 3 × ℕ × ℕ))
    (y i : ℕ) : Measurable fun z : S → ℝ ↦ reconstructRecordSpatial c S z y i := by
  classical
  unfold reconstructRecordSpatial; split_ifs with h
  exacts [measurable_pi_apply (⟨(c, y, i), h⟩ : S), measurable_const]

/-- Measurability of `{recordMax k = m}` with respect to `recordSpatialSigma ξ θ Δ m`. -/
theorem measurableSet_recordMax_eq_coe_recordSpatialSigma {Ω : Type*} (ξ θ Δ : Ω → ℕ → ℕ → ℝ)
    (k m : ℕ) :
    MeasurableSet[recordSpatialSigma ξ θ Δ m]
      {ω | recordMax (ξ ω) (θ ω) (Δ ω) k = (m : ℕ∞)} := by
  let S : Set (Fin 3 × ℕ × ℕ) := {p | p.2.1 ≤ m ∨ p = (0, m + 1, 0)}
  let E : Set (S → ℝ) := {z | recordMax (reconstructRecordSpatial 0 S z)
    (reconstructRecordSpatial 1 S z) (reconstructRecordSpatial 2 S z) k = (m : ℕ∞)}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_recordMax
    (measurable_reconstructRecordSpatial 0 S) (measurable_reconstructRecordSpatial 1 S)
    (measurable_reconstructRecordSpatial 2 S) k) measurable_const
  have hpre : {ω | recordMax (ξ ω) (θ ω) (Δ ω) k = (m : ℕ∞)} =
      recordSpatialCoord ξ θ Δ m ⁻¹' E := by
    ext ω
    change recordMax (ξ ω) (θ ω) (Δ ω) k = (m : ℕ∞) ↔
      recordMax (reconstructRecordSpatial 0 S (recordSpatialCoord ξ θ Δ m ω))
        (reconstructRecordSpatial 1 S (recordSpatialCoord ξ θ Δ m ω))
        (reconstructRecordSpatial 2 S (recordSpatialCoord ξ θ Δ m ω)) k = (m : ℕ∞)
    have hmem (c : Fin 3) {y i : ℕ} (hy : y ≤ m) : (c, y, i) ∈ S := Or.inl hy
    exact recordMax_eq_coe_congr (fun y hy i ↦ by simp [reconstructRecordSpatial, hmem 0 hy])
      (fun y hy i ↦ by simp [reconstructRecordSpatial, hmem 1 hy])
      (fun y hy i ↦ by simp [reconstructRecordSpatial, hmem 2 hy])
      (by simp [reconstructRecordSpatial, show ((0 : Fin 3), m + 1, 0) ∈ S from Or.inr rfl])
  rw [recordSpatialSigma_def, hpre]; exact ⟨E, hE, rfl⟩

/-- Adaptability of `{recordMax = m}` to `recordSpatialFiltration`. -/
theorem measurableSet_recordMax_eq_coe_recordSpatialFiltration {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (ξ θ Δ : Ω → ℕ → ℕ → ℝ)
    (hff : IsForestFireProcess P ξ θ Δ) (k m : ℕ) :
    MeasurableSet[recordSpatialFiltration ξ θ Δ hff m]
      {ω | recordMax (ξ ω) (θ ω) (Δ ω) k = (m : ℕ∞)} :=
  (recordSpatialFiltration_apply ξ θ Δ hff m).symm ▸
    measurableSet_recordMax_eq_coe_recordSpatialSigma _ _ _ _ _

/-- Stopped filtration `ℱ_k` generated by `recordSpatialFiltration` stopped at `recordMax k`. -/
noncomputable def recordFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) : Filtration ℕ mΩ :=
  stoppedFiltration (recordSpatialFiltration ξ θ Δ hff)
    (fun k ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) k) (fun k ω ↦ recordMax_le_succ (ξ ω) (θ ω) (Δ ω) k)
    (measurableSet_recordMax_eq_coe_recordSpatialFiltration ξ θ Δ hff)

/-- Definitional expansion of `recordFiltration`. -/
theorem recordFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) :
    recordFiltration ξ θ Δ hff =
      stoppedFiltration (recordSpatialFiltration ξ θ Δ hff)
        (fun k ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) k)
        (fun k ω ↦ recordMax_le_succ (ξ ω) (θ ω) (Δ ω) k)
        (measurableSet_recordMax_eq_coe_recordSpatialFiltration ξ θ Δ hff) := by
  unfold recordFiltration; rfl

@[simp, grind =]
theorem recordFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (hff : IsForestFireProcess P ξ θ Δ) (k : ℕ) :
    recordFiltration ξ θ Δ hff k = stoppedSigma (recordSpatialFiltration ξ θ Δ hff)
      (fun ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) k)
      (measurableSet_recordMax_eq_coe_recordSpatialFiltration ξ θ Δ hff k) := by
  rw [recordFiltration_def]; simp

/-! ### 3. Uniform Delay Drift, Conditional Survival Bound, and Infinite Fire Existence -/

private def linearDriftSet (δ₁ : ℝ) : Set (ℕ → ℝ) :=
  {d | ∀ n : ℕ, 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, d j}

private lemma measurableSet_linearDriftSet (δ₁ : ℝ) : MeasurableSet (linearDriftSet δ₁) := by
  rw [show linearDriftSet δ₁ = ⋂ (n : ℕ) (_ : 1 ≤ n),
      {d : ℕ → ℝ | (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, d j} by ext; simp [linearDriftSet]]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

/-- **Uniform positive linear drift lower bound for initial spreading delays**: when initial site
delays `Δ · x 0` are identically distributed with `0 < P {ω | 0 < Δ ω 0 0}`, there exist `δ₁ > 0`
and `δ₂ > 0` independent of `m` bounding `P.real {∀ n ≥ 1, n * δ₁ ≤ ∑_{j < n} Δ (m + 1 + j) 0}`
below by `δ₂`. -/
theorem exists_pos_linear_lower_bound_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ m : ℕ, δ₂ ≤ P.real {ω | ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, Δ ω (m + 1 + j) 0} := by
  have := h.isProbabilityMeasure
  have hind0 : iIndepFun (fun j ω ↦ Δ ω j 0) P := by
    simpa only [zero_add] using h.iIndepFun_delta_first_from 0
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hbase⟩ := exists_pos_linear_lower_bound_prob hind0 hΔ_ident
    (fun j ↦ h.ae_delta_nonneg j 0) hΔ_pos
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, fun m ↦ hbase.trans_eq ?_⟩
  have h_pi : IdentDistrib (fun ω j ↦ Δ ω (m + 1 + j) 0) (fun ω j ↦ Δ ω j 0) P P :=
    IdentDistrib.pi (fun j ↦ (hΔ_ident (m + 1 + j)).trans (hΔ_ident j).symm)
      (h.iIndepFun_delta_first_from (m + 1)) hind0
  change P.real ((fun ω j ↦ Δ ω j 0) ⁻¹' linearDriftSet δ₁) =
    P.real ((fun ω j ↦ Δ ω (m + 1 + j) 0) ⁻¹' linearDriftSet δ₁)
  rw [measureReal_def, measureReal_def, h_pi.measure_mem_eq (measurableSet_linearDriftSet δ₁)]

private lemma recordMax_succ_eq_top_of_xi_le_sum_delta {ξ θ Δ : ℕ → ℕ → ℝ} {k m : ℕ}
    (hθ : ∀ y, 0 ≤ θ y 0) (hex_hit : ∃ r, fireReaches ξ θ Δ (m + 1) r)
    (hm : recordMax ξ θ Δ k = (m : ℕ∞))
    (hxi_le : ∀ n : ℕ, ξ (m + 2 + n) 0 ≤
      siteFireTime ξ θ Δ (m + 1) 0 + ∑ j ∈ Finset.range (n + 1), Δ (m + 1 + j) 0) :
    recordMax ξ θ Δ (k + 1) = ⊤ := by
  set rk := recordFireIdx ξ θ Δ k
  have hex_rec : ∃ r, rk < r ∧ fireReach ξ θ Δ rk < fireReach ξ θ Δ r := by
    obtain ⟨r, hr⟩ := hex_hit
    have hr_gt : (m : ℕ∞) < fireReach ξ θ Δ r :=
      not_le.mp fun hle ↦ ((fireReach_le_coe_iff ξ θ Δ r m).mp hle) hr
    exact ⟨r, not_le.mp fun hle ↦ (not_le_of_gt hr_gt) (hm ▸ fireReach_le_recordMax_of_le hle),
      by rwa [← recordMax_def, hm]⟩
  set rStar := recordFireIdx ξ θ Δ (k + 1)
  have hrStar_m1 : fireReaches ξ θ Δ (m + 1) rStar := by
    have hgt : recordMax ξ θ Δ k < recordMax ξ θ Δ (k + 1) := by
      rw [recordMax_def, recordMax_def, recordFireIdx_succ_of_exists hex_rec]
      exact (@Nat.find_spec _ (Classical.decPred _) hex_rec).2
    rw [hm, recordMax_def] at hgt
    exact not_not.mp fun hnr ↦ (not_le_of_gt hgt) ((fireReach_le_coe_iff ξ θ Δ rStar m).mpr hnr)
  have hc_m1 : siteFireCount ξ θ Δ (m + 1) rStar = 0 := by
    classical
    rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun q hq hreach ↦ ((fireReach_le_coe_iff ξ θ Δ q m).mp
      (hm ▸ fireReach_le_recordMax_of_lt_succ (Finset.mem_range.mp hq))) hreach
  have hprop : ∀ n : ℕ, siteFireCount ξ θ Δ (m + 1 + n) rStar = 0 ∧
      fireReaches ξ θ Δ (m + 1 + n) rStar ∧
      siteFireTime ξ θ Δ (m + 1) 0 + ∑ j ∈ Finset.range n, Δ (m + 1 + j) 0 ≤
        siteFireTime ξ θ Δ (m + 1 + n) 0 := fun n ↦ by
    induction n with
    | zero => simp [hc_m1, hrStar_m1]
    | succ n ih =>
      obtain ⟨hc_n, hr_n, ht_n⟩ := ih
      have htree_le : ξ (m + 1 + n + 1) 0 ≤
          siteFireTime ξ θ Δ (m + 1 + n) 0 + Δ (m + 1 + n) 0 := by
        have h1 := hxi_le n
        rw [show m + 2 + n = m + 1 + n + 1 by omega, Finset.sum_range_succ] at h1; linarith
      have hr_succ : fireReaches ξ θ Δ (m + 1 + n + 1) rStar := by
        rw [fireReaches_succ_iff_of_siteFireCount_eq_zero hc_n hr_n]
        rcases eq_or_lt_of_le (hθ (m + 1 + n)) with h0 | hpos
        exacts [Or.inl ⟨h0.symm, htree_le⟩, Or.inr ⟨hpos, by linarith⟩]
      obtain ⟨harr_eq, hsft_eq⟩ := fireArrivalTime_succ_of_siteFireCount_eq_zero hc_n hr_succ
      refine ⟨siteFireCount_succ_eq_zero_of_eq_zero hc_n, hr_succ, ?_⟩
      rw [← Nat.add_assoc (m + 1) n 1, hsft_eq, harr_eq, Finset.sum_range_succ]
      exact (by linarith : siteFireTime ξ θ Δ (m + 1) 0 +
          (∑ j ∈ Finset.range n, Δ (m + 1 + j) 0 + Δ (m + 1 + n) 0) ≤
        siteFireTime ξ θ Δ (m + 1 + n) 0 + Δ (m + 1 + n) 0).trans (le_max_right _ _)
  rw [recordMax_def, fireReach_eq_top_iff]; intro y; by_cases hy : y ≤ m + 1
  exacts [fireReaches_mono_left hy hrStar_m1,
    (show y = m + 1 + (y - (m + 1)) by omega) ▸ (hprop (y - (m + 1))).2.1]

/-- **Uniform conditional survival lower bound**: almost surely on `{recordMax k < ⊤}`, the
conditional probability of `{recordMax (k + 1) = ⊤}` given `recordFiltration k` is at least `c₀`
for some deterministic `c₀ > 0`. -/
theorem exists_pos_le_condExp_recordMax_succ_eq_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    ∃ c₀ > 0, ∀ k : ℕ, ∀ᵐ ω ∂P, recordMax (ξ ω) (θ ω) (Δ ω) k < ⊤ →
      c₀ ≤ P[{u | recordMax (ξ u) (θ u) (Δ u) (k + 1) = ⊤}.indicator (1 : Ω → ℝ) |
        recordFiltration ξ θ Δ h.toIsForestFireProcess k] ω := by
  have := h.isProbabilityMeasure
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hΔ_drift⟩ :=
    exists_pos_linear_lower_bound_delta h hΔ_ident hΔ_pos
  set ε₀ : ℝ := seqProdProb (fun n ↦ 1 - Real.exp (-((n + 1 : ℕ) : ℝ) * δ₁))
  have hε₀_pos : 0 < ε₀ := seqProdProb_one_sub_exp_neg_mul_pos hδ₁
  refine ⟨ε₀ * δ₂, mul_pos hε₀_pos hδ₂, fun k ↦ ?_⟩
  let A : Set Ω := {ω | recordMax (ξ ω) (θ ω) (Δ ω) (k + 1) = ⊤}
  have hA_meas : MeasurableSet[mΩ] A := measurableSet_eq_fun
    (measurable_recordMax h.measurable_xi h.measurable_theta h.measurable_delta (k + 1))
    measurable_const
  rw [recordFiltration_def]
  refine ae_le_condExp_indicator_stoppedFiltration
    (recordSpatialFiltration ξ θ Δ h.toIsForestFireProcess)
    (fun j ω ↦ recordMax (ξ ω) (θ ω) (Δ ω) j) (fun j ω ↦ recordMax_le_succ (ξ ω) (θ ω) (Δ ω) j)
    (measurableSet_recordMax_eq_coe_recordSpatialFiltration ξ θ Δ h.toIsForestFireProcess)
    Subset.rfl (measurableSet_lt_top_stoppedFiltration _ _ _ _ k) hA_meas
    fun m S hS_meas hS_sub ↦ ?_
  rw [recordSpatialFiltration_apply] at hS_meas
  have hS_ind_rec : Measurable[recordSpatialSigma ξ θ Δ m] (S.indicator (1 : Ω → ℝ)) :=
    measurable_const.indicator hS_meas
  let Z₀ : Ω → ℝ × ℝ := fun ω ↦
    (S.indicator (1 : Ω → ℝ) ω, siteFireTime (ξ ω) (θ ω) (Δ ω) (m + 1) 0)
  have hZ₀_rec : Measurable[recordSpatialSigma ξ θ Δ m] Z₀ :=
    hS_ind_rec.prodMk (measurable_siteFireTime_succ_zero_recordSpatialSigma ξ θ Δ m)
  let Z : Ω → (ℝ × ℝ) × (ℕ → ℝ) := fun ω ↦ (Z₀ ω, fun j ↦ Δ ω (m + 1 + j) 0)
  have hZ_meas : Measurable Z :=
    (hZ₀_rec.mono (recordSpatialSigma_le h.measurable_xi h.measurable_theta h.measurable_delta m)
      le_rfl).prodMk (measurable_pi_iff.mpr fun j ↦ h.measurable_delta (m + 1 + j) 0)
  let X : ℕ → Ω → ℝ := fun n ω ↦ ξ ω (m + 2 + n) 0
  have hD_meas := measurableSet_linearDriftSet δ₁
  let B : Set ((ℝ × ℝ) × (ℕ → ℝ)) := {z | z.1.1 = 1 ∧ z.2 ∈ linearDriftSet δ₁}
  have hB_meas : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).inter
      (hD_meas.preimage measurable_snd)
  let σ : ((ℝ × ℝ) × (ℕ → ℝ)) → ℕ → ℝ := fun z n ↦
    max 0 z.1.2 + ∑ j ∈ Finset.range (n + 1), max 0 (z.2 j)
  have hσ_meas : ∀ n, Measurable fun z ↦ σ z n := fun n ↦
    (measurable_const.max (measurable_snd.comp measurable_fst)).add (Finset.measurable_sum _
      fun j _ ↦ measurable_const.max ((measurable_pi_apply j).comp measurable_snd))
  have hσ_nn : ∀ z n, 0 ≤ σ z n := fun z n ↦
    add_nonneg (le_max_left 0 _) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
  have hfub := measureReal_inter_forall_le_eq_setIntegral_seqProdProb
    (h.iIndepFun_xi_first_from (m + 2)) (fun n ↦ h.hasLaw_xi (m + 2 + n) 0) hZ_meas
    (indepFun_xi_and_delta_of_measurable_recordSpatialSigma h hZ₀_rec) hB_meas hσ_meas hσ_nn
  let Dm : Set Ω := (fun ω j ↦ Δ ω (m + 1 + j) 0) ⁻¹' linearDriftSet δ₁
  have hpre_B : Z ⁻¹' B = S ∩ Dm := by
    ext ω; simp only [Set.mem_preimage, B, Z, Z₀, Set.mem_ofPred_eq, Set.mem_inter_iff, Dm]
    exact and_congr_left' (by by_cases hω : ω ∈ S <;> simp [hω])
  have hSD_prob : P.real (S ∩ Dm) = P.real Dm * P.real S := by
    have hm_eq := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_delta_from_succ_of_measurable_recordSpatialSigma h hS_ind_rec)
      (linearDriftSet δ₁) {(1 : ℝ)} hD_meas (measurableSet_singleton 1)
    rw [show (S.indicator (1 : Ω → ℝ)) ⁻¹' {(1 : ℝ)} = S by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω], Set.inter_comm] at hm_eq
    rw [measureReal_def, hm_eq, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      mul_comm]
  have hlow_int : ε₀ * P.real (S ∩ Dm) ≤
      ∫ ω in Z ⁻¹' B, seqProdProb (fun n ↦ 1 - Real.exp (-σ (Z ω) n)) ∂P := by
    rw [hpre_B]
    have hSM : MeasurableSet (S ∩ Dm) :=
      (recordSpatialSigma_le h.measurable_xi h.measurable_theta h.measurable_delta m _ hS_meas)
        |>.inter (hD_meas.preimage (measurable_pi_iff.mpr fun j ↦ h.measurable_delta _ 0))
    have h01 : ∀ n ω, 0 ≤ 1 - Real.exp (-σ (Z ω) n) ∧ 1 - Real.exp (-σ (Z ω) n) ≤ 1 := fun n ω ↦
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hσ_nn (Z ω) n))),
        sub_le_self 1 (Real.exp_nonneg _)⟩
    have hm_prod : Measurable fun ω ↦ seqProdProb (fun n ↦ 1 - Real.exp (-σ (Z ω) n)) :=
      measurable_seqProdProb (fun n ↦ measurable_const.sub
        (Real.continuous_exp.measurable.comp ((hσ_meas n).comp hZ_meas).neg)) h01
    have hint_rhs : IntegrableOn (fun ω ↦ seqProdProb (fun n ↦ 1 - Real.exp (-σ (Z ω) n)))
        (S ∩ Dm) P := (Integrable.of_bound hm_prod.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (seqProdProb_nonneg fun n ↦ (h01 n ω).1)]
            exact seqProdProb_le_one fun n ↦ (h01 n ω).1)).integrableOn
    rw [show ε₀ * P.real (S ∩ Dm) = ∫ _ω in S ∩ Dm, ε₀ ∂P by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrable_const ε₀).integrableOn hint_rhs hSM fun ω hω ↦ ?_
    refine seqProdProb_mono (fun n ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [mul_nonneg (Nat.cast_nonneg (n + 1)) hδ₁.le]))) fun n ↦ ?_
    have hsum_ge : ((n + 1 : ℕ) : ℝ) * δ₁ ≤ σ (Z ω) n :=
      (hω.2 (n + 1) (Nat.succ_pos n)).trans ((Finset.sum_le_sum fun j _ ↦ le_max_right 0 _).trans
        (le_add_of_nonneg_left (le_max_left 0 _)))
    linarith [Real.exp_le_exp.mpr (show -σ (Z ω) n ≤ -((n + 1 : ℕ) : ℝ) * δ₁ by linarith)]
  let Good : Set Ω := {ω | (∀ y, 0 ≤ θ ω y 0) ∧ (∀ j, 0 ≤ Δ ω (m + 1 + j) 0) ∧
    0 < siteFireTime (ξ ω) (θ ω) (Δ ω) (m + 1) 0 ∧
    ∃ r, fireReaches (ξ ω) (θ ω) (Δ ω) (m + 1) r}
  have hae_good : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.mpr fun y ↦ h.ae_theta_nonneg y 0,
      ae_all_iff.mpr fun j ↦ h.ae_delta_nonneg (m + 1 + j) 0,
      ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
      with ω hθω hΔω hburn
    obtain ⟨hex, _, hpos, _⟩ := hburn (m + 1); obtain ⟨r, _, hr⟩ := hex 0
    exact ⟨hθω, hΔω, hpos, r, hr⟩
  let E_fub : Set Ω := {ω | Z ω ∈ B ∧ ∀ n, X n ω ≤ σ (Z ω) n}
  have hE_ae : (E_fub ∩ Good : Set Ω) =ᵐ[P] E_fub :=
    hae_good.mono fun _ hω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  have hsub_AS : E_fub ∩ Good ⊆ A ∩ S := by
    rintro ω ⟨⟨hZB, hXle⟩, hθω, hΔω, hsft_pos, hex_hit⟩
    have hωS : ω ∈ S := ((Set.ext_iff.mp hpre_B ω).mp hZB).1
    refine ⟨recordMax_succ_eq_top_of_xi_le_sum_delta hθω hex_hit (hS_sub hωS).2 fun n ↦ ?_, hωS⟩
    have hle_n := hXle n; dsimp only [X, σ, Z, Z₀] at hle_n
    rw [max_eq_right hsft_pos.le] at hle_n
    exact hle_n.trans_eq (congrArg _ (Finset.sum_congr rfl fun j _ ↦ max_eq_right (hΔω j)))
  calc (ε₀ * δ₂) * P.real S
      ≤ ε₀ * (P.real Dm * P.real S) := mul_assoc ε₀ δ₂ (P.real S) ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hΔ_drift m) measureReal_nonneg) hε₀_pos.le
    _ = ε₀ * P.real (S ∩ Dm) := by rw [hSD_prob]
    _ ≤ P.real (E_fub ∩ Good) :=
        hlow_int.trans_eq (hfub.symm.trans (measureReal_congr hE_ae).symm)
    _ ≤ P.real (A ∩ S) := measureReal_mono hsub_AS

/-- Almost surely `recordMax k = ⊤` for some `k` under positive initial spreading delays. -/
theorem ae_exists_recordMax_eq_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, recordMax (ξ ω) (θ ω) (Δ ω) k = ⊤ := by
  have := h.isProbabilityMeasure
  obtain ⟨c₀, hc₀, hcond⟩ := exists_pos_le_condExp_recordMax_succ_eq_top h hΔ_ident hΔ_pos
  let ℱ := recordFiltration ξ θ Δ h.toIsForestFireProcess
  let s : ℕ → Set Ω := fun k ↦ {ω | recordMax (ξ ω) (θ ω) (Δ ω) k = ⊤}
  have hs : ∀ n, MeasurableSet[recordFiltration ξ θ Δ h.toIsForestFireProcess n] (s n) :=
    fun n ↦ by
      rw [show s n = {ω | recordMax (ξ ω) (θ ω) (Δ ω) n < ⊤}ᶜ by ext ω; simp [s, lt_top_iff_ne_top],
        recordFiltration_def]
      exact (measurableSet_lt_top_stoppedFiltration _ _ _ _ n).compl
  have hnsum_c₀ : ¬ Summable (fun _ : ℕ ↦ c₀) :=
    fun hs_c ↦ hc₀.ne' (tendsto_const_nhds_iff.mp hs_c.tendsto_atTop_zero)
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (ℱ := ℱ) (μ := P) hs,
    ae_all_iff.mpr hcond, ae_all_iff.mpr (condEventProb_nonneg_ae ℱ P s)] with ω hlimsup hω_cond _
  by_contra! hall_ne
  have hnsum_ω : ¬ Summable (fun k ↦ condEventProb ℱ P s k ω) := fun hsum ↦ hnsum_c₀ <|
    Summable.of_nonneg_of_le (fun _ ↦ hc₀.le)
      (fun k ↦ condEventProb_apply ℱ P s k ω ▸ hω_cond k (lt_top_iff_ne_top.mpr (hall_ne k))) hsum
  obtain ⟨k, hk⟩ := frequently_iff.mp
    (mem_limsup_iff_frequently_mem.mp (hlimsup.mpr hnsum_ω)) Filter.univ_mem
  exact hall_ne k hk.2

/-- Almost surely at least one origin fire propagates to every site (`∃ k, fireReach k = ⊤`). -/
theorem ae_exists_fireReach_eq_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, fireReach (ξ ω) (θ ω) (Δ ω) k = ⊤ :=
  (ae_exists_recordMax_eq_top h hΔ_ident hΔ_pos).mono fun _ ⟨k, hk⟩ ↦
    ⟨recordFireIdx _ _ _ k, recordMax_def _ _ _ k ▸ hk⟩

/-- Almost surely `firstInfFire < ⊤` under positive initial spreading delays. -/
theorem ae_firstInfFire_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) (θ ω) (Δ ω) < ⊤ :=
  (ae_exists_fireReach_eq_top h hΔ_ident hΔ_pos).mono fun _ ⟨k, hk⟩ ↦
    lt_top_iff_ne_top.mpr fun htop ↦ (firstInfFire_eq_top_iff _ _ _).mp htop k hk

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  have hc : P sᶜ = 0 := ae_iff.mp h
  have h1 : (1 : ℝ≥0∞) ≤ P s + P sᶜ := by
    simpa [Set.union_compl_self, measure_univ] using measure_union_le (μ := P) s sᶜ
  exact le_antisymm prob_le_one (by rwa [hc, add_zero] at h1)

/-- Probability-measure form of infinite fire existence: `P {ω | firstInfFire ω < ⊤} = 1`. -/
theorem measure_firstInfFire_lt_top_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    P {ω | firstInfFire (ξ ω) (θ ω) (Δ ω) < ⊤} = 1 :=
  have := h.isProbabilityMeasure
  prob_eq_one_of_ae (ae_firstInfFire_lt_top h hΔ_ident hΔ_pos)

/-- Real-valued probability form of infinite fire existence:
`P.real {ω | firstInfFire ω < ⊤} = 1`. -/
theorem measureReal_firstInfFire_lt_top_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ)
    (hΔ_ident : ∀ x, IdentDistrib (fun ω ↦ Δ ω x 0) (fun ω ↦ Δ ω 0 0) P P)
    (hΔ_pos : 0 < P {ω | 0 < Δ ω 0 0}) :
    P.real {ω | firstInfFire (ξ ω) (θ ω) (Δ ω) < ⊤} = 1 := by
  rw [measureReal_def, measure_firstInfFire_lt_top_eq_one h hΔ_ident hΔ_pos, ENNReal.toReal_one]

/-- Concrete intended-domain non-vacuity witness on `ForestFireSample` with independent unit-rate
exponential regrowth, burning-duration, and spreading-delay laws. -/
theorem ae_firstInfFire_lt_top_exp_sample :
    ∀ᵐ ω ∂(forestFireMeasure 1 (fun _ _ ↦ expMeasure 1) (fun _ _ ↦ expMeasure 1)),
      firstInfFire (sampleXi ω) (sampleTheta ω) (sampleDelta ω) < ⊤ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : ℕ → ℕ → Measure ℝ := fun _ _ ↦ expMeasure 1
  have hnn : ∀ x i, ∀ᵐ t ∂(μ x i), 0 ≤ t := fun _ _ ↦
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ ht ↦ ht.le
  let P := forestFireMeasure 1 μ μ
  have hff : IsIndepForestFire P sampleXi sampleTheta sampleDelta :=
    isIndepForestFire_forestFireMeasure μ μ hnn hnn
  have := hff.isProbabilityMeasure
  have hlaw : ∀ x, HasLaw (fun ω ↦ sampleDelta ω x 0) (expMeasure 1) P :=
    fun x ↦ hasLaw_sampleDelta_forestFireMeasure one_pos μ μ x 0
  have hident : ∀ x, IdentDistrib (fun ω ↦ sampleDelta ω x 0) (fun ω ↦ sampleDelta ω 0 0) P P :=
    fun x ↦ ⟨(hlaw x).aemeasurable, (hlaw 0).aemeasurable,
      (hlaw x).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hpos : 0 < P {ω | 0 < sampleDelta ω 0 0} :=
    (prob_eq_one_of_ae (s := {ω | 0 < sampleDelta ω 0 0})
      (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw 0))).symm ▸ one_pos
  exact ae_firstInfFire_lt_top hff hident hpos

end Papers.arxiv_2411_13419
