module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07454.CompactTranslates
public import Papers.arxiv_2408_07454.ParamMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quasi-Random Countable Structures and Continuous Radon–Nikodym Cocycles

Formalizes the finite-absorption construction, full characterization of quasi-randomness, and
continuous Radon–Nikodym cocycles of Conley–Jahel–Panagiotopoulos (`arXiv:2408.07454`, *J. Symb.
Logic*, DOI `10.1017/jsl.2025.10133`) under standard Lean axioms:

1. **Core isomorphism ratio (`coreIsoRatio`)**: positive multiplicative 1-cocycle on
   `Equiv.Perm ℕ × StructureSpace L ℕ` from geometric weights on `algebraicCore L M`,
   continuous in the permutation coordinate everywhere.
2. **Relational pushforward (`relQuasiMeasure`)**: pushforward of `paramOrbitMeasure` along
   `reassembleOnOrbit M b`, preserving probability, quasi-invariance, `M.isoClass` mass `1`, and
   the Radon–Nikodym formula via `coreIsoRatio` without requiring injectivity.
3. **Graph-expansion reduction (`toGraphSpace`)**: invariance of `tupleAutAcl`, `algebraicCore`,
   `IsHighlyAlgebraic`, and `coreIsoRatio`, plus `comap` transfer to `StructureSpace L ℕ`.
4. **Main theorems**: joint Borel measurability of `coreIsoRatio`, `quasiMeasure`, finite
   absorption sufficiency, full characterization across `ℕ`, arbitrary countably infinite
   structures, and arbitrary countable discrete carriers, and continuous RN cocycles.

## Main declarations

- `Papers.arxiv_2408_07454.coreIsoRatio`,
  `Papers.arxiv_2408_07454.continuous_coreIsoRatio_left`,
  `Papers.arxiv_2408_07454.continuous_log_coreIsoRatio_left`: continuous positive multiplicative
  and additive Radon–Nikodym cocycle ratios.
- `Papers.arxiv_2408_07454.relQuasiMeasure`, `Papers.arxiv_2408_07454.quasiMeasure`,
  `Papers.arxiv_2408_07454.not_isHighlyAlgebraic_implies_isQuasiRandom_of_finite_absorption`:
  explicit quasi-invariant measure under finite absorption.
- `Papers.arxiv_2408_07454.isQuasiRandom_iff_not_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.isCountablyQuasiRandom_iff_not_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.isQuasiRandom_carrier_iff_not_isHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.exists_quasiRandom_measure_continuous_cocycle`: full equivalence
  characterizing quasi-random structures and continuous Radon–Nikodym cocycles.

## Source correspondence (`main.tex`, `arXiv:2408.07454`)

- `Theorem \label{T:main2N}` (`main.tex:400-518`):
  `relQuasiMeasure`, `quasiMeasure`,
  `not_isHighlyAlgebraic_implies_isQuasiRandom_of_finite_absorption`
- `Theorem \label{T:main}` (`main.tex:101-103`):
  `isQuasiRandom_of_not_isHighlyAlgebraic`, `isQuasiRandom_iff_not_isHighlyAlgebraic`,
  `isCountablyQuasiRandom_iff_not_isHighlyAlgebraic`,
  `isQuasiRandom_carrier_iff_not_isHighlyAlgebraic`
- `Theorem \label{T:main2}` (`main.tex:113-115`):
  `coreIsoRatio`, `continuous_coreIsoRatio_left`, `continuous_log_coreIsoRatio_left`,
  `isRNCocycle_quasiMeasure`, `isLogRNCocycle_quasiMeasure`,
  `exists_quasiRandom_measure_continuous_cocycle`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

universe u v w

/-! ### 1. Core Isomorphism Ratio Cocycle -/

section CoreIsoRatio

variable (L : Language.{u, v}) (M : StructureSpace L ℕ)

/-- Multiplicative Radon–Nikodym cocycle evaluated on the finite algebraic core of structures
in `M.isoClass` (taking value `1` elsewhere). -/
noncomputable def coreIsoRatio (g : Equiv.Perm ℕ) (X : StructureSpace L ℕ) : ℝ := by
  classical
  exact if hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite then
    ∏ x ∈ hX.2.toFinset, ((geomNNWeight (g x) : ℝ) / (geomNNWeight x : ℝ))
  else 1

/-- Unfolding identity for `coreIsoRatio`. -/
theorem coreIsoRatio_def :
    coreIsoRatio L M = fun g X ↦ by
      classical exact if hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite then
        ∏ x ∈ hX.2.toFinset, ((geomNNWeight (g x) : ℝ) / (geomNNWeight x : ℝ)) else 1 := by
  rfl

/-- Evaluation of `coreIsoRatio` on a structure in `M.isoClass` with finite algebraic core. -/
theorem coreIsoRatio_of_mem {g : Equiv.Perm ℕ} {X : StructureSpace L ℕ}
    (hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite) :
    coreIsoRatio L M g X =
      ∏ x ∈ hX.2.toFinset, ((geomNNWeight (g x) : ℝ) / (geomNNWeight x : ℝ)) := by
  classical rw [coreIsoRatio_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `coreIsoRatio` outside `M.isoClass` or when the algebraic core is infinite. -/
theorem coreIsoRatio_of_notMem {g : Equiv.Perm ℕ} {X : StructureSpace L ℕ}
    (hX : ¬ (X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite)) :
    coreIsoRatio L M g X = 1 := by
  classical rw [coreIsoRatio_def]; dsimp only; split_ifs; rfl

/-- When `X ∈ M.isoClass` has `@algebraicCore L ℕ X.toStructure = S`, `coreIsoRatio L M g X` is
the product over `S`. -/
theorem coreIsoRatio_eq_prod_of_eq {g : Equiv.Perm ℕ} {X : StructureSpace L ℕ}
    (hiso : X ∈ M.isoClass) {S : Finset ℕ}
    (hS : @algebraicCore L ℕ X.toStructure = (S : Set ℕ)) :
    coreIsoRatio L M g X = ∏ x ∈ S, ((geomNNWeight (g x) : ℝ) / (geomNNWeight x : ℝ)) := by
  rw [coreIsoRatio_of_mem L M ⟨hiso, hS ▸ S.finite_toSet⟩]; congr 1; ext x; simp [hS]

/-- Normalization at the identity permutation: `coreIsoRatio L M 1 X = 1`. -/
@[simp] theorem coreIsoRatio_one (X : StructureSpace L ℕ) : coreIsoRatio L M 1 X = 1 := by
  classical by_cases hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite
  · rw [coreIsoRatio_of_mem L M hX]
    exact Finset.prod_eq_one fun x _ ↦ div_self (NNReal.coe_pos.mpr (geomNNWeight_pos x)).ne'
  · exact coreIsoRatio_of_notMem L M hX

/-- Strict positivity everywhere: `0 < coreIsoRatio L M g X`. -/
theorem coreIsoRatio_pos (g : Equiv.Perm ℕ) (X : StructureSpace L ℕ) :
    0 < coreIsoRatio L M g X := by
  classical by_cases hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite
  · rw [coreIsoRatio_of_mem L M hX]
    exact Finset.prod_pos fun x _ ↦ div_pos
      (NNReal.coe_pos.mpr (geomNNWeight_pos (g x))) (NNReal.coe_pos.mpr (geomNNWeight_pos x))
  · rw [coreIsoRatio_of_notMem L M hX]; exact one_pos

private lemma finite_algebraicCore_smul_iff (h : Equiv.Perm ℕ) (X : StructureSpace L ℕ) :
    (@algebraicCore L ℕ (h • X).toStructure).Finite ↔
      (@algebraicCore L ℕ X.toStructure).Finite := by
  rw [algebraicCore_smul]; exact Set.finite_image_iff h.injective.injOn

/-- Strict multiplicative 1-cocycle law everywhere on `Equiv.Perm ℕ × StructureSpace L ℕ`. -/
theorem coreIsoRatio_mul (g h : Equiv.Perm ℕ) (X : StructureSpace L ℕ) :
    coreIsoRatio L M (g * h) X = coreIsoRatio L M g (h • X) * coreIsoRatio L M h X := by
  classical by_cases hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite
  · have hhX : h • X ∈ M.isoClass ∧ (@algebraicCore L ℕ (h • X).toStructure).Finite :=
      ⟨(StructureSpace.smul_mem_isoClass_iff h).mpr hX.1,
        (finite_algebraicCore_smul_iff L h X).mpr hX.2⟩
    rw [coreIsoRatio_of_mem L M hX, coreIsoRatio_of_mem L M hhX, coreIsoRatio_of_mem L M hX]
    have himg : hhX.2.toFinset = hX.2.toFinset.image (h : ℕ → ℕ) := by
      ext y; simp only [Set.Finite.mem_toFinset, Finset.mem_image]
      rw [algebraicCore_smul, Set.mem_smul_set_iff_inv_smul_mem]
      exact ⟨fun hy ↦ ⟨h⁻¹ • y, hy, smul_inv_smul h y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa using hx⟩
    rw [himg, Finset.prod_image (fun _ _ _ _ hxy ↦ h.injective hxy), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Equiv.Perm.mul_apply,
      div_mul_div_cancel₀ (NNReal.coe_pos.mpr (geomNNWeight_pos (h x))).ne']
  · have hnot : ¬ (h • X ∈ M.isoClass ∧ (@algebraicCore L ℕ (h • X).toStructure).Finite) :=
      fun hhX ↦ hX ⟨(StructureSpace.smul_mem_isoClass_iff h).mp hhX.1,
        (finite_algebraicCore_smul_iff L h X).mp hhX.2⟩
    rw [coreIsoRatio_of_notMem L M hX, coreIsoRatio_of_notMem L M hnot,
      coreIsoRatio_of_notMem L M hX, mul_one]

/-- Continuity of `g ↦ coreIsoRatio L M g X` on `Equiv.Perm ℕ` for every `X`. -/
theorem continuous_coreIsoRatio_left (X : StructureSpace L ℕ) :
    Continuous (fun g : Equiv.Perm ℕ ↦ coreIsoRatio L M g X) := by
  classical by_cases hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite
  · rw [show (fun g : Equiv.Perm ℕ ↦ coreIsoRatio L M g X) =
        fun g ↦ ∏ x ∈ hX.2.toFinset, ((geomNNWeight (g x) : ℝ) / (geomNNWeight x : ℝ)) from
      funext fun g ↦ coreIsoRatio_of_mem L M hX]
    exact continuous_finsetProd _ fun x _ ↦
      ((continuous_of_discreteTopology (f := fun n : ℕ ↦ (geomNNWeight n : ℝ))).comp
        (Equiv.Perm.continuous_apply x)).div_const _
  · rw [show (fun g : Equiv.Perm ℕ ↦ coreIsoRatio L M g X) = fun _ ↦ 1 from
      funext fun g ↦ coreIsoRatio_of_notMem L M hX]
    exact continuous_const

/-- Continuity of `g ↦ Real.log (coreIsoRatio L M g X)` on `Equiv.Perm ℕ` for every `X`. -/
theorem continuous_log_coreIsoRatio_left (X : StructureSpace L ℕ) :
    Continuous (fun g : Equiv.Perm ℕ ↦ Real.log (coreIsoRatio L M g X)) :=
  (continuous_coreIsoRatio_left L M X).log fun g ↦ (coreIsoRatio_pos L M g X).ne'

end CoreIsoRatio

/-! ### 2. Relational Pushforward Measure and Radon–Nikodym Formula -/

section RelationalPushforward

/-- Pushing forward a quasi-invariant measure along a measurable equivariant map preserves
`IsSMulQuasiInvariant`. -/
theorem isSMulQuasiInvariant_map {G α β : Type*} [SMul G α] [SMul G β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableConstSMul G β] {f : α → β} (hf : Measurable f)
    (hf_smul : ∀ (g : G) (x : α), f (g • x) = g • f x) (μ : Measure α)
    [IsSMulQuasiInvariant G α μ] : IsSMulQuasiInvariant G β (μ.map f) where
  measure_preimage_smul_of_null g s hs hμs := by
    rw [Measure.map_apply hf hs] at hμs
    have hpre : f ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (f ⁻¹' s) := by
      ext x; simp only [Set.mem_preimage, hf_smul]
    rw [Measure.map_apply hf ((measurable_const_smul g) hs), hpre]
    exact IsSMulQuasiInvariant.measure_preimage_smul_of_null g (hs.preimage hf) hμs

private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {φ : α → β} (hφ : Measurable φ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ φ)).map φ = (μ.map φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hs.preimage hφ), withDensity_apply _ hs,
    setLIntegral_map hs hf hφ]; rfl

private lemma ofReal_coreIsoRatio_reassembleOnOrbit {L : Language.{u, v}} [L.IsRelational]
    {M : StructureSpace L ℕ} {ℓ : ℕ} {b : Fin ℓ → ℕ} (hb_inj : Function.Injective b)
    (hb_core : Set.range b = @algebraicCore L ℕ M.toStructure) (g : Equiv.Perm ℕ)
    (y : paramOrbit M b) :
    ENNReal.ofReal (coreIsoRatio L M g (reassembleOnOrbit M b y)) = bundleRatio g y.1 := by
  have hy_inj := injective_tuple_of_mem_paramOrbit hb_inj y
  have hy_iso : reassembleOnOrbit M b y ∈ M.isoClass :=
    (range_reassembleOnOrbit_eq_isoClass M b) ▸ ⟨y, rfl⟩
  have hy_core : @algebraicCore L ℕ (reassembleOnOrbit M b y).toStructure =
      ((Finset.univ.image y.1.1 : Finset ℕ) : Set ℕ) := by
    rw [← range_tuple_eq_algebraicCore_reassembleOnOrbit hb_core y]; ext x; simp
  rw [coreIsoRatio_eq_prod_of_eq L M hy_iso hy_core,
    Finset.prod_image (fun _ _ _ _ hij ↦ hy_inj hij),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦
      div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)), bundleRatio_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← NNReal.coe_div, ENNReal.ofReal_coe_nnreal, ENNReal.coe_div (geomNNWeight_ne_zero _)]

/-- Pushforward of `paramOrbitMeasure` along `reassembleOnOrbit M b` in a relational language. -/
noncomputable def relQuasiMeasure {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b) (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    Measure (StructureSpace L ℕ) :=
  (paramOrbitMeasure M b hb_inj hb_acl).map (reassembleOnOrbit M b)

/-- Unfolding identity for `relQuasiMeasure`. -/
theorem relQuasiMeasure_def {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b) (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    relQuasiMeasure M b hb_inj hb_acl =
      (paramOrbitMeasure M b hb_inj hb_acl).map (reassembleOnOrbit M b) := by rfl

/-- `relQuasiMeasure` is a Borel probability measure on `StructureSpace L ℕ`. -/
instance isProbabilityMeasure_relQuasiMeasure {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b) (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    IsProbabilityMeasure (relQuasiMeasure M b hb_inj hb_acl) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_reassembleOnOrbit M b).aemeasurable).mpr
    inferInstance

/-- `relQuasiMeasure` is `Equiv.Perm ℕ`-quasi-invariant on `StructureSpace L ℕ`. -/
instance isSMulQuasiInvariant_relQuasiMeasure {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b) (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    IsSMulQuasiInvariant (Equiv.Perm ℕ) (StructureSpace L ℕ)
      (relQuasiMeasure M b hb_inj hb_acl) :=
  isSMulQuasiInvariant_map (measurable_reassembleOnOrbit M b)
    (reassembleOnOrbit_smul M b) (paramOrbitMeasure M b hb_inj hb_acl)

/-- `relQuasiMeasure` assigns full measure `1` to `M.isoClass`. -/
theorem relQuasiMeasure_isoClass {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b) (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    relQuasiMeasure M b hb_inj hb_acl M.isoClass = 1 := by
  rw [relQuasiMeasure_def, Measure.map_apply (measurable_reassembleOnOrbit M b)
    (StructureSpace.measurableSet_isoClass M)]
  have hpre : reassembleOnOrbit M b ⁻¹' M.isoClass = Set.univ := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rw [← range_reassembleOnOrbit_eq_isoClass M b]; exact ⟨y, rfl⟩
  rw [hpre, measure_univ]

/-- Radon–Nikodym pushforward identity for `relQuasiMeasure` when `Set.range b` is the minimal
algebraic core of `M`. -/
theorem map_inv_smul_relQuasiMeasure {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b) (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (hb_core : Set.range b = @algebraicCore L ℕ M.toStructure)
    (g : Equiv.Perm ℕ) (hg_meas : Measurable (coreIsoRatio L M g)) :
    (relQuasiMeasure M b hb_inj hb_acl).map (g⁻¹ • ·) =
      (relQuasiMeasure M b hb_inj hb_acl).withDensity
        (fun X ↦ ENNReal.ofReal (coreIsoRatio L M g X)) := by
  let orbMeas := paramOrbitMeasure M b hb_inj hb_acl; let β := reassembleOnOrbit M b
  have hβ : Measurable β := measurable_reassembleOnOrbit M b
  calc (relQuasiMeasure M b hb_inj hb_acl).map (g⁻¹ • ·)
      = orbMeas.map ((g⁻¹ • ·) ∘ β) := Measure.map_map (measurable_const_smul g⁻¹) hβ
    _ = orbMeas.map (β ∘ (g⁻¹ • ·)) := by
        congr 1; funext y; exact (reassembleOnOrbit_smul M b g⁻¹ y).symm
    _ = (orbMeas.map (g⁻¹ • ·)).map β := (Measure.map_map hβ (measurable_const_smul g⁻¹)).symm
    _ = (orbMeas.withDensity (fun y ↦ ENNReal.ofReal (coreIsoRatio L M g (β y)))).map β := by
        rw [map_inv_smul_paramOrbitMeasure M b hb_inj hb_acl g]; congr 1
        exact withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦
          (ofReal_coreIsoRatio_reassembleOnOrbit hb_inj hb_core g y).symm)
    _ = (orbMeas.map β).withDensity (fun X ↦ ENNReal.ofReal (coreIsoRatio L M g X)) :=
        map_withDensity_comp hβ hg_meas.ennreal_ofReal

end RelationalPushforward

/-! ### 3. Graph-Expansion Reduction and Pullback Along `toGraphSpace` -/

section GraphReduction

private lemma countable_graphLanguage_relations (L : Language.{u, v})
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)] (n : ℕ) :
    Countable (L.graphLanguage.Relations n) :=
  Function.Injective.countable
    (f := fun R : L.graphLanguage.Relations n ↦ (⟨n, R⟩ : Σ k, L.graphLanguage.Relations k))
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2

private lemma aut_eq_graphExpansion {L : Language.{u, v}} {V : Type w} [L.Structure V]
    (σ : Equiv.Perm V) :
    (∃ g : V ≃[L] V, g.toEquiv = σ) ↔
      (∃ g' : @Language.Equiv L.graphLanguage V V (graphExpansion L V) (graphExpansion L V),
        @Language.Equiv.toEquiv L.graphLanguage V V
          (graphExpansion L V) (graphExpansion L V) g' = σ) := by
  let _ := graphExpansion L V
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨@Language.Equiv.mk L.graphLanguage V V (graphExpansion L V)
      (graphExpansion L V) g.toEquiv (fun f _ ↦ PEmpty.elim f) (fun {k} R x ↦ ?_), hg⟩,
    fun ⟨g', hg'⟩ ↦ ⟨@Language.Equiv.mk L V V _ _ g'.toEquiv
      (fun {k} f x ↦ ?_) (fun {k} R x ↦ ?_), hg'⟩⟩
  · cases R with
    | base R => simp_rw [graphExpansion_relMap_base]; exact g.map_rel R x
    | graph f =>
      simp_rw [graphExpansion_relMap_graph]
      have hinit : Fin.init (g.toFun ∘ x) = g ∘ Fin.init x := rfl
      rw [hinit, ← g.map_fun]; exact g.injective.eq_iff
  · have h :=
      (g'.map_rel (GraphRelation.graph f) (Fin.snoc x (Structure.funMap f x))).mpr (by simp)
    simp only [graphExpansion_relMap_graph, Fin.init_def, Function.comp_apply,
      Fin.snoc_castSucc, Fin.snoc_last] at h
    exact h.symm
  · have h := g'.map_rel (GraphRelation.base R) x
    rwa [graphExpansion_relMap_base, graphExpansion_relMap_base] at h

/-- Tuple automorphism algebraic closure is invariant under `StructureSpace.toGraphSpace`. -/
@[simp] theorem tupleAutAcl_toGraphSpace {L : Language.{u, v}} {V : Type w}
    (X : StructureSpace L V) {n : ℕ} (a : Fin n → V) :
    @tupleAutAcl L.graphLanguage V X.toGraphSpace.toStructure n a =
      @tupleAutAcl L V X.toStructure n a := by
  let _ := X.toStructure; rw [StructureSpace.toStructure_toGraphSpace]
  exact @tupleAutAcl_eq_of_aut_eq L.graphLanguage L V (graphExpansion L V) X.toStructure
    (fun σ ↦ (aut_eq_graphExpansion σ).symm) n a

/-- The minimal algebraic core is invariant under `StructureSpace.toGraphSpace`. -/
@[simp] theorem algebraicCore_toGraphSpace {L : Language.{u, v}} {V : Type w}
    (X : StructureSpace L V) :
    @algebraicCore L.graphLanguage V X.toGraphSpace.toStructure =
      @algebraicCore L V X.toStructure := by
  simp only [algebraicCore_def, tupleAutAcl_toGraphSpace]

/-- `IsHighlyAlgebraic` is preserved and reflected by `StructureSpace.toGraphSpace`. -/
theorem isHighlyAlgebraic_toGraphSpace_iff {L : Language.{u, v}} {V : Type w}
    (X : StructureSpace L V) :
    @IsHighlyAlgebraic L.graphLanguage V X.toGraphSpace.toStructure ↔
      @IsHighlyAlgebraic L V X.toStructure := by
  simp only [isHighlyAlgebraic_def, tupleAutAcl_toGraphSpace]

/-- `coreIsoRatio` is invariant under passing to `StructureSpace.toGraphSpace`. -/
@[simp] theorem coreIsoRatio_toGraphSpace {L : Language.{u, v}}
    (M : StructureSpace L ℕ) (g : Equiv.Perm ℕ) (X : StructureSpace L ℕ) :
    coreIsoRatio L.graphLanguage M.toGraphSpace g X.toGraphSpace = coreIsoRatio L M g X := by
  classical
  have hiff : (X.toGraphSpace ∈ M.toGraphSpace.isoClass ∧
        (@algebraicCore L.graphLanguage ℕ X.toGraphSpace.toStructure).Finite) ↔
      (X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite) := by
    rw [← Set.mem_preimage, StructureSpace.preimage_toGraphSpace_isoClass,
      algebraicCore_toGraphSpace]
  by_cases hX : X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite
  · rw [coreIsoRatio_of_mem L.graphLanguage M.toGraphSpace (hiff.mpr hX),
      coreIsoRatio_of_mem L M hX]
    congr 1; ext x; simp [algebraicCore_toGraphSpace]
  · rw [coreIsoRatio_of_notMem L.graphLanguage M.toGraphSpace (fun h ↦ hX (hiff.mp h)),
      coreIsoRatio_of_notMem L M hX]

private lemma comap_toGraphSpace_isoClass {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] (M : StructureSpace L ℕ)
    {μgr : Measure (StructureSpace L.graphLanguage ℕ)}
    (hfull : μgr M.toGraphSpace.isoClass = 1) :
    (μgr.comap StructureSpace.toGraphSpace) M.isoClass = 1 := by
  rw [(StructureSpace.measurableEmbedding_toGraphSpace (L := L) (V := ℕ)).comap_apply,
    show StructureSpace.toGraphSpace '' M.isoClass = M.toGraphSpace.isoClass from by
      rw [← StructureSpace.preimage_toGraphSpace_isoClass M, Set.image_preimage_eq_iff]
      exact StructureSpace.isoClass_toGraphSpace_subset_range M, hfull]

private lemma isProbabilityMeasure_comap_toGraphSpace {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] (M : StructureSpace L ℕ)
    {μgr : Measure (StructureSpace L.graphLanguage ℕ)} [IsProbabilityMeasure μgr]
    (hfull : μgr M.toGraphSpace.isoClass = 1) :
    IsProbabilityMeasure (μgr.comap StructureSpace.toGraphSpace) := by
  refine ⟨?_⟩
  rw [(StructureSpace.measurableEmbedding_toGraphSpace (L := L) (V := ℕ)).comap_apply,
    Set.image_univ]
  exact le_antisymm prob_le_one
    (hfull ▸ measure_mono (StructureSpace.isoClass_toGraphSpace_subset_range M))

private lemma isSMulQuasiInvariant_comap_toGraphSpace {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] {μgr : Measure (StructureSpace L.graphLanguage ℕ)}
    [IsSMulQuasiInvariant (Equiv.Perm ℕ) (StructureSpace L.graphLanguage ℕ) μgr] :
    IsSMulQuasiInvariant (Equiv.Perm ℕ) (StructureSpace L ℕ)
      (μgr.comap StructureSpace.toGraphSpace) where
  measure_preimage_smul_of_null g s hs hμs := by
    have hemb := StructureSpace.measurableEmbedding_toGraphSpace (L := L) (V := ℕ)
    rw [hemb.comap_apply] at hμs ⊢
    have himg : StructureSpace.toGraphSpace '' ((g • ·) ⁻¹' s) =
        (g • ·) ⁻¹' (StructureSpace.toGraphSpace '' s) := by
      ext T; refine ⟨fun ⟨X, hX, hXT⟩ ↦ ⟨g • X, hX, hXT ▸ StructureSpace.toGraphSpace_smul g X⟩,
        fun ⟨X, hX, hTX⟩ ↦ ⟨g⁻¹ • X, by simpa [Set.mem_preimage] using hX, ?_⟩⟩
      rw [StructureSpace.toGraphSpace_smul, hTX]; change g⁻¹ • g • T = T; rw [inv_smul_smul]
    exact himg ▸ IsSMulQuasiInvariant.measure_preimage_smul_of_null g
      (hemb.measurableSet_image.mpr hs) hμs

private lemma map_inv_smul_comap_toGraphSpace {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] (M : StructureSpace L ℕ)
    {μgr : Measure (StructureSpace L.graphLanguage ℕ)} [IsProbabilityMeasure μgr]
    (hfull : μgr M.toGraphSpace.isoClass = 1)
    {fgr : StructureSpace L.graphLanguage ℕ → ℝ≥0∞} (hfgr : Measurable fgr)
    {g : Equiv.Perm ℕ} (hmap : μgr.map (g⁻¹ • ·) = μgr.withDensity fgr) :
    (μgr.comap StructureSpace.toGraphSpace).map (g⁻¹ • ·) =
      (μgr.comap StructureSpace.toGraphSpace).withDensity (fun X ↦ fgr X.toGraphSpace) := by
  have hemb := StructureSpace.measurableEmbedding_toGraphSpace (L := L) (V := ℕ)
  let μ := μgr.comap StructureSpace.toGraphSpace
  have hrange : μgr (Set.range (StructureSpace.toGraphSpace (L := L) (V := ℕ))) = 1 :=
    le_antisymm prob_le_one
      (hfull ▸ measure_mono (StructureSpace.isoClass_toGraphSpace_subset_range M))
  have hae : ∀ᵐ T ∂μgr, T ∈ Set.range (StructureSpace.toGraphSpace (L := L) (V := ℕ)) := by
    rw [ae_iff]; change μgr (Set.range StructureSpace.toGraphSpace)ᶜ = 0
    rw [measure_compl hemb.measurableSet_range (measure_ne_top _ _), hrange,
      measure_univ, tsub_self]
  have hmap_gr : μ.map StructureSpace.toGraphSpace = μgr := by
    rw [hemb.map_comap]; exact Measure.restrict_eq_self_of_ae_mem hae
  have himg_eq : (μ.map (g⁻¹ • ·)).map StructureSpace.toGraphSpace =
      (μ.withDensity (fun X ↦ fgr X.toGraphSpace)).map StructureSpace.toGraphSpace := calc
    (μ.map (g⁻¹ • ·)).map StructureSpace.toGraphSpace
      = μ.map (StructureSpace.toGraphSpace ∘ (g⁻¹ • ·)) :=
          Measure.map_map hemb.measurable (measurable_const_smul g⁻¹)
    _ = μ.map ((g⁻¹ • ·) ∘ StructureSpace.toGraphSpace) := by
          congr 1; funext X; exact StructureSpace.toGraphSpace_smul g⁻¹ X
    _ = (μ.map StructureSpace.toGraphSpace).map (g⁻¹ • ·) :=
          (Measure.map_map (measurable_const_smul g⁻¹) hemb.measurable).symm
    _ = (μ.withDensity (fun X ↦ fgr X.toGraphSpace)).map StructureSpace.toGraphSpace := by
          rw [hmap_gr, hmap, ← hmap_gr]; exact (map_withDensity_comp hemb.measurable hfgr).symm
  ext s hs
  simpa only [Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr hs),
    Set.preimage_image_eq s StructureSpace.toGraphSpace_injective] using
      congrArg (fun ν : Measure (StructureSpace L.graphLanguage ℕ) ↦
        ν (StructureSpace.toGraphSpace '' s)) himg_eq

end GraphReduction

/-! ### 4. Borel Measurability of `coreIsoRatio` -/

section CoreIsoRatioMeasurability

private lemma spliceTuple_comp_of_fix {ℓ n k : ℕ} {c : Fin ℓ → ℕ} {m : Equiv.Perm ℕ}
    (hm : (m : ℕ → ℕ) ∘ c = c) {σ : Equiv.Perm (ComplCarrier c)}
    (hσ : ∀ x : ComplCarrier c, (σ x).1 = m x.1)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) :
    m.symm ∘ spliceTuple c f hk a = spliceTuple c f hk (σ.symm ∘ a) := by
  funext i; rcases hfi : f i with _ | v
  · let j := Fin.cast hk ((freeEnum f).symm ⟨i, mem_freePositions_iff.mpr hfi⟩)
    have hi : (freeEnum f (Fin.cast hk.symm j)).1 = i := by simp [j]
    rw [Function.comp_apply,
      show spliceTuple c f hk a i = (a j).1 from by
        simpa [hi] using spliceTuple_apply_freeEnum c f hk a j,
      show spliceTuple c f hk (σ.symm ∘ a) i = (σ.symm (a j)).1 from by
        simpa [hi] using spliceTuple_apply_freeEnum c f hk (σ.symm ∘ a) j]
    exact m.symm_apply_eq.mpr
      ((congrArg Subtype.val (σ.apply_symm_apply (a j))).symm.trans (hσ (σ.symm (a j))))
  · rw [Function.comp_apply, spliceTuple_apply_some c f hk a hfi,
      spliceTuple_apply_some c f hk _ hfi]
    rcases v.2 with ⟨j, hj⟩; exact m.symm_apply_eq.mpr (hj ▸ (congr_fun hm j).symm)

private def restrictComplTuple {ℓ : ℕ} (c : Fin ℓ → ℕ) (m : Equiv.Perm ℕ)
    (hm : (m : ℕ → ℕ) ∘ c = c) : Equiv.Perm (ComplCarrier c) where
  toFun x := ⟨m x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i, m.injective ((congr_fun hm i).trans hi)⟩⟩
  invFun x := ⟨m.symm x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i,
    ((congr_fun hm i).symm.trans (congrArg m hi)).trans (m.apply_symm_apply x.1)⟩⟩
  left_inv x := Subtype.ext (m.symm_apply_apply x.1)
  right_inv x := Subtype.ext (m.apply_symm_apply x.1)

private noncomputable def extPermTuple {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (σ : Equiv.Perm (ComplCarrier c)) : Equiv.Perm ℕ := by
  classical exact
    { toFun := fun x ↦ if hx : x ∈ Set.range c then x else (σ ⟨x, hx⟩).1
      invFun := fun x ↦ if hx : x ∈ Set.range c then x else (σ.symm ⟨x, hx⟩).1
      left_inv := fun x ↦ if hx : x ∈ Set.range c then by simp [hx] else by simp [hx, (σ _).2]
      right_inv := fun x ↦
        if hx : x ∈ Set.range c then by simp [hx] else by simp [hx, (σ.symm _).2] }

private lemma paramStructure_isoClass_iff_of_perm {L : Language.{u, v}} [L.IsRelational]
    {M : StructureSpace L ℕ} {ℓ : ℕ} {b c : Fin ℓ → ℕ} {g : Equiv.Perm ℕ}
    (hg : (g : ℕ → ℕ) ∘ b = c) (hbc : Set.range b = @algebraicCore L ℕ M.toStructure)
    (X : StructureSpace L ℕ) :
    paramStructure X c ∈ (paramStructure (g • M) c).isoClass ↔
      (X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = Set.range c) ∧
        ∃ k : Equiv.Perm ℕ, k • M = X ∧ (k : ℕ → ℕ) ∘ b = c := by
  constructor
  · intro hmem
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp (StructureSpace.isoClass_eq_orbit _ ▸ hmem)
    let m : Equiv.Perm ℕ := extPermTuple c σ
    have hm_c : (m : ℕ → ℕ) ∘ c = c := by
      classical ext i; change (if hx : c i ∈ Set.range c then c i else _) = c i
      have hi : c i ∈ Set.range c := ⟨i, rfl⟩; simp only [hi, ↓reduceDIte]
    have hm_σ : ∀ x : ComplCarrier c, (σ x).1 = m x.1 := fun x ↦ by
      classical change (σ x).1 = if hx : x.1 ∈ Set.range c then x.1 else (σ ⟨x.1, hx⟩).1
      simp only [x.2, ↓reduceDIte]
    have hm_S₀ : paramStructure (m • (g • M)) c = σ • paramStructure (g • M) c := by
      ext k' s a
      · rcases s with ⟨n, R, f, hk'⟩
        change (paramStructure (m • (g • M)) c).relEval (mkParamRel R f hk') a =
          (σ • paramStructure (g • M) c).relEval (mkParamRel R f hk') a
        rw [StructureSpace.relEval_smul, relEval_paramStructure, relEval_paramStructure,
          StructureSpace.relEval_smul, spliceTuple_comp_of_fix hm_c hm_σ]
      · exact PEmpty.elim s
    have hm_X : (m * g) • M = X := by
      have h := congrArg (fun S' ↦ reassemble L ⟨c, S'⟩) (hm_S₀.trans hσ)
      rwa [reassemble_paramStructure, reassemble_paramStructure, ← mul_smul] at h
    have hmg_c : ((m * g : Equiv.Perm ℕ) : ℕ → ℕ) ∘ b = c := by
      ext i; change m (g (b i)) = c i
      rw [show g (b i) = c i from congr_fun hg i]; exact congr_fun hm_c i
    have hcore : @algebraicCore L ℕ X.toStructure = Set.range c := by
      rw [← hm_X, algebraicCore_smul, ← hbc, ← hmg_c, Set.range_comp]; rfl
    exact ⟨⟨StructureSpace.isoClass_eq_orbit M ▸ MulAction.mem_orbit_iff.mpr ⟨m * g, hm_X⟩,
      hcore⟩, m * g, hm_X, hmg_c⟩
  · rintro ⟨-, k, hkm, hkc⟩
    let m : Equiv.Perm ℕ := k * g⁻¹
    have hm_c : (m : ℕ → ℕ) ∘ c = c := by
      ext i; change k (g⁻¹ (c i)) = c i
      rw [show g⁻¹ (c i) = b i from by rw [← hg]; exact g.symm_apply_apply (b i)]
      exact congr_fun hkc i
    have hm_X : m • (g • M) = X := by rw [← mul_smul]; simpa [m] using hkm
    let σ : Equiv.Perm (ComplCarrier c) := restrictComplTuple c m hm_c
    refine StructureSpace.isoClass_eq_orbit _ ▸ MulAction.mem_orbit_iff.mpr ⟨σ, ?_⟩
    ext k' s a
    · rcases s with ⟨n, R, f, hk'⟩
      change (σ • paramStructure (g • M) c).relEval (mkParamRel R f hk') a =
        (paramStructure X c).relEval (mkParamRel R f hk') a
      rw [StructureSpace.relEval_smul, relEval_paramStructure, relEval_paramStructure, ← hm_X]
      conv_rhs => rw [StructureSpace.relEval_smul]
      rw [spliceTuple_comp_of_fix hm_c (σ := σ) (fun _ ↦ rfl)]
    · exact PEmpty.elim s

private lemma measurableSet_isoClass_inter_algebraicCore_eq_of_isRelational
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (S : Finset ℕ) :
    MeasurableSet {X : StructureSpace L ℕ |
      X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)} := by
  classical let _ : L.Structure ℕ := M.toStructure
  by_cases hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure
  · have hfin : (@algebraicCore L ℕ M.toStructure).Finite :=
      not_isHighlyAlgebraic_iff_finite_algebraicCore.mp hnot
    let B₀ := hfin.toFinset; let eB := B₀.equivFin.symm
    let b : Fin B₀.card → ℕ := fun i ↦ (eB i).1
    have hb_inj : Function.Injective b := fun _ _ hij ↦ eB.injective (Subtype.ext hij)
    have hb_core : Set.range b = @algebraicCore L ℕ M.toStructure := by
      ext x; simp only [b, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfin.mem_toFinset.mp (eB i).2,
        fun hx ↦ ⟨eB.symm ⟨x, hfin.mem_toFinset.mpr hx⟩, by simp⟩⟩
    let I := {c : Fin B₀.card → ℕ // Function.Injective c ∧ Set.range c = (S : Set ℕ)}
    let gOf (c : I) := Classical.choose (exists_perm_comp_eq_of_injective hb_inj c.2.1)
    have hgOf (c : I) : (gOf c : ℕ → ℕ) ∘ b = c.1 :=
      Classical.choose_spec (exists_perm_comp_eq_of_injective hb_inj c.2.1)
    let T := {X : StructureSpace L ℕ |
      X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)}
    have hT_eq : T = ⋃ c : I, (fun X ↦ paramStructure X c.1) ⁻¹'
        (paramStructure (gOf c • M) c.1).isoClass := by
      ext X; simp only [T, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
      refine ⟨fun ⟨hiso, hcore⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (StructureSpace.isoClass_eq_orbit M ▸ hiso)
        let c₀ : Fin B₀.card → ℕ := (k : ℕ → ℕ) ∘ b
        have hc₀_range : Set.range c₀ = (S : Set ℕ) := by
          rw [← hcore, ← hk, algebraicCore_smul, ← hb_core, Set.range_comp]; rfl
        exact ⟨⟨c₀, k.injective.comp hb_inj, hc₀_range⟩,
          (paramStructure_isoClass_iff_of_perm (hgOf _) hb_core X).mpr
            ⟨⟨hiso, hcore.trans hc₀_range.symm⟩, k, hk, rfl⟩⟩
      · obtain ⟨⟨hiso, hcore⟩, -⟩ :=
          (paramStructure_isoClass_iff_of_perm (hgOf c) hb_core X).mp hc
        exact ⟨hiso, hcore.trans c.2.2⟩
    change MeasurableSet T; rw [hT_eq]
    exact MeasurableSet.iUnion fun c ↦
      (StructureSpace.measurableSet_isoClass (paramStructure (gOf c • M) c.1)).preimage
        (measurable_paramStructure L c.1)
  · have hemp : {X : StructureSpace L ℕ |
        X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)} = ∅ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hiso, hcore⟩; obtain ⟨e⟩ := StructureSpace.mem_isoClass_iff.mp hiso
      exact ((@not_isHighlyAlgebraic_iff_finite_algebraicCore L ℕ X.toStructure).mpr
        (hcore ▸ S.finite_toSet))
        ((@isHighlyAlgebraic_iff_of_equiv L ℕ ℕ X.toStructure M.toStructure e).mpr
          (not_not.mp hnot))
    exact hemp ▸ MeasurableSet.empty

/-- For every `S : Finset ℕ` and countable language `L`, the locus in `M.isoClass` with
minimal algebraic core `S` is Borel measurable. -/
theorem measurableSet_isoClass_inter_algebraicCore_eq {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (S : Finset ℕ) :
    MeasurableSet {X : StructureSpace L ℕ |
      X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)} := by
  have _ := countable_graphLanguage_relations L
  have hpre : {X : StructureSpace L ℕ |
        X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)} =
      StructureSpace.toGraphSpace ⁻¹' {T : StructureSpace L.graphLanguage ℕ |
        T ∈ M.toGraphSpace.isoClass ∧
          @algebraicCore L.graphLanguage ℕ T.toStructure = (S : Set ℕ)} := by
    ext X
    change (X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)) ↔
      (X.toGraphSpace ∈ M.toGraphSpace.isoClass ∧
        @algebraicCore L.graphLanguage ℕ X.toGraphSpace.toStructure = (S : Set ℕ))
    rw [← Set.mem_preimage (f := StructureSpace.toGraphSpace),
      StructureSpace.preimage_toGraphSpace_isoClass, algebraicCore_toGraphSpace]
  exact hpre ▸ (measurableSet_isoClass_inter_algebraicCore_eq_of_isRelational
    M.toGraphSpace S).preimage StructureSpace.measurableEmbedding_toGraphSpace.measurable

/-- Joint Borel measurability of `coreIsoRatio L M` on `Equiv.Perm ℕ × StructureSpace L ℕ`. -/
theorem measurable_coreIsoRatio {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) :
    let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
    Measurable (Function.uncurry (coreIsoRatio L M)) := by
  classical
  intro _
  have _ : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
  let T : Finset ℕ → Set (StructureSpace L ℕ) := fun S ↦
    {X : StructureSpace L ℕ | X ∈ M.isoClass ∧ @algebraicCore L ℕ X.toStructure = (S : Set ℕ)}
  have hT_meas := measurableSet_isoClass_inter_algebraicCore_eq M
  let A : Set (StructureSpace L ℕ) :=
    {X : StructureSpace L ℕ | X ∈ M.isoClass ∧ (@algebraicCore L ℕ X.toStructure).Finite}
  have hA_meas : MeasurableSet A :=
    (show A = ⋃ S : Finset ℕ, T S from by
      ext X; simp only [A, T, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨hiso, hfin⟩ ↦ ⟨hfin.toFinset, hiso, by simp⟩,
        fun ⟨S, hiso, hS⟩ ↦ ⟨hiso, hS ▸ S.finite_toSet⟩⟩) ▸ MeasurableSet.iUnion hT_meas
  let f : Finset ℕ → Equiv.Perm ℕ → ℝ := fun S g ↦
    ∏ x ∈ S, ((geomNNWeight (g x) : ℝ) / (geomNNWeight x : ℝ))
  have hf_meas : ∀ S : Finset ℕ, Measurable (f S) := fun S ↦
    (continuous_finsetProd _ fun x _ ↦
      ((continuous_of_discreteTopology (f := fun n : ℕ ↦ (geomNNWeight n : ℝ))).comp
        (Equiv.Perm.continuous_apply x)).div_const _).measurable
  intro U hU
  have hpre : Function.uncurry (coreIsoRatio L M) ⁻¹' U =
      (⋃ S : Finset ℕ, (f S ⁻¹' U) ×ˢ T S) ∪ (if (1 : ℝ) ∈ U then Set.univ ×ˢ Aᶜ else ∅) := by
    ext ⟨g, X⟩; simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_union,
      Set.mem_iUnion, Set.mem_prod]
    by_cases hX : X ∈ A
    · have hfalse : ¬ (g, X) ∈ (if (1 : ℝ) ∈ U then Set.univ ×ˢ Aᶜ else ∅) := by
        split_ifs <;> simp [hX]
      simp only [hfalse, or_false]
      refine ⟨fun hgX ↦ ⟨hX.2.toFinset, ?_, hX.1, hX.2.coe_toFinset.symm⟩, fun ⟨S, hgU, hXS⟩ ↦ ?_⟩
      · dsimp only [f]; rwa [← coreIsoRatio_eq_prod_of_eq L M hX.1 hX.2.coe_toFinset.symm]
      · dsimp only [f] at hgU; rwa [coreIsoRatio_eq_prod_of_eq L M hXS.1 hXS.2]
    · have hnotT : ∀ S : Finset ℕ, ¬ (f S g ∈ U ∧ X ∈ T S) := fun S ⟨_, hXS⟩ ↦
        hX ⟨hXS.1, hXS.2 ▸ S.finite_toSet⟩
      simp only [hnotT, exists_false, false_or, coreIsoRatio_of_notMem L M hX]
      by_cases h1 : (1 : ℝ) ∈ U <;> simp [h1, hX]
  rw [hpre]
  refine (MeasurableSet.iUnion fun S ↦ (hU.preimage (hf_meas S)).prod (hT_meas S)).union ?_
  split_ifs; exacts [MeasurableSet.univ.prod hA_meas.compl, MeasurableSet.empty]

/-- Measurability of `coreIsoRatio L M g` on `StructureSpace L ℕ` for every `g : Equiv.Perm ℕ`. -/
theorem measurable_coreIsoRatio_right {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (g : Equiv.Perm ℕ) : Measurable (coreIsoRatio L M g) := by
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
  exact (measurable_coreIsoRatio M).comp (measurable_const.prodMk measurable_id)

end CoreIsoRatioMeasurability

/-! ### 5. General Quasi-Random Measure, Cocycles, and Main Theorems -/

section MainTheorems

private noncomputable def graphCoreTuple {L : Language.{u, v}} (M : StructureSpace L ℕ)
    (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    Fin (let _ := M.toGraphSpace.toStructure
      (not_isHighlyAlgebraic_iff_finite_algebraicCore.mp
        ((isHighlyAlgebraic_toGraphSpace_iff M).not.mpr hnot)).toFinset.card) → ℕ :=
  let _ := M.toGraphSpace.toStructure
  let B := (not_isHighlyAlgebraic_iff_finite_algebraicCore.mp
    ((isHighlyAlgebraic_toGraphSpace_iff M).not.mpr hnot)).toFinset
  fun i ↦ (B.equivFin.symm i).1

private lemma graphCoreTuple_spec {L : Language.{u, v}} (M : StructureSpace L ℕ)
    (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    Function.Injective (graphCoreTuple M hnot) ∧
      Set.range (graphCoreTuple M hnot) =
        @algebraicCore L.graphLanguage ℕ M.toGraphSpace.toStructure ∧
      ∀ {n : ℕ} (a : Fin n → ℕ),
        @tupleAutAcl L.graphLanguage ℕ M.toGraphSpace.toStructure n a ⊆
          Set.range a ∪ Set.range (graphCoreTuple M hnot) := by
  let _ : L.graphLanguage.Structure ℕ := M.toGraphSpace.toStructure
  have hfin : (@algebraicCore L.graphLanguage ℕ M.toGraphSpace.toStructure).Finite :=
    not_isHighlyAlgebraic_iff_finite_algebraicCore.mp
      ((isHighlyAlgebraic_toGraphSpace_iff M).not.mpr hnot)
  have hrange : Set.range (graphCoreTuple M hnot) =
      @algebraicCore L.graphLanguage ℕ M.toGraphSpace.toStructure := by
    ext x; simp only [graphCoreTuple, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfin.mem_toFinset.mp (hfin.toFinset.equivFin.symm i).2,
      fun hx ↦ ⟨hfin.toFinset.equivFin ⟨x, hfin.mem_toFinset.mpr hx⟩, by simp⟩⟩
  exact ⟨fun _ _ hij ↦ hfin.toFinset.equivFin.symm.injective (Subtype.ext hij), hrange,
    fun {n} a ↦ by
      rw [hrange]
      exact @tupleAutAcl_subset_union_algebraicCore
        L.graphLanguage ℕ M.toGraphSpace.toStructure n a⟩

/-- Canonical `Equiv.Perm ℕ`-quasi-invariant Borel probability measure on `StructureSpace L ℕ`
concentrated on `M.isoClass` for any countable non-highly-algebraic structure `M`. -/
noncomputable def quasiMeasure {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    Measure (StructureSpace L ℕ) :=
  have _ := countable_graphLanguage_relations L
  (relQuasiMeasure M.toGraphSpace (graphCoreTuple M hnot)
    (graphCoreTuple_spec M hnot).1 (graphCoreTuple_spec M hnot).2.2).comap
      StructureSpace.toGraphSpace

/-- `quasiMeasure M hnot` is a Borel probability measure on `StructureSpace L ℕ`. -/
instance isProbabilityMeasure_quasiMeasure {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    IsProbabilityMeasure (quasiMeasure M hnot) := by
  have _ := countable_graphLanguage_relations L; let hspec := graphCoreTuple_spec M hnot
  have _ := isProbabilityMeasure_relQuasiMeasure M.toGraphSpace _ hspec.1 hspec.2.2
  rw [quasiMeasure]
  exact isProbabilityMeasure_comap_toGraphSpace M
    (relQuasiMeasure_isoClass M.toGraphSpace _ hspec.1 hspec.2.2)

/-- `quasiMeasure M hnot` is `Equiv.Perm ℕ`-quasi-invariant on `StructureSpace L ℕ`. -/
instance isSMulQuasiInvariant_quasiMeasure {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    IsSMulQuasiInvariant (Equiv.Perm ℕ) (StructureSpace L ℕ) (quasiMeasure M hnot) := by
  have _ := countable_graphLanguage_relations L; let hspec := graphCoreTuple_spec M hnot
  have _ := isSMulQuasiInvariant_relQuasiMeasure M.toGraphSpace _ hspec.1 hspec.2.2
  rw [quasiMeasure]; exact isSMulQuasiInvariant_comap_toGraphSpace

/-- `quasiMeasure M hnot` assigns full measure `1` to `M.isoClass`. -/
theorem quasiMeasure_isoClass {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    quasiMeasure M hnot M.isoClass = 1 := by
  have _ := countable_graphLanguage_relations L; let hspec := graphCoreTuple_spec M hnot
  rw [quasiMeasure]
  exact comap_toGraphSpace_isoClass M
    (relQuasiMeasure_isoClass M.toGraphSpace _ hspec.1 hspec.2.2)

/-- Radon–Nikodym pushforward identity for `quasiMeasure M hnot` with density
`coreIsoRatio L M g`. -/
theorem map_inv_smul_quasiMeasure {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure)
    (g : Equiv.Perm ℕ) :
    (quasiMeasure M hnot).map (g⁻¹ • ·) =
      (quasiMeasure M hnot).withDensity (fun X ↦ ENNReal.ofReal (coreIsoRatio L M g X)) := by
  have _ := countable_graphLanguage_relations L; let hspec := graphCoreTuple_spec M hnot
  have _ := isProbabilityMeasure_relQuasiMeasure M.toGraphSpace _ hspec.1 hspec.2.2
  have hfgr := (measurable_coreIsoRatio_right M.toGraphSpace g).ennreal_ofReal
  have hmap := map_inv_smul_relQuasiMeasure M.toGraphSpace (graphCoreTuple M hnot)
    hspec.1 hspec.2.2 hspec.2.1 g (measurable_coreIsoRatio_right M.toGraphSpace g)
  rw [quasiMeasure]; simpa only [coreIsoRatio_toGraphSpace] using map_inv_smul_comap_toGraphSpace
    M (relQuasiMeasure_isoClass M.toGraphSpace _ hspec.1 hspec.2.2) hfgr hmap

/-- `coreIsoRatio L M` is a multiplicative Radon–Nikodym cocycle for `quasiMeasure M hnot`. -/
theorem isRNCocycle_quasiMeasure {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
    IsRNCocycle (quasiMeasure M hnot) (coreIsoRatio L M) := by
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
  have _ := isProbabilityMeasure_quasiMeasure M hnot
  refine isRNCocycle_iff.mpr ⟨measurable_coreIsoRatio M, coreIsoRatio_one L M,
    coreIsoRatio_pos L M, coreIsoRatio_mul L M, fun g ↦ ?_⟩
  have hrn : smulRNCocycle (quasiMeasure M hnot) g =ᵐ[quasiMeasure M hnot]
      fun X ↦ ENNReal.ofReal (coreIsoRatio L M g X) := by
    rw [smulRNCocycle_def, map_inv_smul_quasiMeasure M hnot g]
    exact Measure.rnDeriv_withDensity (quasiMeasure M hnot)
      (measurable_coreIsoRatio_right M g).ennreal_ofReal
  filter_upwards [hrn] with X hX
  rw [smulNNRNCocycle_apply, hX]; exact (ENNReal.toReal_ofReal (coreIsoRatio_pos L M g X).le).symm

/-- `fun g X ↦ Real.log (coreIsoRatio L M g X)` is a logarithmic Radon–Nikodym cocycle for
`quasiMeasure M hnot`. -/
theorem isLogRNCocycle_quasiMeasure {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
    IsLogRNCocycle (quasiMeasure M hnot) (fun g X ↦ Real.log (coreIsoRatio L M g X)) := by
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
  exact isLogRNCocycle_log_of_isRNCocycle (isRNCocycle_quasiMeasure M hnot)

/-- Existence of a `Equiv.Perm ℕ`-quasi-invariant Borel probability measure on `M.isoClass` under
finite absorption of tuple automorphism algebraic closures. -/
theorem not_isHighlyAlgebraic_implies_isQuasiRandom_of_finite_absorption
    {L : Language.{u, v}} [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {M : StructureSpace L ℕ}
    (habs : ∃ B : Set ℕ, B.Finite ∧
      ∀ {n : ℕ} (a : Fin n → ℕ), @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ B) :
    IsQuasiRandom M := by
  have hnot := (@not_isHighlyAlgebraic_iff L ℕ M.toStructure).mpr habs
  exact isQuasiRandom_iff.mpr ⟨quasiMeasure M hnot, isProbabilityMeasure_quasiMeasure M hnot,
    isSMulQuasiInvariant_quasiMeasure M hnot, quasiMeasure_isoClass M hnot⟩

/-- Sufficiency: every countable non-highly-algebraic structure on `ℕ` is quasi-random. -/
theorem isQuasiRandom_of_not_isHighlyAlgebraic {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {M : StructureSpace L ℕ} (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    IsQuasiRandom M :=
  isQuasiRandom_iff.mpr ⟨quasiMeasure M hnot, isProbabilityMeasure_quasiMeasure M hnot,
    isSMulQuasiInvariant_quasiMeasure M hnot, quasiMeasure_isoClass M hnot⟩

/-- Full characterization on `StructureSpace L ℕ`: `M` is quasi-random iff not highly
algebraic. -/
theorem isQuasiRandom_iff_not_isHighlyAlgebraic {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) :
    IsQuasiRandom M ↔ ¬ @IsHighlyAlgebraic L ℕ M.toStructure :=
  ⟨not_isHighlyAlgebraic_of_isQuasiRandom, isQuasiRandom_of_not_isHighlyAlgebraic⟩

/-- Full characterization for arbitrary countably infinite `L`-structures `M : Type w`. -/
theorem isCountablyQuasiRandom_iff_not_isHighlyAlgebraic {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : Type w) [L.Structure M] [Countable M] [Infinite M] :
    IsCountablyQuasiRandom L M ↔ ¬ IsHighlyAlgebraic L M := by
  obtain ⟨e⟩ := Function.Embedding.antisymm
    ⟨_, (Countable.exists_injective_nat M).choose_spec⟩ (Infinite.natEmbedding M)
  rw [isCountablyQuasiRandom_iff_of_equiv e, isQuasiRandom_iff_not_isHighlyAlgebraic,
    StructureSpace.toStructure_mapEquiv, StructureSpace.toStructure_ofStructure]
  let _ : L.Structure ℕ := @Equiv.inducedStructure L M ℕ ‹L.Structure M› e
  exact not_congr (isHighlyAlgebraic_iff_of_equiv (@Equiv.inducedStructureEquiv L M ℕ _ e)).symm

/-- Full characterization on arbitrary countably infinite discrete carriers `V : Type w`. -/
theorem isQuasiRandom_carrier_iff_not_isHighlyAlgebraic {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {V : Type w} [Countable V] [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (N : StructureSpace L V) :
    IsQuasiRandom N ↔ ¬ @IsHighlyAlgebraic L V N.toStructure := by
  obtain ⟨e⟩ := Function.Embedding.antisymm
    ⟨_, (Countable.exists_injective_nat V).choose_spec⟩ (Infinite.natEmbedding V)
  rw [← isQuasiRandom_mapEquiv_iff e N, isQuasiRandom_iff_not_isHighlyAlgebraic,
    StructureSpace.toStructure_mapEquiv]
  let _ : L.Structure V := N.toStructure
  let _ : L.Structure ℕ := @Equiv.inducedStructure L V ℕ N.toStructure e
  exact not_congr (isHighlyAlgebraic_iff_of_equiv (@Equiv.inducedStructureEquiv L V ℕ _ e)).symm

/-- Existence of a `Equiv.Perm ℕ`-quasi-invariant probability measure on `M.isoClass` with
multiplicative and logarithmic Radon–Nikodym cocycles continuous in `Equiv.Perm ℕ`. -/
theorem exists_quasiRandom_measure_continuous_cocycle {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {M : StructureSpace L ℕ} (hnot : ¬ @IsHighlyAlgebraic L ℕ M.toStructure) :
    let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
    ∃ (μ : Measure (StructureSpace L ℕ))
      (c cL : Equiv.Perm ℕ → StructureSpace L ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      IsSMulQuasiInvariant (Equiv.Perm ℕ) (StructureSpace L ℕ) μ ∧
      μ M.isoClass = 1 ∧ IsRNCocycle μ c ∧ IsLogRNCocycle μ cL ∧
      (∀ X : StructureSpace L ℕ, Continuous (fun g : Equiv.Perm ℕ ↦ c g X)) ∧
      (∀ X : StructureSpace L ℕ, Continuous (fun g : Equiv.Perm ℕ ↦ cL g X)) := by
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
  exact ⟨quasiMeasure M hnot, coreIsoRatio L M, fun g X ↦ Real.log (coreIsoRatio L M g X),
    isProbabilityMeasure_quasiMeasure M hnot, isSMulQuasiInvariant_quasiMeasure M hnot,
    quasiMeasure_isoClass M hnot, isRNCocycle_quasiMeasure M hnot,
    isLogRNCocycle_quasiMeasure M hnot, continuous_coreIsoRatio_left L M,
    continuous_log_coreIsoRatio_left L M⟩

end MainTheorems

end Papers.arxiv_2408_07454
