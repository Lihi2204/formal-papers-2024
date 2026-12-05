module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Benjamin Weiss, "Kac's
   Lemma and countable generators for actions of countable groups", arXiv:2410.18488v2,
   https://arxiv.org/abs/2410.18488. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2410_18488.SweepOutPartition

import PaperLib.Dynamics.OrbitEquivalence.ErgodicMatching
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Group.CountableAction
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Countable Generators for Probability-Preserving Actions of Countable Groups

This module formalizes the main countable-generator theorems and Section 5 final corollary from
Meyerovitch and Weiss, *Kac's Lemma and countable generators for actions of countable groups*
(`arXiv:2410.18488v2`), under standard Lean axioms.

Building on the sweep-out partition construction in
`Papers.arxiv_2410_18488.SweepOutPartition`, we prove that every probability-preserving action of
a countable group $\Gamma$ on a standard Borel probability space $(X, \mathcal{B}, \mu)$ whose
orbits are $\mu$-almost surely infinite admits a countable generator. We then establish the
unconditional sufficiency of essential countability of the finite-orbit locus
$X_0 = \{x \in X : |\Gamma \cdot x| < \infty\}$, deduce that every ergodic probability-preserving
action of a countable group on a standard probability space admits a countable generator, prove
the exact characterization under finite generation of $\Gamma$, construct an infinitely generated
probability-preserving counterexample where every orbit has cardinality at most $2$ yet a $2$-set
partition generates the full Borel $\sigma$-algebra, and instantiate the main theorems on the
infinite Bernoulli shift over $\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2410_18488.exists_isCountableGenerator_of_ae_infinite_orbit`: existence of a
  countable generator when $\mu$-almost every point has an infinite $\Gamma$-orbit.
* `Papers.arxiv_2410_18488.exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet`,
  `Papers.arxiv_2410_18488.isEssentiallyCountable_finiteOrbitSet_of_ergodicSMul`,
  `Papers.arxiv_2410_18488.exists_isCountableGenerator_of_ergodicSMul`: unconditional sufficiency
  of essential countability of $X_0$, and unconditional existence of countable generators for all
  ergodic probability-preserving countable group actions on standard probability spaces.
* `Papers.arxiv_2410_18488.exists_isCountableGenerator_iff_isEssentiallyCountable_of_fg`: exact
  equivalence between existence of a countable generator and essential countability of $X_0$ for
  finitely generated groups $\Gamma$.
* `Papers.arxiv_2410_18488.CounterexampleGroup`,
  `Papers.arxiv_2410_18488.CounterexampleSpace`,
  `Papers.arxiv_2410_18488.counterexampleMeasure`,
  `Papers.arxiv_2410_18488.counterexamplePartition`,
  `Papers.arxiv_2410_18488.countableGenerator_not_isEssentiallyCountable_counterexample`:
  probability-preserving action of $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ on the
  atomless product Cantor space $(\{0, 1\}^{\mathbb{N}} \times \{0, 1\}, \mu)$ having all orbits of
  size at most $2$ ($X_0 = X$ not essentially countable) and a $2$-element clopen generator.
* `Papers.arxiv_2410_18488.ae_infinite_orbit_bernoulliShift_int_fairCoinBit`,
  `Papers.arxiv_2410_18488.exists_isCountableGenerator_bernoulliShift_int_fairCoinBit`,
  `Papers.arxiv_2410_18488.exists_isCountableGenerator_bernoulliShift_int_fairCoinBit_of_ergodic`:
  instantiations on the infinite Bernoulli shift over $\mathbb{Z}$.

## Source correspondence

* `\label{thm:countable_generator_group_action}`:
  `exists_isCountableGenerator_of_ae_infinite_orbit`.
* Section 5 final corollary:
  `exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet`,
  `exists_isCountableGenerator_of_ergodicSMul`,
  `exists_isCountableGenerator_iff_isEssentiallyCountable_of_fg`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2410_18488

/-! ### Countable generator theorem for actions with almost surely infinite orbits -/

/-- Every probability-preserving action of a countable group $\Gamma$ on a standard Borel
probability space $(X, \mu)$ whose orbits are $\mu$-almost surely infinite admits a countable
generator. -/
theorem exists_isCountableGenerator_of_ae_infinite_orbit {Γ : Type*} [Group Γ] [Countable Γ]
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] (hinf : ∀ᵐ x ∂μ, (MulAction.orbit Γ x).Infinite) :
    ∃ P : Set (Set X), IsCountableGenerator Γ μ P := by
  classical
  let E : ℕ → Set X := MeasurableSpace.natGeneratingSequence X
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := MeasurableSpace.measurableSet_natGeneratingSequence
  have hE_gen : MeasurableSpace.generateFrom (Set.range E) = mX :=
    MeasurableSpace.generateFrom_natGeneratingSequence X
  obtain ⟨A, hA_disj, hA_cov, _, hA_meas, hA_sweep, _, _⟩ :=
    exists_countable_sweepOut_partition μ hinf (ε := 1 / 2) (by norm_num)
  obtain ⟨g, hg⟩ := exists_surjective_nat Γ
  let κ : ℕ → X → Γ := fun n ↦ firstHitAllocation g (A n)
  have hκ : ∀ n : ℕ, IsAllocation Γ μ (A n) (κ n) := fun n ↦
    isAllocation_firstHitAllocation hg (hA_meas n) (hA_sweep n)
  let C : X → Set (ℕ × Γ) := fun x ↦
    {p : ℕ × Γ | x ∈ A p.1 ∧ p.2 ∈ allocationCell (κ p.1) x ∧ p.2⁻¹ • x ∈ E p.1}
  have hC_meas : ∀ p : ℕ × Γ, MeasurableSet {x : X | p ∈ C x} := fun p ↦ by
    have hcell : MeasurableSet {x : X | p.2 ∈ allocationCell (κ p.1) x} := by
      simp_rw [mem_allocationCell_iff]
      exact ((hκ p.1).measurableSet_preimage_singleton p.2).preimage (measurable_const_smul p.2⁻¹)
    change MeasurableSet (A p.1 ∩ ({x : X | p.2 ∈ allocationCell (κ p.1) x} ∩
      (p.2⁻¹ • ·) ⁻¹' E p.1))
    exact (hA_meas p.1).inter (hcell.inter ((hE_meas p.1).preimage (measurable_const_smul p.2⁻¹)))
  have hae_fin_C : ∀ᵐ x ∂μ, (C x).Finite := by
    have hae_cells : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ A n → (allocationCell (κ n) x).Finite :=
      ae_all_iff.mpr fun n ↦ ae_finite_allocationCell (hA_meas n) (hκ n)
    refine hae_cells.mono fun x hx ↦ ?_
    obtain ⟨n₀, hxn₀⟩ := mem_iUnion.mp (hA_cov.symm ▸ mem_univ x)
    refine ((finite_singleton n₀).prod (hx n₀ hxn₀)).subset ?_
    rintro ⟨n, γ⟩ ⟨hxn, hγ, -⟩
    have hnn₀ : n = n₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_disj hne) hxn hxn₀
    exact ⟨mem_singleton_iff.mpr hnn₀, hnn₀ ▸ hγ⟩
  let P_fin : Finset (ℕ × Γ) → Set X := fun D ↦ {x : X | C x = (D : Set (ℕ × Γ))}
  let P_inf : Set X := {x : X | (C x).Infinite}
  have hP_fin_meas : ∀ D : Finset (ℕ × Γ), MeasurableSet (P_fin D) := by
    intro D
    have heq : P_fin D = ⋂ p : ℕ × Γ, if p ∈ D then {x : X | p ∈ C x} else {x : X | p ∈ C x}ᶜ := by
      ext x
      simp only [P_fin, mem_ofPred_eq, Set.ext_iff, Finset.mem_coe, mem_iInter]
      refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
      · split_ifs with hp
        · exact (h p).mpr hp
        · exact fun hpx ↦ hp ((h p).mp hpx)
      · specialize h p
        split_ifs at h with hp
        · exact ⟨fun _ ↦ hp, fun _ ↦ h⟩
        · exact ⟨fun hpx ↦ False.elim (h hpx), fun hp' ↦ False.elim (hp hp')⟩
    rw [heq]
    exact MeasurableSet.iInter fun p ↦ by
      split_ifs
      · exact hC_meas p
      · exact (hC_meas p).compl
  have hP_inf_eq : P_inf = (⋃ D : Finset (ℕ × Γ), P_fin D)ᶜ := by
    ext x
    change ¬(C x).Finite ↔ x ∉ ⋃ D : Finset (ℕ × Γ), P_fin D
    simp only [mem_iUnion, P_fin, mem_ofPred_eq, not_exists]
    exact ⟨fun hinfx D hCD ↦ hinfx (hCD ▸ D.finite_toSet),
      fun hnot hfinx ↦ hnot hfinx.toFinset hfinx.coe_toFinset.symm⟩
  have hP_inf_meas : MeasurableSet P_inf := hP_inf_eq ▸ (MeasurableSet.iUnion hP_fin_meas).compl
  have hP_inf_null : μ P_inf = 0 := by
    rw [ae_iff] at hae_fin_C
    convert hae_fin_C using 2
    ext x
    change ¬(C x).Finite ↔ ¬(C x).Finite
    rfl
  let P_idx : Option (Finset (ℕ × Γ)) → Set X
    | none => P_inf
    | some D => P_fin D
  have hP_idx_meas : ∀ o : Option (Finset (ℕ × Γ)), MeasurableSet (P_idx o)
    | none => hP_inf_meas
    | some D => hP_fin_meas D
  have hP_idx_disj : Pairwise (Disjoint on P_idx) := by
    intro o₁ o₂ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some D =>
        exact Set.disjoint_left.mpr fun x hx_inf hx_fin ↦ hx_inf (hx_fin ▸ D.finite_toSet)
    | some D₁ =>
      cases o₂ with
      | none =>
        exact Set.disjoint_left.mpr fun x hx_fin hx_inf ↦ hx_inf (hx_fin ▸ D₁.finite_toSet)
      | some D₂ =>
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
        exact congrArg some (Finset.coe_injective (hx₁.symm.trans hx₂))
  have hP_idx_cov : (⋃ o : Option (Finset (ℕ × Γ)), P_idx o) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hfinx : (C x).Finite
    · exact ⟨some hfinx.toFinset, hfinx.coe_toFinset.symm⟩
    · exact ⟨none, hfinx⟩
  let P : Set (Set X) := Set.range P_idx
  have hP_part : IsCountableMeasurablePartition P :=
    isCountableMeasurablePartition_range hP_idx_meas hP_idx_disj hP_idx_cov
  have hm : orbitGeneratedSigma Γ P ≤ mX :=
    orbitGeneratedSigma_le fun _ hA ↦ hP_part.measurableSet hA
  refine ⟨P, isCountableGenerator_iff.mpr
    ⟨hP_part, le_antisymm (MeasureTheory.augmentSigma_le μ hm) ?_⟩⟩
  conv_lhs => rw [← hE_gen]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨n, rfl⟩
  let M : Set X := ⋃ γ : Γ, ⋃ D ∈ {D : Finset (ℕ × Γ) | (n, γ) ∈ D}, (γ • ·) ⁻¹' P_fin D
  have hM_meas : MeasurableSet[orbitGeneratedSigma Γ P] M :=
    @MeasurableSet.iUnion X Γ (orbitGeneratedSigma Γ P) _ _ fun γ ↦
      @MeasurableSet.biUnion X (Finset (ℕ × Γ)) (orbitGeneratedSigma Γ P) _ _
        (to_countable _) fun D _ ↦
        measurableSet_orbitGeneratedSigma_preimage γ ⟨some D, rfl⟩
  have hM_sub : M ⊆ E n := by
    intro x hx
    obtain ⟨γ, hx⟩ := mem_iUnion.mp hx
    obtain ⟨D, hD_mem, hxD⟩ := mem_iUnion₂.mp hx
    change C (γ • x) = (D : Set (ℕ × Γ)) at hxD
    have hmemC : (n, γ) ∈ C (γ • x) := hxD.symm ▸ Finset.mem_coe.mpr hD_mem
    simpa [inv_smul_smul] using hmemC.2.2
  let Bad : Set X := {x : X | κ n x • x ∉ A n} ∪ ⋃ γ : Γ, (γ • ·) ⁻¹' P_inf
  have hBad_null : μ Bad = 0 := by
    refine measure_union_null (ae_iff.mp (hκ n).ae_smul_mem) ?_
    exact measure_iUnion_null fun γ ↦ by rw [measure_preimage_smul, hP_inf_null]
  have hdiff_sub : E n \ M ⊆ Bad := by
    intro x ⟨hxE, hxM⟩
    by_contra hxBad
    rw [mem_union, not_or] at hxBad
    rcases hxBad with ⟨hxA, hxInf⟩
    let γ : Γ := κ n x
    have hnot_inf : γ • x ∉ P_inf := fun h ↦ hxInf (mem_iUnion.mpr ⟨γ, h⟩)
    have hfin_C : (C (γ • x)).Finite := Classical.not_not.mp hnot_inf
    have hmem_C : (n, γ) ∈ C (γ • x) := by
      refine ⟨Classical.not_not.mp hxA, ?_, by simpa [inv_smul_smul] using hxE⟩
      rw [mem_allocationCell_iff, inv_smul_smul]
    refine hxM (mem_iUnion.mpr ⟨γ, mem_iUnion₂.mpr ⟨hfin_C.toFinset, ?_, ?_⟩⟩)
    · exact hfin_C.mem_toFinset.mpr hmem_C
    · exact hfin_C.coe_toFinset.symm
  have hsymm_null : μ ((E n) ∆ M) = 0 := by
    have hsymm_eq : (E n) ∆ M = E n \ M := by
      rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hM_sub, union_empty]
    rw [hsymm_eq]
    exact measure_mono_null hdiff_sub hBad_null
  rw [MeasureTheory.measurableSet_augmentSigma_iff_exists_symmDiff_mem_nullSetSystem hm]
  exact ⟨M, hM_meas, MeasureTheory.mem_nullSetSystem_iff.mpr
    ⟨(hE_meas n).symmDiff (hm M hM_meas), hsymm_null⟩⟩

/-! ### Unconditional sufficiency and ergodic countable generator theorem -/

@[instance_reducible]
private def invSubMulAction {Γ X : Type*} [Group Γ] [MulAction Γ X] {U : Set X}
    (hU_inv : ∀ γ : Γ, (γ • ·) ⁻¹' U = U) : MulAction Γ U where
  smul γ y := ⟨γ • y.1, (Set.ext_iff.mp (hU_inv γ) y.1).mpr y.2⟩
  one_smul y := Subtype.ext (one_smul Γ y.1)
  mul_smul γ₁ γ₂ y := Subtype.ext (mul_smul γ₁ γ₂ y.1)

/-- If the finite-orbit locus `finiteOrbitSet Γ X` is essentially countable with respect to $\mu$,
then the action of any countable group $\Gamma$ on $(X, \mu)$ admits a countable generator. -/
theorem exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet
    {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] (hcnt : IsEssentiallyCountable μ (finiteOrbitSet Γ X)) :
    ∃ P : Set (Set X), IsCountableGenerator Γ μ P := by
  classical
  let X₀ : Set X := finiteOrbitSet Γ X
  let Xinf : Set X := X₀ᶜ
  have hX₀_meas : MeasurableSet X₀ := measurableSet_finiteOrbitSet Γ X
  have hXinf_meas : MeasurableSet Xinf := hX₀_meas.compl
  have hXinf_inv : ∀ γ : Γ, (γ • ·) ⁻¹' Xinf = Xinf := fun γ ↦ by
    rw [preimage_compl, preimage_smul_finiteOrbitSet]
  obtain ⟨C₀, N₀, hC₀_cnt, hN₀_null, hX₀_eq⟩ := isEssentiallyCountable_iff.mp hcnt
  have _ : Countable C₀ := hC₀_cnt.to_subtype
  have hC₀_meas : MeasurableSet C₀ := hC₀_cnt.measurableSet
  have hC₀_sub_X₀ : C₀ ⊆ X₀ := by
    change C₀ ⊆ finiteOrbitSet Γ X
    rw [hX₀_eq]
    exact subset_union_left
  by_cases hXinf_zero : μ Xinf = 0
  · have hC₀c_null : μ C₀ᶜ = 0 := by
      have hsub : C₀ᶜ ⊆ N₀ ∪ Xinf := by
        intro x hxC
        by_cases hx0 : x ∈ X₀
        · dsimp only [X₀] at hx0
          rw [hX₀_eq] at hx0
          exact Or.inl (hx0.resolve_left hxC)
        · exact Or.inr hx0
      exact measure_mono_null hsub (measure_union_null hN₀_null hXinf_zero)
    let f : Option C₀ → Set X
      | none => C₀ᶜ
      | some c => {c.1}
    have hf_meas : ∀ o : Option C₀, MeasurableSet (f o)
      | none => hC₀_meas.compl
      | some c => measurableSet_singleton c.1
    have hf_disj : Pairwise (Disjoint on f) := by
      intro o₁ o₂ hne
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact absurd rfl hne
        | some c =>
          exact Set.disjoint_left.mpr fun x hxc hxs ↦ hxc ((mem_singleton_iff.mp hxs) ▸ c.2)
      | some c₁ =>
        cases o₂ with
        | none =>
          exact Set.disjoint_left.mpr fun x hxs hxc ↦ hxc ((mem_singleton_iff.mp hxs) ▸ c₁.2)
        | some c₂ =>
          exact Set.disjoint_singleton.mpr fun hval ↦ hne (congrArg some (Subtype.ext hval))
    have hf_cov : (⋃ o : Option C₀, f o) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x ∈ C₀
      · exact ⟨some ⟨x, hx⟩, rfl⟩
      · exact ⟨none, hx⟩
    let P : Set (Set X) := Set.range f
    have hP_part : IsCountableMeasurablePartition P :=
      isCountableMeasurablePartition_range hf_meas hf_disj hf_cov
    refine ⟨P, isCountableGenerator_iff_forall_exists_ae_eq.mpr ⟨hP_part, fun B _ ↦ ?_⟩⟩
    let M : Set X := ⋃ c ∈ {c : C₀ | c.1 ∈ B}, ({c.1} : Set X)
    have hM_meas : MeasurableSet[orbitGeneratedSigma Γ P] M :=
      @MeasurableSet.biUnion X C₀ (orbitGeneratedSigma Γ P) _ _ (to_countable _) fun c _ ↦
        measurableSet_orbitGeneratedSigma_of_mem ⟨some c, rfl⟩
    have hM_eq : M = B ∩ C₀ := by
      ext x
      simp only [M, mem_iUnion, mem_ofPred_eq, mem_singleton_iff, mem_inter_iff]
      exact ⟨fun ⟨c, hcB, hxc⟩ ↦ ⟨hxc ▸ hcB, hxc ▸ c.2⟩,
        fun ⟨hxB, hxC⟩ ↦ ⟨⟨x, hxC⟩, hxB, rfl⟩⟩
    have hae : B =ᵐ[μ] M := by
      rw [← measure_symmDiff_eq_zero_iff, hM_eq]
      refine measure_mono_null ?_ hC₀c_null
      intro x hx
      rcases hx with ⟨hxB, hxBC⟩ | ⟨⟨hxB, _⟩, hxnot⟩
      · exact fun hxC ↦ hxBC ⟨hxB, hxC⟩
      · exact False.elim (hxnot hxB)
    exact ⟨M, hM_meas, hae⟩
  · let Y := {x : X // x ∈ Xinf}
    have hEmb : MeasurableEmbedding (Subtype.val : Y → X) :=
      MeasurableEmbedding.subtype_coe hXinf_meas
    have _ : StandardBorelSpace Y := hXinf_meas.standardBorel
    let _ : MulAction Γ Y := invSubMulAction hXinf_inv
    have _ : MeasurableConstSMul Γ Y :=
      ⟨fun γ ↦ Measurable.subtype_mk ((measurable_const_smul γ).comp measurable_subtype_coe)⟩
    have hXinf_fin : μ Xinf ≠ ∞ := measure_ne_top μ Xinf
    let μY : Measure Y := (μ Xinf)⁻¹ • μ.comap Subtype.val
    have _ : IsProbabilityMeasure μY := by
      refine ⟨?_⟩
      simp only [μY, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hEmb.comap_apply]
      rw [Subtype.coe_image_univ]
      exact ENNReal.inv_mul_cancel hXinf_zero hXinf_fin
    have hval_smul_preimage : ∀ (γ : Γ) (S : Set Y),
        (Subtype.val : Y → X) '' ((γ • ·) ⁻¹' S) = (γ • ·) ⁻¹' (Subtype.val '' S) := by
      intro γ S
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨γ • y.1, (Set.ext_iff.mp (hXinf_inv γ) y.1).mpr y.2⟩, hy, rfl⟩
      · rintro ⟨z, hzS, hzx⟩
        have hzx' : (z : X) = γ • x := hzx
        have hgx : γ • x ∈ Xinf := hzx' ▸ z.2
        have hx_inf : x ∈ Xinf := (Set.ext_iff.mp (hXinf_inv γ) x).mp hgx
        refine ⟨⟨x, hx_inf⟩, ?_, rfl⟩
        have hzy : (⟨γ • x, hgx⟩ : Y) = z := Subtype.ext hzx'.symm
        change (⟨γ • x, hgx⟩ : Y) ∈ S
        exact hzy ▸ hzS
    have _ : SMulInvariantMeasure Γ Y μY := by
      refine ⟨fun γ S _ ↦ ?_⟩
      simp only [μY, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hEmb.comap_apply]
      rw [hval_smul_preimage, measure_preimage_smul]
    have hY_inf : ∀ᵐ y ∂μY, (MulAction.orbit Γ y).Infinite := by
      refine Eventually.of_forall fun y hfin ↦ y.2 ?_
      have horb : MulAction.orbit Γ y.1 = Subtype.val '' MulAction.orbit Γ y := by
        ext x
        simp only [MulAction.mem_orbit_iff, mem_image]
        exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨⟨γ • y.1, (Set.ext_iff.mp (hXinf_inv γ) y.1).mpr y.2⟩, ⟨γ, rfl⟩, hγ⟩,
          fun ⟨z, ⟨γ, hγ⟩, hzx⟩ ↦ ⟨γ, (congrArg Subtype.val hγ).trans hzx⟩⟩
      rw [mem_finiteOrbitSet_iff, horb]
      exact hfin.image Subtype.val
    obtain ⟨PY, hPY_gen⟩ := exists_isCountableGenerator_of_ae_infinite_orbit μY hY_inf
    obtain ⟨hPY_part, hPY_approx⟩ := isCountableGenerator_iff_forall_exists_ae_eq.mp hPY_gen
    have _ : Countable PY := hPY_part.countable.to_subtype
    let R₀ : Set X := (Xinf ∪ C₀)ᶜ
    have hR₀_meas : MeasurableSet R₀ := (hXinf_meas.union hC₀_meas).compl
    have hR₀_null : μ R₀ = 0 := by
      refine measure_mono_null ?_ hN₀_null
      intro x hx
      rw [mem_compl_iff, mem_union, not_or] at hx
      have hx0 : x ∈ X₀ := Classical.not_not.mp hx.1
      dsimp only [X₀] at hx0
      rw [hX₀_eq] at hx0
      exact hx0.resolve_left hx.2
    let f : PY ⊕ C₀ ⊕ Unit → Set X
      | Sum.inl A => Subtype.val '' A.1
      | Sum.inr (Sum.inl c) => {c.1}
      | Sum.inr (Sum.inr ()) => R₀
    have hf_meas : ∀ i : PY ⊕ C₀ ⊕ Unit, MeasurableSet (f i)
      | Sum.inl A => hEmb.measurableSet_image.mpr (hPY_part.measurableSet A.2)
      | Sum.inr (Sum.inl c) => measurableSet_singleton c.1
      | Sum.inr (Sum.inr ()) => hR₀_meas
    have hdisj_Xinf_C₀ : Disjoint Xinf C₀ :=
      disjoint_compl_left.mono_right hC₀_sub_X₀
    have hf_disj : Pairwise (Disjoint on f) := by
      intro i₁ i₂ hne
      rcases i₁ with A₁ | (c₁ | ⟨⟩) <;> rcases i₂ with A₂ | (c₂ | ⟨⟩)
      · have hneA : A₁.1 ≠ A₂.1 := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
        exact Set.disjoint_image_of_injective Subtype.val_injective
          (hPY_part.pairwiseDisjoint A₁.2 A₂.2 hneA)
      · exact hdisj_Xinf_C₀.mono (Subtype.coe_image_subset Xinf A₁.1)
          (singleton_subset_iff.mpr c₂.2)
      · exact (disjoint_compl_right.mono_left subset_union_left).mono_left
          (Subtype.coe_image_subset Xinf A₁.1)
      · exact hdisj_Xinf_C₀.symm.mono (singleton_subset_iff.mpr c₁.2)
          (Subtype.coe_image_subset Xinf A₂.1)
      · exact Set.disjoint_singleton.mpr fun hval ↦
          hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hval))
      · exact (disjoint_compl_right.mono_left subset_union_right).mono_left
          (singleton_subset_iff.mpr c₁.2)
      · exact (disjoint_compl_left.mono_right subset_union_left).mono_right
          (Subtype.coe_image_subset Xinf A₂.1)
      · exact (disjoint_compl_left.mono_right subset_union_right).mono_right
          (singleton_subset_iff.mpr c₂.2)
      · exact absurd rfl hne
    have hPY_union : (⋃ A : PY, (Subtype.val : Y → X) '' A.1) = Xinf := by
      have hU : (⋃ A : PY, A.1) = Set.univ := by
        rw [← sUnion_eq_iUnion, hPY_part.sUnion_eq_univ]
      rw [← image_iUnion, hU, Subtype.coe_image_univ]
    have hf_cov : (⋃ i : PY ⊕ C₀ ⊕ Unit, f i) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx_inf : x ∈ Xinf
      · rw [← hPY_union, mem_iUnion] at hx_inf
        obtain ⟨A, hxA⟩ := hx_inf
        exact ⟨Sum.inl A, hxA⟩
      · by_cases hxC : x ∈ C₀
        · exact ⟨Sum.inr (Sum.inl ⟨x, hxC⟩), rfl⟩
        · exact ⟨Sum.inr (Sum.inr ()), fun h ↦ h.elim hx_inf hxC⟩
    let P : Set (Set X) := Set.range f
    have hP_part : IsCountableMeasurablePartition P :=
      isCountableMeasurablePartition_range hf_meas hf_disj hf_cov
    have hXinf_orb : MeasurableSet[orbitGeneratedSigma Γ P] Xinf := by
      rw [← hPY_union]
      exact @MeasurableSet.iUnion X PY (orbitGeneratedSigma Γ P) _ _ fun A ↦
        measurableSet_orbitGeneratedSigma_of_mem ⟨Sum.inl A, rfl⟩
    have hlift_orb : ∀ (SY : Set Y), MeasurableSet[orbitGeneratedSigma Γ PY] SY →
        MeasurableSet[orbitGeneratedSigma Γ P] ((Subtype.val : Y → X) '' SY) := by
      intro SY hSY
      rw [orbitGeneratedSigma_def] at hSY
      induction SY, hSY using MeasurableSpace.generateFrom_induction with
      | hC t ht _ =>
        obtain ⟨γ, A, hA, rfl⟩ := ht
        rw [hval_smul_preimage]
        exact measurableSet_orbitGeneratedSigma_preimage γ ⟨Sum.inl ⟨A, hA⟩, rfl⟩
      | empty =>
        rw [image_empty]
        exact @MeasurableSet.empty X (orbitGeneratedSigma Γ P)
      | compl t _ ih =>
        have himg_compl : (Subtype.val : Y → X) '' tᶜ = Xinf \ (Subtype.val '' t) := by
          ext x
          constructor
          · rintro ⟨y, hyt, rfl⟩
            exact ⟨y.2, fun ⟨z, hzt, hzy⟩ ↦ hyt ((Subtype.val_injective hzy) ▸ hzt)⟩
          · rintro ⟨hx_inf, hx_not⟩
            exact ⟨⟨x, hx_inf⟩, fun hxt ↦ hx_not ⟨⟨x, hx_inf⟩, hxt, rfl⟩, rfl⟩
        rw [himg_compl]
        exact @MeasurableSet.diff X (orbitGeneratedSigma Γ P) _ _ hXinf_orb ih
      | iUnion s _ ih =>
        rw [image_iUnion]
        exact @MeasurableSet.iUnion X ℕ (orbitGeneratedSigma Γ P) _ _ ih
    refine ⟨P, isCountableGenerator_iff_forall_exists_ae_eq.mpr ⟨hP_part, fun B hB ↦ ?_⟩⟩
    obtain ⟨MY, hMY_meas, hMY_ae⟩ := hPY_approx (Subtype.val ⁻¹' B) (measurable_subtype_coe hB)
    have hMY_null : μ ((B ∩ Xinf) ∆ (Subtype.val '' MY)) = 0 := by
      have h0 : μY ((Subtype.val ⁻¹' B) ∆ MY) = 0 := measure_symmDiff_eq_zero_iff.mpr hMY_ae
      simp only [μY, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hEmb.comap_apply] at h0
      have hinv_ne : (μ Xinf)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hXinf_fin
      have himg_zero : μ ((Subtype.val : Y → X) '' ((Subtype.val ⁻¹' B) ∆ MY)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hinv_ne
      have himg_eq : (Subtype.val : Y → X) '' ((Subtype.val ⁻¹' B) ∆ MY) =
          (B ∩ Xinf) ∆ (Subtype.val '' MY) := by
        rw [image_symmDiff Subtype.val_injective, image_preimage_eq_inter_range, Subtype.range_coe]
      rwa [← himg_eq]
    let MC : Set X := ⋃ c ∈ {c : C₀ | c.1 ∈ B}, ({c.1} : Set X)
    have hMC_meas : MeasurableSet[orbitGeneratedSigma Γ P] MC :=
      @MeasurableSet.biUnion X C₀ (orbitGeneratedSigma Γ P) _ _ (to_countable _) fun c _ ↦
        measurableSet_orbitGeneratedSigma_of_mem ⟨Sum.inr (Sum.inl c), rfl⟩
    have hMC_eq : MC = B ∩ C₀ := by
      ext x
      simp only [MC, mem_iUnion, mem_ofPred_eq, mem_singleton_iff, mem_inter_iff]
      exact ⟨fun ⟨c, hcB, hxc⟩ ↦ ⟨hxc ▸ hcB, hxc ▸ c.2⟩,
        fun ⟨hxB, hxC⟩ ↦ ⟨⟨x, hxC⟩, hxB, rfl⟩⟩
    let M : Set X := (Subtype.val '' MY) ∪ MC
    have hM_meas : MeasurableSet[orbitGeneratedSigma Γ P] M :=
      @MeasurableSet.union X (orbitGeneratedSigma Γ P) _ _ (hlift_orb MY hMY_meas) hMC_meas
    have hae : B =ᵐ[μ] M := by
      rw [← measure_symmDiff_eq_zero_iff]
      have hsub : B ∆ M ⊆ ((B ∩ Xinf) ∆ (Subtype.val '' MY)) ∪ R₀ := by
        intro x hx
        by_cases hx_inf : x ∈ Xinf
        · have hx_notC : x ∉ C₀ := Set.disjoint_left.mp hdisj_Xinf_C₀ hx_inf
          have hx_notMC : x ∉ MC := by rw [hMC_eq]; exact fun h ↦ hx_notC h.2
          left
          rcases hx with ⟨hxB, hxM⟩ | ⟨hxM, hxB⟩
          · exact Or.inl ⟨⟨hxB, hx_inf⟩, fun h ↦ hxM (Or.inl h)⟩
          · exact Or.inr ⟨hxM.resolve_right hx_notMC, fun h ↦ hxB h.1⟩
        · by_cases hxC : x ∈ C₀
          · have hx_notMY : x ∉ (Subtype.val : Y → X) '' MY :=
              fun h ↦ hx_inf (Subtype.coe_image_subset Xinf MY h)
            rcases hx with ⟨hxB, hxM⟩ | ⟨hxM, hxB⟩
            · exact False.elim (hxM (Or.inr (hMC_eq.symm ▸ ⟨hxB, hxC⟩)))
            · have hxBC : x ∈ B ∩ C₀ := hMC_eq ▸ hxM.resolve_left hx_notMY
              exact False.elim (hxB hxBC.1)
          · exact Or.inr fun h ↦ h.elim hx_inf hxC
      exact measure_mono_null hsub (measure_union_null hMY_null hR₀_null)
    exact ⟨M, hM_meas, hae⟩

/-- For any ergodic probability-preserving action of a countable group $\Gamma$ on a standard Borel
probability space $(X, \mu)$, the finite-orbit locus `finiteOrbitSet Γ X` is essentially
countable. -/
theorem isEssentiallyCountable_finiteOrbitSet_of_ergodicSMul {Γ : Type*} [Group Γ] [Countable Γ]
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [MulAction Γ X] [MeasurableConstSMul Γ X] [ErgodicSMul Γ X μ] :
    IsEssentiallyCountable μ (finiteOrbitSet Γ X) := by
  let X₀ : Set X := finiteOrbitSet Γ X
  have hX₀_meas : MeasurableSet X₀ := measurableSet_finiteOrbitSet Γ X
  have herg := (TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant (G := Γ) (μ := μ)).mp
    inferInstance
  rcases eventuallyEmptyOrUniv_iff'.mp (herg X₀ hX₀_meas preimage_smul_finiteOrbitSet)
    with hX₀_empty | hX₀_univ
  · exact .of_measure_zero (ae_eq_empty.mp hX₀_empty)
  · have hX₀_one : μ X₀ = 1 := by
      rw [measure_congr hX₀_univ, measure_univ]
    let F : Setoid X := MulAction.orbitRel Γ X
    let φ : X → ℝ := embeddingReal X
    have hφ_meas : Measurable φ := measurable_embeddingReal X
    have hφ_inj : Injective φ := (measurableEmbedding_embeddingReal X).injective
    let T : Set X := Setoid.minTransversal F φ
    have hT_meas : MeasurableSet T := Setoid.measurableSet_minTransversal F hφ_meas
    let M : Set X := X₀ ∩ T
    have hM_meas : MeasurableSet M := hX₀_meas.inter hT_meas
    have hT_unique : ∀ {t₁ t₂ : X}, t₁ ∈ T → t₂ ∈ T → F t₁ t₂ → t₁ = t₂ := by
      intro t₁ t₂ ht₁ ht₂ hrel
      rw [Setoid.mem_minTransversal_iff] at ht₁ ht₂
      exact hφ_inj (le_antisymm (ht₁ t₂ hrel) (ht₂ t₁ (F.symm hrel)))
    have hX₀_sub : X₀ ⊆ ⋃ γ : Γ, γ • M := by
      intro x hx
      have hfin : (MulAction.orbit Γ x).Finite := mem_finiteOrbitSet_iff.mp hx
      obtain ⟨t, ht_orb, ht_min⟩ := Finset.exists_min_image hfin.toFinset φ
        ⟨x, hfin.mem_toFinset.mpr (MulAction.mem_orbit_self x)⟩
      have hxt : t ∈ MulAction.orbit Γ x := hfin.mem_toFinset.mp ht_orb
      obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp hxt
      have ht_X₀ : γ • x ∈ X₀ := by
        rw [mem_finiteOrbitSet_iff, MulAction.orbit_smul]
        exact hfin
      have ht_T : γ • x ∈ T := by
        rw [Setoid.mem_minTransversal_iff]
        intro y hty
        have hy_orb : y ∈ MulAction.orbit Γ x := by
          rw [← MulAction.orbit_smul γ x]
          exact MulAction.mem_orbit_symm.mp hty
        exact ht_min y (hfin.mem_toFinset.mpr hy_orb)
      exact mem_iUnion.mpr ⟨γ⁻¹, ⟨γ • x, ⟨ht_X₀, ht_T⟩, inv_smul_smul γ x⟩⟩
    have hM_pos : 0 < μ M := by
      by_contra! hle
      have hM0 : μ M = 0 := nonpos_iff_eq_zero.mp hle
      have hU0 : μ (⋃ γ : Γ, γ • M) = 0 :=
        measure_iUnion_null fun γ ↦ by rw [measure_smul, hM0]
      have h10 : μ X₀ = 0 := measure_mono_null hX₀_sub hU0
      exact one_ne_zero (hX₀_one.symm.trans h10)
    have hM_atom : μ.IsAtom M := by
      rw [Measure.isAtom_iff]
      refine ⟨hM_meas, hM_pos, fun B hBM hB ↦ ?_⟩
      let U : Set X := ⋃ γ : Γ, γ • B
      have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun γ ↦ hB.const_smul γ
      have hU_inv : ∀ γ : Γ, (γ • ·) ⁻¹' U = U := by
        intro γ
        simp only [U, preimage_smul, smul_set_iUnion, smul_smul]
        exact (Equiv.mulLeft γ⁻¹).surjective.iUnion_comp (· • B)
      rcases eventuallyEmptyOrUniv_iff'.mp (herg U hU_meas hU_inv) with hU0 | hU1
      · left
        exact measure_mono_null (fun x hx ↦ mem_iUnion.mpr ⟨1, by simpa using hx⟩)
          (ae_eq_empty.mp hU0)
      · right
        have hdisj_UMB : Disjoint U (M \ B) := by
          refine Set.disjoint_left.mpr fun z hzU ⟨hzM, hznotB⟩ ↦ ?_
          obtain ⟨γ, b, hbB, rfl⟩ := mem_iUnion.mp hzU
          have hrel : F (γ • b) b := MulAction.mem_orbit b γ
          have heq : γ • b = b := hT_unique hzM.2 (hBM hbB).2 hrel
          rw [← heq] at hbB
          exact hznotB hbB
        have hdiff_null : μ (M \ B) = 0 :=
          measure_mono_null hdisj_UMB.subset_compl_left (ae_eq_univ.mp hU1)
        have hunion : B ∪ (M \ B) = M := Set.union_sdiff_cancel hBM
        calc μ B = μ (B ∪ (M \ B)) :=
              le_antisymm (measure_mono subset_union_left)
                (le_trans (measure_union_le B (M \ B)) (by rw [hdiff_null, add_zero]))
          _ = μ M := congrArg μ hunion
    obtain ⟨x₀, hx₀⟩ := aemeasurable_id.exists_ae_eq_const_restrict_of_atom
      (measure_ne_top μ M) hM_atom
    have hM_diff_null : μ (M \ {x₀}) = 0 := by
      have hr : (μ.restrict M) {x : X | x ≠ x₀} = 0 := ae_iff.mp hx₀
      have hne_eq : {x : X | x ≠ x₀} = ({x₀} : Set X)ᶜ := rfl
      rw [hne_eq, Measure.restrict_apply (measurableSet_singleton x₀).compl] at hr
      simpa [Set.sdiff_eq, inter_comm] using hr
    refine IsEssentiallyCountable.mono ?_ hX₀_sub
    rw [isEssentiallyCountable_iff_exists_sdiff_null]
    refine ⟨MulAction.orbit Γ x₀, countable_range (· • x₀), ?_⟩
    refine measure_mono_null ?_ (measure_iUnion_null fun γ : Γ ↦ by
      rw [measure_smul (μ := μ) γ (M \ {x₀}), hM_diff_null])
    intro x ⟨hxU, hxnot⟩
    obtain ⟨γ, y, hyM, rfl⟩ := mem_iUnion.mp hxU
    have hy_ne : y ≠ x₀ := fun hyx ↦ hxnot (hyx ▸ MulAction.mem_orbit x₀ γ)
    exact mem_iUnion.mpr ⟨γ, y, ⟨hyM, hy_ne⟩, rfl⟩

/-- Every ergodic probability-preserving action of a countable group $\Gamma$ on a standard Borel
probability space $(X, \mu)$ admits a countable generator. -/
theorem exists_isCountableGenerator_of_ergodicSMul {Γ : Type*} [Group Γ] [Countable Γ]
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [MulAction Γ X] [MeasurableConstSMul Γ X] [ErgodicSMul Γ X μ] :
    ∃ P : Set (Set X), IsCountableGenerator Γ μ P :=
  exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet μ
    (isEssentiallyCountable_finiteOrbitSet_of_ergodicSMul μ)

/-! ### Sharp equivalence for finitely generated groups -/

private theorem countable_of_group_fg (Γ : Type*) [Group Γ] [Group.FG Γ] : Countable Γ := by
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG Γ
  let eval : List S → Γ := fun l ↦ (l.map Subtype.val).prod
  have hsurj : Surjective eval := by
    intro γ
    have hmem : γ ∈ Submonoid.closure (S : Set Γ) := hS ▸ Submonoid.mem_top γ
    refine Submonoid.closure_induction
      (fun s hs ↦ ⟨[⟨s, hs⟩], by simp [eval]⟩)
      ⟨[], by simp [eval]⟩
      (fun a b _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by
        dsimp only [eval] at hl₁ hl₂ ⊢
        rw [List.map_append, List.prod_append, hl₁, hl₂]⟩)
      hmem
  exact hsurj.countable

/-- For a finitely generated group $\Gamma$ acting by probability-preserving transformations on a
standard Borel probability space $(X, \mu)$, the action admits a countable generator if and only if
`finiteOrbitSet Γ X` is essentially countable. -/
theorem exists_isCountableGenerator_iff_isEssentiallyCountable_of_fg {Γ : Type*} [Group Γ]
    [Group.FG Γ] {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] :
    (∃ P : Set (Set X), IsCountableGenerator Γ μ P) ↔
      IsEssentiallyCountable μ (finiteOrbitSet Γ X) := by
  classical
  have _ : Countable Γ := countable_of_group_fg Γ
  refine ⟨?_, exists_isCountableGenerator_of_isEssentiallyCountable_finiteOrbitSet μ⟩
  rintro ⟨P, hP_gen⟩
  obtain ⟨hP_part, hP_approx⟩ := isCountableGenerator_iff_forall_exists_ae_eq.mp hP_gen
  have _ : Countable P := hP_part.countable.to_subtype
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG Γ
  rw [finiteOrbitSet_eq_iUnion_finset]
  refine IsEssentiallyCountable.iUnion fun F : Finset Γ ↦ ?_
  let XF : Set X := {x : X | ∀ γ : Γ, ∃ δ ∈ F, γ • x = δ • x}
  rcases F.eq_empty_or_nonempty with rfl | _
  · have hXF_empty : XF = ∅ := by
      ext x
      simp only [XF, Finset.notMem_empty, false_and, exists_false, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_forall]
      exact ⟨1, not_false⟩
    change IsEssentiallyCountable μ XF
    rw [hXF_empty]
    exact .of_countable countable_empty
  · let W : F → (F → S → F) → Set X := fun δ₀ σ ↦
      {x : X | x = δ₀.1 • x ∧ ∀ (δ : F) (s : S), (s.1 * δ.1) • x = (σ δ s).1 • x}
    have hXF_sub : XF ⊆ ⋃ (δ₀ : F) (σ : F → S → F), W δ₀ σ := by
      intro x hx
      obtain ⟨δ₀, hδ₀F, h1⟩ := hx 1
      rw [one_smul] at h1
      have hstep : ∀ (δ : F) (s : S), ∃ d : F, (s.1 * δ.1) • x = d.1 • x := fun δ s ↦ by
        obtain ⟨d, hdF, hd⟩ := hx (s.1 * δ.1)
        exact ⟨⟨d, hdF⟩, hd⟩
      choose σ hσ using hstep
      exact mem_iUnion.mpr ⟨⟨δ₀, hδ₀F⟩, mem_iUnion.mpr ⟨σ, h1, hσ⟩⟩
    refine IsEssentiallyCountable.mono ?_ hXF_sub
    refine IsEssentiallyCountable.iUnion fun δ₀ : F ↦
      IsEssentiallyCountable.iUnion fun σ : F → S → F ↦ ?_
    have hW_meas : MeasurableSet (W δ₀ σ) := by
      have h1 : MeasurableSet {x : X | x = δ₀.1 • x} :=
        measurableSet_eq_fun measurable_id (measurable_const_smul δ₀.1)
      have h2 : MeasurableSet {x : X | ∀ (δ : F) (s : S), (s.1 * δ.1) • x = (σ δ s).1 • x} := by
        have heq : {x : X | ∀ (δ : F) (s : S), (s.1 * δ.1) • x = (σ δ s).1 • x} =
            ⋂ (δ : F) (s : S), {x : X | (s.1 * δ.1) • x = (σ δ s).1 • x} := by
          ext x
          simp
        rw [heq]
        exact MeasurableSet.iInter fun δ ↦ MeasurableSet.iInter fun s ↦
          measurableSet_eq_fun (measurable_const_smul (s.1 * δ.1))
            (measurable_const_smul (σ δ s).1)
      exact h1.inter h2
    have hunif : ∀ γ : Γ, ∃ δ : F, ∀ x ∈ W δ₀ σ, γ • x = δ.1 • x := by
      have hind : ∀ γ : Γ, ∀ δ : F, ∃ δ' : F, ∀ x ∈ W δ₀ σ, (γ * δ.1) • x = δ'.1 • x := by
        intro γ
        have hmem : γ ∈ Submonoid.closure (S : Set Γ) := hS ▸ Submonoid.mem_top γ
        refine Submonoid.closure_induction
          (fun s hs δ ↦ ⟨σ δ ⟨s, hs⟩, fun x hx ↦ hx.2 δ ⟨s, hs⟩⟩)
          (fun δ ↦ ⟨δ, fun x _ ↦ by rw [one_mul]⟩)
          (fun γ₁ γ₂ _ _ ih₁ ih₂ δ ↦ ?_) hmem
        obtain ⟨δ₁, hδ₁⟩ := ih₂ δ
        obtain ⟨δ₂, hδ₂⟩ := ih₁ δ₁
        refine ⟨δ₂, fun x hx ↦ ?_⟩
        rw [mul_assoc, mul_smul, hδ₁ x hx, ← mul_smul, hδ₂ x hx]
      intro γ
      obtain ⟨δ', hδ'⟩ := hind γ δ₀
      refine ⟨δ', fun x hx ↦ ?_⟩
      calc γ • x = γ • (δ₀.1 • x) := congrArg (γ • ·) hx.1
        _ = (γ * δ₀.1) • x := (mul_smul γ δ₀.1 x).symm
        _ = δ'.1 • x := hδ' x hx
    let partOf : X → P := fun x ↦
      ⟨(hP_part.existsUnique_mem x).exists.choose,
        (hP_part.existsUnique_mem x).exists.choose_spec.1⟩
    have hpartOf_mem : ∀ x : X, x ∈ (partOf x).1 := fun x ↦
      (hP_part.existsUnique_mem x).exists.choose_spec.2
    let Q : (F → P) → Set X := fun u ↦ W δ₀ σ ∩ ⋂ δ : F, (δ.1 • ·) ⁻¹' (u δ).1
    have hQ_meas : ∀ u : F → P, MeasurableSet (Q u) := fun u ↦
      hW_meas.inter (MeasurableSet.iInter fun δ ↦
        (hP_part.measurableSet (u δ).2).preimage (measurable_const_smul δ.1))
    have hW_eq_Q : W δ₀ σ = ⋃ u : F → P, Q u := by
      refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun _ ↦ inter_subset_left)
      exact mem_iUnion.mpr ⟨fun δ ↦ partOf (δ.1 • x), hx,
        mem_iInter.mpr fun δ ↦ hpartOf_mem (δ.1 • x)⟩
    have horb_dichot : ∀ (M : Set X), MeasurableSet[orbitGeneratedSigma Γ P] M →
        ∀ u : F → P, Q u ⊆ M ∨ Disjoint (Q u) M := by
      intro M hM
      rw [orbitGeneratedSigma_def] at hM
      induction M, hM using MeasurableSpace.generateFrom_induction with
      | hC t ht _ =>
        obtain ⟨γ, A, hAP, rfl⟩ := ht
        intro u
        obtain ⟨δ, hδ⟩ := hunif γ
        by_cases heqA : (u δ).1 = A
        · left
          intro x hx
          have hxW : x ∈ W δ₀ σ := hx.1
          have hxδ : δ.1 • x ∈ (u δ).1 := mem_iInter.mp hx.2 δ
          change γ • x ∈ A
          rw [hδ x hxW, ← heqA]
          exact hxδ
        · right
          refine Set.disjoint_left.mpr fun x hx hxA ↦ ?_
          have hxW : x ∈ W δ₀ σ := hx.1
          have hxδ : δ.1 • x ∈ (u δ).1 := mem_iInter.mp hx.2 δ
          change γ • x ∈ A at hxA
          rw [hδ x hxW] at hxA
          exact Set.disjoint_left.mp (hP_part.pairwiseDisjoint (u δ).2 hAP heqA) hxδ hxA
      | empty => exact fun u ↦ Or.inr (disjoint_empty (Q u))
      | compl t _ ih =>
        intro u
        rcases ih u with hsub | hdisj
        · exact Or.inr (disjoint_compl_right.mono_left hsub)
        · exact Or.inl hdisj.subset_compl_right
      | iUnion f _ ih =>
        intro u
        by_cases hex : ∃ n : ℕ, Q u ⊆ f n
        · obtain ⟨n, hn⟩ := hex
          exact Or.inl (hn.trans (subset_iUnion f n))
        · push Not at hex
          exact Or.inr (disjoint_iUnion_right.mpr fun n ↦ (ih n u).resolve_left (hex n))
    rw [hW_eq_Q]
    refine IsEssentiallyCountable.iUnion fun u : F → P ↦ ?_
    by_cases hQ_pos : 0 < μ (Q u)
    · have hQ_atom : μ.IsAtom (Q u) := by
        rw [Measure.isAtom_iff]
        refine ⟨hQ_meas u, hQ_pos, fun B hBQ hB ↦ ?_⟩
        obtain ⟨M, hM_meas, hBM_ae⟩ := hP_approx B hB
        have hinter_ae : (B ∩ Q u : Set X) =ᵐ[μ] (M ∩ Q u : Set X) :=
          hBM_ae.inter (by rfl)
        rw [inter_eq_left.mpr hBQ] at hinter_ae
        rcases horb_dichot M hM_meas u with hsub | hdisj
        · right
          rw [inter_eq_right.mpr hsub] at hinter_ae
          exact measure_congr hinter_ae
        · left
          rw [hdisj.symm.eq_bot] at hinter_ae
          simpa using measure_congr hinter_ae
      obtain ⟨x_u, hx_u⟩ := aemeasurable_id.exists_ae_eq_const_restrict_of_atom
        (measure_ne_top μ (Q u)) hQ_atom
      rw [isEssentiallyCountable_iff_exists_sdiff_null]
      refine ⟨{x_u}, countable_singleton x_u, ?_⟩
      have hr : (μ.restrict (Q u)) {x : X | x ≠ x_u} = 0 := ae_iff.mp hx_u
      have hne_eq : {x : X | x ≠ x_u} = ({x_u} : Set X)ᶜ := rfl
      rw [hne_eq, Measure.restrict_apply (measurableSet_singleton x_u).compl] at hr
      simpa [Set.sdiff_eq, inter_comm] using hr
    · exact .of_measure_zero (nonpos_iff_eq_zero.mp (not_lt.mp hQ_pos))

/-! ### Counterexample for infinitely generated countable groups -/

/-- The countable infinitely generated Boolean group
$\Gamma = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, viewed multiplicatively. -/
abbrev CounterexampleGroup : Type := Multiplicative (ℕ →₀ ZMod 2)

/-- Product Cantor probability carrier $\{0, 1\}^{\mathbb{N}} \times \{0, 1\}$ for the
infinitely generated countable-generator counterexample. -/
abbrev CounterexampleSpace : Type := (ℕ → Bool) × Bool

/-- Product fair-coin probability measure on `CounterexampleSpace`. -/
noncomputable def counterexampleMeasure : Measure CounterexampleSpace :=
  MeasureTheory.fairCoinMeasure.prod MeasureTheory.fairCoinBit

/-- Parity functional $\sum_{n \in \mathbb{N}} y_n f_n \in \mathbb{Z}/2\mathbb{Z}$ for
$y \in \{0, 1\}^{\mathbb{N}}$ and finitely supported
$f : \mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$. -/
def paritySum (y : ℕ → Bool) (f : ℕ →₀ ZMod 2) : ZMod 2 :=
  f.sum fun n a ↦ if y n then a else 0

private theorem paritySum_zero (y : ℕ → Bool) : paritySum y 0 = 0 :=
  Finsupp.sum_zero_index

private theorem paritySum_add (y : ℕ → Bool) (f₁ f₂ : ℕ →₀ ZMod 2) :
    paritySum y (f₁ + f₂) = paritySum y f₁ + paritySum y f₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)

private theorem paritySum_single (y : ℕ → Bool) (n : ℕ) (a : ZMod 2) :
    paritySum y (Finsupp.single n a) = if y n then a else 0 :=
  Finsupp.sum_single_index (by simp)

/-- Flip a Boolean bit `b` according to a parity bit `z : ZMod 2`. -/
def zmod2Flip (z : ZMod 2) (b : Bool) : Bool :=
  xor (z == 1) b

private theorem zmod2Flip_zero (b : Bool) : zmod2Flip 0 b = b := by
  cases b <;> decide

private theorem zmod2Flip_add (z₁ z₂ : ZMod 2) (b : Bool) :
    zmod2Flip (z₁ + z₂) b = zmod2Flip z₁ (zmod2Flip z₂ b) := by
  fin_cases z₁ <;> fin_cases z₂ <;> cases b <;> decide

instance instMulActionCounterexample : MulAction CounterexampleGroup CounterexampleSpace where
  smul γ p := (p.1, zmod2Flip (paritySum p.1 (Multiplicative.toAdd γ)) p.2)
  one_smul p := Prod.ext rfl (by
    change zmod2Flip (paritySum p.1 (Multiplicative.toAdd 1)) p.2 = p.2
    rw [toAdd_one, paritySum_zero, zmod2Flip_zero])
  mul_smul γ₁ γ₂ p := Prod.ext rfl (by
    change zmod2Flip (paritySum p.1 (Multiplicative.toAdd (γ₁ * γ₂))) p.2 =
      zmod2Flip (paritySum p.1 (Multiplicative.toAdd γ₁))
        (zmod2Flip (paritySum p.1 (Multiplicative.toAdd γ₂)) p.2)
    rw [toAdd_mul, paritySum_add, zmod2Flip_add])

private theorem measurable_parityBit (f : ℕ →₀ ZMod 2) :
    Measurable (fun y : ℕ → Bool ↦ (paritySum y f == (1 : ZMod 2))) := by
  let g : (f.support → Bool) → Bool :=
    fun u ↦ ((∑ i : f.support, if u i then f i.1 else 0) == (1 : ZMod 2))
  have heq : (fun y : ℕ → Bool ↦ (paritySum y f == (1 : ZMod 2))) = g ∘ f.support.restrict := by
    ext y
    dsimp only [g, Function.comp_apply, paritySum, Finsupp.sum, Finset.restrict]
    rw [← Finset.sum_coe_sort f.support (fun n ↦ if y n then f n else 0)]
    rfl
  rw [heq]
  exact (measurable_of_countable g).comp (Finset.measurable_restrict f.support)

instance instMeasurableConstSMulCounterexample :
    MeasurableConstSMul CounterexampleGroup CounterexampleSpace where
  measurable_const_smul γ := by
    refine measurable_fst.prodMk ?_
    let hBool : Bool × Bool → Bool := fun q ↦ xor q.1 q.2
    exact (measurable_of_countable hBool).comp
      (((measurable_parityBit (Multiplicative.toAdd γ)).comp measurable_fst).prodMk measurable_snd)

private theorem fairCoinBit_preimage_xor (c : Bool) (B : Set Bool) :
    MeasureTheory.fairCoinBit ((fun b : Bool ↦ xor c b) ⁻¹' B) =
      MeasureTheory.fairCoinBit B := by
  have hmap : Measure.map (fun b : Bool ↦ xor c b) MeasureTheory.fairCoinBit =
      MeasureTheory.fairCoinBit := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
    have hpre : (fun x : Bool ↦ xor c x) ⁻¹' {b} = {xor c b} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      cases c <;> cases b <;> cases x <;> decide
    rw [hpre, MeasureTheory.fairCoinBit_singleton, MeasureTheory.fairCoinBit_singleton]
  have happ := congrArg (· B) hmap
  rwa [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete (s := B))] at happ

instance instIsProbabilityMeasureCounterexample :
    IsProbabilityMeasure counterexampleMeasure := by
  unfold counterexampleMeasure
  infer_instance

instance instSMulInvariantMeasureCounterexample :
    SMulInvariantMeasure CounterexampleGroup CounterexampleSpace counterexampleMeasure where
  measure_preimage_smul γ S hS := by
    let φ : (ℕ → Bool) → Bool := fun y ↦ (paritySum y (Multiplicative.toAdd γ) == (1 : ZMod 2))
    have hpre_meas : MeasurableSet ((γ • ·) ⁻¹' S) := hS.preimage (measurable_const_smul γ)
    unfold counterexampleMeasure
    rw [Measure.prod_apply hpre_meas, Measure.prod_apply hS]
    refine lintegral_congr fun y ↦ ?_
    have hsec : Prod.mk y ⁻¹' ((γ • ·) ⁻¹' S) =
        (fun b : Bool ↦ xor (φ y) b) ⁻¹' (Prod.mk y ⁻¹' S) := rfl
    rw [hsec, fairCoinBit_preimage_xor]

instance instNullSingletonClassCounterexample :
    NullSingletonClass counterexampleMeasure where
  measure_singleton p := by
    unfold counterexampleMeasure
    have hsing : ({p} : Set CounterexampleSpace) = ({p.1} : Set (ℕ → Bool)) ×ˢ ({p.2} : Set Bool) :=
      Set.singleton_prod_singleton.symm
    rw [hsing, Measure.prod_prod, measure_singleton p.1, zero_mul]

/-- The two-element clopen partition of `CounterexampleSpace` recording the second coordinate. -/
def counterexamplePartition : Set (Set CounterexampleSpace) :=
  {Prod.snd ⁻¹' {false}, Prod.snd ⁻¹' {true}}

/-- Counterexample showing that `[Group.FG Γ]` cannot be omitted from the necessity direction of
`exists_isCountableGenerator_iff_isEssentiallyCountable_of_fg`: on `CounterexampleSpace` with
`counterexampleMeasure`, the countable group `CounterexampleGroup` is not finitely generated, every
orbit is finite of cardinality at most $2$ (`finiteOrbitSet = Set.univ`), `finiteOrbitSet` is not
essentially countable, and yet the $2$-element clopen partition `counterexamplePartition` generates
the full Borel $\sigma$-algebra on the nose (hence is a countable generator). -/
theorem countableGenerator_not_isEssentiallyCountable_counterexample :
    ¬ Group.FG CounterexampleGroup ∧
    (∀ p : CounterexampleSpace, (MulAction.orbit CounterexampleGroup p).ncard ≤ 2) ∧
    finiteOrbitSet CounterexampleGroup CounterexampleSpace = Set.univ ∧
    ¬ IsEssentiallyCountable counterexampleMeasure
      (finiteOrbitSet CounterexampleGroup CounterexampleSpace) ∧
    orbitGeneratedSigma CounterexampleGroup counterexamplePartition =
      (inferInstance : MeasurableSpace CounterexampleSpace) ∧
    IsCountableGenerator CounterexampleGroup counterexampleMeasure counterexamplePartition := by
  have horb_sub : ∀ p : CounterexampleSpace,
      MulAction.orbit CounterexampleGroup p ⊆ ({(p.1, false), (p.1, true)} : Set _) := by
    rintro p _ ⟨γ, rfl⟩
    change (p.1, zmod2Flip (paritySum p.1 (Multiplicative.toAdd γ)) p.2) ∈
      ({(p.1, false), (p.1, true)} : Set CounterexampleSpace)
    cases zmod2Flip (paritySum p.1 (Multiplicative.toAdd γ)) p.2
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton _)
  have hX₀_univ : finiteOrbitSet CounterexampleGroup CounterexampleSpace = Set.univ :=
    eq_univ_of_forall fun p ↦ mem_finiteOrbitSet_iff.mpr
      (((finite_singleton (p.1, true)).insert (p.1, false)).subset (horb_sub p))
  have hP_part : IsCountableMeasurablePartition counterexamplePartition := by
    let f : Bool → Set CounterexampleSpace := fun b ↦ Prod.snd ⁻¹' {b}
    have hrange : Set.range f = counterexamplePartition := by
      ext S
      simp only [f, mem_range, Bool.exists_bool, counterexamplePartition, mem_insert_iff,
        mem_singleton_iff]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    rw [← hrange]
    refine isCountableMeasurablePartition_range
      (fun b ↦ (measurableSet_singleton b).preimage measurable_snd)
      (fun b₁ b₂ hne ↦ (Set.disjoint_singleton.mpr hne).preimage Prod.snd) ?_
    ext p
    simp [f]
  have horb_sigma : orbitGeneratedSigma CounterexampleGroup counterexamplePartition =
      (inferInstance : MeasurableSpace CounterexampleSpace) := by
    refine le_antisymm (orbitGeneratedSigma_le fun _ hA ↦ hP_part.measurableSet hA) ?_
    have hmF : MeasurableSet[orbitGeneratedSigma CounterexampleGroup counterexamplePartition]
        (Prod.snd ⁻¹' ({false} : Set Bool)) :=
      measurableSet_orbitGeneratedSigma_of_mem (Or.inl rfl)
    have hmT : MeasurableSet[orbitGeneratedSigma CounterexampleGroup counterexamplePartition]
        (Prod.snd ⁻¹' ({true} : Set Bool)) :=
      measurableSet_orbitGeneratedSigma_of_mem (Or.inr (mem_singleton _))
    have hsnd_meas : @Measurable CounterexampleSpace Bool
        (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ Prod.snd := by
      intro B _
      have hB : (Prod.snd : CounterexampleSpace → Bool) ⁻¹' B =
          ⋃ b ∈ B, (Prod.snd : CounterexampleSpace → Bool) ⁻¹' ({b} : Set Bool) := by
        ext p
        simp
      rw [hB]
      exact @MeasurableSet.biUnion CounterexampleSpace Bool
        (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ _ (to_countable B)
        fun b _ ↦ by cases b; exacts [hmF, hmT]
    have hfst_meas : @Measurable CounterexampleSpace (ℕ → Bool)
        (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ Prod.fst := by
      refine @measurable_pi_iff CounterexampleSpace ℕ (fun _ ↦ Bool)
        (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ _ |>.mpr fun n ↦ ?_
      let γn : CounterexampleGroup := Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2))
      have htrue_eq : (fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' ({true} : Set Bool) =
          (((γn • ·) ⁻¹' (Prod.snd ⁻¹' {true})) ∩ (Prod.snd ⁻¹' {false})) ∪
          (((γn • ·) ⁻¹' (Prod.snd ⁻¹' {false})) ∩ (Prod.snd ⁻¹' {true})) := by
        ext ⟨y, b⟩
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff]
        change y n = true ↔
          (zmod2Flip (paritySum y (Finsupp.single n 1)) b = true ∧ b = false) ∨
          (zmod2Flip (paritySum y (Finsupp.single n 1)) b = false ∧ b = true)
        rw [paritySum_single]
        cases hy : y n <;> cases b <;> decide
      have hm_true : MeasurableSet[orbitGeneratedSigma CounterexampleGroup counterexamplePartition]
          ((fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' ({true} : Set Bool)) := by
        rw [htrue_eq]
        exact @MeasurableSet.union CounterexampleSpace
          (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ _
          (@MeasurableSet.inter CounterexampleSpace
            (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ _
            (measurableSet_orbitGeneratedSigma_preimage γn (Or.inr (mem_singleton _))) hmF)
          (@MeasurableSet.inter CounterexampleSpace
            (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ _
            (measurableSet_orbitGeneratedSigma_preimage γn (Or.inl rfl)) hmT)
      have hm_false :
          MeasurableSet[orbitGeneratedSigma CounterexampleGroup counterexamplePartition]
            ((fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' ({false} : Set Bool)) := by
        have hcompl : (fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' ({false} : Set Bool) =
            ((fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' ({true} : Set Bool))ᶜ := by
          ext p
          cases p.1 n <;> simp
        rw [hcompl]
        exact hm_true.compl
      intro B _
      have hB : (fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' B =
          ⋃ b ∈ B, (fun p : CounterexampleSpace ↦ p.1 n) ⁻¹' ({b} : Set Bool) := by
        ext p
        simp
      rw [hB]
      exact @MeasurableSet.biUnion CounterexampleSpace Bool
        (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) _ _ (to_countable B)
        fun b _ ↦ by cases b; exacts [hm_false, hm_true]
    intro S hS
    exact @Measurable.prodMk CounterexampleSpace
      (orbitGeneratedSigma CounterexampleGroup counterexamplePartition) (ℕ → Bool) Bool _ _
      Prod.fst Prod.snd hfst_meas hsnd_meas S hS
  refine ⟨?_, ?_, hX₀_univ, ?_, horb_sigma, ?_⟩
  · intro hfg
    have _ : AddMonoid.FG (ℕ →₀ ZMod 2) := isMulFG_multiplicative_iff.mp hfg
    obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG (ℕ →₀ ZMod 2)
    let U : Finset ℕ := S.biUnion Finsupp.support
    have hsupp : ∀ f : ℕ →₀ ZMod 2, f.support ⊆ U := by
      intro f
      have hmem : f ∈ AddSubmonoid.closure (S : Set (ℕ →₀ ZMod 2)) := hS ▸ AddSubmonoid.mem_top f
      refine AddSubmonoid.closure_induction
        (fun s hs ↦ Finset.subset_biUnion_of_mem Finsupp.support hs)
        (by simp)
        (fun f₁ f₂ _ _ hf₁ hf₂ ↦ Finsupp.support_add.trans (Finset.union_subset hf₁ hf₂)) hmem
    let n₀ : ℕ := U.sup id + 1
    have hn₀_not : n₀ ∉ U := fun h ↦ by
      have hle : n₀ ≤ U.sup id := Finset.le_sup (f := id) h
      omega
    have hn₀_mem : n₀ ∈ (Finsupp.single n₀ (1 : ZMod 2)).support :=
      Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
    exact hn₀_not (hsupp _ hn₀_mem)
  · intro p
    calc (MulAction.orbit CounterexampleGroup p).ncard
        ≤ ({(p.1, false), (p.1, true)} : Set CounterexampleSpace).ncard :=
          Set.ncard_le_ncard (horb_sub p) ((finite_singleton (p.1, true)).insert (p.1, false))
      _ ≤ ({(p.1, true)} : Set CounterexampleSpace).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 2 := by simp [Set.ncard_singleton]
  · rw [hX₀_univ, isEssentiallyCountable_iff]
    rintro ⟨C, N, hC_cnt, hN_null, huniv⟩
    have hC_null : counterexampleMeasure C = 0 := hC_cnt.measure_zero counterexampleMeasure
    have h1 : counterexampleMeasure Set.univ = 0 := by
      rw [huniv]
      exact measure_union_null hC_null hN_null
    rw [measure_univ] at h1
    exact one_ne_zero h1
  · rw [isCountableGenerator_iff, horb_sigma, MeasureTheory.augmentSigma_self]
    exact ⟨hP_part, rfl⟩

/-! ### Instantiation on the infinite Bernoulli shift over $\mathbb{Z}$ -/

/-- Almost every configuration of the fair-coin Bernoulli shift over $\mathbb{Z}$ has an infinite
orbit under the left shift action. -/
theorem ae_infinite_orbit_bernoulliShift_int_fairCoinBit :
    ∀ᵐ ω ∂MulAction.BernoulliShift.measure (Multiplicative ℤ) MeasureTheory.fairCoinBit,
      (MulAction.orbit (Multiplicative ℤ) ω).Infinite := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  let G := Multiplicative ℤ
  let Ω := MulAction.BernoulliShift G Bool
  let μB : Measure Ω := MulAction.BernoulliShift.measure G MeasureTheory.fairCoinBit
  have h0 : 0 < MeasureTheory.fairCoinBit ({true} : Set Bool) := by
    rw [MeasureTheory.fairCoinBit_singleton]
    norm_num
  have h1 : MeasureTheory.fairCoinBit ({true} : Set Bool) < 1 := by
    rw [MeasureTheory.fairCoinBit_singleton]
    norm_num
  have hfree : ∀ g : {g : G // g ≠ 1}, ∀ᵐ ω ∂μB, g.1 • ω ≠ ω := by
    intro g
    rw [ae_iff]
    push Not
    exact MulAction.BernoulliShift.measure_fixedBy_eq_zero_of_exists_measure_lt_one
      MeasureTheory.fairCoinBit (measurableSet_singleton true) h0 h1 g.2
  refine (ae_all_iff.mpr hfree).mono fun ω hω ↦ ?_
  have hinj : Injective (fun g : G ↦ g • ω) := by
    intro g₁ g₂ heq
    have heq' : g₁ • ω = g₂ • ω := heq
    by_contra hne
    have hne1 : g₂⁻¹ * g₁ ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h).symm
    refine hω ⟨g₂⁻¹ * g₁, hne1⟩ ?_
    rw [mul_smul, heq', inv_smul_smul]
  exact infinite_range_of_injective hinj

/-- The infinite fair-coin Bernoulli shift over $\mathbb{Z}$ admits a countable generator (both via
almost surely infinite orbits and via ergodicity). -/
theorem exists_isCountableGenerator_bernoulliShift_int_fairCoinBit :
    ∃ P : Set (Set (MulAction.BernoulliShift (Multiplicative ℤ) Bool)),
      IsCountableGenerator (Multiplicative ℤ)
        (MulAction.BernoulliShift.measure (Multiplicative ℤ) MeasureTheory.fairCoinBit) P := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  exact exists_isCountableGenerator_of_ae_infinite_orbit
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) MeasureTheory.fairCoinBit)
    ae_infinite_orbit_bernoulliShift_int_fairCoinBit

/-- Ergodic instantiation of `exists_isCountableGenerator_of_ergodicSMul` on the infinite fair-coin
Bernoulli shift over $\mathbb{Z}$. -/
theorem exists_isCountableGenerator_bernoulliShift_int_fairCoinBit_of_ergodic :
    ∃ P : Set (Set (MulAction.BernoulliShift (Multiplicative ℤ) Bool)),
      IsCountableGenerator (Multiplicative ℤ)
        (MulAction.BernoulliShift.measure (Multiplicative ℤ) MeasureTheory.fairCoinBit) P := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  exact exists_isCountableGenerator_of_ergodicSMul
    (MulAction.BernoulliShift.measure (Multiplicative ℤ) MeasureTheory.fairCoinBit)

end Papers.arxiv_2410_18488
