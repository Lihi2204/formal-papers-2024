module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.TailZeroOne
public import Papers.arxiv_2404_01733.IntervalFarah
public import Papers.arxiv_2404_01733.Prerequisite
import PaperLib.SetTheory.Descriptive.SuslinBaire
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.Topology.Instances.CantorSpace

/-!
# Section 5 (Part 1): Ideals of Subsets Avoiding $c_0$ and $\ell_1$

This module formalizes the first half of Section 5 (`ZOO-fin.tex:801–871`) of *The zoo of
combinatorial Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Definitions and general ideal structure (`ZOO-fin.tex:803–811, 830–836`)**:
   - `noC0Ideal ℱ` ($\mathcal{H}(\mathcal{F}, \neg c_0)$) and `noL1Ideal ℱ`
     ($\mathcal{H}(\mathcal{F}, \neg \ell_1)$);
   - Hereditariness, finite-subset containment, union closure (`union_mem_noC0Ideal`,
     `union_mem_noL1Ideal`), compactness characterization
     `isCantorCompact_iff_noC0Ideal_eq_finiteSubsets`, `EXH = FIN` characterization
     `mem_noC0Ideal_iff_exh_eq_fin`, ambient-projection characterization
     `mem_noC0Ideal_iff_forall_coordProj`, and compactness/closure characterizations of
     `noL1Ideal` (`mem_noL1Ideal_iff_isCantorCompact`,
     `noL1Ideal_eq_compl_superset_infinite_cantorClosure`).
2. **Coanalyticity and Oxtoby $0$-$1$ dichotomies (`ZOO-fin.tex:810–839`)**:
   - Coanalyticity ($\boldsymbol{\Pi}^1_1$) of both ideals (`isProjectivePi_one_noC0Ideal`,
     `isProjectivePi_one_noL1Ideal`);
   - **Proposition 5.1 (`\label{thm:no c0}`, `ZOO-fin.tex:813–828`)**: `tfae_noC0Ideal`, and its
     $\ell_1$ analogue (`ZOO-fin.tex:838`) `tfae_noL1Ideal`.
3. **Interval Farah ideals (`ZOO-fin.tex:841–871`)**:
   - `noL1Ideal_intervalFarahFamily_eq_finiteSubsets` (`ZOO-fin.tex:847`);
   - **Proposition 5.2 (`\label{Fhtilde}`, `ZOO-fin.tex:849–871`)**:
     `noC0Ideal_intervalFarahFamily_eq` and `isCantorFSigma_noC0Ideal_intervalFarahFamily`.

## Main declarations

- `Papers.arxiv_2404_01733.noC0Ideal`, `Papers.arxiv_2404_01733.noL1Ideal`
- `Papers.arxiv_2404_01733.isCantorCompact_iff_noC0Ideal_eq_finiteSubsets`
- `Papers.arxiv_2404_01733.mem_noC0Ideal_iff_exh_eq_fin`
- `Papers.arxiv_2404_01733.isProjectivePi_one_noC0Ideal`,
  `Papers.arxiv_2404_01733.isProjectivePi_one_noL1Ideal`
- `Papers.arxiv_2404_01733.tfae_noC0Ideal`, `Papers.arxiv_2404_01733.tfae_noL1Ideal`
- `Papers.arxiv_2404_01733.noL1Ideal_intervalFarahFamily_eq_finiteSubsets`
- `Papers.arxiv_2404_01733.noC0Ideal_intervalFarahFamily_eq`,
  `Papers.arxiv_2404_01733.isCantorFSigma_noC0Ideal_intervalFarahFamily`

## Source correspondence

- `ZOO-fin.tex`, lines 801–871 (`arXiv:2404.01733`).

## Formalization Notes

None in `ZOO-fin.tex:801–871`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Definitions and Basic Ideal Structure (`ZOO-fin.tex:803–809, 830–836`) -/

section BasicIdeals

/-- **$\mathcal{H}(\mathcal{F}, \neg c_0)$ (`ZOO-fin.tex:804`)**: subsets $H \subseteq \Omega$ for
which $X_{\mathcal{F} \upharpoonright H}$ contains no isomorphic copy of $c_0$. -/
def noC0Ideal {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ] : Set (Set Ω) :=
  {H : Set Ω | ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (restrictFamily ℱ H))}

theorem noC0Ideal_def {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ] :
    noC0Ideal ℱ =
      {H : Set Ω | ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (restrictFamily ℱ H))} := by
  rfl

@[simp]
theorem mem_noC0Ideal_iff {Ω : Type*} {ℱ : Set (Set Ω)} [IsHereditary ℱ] [IsCover ℱ]
    {H : Set Ω} :
    H ∈ noC0Ideal ℱ ↔
      ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (restrictFamily ℱ H)) := by
  rfl

/-- **$\mathcal{H}(\mathcal{F}, \neg \ell_1)$ (`ZOO-fin.tex:805, 832`)**: subsets
$H \subseteq \Omega$ for which $X_{\mathcal{F} \upharpoonright H}$ contains no isomorphic copy of
$\ell_1$. -/
def noL1Ideal {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ] : Set (Set Ω) :=
  {H : Set Ω | ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace (restrictFamily ℱ H))}

theorem noL1Ideal_def {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ] :
    noL1Ideal ℱ =
      {H : Set Ω | ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace (restrictFamily ℱ H))} := by
  rfl

@[simp]
theorem mem_noL1Ideal_iff {Ω : Type*} {ℱ : Set (Set Ω)} [IsHereditary ℱ] [IsCover ℱ]
    {H : Set Ω} :
    H ∈ noL1Ideal ℱ ↔
      ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace (restrictFamily ℱ H)) := by
  rfl

/-- Congruence linear isometry equivalence `CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟` for equal covers. -/
def CombSpace.congrEq {Ω : Type*} {𝒞 𝒟 : Set (Set Ω)} [IsCover 𝒞] [IsCover 𝒟] (h : 𝒞 = 𝒟) :
    CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟 := by
  subst h
  exact LinearIsometryEquiv.refl ℝ (CombSpace 𝒞)

/-- Linear isometric inclusion $X_{\mathcal{F} \upharpoonright A} \hookrightarrow
X_{\mathcal{F} \upharpoonright B}$ for $A \subseteq B \subseteq \Omega$. -/
def CombSpace.restrictMonoLI {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] {A B : Set Ω}
    (hAB : A ⊆ B) :
    CombSpace (restrictFamily ℱ A) →ₗᵢ[ℝ] CombSpace (restrictFamily ℱ B) := by
  let S : Set B := {z : B | z.1 ∈ A}
  let eqv : A ≃ S :=
    { toFun := fun a ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfam : reindexFamily eqv (restrictFamily (restrictFamily ℱ B) S) = restrictFamily ℱ A := by
    ext E
    rw [mem_reindexFamily_iff, mem_restrictFamily_iff, mem_restrictFamily_iff,
      mem_restrictFamily_iff]
    have himg : Subtype.val '' (Subtype.val '' (eqv '' E)) = Subtype.val '' E := by
      ext k
      constructor
      · rintro ⟨_, ⟨_, ⟨a, haE, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, haE, rfl⟩
      · rintro ⟨a, haE, rfl⟩
        exact ⟨⟨a.1, hAB a.2⟩, ⟨⟨⟨a.1, hAB a.2⟩, a.2⟩, ⟨a, haE, rfl⟩, rfl⟩, rfl⟩
    rw [himg]
  exact (CombSpace.restrictLI (restrictFamily ℱ B) S).comp
    ((CombSpace.reindexLinearIsometryEquiv eqv
      (restrictFamily (restrictFamily ℱ B) S)).toLinearIsometry.comp
      (CombSpace.congrEq hfam.symm).toLinearIsometry)

theorem subset_mem_noC0Ideal {Ω : Type*} {ℱ : Set (Set Ω)} [IsFHC ℱ] {A B : Set Ω}
    (hAB : A ⊆ B) (hB : B ∈ noC0Ideal ℱ) : A ∈ noC0Ideal ℱ := fun hcopy ↦
  hB (hcopy.trans ⟨(CombSpace.restrictMonoLI ℱ hAB).toContinuousLinearMap, 1, zero_lt_one,
    fun _ ↦ by simp⟩)

theorem subset_mem_noL1Ideal {Ω : Type*} {ℱ : Set (Set Ω)} [IsFHC ℱ] {A B : Set Ω}
    (hAB : A ⊆ B) (hB : B ∈ noL1Ideal ℱ) : A ∈ noL1Ideal ℱ := fun hcopy ↦
  hB (hcopy.trans ⟨(CombSpace.restrictMonoLI ℱ hAB).toContinuousLinearMap, 1, zero_lt_one,
    fun _ ↦ by simp⟩)

theorem finiteDimensional_combSpace_of_finite {X : Type*} [Finite X] (𝒢 : Set (Set X)) :
    FiniteDimensional ℝ (CombSpace 𝒢) := by
  let L : CombSpace 𝒢 →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun v ↦ v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective L fun _ _ huv ↦ CombSpace.ext huv

private theorem not_containsCopy_zeroAtInfty_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) E := by
  intro hcopy
  obtain ⟨M, _, ⟨eM⟩⟩ := NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv.mp hcopy
  have : Module.Finite ℝ C₀(ℕ, ℝ) := Module.Finite.equiv eM.toLinearEquiv
  let v : ℕ → C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h1 := congrArg (fun f : C₀(ℕ, ℝ) ↦ f i) hc
    simp only [v, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hji
      have hij : i ≠ j := hji.symm
      simp [ZeroAtInftyContinuousMap.single_apply, hij]
    · intro hni; exact (hni hi).elim
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (v := v) hli

private theorem not_containsCopy_lp_one_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) E := by
  intro hcopy
  obtain ⟨M, _, ⟨eM⟩⟩ := NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv.mp hcopy
  have : Module.Finite ℝ ℓ^1(ℕ, ℝ) := Module.Finite.equiv eM.toLinearEquiv
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
    (v := fun n : ℕ ↦ lp.single (1 : ℝ≥0∞) n (1 : ℝ))
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 1))

theorem finite_mem_noC0Ideal {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ]
    {H : Set Ω} (hH : H.Finite) : H ∈ noC0Ideal ℱ := by
  have : Finite H := hH.to_subtype
  have : FiniteDimensional ℝ (CombSpace (restrictFamily ℱ H)) :=
    finiteDimensional_combSpace_of_finite (restrictFamily ℱ H)
  exact not_containsCopy_zeroAtInfty_of_finiteDimensional

theorem finite_mem_noL1Ideal {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ]
    {H : Set Ω} (hH : H.Finite) : H ∈ noL1Ideal ℱ := by
  have : Finite H := hH.to_subtype
  have : FiniteDimensional ℝ (CombSpace (restrictFamily ℱ H)) :=
    finiteDimensional_combSpace_of_finite (restrictFamily ℱ H)
  exact not_containsCopy_lp_one_of_finiteDimensional

theorem empty_mem_noC0Ideal {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ] :
    ∅ ∈ noC0Ideal ℱ :=
  finite_mem_noC0Ideal ℱ finite_empty

theorem empty_mem_noL1Ideal {Ω : Type*} (ℱ : Set (Set Ω)) [IsHereditary ℱ] [IsCover ℱ] :
    ∅ ∈ noL1Ideal ℱ :=
  finite_mem_noL1Ideal ℱ finite_empty

theorem univ_mem_noC0Ideal_iff {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    univ ∈ noC0Ideal ℱ ↔ ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) := by
  let eqv : (univ : Set Ω) ≃ Ω := Equiv.Set.univ Ω
  have hfam : reindexFamily eqv ℱ = restrictFamily ℱ univ := by
    ext E
    rw [mem_reindexFamily_iff, mem_restrictFamily_iff]
    rfl
  let iso : CombSpace (restrictFamily ℱ univ) ≃L[ℝ] CombSpace ℱ :=
    (CombSpace.congrEq hfam.symm).toContinuousLinearEquiv.trans
      (CombSpace.reindexLinearIsometryEquiv eqv ℱ).toContinuousLinearEquiv
  rw [mem_noC0Ideal_iff]
  exact not_congr (NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ)) iso)

theorem univ_mem_noL1Ideal_iff {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    univ ∈ noL1Ideal ℱ ↔ ¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ) := by
  let eqv : (univ : Set Ω) ≃ Ω := Equiv.Set.univ Ω
  have hfam : reindexFamily eqv ℱ = restrictFamily ℱ univ := by
    ext E
    rw [mem_reindexFamily_iff, mem_restrictFamily_iff]
    rfl
  let iso : CombSpace (restrictFamily ℱ univ) ≃L[ℝ] CombSpace ℱ :=
    (CombSpace.congrEq hfam.symm).toContinuousLinearEquiv.trans
      (CombSpace.reindexLinearIsometryEquiv eqv ℱ).toContinuousLinearEquiv
  rw [mem_noL1Ideal_iff]
  exact not_congr (NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ ℓ^1(ℕ, ℝ)) iso)

end BasicIdeals

/-! ### 2. `EXH = FIN` Characterization, Union Closure, and Compactness
(`ZOO-fin.tex:805–809, 830–836`) -/

section ExhFinAndCompact

/-- General countable-domain equivalence between lack of $c_0$-copies and `EXH(ℱ) = FIN(ℱ)`
(`ZOO-fin.tex:808–809`). -/
theorem not_containsCopy_zeroAtInfty_iff_exh_eq_fin {Ω : Type*} [Countable Ω] (ℱ : Set (Set Ω))
    [IsFHC ℱ] :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) ↔
      {x : Ω → ℝ | IsExhMem ℱ x} = {x : Ω → ℝ | IsFinMem ℱ x} := by
  classical
  rcases finite_or_infinite Ω with hfin | hinf
  · have : Fintype Ω := Fintype.ofFinite Ω
    have : FiniteDimensional ℝ (CombSpace ℱ) := finiteDimensional_combSpace_of_finite ℱ
    refine ⟨fun _ ↦ Subset.antisymm (fun _ hx ↦ hx.isFinMem) fun x _ ↦
      isExhMem_of_finSupp ℱ Finset.univ x (fun k hk ↦ (hk (Finset.mem_univ k)).elim),
      fun _ ↦ not_containsCopy_zeroAtInfty_of_finiteDimensional⟩
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ω)
    let 𝒢 : Set (Set ℕ) := reindexFamily e ℱ
    let iso : CombSpace 𝒢 ≃L[ℝ] CombSpace ℱ :=
      (CombSpace.reindexLinearIsometryEquiv e ℱ).toContinuousLinearEquiv
    have hcopy : ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) ↔
        ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace 𝒢) :=
      not_congr (NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ)) iso).symm
    have htfae : ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace 𝒢) ↔
        {z : ℕ → ℝ | IsExhMem 𝒢 z} = {z : ℕ → ℝ | IsFinMem 𝒢 z} :=
      (tfae_no_zeroAtInfty_boundedlyComplete_exh_eq_fin 𝒢).out 1 3
    rw [hcopy, htfae]
    have hfin_iff (x : Ω → ℝ) : IsFinMem 𝒢 (x ∘ e) ↔ IsFinMem ℱ x := by
      rw [isFinMem_iff, isFinMem_iff, combENorm_comp_equiv e ℱ x]
    have hexh_iff (x : Ω → ℝ) : IsExhMem 𝒢 (x ∘ e) ↔ IsExhMem ℱ x := by
      rw [isExhMem_iff_forall_pos, isExhMem_iff_forall_pos]
      refine forall₂_congr fun ε _ ↦ ⟨fun ⟨E, hE⟩ ↦ ⟨E.map e.toEmbedding, ?_⟩,
        fun ⟨F, hF⟩ ↦ ⟨F.map e.symm.toEmbedding, ?_⟩⟩
      · rw [← combENorm_comp_equiv e ℱ]
        refine (combENorm_mono_pointwise _ fun k ↦ ?_).trans_lt hE
        by_cases hk : k ∈ (E : Set ℕ) <;> simp [hk]
      · have hpt : coordProj ((F.map e.symm.toEmbedding : Finset ℕ) : Set ℕ)ᶜ (x ∘ e) =
            (coordProj (F : Set Ω)ᶜ x) ∘ e := by
          ext k; by_cases hk : e k ∈ (F : Set Ω) <;> simp [hk]
        rwa [hpt, combENorm_comp_equiv]
    refine ⟨fun heq ↦ Subset.antisymm (fun _ hx ↦ hx.isFinMem) fun x hx ↦ ?_,
      fun heq ↦ Subset.antisymm (fun _ hy ↦ hy.isFinMem) fun y hy ↦ ?_⟩
    · have hy_fin : (x ∘ e) ∈ {z : ℕ → ℝ | IsFinMem 𝒢 z} := (hfin_iff x).mpr hx
      rw [← heq] at hy_fin
      exact (hexh_iff x).mp hy_fin
    · let x : Ω → ℝ := y ∘ e.symm
      have hx_comp : x ∘ e = y := by ext k; simp [x]
      have hx_fin : x ∈ {z : Ω → ℝ | IsFinMem ℱ z} := (hfin_iff x).mp (hx_comp ▸ hy)
      rw [← heq] at hx_fin
      exact hx_comp ▸ (hexh_iff x).mpr hx_fin

/-- **`EXH = FIN` presentation of $\mathcal{H}(\mathcal{F}, \neg c_0)$ (`ZOO-fin.tex:809`)**. -/
theorem mem_noC0Ideal_iff_exh_eq_fin {Ω : Type*} [Countable Ω] (ℱ : Set (Set Ω)) [IsFHC ℱ]
    {H : Set Ω} :
    H ∈ noC0Ideal ℱ ↔
      {y : H → ℝ | IsExhMem (restrictFamily ℱ H) y} =
        {y : H → ℝ | IsFinMem (restrictFamily ℱ H) y} :=
  not_containsCopy_zeroAtInfty_iff_exh_eq_fin (restrictFamily ℱ H)

private theorem combENorm_restrictFamily_eq_coordProj {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ]
    (H : Set Ω) (x : Ω → ℝ) :
    combENorm (restrictFamily ℱ H) (fun z : H ↦ x z.1) = combENorm ℱ (coordProj H x) := by
  classical
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hE ↦ IsFHC.finite hE),
    combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
  refine le_antisymm (iSup₂_le fun E hE ↦ ?_) (iSup₂_le fun F hF ↦ ?_)
  · let F : Finset Ω := E.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_mem : (F : Set Ω) ∈ ℱ := by
      have hcoe : (F : Set Ω) = Subtype.val '' (E : Set H) := by ext k; simp [F]
      rw [hcoe]; exact mem_restrictFamily_iff.mp hE
    refine le_iSup₂_of_le F hF_mem (ENNReal.ofReal_le_ofReal ?_)
    have heq : ∑ z ∈ E, |x z.1| = ∑ k ∈ F, |coordProj H x k| := by
      simp only [F, Finset.sum_map, Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [coordProj_apply_of_mem z.2]
    exact heq.le
  · let E : Finset H := F.subtype (· ∈ H)
    have hE_mem : (E : Set H) ∈ restrictFamily ℱ H := by
      rw [mem_restrictFamily_iff]
      refine IsHereditary.subset_mem ?_ hF
      rintro _ ⟨z, hz, rfl⟩
      exact Finset.mem_subtype.mp hz
    refine le_iSup₂_of_le E hE_mem (ENNReal.ofReal_le_ofReal ?_)
    have heq : ∑ k ∈ F, |coordProj H x k| = ∑ z ∈ E, |x z.1| := by
      dsimp only [E]
      symm
      rw [Finset.sum_subtype_eq_sum_filter (f := fun k ↦ |x k|), Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkH : k ∈ H <;> simp [hkH]
    exact heq.le

/-- Ambient coordinate-projection form of `ZOO-fin.tex:809–810`:
$H \in \mathcal{H}(\mathcal{F}, \neg c_0) \iff \forall x \in \mathbb{R}^\Omega,\;
P_H(x) \in \mathrm{FIN}(\mathcal{F}) \Rightarrow P_H(x) \in \mathrm{EXH}(\mathcal{F})$. -/
theorem mem_noC0Ideal_iff_forall_coordProj {Ω : Type*} [Countable Ω] (ℱ : Set (Set Ω)) [IsFHC ℱ]
    {H : Set Ω} :
    H ∈ noC0Ideal ℱ ↔ ∀ x : Ω → ℝ, IsFinMem ℱ (coordProj H x) → IsExhMem ℱ (coordProj H x) := by
  classical
  rw [mem_noC0Ideal_iff_exh_eq_fin]
  have hexh_iff (x : Ω → ℝ) :
      IsExhMem (restrictFamily ℱ H) (fun z : H ↦ x z.1) ↔ IsExhMem ℱ (coordProj H x) := by
    rw [isExhMem_iff_forall_pos, isExhMem_iff_forall_pos]
    refine forall₂_congr fun ε _ ↦ ⟨fun ⟨E, hE⟩ ↦ ⟨E.map ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩,
      fun ⟨B, hB⟩ ↦ ⟨B.subtype (· ∈ H), ?_⟩⟩
    · have hpt : coordProj ((E.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset Ω) : Set Ω)ᶜ
          (coordProj H x) =
          coordProj H (fun k ↦ if h : k ∈ H then
            coordProj (E : Set H)ᶜ (fun z : H ↦ x z.1) ⟨k, h⟩ else 0) := by
        ext k
        by_cases hkH : k ∈ H
        · by_cases hkE : (⟨k, hkH⟩ : H) ∈ E <;> simp [hkH, hkE]
        · simp [hkH]
      rw [hpt, ← combENorm_restrictFamily_eq_coordProj ℱ H]
      refine (combENorm_mono_pointwise _ fun z ↦ ?_).trans_lt hE
      simp [z.2]
    · have hpt : coordProj ((B.subtype (· ∈ H) : Finset H) : Set H)ᶜ (fun z : H ↦ x z.1) =
          fun z : H ↦ coordProj (B : Set Ω)ᶜ x z.1 := by
        ext z
        by_cases hzB : z.1 ∈ B <;> simp [hzB]
      rw [hpt, combENorm_restrictFamily_eq_coordProj ℱ H, coordProj_coordProj, inter_comm,
        ← coordProj_coordProj]
      exact hB
  refine ⟨fun heq x hfin ↦ ?_, fun hall ↦ Subset.antisymm (fun _ hy ↦ hy.isFinMem) fun y hy ↦ ?_⟩
  · have hy_fin : (fun z : H ↦ x z.1) ∈ {w : H → ℝ | IsFinMem (restrictFamily ℱ H) w} := by
      rw [mem_ofPred_eq, isFinMem_iff, combENorm_restrictFamily_eq_coordProj]
      exact isFinMem_iff.mp hfin
    rw [← heq] at hy_fin
    exact (hexh_iff x).mp hy_fin
  · let x : Ω → ℝ := fun k ↦ if hk : k ∈ H then y ⟨k, hk⟩ else 0
    have hy_eq : (fun z : H ↦ x z.1) = y := by ext z; simp [x, z.2]
    have hx_fin : IsFinMem ℱ (coordProj H x) := by
      rw [isFinMem_iff, ← combENorm_restrictFamily_eq_coordProj ℱ H, hy_eq]
      exact isFinMem_iff.mp hy
    exact hy_eq ▸ (hexh_iff x).mpr (hall x hx_fin)

/-- **Binary union closure of $\mathcal{H}(\mathcal{F}, \neg c_0)$ (`ZOO-fin.tex:809`)**. -/
theorem union_mem_noC0Ideal {Ω : Type*} [Countable Ω] {ℱ : Set (Set Ω)} [IsFHC ℱ]
    {H₁ H₂ : Set Ω} (h₁ : H₁ ∈ noC0Ideal ℱ) (h₂ : H₂ ∈ noC0Ideal ℱ) :
    H₁ ∪ H₂ ∈ noC0Ideal ℱ := by
  rw [mem_noC0Ideal_iff_forall_coordProj]
  intro x hfin
  have h₂' : H₂ \ H₁ ∈ noC0Ideal ℱ := subset_mem_noC0Ideal sdiff_subset h₂
  have hfin₁ : IsFinMem ℱ (coordProj H₁ x) := by
    rw [isFinMem_iff]
    refine (combENorm_mono_pointwise ℱ fun k ↦ ?_).trans_lt (isFinMem_iff.mp hfin)
    by_cases hk₁ : k ∈ H₁
    · simp [hk₁]
    · simp [hk₁]
  have hfin₂ : IsFinMem ℱ (coordProj (H₂ \ H₁) x) := by
    rw [isFinMem_iff]
    refine (combENorm_mono_pointwise ℱ fun k ↦ ?_).trans_lt (isFinMem_iff.mp hfin)
    by_cases hk₂ : k ∈ H₂ \ H₁
    · have hkU : k ∈ H₁ ∪ H₂ := Or.inr hk₂.1
      simp [hk₂, hkU]
    · simp [hk₂]
  have hexh₁ := (mem_noC0Ideal_iff_forall_coordProj ℱ).mp h₁ x hfin₁
  have hexh₂ := (mem_noC0Ideal_iff_forall_coordProj ℱ).mp h₂' x hfin₂
  have hsum : coordProj (H₁ ∪ H₂) x = coordProj H₁ x + coordProj (H₂ \ H₁) x := by
    rw [← union_sdiff_self, coordProj_union_disjoint disjoint_sdiff_self_right]
  rw [hsum]
  exact hexh₁.add hexh₂

/-- Every absolutely summable vector on $\Omega$ belongs to $\mathrm{EXH}(\mathcal{F})$ for any
$\mathcal{F} \in \mathrm{FHC}(\Omega)$. -/
theorem isExhMem_of_summable_abs {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] {y : Ω → ℝ}
    (hsum : Summable fun z ↦ |y z|) : IsExhMem ℱ y := by
  classical
  rw [isExhMem_iff_forall_pos]
  intro ε hε
  have htend := hsum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at htend
  obtain ⟨E, hE⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨E, ?_⟩
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
  refine (iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal (q := ε / 2) ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  let G : Finset Ω := F.filter (· ∉ E)
  have hdisj : Disjoint E G := Finset.disjoint_left.mpr fun z hzE hzG ↦
    (Finset.mem_filter.mp hzG).2 hzE
  have hFG : ∑ z ∈ F, |coordProj (E : Set Ω)ᶜ y z| = ∑ z ∈ G, |y z| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzE : z ∈ E <;> simp [hzE]
  rw [hFG]
  have hle_tsum : ∑ z ∈ E, |y z| + ∑ z ∈ G, |y z| ≤ ∑' z : Ω, |y z| := by
    rw [← Finset.sum_union hdisj]
    exact hsum.sum_le_tsum (E ∪ G) fun _ _ ↦ abs_nonneg _
  have hE0 := hE E le_rfl
  rw [Real.dist_eq] at hE0
  have h2 := (abs_lt.mp hE0).1
  linarith

/-- For any index type $\Omega$, $\mathrm{EXH}([\Omega]^{<\infty}) =
\mathrm{FIN}([\Omega]^{<\infty})$. -/
theorem exh_eq_fin_finiteSubsets (Ω : Type*) :
    {y : Ω → ℝ | IsExhMem (finiteSubsets Ω) y} = {y : Ω → ℝ | IsFinMem (finiteSubsets Ω) y} := by
  classical
  refine Subset.antisymm (fun _ hy ↦ hy.isFinMem) fun y hy ↦ ?_
  have hlt : combENorm (finiteSubsets Ω) y < ⊤ := isFinMem_iff.mp hy
  have hnorm_eq : combENorm (finiteSubsets Ω) y = ∑' z : Ω, ENNReal.ofReal |y z| := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF),
      tsum_eq_iSup_sum]
    refine le_antisymm (iSup₂_le fun F _ ↦ ?_) (iSup_le fun F ↦ ?_)
    · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact le_iSup (fun s : Finset Ω ↦ ∑ z ∈ s, ENNReal.ofReal |y z|) F
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact le_iSup₂_of_le F (mem_finiteSubsets_iff.mpr F.finite_toSet) le_rfl
  have hsum : Summable (fun z : Ω ↦ |y z|) :=
    (ENNReal.summable_toReal (hnorm_eq ▸ hlt).ne).congr fun z ↦
      ENNReal.toReal_ofReal (abs_nonneg (y z))
  exact isExhMem_of_summable_abs (finiteSubsets Ω) hsum

/-- **Compactness characterization via $\mathcal{H}(\mathcal{F}, \neg c_0)$ (`ZOO-fin.tex:805`)**:
for countable $\Omega$, $\mathcal{F} \in \mathrm{FHC}(\Omega)$ is compact iff
$\mathcal{H}(\mathcal{F}, \neg c_0) = [\Omega]^{<\infty}$. -/
theorem isCantorCompact_iff_noC0Ideal_eq_finiteSubsets {Ω : Type*} [Countable Ω]
    (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsCantorCompact ℱ ↔ noC0Ideal ℱ = finiteSubsets Ω := by
  refine ⟨fun hcomp ↦ Subset.antisymm (fun H hH ↦ ?_)
    (fun H hH ↦ finite_mem_noC0Ideal ℱ (mem_finiteSubsets_iff.mp hH)),
    fun heq ↦ ?_⟩
  · by_contra hnot_fin
    have hH_inf : H.Infinite := fun hf ↦ hnot_fin (mem_finiteSubsets_iff.mpr hf)
    have hH_comp : IsCantorCompact (restrictFamily ℱ H) := by
      rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets, cantorClosure_restrictFamily_eq]
      intro E hE
      have himg_fin : (Subtype.val '' E).Finite := mem_finiteSubsets_iff.mp
        (isCantorCompact_iff_cantorClosure_subset_finiteSubsets.mp hcomp
          (mem_restrictFamily_iff.mp hE))
      exact mem_finiteSubsets_iff.mpr (himg_fin.of_finite_image Subtype.val_injective.injOn)
    have hsat := isSaturatedBy_zeroAtInfty_of_isCantorCompact hH_comp
    have : Infinite H := hH_inf.to_subtype
    have htop_inf : ¬ Module.Finite ℝ (⊤ : Submodule ℝ (CombSpace (restrictFamily ℱ H))) := by
      intro _
      have : Module.Finite ℝ (CombSpace (restrictFamily ℱ H)) :=
        Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := CombSpace (restrictFamily ℱ H)))
      have hli : LinearIndependent ℝ
          (CombSpace.basis (restrictFamily ℱ H) : H → CombSpace (restrictFamily ℱ H)) := by
        rw [linearIndependent_iff']
        intro s c hc i hi
        have h1 := congrArg ((CombSpace.basis (restrictFamily ℱ H)).coord i) hc
        simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
        rw [Finset.sum_eq_single i
          (fun j _ hji ↦ by
            rw [CombSpace.basis_coord, CombSpace.basis_apply, CombSpace.coordCLM_apply,
              CombSpace.basisVec_apply_of_ne _ hji.symm, mul_zero])
          (fun hni ↦ (hni hi).elim)] at h1
        simpa using h1
      exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
        (v := (CombSpace.basis (restrictFamily ℱ H) : H → CombSpace (restrictFamily ℱ H))) hli
    exact hH ((hsat ⊤ isClosed_univ htop_inf).trans
      ⟨(⊤ : Submodule ℝ (CombSpace (restrictFamily ℱ H))).subtypeL, 1, zero_lt_one,
        fun _ ↦ by simp⟩)
  · by_contra hncomp
    rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets, Set.not_subset] at hncomp
    obtain ⟨A, hA_cl, hA_not_fin⟩ := hncomp
    have hrest : restrictFamily ℱ A = finiteSubsets A := by
      ext E
      rw [mem_restrictFamily_iff, mem_finiteSubsets_iff]
      exact ⟨fun h ↦ (IsFHC.finite h).of_finite_image Subtype.val_injective.injOn, fun hfin ↦
        (mem_cantorClosure_iff_forall_finite_subset.mp hA_cl) (Subtype.val '' E)
          (Subtype.coe_image_subset A E) (hfin.image Subtype.val)⟩
    have hA_mem : A ∈ noC0Ideal ℱ := by
      rw [mem_noC0Ideal_iff_exh_eq_fin, hrest]
      exact exh_eq_fin_finiteSubsets A
    rw [heq] at hA_mem
    exact hA_not_fin hA_mem

/-- **Compactness presentation of $\mathcal{H}(\mathcal{F}, \neg \ell_1)$ (`ZOO-fin.tex:833`)**. -/
theorem mem_noL1Ideal_iff_isCantorCompact {Ω : Type*} [Countable Ω] (ℱ : Set (Set Ω)) [IsFHC ℱ]
    {H : Set Ω} :
    H ∈ noL1Ideal ℱ ↔ IsCantorCompact (restrictFamily ℱ H) := by
  rw [mem_noL1Ideal_iff]
  exact ⟨fun hno ↦ by
      by_contra hncomp
      exact hno (containsCopy_lp_one_of_not_isCantorCompact hncomp),
    fun hcomp ↦ not_containsCopy_lp_one_of_isSaturatedBy_zeroAtInfty
      (isSaturatedBy_zeroAtInfty_of_isCantorCompact hcomp)⟩

/-- **Closure-complement presentation of $\mathcal{H}(\mathcal{F}, \neg \ell_1)$
(`ZOO-fin.tex:834`)**. -/
theorem noL1Ideal_eq_compl_superset_infinite_cantorClosure {Ω : Type*} [Countable Ω]
    (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    noL1Ideal ℱ = univ \ {A : Set Ω | ∃ B ∈ cantorClosure ℱ ∩ infiniteSubsets Ω, B ⊆ A} := by
  ext A
  rw [mem_noL1Ideal_iff_isCantorCompact, isCantorCompact_iff_cantorClosure_subset_finiteSubsets,
    cantorClosure_restrictFamily_eq, Set.mem_sdiff, mem_ofPred_eq]
  refine ⟨fun hsub ↦ ⟨mem_univ A, fun ⟨B, ⟨hBcl, hBinf⟩, hBA⟩ ↦ ?_⟩, fun ⟨_, hno⟩ E hEcl ↦ ?_⟩
  · let E : Set A := Subtype.val ⁻¹' B
    have himg : Subtype.val '' E = B := Subset.antisymm
      (fun _ ⟨z, hz, hzk⟩ ↦ hzk ▸ hz) (fun k hk ↦ ⟨⟨k, hBA hk⟩, hk, rfl⟩)
    have hE_fin : E.Finite := mem_finiteSubsets_iff.mp
      (hsub (mem_restrictFamily_iff.mpr (himg ▸ hBcl)))
    exact (mem_infiniteSubsets_iff.mp hBinf) (himg ▸ hE_fin.image Subtype.val)
  · rw [mem_finiteSubsets_iff]
    by_contra hE_inf
    exact hno ⟨Subtype.val '' E,
      ⟨mem_restrictFamily_iff.mp hEcl,
        mem_infiniteSubsets_iff.mpr (Set.Infinite.image Subtype.val_injective.injOn hE_inf)⟩,
      Subtype.coe_image_subset A E⟩

/-- **Binary union closure of $\mathcal{H}(\mathcal{F}, \neg \ell_1)$ (`ZOO-fin.tex:835`)**. -/
theorem union_mem_noL1Ideal {Ω : Type*} [Countable Ω] {ℱ : Set (Set Ω)} [IsFHC ℱ]
    {A₁ A₂ : Set Ω} (h₁ : A₁ ∈ noL1Ideal ℱ) (h₂ : A₂ ∈ noL1Ideal ℱ) :
    A₁ ∪ A₂ ∈ noL1Ideal ℱ := by
  have hchar := Set.ext_iff.mp (noL1Ideal_eq_compl_superset_infinite_cantorClosure ℱ)
  rw [hchar, Set.mem_sdiff, mem_ofPred_eq] at h₁ h₂ ⊢
  refine ⟨mem_univ _, fun ⟨B, ⟨hBcl, hBinf'⟩, hBU⟩ ↦ ?_⟩
  have hBinf : B.Infinite := mem_infiniteSubsets_iff.mp hBinf'
  have hsplit : B = (B ∩ A₁) ∪ (B ∩ A₂) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hBU]
  have hor : (B ∩ A₁).Infinite ∨ (B ∩ A₂).Infinite := by
    by_contra hboth
    push Not at hboth
    exact hBinf (hsplit ▸ hboth.1.union hboth.2)
  rcases hor with hinf₁ | hinf₂
  · exact h₁.2 ⟨B ∩ A₁,
      ⟨IsHereditary.subset_mem inter_subset_left hBcl, mem_infiniteSubsets_iff.mpr hinf₁⟩,
      inter_subset_right⟩
  · exact h₂.2 ⟨B ∩ A₂,
      ⟨IsHereditary.subset_mem inter_subset_left hBcl, mem_infiniteSubsets_iff.mpr hinf₂⟩,
      inter_subset_right⟩

end ExhFinAndCompact

/-! ### 3. Coanalyticity and Proposition 5.1 (`ZOO-fin.tex:810–839`) -/

section CoanalyticAndProp51

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s has ih =>
    have hstep : (fun x : X ↦ ∑ i ∈ Finset.cons a s has, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_cons has
    rw [hstep]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem continuous_finset_abs_sum (S : Finset ℕ) :
    Continuous (fun q : (ℕ → Bool) × (ℕ → ℝ) ↦
      ∑ k ∈ S, if q.1 k = true then |q.2 k| else 0) := by
  refine continuous_sum_finset S fun k _ ↦ ?_
  have h1 : Continuous (fun q : (ℕ → Bool) × (ℕ → ℝ) ↦
      if q.1 k = true then (1 : ℝ) else 0) :=
    (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
      ((continuous_apply k).comp continuous_fst)
  have h2 : Continuous (fun q : (ℕ → Bool) × (ℕ → ℝ) ↦ |q.2 k|) :=
    continuous_abs.comp ((continuous_apply k).comp continuous_snd)
  refine (h1.mul h2).congr fun q ↦ ?_
  by_cases hq : q.1 k = true <;> simp [hq]

/-- **Coanalyticity ($\boldsymbol{\Pi}^1_1$) of $\mathcal{H}(\mathcal{F}, \neg c_0)$
(`ZOO-fin.tex:810–811`)**. -/
theorem isProjectivePi_one_noC0Ideal (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    Descriptive.IsProjectivePi 1 (setToCantor '' noC0Ideal ℱ) := by
  classical
  let FinF := {F : Finset ℕ // (F : Set ℕ) ∈ ℱ}
  rw [Descriptive.isProjectivePi_iff]
  let finSet : Set ((ℕ → Bool) × (ℕ → ℝ)) :=
    ⋃ M : ℕ, ⋂ F : FinF,
      {q : (ℕ → Bool) × (ℕ → ℝ) |
        (∑ k ∈ F.1, if q.1 k = true then |q.2 k| else 0) ≤ (M : ℝ)}
  let notExhSet : Set ((ℕ → Bool) × (ℕ → ℝ)) :=
    ⋃ m : ℕ, ⋂ N : ℕ, ⋃ F : FinF, ⋃ r : ℕ,
      {q : (ℕ → Bool) × (ℕ → ℝ) |
        1 / ((m : ℝ) + 1) + 1 / ((r : ℝ) + 1) ≤
          ∑ k ∈ F.1 \ Finset.range N, if q.1 k = true then |q.2 k| else 0}
  have hfin_sig : Descriptive.IsProjectiveSigma 1 finSet :=
    Descriptive.IsProjectiveSigma.iUnion_nat fun M ↦
      Descriptive.IsProjectiveSigma.iInter fun F ↦
        (isClosed_le (continuous_finset_abs_sum _) continuous_const).isProjectiveSigma_one
  have hnotExh_sig : Descriptive.IsProjectiveSigma 1 notExhSet :=
    Descriptive.IsProjectiveSigma.iUnion_nat fun m ↦
      Descriptive.IsProjectiveSigma.iInter_nat fun N ↦
        Descriptive.IsProjectiveSigma.iUnion fun F ↦
          Descriptive.IsProjectiveSigma.iUnion_nat fun r ↦
            (isClosed_le continuous_const (continuous_finset_abs_sum _)).isProjectiveSigma_one
  have hproj : (setToCantor '' noC0Ideal ℱ)ᶜ =
      {b : ℕ → Bool | ∃ x : ℕ → ℝ, (b, x) ∈ finSet ∩ notExhSet} := by
    ext b
    have himg : b ∈ setToCantor '' noC0Ideal ℱ ↔ setToCantor.symm b ∈ noC0Ideal ℱ := by
      refine ⟨?_, fun h ↦ ⟨setToCantor.symm b, h, setToCantor.apply_symm_apply b⟩⟩
      rintro ⟨H, hH, rfl⟩
      rwa [setToCantor.symm_apply_apply]
    rw [mem_compl_iff, himg, mem_noC0Ideal_iff_forall_coordProj]
    push Not
    refine exists_congr fun x ↦ and_congr ?_ ?_
    · rw [isFinMem_iff, combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      simp only [FinF, finSet, mem_iUnion, mem_iInter, mem_ofPred_eq, Subtype.forall]
      refine ⟨fun hlt ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
      · obtain ⟨M, hM⟩ := exists_nat_ge
          (⨆ (F : Finset ℕ) (_ : (F : Set ℕ) ∈ ℱ),
            ENNReal.ofReal (∑ k ∈ F, |coordProj (setToCantor.symm b) x k|)).toReal
        refine ⟨M, fun F hF ↦ ?_⟩
        have hle_top : ENNReal.ofReal (∑ k ∈ F, |coordProj (setToCantor.symm b) x k|) ≤
            ⨆ (G : Finset ℕ) (_ : (G : Set ℕ) ∈ ℱ),
              ENNReal.ofReal (∑ k ∈ G, |coordProj (setToCantor.symm b) x k|) :=
          le_iSup₂ (f := fun (G : Finset ℕ) (_ : (G : Set ℕ) ∈ ℱ) ↦
            ENNReal.ofReal (∑ k ∈ G, |coordProj (setToCantor.symm b) x k|)) F hF
        have hreal : (∑ k ∈ F, |coordProj (setToCantor.symm b) x k|) ≤ (M : ℝ) := by
          have h1 := ENNReal.toReal_mono hlt.ne hle_top
          rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
          exact h1.trans hM
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) hreal
        by_cases hbk : b k = true
        · have hk_mem : k ∈ setToCantor.symm b := (mem_setToCantor_symm_iff b k).mpr hbk
          rw [coordProj_apply_of_mem hk_mem]
          simp [hbk]
        · have hk_not : k ∉ setToCantor.symm b :=
            fun hm ↦ hbk ((mem_setToCantor_symm_iff b k).mp hm)
          rw [coordProj_apply_of_notMem hk_not, abs_zero]
          simp [hbk]
      · refine lt_of_le_of_lt (iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal (q := (M : ℝ)) ?_)
          ENNReal.ofReal_lt_top
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) (hM F hF)
        by_cases hbk : b k = true
        · have hk_mem : k ∈ setToCantor.symm b := (mem_setToCantor_symm_iff b k).mpr hbk
          rw [coordProj_apply_of_mem hk_mem]
          simp [hbk]
        · have hk_not : k ∉ setToCantor.symm b :=
            fun hm ↦ hbk ((mem_setToCantor_symm_iff b k).mp hm)
          rw [coordProj_apply_of_notMem hk_not, abs_zero]
          simp [hbk]
    · simp only [FinF, notExhSet, mem_iUnion, mem_iInter, mem_ofPred_eq, Subtype.exists]
      refine ⟨fun hnot_exh ↦ ?_, fun ⟨m, hN_all⟩ hexh ↦ ?_⟩
      · rw [isExhMem_iff_forall_pos] at hnot_exh
        push Not at hnot_exh
        obtain ⟨ε, hε, hallE⟩ := hnot_exh
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        refine ⟨m, fun N ↦ ?_⟩
        have hge := hallE (Finset.range N)
        rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)] at hge
        have hlt_sup : ENNReal.ofReal (1 / ((m : ℝ) + 1)) <
            ⨆ (F : Finset ℕ) (_ : (F : Set ℕ) ∈ ℱ),
              ENNReal.ofReal (∑ k ∈ F,
                |coordProj ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ
                  (coordProj (setToCantor.symm b) x) k|) :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hm) hge
        rw [lt_iSup_iff] at hlt_sup
        obtain ⟨F, hltF⟩ := hlt_sup
        rw [lt_iSup_iff] at hltF
        obtain ⟨hF, hlt_sum⟩ := hltF
        have hsum_pos : 0 < ∑ k ∈ F,
            |coordProj ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ
              (coordProj (setToCantor.symm b) x) k| := by
          by_contra hle0
          push Not at hle0
          rw [ENNReal.ofReal_eq_zero.mpr hle0] at hlt_sum
          exact not_lt_bot hlt_sum
        have hreal_lt : 1 / ((m : ℝ) + 1) < ∑ k ∈ F \ Finset.range N,
            if b k = true then |x k| else 0 := by
          have h1 := (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp hlt_sum
          refine h1.trans_le (le_of_eq ?_)
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkN : k ∈ Finset.range N
          · have hkN_not : k ∉ ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ :=
              not_not.mpr (Finset.mem_coe.mpr hkN)
            rw [coordProj_apply_of_notMem hkN_not, abs_zero]
            simp [hkN]
          · have hkN' : k ∈ ((Finset.range N : Finset ℕ) : Set ℕ)ᶜ := Finset.mem_coe.not.mpr hkN
            rw [coordProj_apply_of_mem hkN']
            by_cases hbk : b k = true
            · have hk_mem : k ∈ setToCantor.symm b := (mem_setToCantor_symm_iff b k).mpr hbk
              rw [coordProj_apply_of_mem hk_mem]
              simp [hkN, hbk]
            · have hk_not : k ∉ setToCantor.symm b :=
                fun hm ↦ hbk ((mem_setToCantor_symm_iff b k).mp hm)
              rw [coordProj_apply_of_notMem hk_not, abs_zero]
              simp [hkN, hbk]
        obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr hreal_lt)
        exact ⟨F, hF, r, by linarith⟩
      · obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp hexh (1 / ((m : ℝ) + 1)) (by positivity)
        let N : ℕ := E.sup id + 1
        obtain ⟨F, hF, r, hr⟩ := hN_all N
        rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)] at hE
        have hleF : ENNReal.ofReal (∑ k ∈ F,
            |coordProj (E : Set ℕ)ᶜ (coordProj (setToCantor.symm b) x) k|) <
            ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
          lt_of_le_of_lt (le_iSup₂ (f := fun (G : Finset ℕ) (_ : (G : Set ℕ) ∈ ℱ) ↦
            ENNReal.ofReal (∑ k ∈ G,
              |coordProj (E : Set ℕ)ᶜ (coordProj (setToCantor.symm b) x) k|)) F hF) hE
        have hreal := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hleF
        have hsub_sum : ∑ k ∈ F \ Finset.range N, (if b k = true then |x k| else 0) ≤
            ∑ k ∈ F, |coordProj (E : Set ℕ)ᶜ (coordProj (setToCantor.symm b) x) k| := by
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hkN : k ∈ Finset.range N
          · simp only [hkN, not_true_eq_false, ↓reduceIte]
            exact abs_nonneg _
          · have hkE : k ∉ (E : Set ℕ) := fun hm ↦ hkN <| Finset.mem_range.mpr <|
              Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hm))
            have hkE' : k ∈ (E : Set ℕ)ᶜ := hkE
            rw [coordProj_apply_of_mem hkE']
            by_cases hbk : b k = true
            · have hk_mem : k ∈ setToCantor.symm b := (mem_setToCantor_symm_iff b k).mpr hbk
              rw [coordProj_apply_of_mem hk_mem]
              simp [hkN, hbk]
            · simp [hkN, hbk]
        have : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
        linarith
  rw [hproj]
  exact (hfin_sig.inter hnotExh_sig).setOf_exists_of_polish

private instance instPolishSpaceNatBool : PolishSpace (ℕ → Bool) := by
  let g : (ℕ → Bool) → (ℕ → ℝ) := fun x n ↦ if x n = true then 1 else 0
  have hg_cont : Continuous g := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
      (continuous_apply n)
  have hg_inj : Injective g := fun x y hxy ↦ funext fun n ↦ by
    have hn := congrFun hxy n
    cases hx : x n <;> cases hy : y n <;> simp [g, hx, hy] at hn ⊢
  exact (hg_cont.isClosedEmbedding hg_inj).polishSpace

/-- **Coanalyticity ($\boldsymbol{\Pi}^1_1$) of $\mathcal{H}(\mathcal{F}, \neg \ell_1)$
(`ZOO-fin.tex:836–837`)**. -/
theorem isProjectivePi_one_noL1Ideal (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    Descriptive.IsProjectivePi 1 (setToCantor '' noL1Ideal ℱ) := by
  rw [Descriptive.isProjectivePi_iff]
  let clSet : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    Prod.snd ⁻¹' (setToCantor '' cantorClosure ℱ)
  let infSet : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    ⋂ N : ℕ, ⋃ k : ℕ, {q : (ℕ → Bool) × (ℕ → Bool) | decide (N ≤ k) = true ∧ q.2 k = true}
  let subSet : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    ⋂ k : ℕ, {q : (ℕ → Bool) × (ℕ → Bool) | q.2 k = false ∨ q.1 k = true}
  have hcl_closed : IsClosed clSet :=
    (isCantorClosed_iff.mp
      (isCantorCompact_iff_isCantorClosed.mp (isCantorCompact_cantorClosure ℱ))).preimage
      continuous_snd
  have hinf_sig : Descriptive.IsProjectiveSigma 1 infSet :=
    Descriptive.IsProjectiveSigma.iInter_nat fun N ↦
      Descriptive.IsProjectiveSigma.iUnion_nat fun k ↦ by
        have h1 : IsClosed {q : (ℕ → Bool) × (ℕ → Bool) | decide (N ≤ k) = true} := by
          by_cases hNk : N ≤ k <;> simp [hNk]
        have h2 : IsClosed {q : (ℕ → Bool) × (ℕ → Bool) | q.2 k = true} := by
          change IsClosed (((fun p : ℕ → Bool ↦ p k) ∘ Prod.snd) ⁻¹' ({true} : Set Bool))
          exact (isClosed_discrete ({true} : Set Bool)).preimage
            ((continuous_apply k).comp continuous_snd)
        exact (h1.inter h2).isProjectiveSigma_one
  have hsub_closed : IsClosed subSet :=
    isClosed_iInter fun k ↦ by
      change IsClosed ((((fun p : ℕ → Bool ↦ p k) ∘ Prod.snd) ⁻¹' ({false} : Set Bool)) ∪
        (((fun p : ℕ → Bool ↦ p k) ∘ Prod.fst) ⁻¹' ({true} : Set Bool)))
      exact ((isClosed_discrete ({false} : Set Bool)).preimage
        ((continuous_apply k).comp continuous_snd)).union
        ((isClosed_discrete ({true} : Set Bool)).preimage
          ((continuous_apply k).comp continuous_fst))
  have hproj : (setToCantor '' noL1Ideal ℱ)ᶜ =
      {b : ℕ → Bool | ∃ c : ℕ → Bool, (b, c) ∈ (clSet ∩ infSet) ∩ subSet} := by
    ext b
    have himg : b ∈ setToCantor '' noL1Ideal ℱ ↔ setToCantor.symm b ∈ noL1Ideal ℱ := by
      refine ⟨?_, fun h ↦ ⟨setToCantor.symm b, h, setToCantor.apply_symm_apply b⟩⟩
      rintro ⟨H, hH, rfl⟩
      rwa [setToCantor.symm_apply_apply]
    have hnot_iff : setToCantor.symm b ∉ noL1Ideal ℱ ↔
        ∃ B ∈ cantorClosure ℱ ∩ infiniteSubsets ℕ, B ⊆ setToCantor.symm b := by
      rw [noL1Ideal_eq_compl_superset_infinite_cantorClosure, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun h ↦ Classical.not_not.mp fun hn ↦ h ⟨mem_univ _, hn⟩, fun h hmem ↦ hmem.2 h⟩
    rw [mem_compl_iff, himg, hnot_iff]
    simp only [clSet, infSet, subSet, mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion,
      mem_ofPred_eq, decide_eq_true_eq]
    refine ⟨fun ⟨B, ⟨hBcl, hBinf'⟩, hBA⟩ ↦ ⟨setToCantor B, ⟨⟨mem_image_of_mem _ hBcl, fun N ↦ ?_⟩,
        fun k ↦ ?_⟩⟩,
      fun ⟨c, ⟨⟨⟨B, hBcl, hBc⟩, hinf⟩, hsub⟩⟩ ↦ ?_⟩
    · have hBinf : B.Infinite := mem_infiniteSubsets_iff.mp hBinf'
      by_contra hall
      push Not at hall
      exact hBinf ((finite_lt_nat N).subset fun k hkB ↦ by
        by_contra hkN
        exact absurd ((setToCantor_apply_eq_true_iff B k).mpr hkB) (hall k (not_lt.mp hkN)))
    · by_cases hkB : k ∈ B
      · exact Or.inr ((mem_setToCantor_symm_iff b k).mp (hBA hkB))
      · exact Or.inl (Bool.eq_false_iff.mpr ((setToCantor_apply_eq_true_iff B k).not.mpr hkB))
    · subst hBc
      refine ⟨B, ⟨hBcl, mem_infiniteSubsets_iff.mpr fun hBfin ↦ ?_⟩, fun k hkB ↦ ?_⟩
      · classical
        let N : ℕ := hBfin.toFinset.sup id + 1
        obtain ⟨k, hkN, hkB⟩ := hinf N
        have hk_mem : k ∈ hBfin.toFinset :=
          hBfin.mem_toFinset.mpr ((setToCantor_apply_eq_true_iff B k).mp hkB)
        have hle := Finset.le_sup (f := id) hk_mem
        dsimp only [N, id] at hkN hle
        omega
      · rcases hsub k with hfalse | htrue
        · exact absurd ((setToCantor_apply_eq_true_iff B k).mpr hkB) (by simp [hfalse])
        · exact (mem_setToCantor_symm_iff b k).mpr htrue
  rw [hproj]
  exact ((hcl_closed.isProjectiveSigma_one.inter hinf_sig).inter
    hsub_closed.isProjectiveSigma_one).setOf_exists_of_polish

private theorem tfae_coanalytic_ideal {ℋ : Set (Set ℕ)}
    (hher : ∀ {A B : Set ℕ}, A ⊆ B → B ∈ ℋ → A ∈ ℋ)
    (hunion : ∀ {A B : Set ℕ}, A ∈ ℋ → B ∈ ℋ → A ∪ B ∈ ℋ)
    (hfin : ∀ {A : Set ℕ}, A.Finite → A ∈ ℋ)
    (hpi : Descriptive.IsProjectivePi 1 (setToCantor '' ℋ)) :
    List.TFAE
      [univ ∈ ℋ,
       ℋ = univ,
       Descriptive.fairCoinMeasure (setToCantor '' ℋ) ≠ 0,
       ¬ IsMeagre (setToCantor '' ℋ)] := by
  let S : Set (ℕ → Bool) := setToCantor '' ℋ
  have hS_univ : ℋ = univ → setToCantor '' ℋ = univ := fun h ↦ by
    rw [h]
    ext x
    exact ⟨fun _ ↦ mem_univ x,
      fun _ ↦ ⟨setToCantor.symm x, mem_univ _, setToCantor.apply_symm_apply x⟩⟩
  have hAn : AnalyticSet Sᶜ :=
    Descriptive.isProjectiveSigma_one_iff_analyticSet.mp (Descriptive.isProjectivePi_iff.mp hpi)
  have hS_her : ∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) → y ∈ S → x ∈ S := by
    rintro x y hxy ⟨B, hB, rfl⟩
    refine ⟨setToCantor.symm x, hher (fun i hi ↦ ?_) hB, setToCantor.apply_symm_apply x⟩
    exact (setToCantor_apply_eq_true_iff B i).mp (hxy i ((mem_setToCantor_symm_iff x i).mp hi))
  have hS_union : ∀ x y : ℕ → Bool, x ∈ S → y ∈ S → (fun i ↦ x i || y i) ∈ S := by
    rintro x y ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ∪ B, hunion hA hB, setToCantor_union A B⟩
  have hS_fin : ∀ x : ℕ → Bool, {i : ℕ | x i = true}.Finite → x ∈ S := fun x hx ↦ by
    refine ⟨setToCantor.symm x, hfin ?_, setToCantor.apply_symm_apply x⟩
    exact hx.subset fun i hi ↦ (mem_setToCantor_symm_iff x i).mp hi
  tfae_have 1 → 2 := fun hu ↦ eq_univ_of_forall fun A ↦ hher (subset_univ A) hu
  tfae_have 2 → 3 := fun hu ↦ by
    rw [hS_univ hu, measure_univ]
    exact one_ne_zero
  tfae_have 3 → 1 := fun hne ↦ by
    by_contra hnot
    have hproper : S ≠ univ := fun hSu ↦ hnot <| by
      have : setToCantor univ ∈ S := hSu ▸ mem_univ _
      rcases this with ⟨A, hA, hAu⟩
      exact setToCantor.injective hAu ▸ hA
    have hmeas : NullMeasurableSet S Descriptive.fairCoinMeasure :=
      compl_compl S ▸ (hAn.nullMeasurableSet Descriptive.fairCoinMeasure).compl
    exact hne (Descriptive.measure_eq_zero_of_isIdeal hproper hS_her hS_union hS_fin hmeas)
  tfae_have 2 → 4 := fun hu ↦ by
    rw [hS_univ hu]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  tfae_have 4 → 1 := fun hnm ↦ by
    by_contra hnot
    have hproper : S ≠ univ := fun hSu ↦ hnot <| by
      have : setToCantor univ ∈ S := hSu ▸ mem_univ _
      rcases this with ⟨A, hA, hAu⟩
      exact setToCantor.injective hAu ▸ hA
    have hbaire : BaireMeasurableSet S := compl_compl S ▸ hAn.baireMeasurableSet_compl
    exact hnm (Descriptive.isMeagre_of_isIdeal hproper hS_her hS_union hS_fin hbaire)
  tfae_finish

/-- **Proposition 5.1 (`\label{thm:no c0}`, `ZOO-fin.tex:813–828`)**: for $\mathcal{F} \in
\mathrm{FHC}$ on $\mathbb{N}$, the following are equivalent:
1. $X_{\mathcal{F}}$ does not contain $c_0$;
2. $\mathcal{H}(\mathcal{F}, \neg c_0) = \mathcal{P}(\mathbb{N})$;
3. $\mathcal{H}(\mathcal{F}, \neg c_0)$ is not null in $2^{\mathbb{N}}$;
4. $\mathcal{H}(\mathcal{F}, \neg c_0)$ is not meagre in $2^{\mathbb{N}}$. -/
theorem tfae_noC0Ideal (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    List.TFAE
      [¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ),
       noC0Ideal ℱ = univ,
       Descriptive.fairCoinMeasure (setToCantor '' noC0Ideal ℱ) ≠ 0,
       ¬ IsMeagre (setToCantor '' noC0Ideal ℱ)] := by
  have h := tfae_coanalytic_ideal (ℋ := noC0Ideal ℱ)
    (fun hAB hB ↦ subset_mem_noC0Ideal hAB hB)
    (fun hA hB ↦ union_mem_noC0Ideal hA hB)
    (fun hA ↦ finite_mem_noC0Ideal ℱ hA)
    (isProjectivePi_one_noC0Ideal ℱ)
  rw [← univ_mem_noC0Ideal_iff ℱ]
  exact h

/-- **$\ell_1$ version of Proposition 5.1 (`ZOO-fin.tex:838`)**: for $\mathcal{F} \in
\mathrm{FHC}$ on $\mathbb{N}$, the following are equivalent:
1. $X_{\mathcal{F}}$ does not contain $\ell_1$;
2. $\mathcal{H}(\mathcal{F}, \neg \ell_1) = \mathcal{P}(\mathbb{N})$;
3. $\mathcal{H}(\mathcal{F}, \neg \ell_1)$ is not null in $2^{\mathbb{N}}$;
4. $\mathcal{H}(\mathcal{F}, \neg \ell_1)$ is not meagre in $2^{\mathbb{N}}$. -/
theorem tfae_noL1Ideal (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    List.TFAE
      [¬ NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) (CombSpace ℱ),
       noL1Ideal ℱ = univ,
       Descriptive.fairCoinMeasure (setToCantor '' noL1Ideal ℱ) ≠ 0,
       ¬ IsMeagre (setToCantor '' noL1Ideal ℱ)] := by
  have h := tfae_coanalytic_ideal (ℋ := noL1Ideal ℱ)
    (fun hAB hB ↦ subset_mem_noL1Ideal hAB hB)
    (fun hA hB ↦ union_mem_noL1Ideal hA hB)
    (fun hA ↦ finite_mem_noL1Ideal ℱ hA)
    (isProjectivePi_one_noL1Ideal ℱ)
  rw [← univ_mem_noL1Ideal_iff ℱ]
  exact h

end CoanalyticAndProp51

/-! ### 4. Interval Farah Ideals and Proposition 5.2 (`ZOO-fin.tex:841–871`) -/

section IntervalFarahIdeals

/-- **$\mathcal{H}(\mathrm{iFh}, \neg \ell_1) = [\mathbb{N}_+]^{<\infty}$ (`ZOO-fin.tex:847`)**. -/
theorem noL1Ideal_intervalFarahFamily_eq_finiteSubsets :
    noL1Ideal intervalFarahFamily = finiteSubsets ℕ+ := by
  refine Subset.antisymm (fun H hH ↦ ?_)
    (fun H hH ↦ finite_mem_noL1Ideal intervalFarahFamily (mem_finiteSubsets_iff.mp hH))
  rw [mem_finiteSubsets_iff]
  by_contra hH_inf
  obtain ⟨A, ⟨hA_cl, hA_inf⟩, _, hAH⟩ :=
    (isEverywherePerfect_iff intervalFarahFamily).mp isEverywherePerfect_intervalFarahFamily
      H (mem_infiniteSubsets_iff.mpr hH_inf) ∅ IsFHC.empty_mem (empty_subset H)
  have hnot := (Set.ext_iff.mp (noL1Ideal_eq_compl_superset_infinite_cantorClosure
    intervalFarahFamily) H).mp hH
  rw [Set.mem_sdiff, mem_ofPred_eq] at hnot
  exact hnot.2 ⟨A, ⟨hA_cl, hA_inf⟩, hAH⟩

/-- **Proposition 5.2 (`\label{Fhtilde}`, `ZOO-fin.tex:849–871`)**:
$\mathcal{H}(\mathrm{iFh}, \neg c_0) = \{H \subseteq \mathbb{N}_+ : \exists \varepsilon > 0,\;
\forall n \in D_H,\; \varepsilon \le \frac{2^{n-1}}{n |H \cap I_n|}\}$. -/
theorem noC0Ideal_intervalFarahFamily_eq :
    noC0Ideal intervalFarahFamily =
      {H : Set ℕ+ | ∃ ε > 0, ∀ n : ℕ+, (H ∩ dyadicBlock n).Nonempty →
        ε ≤ ((2 : ℝ) ^ ((n : ℕ) - 1)) /
          ((n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ))} := by
  classical
  have hblk_fin (n : ℕ+) : (dyadicBlock n).Finite :=
    coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet
  ext H
  rw [mem_noC0Ideal_iff_forall_coordProj, mem_ofPred_eq]
  refine ⟨fun hall ↦ ?_, fun ⟨ε, hε, hbound⟩ x hx_fin ↦ ?_⟩
  · by_contra hno_eps
    push Not at hno_eps
    let ratio (n : ℕ+) : ℝ :=
      ((2 : ℝ) ^ ((n : ℕ) - 1)) / ((n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ))
    have hex_next (N : ℕ) (k : ℕ) :
        ∃ n : ℕ+, N < (n : ℕ) ∧ (H ∩ dyadicBlock n).Nonempty ∧ ratio n < (1 / 2 : ℝ) ^ k := by
      let δ_min : ℝ := Finset.inf' (Finset.Icc 1 (N + 1))
        (Finset.nonempty_Icc.mpr (by omega)) fun m ↦
          if hm : 0 < m then
            if ((H ∩ dyadicBlock ⟨m, hm⟩).Nonempty) then ratio ⟨m, hm⟩ else 1
          else 1
      have hδ_pos : 0 < min ((1 / 2 : ℝ) ^ k) (δ_min / 2) := by
        refine lt_min (by positivity) (half_pos ?_)
        refine (Finset.lt_inf'_iff _).mpr fun m hm ↦ ?_
        split_ifs with hm0 hne
        · let m' : ℕ+ := ⟨m, hm0⟩
          change 0 < ratio m'
          dsimp only [ratio]
          have hcard_pos : 0 < (H ∩ dyadicBlock m').ncard :=
            (ncard_pos ((hblk_fin m').subset inter_subset_right)).mpr hne
          have : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr m'.pos
          have : (0 : ℝ) < ((H ∩ dyadicBlock m').ncard : ℝ) := Nat.cast_pos.mpr hcard_pos
          positivity
        · exact zero_lt_one
        · exact zero_lt_one
      obtain ⟨n, hn_ne, hn_lt⟩ := hno_eps _ hδ_pos
      refine ⟨n, ?_, hn_ne, hn_lt.trans_le (min_le_left _ _)⟩
      by_contra hleN
      have hn_mem : (n : ℕ) ∈ Finset.Icc 1 (N + 1) :=
        Finset.mem_Icc.mpr ⟨n.pos, by omega⟩
      have hinf_le : δ_min ≤ ratio n := by
        have h := Finset.inf'_le (f := fun m ↦
          if hm : 0 < m then
            if ((H ∩ dyadicBlock ⟨m, hm⟩).Nonempty) then ratio ⟨m, hm⟩ else 1
          else 1) hn_mem
        have hmk : (⟨(n : ℕ), n.pos⟩ : ℕ+) = n := Subtype.ext rfl
        simp only [n.pos, ↓reduceDIte, hmk, hn_ne, ↓reduceIte] at h
        exact h
      have hlt2 : ratio n < δ_min / 2 := hn_lt.trans_le (min_le_right _ _)
      have hpos_r : 0 < ratio n := by
        dsimp only [ratio]
        have hcard_pos : 0 < (H ∩ dyadicBlock n).ncard :=
          (ncard_pos ((hblk_fin n).subset inter_subset_right)).mpr hn_ne
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
        have : (0 : ℝ) < ((H ∩ dyadicBlock n).ncard : ℝ) := Nat.cast_pos.mpr hcard_pos
        positivity
      linarith
    let step (p : ℕ × ℕ+) : ℕ × ℕ+ := (p.1 + 1, (hex_next (p.2 : ℕ) (p.1 + 1)).choose)
    let pseq (k : ℕ) : ℕ × ℕ+ := step^[k] (0, (hex_next 0 0).choose)
    have hpseq_fst (k : ℕ) : (pseq k).1 = k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only [pseq]
        rw [Function.iterate_succ_apply']
        exact congrArg (· + 1) ih
    let ν (k : ℕ) : ℕ+ := (pseq k).2
    have hν_succ (k : ℕ) : ν (k + 1) = (hex_next (ν k : ℕ) (k + 1)).choose := by
      dsimp only [ν, pseq]
      rw [Function.iterate_succ_apply']
      dsimp only [step]
      rw [hpseq_fst k]
    have hν_lt (k : ℕ) : (ν k : ℕ) < (ν (k + 1) : ℕ) := by
      rw [hν_succ]
      exact (hex_next (ν k : ℕ) (k + 1)).choose_spec.1
    have hν_mono : StrictMono (fun k ↦ (ν k : ℕ)) := strictMono_nat_of_lt_succ hν_lt
    have hν_inj : Injective ν := fun i j hij ↦ hν_mono.injective (congrArg Subtype.val hij)
    have hν_ne (k : ℕ) : (H ∩ dyadicBlock (ν k)).Nonempty := by
      cases k with
      | zero => exact (hex_next 0 0).choose_spec.2.1
      | succ k => rw [hν_succ]; exact (hex_next (ν k : ℕ) (k + 1)).choose_spec.2.1
    have hν_ratio (k : ℕ) : ratio (ν k) ≤ (1 / 2 : ℝ) ^ k := by
      cases k with
      | zero => exact (hex_next 0 0).choose_spec.2.2.le
      | succ k => rw [hν_succ]; exact (hex_next (ν k : ℕ) (k + 1)).choose_spec.2.2.le
    let x : ℕ+ → ℝ := fun j ↦
      if h : ∃ k : ℕ, j ∈ H ∩ dyadicBlock (ν k) then
        ((H ∩ dyadicBlock (ν h.choose)).ncard : ℝ)⁻¹
      else 0
    have hx_apply_mem (k : ℕ) {j : ℕ+} (hj : j ∈ H ∩ dyadicBlock (ν k)) :
        x j = ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹ := by
      dsimp only [x]
      split_ifs with hex
      · have hch : hex.choose = k := by
          by_contra hne
          exact disjoint_left.mp (dyadicBlock_pairwiseDisjoint (hν_inj.ne hne))
            hex.choose_spec.2 hj.2
        rw [hch]
      · exact (hex ⟨k, hj⟩).elim
    have hx_apply_not {j : ℕ+} (hnot : ¬ ∃ k : ℕ, j ∈ H ∩ dyadicBlock (ν k)) : x j = 0 := by
      dsimp only [x]
      split_ifs
      rfl
    have hx_coord : coordProj H x = x := by
      ext j
      by_cases hjH : j ∈ H
      · exact coordProj_apply_of_mem hjH
      · rw [coordProj_apply_of_notMem hjH]
        exact (hx_apply_not fun ⟨_, hk⟩ ↦ hjH hk.1).symm
    have hx_fin : IsFinMem intervalFarahFamily (coordProj H x) := by
      rw [hx_coord, isFinMem_iff,
        combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
      refine lt_of_le_of_lt (iSup₂_le fun G hG ↦ ENNReal.ofReal_le_ofReal (q := 3) ?_)
        ENNReal.ofReal_lt_top
      have hG_mem : (G : Set ℕ+) ∈ intervalFarahFamily := hG
      rw [intervalFarahFamily_eq_union] at hG_mem
      rcases hG_mem with ⟨F, hF, n₀, E, hEn₀, hG_eq⟩
      have hF_mem := mem_farahFamily_iff.mp hF
      let GF : Finset ℕ+ := G.filter (· ∈ F)
      let GE : Finset ℕ+ := G.filter (· ∈ E)
      have hG_union : G = GF ∪ (GE \ GF) := by
        ext j
        simp only [GF, GE, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨fun hjG ↦ ?_, fun h ↦ h.elim And.left fun h2 ↦ h2.1.1⟩
        have hj : (j : ℕ+) ∈ (G : Set ℕ+) := hjG
        rw [hG_eq] at hj
        by_cases hjF : (j : ℕ+) ∈ F
        · exact Or.inl ⟨hjG, hjF⟩
        · exact Or.inr ⟨⟨hjG, hj.resolve_left hjF⟩, fun h ↦ hjF h.2⟩
      have hsum_split : ∑ j ∈ G, |x j| ≤ ∑ j ∈ GF, |x j| + ∑ j ∈ GE, |x j| := by
        rw [hG_union, Finset.sum_union disjoint_sdiff_self_right]
        exact add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ abs_nonneg _) _
      have hGE_le1 : ∑ j ∈ GE, |x j| ≤ 1 := by
        by_cases hkn₀ : ∃ k : ℕ, ν k = n₀
        · obtain ⟨k, rfl⟩ := hkn₀
          let S_k : Finset ℕ+ := ((hblk_fin (ν k)).subset (inter_subset_right (s := H))).toFinset
          have hsub : GE.filter (· ∈ H) ⊆ S_k := fun j hj ↦ by
            rcases Finset.mem_filter.mp hj with ⟨hjGE, hjH⟩
            exact (Finite.mem_toFinset _).mpr ⟨hjH, hEn₀ (Finset.mem_filter.mp hjGE).2⟩
          have hfilt : ∑ j ∈ GE, |x j| = ∑ j ∈ GE.filter (· ∈ H), |x j| := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjH : j ∈ H
            · simp [hjH]
            · have : x j = 0 := by rw [← hx_coord, coordProj_apply_of_notMem hjH]
              simp [hjH, this]
          rw [hfilt]
          calc ∑ j ∈ GE.filter (· ∈ H), |x j|
              ≤ ∑ j ∈ S_k, |x j| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
            _ = ∑ _j ∈ S_k, ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹ :=
                Finset.sum_congr rfl fun j hj ↦ by
                  have hj_mem : j ∈ H ∩ dyadicBlock (ν k) := (Finite.mem_toFinset _).mp hj
                  rw [hx_apply_mem k hj_mem, abs_of_nonneg (by positivity)]
            _ ≤ 1 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard : S_k.card = (H ∩ dyadicBlock (ν k)).ncard := by
                  have hcoe : (S_k : Set ℕ+) = H ∩ dyadicBlock (ν k) := Finite.coe_toFinset _
                  rw [← hcoe, Set.ncard_coe_finset]
                rw [hcard]
                by_cases h0 : (H ∩ dyadicBlock (ν k)).ncard = 0
                · simp [h0]
                · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0)]
        · push Not at hkn₀
          have h0 : ∑ j ∈ GE, |x j| = 0 := Finset.sum_eq_zero fun j hj ↦ by
            have hjn₀ : j ∈ dyadicBlock n₀ := hEn₀ (Finset.mem_filter.mp hj).2
            have hnot : ¬ ∃ k : ℕ, j ∈ H ∩ dyadicBlock (ν k) := fun ⟨k, hk⟩ ↦
              disjoint_left.mp (dyadicBlock_pairwiseDisjoint (hkn₀ k)) hk.2 hjn₀
            rw [hx_apply_not hnot, abs_zero]
          linarith
      have hGF_le2 : ∑ j ∈ GF, |x j| ≤ 2 := by
        let K : ℕ := GF.sup Subtype.val + 1
        have hpart : GF.filter (fun j ↦ ∃ k, j ∈ H ∩ dyadicBlock (ν k)) ⊆
            (Finset.range K).biUnion (fun k ↦ GF.filter (· ∈ H ∩ dyadicBlock (ν k))) := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjGF, k, hjk⟩
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_,
            Finset.mem_filter.mpr ⟨hjGF, hjk⟩⟩
          have h1 : k ≤ (ν k : ℕ) := hν_mono.id_le k
          have h2 : (ν k : ℕ) ≤ 2 ^ ((ν k : ℕ) - 1) := by
            have hq := one_le_dyadic_farah_quota (ν k)
            exact (Nat.le_div_iff_mul_le (ν k).pos).mp hq |>.trans' (by omega)
          have h3 : 2 ^ ((ν k : ℕ) - 1) ≤ (j : ℕ) := (mem_dyadicBlock_iff.mp hjk.2).1
          have h4 : (j : ℕ) ≤ GF.sup Subtype.val := Finset.le_sup (f := Subtype.val) hjGF
          dsimp only [K]; omega
        have hfilt : ∑ j ∈ GF, |x j| =
            ∑ j ∈ GF.filter (fun j ↦ ∃ k, j ∈ H ∩ dyadicBlock (ν k)), |x j| := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hex
          · rfl
          · rw [hx_apply_not hex, abs_zero]
        rw [hfilt]
        calc ∑ j ∈ GF.filter (fun j ↦ ∃ k, j ∈ H ∩ dyadicBlock (ν k)), |x j|
            ≤ ∑ j ∈ (Finset.range K).biUnion (fun k ↦ GF.filter (· ∈ H ∩ dyadicBlock (ν k))),
                |x j| :=
              Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ abs_nonneg _
          _ = ∑ k ∈ Finset.range K, ∑ j ∈ GF.filter (· ∈ H ∩ dyadicBlock (ν k)), |x j| := by
              rw [Finset.sum_biUnion]
              intro k₁ _ k₂ _ hne
              refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
              exact disjoint_left.mp (dyadicBlock_pairwiseDisjoint (hν_inj.ne hne))
                (Finset.mem_filter.mp hj₁).2.2 (Finset.mem_filter.mp hj₂).2.2
          _ ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              let Jk := GF.filter (· ∈ H ∩ dyadicBlock (ν k))
              have hJk_eq : ∑ j ∈ Jk, |x j| =
                  (Jk.card : ℝ) * ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹ := by
                calc ∑ j ∈ Jk, |x j|
                    = ∑ _j ∈ Jk, ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹ :=
                      Finset.sum_congr rfl fun j hj ↦ by
                        rw [hx_apply_mem k (Finset.mem_filter.mp hj).2,
                          abs_of_nonneg (by positivity)]
                  _ = (Jk.card : ℝ) * ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹ := by simp
              have hJk_le : (Jk.card : ℝ) ≤ ((2 : ℝ) ^ ((ν k : ℕ) - 1)) / (ν k : ℝ) := by
                have hsubF : (Jk : Set ℕ+) ⊆ F ∩ dyadicBlock (ν k) := fun j hj ↦
                  ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,
                    (Finset.mem_filter.mp hj).2.2⟩
                have hnc : Jk.card ≤ (F ∩ dyadicBlock (ν k)).ncard := by
                  rw [← Set.ncard_coe_finset]
                  exact ncard_le_ncard hsubF ((hblk_fin (ν k)).subset inter_subset_right)
                exact (Nat.cast_le.mpr hnc).trans (hF_mem.2 (ν k))
              rw [hJk_eq]
              calc (Jk.card : ℝ) * ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹
                  ≤ (((2 : ℝ) ^ ((ν k : ℕ) - 1)) / (ν k : ℝ)) *
                      ((H ∩ dyadicBlock (ν k)).ncard : ℝ)⁻¹ :=
                    mul_le_mul_of_nonneg_right hJk_le (by positivity)
                _ = ratio (ν k) := by dsimp only [ratio]; ring
                _ ≤ (1 / 2 : ℝ) ^ k := hν_ratio k
          _ ≤ 2 := by
              have hgs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
                summable_geometric_of_lt_one (by norm_num) (by norm_num)
              calc ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k
                  ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k := hgs.sum_le_tsum _ fun _ _ ↦ by positivity
                _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
                _ = 2 := by norm_num
      linarith
    have hx_exh := hall x hx_fin
    rw [hx_coord, isExhMem_iff_forall_pos] at hx_exh
    obtain ⟨B, hB⟩ := hx_exh (1 / 2) (by positivity)
    let k₀ : ℕ := B.sup Subtype.val + 1
    let S₀ : Finset ℕ+ := ((hblk_fin (ν k₀)).subset (inter_subset_right (s := H))).toFinset
    have hS₀_mem : (S₀ : Set ℕ+) ∈ intervalFarahFamily := by
      rw [intervalFarahFamily_def]
      exact block_subset_mem_intervalFarahFamilyGen dyadicBlock_pairwiseDisjoint hblk_fin
        farahBlockFamily (ν k₀) ((Finite.coe_toFinset _).trans_subset inter_subset_right)
    have hsum1 : ∑ j ∈ S₀, |coordProj (B : Set ℕ+)ᶜ x j| = 1 := by
      have hdisjB : ∀ j ∈ S₀, j ∉ (B : Set ℕ+) := fun j hj hjB ↦ by
        have hj_blk : j ∈ dyadicBlock (ν k₀) := ((Finite.mem_toFinset _).mp hj).2
        have h1 : k₀ ≤ (ν k₀ : ℕ) := hν_mono.id_le k₀
        have h2 : (ν k₀ : ℕ) ≤ 2 ^ ((ν k₀ : ℕ) - 1) := by
          have hq := one_le_dyadic_farah_quota (ν k₀)
          exact (Nat.le_div_iff_mul_le (ν k₀).pos).mp hq |>.trans' (by omega)
        have h3 : 2 ^ ((ν k₀ : ℕ) - 1) ≤ (j : ℕ) := (mem_dyadicBlock_iff.mp hj_blk).1
        have h4 : (j : ℕ) ≤ B.sup Subtype.val :=
          Finset.le_sup (f := Subtype.val) (Finset.mem_coe.mp hjB)
        have hk₀_def : k₀ = B.sup Subtype.val + 1 := rfl
        omega
      calc ∑ j ∈ S₀, |coordProj (B : Set ℕ+)ᶜ x j|
          = ∑ _j ∈ S₀, ((H ∩ dyadicBlock (ν k₀)).ncard : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hjB : j ∈ (B : Set ℕ+)ᶜ := hdisjB j hj
              rw [coordProj_apply_of_mem hjB,
                hx_apply_mem k₀ ((Finite.mem_toFinset _).mp hj),
                abs_of_nonneg (by positivity)]
        _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : S₀.card = (H ∩ dyadicBlock (ν k₀)).ncard := by
              have hcoe : (S₀ : Set ℕ+) = H ∩ dyadicBlock (ν k₀) := Finite.coe_toFinset _
              rw [← hcoe, Set.ncard_coe_finset]
            have hpos : 0 < (H ∩ dyadicBlock (ν k₀)).ncard :=
              (ncard_pos ((hblk_fin (ν k₀)).subset inter_subset_right)).mpr (hν_ne k₀)
            rw [hcard, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)] at hB
    have hle1 : ENNReal.ofReal 1 ≤ ⨆ (G : Finset ℕ+) (_ : (G : Set ℕ+) ∈ intervalFarahFamily),
        ENNReal.ofReal (∑ j ∈ G, |coordProj (B : Set ℕ+)ᶜ x j|) := by
      rw [← hsum1]
      exact le_iSup₂_of_le S₀ hS₀_mem le_rfl
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 1 / 2)).mp
      (hle1.trans_lt hB)
    linarith
  · let y : ℕ+ → ℝ := coordProj H x
    let c : ℝ := min 1 (ε / 2)
    have hc_pos : 0 < c := lt_min zero_lt_one (half_pos hε)
    let M : ℝ := (combENorm intervalFarahFamily y).toReal
    have hy_lt : combENorm intervalFarahFamily y < ⊤ := isFinMem_iff.mp hx_fin
    have hblk_pick (n : ℕ+) :
        ∃ Fn : Finset ℕ+, (Fn : Set ℕ+) ⊆ dyadicBlock n ∧
          Fn.card ≤ 2 ^ ((n : ℕ) - 1) / (n : ℕ) ∧
          c * (∑ j ∈ dyadicBlockFinset n, |y j|) ≤ ∑ j ∈ Fn, |y j| := by
      by_cases hne : (H ∩ dyadicBlock n).Nonempty
      · let Sn : Finset ℕ+ := ((hblk_fin n).subset (inter_subset_right (s := H))).toFinset
        let qn : ℕ := 2 ^ ((n : ℕ) - 1) / (n : ℕ)
        let mn : ℕ := min qn Sn.card
        obtain ⟨Fn, hFn_sub, hFn_card, hFn_sum⟩ :=
          exists_powersetCard_sum_ge Sn (min_le_right qn Sn.card) (fun j ↦ |y j|)
        refine ⟨Fn, fun j hj ↦ ((Finite.mem_toFinset _).mp (hFn_sub hj)).2,
          hFn_card ▸ min_le_left qn Sn.card, ?_⟩
        have hsum_eq : ∑ j ∈ dyadicBlockFinset n, |y j| = ∑ j ∈ Sn, |y j| := by
          have hSn_eq : Sn = (dyadicBlockFinset n).filter (· ∈ H) := by
            ext j
            rw [Finite.mem_toFinset, mem_inter_iff, Finset.mem_filter,
              ← Finset.mem_coe, coe_dyadicBlockFinset, and_comm]
          rw [hSn_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjH : j ∈ H
          · simp [hjH]
          · simp [y, hjH]
        rw [hsum_eq]
        have hSn_card : Sn.card = (H ∩ dyadicBlock n).ncard := by
          have hcoe : (Sn : Set ℕ+) = H ∩ dyadicBlock n := Finite.coe_toFinset _
          rw [← hcoe, Set.ncard_coe_finset]
        have hSn_pos : 0 < Sn.card := by
          rw [hSn_card]
          exact (ncard_pos ((hblk_fin n).subset inter_subset_right)).mpr hne
        have hmn_ge : c * (Sn.card : ℝ) ≤ (mn : ℝ) := by
          dsimp only [mn]
          rcases le_total qn Sn.card with hle | hge
          · rw [min_eq_left hle]
            have hqn_pos : 1 ≤ qn := one_le_dyadic_farah_quota n
            have hdiv : ((2 : ℝ) ^ ((n : ℕ) - 1)) / (n : ℝ) ≤ 2 * (qn : ℝ) := by
              have hmod := Nat.div_add_mod (2 ^ ((n : ℕ) - 1)) (n : ℕ)
              have hrem : 2 ^ ((n : ℕ) - 1) % (n : ℕ) < (n : ℕ) := Nat.mod_lt _ n.pos
              have hnat : 2 ^ ((n : ℕ) - 1) ≤ (n : ℕ) * (2 * qn) := by
                dsimp only [qn] at hqn_pos ⊢
                nlinarith
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
              rw [div_le_iff₀ hn_pos]
              have hcast : (((2 ^ ((n : ℕ) - 1) : ℕ) : ℝ)) ≤
                  (((n : ℕ) * (2 * qn) : ℕ) : ℝ) := by exact_mod_cast hnat
              push_cast at hcast; linarith
            have hb := hbound n hne
            have hden_pos : (0 : ℝ) < (n : ℝ) * (Sn.card : ℝ) := by
              have : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
              have : 0 < (Sn.card : ℝ) := Nat.cast_pos.mpr hSn_pos
              positivity
            rw [← hSn_card, le_div_iff₀ hden_pos] at hb
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
            have hε_Sn : ε * (Sn.card : ℝ) ≤ 2 * (qn : ℝ) := by
              have h1 : ε * (Sn.card : ℝ) ≤ ((2 : ℝ) ^ ((n : ℕ) - 1)) / (n : ℝ) := by
                rw [le_div_iff₀ hn_pos]; linarith
              exact h1.trans hdiv
            have hc_le : c ≤ ε / 2 := min_le_right 1 (ε / 2)
            calc c * (Sn.card : ℝ)
                ≤ (ε / 2) * (Sn.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)
              _ ≤ (qn : ℝ) := by linarith
          · rw [min_eq_right hge]
            have hc1 : c ≤ 1 := min_le_left 1 (ε / 2)
            nlinarith [ (Nat.cast_nonneg Sn.card : (0 : ℝ) ≤ Sn.card) ]
        have hSn_rpos : (0 : ℝ) < (Sn.card : ℝ) := Nat.cast_pos.mpr hSn_pos
        refine le_of_mul_le_mul_left ?_ hSn_rpos
        calc (Sn.card : ℝ) * (c * ∑ j ∈ Sn, |y j|)
            = (c * (Sn.card : ℝ)) * ∑ j ∈ Sn, |y j| := by ring
          _ ≤ (mn : ℝ) * ∑ j ∈ Sn, |y j| :=
              mul_le_mul_of_nonneg_right hmn_ge (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          _ ≤ (Sn.card : ℝ) * ∑ j ∈ Fn, |y j| := hFn_sum
      · refine ⟨∅, Finset.coe_empty ▸ empty_subset _, Nat.zero_le _, ?_⟩
        have h0 : ∑ j ∈ dyadicBlockFinset n, |y j| = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hj_blk : j ∈ dyadicBlock n := coe_dyadicBlockFinset n ▸ Finset.mem_coe.mpr hj
          have hj_notH : j ∉ H := fun hjH ↦ hne ⟨j, hjH, hj_blk⟩
          simp [y, hj_notH]
        rw [h0, mul_zero, Finset.sum_empty]
    choose Fn hFn_sub hFn_card hFn_sum using hblk_pick
    have hex_blk (j : ℕ+) : ∃ n : ℕ+, j ∈ dyadicBlock n :=
      mem_iUnion.mp (iUnion_dyadicBlock ▸ mem_univ j)
    choose blkOf hblkOf using hex_blk
    have hsum_l1 : Summable (fun j : ℕ+ ↦ |y j|) := by
      refine summable_of_sum_le (c := M / c) (fun _ ↦ abs_nonneg _) fun S ↦ ?_
      let J : Finset ℕ+ := S.image blkOf
      let F : Finset ℕ+ := J.biUnion Fn
      have hF_mem : (F : Set ℕ+) ∈ intervalFarahFamily := by
        rw [intervalFarahFamily_def]
        refine genFarahFamily_subset_intervalFarahFamilyGen dyadicBlock farahBlockFamily ?_
        rw [← farahFamily_def, mem_farahFamily_iff]
        refine ⟨F.finite_toSet, fun n ↦ ?_⟩
        by_cases hnJ : n ∈ J
        · have hinter : (F : Set ℕ+) ∩ dyadicBlock n = (Fn n : Set ℕ+) := by
            ext j
            simp only [F, Finset.coe_biUnion, mem_inter_iff, mem_iUnion, Finset.mem_coe]
            refine ⟨fun ⟨⟨m, _, hjm⟩, hjn⟩ ↦ ?_, fun hjn ↦ ⟨⟨n, hnJ, hjn⟩, hFn_sub n hjn⟩⟩
            have hmn : m = n := by
              by_contra hne
              exact disjoint_left.mp (dyadicBlock_pairwiseDisjoint hne) (hFn_sub m hjm) hjn
            exact hmn ▸ hjm
          rw [hinter, Set.ncard_coe_finset]
          have hmul : (Fn n).card * (n : ℕ) ≤ 2 ^ ((n : ℕ) - 1) :=
            (Nat.le_div_iff_mul_le n.pos).mp (hFn_card n)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
          rw [le_div_iff₀ hn_pos]
          exact_mod_cast hmul
        · have hinter : (F : Set ℕ+) ∩ dyadicBlock n = ∅ := by
            ext j
            simp only [F, Finset.coe_biUnion, mem_inter_iff, mem_iUnion, Finset.mem_coe,
              mem_empty_iff_false, iff_false, not_and]
            rintro ⟨m, hmJ, hjm⟩ hjn
            have hmn : m = n := by
              by_contra hne
              exact disjoint_left.mp (dyadicBlock_pairwiseDisjoint hne) (hFn_sub m hjm) hjn
            exact hnJ (hmn ▸ hmJ)
          rw [hinter, ncard_empty, Nat.cast_zero]
          positivity
      have hF_le_M : ∑ j ∈ F, |y j| ≤ M := by
        have hle_enorm : ENNReal.ofReal (∑ j ∈ F, |y j|) ≤ combENorm intervalFarahFamily y := by
          rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
          exact le_iSup₂_of_le F hF_mem le_rfl
        have h1 := ENNReal.toReal_mono hy_lt.ne hle_enorm
        rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
      have hS_sub : S ⊆ J.biUnion dyadicBlockFinset := fun j hjS ↦
        Finset.mem_biUnion.mpr ⟨blkOf j, Finset.mem_image_of_mem blkOf hjS,
          Finset.mem_coe.mp (coe_dyadicBlockFinset (blkOf j) ▸ hblkOf j)⟩
      have hJ_le : c * (∑ j ∈ S, |y j|) ≤ ∑ j ∈ F, |y j| := by
        calc c * ∑ j ∈ S, |y j|
            ≤ c * ∑ j ∈ J.biUnion dyadicBlockFinset, |y j| :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ abs_nonneg _) hc_pos.le
          _ = ∑ n ∈ J, c * ∑ j ∈ dyadicBlockFinset n, |y j| := by
              rw [Finset.sum_biUnion, Finset.mul_sum]
              intro n₁ _ n₂ _ hne
              exact Finset.disjoint_coe.mp
                (coe_dyadicBlockFinset n₁ ▸ coe_dyadicBlockFinset n₂ ▸
                  dyadicBlock_pairwiseDisjoint hne)
          _ ≤ ∑ n ∈ J, ∑ j ∈ Fn n, |y j| := Finset.sum_le_sum fun n _ ↦ hFn_sum n
          _ = ∑ j ∈ F, |y j| := by
              dsimp only [F]
              rw [Finset.sum_biUnion]
              intro n₁ _ n₂ _ hne
              exact Finset.disjoint_coe.mp <| Disjoint.mono (hFn_sub n₁) (hFn_sub n₂)
                (dyadicBlock_pairwiseDisjoint hne)
      rw [le_div_iff₀' hc_pos]
      exact hJ_le.trans hF_le_M
    exact isExhMem_of_summable_abs intervalFarahFamily hsum_l1

/-- **$F_\sigma$ complexity of $\mathcal{H}(\mathrm{iFh}, \neg c_0)$ (Proposition 5.2,
`ZOO-fin.tex:849–853`)**. -/
theorem isCantorFSigma_noC0Ideal_intervalFarahFamily :
    IsCantorFSigma (noC0Ideal intervalFarahFamily) := by
  classical
  rw [isCantorFSigma_iff_exists_cantorClosed]
  let C : ℕ → Set (Set ℕ+) := fun K ↦
    {H : Set ℕ+ | ∀ n : ℕ+,
      ((H ∩ dyadicBlock n).ncard : ℝ) * (n : ℝ) ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ ((n : ℕ) - 1)}
  refine ⟨C, fun K ↦ ?_, ?_⟩
  · rw [isCantorClosed_iff]
    have heq : setToCantor '' C K = ⋂ n : ℕ+,
        {x : ℕ+ → Bool |
          (∑ j ∈ dyadicBlockFinset n, if x j = true then (1 : ℝ) else 0) * (n : ℝ) ≤
            ((K : ℝ) + 1) * (2 : ℝ) ^ ((n : ℕ) - 1)} := by
      ext x
      simp only [C, mem_image, mem_iInter, mem_ofPred_eq]
      have hcard_eq (H : Set ℕ+) (n : ℕ+) :
          ((H ∩ dyadicBlock n).ncard : ℝ) =
            ∑ j ∈ dyadicBlockFinset n, if setToCantor H j = true then (1 : ℝ) else 0 := by
        have hfin_eq : H ∩ dyadicBlock n =
            ((dyadicBlockFinset n).filter (· ∈ H) : Set ℕ+) := by
          ext j
          rw [mem_inter_iff, Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe,
            coe_dyadicBlockFinset, and_comm]
        rw [hfin_eq, Set.ncard_coe_finset, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ H <;> simp [hj]
      refine ⟨fun ⟨H, hH, hHx⟩ n ↦ ?_,
        fun hx ↦ ⟨setToCantor.symm x, fun n ↦ ?_, setToCantor.apply_symm_apply x⟩⟩
      · subst hHx; rw [← hcard_eq]; exact hH n
      · rw [hcard_eq, setToCantor.apply_symm_apply]; exact hx n
    rw [heq]
    refine isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const
    refine (continuous_sum_finset (dyadicBlockFinset n) fun j _ ↦ ?_).mul continuous_const
    exact (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp (continuous_apply j)
  · ext H
    rw [noC0Ideal_intervalFarahFamily_eq, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨ε, hε, hbound⟩ ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
    · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun n ↦ ?_⟩
      by_cases hne : (H ∩ dyadicBlock n).Nonempty
      · have hb := hbound n hne
        have hcard_pos : 0 < (H ∩ dyadicBlock n).ncard :=
          (ncard_pos ((coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).subset
            inter_subset_right)).mpr hne
        have hden_pos : (0 : ℝ) < (n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ) := by
          have : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
          have : 0 < ((H ∩ dyadicBlock n).ncard : ℝ) := Nat.cast_pos.mpr hcard_pos
          positivity
        have h1 : (1 / ((K : ℝ) + 1)) * ((n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ)) ≤
            (2 : ℝ) ^ ((n : ℕ) - 1) := by
          have hle := hK.le.trans hb
          rwa [le_div_iff₀ hden_pos] at hle
        have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        calc ((H ∩ dyadicBlock n).ncard : ℝ) * (n : ℝ)
            = ((K : ℝ) + 1) * ((1 / ((K : ℝ) + 1)) *
                ((n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ))) := by field_simp
          _ ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ ((n : ℕ) - 1) :=
              mul_le_mul_of_nonneg_left h1 hK_pos.le
      · rw [not_nonempty_iff_eq_empty.mp hne, ncard_empty, Nat.cast_zero, zero_mul]
        positivity
    · refine ⟨1 / ((K : ℝ) + 1), by positivity, fun n hne ↦ ?_⟩
      have hcard_pos : 0 < (H ∩ dyadicBlock n).ncard :=
        (ncard_pos ((coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).subset
          inter_subset_right)).mpr hne
      have hden_pos : (0 : ℝ) < (n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ) := by
        have : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
        have : 0 < ((H ∩ dyadicBlock n).ncard : ℝ) := Nat.cast_pos.mpr hcard_pos
        positivity
      rw [le_div_iff₀ hden_pos]
      have hKn := hK n
      have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      calc (1 / ((K : ℝ) + 1)) * ((n : ℝ) * ((H ∩ dyadicBlock n).ncard : ℝ))
          = (((H ∩ dyadicBlock n).ncard : ℝ) * (n : ℝ)) / ((K : ℝ) + 1) := by ring
        _ ≤ (((K : ℝ) + 1) * (2 : ℝ) ^ ((n : ℕ) - 1)) / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_right hKn hK_pos.le
        _ = (2 : ℝ) ^ ((n : ℕ) - 1) := by field_simp

end IntervalFarahIdeals

end Papers.arxiv_2404_01733
