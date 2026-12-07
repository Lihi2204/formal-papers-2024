module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kořenek, Pavel Sanda, Jaroslav
   Hlinka, "Higher order definition of causality by optimally conditioned transfer entropy",
   arXiv:2409.08295 (v2), https://arxiv.org/abs/2409.08295v2, DOI:
   https://doi.org/10.1103/PhysRevE.111.L042302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08295.Defs

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# General Theory of Optimally Conditioned Transfer Entropy

General information-theoretic, hypergraph-monotonicity, mediation, single-cause, partial
information decomposition (PID), and Pearl-interventional causality theorems from Kořenek, Sanda,
and Hlinka, *Higher order definition of causality by optimally conditioned transfer entropy*
(`arXiv:2409.08295v2`, `Phys. Rev. E` 111, L042302, 2025), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_08295.hasCausalEffect_iff_octe_pos`,
  `Papers.arxiv_2409_08295.octe_le_condMutualInfoRV`,
  `Papers.arxiv_2409_08295.octe_le_multivariateTE`,
  `Papers.arxiv_2409_08295.octe_le_pairwiseTE`,
  `Papers.arxiv_2409_08295.octe_le_mutualInfoRV`,
  `Papers.arxiv_2409_08295.HasCausalEffect.mutualInfoRV_pos`,
  `Papers.arxiv_2409_08295.octe_eq_zero_of_condMutualInfoRV_eq_zero`: positivity, transfer-entropy
  and mutual-information upper bounds, and zero-conditioning collapse of OCTE.
- `Papers.arxiv_2409_08295.condMutualInfoRV_subFamily_union`,
  `Papers.arxiv_2409_08295.octe_mono`,
  `Papers.arxiv_2409_08295.hasCausalEffect_mono`,
  `Papers.arxiv_2409_08295.exists_minimalCausalSet_of_hasCausalEffect`,
  `Papers.arxiv_2409_08295.isMinimalCausalSet_of_erase`: chain rule for disjoint source unions,
  source-set monotonicity of OCTE and causal effects, and existence of minimal causal sets.
- `Papers.arxiv_2409_08295.octe_eq_zero_of_mediated`,
  `Papers.arxiv_2409_08295.hasCausalEffect_singleton_mediator`,
  `Papers.arxiv_2409_08295.octe_singleCause_system`: Markov mediation filtering and exact
  characterization of single-cause systems with independent background variables.
- `Papers.arxiv_2409_08295.condMutualInfoRV_eq_ofReal_condMutualInfoRVReal`,
  `Papers.arxiv_2409_08295.octe_eq_ofReal_octeReal`,
  `Papers.arxiv_2409_08295.octePID_satisfies_williamsBeer`,
  `Papers.arxiv_2409_08295.naive_octe_synergy_violates_pid`: finite-alphabet real bridge,
  three-variable Williams–Beer PID realization, and refutation of naive OCTE synergy.
- `Papers.arxiv_2409_08295.xor_interventional_causality`: comparison of Pearl total effect,
  controlled direct effect, and subset-invariant interventional direct causal effect on XOR.

## Source correspondence

- Chain rule for conditional mutual information: `main.tex` line 152.
- Mutual information as a necessary condition for causal effect: `main.tex` line 161.
- Positivity, conditioning bounds, monotonicity under inclusion, and single-cause linear system:
  `main.tex` lines 188–206.
- Three-variable partial information decomposition from OCTE vs. naive synergy: `main.tex` line 210.
- Pearl total effect, controlled direct effect, and subset-invariant interventional direct causal
  effect on XOR: `main.tex` lines 278–286.
- Mediation / Markov chain filtering: `main.tex` lines 350–352 (`Fig. \ref{fig:neuron}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2409_08295

section SubFamilyHelpers

variable {Ω ι β : Type*} [MeasurableSpace Ω]
  {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
  [∀ i, Nonempty (α i)]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

private lemma pos_biInf_finset {γ : Type*} (s : Finset γ) (hs : s.Nonempty)
    (f : γ → ℝ≥0∞) :
    0 < ⨅ x ∈ s, f x ↔ ∀ x ∈ s, 0 < f x := by
  classical
  refine ⟨fun h x hx ↦ h.trans_le (iInf₂_le x hx), fun h ↦ ?_⟩
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using h a (Finset.mem_singleton_self a)
    · simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
      exact lt_inf_iff.mpr ⟨h a (Finset.mem_insert_self a t),
        ih ht fun x hx ↦ h x (Finset.mem_insert_of_mem hx)⟩

private lemma condMutualInfoRV_comp_left_equiv {α₁ α₂ γ : Type*}
    [MeasurableSpace α₁] [StandardBorelSpace α₁] [Nonempty α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂]
    [MeasurableSpace γ]
    (e : α₁ ≃ᵐ α₂) {U : Ω → α₁} {V : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV (e ∘ U) V Z P = condMutualInfoRV U V Z P := by
  refine le_antisymm ?_ ?_
  · exact condMutualInfoRV_comp_left_le (X := U) (Y := V) (Z := Z) (P := P)
      hU hV hZ (f := fun p : α₁ × γ ↦ e p.1) (e.measurable.comp measurable_fst)
  · have heU : AEMeasurable (e ∘ U) P := e.measurable.comp_aemeasurable hU
    have h2 := condMutualInfoRV_comp_left_le (X := e ∘ U) (Y := V) (Z := Z) (P := P)
      heU hV hZ (f := fun p : α₂ × γ ↦ e.symm p.1) (e.symm.measurable.comp measurable_fst)
    simpa [Function.comp_def] using h2

private lemma condMutualInfoRV_comp_cond_of_leftInv {α' γ γ' : Type*}
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace γ] [MeasurableSpace γ']
    {U : Ω → α'} {V : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P)
    {g : γ → γ'} (hg : Measurable g) {h : γ' → γ} (hh : Measurable h)
    (hinv : ∀ ω, h (g (Z ω)) = Z ω) :
    condMutualInfoRV U V (g ∘ Z) P = condMutualInfoRV U V Z P := by
  let Z₀ := hZ.mk Z
  have hZ₀ : Measurable Z₀ := hZ.measurable_mk
  have haeZ : Z =ᵐ[P] Z₀ := hZ.ae_eq_mk
  have hae_hgZ : ∀ᵐ ω ∂P, h (g (Z₀ ω)) = Z₀ ω := by
    filter_upwards [haeZ] with ω hω
    rw [← hω, hinv ω]
  let ρ := P.map fun ω ↦ (Z ω, (U ω, V ω))
  let ρ' := P.map fun ω ↦ (g (Z ω), (U ω, V ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (U ω, V ω))) P := hZ.prodMk (hU.prodMk hV)
  have hm_ρ' : AEMeasurable (fun ω ↦ (g (Z ω), (U ω, V ω))) P :=
    (hg.comp_aemeasurable hZ).prodMk (hU.prodMk hV)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρ' :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ' MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ'_map : ρ' = ρ.map (Prod.map g id) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hg.prodMap measurable_id).aemeasurable hm_ρ]
    rfl
  have hfst : ρ.fst = P.map Z₀ := by
    rw [Measure.fst_map_prodMk₀ hZ (hU.prodMk hV), Measure.map_congr haeZ]
  have hfst' : ρ'.fst = ρ.fst.map g := by
    rw [hρ'_map, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst (hg.prodMap measurable_id),
      Measure.map_map hg measurable_fst]
    rfl
  let κ' : Kernel γ' (α' × β) := Kernel.comap ρ.condKernel h hh
  have hcomp' : ρ' = ρ'.fst ⊗ₘ κ' := by
    rw [hfst', hρ'_map]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (hg.prodMap measurable_id) hs,
      Measure.compProd_apply ((hg.prodMap measurable_id) hs),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
    have hmeas1 : Measurable fun z : γ ↦ ρ.condKernel z (Prod.mk z ⁻¹' (Prod.map g id ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left ((hg.prodMap measurable_id) hs)
    have hmeas2 : Measurable fun z : γ ↦ κ' (g z) (Prod.mk (g z) ⁻¹' s) :=
      (Kernel.measurable_kernel_prodMk_left hs).comp hg
    rw [hfst, lintegral_map hmeas1 hZ₀, lintegral_map hmeas2 hZ₀]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_hgZ] with ω hω
    dsimp only [Function.comp_apply, κ']
    rw [Kernel.comap_apply, hω]
    rfl
  have hae' := eq_condKernel_of_measure_eq_compProd κ' hcomp'
  have hmeas_mi : Measurable fun z : γ ↦ mutualInfo (ρ.condKernel z) := by
    have heq : (fun z ↦ mutualInfo (ρ.condKernel z)) =
        fun z ↦ klDiv (ρ.condKernel z)
          (Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel) z) := by
      ext z
      rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
      rfl
    rw [heq]
    exact Kernel.measurable_klDiv ρ.condKernel
      (Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel))
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  change ∫⁻ z', mutualInfo (ρ'.condKernel z') ∂ρ'.fst =
    ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
  have h1 : ∫⁻ z', mutualInfo (ρ'.condKernel z') ∂ρ'.fst =
      ∫⁻ z', mutualInfo (ρ.condKernel (h z')) ∂ρ'.fst := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae'] with z' hz'
    rw [← hz', Kernel.comap_apply]
  rw [h1, hfst']
  change ∫⁻ z', ((fun z ↦ mutualInfo (ρ.condKernel z)) ∘ h) z' ∂Measure.map g ρ.fst =
    ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
  rw [lintegral_map (hmeas_mi.comp hh) hg, hfst]
  change ∫⁻ z, (((fun z ↦ mutualInfo (ρ.condKernel z)) ∘ h) ∘ g) z ∂Measure.map Z₀ P =
    ∫⁻ z, mutualInfo (ρ.condKernel z) ∂Measure.map Z₀ P
  rw [lintegral_map ((hmeas_mi.comp hh).comp hg) hZ₀, lintegral_map hmeas_mi hZ₀]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_hgZ] with ω hω
  simp only [Function.comp_apply, hω]

private lemma condMutualInfoRV_subFamily_singleton_left
    {X : Π i : ι, Ω → α i} {Y : Ω → β} {γ : Type*} [MeasurableSpace γ]
    {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (i : ι) :
    condMutualInfoRV (subFamily X {i}) Y Z P = condMutualInfoRV (X i) Y Z P := by
  let e : (Π j : ({i} : Finset ι), α j) ≃ᵐ α i :=
    { toEquiv :=
        { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
          invFun := fun a ⟨j, hj⟩ ↦ by
            have hji : j = i := Finset.mem_singleton.mp hj
            subst hji
            exact a
          left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
            have hji : j = i := Finset.mem_singleton.mp hj
            subst hji
            rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun ⟨j, hj⟩ ↦ by
        have hji : j = i := Finset.mem_singleton.mp hj
        subst hji
        exact measurable_id }
  have hcomp : e ∘ subFamily X {i} = X i := by
    ext ω
    rfl
  have h := condMutualInfoRV_comp_left_equiv e (aemeasurable_subFamily hX {i}) hY hZ
  rw [hcomp] at h
  exact h.symm

omit [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)] in
private lemma condMutualInfoRV_subFamily_singleton_cond
    {α' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    {U : Ω → α'} {Y : Ω → β} {X : Π i : ι, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    condMutualInfoRV U Y (subFamily X {i}) P = condMutualInfoRV U Y (X i) P := by
  let g : α i → Π j : ({i} : Finset ι), α j := fun a ⟨j, hj⟩ ↦ by
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji
    exact a
  let h : (Π j : ({i} : Finset ι), α j) → α i := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  have hg : Measurable g := Measurable.of_eval fun ⟨j, hj⟩ ↦ by
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji
    exact measurable_id
  have hh : Measurable h := measurable_pi_apply _
  have hcomp : g ∘ X i = subFamily X {i} := by
    funext ω ⟨j, hj⟩
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji
    rfl
  conv_lhs => rw [← hcomp]
  exact condMutualInfoRV_comp_cond_of_leftInv hU hY (hX i) hg hh fun _ ↦ rfl

omit [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)] in
private lemma condMutualInfoRV_subFamily_empty
    {α' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    {U : Ω → α'} {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) :
    condMutualInfoRV U Y (subFamily X ∅) P = mutualInfoRV U Y P := by
  have hX0 : AEMeasurable (subFamily X ∅) P := aemeasurable_subFamily hX ∅
  have hconst : subFamily X ∅ = fun _ ↦ (default : Π i : (∅ : Finset ι), α i) := by
    funext ω j
    exact False.elim (Finset.notMem_empty j.1 j.2)
  have h0 : mutualInfoRV U (subFamily X ∅) P = 0 := by
    rw [mutualInfoRV_eq_zero_iff_indepFun hU hX0, hconst]
    exact indepFun_const_right U (default : Π i : (∅ : Finset ι), α i)
  have hprod : mutualInfoRV U (fun ω ↦ (Y ω, subFamily X ∅ ω)) P = mutualInfoRV U Y P := by
    refine le_antisymm ?_ ?_
    · let emb : β → β × (Π i : (∅ : Finset ι), α i) :=
        fun y ↦ (y, (default : Π i : (∅ : Finset ι), α i))
      have hemb : Measurable emb := measurable_id.prodMk measurable_const
      have hpair : (fun ω ↦ (Y ω, subFamily X ∅ ω)) = emb ∘ Y := by
        funext ω
        exact Prod.ext rfl (funext fun ⟨i, hi⟩ ↦ False.elim (Finset.notMem_empty i hi))
      rw [hpair]
      exact mutualInfoRV_comp_le (f := id) (g := emb) hU hY measurable_id hemb
    · exact mutualInfoRV_comp_le (f := id) (g := Prod.fst) hU (hY.prodMk hX0)
        measurable_id measurable_fst
  have hchain := mutualInfoRV_prod_right_eq_add hU hY hX0
  rw [hprod, h0, zero_add] at hchain
  exact hchain.symm

end SubFamilyHelpers

section ChainRuleUnion

variable {Ω ι β : Type*} [MeasurableSpace Ω] [DecidableEq ι]
  {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
  [∀ i, Nonempty (α i)]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- **Chain rule for conditional mutual information of disjoint source unions**: for disjoint
source subsets `I` and `D`,
`I(X_{I ∪ D}; Y | X_S) = I(X_I; Y | X_S) + I(X_D; Y | X_{I ∪ S})`. -/
theorem condMutualInfoRV_subFamily_union {X : Π i : ι, Ω → α i} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P)
    {I D : Finset ι} (hID : Disjoint I D) (S : Finset ι) :
    condMutualInfoRV (subFamily X (I ∪ D)) Y (subFamily X S) P =
      condMutualInfoRV (subFamily X I) Y (subFamily X S) P +
        condMutualInfoRV (subFamily X D) Y (subFamily X (I ∪ S)) P := by
  have hXI : AEMeasurable (subFamily X I) P := aemeasurable_subFamily hX I
  have hXD : AEMeasurable (subFamily X D) P := aemeasurable_subFamily hX D
  have hXS : AEMeasurable (subFamily X S) P := aemeasurable_subFamily hX S
  have hXIS : AEMeasurable (subFamily X (I ∪ S)) P := aemeasurable_subFamily hX (I ∪ S)
  let eID : (Π k : (I ∪ D : Finset ι), α k) ≃ᵐ (Π i : I, α i) × (Π j : D, α j) :=
    { toEquiv :=
        { toFun := fun f ↦ (fun i ↦ f ⟨i.1, Finset.mem_union_left _ i.2⟩,
            fun j ↦ f ⟨j.1, Finset.mem_union_right _ j.2⟩)
          invFun := fun p k ↦ if hk : k.1 ∈ I then p.1 ⟨k.1, hk⟩
            else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
          left_inv := fun f ↦ funext fun j ↦ by
            rcases j with ⟨k, hk⟩
            dsimp only
            split_ifs <;> rfl
          right_inv := fun ⟨p₁, p₂⟩ ↦ by
            ext1
            · funext j
              rcases j with ⟨k, hk⟩
              dsimp only
              simp only [hk, ↓reduceDIte]
            · funext j
              rcases j with ⟨k, hk⟩
              have hkI : k ∉ I := Finset.disjoint_right.mp hID hk
              dsimp only
              simp only [hkI, ↓reduceDIte] }
      measurable_toFun :=
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
          (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      measurable_invFun := Measurable.of_eval fun k ↦ by
        change Measurable (fun p : (Π i : I, α i) × (Π j : D, α j) ↦
          if hk : k.1 ∈ I then p.1 ⟨k.1, hk⟩
          else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩ : _ → α k.1)
        by_cases hkI : k.1 ∈ I
        · simp only [hkI, ↓reduceDIte]
          exact (measurable_pi_apply _).comp measurable_fst
        · simp only [hkI, ↓reduceDIte]
          exact (measurable_pi_apply _).comp measurable_snd }
  have hleft : condMutualInfoRV (subFamily X (I ∪ D)) Y (subFamily X S) P =
      condMutualInfoRV (fun ω ↦ (subFamily X I ω, subFamily X D ω)) Y (subFamily X S) P := by
    have hcomp : eID ∘ subFamily X (I ∪ D) = fun ω ↦ (subFamily X I ω, subFamily X D ω) := by
      ext ω
      · rfl
      · rfl
    rw [← hcomp]
    exact (condMutualInfoRV_comp_left_equiv eID (aemeasurable_subFamily hX (I ∪ D)) hY hXS).symm
  let πIS : (Π k : (I ∪ S : Finset ι), α k) → (Π i : I, α i) × (Π j : S, α j) :=
    fun f ↦ (fun i ↦ f ⟨i.1, Finset.mem_union_left _ i.2⟩,
      fun j ↦ f ⟨j.1, Finset.mem_union_right _ j.2⟩)
  let σIS : (Π i : I, α i) × (Π j : S, α j) → (Π k : (I ∪ S : Finset ι), α k) :=
    fun p k ↦ if hk : k.1 ∈ I then p.1 ⟨k.1, hk⟩
      else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
  have hπIS : Measurable πIS :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hσIS : Measurable σIS := Measurable.of_eval fun k ↦ by
    dsimp only [σIS]
    by_cases hkI : k.1 ∈ I
    · simp only [hkI, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hkI, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd
  have hcond : condMutualInfoRV (subFamily X D) Y (fun ω ↦ (subFamily X I ω, subFamily X S ω)) P =
      condMutualInfoRV (subFamily X D) Y (subFamily X (I ∪ S)) P := by
    have hcomp : πIS ∘ subFamily X (I ∪ S) = fun ω ↦ (subFamily X I ω, subFamily X S ω) := by
      ext ω
      · rfl
      · rfl
    rw [← hcomp]
    refine condMutualInfoRV_comp_cond_of_leftInv hXD hY hXIS hπIS hσIS fun ω ↦ ?_
    funext j
    rcases j with ⟨k, hk⟩
    dsimp [πIS, σIS]
    split_ifs <;> rfl
  rw [hleft, ← hcond, condMutualInfoRV_comm (hXI.prodMk hXD) hY hXS,
    condMutualInfoRV_prod_right_eq_add hY hXI hXD hXS,
    condMutualInfoRV_comm hY hXI hXS,
    condMutualInfoRV_comm hY hXD (hXI.prodMk hXS)]

end ChainRuleUnion

section InformationTheoreticBounds

variable {Ω ι β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
  [∀ i, Nonempty (α i)]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- A source subset `X_I` has an unaccountable causal effect on `Y` if and only if its optimally
conditioned transfer entropy `OCTE_{X_I → Y}` is strictly positive. -/
theorem hasCausalEffect_iff_octe_pos (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) :
    HasCausalEffect X Y P I ↔ 0 < octe X Y P I := by
  rw [hasCausalEffect_iff, octe_def]
  have hne : (Finset.univ \ I).powerset.Nonempty :=
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  rw [pos_biInf_finset _ hne]
  simp only [Finset.mem_powerset]

/-- Optimally conditioned transfer entropy is bounded above by the conditional mutual information
given any subset `S ⊆ univ \ I` of the remaining sources. -/
theorem octe_le_condMutualInfoRV (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] {I S : Finset ι} (hS : S ⊆ Finset.univ \ I) :
    octe X Y P I ≤ condMutualInfoRV (subFamily X I) Y (subFamily X S) P := by
  rw [octe_def]
  exact iInf₂_le S (Finset.mem_powerset.mpr hS)

/-- Optimally conditioned transfer entropy is bounded above by multivariate transfer entropy
`TE_{X_I → Y}`. -/
theorem octe_le_multivariateTE (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) :
    octe X Y P I ≤ multivariateTE X Y P I := by
  rw [multivariateTE_def]
  exact octe_le_condMutualInfoRV X Y P (Finset.Subset.refl _)

/-- Singleton optimally conditioned transfer entropy is bounded above by classical pairwise
transfer entropy `TE_{X_i → Y}`. -/
theorem octe_le_pairwiseTE (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (i : ι) :
    octe X Y P {i} ≤ pairwiseTE X Y P i := by
  rw [pairwiseTE_def]
  exact octe_le_multivariateTE X Y P {i}

/-- Optimally conditioned transfer entropy is bounded above by the unconditional mutual
information `I(X_I; Y)` (obtained by conditioning on `S = ∅`). -/
theorem octe_le_mutualInfoRV {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P)
    (I : Finset ι) :
    octe X Y P I ≤ mutualInfoRV (subFamily X I) Y P := by
  rw [← condMutualInfoRV_subFamily_empty (aemeasurable_subFamily hX I) hX hY]
  exact octe_le_condMutualInfoRV X Y P (Finset.empty_subset _)

/-- Any source subset with an unaccountable causal effect on `Y` has strictly positive
unconditional mutual information `I(X_I; Y) > 0`. -/
theorem HasCausalEffect.mutualInfoRV_pos {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Finset ι} (h : HasCausalEffect X Y P I)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) :
    0 < mutualInfoRV (subFamily X I) Y P :=
  ((hasCausalEffect_iff_octe_pos X Y P I).mp h).trans_le (octe_le_mutualInfoRV hX hY I)

/-- If `I(X_I; Y | X_S) = 0` for some conditioning subset `S ⊆ univ \ I`, then `OCTE_{X_I → Y} = 0`
and `X_I` has no causal effect on `Y`. -/
theorem octe_eq_zero_of_condMutualInfoRV_eq_zero (X : Π i : ι, Ω → α i) (Y : Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] {I S : Finset ι} (hS : S ⊆ Finset.univ \ I)
    (h0 : condMutualInfoRV (subFamily X I) Y (subFamily X S) P = 0) :
    octe X Y P I = 0 ∧ ¬ HasCausalEffect X Y P I := by
  have hocte : octe X Y P I = 0 :=
    nonpos_iff_eq_zero.mp ((octe_le_condMutualInfoRV X Y P hS).trans_eq h0)
  refine ⟨hocte, fun h ↦ ?_⟩
  have hpos := (hasCausalEffect_iff_octe_pos X Y P I).mp h
  rw [hocte] at hpos
  exact lt_irrefl 0 hpos

/-- **Monotonicity of OCTE under source-set inclusion**:
`I ⊆ J → OCTE_{X_I → Y} ≤ OCTE_{X_J → Y}`. -/
theorem octe_mono {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) {I J : Finset ι} (hIJ : I ⊆ J) :
    octe X Y P I ≤ octe X Y P J := by
  conv_rhs => rw [octe_def]
  refine le_iInf₂ fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  have hSI : S ⊆ Finset.univ \ I :=
    hS.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hIJ)
  have hunion : I ∪ (J \ I) = J := Finset.union_sdiff_of_subset hIJ
  calc octe X Y P I
    _ ≤ condMutualInfoRV (subFamily X I) Y (subFamily X S) P :=
        octe_le_condMutualInfoRV X Y P hSI
    _ ≤ condMutualInfoRV (subFamily X I) Y (subFamily X S) P +
          condMutualInfoRV (subFamily X (J \ I)) Y (subFamily X (I ∪ S)) P :=
        le_self_add
    _ = condMutualInfoRV (subFamily X (I ∪ (J \ I))) Y (subFamily X S) P :=
        (condMutualInfoRV_subFamily_union hX hY Finset.disjoint_sdiff S).symm
    _ = condMutualInfoRV (subFamily X J) Y (subFamily X S) P := by
        rw [hunion]

/-- Any superset of a source set with an unaccountable causal effect also has a causal effect. -/
theorem hasCausalEffect_mono {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P)
    {I J : Finset ι} (hIJ : I ⊆ J) (hI : HasCausalEffect X Y P I) :
    HasCausalEffect X Y P J := by
  rw [hasCausalEffect_iff_octe_pos] at hI ⊢
  exact hI.trans_le (octe_mono hX hY hIJ)

/-- Every source set with an unaccountable causal effect contains a minimal (irreducible) causal
subset. -/
theorem exists_minimalCausalSet_of_hasCausalEffect (X : Π i : ι, Ω → α i) (Y : Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] {I : Finset ι} (hI : HasCausalEffect X Y P I) :
    ∃ J ⊆ I, IsMinimalCausalSet X Y P J := by
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hmin : ∀ K ⊂ I, ¬ HasCausalEffect X Y P K
    · exact ⟨I, Finset.Subset.refl _, (isMinimalCausalSet_iff X Y P I).mpr ⟨hI, hmin⟩⟩
    · push Not at hmin
      obtain ⟨K, hKI, hK⟩ := hmin
      obtain ⟨J, hJK, hJ⟩ := ih K.card (hn ▸ Finset.card_lt_card hKI) hK rfl
      exact ⟨J, hJK.trans hKI.1, hJ⟩

/-- Under source-set monotonicity, `I` is a minimal causal set as soon as it has a causal effect
and no single-element erasure `I.erase j` (`j ∈ I`) has a causal effect. -/
theorem isMinimalCausalSet_of_erase {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P)
    {I : Finset ι} (hI : HasCausalEffect X Y P I)
    (herase : ∀ j ∈ I, ¬ HasCausalEffect X Y P (I.erase j)) :
    IsMinimalCausalSet X Y P I := by
  rw [isMinimalCausalSet_iff]
  refine ⟨hI, fun J hJI hJ ↦ ?_⟩
  obtain ⟨j, hjI, hjJ⟩ := Finset.exists_of_ssubset hJI
  exact herase j hjI (hasCausalEffect_mono hX hY (Finset.subset_erase.mpr ⟨hJI.1, hjJ⟩) hJ)

end InformationTheoreticBounds

section MediationAndSingleCause

variable {Ω ι β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
  [∀ i, Nonempty (α i)]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- **Mediation filtering**: if a single variable `X_m` outside `I` screens off `X_I` from `Y`
(`I(X_I; Y | X_m) = 0`), then `OCTE_{X_I → Y} = 0` and `X_I` has no causal effect on `Y`. -/
theorem octe_eq_zero_of_mediated {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P)
    {I : Finset ι} {m : ι} (hm : m ∈ Finset.univ \ I)
    (hmed : condMutualInfoRV (subFamily X I) Y (X m) P = 0) :
    octe X Y P I = 0 ∧ ¬ HasCausalEffect X Y P I := by
  refine octe_eq_zero_of_condMutualInfoRV_eq_zero X Y P (Finset.singleton_subset_iff.mpr hm) ?_
  rw [condMutualInfoRV_subFamily_singleton_cond (aemeasurable_subFamily hX I) hY hX m]
  exact hmed

/-- When `X_m` screens off `X_I` from `Y` while remaining informative about `Y` given every
conditioning subset `S ⊆ univ \ {m}`, `{m}` has a causal effect on `Y` whereas `I` does not. -/
theorem hasCausalEffect_singleton_mediator {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P)
    {I : Finset ι} {m : ι} (hm : m ∈ Finset.univ \ I)
    (hmed : condMutualInfoRV (subFamily X I) Y (X m) P = 0)
    (hdir : ∀ S ⊆ Finset.univ \ {m}, 0 < condMutualInfoRV (X m) Y (subFamily X S) P) :
    HasCausalEffect X Y P {m} ∧ ¬ HasCausalEffect X Y P I := by
  refine ⟨?_, (octe_eq_zero_of_mediated hX hY hm hmed).2⟩
  rw [hasCausalEffect_iff]
  intro S hS
  rw [condMutualInfoRV_subFamily_singleton_left hX hY (aemeasurable_subFamily hX S) m]
  exact hdir S hS

omit [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
  [StandardBorelSpace β] [Nonempty β] in
private lemma indepFun_subFamily_of_subset_erase {X : Π i : ι, Ω → α i} {Y : Ω → β}
    {P : Measure Ω} {i₀ : ι}
    (hind : (subFamily X (Finset.univ.erase i₀)) ⟂ᵢ[P] (fun ω ↦ (X i₀ ω, Y ω)))
    {K : Finset ι} (hK : K ⊆ Finset.univ.erase i₀) :
    (subFamily X K) ⟂ᵢ[P] (fun ω ↦ (X i₀ ω, Y ω)) := by
  let res : (Π j : (Finset.univ.erase i₀ : Finset ι), α j) → (Π k : K, α k) :=
    fun f k ↦ f ⟨k.1, hK k.2⟩
  have hres : Measurable res := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp : res ∘ subFamily X (Finset.univ.erase i₀) = subFamily X K := by
    ext ω k
    rfl
  rw [← hcomp]
  exact hind.comp hres measurable_id

/-- **Single-cause system**: if all candidate sources other than `X_{i₀}` are jointly independent
of `(X_{i₀}, Y)`, then `OCTE_{X_I → Y}` equals `I(X_{i₀}; Y)` when `i₀ ∈ I` and `0` otherwise;
when `I(X_{i₀}; Y) > 0`, `{i₀}` is a minimal causal set and every superset `I ∋ i₀` has a causal
effect. -/
theorem octe_singleCause_system {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) {i₀ : ι}
    (hind : (subFamily X (Finset.univ.erase i₀)) ⟂ᵢ[P] (fun ω ↦ (X i₀ ω, Y ω))) :
    (∀ I : Finset ι,
      octe X Y P I = if i₀ ∈ I then mutualInfoRV (X i₀) Y P else 0) ∧
    (0 < mutualInfoRV (X i₀) Y P →
      IsMinimalCausalSet X Y P {i₀} ∧ ∀ I : Finset ι, i₀ ∈ I → HasCausalEffect X Y P I) := by
  have hocte_eq : ∀ I : Finset ι,
      octe X Y P I = if i₀ ∈ I then mutualInfoRV (X i₀) Y P else 0 := by
    intro I
    by_cases hi₀ : i₀ ∈ I
    · simp only [hi₀, ↓reduceIte]
      let K := I.erase i₀
      have hK_sub : K ⊆ Finset.univ.erase i₀ := Finset.erase_subset_erase i₀ (Finset.subset_univ I)
      have hdisj : Disjoint ({i₀} : Finset ι) K := Finset.disjoint_singleton_left.mpr
        (Finset.notMem_erase i₀ I)
      have hunion : ({i₀} : Finset ι) ∪ K = I := by
        rw [Finset.singleton_union, Finset.insert_erase hi₀]
      refine le_antisymm ?_ ?_
      · have hpair_ind : (subFamily X K) ⟂ᵢ[P] (fun ω ↦ (Y ω, subFamily X {i₀} ω)) := by
          let g : α i₀ × β → β × (Π j : ({i₀} : Finset ι), α j) := fun p ↦
            (p.2, fun ⟨j, hj⟩ ↦ by
              have hji : j = i₀ := Finset.mem_singleton.mp hj
              subst hji
              exact p.1)
          have hg : Measurable g := measurable_snd.prodMk (Measurable.of_eval fun ⟨j, hj⟩ ↦ by
            have hji : j = i₀ := Finset.mem_singleton.mp hj
            subst hji
            exact measurable_fst)
          have hcomp : g ∘ (fun ω ↦ (X i₀ ω, Y ω)) = fun ω ↦ (Y ω, subFamily X {i₀} ω) := by
            funext ω
            refine Prod.ext rfl (funext fun ⟨j, hj⟩ ↦ ?_)
            have hji : j = i₀ := Finset.mem_singleton.mp hj
            subst hji
            rfl
          rw [← hcomp]
          exact (indepFun_subFamily_of_subset_erase hind hK_sub).comp measurable_id hg
        have hzero : condMutualInfoRV (subFamily X K) Y (subFamily X ({i₀} ∪ ∅)) P = 0 := by
          rw [Finset.union_empty]
          exact condMutualInfoRV_eq_zero_of_indepFun
            (aemeasurable_subFamily hX K) hY (aemeasurable_subFamily hX {i₀}) hpair_ind
        calc octe X Y P I
          _ ≤ mutualInfoRV (subFamily X I) Y P := octe_le_mutualInfoRV hX hY I
          _ = condMutualInfoRV (subFamily X (({i₀} : Finset ι) ∪ K)) Y (subFamily X ∅) P := by
              rw [hunion, condMutualInfoRV_subFamily_empty (aemeasurable_subFamily hX I) hX hY]
          _ = condMutualInfoRV (subFamily X {i₀}) Y (subFamily X ∅) P +
                condMutualInfoRV (subFamily X K) Y (subFamily X ({i₀} ∪ ∅)) P :=
              condMutualInfoRV_subFamily_union hX hY hdisj ∅
          _ = mutualInfoRV (X i₀) Y P := by
              rw [hzero, add_zero,
                condMutualInfoRV_subFamily_singleton_left hX hY (aemeasurable_subFamily hX ∅) i₀,
                condMutualInfoRV_subFamily_empty (hX i₀) hX hY]
      · rw [octe_def]
        refine le_iInf₂ fun S hS ↦ ?_
        rw [Finset.mem_powerset] at hS
        have hi₀S : i₀ ∉ S := fun hm ↦ (Finset.mem_sdiff.mp (hS hm)).2 hi₀
        have hS_sub : S ⊆ Finset.univ.erase i₀ :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ S, hi₀S⟩
        have hindS : (X i₀) ⟂ᵢ[P] (subFamily X S) :=
          ((indepFun_subFamily_of_subset_erase hind hS_sub).comp measurable_id measurable_fst).symm
        calc mutualInfoRV (X i₀) Y P
          _ ≤ condMutualInfoRV (X i₀) Y (subFamily X S) P :=
              mutualInfoRV_le_condMutualInfoRV_of_indepFun
                (hX i₀) hY (aemeasurable_subFamily hX S) hindS
          _ = condMutualInfoRV (subFamily X {i₀}) Y (subFamily X S) P :=
              (condMutualInfoRV_subFamily_singleton_left hX hY
                (aemeasurable_subFamily hX S) i₀).symm
          _ ≤ condMutualInfoRV (subFamily X {i₀}) Y (subFamily X S) P +
                condMutualInfoRV (subFamily X K) Y (subFamily X ({i₀} ∪ S)) P :=
              le_self_add
          _ = condMutualInfoRV (subFamily X (({i₀} : Finset ι) ∪ K)) Y (subFamily X S) P :=
              (condMutualInfoRV_subFamily_union hX hY hdisj S).symm
          _ = condMutualInfoRV (subFamily X I) Y (subFamily X S) P := by
              rw [hunion]
    · simp only [hi₀, ↓reduceIte]
      have hI_sub : I ⊆ Finset.univ.erase i₀ :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ I, hi₀⟩
      have hindIY : (subFamily X I) ⟂ᵢ[P] Y :=
        (indepFun_subFamily_of_subset_erase hind hI_sub).comp measurable_id measurable_snd
      have hmi0 : mutualInfoRV (subFamily X I) Y P = 0 :=
        (mutualInfoRV_eq_zero_iff_indepFun (aemeasurable_subFamily hX I) hY).mpr hindIY
      exact nonpos_iff_eq_zero.mp ((octe_le_mutualInfoRV hX hY I).trans_eq hmi0)
  refine ⟨hocte_eq, fun hpos ↦ ?_⟩
  have heff : ∀ I : Finset ι, i₀ ∈ I → HasCausalEffect X Y P I := by
    intro I hi₀
    rw [hasCausalEffect_iff_octe_pos, hocte_eq]
    simp only [hi₀, ↓reduceIte]
    exact hpos
  refine ⟨?_, heff⟩
  rw [isMinimalCausalSet_iff]
  refine ⟨heff {i₀} (Finset.mem_singleton_self i₀), fun J hJ heffJ ↦ ?_⟩
  rcases Finset.ssubset_singleton_iff.mp hJ with rfl
  rw [hasCausalEffect_iff_octe_pos, hocte_eq] at heffJ
  simp only [Finset.notMem_empty, ↓reduceIte] at heffJ
  exact lt_irrefl 0 heffJ

end MediationAndSingleCause

section DiscreteBridgeAndPID

private lemma biInf_finset_ofReal {γ : Type*} (T : Finset γ) (hT : T.Nonempty)
    (f : γ → ℝ) (hf : ∀ t ∈ T, 0 ≤ f t) :
    ⨅ t ∈ T, ENNReal.ofReal (f t) = ENNReal.ofReal (sInf (f '' (T : Set γ))) := by
  obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image T f hT
  have hbdd : BddBelow (f '' (T : Set γ)) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hf t ht⟩
  have hsInf : sInf (f '' (T : Set γ)) = f t₀ :=
    le_antisymm (csInf_le hbdd ⟨t₀, ht₀, rfl⟩)
      (le_csInf ((Finset.coe_nonempty.mpr hT).image f) (by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht))
  rw [hsInf]
  refine le_antisymm (iInf₂_le t₀ ht₀) (le_iInf₂ fun t ht ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (hmin t ht)

/-- For discrete random variables `(U, V, W)` taking values in finite singleton spaces on a
probability space, `condMutualInfoRV` coincides with `ENNReal.ofReal` of the real-valued
finite-alphabet conditional mutual information `condMutualInfoRVReal`. -/
theorem condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] [Nonempty γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U V W P = ENNReal.ofReal (condMutualInfoRVReal U V W P) := by
  have hfin_cmi : condMutualInfoRV U V W P ≠ ∞ :=
    lt_top_iff_ne_top.mp
      ((condMutualInfoRV_le_ofReal_shannonEntropyRVReal hU hV hW).trans_lt ENNReal.ofReal_lt_top)
  have hchain := mutualInfoRV_prod_right_eq_add hU hV hW
  have htoReal : (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U W P).toReal + (condMutualInfoRV U V W P).toReal := by
    rw [hchain, ENNReal.toReal_add (mutualInfoRV_ne_top_of_fintype U W P) hfin_cmi]
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW] at htoReal
  have heq_real : (condMutualInfoRV U V W P).toReal = condMutualInfoRVReal U V W P := by
    rw [condMutualInfoRVReal_eq_cond_sub hU hV hW]
    linarith
  rw [← ENNReal.ofReal_toReal hfin_cmi, heq_real]

/-- On finite discrete alphabets, `octe` equals `ENNReal.ofReal` of the real-valued `octeReal`. -/
theorem octe_eq_ofReal_octeReal
    {Ω ι β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Nonempty (α i)]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    {X : Π i : ι, Ω → α i} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) (I : Finset ι) :
    octe X Y P I = ENNReal.ofReal (octeReal X Y P I) := by
  rw [octe_def, octeReal_def]
  have hT : (Finset.univ \ I).powerset.Nonempty :=
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hcongr : (⨅ S ∈ (Finset.univ \ I).powerset,
      condMutualInfoRV (subFamily X I) Y (subFamily X S) P) =
      ⨅ S ∈ (Finset.univ \ I).powerset,
        ENNReal.ofReal (condMutualInfoRVReal (subFamily X I) Y (subFamily X S) P) := by
    refine iInf_congr fun S ↦ iInf_congr fun _ ↦ ?_
    exact condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
      (aemeasurable_subFamily hX I) hY (aemeasurable_subFamily hX S)
  rw [hcongr]
  refine biInf_finset_ofReal _ hT _ fun S _ ↦ ?_
  exact condMutualInfoRVReal_nonneg (aemeasurable_subFamily hX I) hY (aemeasurable_subFamily hX S)

/-- For discrete `(X₁, X₂, Y)` on a probability space, the three-variable OCTE decomposition
`octePID X₁ X₂ Y P` satisfies all nonnegativity and information-conservation axioms of
`WilliamsBeerPID`. -/
theorem octePID_satisfies_williamsBeer
    {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω]
    [Fintype α₁] [MeasurableSpace α₁] [MeasurableSingletonClass α₁] [Nonempty α₁]
    [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂] [Nonempty α₂]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P) :
    WilliamsBeerPID X₁ X₂ Y P
      (octePID X₁ X₂ Y P).1 (octePID X₁ X₂ Y P).2.1
      (octePID X₁ X₂ Y P).2.2.1 (octePID X₁ X₂ Y P).2.2.2 := by
  rw [williamsBeerPID_iff, octePID_def]
  dsimp only
  set I₁ := (mutualInfoRV X₁ Y P).toReal
  set I₂ := (mutualInfoRV X₂ Y P).toReal
  set I₁₂ := (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal
  set C₁ := condMutualInfoRVReal X₁ Y X₂ P
  set C₂ := condMutualInfoRVReal X₂ Y X₁ P
  have hC₁_nn : 0 ≤ C₁ := condMutualInfoRVReal_nonneg hX₁ hY hX₂
  have hC₂_nn : 0 ≤ C₂ := condMutualInfoRVReal_nonneg hX₂ hY hX₁
  have hI₁_nn : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₂_nn : 0 ≤ I₂ := ENNReal.toReal_nonneg
  have hfin_c₁ : condMutualInfoRV X₁ Y X₂ P ≠ ∞ :=
    lt_top_iff_ne_top.mp
      ((condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX₁ hY hX₂).trans_lt ENNReal.ofReal_lt_top)
  have hfin_c₂ : condMutualInfoRV X₂ Y X₁ P ≠ ∞ :=
    lt_top_iff_ne_top.mp
      ((condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX₂ hY hX₁).trans_lt ENNReal.ofReal_lt_top)
  have hchain₁ : I₁₂ = I₂ + C₁ := by
    have h1 := mutualInfoRV_prod_left_eq_add hX₁ hY hX₂
    have h2 : I₁₂ = I₂ + (condMutualInfoRV X₁ Y X₂ P).toReal := by
      dsimp only [I₁₂, I₂]
      rw [h1, ENNReal.toReal_add (mutualInfoRV_ne_top_of_fintype X₂ Y P) hfin_c₁]
    have hc1 : (condMutualInfoRV X₁ Y X₂ P).toReal = C₁ := by
      rw [condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hX₁ hY hX₂,
        ENNReal.toReal_ofReal hC₁_nn]
    linarith
  have hchain₂ : I₁₂ = I₁ + C₂ := by
    have hswap : mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
        mutualInfoRV (fun ω ↦ (X₂ ω, X₁ ω)) Y P := by
      refine le_antisymm ?_ ?_
      · exact mutualInfoRV_comp_le (hX₂.prodMk hX₁) hY measurable_swap measurable_id
      · exact mutualInfoRV_comp_le (hX₁.prodMk hX₂) hY measurable_swap measurable_id
    have h1 : mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
        mutualInfoRV X₁ Y P + condMutualInfoRV X₂ Y X₁ P :=
      hswap.trans (mutualInfoRV_prod_left_eq_add hX₂ hY hX₁)
    have h2 : I₁₂ = I₁ + (condMutualInfoRV X₂ Y X₁ P).toReal := by
      dsimp only [I₁₂, I₁]
      rw [h1, ENNReal.toReal_add (mutualInfoRV_ne_top_of_fintype X₁ Y P) hfin_c₂]
    have hc2 : (condMutualInfoRV X₂ Y X₁ P).toReal = C₂ := by
      rw [condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hX₂ hY hX₁,
        ENNReal.toReal_ofReal hC₂_nn]
    linarith
  have hU₁_nn : 0 ≤ min I₁ C₁ := le_min hI₁_nn hC₁_nn
  have hU₂_nn : 0 ≤ min I₂ C₂ := le_min hI₂_nn hC₂_nn
  have hR_nn : 0 ≤ I₁ - min I₁ C₁ := sub_nonneg.mpr (min_le_left I₁ C₁)
  have hI₂_eq : I₂ = min I₂ C₂ + (I₁ - min I₁ C₁) := by
    rcases le_total I₁ C₁ with h1 | h1
    · have h2 : I₂ ≤ C₂ := by linarith
      rw [min_eq_left h1, min_eq_left h2]
      ring
    · have h2 : C₂ ≤ I₂ := by linarith
      rw [min_eq_right h1, min_eq_right h2]
      linarith
  have hS_nn : 0 ≤ I₁₂ - min I₁ C₁ - min I₂ C₂ - (I₁ - min I₁ C₁) := by
    have hS_eq : I₁₂ - min I₁ C₁ - min I₂ C₂ - (I₁ - min I₁ C₁) = C₂ - min I₂ C₂ := by linarith
    rw [hS_eq]
    exact sub_nonneg.mpr (min_le_right I₂ C₂)
  refine ⟨hU₁_nn, hU₂_nn, hR_nn, hS_nn, ?_, hI₂_eq, ?_⟩ <;> ring

/-- Setting synergy directly equal to the joint mutual information `I((X₁, X₂); Y)` violates
`WilliamsBeerPID` whenever either individual source has positive mutual information with `Y`. -/
theorem naive_octe_synergy_violates_pid
    {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω)
    (U₁ U₂ R : ℝ)
    (hpos : 0 < (mutualInfoRV X₁ Y P).toReal ∨ 0 < (mutualInfoRV X₂ Y P).toReal) :
    ¬ WilliamsBeerPID X₁ X₂ Y P U₁ U₂ R
      (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal := by
  rw [williamsBeerPID_iff]
  rintro ⟨hU₁, hU₂, hR, _, hI₁, hI₂, hI₁₂⟩
  rcases hpos with h1 | h2 <;> linarith

end DiscreteBridgeAndPID

section InterventionalXOR

private lemma xor_pair_map_uniformBool :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun q : Bool × Bool ↦ Bool.xor q.1 q.2) =
      uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y),
    Measure.prod_apply ((by fun_prop : Measurable fun q : Bool × Bool ↦ Bool.xor q.1 q.2)
      (measurableSet_singleton y)),
    lintegral_fintype]
  have hfiber : ∀ a : Bool,
      uniformBoolMeasure (Prod.mk a ⁻¹' ((fun q : Bool × Bool ↦ Bool.xor q.1 q.2) ⁻¹' {y})) =
        (2 : ℝ≥0∞)⁻¹ := fun a ↦ by
    have hset : Prod.mk a ⁻¹' ((fun q : Bool × Bool ↦ Bool.xor q.1 q.2) ⁻¹' {y}) =
        {Bool.xor a y} := by
      ext b
      cases a <;> cases b <;> cases y <;> simp
    rw [hset, uniformBoolMeasure_singleton]
  simp_rw [hfiber, uniformBoolMeasure_singleton, Fintype.sum_bool]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma xor_const_left_map_uniformBool (x₀ : Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun q : Bool × Bool ↦ Bool.xor x₀ q.2) =
      uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  have hset : (fun q : Bool × Bool ↦ Bool.xor x₀ q.2) ⁻¹' {y} =
      Set.univ ×ˢ {Bool.xor x₀ y} := by
    ext ⟨a, b⟩
    cases x₀ <;> cases b <;> cases y <;> simp
  rw [hset, Measure.prod_prod, measure_univ, one_mul, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton]

private lemma xor_const_right_map_uniformBool (x₁ : Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun q : Bool × Bool ↦ Bool.xor q.1 x₁) =
      uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  have hset : (fun q : Bool × Bool ↦ Bool.xor q.1 x₁) ⁻¹' {y} =
      {Bool.xor y x₁} ×ˢ Set.univ := by
    ext ⟨a, b⟩
    cases a <;> cases x₁ <;> cases y <;> simp
  rw [hset, Measure.prod_prod, measure_univ, mul_one, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton]

private lemma dirac_false_ne_dirac_true :
    (Measure.dirac false : Measure Bool) ≠ Measure.dirac true := by
  intro h
  have h0 := congrArg (fun μ : Measure Bool ↦ μ {false}) h
  simp at h0

/-- On the binary XOR structural system `Y = X₀ ⊕ X₁` with independent uniform Bernoulli inputs,
neither singleton `{0}` nor `{1}` has a Pearl total causal effect or a subset-invariant
interventional direct causal effect (since conditioning on `S = ∅` yields the uniform marginal),
even though both have a Pearl controlled direct effect when the other input is fixed, while the
joint pair `Finset.univ` has a subset-invariant interventional direct causal effect. -/
theorem xor_interventional_causality :
    let M : StructuralSystem (Fin 2) (fun _ ↦ Bool) Bool Unit :=
      { mechanism := fun x _ ↦ Bool.xor (x 0) (x 1)
        measurable_mechanism := by fun_prop
        sourceMeasure := (uniformBoolMeasure.prod uniformBoolMeasure).map fun p ↦ ![p.1, p.2]
        noiseMeasure := Measure.dirac () }
    ¬ HasPearlTotalEffect M {0} ∧
      ¬ HasPearlTotalEffect M {1} ∧
      HasPearlControlledDirectEffect M {0} ∧
      HasPearlControlledDirectEffect M {1} ∧
      ¬ HasInterventionalDirectCausalEffect M {0} ∧
      ¬ HasInterventionalDirectCausalEffect M {1} ∧
      HasInterventionalDirectCausalEffect M Finset.univ := by
  intro M
  have hsrc_meas : Measurable (fun p : Bool × Bool ↦ (![p.1, p.2] : Fin 2 → Bool)) := by
    fun_prop
  have hlaw_simpl : ∀ {I S : Finset (Fin 2)} (xI : Π i : I, Bool) (s : Π i : S, Bool),
      interventionalLaw M xI s =
        (uniformBoolMeasure.prod uniformBoolMeasure).map fun q : Bool × Bool ↦
          Bool.xor
            (if h0 : (0 : Fin 2) ∈ I then xI ⟨0, h0⟩
              else if hs0 : (0 : Fin 2) ∈ S then s ⟨0, hs0⟩ else q.1)
            (if h1 : (1 : Fin 2) ∈ I then xI ⟨1, h1⟩
              else if hs1 : (1 : Fin 2) ∈ S then s ⟨1, hs1⟩ else q.2) := by
    intro I S xI s
    rw [interventionalLaw_def]
    dsimp only [M]
    let f : (Fin 2 → Bool) → Bool := fun x ↦
      Bool.xor
        (if h0 : (0 : Fin 2) ∈ I then xI ⟨0, h0⟩
          else if hs0 : (0 : Fin 2) ∈ S then s ⟨0, hs0⟩ else x 0)
        (if h1 : (1 : Fin 2) ∈ I then xI ⟨1, h1⟩
          else if hs1 : (1 : Fin 2) ∈ S then s ⟨1, hs1⟩ else x 1)
    have hf : Measurable f := by fun_prop
    let μsrc : Measure (Fin 2 → Bool) :=
      (uniformBoolMeasure.prod uniformBoolMeasure).map fun p : Bool × Bool ↦ ![p.1, p.2]
    have hprod_fst :
        (μsrc.prod (Measure.dirac ())).map (fun r : (Fin 2 → Bool) × Unit ↦ f r.1) =
          μsrc.map f := by
      rw [← Function.comp_def f Prod.fst, ← Measure.map_map hf measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
    change (μsrc.prod (Measure.dirac ())).map (fun r : (Fin 2 → Bool) × Unit ↦ f r.1) = _
    rw [hprod_fst]
    dsimp only [μsrc]
    rw [Measure.map_map hf hsrc_meas]
    rfl
  have hobs :
      interventionalLaw M (I := ∅) (S := ∅)
        (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))
        (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) = uniformBoolMeasure := by
    rw [hlaw_simpl]
    simpa using xor_pair_map_uniformBool
  have htot0 : ∀ xI : Π i : ({0} : Finset (Fin 2)), Bool,
      interventionalLaw M (S := ∅) xI (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) =
        uniformBoolMeasure := by
    intro xI
    rw [hlaw_simpl]
    simpa using xor_const_left_map_uniformBool (xI ⟨0, Finset.mem_singleton_self 0⟩)
  have htot1 : ∀ xI : Π i : ({1} : Finset (Fin 2)), Bool,
      interventionalLaw M (S := ∅) xI (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) =
        uniformBoolMeasure := by
    intro xI
    rw [hlaw_simpl]
    simpa using xor_const_right_map_uniformBool (xI ⟨1, Finset.mem_singleton_self 1⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasPearlTotalEffect_iff]
    rintro ⟨xI, hne⟩
    exact hne ((htot0 xI).trans hobs.symm)
  · rw [hasPearlTotalEffect_iff]
    rintro ⟨xI, hne⟩
    exact hne ((htot1 xI).trans hobs.symm)
  · rw [hasPearlControlledDirectEffect_iff]
    refine ⟨fun _ ↦ false, fun _ ↦ false, fun _ ↦ true, ?_⟩
    have h0 : interventionalLaw M (I := {0}) (S := Finset.univ \ {0})
        (fun _ ↦ false) (fun _ ↦ false) = Measure.dirac false := by
      rw [hlaw_simpl]
      simp [Measure.map_const]
    have h1 : interventionalLaw M (I := {0}) (S := Finset.univ \ {0})
        (fun _ ↦ true) (fun _ ↦ false) = Measure.dirac true := by
      rw [hlaw_simpl]
      simp [Measure.map_const]
    rw [h0, h1]
    exact dirac_false_ne_dirac_true
  · rw [hasPearlControlledDirectEffect_iff]
    refine ⟨fun _ ↦ false, fun _ ↦ false, fun _ ↦ true, ?_⟩
    have h0 : interventionalLaw M (I := {1}) (S := Finset.univ \ {1})
        (fun _ ↦ false) (fun _ ↦ false) = Measure.dirac false := by
      rw [hlaw_simpl]
      simp [Measure.map_const]
    have h1 : interventionalLaw M (I := {1}) (S := Finset.univ \ {1})
        (fun _ ↦ true) (fun _ ↦ false) = Measure.dirac true := by
      rw [hlaw_simpl]
      simp [Measure.map_const]
    rw [h0, h1]
    exact dirac_false_ne_dirac_true
  · rw [hasInterventionalDirectCausalEffect_iff]
    intro hall
    obtain ⟨s, xI, xI', hne⟩ := hall ∅ (Finset.empty_subset _)
    have hs_eq : s = fun i ↦ False.elim (Finset.notMem_empty i.1 i.2) := by
      ext ⟨i, hi⟩
      exact False.elim (Finset.notMem_empty i hi)
    subst hs_eq
    exact hne ((htot0 xI).trans (htot0 xI').symm)
  · rw [hasInterventionalDirectCausalEffect_iff]
    intro hall
    obtain ⟨s, xI, xI', hne⟩ := hall ∅ (Finset.empty_subset _)
    have hs_eq : s = fun i ↦ False.elim (Finset.notMem_empty i.1 i.2) := by
      ext ⟨i, hi⟩
      exact False.elim (Finset.notMem_empty i hi)
    subst hs_eq
    exact hne ((htot1 xI).trans (htot1 xI').symm)
  · rw [hasInterventionalDirectCausalEffect_iff]
    intro S _
    refine ⟨fun _ ↦ false, fun _ ↦ false, fun i ↦ if i.1 = 0 then true else false, ?_⟩
    have h0 : interventionalLaw M (I := Finset.univ) (S := S)
        (fun _ ↦ false) (fun _ ↦ false) = Measure.dirac false := by
      rw [hlaw_simpl]
      simp [Measure.map_const]
    have h1 : interventionalLaw M (I := Finset.univ) (S := S)
        (fun i ↦ if i.1 = 0 then true else false) (fun _ ↦ false) = Measure.dirac true := by
      rw [hlaw_simpl]
      simp [Measure.map_const]
    rw [h0, h1]
    exact dirac_false_ne_dirac_true

end InterventionalXOR

end Papers.arxiv_2409_08295
