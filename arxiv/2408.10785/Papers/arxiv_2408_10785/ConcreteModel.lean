module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2408_10785.EuropeanCall

import TauCeti.Probability.Independence.InfinitePi

/-!
# Concrete Jump-Diffusion Probability Space and Simulation Model Parameters

This module constructs a concrete, non-degenerate probability space
`(ConcreteSpace, concreteMeasure)` supporting a standard Brownian motion `concreteW`, an
independent homogeneous Poisson counting process `concreteN lam`, and an independent i.i.d.
sequence of jumps `concreteXi` strictly above `-1`, proving that `(concreteW, concreteN lam,
concreteXi)` satisfies `IsJumpDiffusion`. It also defines the concrete Dirac jump distributions
and numerical parameters from Section 6 of Almani, Shokrollahi, and Sottinen, *Hedging in Jump
Diffusion Model with Transaction Costs* (`arXiv:2408.10785v1`), and verifies joint
satisfiability of all hypotheses of `thm_CLH` and `cor_EU_Call_strategy` on this concrete
market.

## Main declarations

* `Papers.«arxiv-2408.10785».ConcreteSpace` — product sample space
  `(ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ≥0) × (ℕ → Set.Ioi (-1 : ℝ))`.
* `Papers.«arxiv-2408.10785».concreteJumpLaw`, `Papers.«arxiv-2408.10785».concreteMeasure` —
  pushforward jump law on `ℝ` and three-fold product probability measure on `ConcreteSpace`.
* `Papers.«arxiv-2408.10785».concreteW`, `Papers.«arxiv-2408.10785».concreteN`,
  `Papers.«arxiv-2408.10785».concreteXi` — canonical Brownian, Poisson, and jump processes.
* `Papers.«arxiv-2408.10785».isBrownianReal_concreteW`,
  `Papers.«arxiv-2408.10785».isPoissonProcess_concreteN`,
  `Papers.«arxiv-2408.10785».isJumpDiffusion_concrete` — verification of all jump-diffusion
  axioms on `(ConcreteSpace, concreteMeasure F_sub)`.
* `Papers.«arxiv-2408.10785».diracJumpSub`, `Papers.«arxiv-2408.10785».section6Mu`,
  `Papers.«arxiv-2408.10785».section6Sigma`, `Papers.«arxiv-2408.10785».section6Lam`,
  `Papers.«arxiv-2408.10785».section6Kappa`, `Papers.«arxiv-2408.10785».section6T`,
  `Papers.«arxiv-2408.10785».section6Steps`,
  `Papers.«arxiv-2408.10785».isJumpDiffusion_section6Neg`,
  `Papers.«arxiv-2408.10785».isJumpDiffusion_section6Pos` — simulation model parameters and
  jump-diffusion witnesses for pure negative (`ξ ≡ -0.5`) and pure positive (`ξ ≡ 0.5`) jumps.
* `Papers.«arxiv-2408.10785».section6Grid`, `Papers.«arxiv-2408.10785».zeroDiscreteStrategy`,
  `Papers.«arxiv-2408.10785».isCLHStrategy_zeroDiscreteStrategy_section6Neg`, and
  `Papers.«arxiv-2408.10785».cor_EU_Call_strategy_section6Neg_joint` — joint non-vacuity
  witnesses instantiating `thm_CLH` and `cor_EU_Call_strategy` on `(ConcreteSpace,
  concreteMeasure section6NegJumpSub)`.

## Source correspondence

* `HedgingWJ.tex` lines 178--233 (Section 2): existence of a non-degenerate jump-diffusion
  market satisfying the primitive independence and positivity assumptions.
* `HedgingWJ.tex` lines 653--707 (Section 6, Figures 1 and 2): simulation parameters
  `μ = 0.15`, `σ = 0.25`, `λ = 0.3`, `κ = 0.1`, `T = 12` (5 steps), `ξ ≡ -0.5` and `ξ ≡ 0.5`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_10785

/-! ### 1. Concrete Sample Space, Product Measure, and Canonical Processes -/

section ConcreteDefinitions

/-- Canonical product sample space supporting a standard Brownian motion on `[0, ∞)`, a
homogeneous Poisson counting process, and an i.i.d. sequence of jumps strictly above `-1`. -/
abbrev ConcreteSpace : Type :=
  (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ≥0) × (ℕ → Set.Ioi (-1 : ℝ))

/-- Jump distribution on `ℝ` obtained by pushing forward a probability measure `F_sub` on
`(-1, ∞)` along `Subtype.val`. -/
def concreteJumpLaw (F_sub : Measure (Set.Ioi (-1 : ℝ))) : Measure ℝ :=
  F_sub.map Subtype.val

/-- Unfolding lemma for `concreteJumpLaw`. -/
theorem concreteJumpLaw_def (F_sub : Measure (Set.Ioi (-1 : ℝ))) :
    concreteJumpLaw F_sub = F_sub.map Subtype.val := by
  rfl

/-- `concreteJumpLaw F_sub` is a probability measure whenever `F_sub` is. -/
instance isProbabilityMeasure_concreteJumpLaw (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] : IsProbabilityMeasure (concreteJumpLaw F_sub) := by
  rw [concreteJumpLaw_def]
  have : AEMeasurable (Subtype.val : Set.Ioi (-1 : ℝ) → ℝ) F_sub :=
    measurable_subtype_coe.aemeasurable
  infer_instance

/-- Three-fold product probability measure on `ConcreteSpace` combining `stdWienerInfinitePi`,
`unitExpSeqLaw`, and the countable product law of `F_sub`. -/
def concreteMeasure (F_sub : Measure (Set.Ioi (-1 : ℝ))) :
    Measure ConcreteSpace :=
  stdWienerInfinitePi.prod (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ F_sub))

/-- Unfolding lemma for `concreteMeasure`. -/
theorem concreteMeasure_def (F_sub : Measure (Set.Ioi (-1 : ℝ))) :
    concreteMeasure F_sub =
      stdWienerInfinitePi.prod (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ F_sub)) := by
  rfl

/-- `concreteMeasure F_sub` is a probability measure on `ConcreteSpace`. -/
instance isProbabilityMeasure_concreteMeasure (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] : IsProbabilityMeasure (concreteMeasure F_sub) := by
  rw [concreteMeasure_def]
  infer_instance

/-- Canonical standard Brownian motion on `ConcreteSpace`. -/
def concreteW (t : ℝ≥0) (ω : ConcreteSpace) : ℝ :=
  gluedWienerProcess t ω.1

/-- Unfolding lemma for `concreteW`. -/
theorem concreteW_def (t : ℝ≥0) :
    concreteW t = fun ω : ConcreteSpace ↦ gluedWienerProcess t ω.1 := by
  rfl

/-- Applied lemma for `concreteW`. -/
@[simp]
theorem concreteW_apply (t : ℝ≥0) (ω : ConcreteSpace) :
    concreteW t ω = gluedWienerProcess t ω.1 := by
  rfl

/-- Canonical homogeneous Poisson counting process of rate `lam` on `ConcreteSpace`. -/
def concreteN (lam t : ℝ≥0) (ω : ConcreteSpace) : ℕ :=
  poissonCountingProcess lam t ω.2.1

/-- Unfolding lemma for `concreteN`. -/
theorem concreteN_def (lam t : ℝ≥0) :
    concreteN lam t = fun ω : ConcreteSpace ↦ poissonCountingProcess lam t ω.2.1 := by
  rfl

/-- Applied lemma for `concreteN`. -/
@[simp]
theorem concreteN_apply (lam t : ℝ≥0) (ω : ConcreteSpace) :
    concreteN lam t ω = poissonCountingProcess lam t ω.2.1 := by
  rfl

/-- Canonical jump-size sequence on `ConcreteSpace`, taking values strictly above `-1`. -/
def concreteXi (k : ℕ) (ω : ConcreteSpace) : ℝ :=
  (ω.2.2 k : ℝ)

/-- Unfolding lemma for `concreteXi`. -/
theorem concreteXi_def (k : ℕ) :
    concreteXi k = fun ω : ConcreteSpace ↦ (ω.2.2 k : ℝ) := by
  rfl

/-- Applied lemma for `concreteXi`. -/
@[simp]
theorem concreteXi_apply (k : ℕ) (ω : ConcreteSpace) :
    concreteXi k ω = (ω.2.2 k : ℝ) := by
  rfl

end ConcreteDefinitions

/-! ### 2. Verification of Primitive Jump-Diffusion Properties -/

section MeasurePreservingHelpers

private lemma measurePreserving_concreteW_coord (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    MeasurePreserving (fun ω : ConcreteSpace ↦ ω.1)
      (concreteMeasure F_sub) stdWienerInfinitePi := by
  rw [concreteMeasure_def]
  exact measurePreserving_fst

private lemma measurePreserving_concreteN_coord (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    MeasurePreserving (fun ω : ConcreteSpace ↦ ω.2.1)
      (concreteMeasure F_sub) unitExpSeqLaw := by
  rw [concreteMeasure_def]
  exact measurePreserving_fst.comp measurePreserving_snd

private lemma measurePreserving_concreteXi_coord (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    MeasurePreserving (fun ω : ConcreteSpace ↦ ω.2.2)
      (concreteMeasure F_sub) (Measure.infinitePi fun _ : ℕ ↦ F_sub) := by
  rw [concreteMeasure_def]
  exact measurePreserving_snd.comp measurePreserving_snd

private lemma hasLaw_comp_measurable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {X : Ω → α} {f : α → β}
    (hX : HasLaw X μ P) (hf : Measurable f) :
    HasLaw (fun ω ↦ f (X ω)) (μ.map f) P where
  aemeasurable := hf.aemeasurable.comp_aemeasurable hX.aemeasurable
  map_eq := by
    change P.map (f ∘ X) = μ.map f
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable, hX.map_eq]

private lemma hasLaw_comp_measurePreserving {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {P : Measure Ω} {Q : Measure Ω'} {μ : Measure α}
    {φ : Ω → Ω'} {X : Ω' → α} (hX : HasLaw X μ Q) (hmp : MeasurePreserving φ P Q) :
    HasLaw (fun ω ↦ X (φ ω)) μ P := by
  rw [← hmp.map_eq] at hX
  refine ⟨hX.aemeasurable.comp_aemeasurable hmp.aemeasurable, ?_⟩
  change P.map (X ∘ φ) = μ
  rw [← AEMeasurable.map_map_of_aemeasurable hX.aemeasurable hmp.aemeasurable, hX.map_eq]

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmp : MeasurePreserving φ P Q) {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f Q) :
    iIndepFun (fun i ω ↦ f i (φ ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hsets i hi)
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω
    simp
  rw [hpre, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpre_i : (fun ω ↦ f i (φ ω)) ⁻¹' sets i = φ ⁻¹' (f i ⁻¹' sets i) := rfl
  rw [hpre_i, hmp.measure_preimage (hf i (hsets i hi)).nullMeasurableSet]

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {φ : Ω → Ω'}
    (hmp : MeasurePreserving φ P Q) {f : Ω' → α} {g : Ω' → β}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g Q) :
    IndepFun (fun ω ↦ f (φ ω)) (fun ω ↦ g (φ ω)) P := by
  change (f ∘ φ) ⟂ᵢ[P] (g ∘ φ)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hmp.measurable).aemeasurable
    (hg.comp hmp.measurable).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hind
  have h1 : P.map (fun ω ↦ ((f ∘ φ) ω, (g ∘ φ) ω)) = (P.map φ).map (fun p ↦ (f p, g p)) :=
    (Measure.map_map (hf.prodMk hg) hmp.measurable).symm
  have h2 : P.map (f ∘ φ) = (P.map φ).map f := (Measure.map_map hf hmp.measurable).symm
  have h3 : P.map (g ∘ φ) = (P.map φ).map g := (Measure.map_map hg hmp.measurable).symm
  rw [h1, h2, h3, hmp.map_eq, hind]

private lemma iIndepFun_fin_succ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i : Fin (n + 1), Ω → β i}
    (hinit : iIndepFun (fun i : Fin n ↦ f i.castSucc) P)
    (hlast : IndepFun (f (Fin.last n)) (fun ω (i : Fin n) ↦ f i.castSucc ω) P) :
    iIndepFun f P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ S
  have hsets' : ∀ j, j ∈ S' → MeasurableSet (sets j.castSucc) := fun j hj ↦
    hsets j.castSucc (Finset.mem_filter.mp hj).2
  have hinit_eq : P (⋂ j ∈ S', f j.castSucc ⁻¹' sets j.castSucc) =
      ∏ j ∈ S', P (f j.castSucc ⁻¹' sets j.castSucc) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hinit) S' hsets'
  by_cases hmem : Fin.last n ∈ S
  · let T : Set (∀ j : Fin n, β j.castSucc) := {y | ∀ j ∈ S', y j ∈ sets j.castSucc}
    have hT : MeasurableSet T := by
      have hTeq : T = ⋂ j ∈ S', (fun y : ∀ k : Fin n, β k.castSucc ↦ y j) ⁻¹' sets j.castSucc := by
        ext y
        simp [T]
      rw [hTeq]
      exact MeasurableSet.biInter S'.countable_toSet fun j hj ↦
        (measurable_pi_apply j) (hsets' j hj)
    have hS_split : (⋂ i ∈ S, f i ⁻¹' sets i) =
        f (Fin.last n) ⁻¹' sets (Fin.last n) ∩ ((fun ω (j : Fin n) ↦ f j.castSucc ω) ⁻¹' T) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, T, Set.mem_ofPred_eq, S',
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨h (Fin.last n) hmem, fun j hj ↦ h j.castSucc hj⟩, fun ⟨hl, hi⟩ i hiS ↦ ?_⟩
      refine Fin.lastCases (fun _ ↦ hl) (fun j hj ↦ hi j hj) i hiS
    have hprod_split : (∏ i ∈ S, P (f i ⁻¹' sets i)) =
        P (f (Fin.last n) ⁻¹' sets (Fin.last n)) *
          ∏ j ∈ S', P (f j.castSucc ⁻¹' sets j.castSucc) := by
      rw [← Finset.mul_prod_erase S _ hmem]
      congr 1
      symm
      refine Finset.prod_bij (fun (j : Fin n) (_ : j ∈ S') ↦ j.castSucc)
        (fun j hj ↦ Finset.mem_erase.mpr
          ⟨Fin.ne_of_lt (Fin.castSucc_lt_last j), (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
        (fun i hi ↦ ?_)
        (fun _ _ ↦ rfl)
      refine Fin.lastCases (fun hiS ↦ False.elim (Finset.notMem_erase _ _ hiS))
        (fun j hjS ↦ ?_) i hi
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.mem_of_mem_erase hjS⟩, rfl⟩
    rw [hS_split, (indepFun_iff_measure_inter_preimage_eq_mul.mp hlast)
      (sets (Fin.last n)) T (hsets (Fin.last n) hmem) hT, hprod_split]
    congr 1
    have hpre_T : ((fun ω (j : Fin n) ↦ f j.castSucc ω) ⁻¹' T) =
        ⋂ j ∈ S', f j.castSucc ⁻¹' sets j.castSucc := by
      ext ω
      simp [T]
    rw [hpre_T, hinit_eq]
  · have hS_eq : (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ j ∈ S', f j.castSucc ⁻¹' sets j.castSucc := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h j hj ↦ h j.castSucc hj, fun h i hiS ↦ ?_⟩
      refine Fin.lastCases (fun hcontra ↦ False.elim (hmem hcontra)) (fun j hjS ↦ h j hjS) i hiS
    have hprod_eq : (∏ i ∈ S, P (f i ⁻¹' sets i)) =
        ∏ j ∈ S', P (f j.castSucc ⁻¹' sets j.castSucc) := by
      symm
      refine Finset.prod_bij (fun (j : Fin n) (_ : j ∈ S') ↦ j.castSucc)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
        (fun i hiS ↦ ?_)
        (fun _ _ ↦ rfl)
      refine Fin.lastCases (fun hcontra ↦ False.elim (hmem hcontra)) (fun j hjS ↦ ?_) i hiS
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS⟩, rfl⟩
    rw [hS_eq, hprod_eq, hinit_eq]

private lemma hasIndepIncrements_poissonCountingProcess (lam : ℝ≥0) :
    HasIndepIncrements (poissonCountingProcess lam) unitExpSeqLaw := by
  intro n
  induction n with
  | zero =>
    intro t _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    rw [Finset.eq_empty_of_isEmpty S]
    simp
  | succ n ih =>
    intro t ht
    let t_init : Fin (n + 1) → ℝ≥0 := fun i ↦ t i.castSucc
    have ht_init : Monotone t_init := fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hinit := ih t_init ht_init
    have hle_last : t (Fin.last n).castSucc ≤ t (Fin.last (n + 1)) :=
      ht (Fin.le_last (Fin.last n).castSucc)
    have hhist := indepFun_poissonCountingProcess_sub_history lam hle_last
    let ψ : (Set.Iic (t (Fin.last n).castSucc) → ℕ) →
        (Fin n → ℕ) := fun h (i : Fin n) ↦
      have hi1 : t i.castSucc.succ ≤ t (Fin.last n).castSucc :=
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
      have hi0 : t i.castSucc.castSucc ≤ t (Fin.last n).castSucc :=
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))
      h ⟨t i.castSucc.succ, hi1⟩ - h ⟨t i.castSucc.castSucc, hi0⟩
    have hψ : Measurable ψ := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hlast : IndepFun
        (fun ω ↦ poissonCountingProcess lam (t (Fin.last (n + 1))) ω -
          poissonCountingProcess lam (t (Fin.last n).castSucc) ω)
        (fun ω (i : Fin n) ↦ poissonCountingProcess lam (t i.castSucc.succ) ω -
          poissonCountingProcess lam (t i.castSucc.castSucc) ω)
        unitExpSeqLaw :=
      hhist.comp measurable_id hψ
    exact iIndepFun_fin_succ hinit hlast

end MeasurePreservingHelpers

section ConcreteVerification

/-- Every marginal `concreteW t` is measurable on `ConcreteSpace`. -/
theorem measurable_concreteW (t : ℝ≥0) : Measurable (concreteW t) :=
  (measurable_gluedWienerProcess t).comp measurable_fst

/-- `concreteW` is a standard real Brownian motion under `concreteMeasure F_sub`. -/
theorem isBrownianReal_concreteW (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    IsBrownianReal concreteW (concreteMeasure F_sub) where
  hasLaw I := by
    simp_rw [concreteW_def]
    exact hasLaw_comp_measurePreserving
      (X := fun γ (t : I) ↦ gluedWienerProcess t.1 γ)
      (isBrownianReal_gluedWienerProcess.hasLaw I)
      (measurePreserving_concreteW_coord F_sub)
  cont := ae_of_all _ fun ω ↦ continuous_gluedWienerProcess ω.1

/-- Every marginal `concreteN lam t` is measurable on `ConcreteSpace`. -/
theorem measurable_concreteN (lam t : ℝ≥0) : Measurable (concreteN lam t) :=
  (measurable_poissonCountingProcess lam t).comp (measurable_fst.comp measurable_snd)

/-- `concreteN lam` is a homogeneous Poisson counting process of rate `lam` under
`concreteMeasure F_sub`. -/
theorem isPoissonProcess_concreteN (lam : ℝ≥0) (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    IsPoissonProcess (concreteMeasure F_sub) lam (concreteN lam) where
  measurable := measurable_concreteN lam
  zero ω := poissonCountingProcess_zero_time lam ω.2.1
  monotone ω := monotone_poissonCountingProcess lam ω.2.1
  hasIndepIncrements n t ht :=
    iIndepFun_comp_measurePreserving (measurePreserving_concreteN_coord F_sub)
      (fun i : Fin n ↦ (measurable_poissonCountingProcess lam (t i.succ)).sub
        (measurable_poissonCountingProcess lam (t i.castSucc)))
      (hasIndepIncrements_poissonCountingProcess lam n t ht)
  hasLaw_sub := by
    intro _ _ hst
    exact hasLaw_comp_measurePreserving (hasLaw_poissonCountingProcess_sub lam hst)
      (measurePreserving_concreteN_coord F_sub)

/-- Every jump size `concreteXi k` is measurable on `ConcreteSpace`. -/
theorem measurable_concreteXi (k : ℕ) : Measurable (concreteXi k) :=
  measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))

/-- Every jump size `concreteXi k ω` is strictly greater than `-1`. -/
theorem concreteXi_gt_neg_one (k : ℕ) (ω : ConcreteSpace) : -1 < concreteXi k ω :=
  (ω.2.2 k).2

/-- The jump sizes `concreteXi k` are mutually independent under `concreteMeasure F_sub`. -/
theorem iIndepFun_concreteXi (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    iIndepFun concreteXi (concreteMeasure F_sub) := by
  have hind0 : iIndepFun (fun k (z : ℕ → Set.Ioi (-1 : ℝ)) ↦ (z k : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ F_sub) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ F_sub)).comp
      (fun _ x ↦ (x : ℝ)) (fun _ ↦ measurable_subtype_coe)
  exact iIndepFun_comp_measurePreserving (measurePreserving_concreteXi_coord F_sub)
    (fun k ↦ measurable_subtype_coe.comp (measurable_pi_apply k)) hind0

/-- Each jump size `concreteXi k` has distribution `concreteJumpLaw F_sub` under
`concreteMeasure F_sub`. -/
theorem hasLaw_concreteXi (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] (k : ℕ) :
    HasLaw (concreteXi k) (concreteJumpLaw F_sub) (concreteMeasure F_sub) := by
  have hcoord : HasLaw (fun z : ℕ → Set.Ioi (-1 : ℝ) ↦ z k) F_sub
      (Measure.infinitePi fun _ : ℕ ↦ F_sub) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F_sub) k).hasLaw
  have hpush := hasLaw_comp_measurable hcoord measurable_subtype_coe
  rw [concreteXi_def, concreteJumpLaw_def]
  exact hasLaw_comp_measurePreserving (X := fun z : ℕ → Set.Ioi (-1 : ℝ) ↦ (z k : ℝ))
    hpush (measurePreserving_concreteXi_coord F_sub)

/-- `concreteW` is independent of the combined `(concreteN lam, concreteXi)` process under
`concreteMeasure F_sub`. -/
theorem indep_concreteW_Nxi (lam : ℝ≥0) (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    Indep (processSigma (Ω := ConcreteSpace) concreteW)
      (processSigma (Ω := ConcreteSpace) (concreteN lam) ⊔
        processSigma (Ω := ConcreteSpace) concreteXi)
      (concreteMeasure F_sub) := by
  let X : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) := fun w t ↦ gluedWienerProcess t w
  let Y : (ℕ → ℝ≥0) × (ℕ → Set.Ioi (-1 : ℝ)) → (ℝ≥0 → ℕ) × (ℕ → ℝ) :=
    fun p ↦ (fun t ↦ poissonCountingProcess lam t p.1, fun k ↦ (p.2 k : ℝ))
  have hX : Measurable X := measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t
  have hY : Measurable Y :=
    (measurable_pi_iff.mpr fun t ↦
      (measurable_poissonCountingProcess lam t).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun k ↦
        measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd))
  have hind : IndepFun (fun ω : ConcreteSpace ↦ X ω.1) (fun ω : ConcreteSpace ↦ Y ω.2)
      (concreteMeasure F_sub) := by
    rw [concreteMeasure_def]
    exact indepFun_prod hX hY
  rw [IndepFun_iff_Indep] at hind
  rw [processSigma_def, processSigma_def, processSigma_def]
  refine indep_of_indep_of_le hind ?_ ?_
  · refine iSup_le fun t ↦ ?_
    exact ((measurable_pi_apply t).comp
      (Measurable.of_comap_le (f := fun ω : ConcreteSpace ↦ X ω.1) le_rfl)).comap_le
  · refine sup_le (iSup_le fun t ↦ ?_) (iSup_le fun k ↦ ?_)
    · exact ((measurable_pi_apply t).comp
        (measurable_fst.comp
          (Measurable.of_comap_le (f := fun ω : ConcreteSpace ↦ Y ω.2) le_rfl))).comap_le
    · exact ((measurable_pi_apply k).comp
        (measurable_snd.comp
          (Measurable.of_comap_le (f := fun ω : ConcreteSpace ↦ Y ω.2) le_rfl))).comap_le

/-- `concreteN lam` and `concreteXi` are independent under `concreteMeasure F_sub`. -/
theorem indep_concreteN_xi (lam : ℝ≥0) (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    Indep (processSigma (Ω := ConcreteSpace) (concreteN lam))
      (processSigma (Ω := ConcreteSpace) concreteXi)
      (concreteMeasure F_sub) := by
  let X : (ℕ → ℝ≥0) → (ℝ≥0 → ℕ) := fun w t ↦ poissonCountingProcess lam t w
  let Y : (ℕ → Set.Ioi (-1 : ℝ)) → (ℕ → ℝ) := fun z k ↦ (z k : ℝ)
  have hX : Measurable X := measurable_pi_iff.mpr fun t ↦ measurable_poissonCountingProcess lam t
  have hY : Measurable Y :=
    measurable_pi_iff.mpr fun k ↦ measurable_subtype_coe.comp (measurable_pi_apply k)
  have hind_snd : IndepFun (fun p : (ℕ → ℝ≥0) × (ℕ → Set.Ioi (-1 : ℝ)) ↦ X p.1)
      (fun p : (ℕ → ℝ≥0) × (ℕ → Set.Ioi (-1 : ℝ)) ↦ Y p.2)
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ F_sub)) :=
    indepFun_prod hX hY
  have hmp_snd : MeasurePreserving (fun ω : ConcreteSpace ↦ ω.2) (concreteMeasure F_sub)
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ F_sub)) := by
    rw [concreteMeasure_def]
    exact measurePreserving_snd
  have hind := indepFun_comp_measurePreserving hmp_snd
    (hX.comp measurable_fst) (hY.comp measurable_snd) hind_snd
  rw [IndepFun_iff_Indep] at hind
  rw [processSigma_def, processSigma_def]
  refine indep_of_indep_of_le hind ?_ ?_
  · refine iSup_le fun t ↦ ?_
    exact ((measurable_pi_apply t).comp
      (Measurable.of_comap_le (f := fun ω : ConcreteSpace ↦ X ω.2.1) le_rfl)).comap_le
  · refine iSup_le fun k ↦ ?_
    exact ((measurable_pi_apply k).comp
      (Measurable.of_comap_le (f := fun ω : ConcreteSpace ↦ Y ω.2.2) le_rfl)).comap_le

/-- For every intensity `lam : ℝ≥0` and every probability measure `F_sub` on `(-1, ∞)`,
`(concreteW, concreteN lam, concreteXi)` on `(ConcreteSpace, concreteMeasure F_sub)` is a
jump-diffusion market satisfying `IsJumpDiffusion`. -/
theorem isJumpDiffusion_concrete (lam : ℝ≥0) (F_sub : Measure (Set.Ioi (-1 : ℝ)))
    [IsProbabilityMeasure F_sub] :
    IsJumpDiffusion (concreteMeasure F_sub) lam (concreteJumpLaw F_sub)
      concreteW (concreteN lam) concreteXi where
  isBrownian := isBrownianReal_concreteW F_sub
  measurable_W := measurable_concreteW
  isPoisson := isPoissonProcess_concreteN lam F_sub
  isProbabilityMeasure_jump := isProbabilityMeasure_concreteJumpLaw F_sub
  measurable_xi := measurable_concreteXi
  iIndepFun_xi := iIndepFun_concreteXi F_sub
  hasLaw_xi := hasLaw_concreteXi F_sub
  jump_gt_neg_one := concreteXi_gt_neg_one
  indep_W_Nxi := indep_concreteW_Nxi lam F_sub
  indep_N_xi := indep_concreteN_xi lam F_sub

end ConcreteVerification

/-! ### 3. Deterministic Jump Measures and Simulation Model Parameters -/

section SimulationParameters

/-- Dirac jump probability measure on `(-1, ∞)` concentrated at `c > -1`. -/
def diracJumpSub {c : ℝ} (hc : -1 < c) : Measure (Set.Ioi (-1 : ℝ)) :=
  Measure.dirac ⟨c, hc⟩

/-- Unfolding lemma for `diracJumpSub`. -/
theorem diracJumpSub_def {c : ℝ} (hc : -1 < c) :
    diracJumpSub hc = Measure.dirac ⟨c, hc⟩ := by
  rfl

/-- `diracJumpSub hc` is a probability measure. -/
instance isProbabilityMeasure_diracJumpSub {c : ℝ} (hc : -1 < c) :
    IsProbabilityMeasure (diracJumpSub hc) := by
  rw [diracJumpSub_def]
  infer_instance

/-- Pushing `diracJumpSub hc` forward to `ℝ` yields `Measure.dirac c`. -/
@[simp]
theorem concreteJumpLaw_diracJumpSub {c : ℝ} (hc : -1 < c) :
    concreteJumpLaw (diracJumpSub hc) = Measure.dirac c := by
  rw [concreteJumpLaw_def, diracJumpSub_def]
  simp [measurable_subtype_coe]

/-- Simulation drift parameter `μ = 0.15`. -/
def section6Mu : ℝ := 15 / 100

/-- Unfolding lemma for `section6Mu`. -/
theorem section6Mu_def : section6Mu = 15 / 100 := by
  rfl

/-- Simulation volatility parameter `σ = 0.25`. -/
def section6Sigma : ℝ := 25 / 100

/-- Unfolding lemma for `section6Sigma`. -/
theorem section6Sigma_def : section6Sigma = 25 / 100 := by
  rfl

/-- Positivity of `section6Sigma`. -/
theorem section6Sigma_pos : 0 < section6Sigma := by
  rw [section6Sigma_def]
  norm_num

/-- Simulation Poisson jump intensity `λ = 0.3` per month. -/
def section6Lam : ℝ≥0 := ⟨3 / 10, by norm_num⟩

/-- Unfolding lemma for `section6Lam`. -/
theorem section6Lam_def : section6Lam = ⟨3 / 10, by norm_num⟩ := by
  rfl

/-- Positivity of `section6Lam`. -/
theorem section6Lam_pos : 0 < section6Lam := by
  rw [section6Lam_def]
  exact Subtype.mk_lt_mk.mpr (by norm_num)

/-- Simulation proportional transaction cost rate `κ = 0.1`. -/
def section6Kappa : ℝ := 1 / 10

/-- Unfolding lemma for `section6Kappa`. -/
theorem section6Kappa_def : section6Kappa = 1 / 10 := by
  rfl

/-- Nonnegativity of `section6Kappa`. -/
theorem section6Kappa_nonneg : 0 ≤ section6Kappa := by
  rw [section6Kappa_def]
  norm_num

/-- Simulation maturity `T = 12` months. -/
def section6T : ℝ≥0 := 12

/-- Unfolding lemma for `section6T`. -/
theorem section6T_def : section6T = 12 := by
  rfl

/-- Positivity of `section6T`. -/
theorem section6T_pos : 0 < section6T := by
  rw [section6T_def]
  norm_num

/-- Number of discrete rebalancing/transaction payment steps (`5`) in the simulations. -/
def section6Steps : ℕ := 5

/-- Unfolding lemma for `section6Steps`. -/
theorem section6Steps_def : section6Steps = 5 := by
  rfl

/-- Pure negative jump size `ξ ≡ -0.5` in the first simulation case. -/
def section6NegJump : ℝ := -(1 / 2)

/-- Unfolding lemma for `section6NegJump`. -/
theorem section6NegJump_def : section6NegJump = -(1 / 2) := by
  rfl

/-- `section6NegJump > -1`. -/
theorem section6NegJump_gt_neg_one : -1 < section6NegJump := by
  rw [section6NegJump_def]
  norm_num

/-- Pure positive jump size `ξ ≡ 0.5` in the second simulation case. -/
def section6PosJump : ℝ := 1 / 2

/-- Unfolding lemma for `section6PosJump`. -/
theorem section6PosJump_def : section6PosJump = 1 / 2 := by
  rfl

/-- `section6PosJump > -1`. -/
theorem section6PosJump_gt_neg_one : -1 < section6PosJump := by
  rw [section6PosJump_def]
  norm_num

/-- Dirac jump probability measure on `(-1, ∞)` for `ξ ≡ -0.5`. -/
def section6NegJumpSub : Measure (Set.Ioi (-1 : ℝ)) :=
  diracJumpSub section6NegJump_gt_neg_one

/-- Unfolding lemma for `section6NegJumpSub`. -/
theorem section6NegJumpSub_def :
    section6NegJumpSub = diracJumpSub section6NegJump_gt_neg_one := by
  rfl

/-- `section6NegJumpSub` is a probability measure. -/
instance isProbabilityMeasure_section6NegJumpSub :
    IsProbabilityMeasure section6NegJumpSub := by
  rw [section6NegJumpSub_def]
  infer_instance

/-- Dirac jump probability measure on `(-1, ∞)` for `ξ ≡ 0.5`. -/
def section6PosJumpSub : Measure (Set.Ioi (-1 : ℝ)) :=
  diracJumpSub section6PosJump_gt_neg_one

/-- Unfolding lemma for `section6PosJumpSub`. -/
theorem section6PosJumpSub_def :
    section6PosJumpSub = diracJumpSub section6PosJump_gt_neg_one := by
  rfl

/-- `section6PosJumpSub` is a probability measure. -/
instance isProbabilityMeasure_section6PosJumpSub :
    IsProbabilityMeasure section6PosJumpSub := by
  rw [section6PosJumpSub_def]
  infer_instance

/-- Concrete jump-diffusion witness for the pure negative jump simulation (`λ = 0.3`,
`ξ ≡ -0.5`). -/
theorem isJumpDiffusion_section6Neg :
    IsJumpDiffusion (concreteMeasure section6NegJumpSub) section6Lam
      (concreteJumpLaw section6NegJumpSub) concreteW (concreteN section6Lam) concreteXi :=
  isJumpDiffusion_concrete section6Lam section6NegJumpSub

/-- Concrete jump-diffusion witness for the pure positive jump simulation (`λ = 0.3`,
`ξ ≡ 0.5`). -/
theorem isJumpDiffusion_section6Pos :
    IsJumpDiffusion (concreteMeasure section6PosJumpSub) section6Lam
      (concreteJumpLaw section6PosJumpSub) concreteW (concreteN section6Lam) concreteXi :=
  isJumpDiffusion_concrete section6Lam section6PosJumpSub

end SimulationParameters

/-! ### 4. Joint Non-Vacuity Instantiation of `thm_CLH` and `cor_EU_Call_strategy` -/

section JointNonVacuity

/-- For a Dirac jump distribution `diracJumpSub hc`, the `j`-th jump moment is `c ^ j`. -/
theorem jumpMoment_concreteJumpLaw_diracJumpSub {c : ℝ} (hc : -1 < c) (j : ℕ) :
    jumpMoment (concreteJumpLaw (diracJumpSub hc)) j = c ^ j := by
  rw [jumpMoment_def, concreteJumpLaw_diracJumpSub, integral_dirac]

/-- Concrete 5-step trading schedule `t_i = 2 * i` (`0, 2, 4, 6, 8, 10 < 12 = section6T`) for the
Section 6 simulations. -/
def section6Grid : TradingGrid section6Steps where
  times i := 2 * (i.1 : ℝ≥0)
  zero_eq := by simp
  strictMono i j hij := by
    dsimp only
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) zero_lt_two

/-- The maturity `t_5 = 10` of `section6Grid` is strictly less than `section6T = 12`. -/
theorem section6Grid_maturity_lt_section6T :
    (section6Grid.maturity : ℝ) < (section6T : ℝ) := by
  rw [TradingGrid.maturity_def, section6Grid]
  dsimp only
  rw [section6Steps_def, section6T_def]
  norm_num

/-- Zero-holding discrete strategy `π^N ≡ 0` on an `n`-period trading grid. -/
def zeroDiscreteStrategy (n : ℕ) (Ω : Type*) : DiscreteStrategy n Ω where
  holdings _ _ := 0
  terminalHolding _ := 0

/-- At every trading interval, `holdings` for `zeroDiscreteStrategy` evaluates to `0`. -/
@[simp]
theorem zeroDiscreteStrategy_holdings (n : ℕ) (Ω : Type*) (i : Fin n) (ω : Ω) :
    (zeroDiscreteStrategy n Ω).holdings i ω = 0 := by
  simp [zeroDiscreteStrategy]

/-- At every grid date, `strategyAt` for `zeroDiscreteStrategy` evaluates to `0`. -/
@[simp]
theorem strategyAt_zeroDiscreteStrategy (n : ℕ) (Ω : Type*) (i : Fin (n + 1)) (ω : Ω) :
    strategyAt (zeroDiscreteStrategy n Ω) i ω = 0 := by
  cases i using Fin.lastCases with
  | last => simp [zeroDiscreteStrategy]
  | cast j => simp [zeroDiscreteStrategy]

/-- Under `zeroDiscreteStrategy` with initial capital `V₀ = 0`, the portfolio value is identically
`0` at every trading date. -/
@[simp]
theorem portfolioValue_zeroDiscreteStrategy {n : ℕ} {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ : ℝ)
    (grid : TradingGrid n) (k : Fin (n + 1)) (ω : Ω) :
    portfolioValue S κ 0 grid (zeroDiscreteStrategy n Ω) k ω = 0 := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro i ih
    simp [portfolioValue_succ, ih]

/-- `zeroDiscreteStrategy` is predictable relative to any filtration. -/
theorem isPredictable_zeroDiscreteStrategy {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (grid : TradingGrid n) :
    IsPredictableDiscreteStrategy ℱ grid (zeroDiscreteStrategy n Ω) := by
  rw [isPredictableDiscreteStrategy_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have heq : strategyAt (zeroDiscreteStrategy n Ω) 0 = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ strategyAt_zeroDiscreteStrategy n Ω 0 _
    rw [heq]
    exact measurable_const
  · have heq : strategyAt (zeroDiscreteStrategy n Ω) i.succ = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ strategyAt_zeroDiscreteStrategy n Ω i.succ _
    rw [heq]
    exact measurable_const

/-- For `S₀ > 0`, `σ > 0`, `K > 0`, and `t < T`, `bsCallZeroRate σ K T t (bsPrice S₀ μ σ W t ω)`
is nonnegative and bounded above by `bsPrice S₀ μ σ W t ω`. -/
theorem bsCallZeroRate_bsPrice_bounds {Ω : Type*} {S₀ μ σ K T : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hK : 0 < K) {t : ℝ≥0} (ht : (t : ℝ) < T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ bsCallZeroRate σ K T (t : ℝ) (bsPrice S₀ μ σ W t ω) ∧
      bsCallZeroRate σ K T (t : ℝ) (bsPrice S₀ μ σ W t ω) ≤ bsPrice S₀ μ σ W t ω := by
  have hs : 0 < bsPrice S₀ μ σ W t ω := by
    rw [bsPrice_def]
    exact TauCeti.Probability.geometricBrownianMotion_pos hS₀ μ σ W t ω
  rw [bsCallZeroRate_def]
  exact ⟨TauCeti.BlackScholes.callPrice_nonneg hs hσ (sub_pos.mpr ht),
    TauCeti.BlackScholes.callPrice_le hs.le hK.le⟩

/-- On `(ConcreteSpace, concreteMeasure section6NegJumpSub)` with the Section 6 model parameters,
`S₀ = 100`, `K = 100`, and `V₀ = 0`, `zeroDiscreteStrategy` is a genuine CLH strategy
(`IsCLHStrategy`) satisfying all measurability, predictability, moment, and `L²`-integrability
hypotheses of `cor_EU_Call_strategy`. -/
theorem cor_EU_Call_strategy_section6Neg_joint :
    let P := concreteMeasure section6NegJumpSub
    let F := concreteJumpLaw section6NegJumpSub
    let N := concreteN section6Lam
    let hJD := isJumpDiffusion_section6Neg
    let ℱ := jumpDiffusionFiltration concreteW N concreteXi
      hJD.measurable_W hJD.isPoisson.measurable hJD.measurable_xi
    let πN := zeroDiscreteStrategy section6Steps ConcreteSpace
    let g := bsCallZeroRate section6Sigma 100 (section6T : ℝ)
    IsPredictableDiscreteStrategy ℱ section6Grid πN ∧
    Integrable (fun x : ℝ ↦ x) F ∧
    Integrable (fun x : ℝ ↦ x ^ 2) F ∧
    (∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
            section6Kappa 0 section6Grid πN i.castSucc ω -
          πN.holdings i ω *
            jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
              (section6Grid.times i.castSucc) ω) *
          jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) P) ∧
    (∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω *
          g (section6Grid.times i.succ)
            (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω)) P) ∧
    (∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        πN.holdings i ω *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) ^ 2) P) ∧
    (∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
            section6Kappa 0 section6Grid πN i.castSucc ω -
          g (section6Grid.times i.succ)
            (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) +
          πN.holdings i ω *
            (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                (section6Grid.times i.succ) ω -
              jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                (section6Grid.times i.castSucc) ω)) ^ 2) P) ∧
    (∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) ^ 2) P) ∧
    (∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        |strategyAt πN i.succ ω - πN.holdings i ω| *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
              (section6Grid.times i.succ) ω *
            (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
                section6Kappa 0 section6Grid πN i.castSucc ω -
              g (section6Grid.times i.succ)
                (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) +
              πN.holdings i ω *
                (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                    (section6Grid.times i.succ) ω -
                  jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                    (section6Grid.times i.castSucc) ω)))) P) ∧
    IsCLHStrategy P ℱ
      (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
      concreteW 100 section6Mu section6Sigma section6Kappa 0 g section6Grid πN := by
  intro P F N hJD ℱ πN g
  have hS₀ : (0 : ℝ) < 100 := by norm_num
  have hK : (0 : ℝ) < 100 := by norm_num
  have hσ : 0 < section6Sigma := section6Sigma_pos
  have hκ : 0 < section6Kappa := by rw [section6Kappa_def]; norm_num
  have hT : (section6Grid.times (Fin.last section6Steps) : ℝ) < (section6T : ℝ) := by
    simpa only [TradingGrid.maturity_def] using section6Grid_maturity_lt_section6T
  have hpred : IsPredictableDiscreteStrategy ℱ section6Grid πN :=
    isPredictable_zeroDiscreteStrategy ℱ section6Grid
  have hmom1 : Integrable (fun x : ℝ ↦ x) F := by
    dsimp only [F]
    rw [section6NegJumpSub_def, concreteJumpLaw_diracJumpSub]
    exact integrable_dirac (by simp)
  have hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F := by
    dsimp only [F]
    rw [section6NegJumpSub_def, concreteJumpLaw_diracJumpSub]
    exact integrable_dirac (by simp)
  have hmom2' : ∀ j ≤ 2, Integrable (fun x : ℝ ↦ x ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom1
    · exact hmom2
  have hIntBase : ∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
            section6Kappa 0 section6Grid πN i.castSucc ω -
          πN.holdings i ω *
            jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
              (section6Grid.times i.castSucc) ω) *
          jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) P := by
    intro i
    have heq : (fun ω ↦
        (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
            section6Kappa 0 section6Grid πN i.castSucc ω -
          πN.holdings i ω *
            jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
              (section6Grid.times i.castSucc) ω) *
          jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) = fun _ ↦ 0 := by
      ext ω
      simp [πN]
    rw [heq]
    exact integrable_zero _ _ _
  have hIntCrossBS : ∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω *
          g (section6Grid.times i.succ)
            (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω)) P := by
    intro i
    have hTi : ((section6Grid.times i.succ : ℝ≥0) : ℝ) < (section6T : ℝ) :=
      (NNReal.coe_le_coe.mpr (section6Grid.strictMono.monotone (Fin.le_last i.succ))).trans_lt hT
    have hmeas_g : Measurable (fun ω ↦ g (section6Grid.times i.succ)
        (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω)) :=
      (measurable_bsCallZeroRate section6Sigma 100 (section6T : ℝ) _).comp
        ((hJD.measurable_bsPrice_filtration 100 section6Mu section6Sigma
          (section6Grid.times i.succ)).mono (ℱ.le _) le_rfl)
    have hmeas_jd : Measurable (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
        (section6Grid.times i.succ)) :=
      (hJD.measurable_jdPrice_filtration 100 section6Mu section6Sigma
        (section6Grid.times i.succ)).mono (ℱ.le _) le_rfl
    have hjd2 : Integrable (fun ω ↦
        (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
          (section6Grid.times i.succ) ω) ^ 2) P :=
      hJD.integrable_jdPrice_pow 100 section6Mu section6Sigma (section6Grid.times i.succ) 2 hmom2'
    have hbs2 : Integrable (fun ω ↦
        (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) ^ 2) P :=
      hJD.integrable_bsPrice_pow 100 section6Mu section6Sigma (section6Grid.times i.succ) 2
    refine (hjd2.add hbs2).mono' (hmeas_jd.mul hmeas_g).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨hg0, hgle⟩ := bsCallZeroRate_bsPrice_bounds hS₀ hσ hK hTi concreteW ω
    have hjd_pos : 0 < jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
        (section6Grid.times i.succ) ω :=
      jdPrice_pos hS₀ section6Mu section6Sigma concreteXi_gt_neg_one _ ω
    set x := jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
      (section6Grid.times i.succ) ω
    set y := g (section6Grid.times i.succ)
      (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω)
    set z := bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hjd_pos.le hg0)]
    have hxy : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hyz : y ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hg0 hgle 2
    dsimp only [Pi.add_apply]
    linarith
  have hIntHoldSq : ∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        πN.holdings i ω *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) ^ 2) P := by
    intro i
    have heq : (fun ω ↦
        πN.holdings i ω *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) ^ 2) = fun _ ↦ 0 := by
      ext ω
      simp [πN]
    rw [heq]
    exact integrable_zero _ _ _
  have hIntResSq : ∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
            section6Kappa 0 section6Grid πN i.castSucc ω -
          g (section6Grid.times i.succ)
            (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) +
          πN.holdings i ω *
            (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                (section6Grid.times i.succ) ω -
              jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                (section6Grid.times i.castSucc) ω)) ^ 2) P := by
    intro i
    have hTi : ((section6Grid.times i.succ : ℝ≥0) : ℝ) < (section6T : ℝ) :=
      (NNReal.coe_le_coe.mpr (section6Grid.strictMono.monotone (Fin.le_last i.succ))).trans_lt hT
    have hmeas_g : Measurable (fun ω ↦ g (section6Grid.times i.succ)
        (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω)) :=
      (measurable_bsCallZeroRate section6Sigma 100 (section6T : ℝ) _).comp
        ((hJD.measurable_bsPrice_filtration 100 section6Mu section6Sigma
          (section6Grid.times i.succ)).mono (ℱ.le _) le_rfl)
    have hbs2 : Integrable (fun ω ↦
        (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) ^ 2) P :=
      hJD.integrable_bsPrice_pow 100 section6Mu section6Sigma (section6Grid.times i.succ) 2
    have heq : (fun ω ↦
        (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
            section6Kappa 0 section6Grid πN i.castSucc ω -
          g (section6Grid.times i.succ)
            (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) +
          πN.holdings i ω *
            (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                (section6Grid.times i.succ) ω -
              jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                (section6Grid.times i.castSucc) ω)) ^ 2) =
        fun ω ↦ (g (section6Grid.times i.succ)
          (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω)) ^ 2 := by
      ext ω
      simp [πN]
    rw [heq]
    refine hbs2.mono' (hmeas_g.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨hg0, hgle⟩ := bsCallZeroRate_bsPrice_bounds hS₀ hσ hK hTi concreteW ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hg0 hgle 2
  have hIntStepSq : ∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) ^ 2) P := by
    intro i
    have heq : (fun ω ↦
        (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
            (section6Grid.times i.succ) ω) ^ 2) = fun _ ↦ 0 := by
      ext ω
      simp [πN]
    rw [heq]
    exact integrable_zero _ _ _
  have hIntStepCross : ∀ i : Fin section6Steps,
      Integrable (fun ω ↦
        |strategyAt πN i.succ ω - πN.holdings i ω| *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
              (section6Grid.times i.succ) ω *
            (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
                section6Kappa 0 section6Grid πN i.castSucc ω -
              g (section6Grid.times i.succ)
                (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) +
              πN.holdings i ω *
                (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                    (section6Grid.times i.succ) ω -
                  jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                    (section6Grid.times i.castSucc) ω)))) P := by
    intro i
    have heq : (fun ω ↦
        |strategyAt πN i.succ ω - πN.holdings i ω| *
          (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
              (section6Grid.times i.succ) ω *
            (portfolioValue (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
                section6Kappa 0 section6Grid πN i.castSucc ω -
              g (section6Grid.times i.succ)
                (bsPrice 100 section6Mu section6Sigma concreteW (section6Grid.times i.succ) ω) +
              πN.holdings i ω *
                (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                    (section6Grid.times i.succ) ω -
                  jdPrice 100 section6Mu section6Sigma concreteW N concreteXi
                    (section6Grid.times i.castSucc) ω)))) = fun _ ↦ 0 := by
      ext ω
      simp [πN]
    rw [heq]
    exact integrable_zero _ _ _
  have hclh : IsCLHStrategy P ℱ
      (jdPrice 100 section6Mu section6Sigma concreteW N concreteXi)
      concreteW 100 section6Mu section6Sigma section6Kappa 0 g section6Grid πN := by
    refine (thm_CLH hJD hS₀ hκ section6Grid πN hpred
      (fun i ↦ measurable_bsCallZeroRate section6Sigma 100 (section6T : ℝ) _)
      hmom1 hmom2 hIntBase hIntCrossBS hIntHoldSq hIntResSq hIntStepSq hIntStepCross).mpr ?_
    intro i
    refine Eventually.of_forall fun ω ↦ ?_
    have hU_nonpos : clhTestU 100 section6Mu section6Sigma section6Kappa 0 section6Lam F
        concreteW N concreteXi g section6Grid πN i ω ≤ 0 := by
      have hU_eq : clhTestU 100 section6Mu section6Sigma section6Kappa 0 section6Lam F
          concreteW N concreteXi g section6Grid πN i ω =
          -condSpotMulBSValue 100 section6Mu section6Sigma section6Lam F
            concreteW N concreteXi g
            (section6Grid.times i.castSucc) (section6Grid.times i.succ) ω := by
        simp [πN]
      rw [hU_eq, neg_nonpos, condSpotMulBSValue_def]
      refine mul_nonneg (mul_nonneg
        (jdPrice_pos hS₀ section6Mu section6Sigma concreteXi_gt_neg_one _ ω).le
        (Real.exp_pos _).le) ?_
      refine integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le ?_
      have hs_pos : 0 < bsPrice 100 section6Mu section6Sigma concreteW
          (section6Grid.times i.castSucc) ω *
          Real.exp ((section6Mu - section6Sigma ^ 2 / 2) *
            ((section6Grid.times i.succ : ℝ) - (section6Grid.times i.castSucc : ℝ)) +
            section6Sigma * z) := by
        have hbs0 : 0 < bsPrice 100 section6Mu section6Sigma concreteW
            (section6Grid.times i.castSucc) ω := by
          rw [bsPrice_def]
          exact TauCeti.Probability.geometricBrownianMotion_pos hS₀ _ _ _ _ _
        exact mul_pos hbs0 (Real.exp_pos _)
      have hTi : ((section6Grid.times i.succ : ℝ≥0) : ℝ) < (section6T : ℝ) :=
        (NNReal.coe_le_coe.mpr (section6Grid.strictMono.monotone (Fin.le_last i.succ))).trans_lt hT
      have hτ : 0 < (section6T : ℝ) - (section6Grid.times i.succ : ℝ) := sub_pos.mpr hTi
      dsimp only [g]
      rw [bsCallZeroRate_def]
      exact TauCeti.BlackScholes.callPrice_nonneg hs_pos hσ hτ
    refine ⟨fun _ ↦ by simp [πN],
      fun hU_pos ↦ False.elim (not_lt_of_ge hU_nonpos hU_pos)⟩
  exact ⟨hpred, hmom1, hmom2, hIntBase, hIntCrossBS, hIntHoldSq, hIntResSq, hIntStepSq,
    hIntStepCross, hclh⟩

end JointNonVacuity

end Papers.arxiv_2408_10785

end
