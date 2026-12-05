module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09430.AbstractFramework

/-!
# Inductive `⊕`-Compatible Topologies

Section 4.b (`main.tex` lines 1755--1802) of `arXiv:2411.09430`: inductive vector topologies
(`inductiveVecTopology`), Construction 4.b.1 (`directSumInductiveTopology`), the counterexample
`errata4_lemma_4_b_2_counterexample` to the unrepaired Lemma 4.b.2, and the repaired
`coarserInductiveTopology` / `directSumCoarserInductiveTopology` characterization.
-/

public noncomputable section
namespace Papers.arxiv_2411_09430
open Filter Set TopologicalSpace Topology
open scoped ENNReal

private lemma seqContinuousWRT_of_continuous {X Y : Type*} {τX : TopologicalSpace X}
    {τY : TopologicalSpace Y} {f : X → Y} (hf : @Continuous X Y τX τY f) :
    IsSeqContinuousWRT τX τY f := by
  let _ := τX; let _ := τY; exact isSeqContinuousWRT_iff.mpr fun _ _ h ↦ (hf.tendsto _).comp h

private lemma eval_sum_lpSingle2 {idx : ℕ → ℕ} (hinj : Function.Injective idx) (s : Finset ℕ)
    (g : ℕ → ℝ) {i : ℕ} (hi : i ∈ s) :
    ((∑ k ∈ s, g k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (idx k) (1 : ℝ) :
      lp (fun _ : ℕ ↦ ℝ) 2) : ∀ _ : ℕ, ℝ) (idx i) = g i := by
  let ev := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (idx i)
  change ev (∑ k ∈ s, g k • lp.single 2 (idx k) (1 : ℝ)) = g i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul]; change g i * (lp.single 2 (idx i) (1 : ℝ) : ∀ _ : ℕ, ℝ) (idx i) = g i
    rw [lp.single_apply, Pi.single_eq_same, mul_one]
  · intro j _ hj; rw [map_smul]
    change g j * (lp.single 2 (idx j) (1 : ℝ) : ∀ _ : ℕ, ℝ) (idx i) = 0
    rw [lp.single_apply, Pi.single_eq_of_ne (hinj.ne hj.symm), mul_zero]
  · exact fun h ↦ (h hi).elim

private def VecTopCopy (X : Type*) (_ : TopologicalSpace X) := X
private instance {X : Type*} [AddCommGroup X] (τ : TopologicalSpace X) :
    AddCommGroup (VecTopCopy X τ) := ‹AddCommGroup X›
private instance {X : Type*} [AddCommGroup X] [Module ℝ X] (τ : TopologicalSpace X) :
    Module ℝ (VecTopCopy X τ) := ‹Module ℝ X›
private instance {X : Type*} (τ : TopologicalSpace X) : TopologicalSpace (VecTopCopy X τ) := τ

private lemma sInf_vecTop_addGroup_and_smul {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set (TopologicalSpace X))
    (hS : ∀ τ ∈ S, @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ) :
    @IsTopologicalAddGroup X (sInf S) _ ∧ @ContinuousSMul ℝ X _ _ (sInf S) := by
  have _ : ∀ τ : S, IsTopologicalAddGroup (VecTopCopy X τ.1) := fun τ ↦ (hS τ.1 τ.2).1
  have _ : ∀ τ : S, ContinuousSMul ℝ (VecTopCopy X τ.1) := fun τ ↦ (hS τ.1 τ.2).2
  let diag : X →ₗ[ℝ] ∀ τ : S, VecTopCopy X τ.1 :=
    LinearMap.pi fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have heq : sInf S = induced diag Pi.topologicalSpace := by
    rw [sInf_eq_iInf', Pi.topologicalSpace, induced_iInf]
    refine iInf_congr fun τ ↦ ?_; rw [induced_compose]; exact (@induced_id X τ.1).symm
  rw [heq]; exact ⟨isTopologicalAddGroup_induced diag, continuousSMul_induced diag⟩

/-- **Inductive vector topology** (`main.tex` lines 1760--1762): the finest vector topology on `X`
making all `φ j : Y j →ₗ[ℝ] X` continuous. -/
@[instance_reducible] def inductiveVecTopology {X J : Type*} {Y : J → Type*}
    [AddCommGroup X] [Module ℝ X] [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)]
    [∀ j, TopologicalSpace (Y j)] (φ : ∀ j, Y j →ₗ[ℝ] X) : TopologicalSpace X :=
  sInf {τ : TopologicalSpace X |
    @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧ ∀ j, @Continuous (Y j) X _ τ (φ j)}

section InductiveBasic
variable {X J : Type*} {Y : J → Type*} [AddCommGroup X] [Module ℝ X]
  [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)] [∀ j, TopologicalSpace (Y j)]

private lemma inductiveVecTopology_eq (φ : ∀ j, Y j →ₗ[ℝ] X) :
    inductiveVecTopology φ = sInf {τ : TopologicalSpace X | @IsTopologicalAddGroup X τ _ ∧
      @ContinuousSMul ℝ X _ _ τ ∧ ∀ j, @Continuous (Y j) X _ τ (φ j)} := by rfl

theorem isTopologicalAddGroup_inductiveVecTopology (φ : ∀ j, Y j →ₗ[ℝ] X) :
    @IsTopologicalAddGroup X (inductiveVecTopology φ) _ := by
  rw [inductiveVecTopology_eq]
  exact (sInf_vecTop_addGroup_and_smul
    {τ : TopologicalSpace X | @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧
      ∀ j, @Continuous (Y j) X _ τ (φ j)} fun _ h ↦ ⟨h.1, h.2.1⟩).1

theorem continuousSMul_inductiveVecTopology (φ : ∀ j, Y j →ₗ[ℝ] X) :
    @ContinuousSMul ℝ X _ _ (inductiveVecTopology φ) := by
  rw [inductiveVecTopology_eq]
  exact (sInf_vecTop_addGroup_and_smul
    {τ : TopologicalSpace X | @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧
      ∀ j, @Continuous (Y j) X _ τ (φ j)} fun _ h ↦ ⟨h.1, h.2.1⟩).2

theorem continuous_inductiveVecTopology (φ : ∀ j, Y j →ₗ[ℝ] X) (j : J) :
    @Continuous (Y j) X _ (inductiveVecTopology φ) (φ j) := by
  rw [inductiveVecTopology_eq]; exact continuous_sInf_rng.mpr fun _ hτ ↦ hτ.2.2 j

theorem continuous_of_inductiveVecTopology_iff {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τZ : TopologicalSpace Z} (hgrp : @IsTopologicalAddGroup Z τZ _)
    (hsmul : @ContinuousSMul ℝ Z _ _ τZ) (φ : ∀ j, Y j →ₗ[ℝ] X) (g : X →ₗ[ℝ] Z) :
    @Continuous X Z (inductiveVecTopology φ) τZ g ↔
      ∀ j, @Continuous (Y j) Z _ τZ (g.comp (φ j)) := by
  let _ : TopologicalSpace Z := τZ
  refine ⟨fun hg j ↦ @Continuous.comp _ _ _ _ (inductiveVecTopology φ) _ _ _ hg
    (continuous_inductiveVecTopology φ j), fun hall ↦ continuous_iff_le_induced.mpr ?_⟩
  rw [inductiveVecTopology_eq]
  exact sInf_le ⟨isTopologicalAddGroup_induced g, continuousSMul_induced g,
    fun j ↦ continuous_induced_rng.mpr (hall j)⟩
end InductiveBasic

theorem inductiveVecTopology_le_norm {X J : Type*} {Y : J → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)]
    [∀ j, TopologicalSpace (Y j)] {φ : ∀ j, Y j →ₗ[ℝ] X} (hI3 : ∀ j, Continuous (φ j)) :
    inductiveVecTopology φ ≤ UniformSpace.toTopologicalSpace := by
  rw [inductiveVecTopology_eq]; exact sInf_le ⟨inferInstance, inferInstance, hI3⟩

/-- **Repaired Coarser Inductive Topology** (Lemma 4.b.2): the finest vector topology *coarser than
the norm topology* on `X` making all `φ j : Y j →ₗ[ℝ] X` continuous. -/
@[instance_reducible] def coarserInductiveTopology {X J : Type*} {Y : J → Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)]
    [∀ j, TopologicalSpace (Y j)] (φ : ∀ j, Y j →ₗ[ℝ] X) : TopologicalSpace X :=
  sInf {τ : TopologicalSpace X | UniformSpace.toTopologicalSpace ≤ τ ∧
    @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧ ∀ j, @Continuous (Y j) X _ τ (φ j)}

section CoarserInductive
variable {X J : Type*} {Y : J → Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)] [∀ j, TopologicalSpace (Y j)]

private lemma coarserInductiveTopology_eq (φ : ∀ j, Y j →ₗ[ℝ] X) :
    coarserInductiveTopology φ = sInf {τ : TopologicalSpace X |
      UniformSpace.toTopologicalSpace ≤ τ ∧ @IsTopologicalAddGroup X τ _ ∧
      @ContinuousSMul ℝ X _ _ τ ∧ ∀ j, @Continuous (Y j) X _ τ (φ j)} := by rfl

theorem norm_le_coarserInductiveTopology (φ : ∀ j, Y j →ₗ[ℝ] X) :
    UniformSpace.toTopologicalSpace ≤ coarserInductiveTopology φ := by
  rw [coarserInductiveTopology_eq]; exact le_sInf fun _ hτ ↦ hτ.1

theorem isTopologicalAddGroup_coarserInductiveTopology (φ : ∀ j, Y j →ₗ[ℝ] X) :
    @IsTopologicalAddGroup X (coarserInductiveTopology φ) _ := by
  rw [coarserInductiveTopology_eq]
  exact (sInf_vecTop_addGroup_and_smul
    {τ : TopologicalSpace X | UniformSpace.toTopologicalSpace ≤ τ ∧ @IsTopologicalAddGroup X τ _ ∧
      @ContinuousSMul ℝ X _ _ τ ∧ ∀ j, @Continuous (Y j) X _ τ (φ j)}
    fun _ h ↦ ⟨h.2.1, h.2.2.1⟩).1

theorem continuousSMul_coarserInductiveTopology (φ : ∀ j, Y j →ₗ[ℝ] X) :
    @ContinuousSMul ℝ X _ _ (coarserInductiveTopology φ) := by
  rw [coarserInductiveTopology_eq]
  exact (sInf_vecTop_addGroup_and_smul
    {τ : TopologicalSpace X | UniformSpace.toTopologicalSpace ≤ τ ∧ @IsTopologicalAddGroup X τ _ ∧
      @ContinuousSMul ℝ X _ _ τ ∧ ∀ j, @Continuous (Y j) X _ τ (φ j)}
    fun _ h ↦ ⟨h.2.1, h.2.2.1⟩).2

theorem continuous_coarserInductiveTopology (φ : ∀ j, Y j →ₗ[ℝ] X) (j : J) :
    @Continuous (Y j) X _ (coarserInductiveTopology φ) (φ j) := by
  rw [coarserInductiveTopology_eq]; exact continuous_sInf_rng.mpr fun _ hτ ↦ hτ.2.2.2 j

theorem continuous_of_coarserInductiveTopology_iff {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {τZ : TopologicalSpace Z}
    (hle : UniformSpace.toTopologicalSpace ≤ τZ) (hgrp : @IsTopologicalAddGroup Z τZ _)
    (hsmul : @ContinuousSMul ℝ Z _ _ τZ) (φ : ∀ j, Y j →ₗ[ℝ] X) (g : X →ₗ[ℝ] Z)
    (hg_norm : @Continuous X Z UniformSpace.toTopologicalSpace
      UniformSpace.toTopologicalSpace g) :
    @Continuous X Z (coarserInductiveTopology φ) τZ g ↔
      ∀ j, @Continuous (Y j) Z _ τZ (g.comp (φ j)) := by
  refine ⟨fun hg j ↦ @Continuous.comp _ _ _ _ (coarserInductiveTopology φ) τZ _ _ hg
    (continuous_coarserInductiveTopology φ j), fun hall ↦ ?_⟩
  have hind : UniformSpace.toTopologicalSpace ≤ induced g τZ :=
    (continuous_iff_le_induced.mp hg_norm).trans (induced_mono hle)
  let _ : TopologicalSpace Z := τZ; rw [coarserInductiveTopology_eq]
  exact continuous_iff_le_induced.mpr <| sInf_le ⟨hind, isTopologicalAddGroup_induced g,
    continuousSMul_induced g, fun j ↦ continuous_induced_rng.mpr (hall j)⟩
end CoarserInductive

/-- Non-collapse witness: any linear coarser topology `σ` on `X` is recovered as
`coarserInductiveTopology` of the identity map `(X, σ) →ₗ[ℝ] X`. -/
theorem coarserInductiveTopology_id_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : TopologicalSpace X} (hσ : IsLinearCoarserTopology X σ) :
    @coarserInductiveTopology X Unit (fun _ ↦ X) _ _ _ _ (fun _ ↦ σ)
      (fun _ ↦ LinearMap.id) = σ := by
  have h := isLinearCoarserTopology_iff.mp hσ
  rw [@coarserInductiveTopology_eq X Unit (fun _ ↦ X) _ _ _ _ (fun _ ↦ σ)]
  refine le_antisymm (sInf_le ⟨h.2.2.2, h.1, h.2.1, fun _ ↦ @continuous_id X σ⟩)
    (le_sInf fun _ hτ ↦ ?_)
  simpa [induced_id] using continuous_iff_le_induced.mp (hτ.2.2.2 ())

section DirectSumInductive
variable {Γ E J : Type*} {X : Γ → Type*} {Y : J → Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
  [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)]

/-- **Construction 4.b.1** (`main.tex` lines 1766--1787): joint inductive spectrum on
`DirectSumSeq Γ E X`. -/
def directSumInductiveSpectrum (φ : ∀ γ j, Y j →ₗ[ℝ] X γ) (ψ : ∀ j, Y j →ₗ[ℝ] E)
    (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) :
    ∀ idx : (Γ × J) ⊕ J, Y (Sum.elim Prod.snd id idx) →ₗ[ℝ] DirectSumSeq Γ E X
  | .inl (γ, j) => (coordEmbed (E := E) (X := X) γ).toLinearMap.comp (φ γ j)
  | .inr j => (seqEmbed (E := E) u hu).toLinearMap.comp (ψ j)

private lemma directSumInductiveSpectrum_inl (φ : ∀ γ j, Y j →ₗ[ℝ] X γ)
    (ψ : ∀ j, Y j →ₗ[ℝ] E) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (γ : Γ) (j : J) (y : Y j) :
    directSumInductiveSpectrum φ ψ u hu (.inl (γ, j)) y = coordEmbed γ (φ γ j y) := by rfl

private lemma directSumInductiveSpectrum_inr (φ : ∀ γ j, Y j →ₗ[ℝ] X γ)
    (ψ : ∀ j, Y j →ₗ[ℝ] E) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (j : J) (y : Y j) :
    directSumInductiveSpectrum φ ψ u hu (.inr j) y = seqEmbed u hu (ψ j y) := by rfl

variable [∀ j, TopologicalSpace (Y j)]

/-- **Construction 4.b.1** (`main.tex` lines 1766--1787): inductive vector topology `𝔗(ind)` on
`DirectSumSeq Γ E X` generated by `directSumInductiveSpectrum φ ψ u hu`. -/
@[instance_reducible] def directSumInductiveTopology (φ : ∀ γ j, Y j →ₗ[ℝ] X γ)
    (ψ : ∀ j, Y j →ₗ[ℝ] E) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) :
    TopologicalSpace (DirectSumSeq Γ E X) :=
  inductiveVecTopology (directSumInductiveSpectrum φ ψ u hu)

/-- Repaired inductive topology on `DirectSumSeq Γ E X`: finest vector topology coarser than
norm making every `directSumInductiveSpectrum φ ψ u hu idx` continuous. -/
@[instance_reducible] def directSumCoarserInductiveTopology (φ : ∀ γ j, Y j →ₗ[ℝ] X γ)
    (ψ : ∀ j, Y j →ₗ[ℝ] E) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) :
    TopologicalSpace (DirectSumSeq Γ E X) :=
  coarserInductiveTopology (directSumInductiveSpectrum φ ψ u hu)

/-- Repaired **Lemma 4.b.2** (`main.tex` lines 1791--1795): `directSumCoarserInductiveTopology` is
`⊕`-compatible whenever each fiber `coarserInductiveTopology (φ γ)` is Hausdorff and coordinate
functionals on `E` compose continuously with `ψ j`. -/
theorem isDirectSumCompatibleAt_directSumCoarserInductiveTopology
    {φ : ∀ γ j, Y j →ₗ[ℝ] X γ} {ψ : ∀ j, Y j →ₗ[ℝ] E} (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
    (hT2 : ∀ γ, @T2Space (X γ) (coarserInductiveTopology (φ γ)))
    (hcoord_ψ : ∀ j γ, Continuous (fun y : Y j ↦ ψ j y γ)) :
    IsDirectSumCompatibleAt (coarserInductiveTopology ψ)
      (fun γ ↦ coarserInductiveTopology (φ γ))
      (directSumCoarserInductiveTopology φ ψ u hu) u hu := by
  have hproj_cont : ∀ γ₀, @Continuous _ _ (directSumCoarserInductiveTopology φ ψ u hu)
      (coarserInductiveTopology (φ γ₀)) (coordProj (E := E) (X := X) γ₀) := fun γ₀ ↦ by
    refine (continuous_of_coarserInductiveTopology_iff (norm_le_coarserInductiveTopology (φ γ₀))
      (isTopologicalAddGroup_coarserInductiveTopology _)
      (continuousSMul_coarserInductiveTopology _) (directSumInductiveSpectrum φ ψ u hu)
      (coordProj γ₀).toLinearMap (coordProj γ₀).continuous).mpr ?_
    rintro (⟨γ, j⟩ | j)
    · by_cases h : γ = γ₀
      · subst h
        have heq : (coordProj (E := E) (X := X) γ).toLinearMap.comp
            (directSumInductiveSpectrum φ ψ u hu (Sum.inl (γ, j))) = φ γ j := by
          ext y; change coordProj γ (coordEmbed γ (φ γ j y)) = φ γ j y
          rw [coordProj_apply, coordEmbed_apply_self]
        rw [heq]; exact continuous_coarserInductiveTopology (φ γ) j
      · have heq : (coordProj (E := E) (X := X) γ₀).toLinearMap.comp
            (directSumInductiveSpectrum φ ψ u hu (Sum.inl (γ, j))) = 0 := by
          ext y; change coordProj γ₀ (coordEmbed γ (φ γ j y)) = 0
          rw [coordProj_apply, coordEmbed_apply_ne _ (Ne.symm h)]
        rw [heq]; let _ := coarserInductiveTopology (φ γ₀); exact continuous_const
    · change @Continuous (Y j) (X γ₀) _ (coarserInductiveTopology (φ γ₀))
        (fun y ↦ coordProj γ₀ (seqEmbed u hu (ψ j y)))
      have heq : (fun y : Y j ↦ coordProj γ₀ (seqEmbed (E := E) u hu (ψ j y))) =
          fun y ↦ (ψ j y γ₀) • u γ₀ := funext fun y ↦ by rw [coordProj_apply, seqEmbed_apply]
      rw [heq]; let _ := coarserInductiveTopology (φ γ₀)
      have _ := continuousSMul_coarserInductiveTopology (φ γ₀)
      exact (hcoord_ψ j γ₀).smul continuous_const
  have hemb_cont : ∀ γ, @Continuous _ _ (coarserInductiveTopology (φ γ))
      (directSumCoarserInductiveTopology φ ψ u hu) (coordEmbed (E := E) (X := X) γ) := fun γ ↦
    (continuous_of_coarserInductiveTopology_iff (norm_le_coarserInductiveTopology _)
      (isTopologicalAddGroup_coarserInductiveTopology _)
      (continuousSMul_coarserInductiveTopology _) (φ γ) (coordEmbed γ).toLinearMap
      (coordEmbed γ).continuous).mpr fun j ↦
      continuous_coarserInductiveTopology (directSumInductiveSpectrum φ ψ u hu) (Sum.inl (γ, j))
  have hseq_cont : @Continuous _ _ (coarserInductiveTopology ψ)
      (directSumCoarserInductiveTopology φ ψ u hu) (seqEmbed (E := E) u hu) :=
    (continuous_of_coarserInductiveTopology_iff (norm_le_coarserInductiveTopology _)
      (isTopologicalAddGroup_coarserInductiveTopology _)
      (continuousSMul_coarserInductiveTopology _) ψ (seqEmbed u hu).toLinearMap
      (seqEmbed u hu).continuous).mpr fun j ↦
      continuous_coarserInductiveTopology (directSumInductiveSpectrum φ ψ u hu) (Sum.inr j)
  have hτ_t2 : @T2Space (DirectSumSeq Γ E X) (directSumCoarserInductiveTopology φ ψ u hu) := by
    let _ := directSumCoarserInductiveTopology φ ψ u hu
    refine t2Space_iff_nhds.mpr fun x y hxy ↦ ?_
    have ⟨γ, hγ⟩ : ∃ γ, x γ ≠ y γ := by
      by_contra! hall; exact hxy (DirectSumSeq.ext (funext hall))
    let _ := coarserInductiveTopology (φ γ); have _ := hT2 γ
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hγ
    have hxU' : x ∈ coordProj γ ⁻¹' U := by rwa [mem_preimage, coordProj_apply]
    have hyV' : y ∈ coordProj γ ⁻¹' V := by rwa [mem_preimage, coordProj_apply]
    exact ⟨coordProj γ ⁻¹' U, ((hproj_cont γ).isOpen_preimage U hU).mem_nhds hxU',
      coordProj γ ⁻¹' V, ((hproj_cont γ).isOpen_preimage V hV).mem_nhds hyV', hdisj.preimage _⟩
  exact isDirectSumCompatibleAt_iff.mpr ⟨isLinearCoarserTopology_iff.mpr
    ⟨isTopologicalAddGroup_coarserInductiveTopology _,
      continuousSMul_coarserInductiveTopology _, hτ_t2, norm_le_coarserInductiveTopology _⟩,
    fun γ ↦ seqContinuousWRT_of_continuous (hproj_cont γ),
    fun γ ↦ seqContinuousWRT_of_continuous (hemb_cont γ),
    seqContinuousWRT_of_continuous hseq_cont⟩

theorem isDirectSumCompatibleAt_directSumCoarserInductiveTopology_of_le_pointwiseTop
    [∀ j, FirstCountableTopology (Y j)]
    {φ : ∀ γ j, Y j →ₗ[ℝ] X γ} {ψ : ∀ j, Y j →ₗ[ℝ] E} (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
    (hT2 : ∀ γ, @T2Space (X γ) (coarserInductiveTopology (φ γ)))
    (hpt : coarserInductiveTopology ψ ≤ pointwiseTop Γ E) :
    IsDirectSumCompatibleAt (coarserInductiveTopology ψ)
      (fun γ ↦ coarserInductiveTopology (φ γ))
      (directSumCoarserInductiveTopology φ ψ u hu) u hu :=
  isDirectSumCompatibleAt_directSumCoarserInductiveTopology u hu hT2 fun j γ ↦
    continuous_iff_seqContinuous.mpr fun ys y hys ↦ by
      have ht : Tendsto (ψ j ∘ ys) atTop (@nhds E (coarserInductiveTopology ψ) (ψ j y)) := by
        let _ := coarserInductiveTopology ψ
        exact ((continuous_coarserInductiveTopology ψ j).tendsto y).comp hys
      exact tendsto_pointwiseTop_iff.mp (ht.mono_right (nhds_mono hpt)) γ
end DirectSumInductive

/-- Span-singleton spectrum `ℝ →ₗ[ℝ] ℓ₂(ℕ)` along `lp.single 2 0 1`, used in ERRATA #4. -/
def errata4Psi (_ : Unit) : ℝ →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.toSpanSingleton ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 (1 : ℝ))

@[simp] private lemma errata4Psi_apply (j : Unit) (t : ℝ) :
    errata4Psi j t = t • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) := by rfl

private lemma norm_lpSingle2_one (n : ℕ) :
    ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))‖ = 1 := by
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- **ERRATA #4 Counterexample** (`main.tex` Construction 4.b.1 & Lemma 4.b.2, lines 1766--1795):
`errata4Psi` satisfies `(I1)--(I4)`, yet `inductiveVecTopology errata4Psi` is **strictly finer**
than the norm topology, refuting unrepaired Lemma 4.b.2. -/
theorem errata4_lemma_4_b_2_counterexample :
    (∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≠ t₂ → ∃ j, errata4Psi j t₁ ≠ errata4Psi j t₂) ∧
      (∀ j, Continuous (errata4Psi j)) ∧
      inductiveVecTopology errata4Psi < UniformSpace.toTopologicalSpace ∧
      ¬ IsLinearCoarserTopology (lp (fun _ : ℕ ↦ ℝ) 2) (inductiveVecTopology errata4Psi) ∧
      ¬ IsDirectSumCompatibleAt (inductiveVecTopology errata4Psi)
        (fun _ : ℕ ↦ inductiveVecTopology errata4Psi)
        (directSumInductiveTopology (fun _ : ℕ ↦ errata4Psi) errata4Psi
          (fun _ ↦ lp.single 2 0 (1 : ℝ))
          (fun _ ↦ by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]))
        (fun _ ↦ lp.single 2 0 (1 : ℝ))
        (fun _ ↦ by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let b : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
  have hsep : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≠ t₂ → ∃ j, errata4Psi j t₁ ≠ errata4Psi j t₂ :=
    fun t₁ t₂ hne ↦ ⟨(), fun h ↦ hne <| by
      have h0 := congrArg (fun x : E ↦ (x : ∀ _ : ℕ, ℝ) 0) h
      simpa [errata4Psi_apply] using h0⟩
  have hcont : ∀ j, Continuous (errata4Psi j) := fun j ↦
    (continuous_id.smul continuous_const).congr fun t ↦ (errata4Psi_apply j t).symm
  have hb_li : LinearIndependent ℝ b := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
    have hval := eval_sum_lpSingle2 (idx := fun k ↦ k) (fun _ _ h ↦ h) s g hi
    rwa [hg, lp.coeFn_zero, Pi.zero_apply, eq_comm] at hval
  let S : Submodule ℝ E := Submodule.span ℝ (range b)
  obtain ⟨C, hSC⟩ := S.exists_isCompl
  let weight : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ fun n ↦
    (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).symm (if n = 0 then 0 else (n : ℝ))
  let L : E →ₗ[ℝ] ℝ := (weight.comp hb_li.repr).comp (S.projectionOnto C hSC)
  have hL_b (n : ℕ) : L (b n) = if n = 0 then 0 else (n : ℝ) := by
    have hmem : b n ∈ S := Submodule.subset_span ⟨n, rfl⟩
    have hproj : S.projectionOnto C hSC (b n) = ⟨b n, hmem⟩ :=
      Submodule.projectionOnto_apply_left hSC ⟨b n, hmem⟩
    have hrepr : hb_li.repr ⟨b n, hmem⟩ = Finsupp.single n 1 := sub_eq_zero.mp <|
      linearIndependent_iff.mp hb_li _ <| by
        rw [map_sub, hb_li.linearCombination_repr, Submodule.coe_mk,
          Finsupp.linearCombination_single, one_smul, sub_self]
    simp [L, hproj, hrepr, weight]
  have hL_b0 : L (lp.single 2 0 (1 : ℝ)) = 0 := hL_b 0
  have hL_psi : L.comp (errata4Psi ()) = 0 := LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, errata4Psi_apply, map_smul, hL_b0, smul_zero]; rfl
  have hL_cont : @Continuous E ℝ (inductiveVecTopology errata4Psi) _ L :=
    (continuous_of_inductiveVecTopology_iff inferInstance inferInstance errata4Psi L).mpr
      fun ⟨⟩ ↦ by rw [hL_psi]; exact continuous_const
  have hnot_norm : ¬ Continuous L := fun hL_norm ↦ by
    let z : ℕ → E := fun k ↦ ((k + 1 : ℝ)⁻¹) • b (k + 1)
    have hz_norm : Tendsto z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      have hnorm : ∀ k : ℕ, ‖z k‖ = ((k : ℝ) + 1)⁻¹ := fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_lpSingle2_one, mul_one]
      simp_rw [hnorm]; exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hLz : ∀ k, L (z k) = 1 := fun k ↦ by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [z, map_smul, hL_b (k + 1), inv_mul_cancel₀ hk1]
    have hlim := (hL_norm.tendsto 0).comp hz_norm
    simp only [Function.comp_def, hLz, map_zero] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hnot_le : ¬ (UniformSpace.toTopologicalSpace ≤ inductiveVecTopology errata4Psi) :=
    fun hle ↦ hnot_norm <| @Continuous.comp _ _ _ _ (inductiveVecTopology errata4Psi) _ _ _
      hL_cont (continuous_id_of_le hle)
  refine ⟨hsep, hcont, lt_of_le_not_ge (inductiveVecTopology_le_norm hcont) hnot_le,
    fun hLC ↦ hnot_le (isLinearCoarserTopology_iff.mp hLC).2.2.2, fun hCompat ↦ hnot_norm ?_⟩
  let u : ℕ → E := fun _ ↦ lp.single 2 0 (1 : ℝ)
  have hu : ∀ _ : ℕ, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 :=
    fun _ ↦ norm_lpSingle2_one 0
  let M : DirectSumSeq ℕ E (fun _ ↦ E) →ₗ[ℝ] ℝ :=
    L.comp (coordProj (E := E) (X := fun _ : ℕ ↦ E) 0).toLinearMap
  have hds_eq : directSumInductiveTopology (fun _ : ℕ ↦ errata4Psi) errata4Psi u hu =
      inductiveVecTopology (directSumInductiveSpectrum (fun _ : ℕ ↦ errata4Psi) errata4Psi u hu) :=
    by rfl
  have hM_cont : @Continuous _ ℝ (directSumInductiveTopology (fun _ : ℕ ↦ errata4Psi)
      errata4Psi u hu) _ M := by
    rw [hds_eq]
    refine (continuous_of_inductiveVecTopology_iff inferInstance inferInstance _ M).mpr ?_
    rintro (⟨n, ⟨⟩⟩ | ⟨⟩)
    · have h0 : M.comp (directSumInductiveSpectrum (fun _ : ℕ ↦ errata4Psi) errata4Psi u hu
          (.inl (n, ()))) = 0 := LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, directSumInductiveSpectrum_inl, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, coordProj_apply]
        by_cases hn : n = 0
        · subst hn; rw [coordEmbed_apply_self, errata4Psi_apply, map_smul, hL_b0, smul_zero]; rfl
        · rw [coordEmbed_apply_ne _ (Ne.symm hn), map_zero]; rfl
      rw [h0]; exact continuous_const
    · have h0 : M.comp (directSumInductiveSpectrum (fun _ : ℕ ↦ errata4Psi) errata4Psi u hu
          (.inr ())) = 0 := LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, directSumInductiveSpectrum_inr, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, coordProj_apply, seqEmbed_apply]
        dsimp only [u]; rw [map_smul, hL_b0, smul_zero]; rfl
      rw [h0]; exact continuous_const
  have hle_ds := (isLinearCoarserTopology_iff.mp (isDirectSumCompatibleAt_iff.mp hCompat).1).2.2.2
  have hM_norm : Continuous M :=
    @Continuous.comp _ _ _ _ (directSumInductiveTopology (fun _ : ℕ ↦ errata4Psi) errata4Psi u hu)
      _ _ _ hM_cont (continuous_id_of_le hle_ds)
  have hL_eq : ⇑L = M ∘ coordEmbed (E := E) (X := fun _ : ℕ ↦ E) 0 := funext fun v ↦ by
    change L v = L ((coordProj 0) (coordEmbed (E := E) (X := fun _ : ℕ ↦ E) 0 v))
    rw [coordProj_apply, coordEmbed_apply_self]
  rw [hL_eq]; exact hM_norm.comp (coordEmbed 0).continuous

end Papers.arxiv_2411_09430
