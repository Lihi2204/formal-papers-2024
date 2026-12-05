module

/- Source paper attribution (adapted work): R. Deb and A. K. Das, "On the solution set of
semi-infinite tensor complementarity problem", arXiv:2401.00189 (2023-12-30),
https://arxiv.org/abs/2401.00189. Copyright © 2023 R. Deb, A. K. Das.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (CC BY 4.0
Section 5 Disclaimer of Warranties). Adapted work: AI-generated Lean 4 formalization modified from
the original preprint. No endorsement by the authors or arXiv is implied. -/

public import PaperLib.Optimization.Complementarity.Tensor

/-!
# Semi-Infinite Tensor Complementarity Definitions and Envelopes

Foundational definitions, feasible and solution sets, componentwise compact envelopes, structured
semi-infinite tensor classes (`S`- and `R₀`-tensors), and residual functions for the semi-infinite
tensor complementarity problem `SITCP(q(ω), A(ω), Ω)` over a finite index type `ι` and parameter
space `ΩType` (Deb and Das, `arXiv:2401.00189`, Sections 2–3).

## Main declarations

- **Solutions, feasible sets, and solution sets**: `Papers.arxiv_2401_00189.IsSITCPSolution`,
  `Papers.arxiv_2401_00189.isSITCPSolution_def`, `Papers.arxiv_2401_00189.isSITCPSolution_iff`,
  `isSITCPSolution_iff_forall_mem`, `IsSITCPSolution.nonneg`,
  `IsSITCPSolution.isTCPSolution`, `sitcpFeasibleSet`,
  `Papers.arxiv_2401_00189.sitcpFeasibleSet_def`, `Papers.arxiv_2401_00189.mem_sitcpFeasibleSet`,
  `sitcpFeasibleSet_eq_iInter`, `isClosed_sitcpFeasibleSet`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet`, `Papers.arxiv_2401_00189.sitcpSolutionSet_def`,
  `Papers.arxiv_2401_00189.mem_sitcpSolutionSet`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet_subset_sitcpFeasibleSet`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet_subset_tcpSolutionSet`,
  `sitcpSolutionSet_eq_iInter`, `isClosed_sitcpSolutionSet`.
- **Componentwise envelopes and continuity**: `Papers.arxiv_2401_00189.supTensor`,
  `infTensor`, `supVec`, `infVec`,
  `le_supTensor`, `infTensor_le`, `le_supVec`,
  `Papers.arxiv_2401_00189.infVec_le`, `Papers.arxiv_2401_00189.exists_mem_eq_supTensor`,
  `Papers.arxiv_2401_00189.exists_mem_eq_infTensor`, `Papers.arxiv_2401_00189.exists_mem_eq_supVec`,
  `Papers.arxiv_2401_00189.exists_mem_eq_infVec`, `Papers.arxiv_2401_00189.infTensor_le_supTensor`,
  `Papers.arxiv_2401_00189.infVec_le_supVec`, `Papers.arxiv_2401_00189.tensorMulVec_infTensor_le`,
  `tensorMulVec_le_supTensor`, `continuousOn_apply_tensorMulVec`,
  `continuousOn_min_residual`, `continuousOn_pTensorResidual`.
- **Semi-infinite structured classes**: `Papers.arxiv_2401_00189.IsSemiInfiniteSTensor`,
  `isSemiInfiniteSTensor_def`, `isSemiInfiniteSTensor_iff`,
  `IsSemiInfiniteR0Tensor`, `isSemiInfiniteR0Tensor_def`,
  `Papers.arxiv_2401_00189.isSemiInfiniteR0Tensor_iff`,
  `Papers.arxiv_2401_00189.isSemiInfiniteR0Tensor_iff_sitcpSolutionSet_eq_singleton_zero`.
- **Residual functions**: `Papers.arxiv_2401_00189.sitcpZzhResidual`,
  `Papers.arxiv_2401_00189.sitcpZzhResidual_def`, `Papers.arxiv_2401_00189.sitcpZzhResidual_nonneg`,
  `pTensorResidual_le_sitcpZzhResidual`, `sitcpZzhResidual_self`,
  `Papers.arxiv_2401_00189.sitcpLevelResidual`, `Papers.arxiv_2401_00189.sitcpLevelResidual_def`,
  `sitcpLevelResidual_nonneg`, `le_sitcpLevelResidual`,
  `Papers.arxiv_2401_00189.exists_mem_eq_sitcpLevelResidual`,
  `Papers.arxiv_2401_00189.sitcpLevelResidual_le_of_forall`.

## Source correspondence

Anchored to `Semi-infinite_TCP.tex`:
- Section 3 (`\label{SICP}`): `IsSITCPSolution`, `sitcpFeasibleSet`, `sitcpSolutionSet`.
- Section 3 (`\label{relation with max and min}`): `supTensor`, `infTensor`, `supVec`, `infVec`.
- Section 3 (semi-infinite `S`- and `R₀`-tensors): `IsSemiInfiniteSTensor`,
  `IsSemiInfiniteR0Tensor`.
- Section 3 (error-bound and level-boundedness residuals): `sitcpZzhResidual`,
  `sitcpLevelResidual`.
-/

@[expose] public section

namespace Papers.arxiv_2401_00189

/-! ### Semi-infinite TCP solutions, feasible sets, and solution sets -/

section SolutionAndFeasibleSets

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι]
variable {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

/-- A vector `x : ι → ℝ` solves the semi-infinite tensor complementarity problem
`SITCP(q(ω), A(ω), Ω)` if `0 ≤ x` and `x` solves `TCP(A ω, q ω)` for every `ω ∈ Ω`. -/
def IsSITCPSolution (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ ω ∈ Ω, Complementarity.IsTCPSolution (A ω) (q ω) x

theorem isSITCPSolution_def (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (x : ι → ℝ) :
    IsSITCPSolution q A Ω x ↔
      (∀ i, 0 ≤ x i) ∧ ∀ ω ∈ Ω, Complementarity.IsTCPSolution (A ω) (q ω) x :=
  Iff.rfl

@[simp, grind =]
theorem isSITCPSolution_iff {x : ι → ℝ} :
    IsSITCPSolution q A Ω x ↔
      (∀ i, 0 ≤ x i) ∧ ∀ ω ∈ Ω, Complementarity.IsTCPSolution (A ω) (q ω) x :=
  Iff.rfl

/-- Over a nonempty parameter set `Ω`, `IsSITCPSolution q A Ω x` reduces to solving
`TCP(A ω, q ω)` for every `ω ∈ Ω`. -/
theorem isSITCPSolution_iff_forall_mem (hne : Ω.Nonempty) {x : ι → ℝ} :
    IsSITCPSolution q A Ω x ↔ ∀ ω ∈ Ω, Complementarity.IsTCPSolution (A ω) (q ω) x := by
  refine ⟨fun hx ↦ hx.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨ω₀, hω₀⟩ := hne
  exact (h ω₀ hω₀).nonneg

/-- Every coordinate of a solution to `SITCP(q(ω), A(ω), Ω)` is nonnegative. -/
theorem IsSITCPSolution.nonneg {x : ι → ℝ} (hx : IsSITCPSolution q A Ω x) (i : ι) : 0 ≤ x i :=
  hx.1 i

/-- Every solution to `SITCP(q(ω), A(ω), Ω)` solves `TCP(A ω, q ω)` at each `ω ∈ Ω`. -/
theorem IsSITCPSolution.isTCPSolution {x : ι → ℝ} (hx : IsSITCPSolution q A Ω x)
    {ω : ΩType} (hω : ω ∈ Ω) : Complementarity.IsTCPSolution (A ω) (q ω) x :=
  hx.2 ω hω

/-- The feasible set `{x : ι → ℝ | 0 ≤ x ∧ ∀ ω ∈ Ω, x ∈ tcpFeasibleSet (A ω) (q ω)}` of
`SITCP(q(ω), A(ω), Ω)`. -/
def sitcpFeasibleSet (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ ω ∈ Ω, x ∈ Complementarity.tcpFeasibleSet (A ω) (q ω)}

theorem sitcpFeasibleSet_def (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) :
    sitcpFeasibleSet q A Ω =
      {x | (∀ i, 0 ≤ x i) ∧ ∀ ω ∈ Ω, x ∈ Complementarity.tcpFeasibleSet (A ω) (q ω)} :=
  rfl

@[simp, grind =]
theorem mem_sitcpFeasibleSet {x : ι → ℝ} :
    x ∈ sitcpFeasibleSet q A Ω ↔
      (∀ i, 0 ≤ x i) ∧ ∀ ω ∈ Ω, x ∈ Complementarity.tcpFeasibleSet (A ω) (q ω) :=
  Iff.rfl

/-- When `Ω` is nonempty, the SITCP feasible set equals the intersection of the pointwise TCP
feasible sets over `ω ∈ Ω`. -/
theorem sitcpFeasibleSet_eq_iInter (hne : Ω.Nonempty) :
    sitcpFeasibleSet q A Ω = ⋂ ω ∈ Ω, Complementarity.tcpFeasibleSet (A ω) (q ω) := by
  ext x
  simp only [mem_sitcpFeasibleSet, Set.mem_iInter]
  refine ⟨fun hx ω hω ↦ hx.2 ω hω, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨ω₀, hω₀⟩ := hne
  exact (Complementarity.mem_tcpFeasibleSet.mp (h ω₀ hω₀)).1

/-- The feasible set `sitcpFeasibleSet q A Ω` is closed in `ι → ℝ`. -/
theorem isClosed_sitcpFeasibleSet (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) : IsClosed (sitcpFeasibleSet q A Ω) := by
  rw [show sitcpFeasibleSet q A Ω =
      Complementarity.nonnegOrthant ι ∩ ⋂ ω ∈ Ω, Complementarity.tcpFeasibleSet (A ω) (q ω) by
    ext x
    simp [Complementarity.mem_nonnegOrthant]]
  exact Complementarity.isClosed_nonnegOrthant.inter
    (isClosed_biInter fun ω _ ↦ Complementarity.isClosed_tcpFeasibleSet (A ω) (q ω))

/-- The solution set `{x : ι → ℝ | IsSITCPSolution q A Ω x}` of `SITCP(q(ω), A(ω), Ω)`. -/
def sitcpSolutionSet (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) : Set (ι → ℝ) :=
  {x | IsSITCPSolution q A Ω x}

theorem sitcpSolutionSet_def (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) :
    sitcpSolutionSet q A Ω = {x | IsSITCPSolution q A Ω x} :=
  rfl

@[simp, grind =]
theorem mem_sitcpSolutionSet {x : ι → ℝ} :
    x ∈ sitcpSolutionSet q A Ω ↔ IsSITCPSolution q A Ω x :=
  Iff.rfl

/-- Every SITCP solution belongs to the SITCP feasible set. -/
theorem sitcpSolutionSet_subset_sitcpFeasibleSet (q : ΩType → ι → ℝ)
    (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    sitcpSolutionSet q A Ω ⊆ sitcpFeasibleSet q A Ω := fun _ hx ↦
  ⟨hx.nonneg, fun ω hω ↦
    Complementarity.tcpSolutionSet_subset_tcpFeasibleSet (A ω) (q ω)
      (Complementarity.mem_tcpSolutionSet.mpr (hx.isTCPSolution hω))⟩

/-- For each `ω ∈ Ω`, `sitcpSolutionSet q A Ω` is contained in `tcpSolutionSet (A ω) (q ω)`. -/
theorem sitcpSolutionSet_subset_tcpSolutionSet {ω : ΩType} (hω : ω ∈ Ω) :
    sitcpSolutionSet q A Ω ⊆ Complementarity.tcpSolutionSet (A ω) (q ω) := fun _ hx ↦
  Complementarity.mem_tcpSolutionSet.mpr (hx.isTCPSolution hω)

/-- When `Ω` is nonempty, the SITCP solution set equals the intersection of the pointwise TCP
solution sets over `ω ∈ Ω`. -/
theorem sitcpSolutionSet_eq_iInter (hne : Ω.Nonempty) :
    sitcpSolutionSet q A Ω = ⋂ ω ∈ Ω, Complementarity.tcpSolutionSet (A ω) (q ω) := by
  ext x
  simp only [mem_sitcpSolutionSet, isSITCPSolution_iff_forall_mem hne, Set.mem_iInter,
    Complementarity.mem_tcpSolutionSet]

/-- The solution set `sitcpSolutionSet q A Ω` is closed in `ι → ℝ`. -/
theorem isClosed_sitcpSolutionSet (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) : IsClosed (sitcpSolutionSet q A Ω) := by
  rw [show sitcpSolutionSet q A Ω =
      Complementarity.nonnegOrthant ι ∩ ⋂ ω ∈ Ω, Complementarity.tcpSolutionSet (A ω) (q ω) by
    ext x
    simp [Complementarity.mem_nonnegOrthant, Complementarity.mem_tcpSolutionSet]]
  exact Complementarity.isClosed_nonnegOrthant.inter
    (isClosed_biInter fun ω _ ↦ Complementarity.isClosed_tcpSolutionSet (A ω) (q ω))

end SolutionAndFeasibleSets

/-! ### Componentwise envelopes on `Ω` and continuity of residuals -/

section Envelopes

private lemma le_sSup_image_of_isCompact {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hcomp : IsCompact Ω) {f : α → ℝ} (hf : ContinuousOn f Ω) {ω : α} (hω : ω ∈ Ω) :
    f ω ≤ sSup (f '' Ω) :=
  le_csSup (hcomp.image_of_continuousOn hf).bddAbove (Set.mem_image_of_mem f hω)

private lemma sInf_image_le_of_isCompact {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hcomp : IsCompact Ω) {f : α → ℝ} (hf : ContinuousOn f Ω) {ω : α} (hω : ω ∈ Ω) :
    sInf (f '' Ω) ≤ f ω :=
  csInf_le (hcomp.image_of_continuousOn hf).bddBelow (Set.mem_image_of_mem f hω)

private lemma exists_mem_eq_sSup_image_of_isCompact {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hne : Ω.Nonempty) (hcomp : IsCompact Ω) {f : α → ℝ} (hf : ContinuousOn f Ω) :
    ∃ ω ∈ Ω, f ω = sSup (f '' Ω) := by
  obtain ⟨ω, hω, hmax⟩ := hcomp.exists_isMaxOn hne hf
  refine ⟨ω, hω, le_antisymm (le_sSup_image_of_isCompact hcomp hf hω) ?_⟩
  refine csSup_le (hne.image f) ?_
  rintro _ ⟨ω', hω', rfl⟩
  exact hmax hω'

private lemma exists_mem_eq_sInf_image_of_isCompact {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hne : Ω.Nonempty) (hcomp : IsCompact Ω) {f : α → ℝ} (hf : ContinuousOn f Ω) :
    ∃ ω ∈ Ω, f ω = sInf (f '' Ω) := by
  obtain ⟨ω, hω, hmin⟩ := hcomp.exists_isMinOn hne hf
  refine ⟨ω, hω, le_antisymm ?_ (sInf_image_le_of_isCompact hcomp hf hω)⟩
  refine le_csInf (hne.image f) ?_
  rintro _ ⟨ω', hω', rfl⟩
  exact hmin hω'

section EnvelopeDefs

variable {m : ℕ} {ι ΩType : Type*}

/-- Componentwise supremum tensor `A_max` over `Ω`. -/
noncomputable def supTensor (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    (Fin m → ι) → ℝ :=
  fun α ↦ sSup ((fun ω ↦ A ω α) '' Ω)

theorem supTensor_def (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    supTensor A Ω = fun α ↦ sSup ((fun ω ↦ A ω α) '' Ω) :=
  rfl

theorem supTensor_apply (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) (α : Fin m → ι) :
    supTensor A Ω α = sSup ((fun ω ↦ A ω α) '' Ω) :=
  rfl

/-- Componentwise infimum tensor `A_min` over `Ω`. -/
noncomputable def infTensor (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    (Fin m → ι) → ℝ :=
  fun α ↦ sInf ((fun ω ↦ A ω α) '' Ω)

theorem infTensor_def (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    infTensor A Ω = fun α ↦ sInf ((fun ω ↦ A ω α) '' Ω) :=
  rfl

theorem infTensor_apply (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) (α : Fin m → ι) :
    infTensor A Ω α = sInf ((fun ω ↦ A ω α) '' Ω) :=
  rfl

/-- Componentwise supremum vector `q_max` over `Ω`. -/
noncomputable def supVec (q : ΩType → ι → ℝ) (Ω : Set ΩType) : ι → ℝ :=
  fun i ↦ sSup ((fun ω ↦ q ω i) '' Ω)

theorem supVec_def (q : ΩType → ι → ℝ) (Ω : Set ΩType) :
    supVec q Ω = fun i ↦ sSup ((fun ω ↦ q ω i) '' Ω) :=
  rfl

theorem supVec_apply (q : ΩType → ι → ℝ) (Ω : Set ΩType) (i : ι) :
    supVec q Ω i = sSup ((fun ω ↦ q ω i) '' Ω) :=
  rfl

/-- Componentwise infimum vector `q_min` over `Ω`. -/
noncomputable def infVec (q : ΩType → ι → ℝ) (Ω : Set ΩType) : ι → ℝ :=
  fun i ↦ sInf ((fun ω ↦ q ω i) '' Ω)

theorem infVec_def (q : ΩType → ι → ℝ) (Ω : Set ΩType) :
    infVec q Ω = fun i ↦ sInf ((fun ω ↦ q ω i) '' Ω) :=
  rfl

theorem infVec_apply (q : ΩType → ι → ℝ) (Ω : Set ΩType) (i : ι) :
    infVec q Ω i = sInf ((fun ω ↦ q ω i) '' Ω) :=
  rfl

end EnvelopeDefs

section EnvelopeBounds

variable {m : ℕ} {ι ΩType : Type*} [TopologicalSpace ΩType]
variable {A : ΩType → (Fin m → ι) → ℝ} {q : ΩType → ι → ℝ} {Ω : Set ΩType}

/-- Under compactness of `Ω` and continuity of `A`, every entry `A ω α` (`ω ∈ Ω`) is bounded
above by `supTensor A Ω α`. -/
theorem le_supTensor (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    {ω : ΩType} (hω : ω ∈ Ω) (α : Fin m → ι) :
    A ω α ≤ supTensor A Ω α :=
  le_sSup_image_of_isCompact hcomp ((continuous_apply α).comp_continuousOn hA) hω

/-- Under compactness of `Ω` and continuity of `A`, `infTensor A Ω α` bounds every entry `A ω α`
(`ω ∈ Ω`) from below. -/
theorem infTensor_le (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    {ω : ΩType} (hω : ω ∈ Ω) (α : Fin m → ι) :
    infTensor A Ω α ≤ A ω α :=
  sInf_image_le_of_isCompact hcomp ((continuous_apply α).comp_continuousOn hA) hω

/-- Under compactness of `Ω` and continuity of `q`, every entry `q ω i` (`ω ∈ Ω`) is bounded
above by `supVec q Ω i`. -/
theorem le_supVec (hcomp : IsCompact Ω) (hq : ContinuousOn q Ω)
    {ω : ΩType} (hω : ω ∈ Ω) (i : ι) :
    q ω i ≤ supVec q Ω i :=
  le_sSup_image_of_isCompact hcomp ((continuous_apply i).comp_continuousOn hq) hω

/-- Under compactness of `Ω` and continuity of `q`, `infVec q Ω i` bounds every entry `q ω i`
(`ω ∈ Ω`) from below. -/
theorem infVec_le (hcomp : IsCompact Ω) (hq : ContinuousOn q Ω)
    {ω : ΩType} (hω : ω ∈ Ω) (i : ι) :
    infVec q Ω i ≤ q ω i :=
  sInf_image_le_of_isCompact hcomp ((continuous_apply i).comp_continuousOn hq) hω

/-- Attainment of `supTensor A Ω α` on nonempty compact `Ω` for continuous `A`. -/
theorem exists_mem_eq_supTensor (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (α : Fin m → ι) : ∃ ω ∈ Ω, A ω α = supTensor A Ω α :=
  exists_mem_eq_sSup_image_of_isCompact hne hcomp ((continuous_apply α).comp_continuousOn hA)

/-- Attainment of `infTensor A Ω α` on nonempty compact `Ω` for continuous `A`. -/
theorem exists_mem_eq_infTensor (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (α : Fin m → ι) : ∃ ω ∈ Ω, A ω α = infTensor A Ω α :=
  exists_mem_eq_sInf_image_of_isCompact hne hcomp ((continuous_apply α).comp_continuousOn hA)

/-- Attainment of `supVec q Ω i` on nonempty compact `Ω` for continuous `q`. -/
theorem exists_mem_eq_supVec (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hq : ContinuousOn q Ω)
    (i : ι) : ∃ ω ∈ Ω, q ω i = supVec q Ω i :=
  exists_mem_eq_sSup_image_of_isCompact hne hcomp ((continuous_apply i).comp_continuousOn hq)

/-- Attainment of `infVec q Ω i` on nonempty compact `Ω` for continuous `q`. -/
theorem exists_mem_eq_infVec (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hq : ContinuousOn q Ω)
    (i : ι) : ∃ ω ∈ Ω, q ω i = infVec q Ω i :=
  exists_mem_eq_sInf_image_of_isCompact hne hcomp ((continuous_apply i).comp_continuousOn hq)

/-- Componentwise ordering `infTensor A Ω α ≤ supTensor A Ω α` on compact `Ω` for continuous `A`.
-/
theorem infTensor_le_supTensor (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω) (α : Fin m → ι) :
    infTensor A Ω α ≤ supTensor A Ω α := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨ω, hω⟩ := hne
    exact (infTensor_le hcomp hA hω α).trans (le_supTensor hcomp hA hω α)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [infTensor_apply, supTensor_apply]

/-- Componentwise ordering `infVec q Ω i ≤ supVec q Ω i` on compact `Ω` for continuous `q`. -/
theorem infVec_le_supVec (hcomp : IsCompact Ω) (hq : ContinuousOn q Ω) (i : ι) :
    infVec q Ω i ≤ supVec q Ω i := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨ω, hω⟩ := hne
    exact (infVec_le hcomp hq hω i).trans (le_supVec hcomp hq hω i)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [infVec_apply, supVec_apply]

end EnvelopeBounds

section EnvelopeContractionAndContinuity

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
variable {A : ΩType → (Fin m → ι) → ℝ} {q : ΩType → ι → ℝ} {Ω : Set ΩType}

/-- Lower monotonicity of tensor contraction against `infTensor A Ω` when `0 ≤ x`. -/
theorem tensorMulVec_infTensor_le (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    {ω : ΩType} (hω : ω ∈ Ω) {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    Complementarity.tensorMulVec (infTensor A Ω) x i ≤
      Complementarity.tensorMulVec (A ω) x i :=
  Complementarity.tensorMulVec_le_tensorMulVec (fun α ↦ infTensor_le hcomp hA hω α) hx i

/-- Upper monotonicity of tensor contraction against `supTensor A Ω` when `0 ≤ x`. -/
theorem tensorMulVec_le_supTensor (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    {ω : ΩType} (hω : ω ∈ Ω) {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    Complementarity.tensorMulVec (A ω) x i ≤
      Complementarity.tensorMulVec (supTensor A Ω) x i :=
  Complementarity.tensorMulVec_le_tensorMulVec (fun α ↦ le_supTensor hcomp hA hω α) hx i

/-- Continuity of `ω ↦ tensorMulVec (A ω) x` on `Ω` for fixed `x`. -/
theorem continuousOn_apply_tensorMulVec (hA : ContinuousOn A Ω) (x : ι → ℝ) :
    ContinuousOn (fun ω ↦ Complementarity.tensorMulVec (A ω) x) Ω :=
  (Complementarity.continuous_tensorMulVec.comp
    (continuous_id.prodMk continuous_const)).comp_continuousOn hA

/-- Continuity of the squared Euclidean minimum residual in `ω` on `Ω` for fixed `x`. -/
theorem continuousOn_min_residual (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω) (x : ι → ℝ) :
    ContinuousOn (fun ω ↦
      ‖WithLp.toLp 2 fun i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖ ^ 2)
      Ω := by
  have hpi : ContinuousOn
      (fun ω i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)) Ω :=
    continuousOn_pi.mpr fun i ↦ continuousOn_const.inf
      (((continuous_apply i).comp_continuousOn (continuousOn_apply_tensorMulVec hA x)).add
        ((continuous_apply i).comp_continuousOn hq))
  have hnorm : ContinuousOn (fun ω ↦
      ‖WithLp.toLp 2 fun i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖) Ω :=
    (continuous_norm.comp (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ)).comp_continuousOn hpi
  exact hnorm.pow 2

/-- Continuity of the Zheng–Zhang–Huang residual `pTensorResidual m (A ω) (q ω) y x` in `ω` on
`Ω` when `2 ≤ m`. -/
theorem continuousOn_pTensorResidual (hm : 2 ≤ m) (hA : ContinuousOn A Ω)
    (hq : ContinuousOn q Ω) (y x : ι → ℝ) :
    ContinuousOn (fun ω ↦ Complementarity.pTensorResidual m (A ω) (q ω) y x) Ω := by
  have hp : 0 < 1 / ((m : ℝ) - 1) := one_div_pos.mpr (by
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith)
  simp_rw [Complementarity.pTensorResidual_def]
  have hpi : ContinuousOn (fun ω i ↦
      min (x i)
        (Complementarity.signedRpow (1 / ((m : ℝ) - 1))
            (Complementarity.tensorMulVec (A ω) (x - y) i) +
          Complementarity.signedRpow (1 / ((m : ℝ) - 1))
            (Complementarity.tensorMulVec (A ω) y i + q ω i))) Ω := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_const.inf ?_
    have h1 : ContinuousOn
        (fun ω ↦ Complementarity.tensorMulVec (A ω) (x - y) i) Ω :=
      (continuous_apply i).comp_continuousOn (continuousOn_apply_tensorMulVec hA (x - y))
    have h2 : ContinuousOn
        (fun ω ↦ Complementarity.tensorMulVec (A ω) y i + q ω i) Ω :=
      ((continuous_apply i).comp_continuousOn (continuousOn_apply_tensorMulVec hA y)).add
        ((continuous_apply i).comp_continuousOn hq)
    exact ((Complementarity.continuous_signedRpow hp).comp_continuousOn h1).add
      ((Complementarity.continuous_signedRpow hp).comp_continuousOn h2)
  exact (continuous_norm.comp (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ)).comp_continuousOn hpi

end EnvelopeContractionAndContinuity

end Envelopes

/-! ### Semi-infinite structured tensor classes -/

section StructuredClasses

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι]
variable {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

/-- A tensor family `A` is a **semi-infinite S-tensor** relative to `Ω` if there exists `x > 0`
such that `tensorMulVec (A ω) x > 0` for all `ω ∈ Ω`. -/
def IsSemiInfiniteSTensor (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) : Prop :=
  ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ ω ∈ Ω, ∀ i, 0 < Complementarity.tensorMulVec (A ω) x i

theorem isSemiInfiniteSTensor_def (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    IsSemiInfiniteSTensor A Ω ↔
      ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ ω ∈ Ω, ∀ i, 0 < Complementarity.tensorMulVec (A ω) x i :=
  Iff.rfl

@[simp, grind =]
theorem isSemiInfiniteSTensor_iff :
    IsSemiInfiniteSTensor A Ω ↔
      ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ ω ∈ Ω, ∀ i, 0 < Complementarity.tensorMulVec (A ω) x i :=
  Iff.rfl

/-- A tensor family `A` is a **semi-infinite R₀-tensor** relative to `Ω` if `0` is the only
solution to `SITCP(0, A(ω), Ω)`. -/
def IsSemiInfiniteR0Tensor (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) : Prop :=
  ∀ x : ι → ℝ, IsSITCPSolution (fun _ _ ↦ 0) A Ω x → x = 0

theorem isSemiInfiniteR0Tensor_def (A : ΩType → (Fin m → ι) → ℝ) (Ω : Set ΩType) :
    IsSemiInfiniteR0Tensor A Ω ↔ ∀ x : ι → ℝ, IsSITCPSolution (fun _ _ ↦ 0) A Ω x → x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSemiInfiniteR0Tensor_iff :
    IsSemiInfiniteR0Tensor A Ω ↔ ∀ x : ι → ℝ, IsSITCPSolution (fun _ _ ↦ 0) A Ω x → x = 0 :=
  Iff.rfl

/-- When `2 ≤ m`, `IsSemiInfiniteR0Tensor A Ω` holds iff the homogeneous SITCP solution set is
`{0}`. -/
theorem isSemiInfiniteR0Tensor_iff_sitcpSolutionSet_eq_singleton_zero (hm : 2 ≤ m) :
    IsSemiInfiniteR0Tensor A Ω ↔ sitcpSolutionSet (fun _ _ ↦ 0) A Ω = {0} := by
  have hzero : IsSITCPSolution (fun _ _ ↦ 0) A Ω 0 := by
    refine ⟨fun _ ↦ le_rfl, fun ω _ ↦ ?_⟩
    rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hm]
    simp
  rw [isSemiInfiniteR0Tensor_iff, Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h ↦ ⟨mem_sitcpSolutionSet.mpr hzero, fun x hx ↦ h x (mem_sitcpSolutionSet.mp hx)⟩,
    fun h x hx ↦ h.2 x (mem_sitcpSolutionSet.mpr hx)⟩

end StructuredClasses

/-! ### Semi-infinite residual functions -/

section Residuals

section ResidualDefs

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι]
variable {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

/-- The semi-infinite Zheng–Zhang–Huang residual `sup_{ω ∈ Ω} pTensorResidual m (A ω) (q ω) y x`.
-/
noncomputable def sitcpZzhResidual (m : ℕ) (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (y x : ι → ℝ) : ℝ :=
  sSup ((fun ω ↦ Complementarity.pTensorResidual m (A ω) (q ω) y x) '' Ω)

theorem sitcpZzhResidual_def (m : ℕ) (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (y x : ι → ℝ) :
    sitcpZzhResidual m q A Ω y x =
      sSup ((fun ω ↦ Complementarity.pTensorResidual m (A ω) (q ω) y x) '' Ω) :=
  rfl

/-- Nonnegativity of `sitcpZzhResidual`. -/
theorem sitcpZzhResidual_nonneg (m : ℕ) (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (y x : ι → ℝ) : 0 ≤ sitcpZzhResidual m q A Ω y x :=
  Real.sSup_nonneg fun _ ⟨ω, _, hω⟩ ↦ hω ▸ Complementarity.pTensorResidual_nonneg m (A ω) (q ω) y x

/-- Vanishing of `sitcpZzhResidual m q A Ω y y` when `2 ≤ m` and `y` is an SITCP solution. -/
theorem sitcpZzhResidual_self (hm : 2 ≤ m) {y : ι → ℝ} (hy : IsSITCPSolution q A Ω y) :
    sitcpZzhResidual m q A Ω y y = 0 := by
  refine le_antisymm ?_ (sitcpZzhResidual_nonneg m q A Ω y y)
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨ω, hω, rfl⟩
  exact (Complementarity.pTensorResidual_self hm
    (Complementarity.mem_tcpSolutionSet.mpr (hy.isTCPSolution hω))).le

/-- The semi-infinite squared Euclidean minimum residual
`sup_{ω ∈ Ω} ‖min x (A ω x^{m-1} + q ω)‖₂²`. -/
noncomputable def sitcpLevelResidual (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (x : ι → ℝ) : ℝ :=
  sSup ((fun ω ↦
    ‖WithLp.toLp 2 fun i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖ ^ 2) '' Ω)

theorem sitcpLevelResidual_def (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (x : ι → ℝ) :
    sitcpLevelResidual q A Ω x = sSup ((fun ω ↦
      ‖WithLp.toLp 2 fun i ↦
        min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖ ^ 2) '' Ω) :=
  rfl

/-- Nonnegativity of `sitcpLevelResidual`. -/
theorem sitcpLevelResidual_nonneg (q : ΩType → ι → ℝ) (A : ΩType → (Fin m → ι) → ℝ)
    (Ω : Set ΩType) (x : ι → ℝ) : 0 ≤ sitcpLevelResidual q A Ω x :=
  Real.sSup_nonneg fun _ ⟨_, _, hω⟩ ↦ hω ▸ sq_nonneg _

/-- Upper bound on `sitcpLevelResidual` from a uniform pointwise bound on nonempty `Ω`. -/
theorem sitcpLevelResidual_le_of_forall (hne : Ω.Nonempty) {x : ι → ℝ} {α : ℝ}
    (h : ∀ ω ∈ Ω,
      ‖WithLp.toLp 2 fun i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖ ^ 2 ≤
        α) :
    sitcpLevelResidual q A Ω x ≤ α := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨ω, hω, rfl⟩
  exact h ω hω

end ResidualDefs

section ResidualCompact

variable {m : ℕ} {ι ΩType : Type*} [Fintype ι] [TopologicalSpace ΩType]
variable {q : ΩType → ι → ℝ} {A : ΩType → (Fin m → ι) → ℝ} {Ω : Set ΩType}

/-- Pointwise dominance of `pTensorResidual` by `sitcpZzhResidual` on compact `Ω` for continuous
data and `2 ≤ m`. -/
theorem pTensorResidual_le_sitcpZzhResidual (hm : 2 ≤ m) (hcomp : IsCompact Ω)
    (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω) {ω : ΩType} (hω : ω ∈ Ω)
    (y x : ι → ℝ) :
    Complementarity.pTensorResidual m (A ω) (q ω) y x ≤ sitcpZzhResidual m q A Ω y x :=
  le_sSup_image_of_isCompact hcomp (continuousOn_pTensorResidual hm hA hq y x) hω

/-- Pointwise dominance of the squared Euclidean minimum residual by `sitcpLevelResidual` on
compact `Ω` for continuous data. -/
theorem le_sitcpLevelResidual (hcomp : IsCompact Ω) (hA : ContinuousOn A Ω)
    (hq : ContinuousOn q Ω) {ω : ΩType} (hω : ω ∈ Ω) (x : ι → ℝ) :
    ‖WithLp.toLp 2 fun i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖ ^ 2 ≤
      sitcpLevelResidual q A Ω x :=
  le_sSup_image_of_isCompact hcomp (continuousOn_min_residual hA hq x) hω

/-- Attainment of `sitcpLevelResidual` on nonempty compact `Ω` for continuous data. -/
theorem exists_mem_eq_sitcpLevelResidual (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hA : ContinuousOn A Ω) (hq : ContinuousOn q Ω) (x : ι → ℝ) :
    ∃ ω ∈ Ω,
      ‖WithLp.toLp 2 fun i ↦ min (x i) (Complementarity.tensorMulVec (A ω) x i + q ω i)‖ ^ 2 =
        sitcpLevelResidual q A Ω x :=
  exists_mem_eq_sSup_image_of_isCompact hne hcomp (continuousOn_min_residual hA hq x)

end ResidualCompact

end Residuals

end Papers.arxiv_2401_00189
