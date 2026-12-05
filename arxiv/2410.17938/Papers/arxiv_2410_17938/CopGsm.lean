module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evie Nielen, Oliver Tse, Karen Veroy,
   "Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional
   Parameters", arXiv:2410.17938, https://arxiv.org/abs/2410.17938. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Configuration Optimization Problems and the Greedy Sampling Method

This module formalizes Configuration Optimization Problems (COPs), the continuous strong greedy
method, and the discrete Greedy Sampling Method (GSM) at metric and set-theoretic generality,
together with Euclidean hypercube specializations and sharpness and suboptimality witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Finite configuration spaces**: `Optimization.configSpaceN`, `Optimization.configSpace`,
  `Optimization.configSpace_eq_iUnion_configSpaceN`, `Optimization.pairwise_disjoint_configSpaceN`,
  `Optimization.configSpaceN_nonempty_iff`, `Optimization.configSpaceN_nonempty_of_finset_subset`.
- **Global COP minimizers and strong greedy updates**: `Optimization.IsGlobalCopMinimizer`,
  `Optimization.isGlobalCopMinimizer_iff_isMinOn`,
  `Optimization.exists_isGlobalCopMinimizer_of_finite`, `Optimization.IsStrongGreedyUpdate`,
  `Optimization.IsStrongGreedyUpdate.cons_mem_configSpaceN`,
  `Optimization.IsStrongGreedyUpdate.insert_mem_configSpaceN`, `Optimization.IsStrongGreedySeq`,
  `Optimization.IsStrongGreedySeq.mem_configSpaceN`.
- **GSM max-loss objectives**: `Optimization.IsGsmObjective`, `Optimization.maxLoss`,
  `Optimization.continuousOn_gsmObjective`, `Optimization.bddAbove_image_gsmObjective_of_isCompact`,
  `Optimization.exists_mem_eq_maxLoss_of_isCompact`, `Optimization.maxLoss_nonneg_of_isCompact`,
  `Optimization.le_maxLoss_of_isCompact`, `Optimization.maxLoss_antitone_of_isCompact`.
- **Discrete Greedy Sampling Method (GSM)**: `Optimization.IsGsmStepChoice`,
  `Optimization.exists_isGsmStepChoice`, `Optimization.gsmChoosePoint`,
  `Optimization.diff_nonempty_of_exists_pos`, `Optimization.isGsmStepChoice_iff_forall_mem_sample`,
  `Optimization.nonempty_diff_and_isGsmStepChoice_iff_of_exists_pos`,
  `Optimization.isGsmStepChoice_iff_mem_and_forall_le_of_exists_pos`, `Optimization.gsmStep`,
  `Optimization.gsmIter`, `Optimization.IsGsmRun`, `Optimization.IsGsmRun.ncard_diff_succ`,
  `Optimization.IsGsmRun.card_sdiff_succ`, `Optimization.IsGsmRun.length_le_card`,
  `Optimization.exists_le_card_gsmIter_fixed`, `Optimization.IsGsmRun.sup'_error_antitone`,
  `Optimization.IsGsmRun.step_error_antitone`, `Optimization.maxLoss_le_sup'_add_mul_of_covering`,
  `Optimization.card_piFinset_const`, `Optimization.euclideanGridSamples`,
  `Optimization.card_euclideanGridSamples`.
- **Witnesses**: `Optimization.cappedConfigDist`, `Optimization.isGsmObjective_cappedConfigDist`,
  `Optimization.unitSquare`, `Optimization.isGsmObjective_unitSquare_cappedConfigDist`,
  `Optimization.not_isGsmObjective_unitSquare_cappedConfigDist_zero`,
  `Optimization.exists_isGsmRun_and_not_unitSquare`,
  `Optimization.exists_strongGreedySeq_not_isGlobalCopMinimizer_two`.

## Source correspondence

Read against `Introduction.tex` and
`GreedySamplingMethod.tex`:

- `Introduction.tex`: `Optimization.configSpaceN`,
  `Optimization.configSpace`, `Optimization.configSpace_eq_iUnion_configSpaceN`,
  `Optimization.pairwise_disjoint_configSpaceN`, `Optimization.configSpaceN_nonempty_iff`,
  `Optimization.IsGlobalCopMinimizer`, `Optimization.exists_isGlobalCopMinimizer_of_finite`.
- `Introduction.tex`: `Optimization.IsStrongGreedyUpdate`,
  `Optimization.IsStrongGreedySeq`, `Optimization.IsStrongGreedySeq.mem_configSpaceN`,
  `Optimization.exists_strongGreedySeq_not_isGlobalCopMinimizer_two`.
- `GreedySamplingMethod.tex`: `Optimization.IsGsmObjective`,
  `Optimization.maxLoss`, `Optimization.exists_mem_eq_maxLoss_of_isCompact`,
  `Optimization.IsGsmStepChoice`,
  `Optimization.nonempty_diff_and_isGsmStepChoice_iff_of_exists_pos`,
  `Optimization.maxLoss_le_sup'_add_mul_of_covering`, `Optimization.card_piFinset_const`,
  `Optimization.card_euclideanGridSamples`.
- `GreedySamplingMethod.tex`: `Optimization.gsmStep`, `Optimization.gsmIter`,
  `Optimization.IsGsmRun`, `Optimization.IsGsmRun.ncard_diff_succ`,
  `Optimization.IsGsmRun.length_le_card`, `Optimization.exists_le_card_gsmIter_fixed`,
  `Optimization.IsGsmRun.sup'_error_antitone`, `Optimization.IsGsmRun.step_error_antitone`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Optimization

/-! ### Finite Configuration Spaces -/

section ConfigSpace
variable {α : Type*}

/-- The space `Γ_n(P)` of finite point configurations in `P` of exact cardinality `n`. -/
def configSpaceN (P : Set α) (n : ℕ) : Set (Finset α) :=
  {γ : Finset α | (γ : Set α) ⊆ P ∧ γ.card = n}
/-- Defining formula for `configSpaceN`. -/
theorem configSpaceN_def (P : Set α) (n : ℕ) :
    configSpaceN P n = {γ : Finset α | (γ : Set α) ⊆ P ∧ γ.card = n} := rfl
@[simp, grind =] theorem mem_configSpaceN_iff {P : Set α} {n : ℕ} {γ : Finset α} :
    γ ∈ configSpaceN P n ↔ (γ : Set α) ⊆ P ∧ γ.card = n := Iff.rfl
@[simp, grind =] theorem configSpaceN_zero (P : Set α) : configSpaceN P 0 = {∅} := by
  ext γ; simp +contextual

/-- Membership in `configSpaceN P 1` holds iff `γ = {p}` for some `p ∈ P`. -/
theorem mem_configSpaceN_one_iff {P : Set α} {γ : Finset α} :
    γ ∈ configSpaceN P 1 ↔ ∃ p ∈ P, γ = {p} := by
  rw [mem_configSpaceN_iff, Finset.card_eq_one]
  exact ⟨fun ⟨h, p, hp⟩ ↦ ⟨p, h (by simp [hp]), hp⟩,
    fun ⟨p, hp, hγ⟩ ↦ ⟨by simpa [hγ] using hp, p, hγ⟩⟩
/-- A singleton `{p}` belongs to `configSpaceN P 1` iff `p ∈ P`. -/
@[grind =] theorem singleton_mem_configSpaceN_one_iff {P : Set α} {p : α} :
    ({p} : Finset α) ∈ configSpaceN P 1 ↔ p ∈ P := by simp
@[simp, grind =] theorem configSpaceN_empty_succ (n : ℕ) :
    configSpaceN (∅ : Set α) (n + 1) = ∅ := by ext γ; simp +contextual [Set.subset_empty_iff]

/-- Monotonicity of `configSpaceN` with respect to domain inclusion. -/
theorem configSpaceN_mono {P Q : Set α} (hPQ : P ⊆ Q) (n : ℕ) :
    configSpaceN P n ⊆ configSpaceN Q n := fun _ hγ ↦ ⟨hγ.1.trans hPQ, hγ.2⟩

/-- Adjoining `p ∈ P` (`p ∉ γ`) via `Finset.cons` maps `configSpaceN P n` into
`configSpaceN P (n + 1)`. -/
theorem cons_mem_configSpaceN {P : Set α} {n : ℕ} {γ : Finset α} {p : α}
    (hγ : γ ∈ configSpaceN P n) (hpP : p ∈ P) (hp : p ∉ γ) :
    γ.cons p hp ∈ configSpaceN P (n + 1) := by
  refine ⟨fun x hx ↦ ?_, by rw [Finset.card_cons, hγ.2]⟩
  rcases Finset.mem_cons.mp (Finset.mem_coe.mp hx) with rfl | hxγ
  · exact hpP
  · exact hγ.1 hxγ

/-- Inserting `p ∈ P \ γ` sends `configSpaceN P n` into `configSpaceN P (n + 1)`. -/
theorem insert_mem_configSpaceN [DecidableEq α] {P : Set α} {n : ℕ} {γ : Finset α} {p : α}
    (hγ : γ ∈ configSpaceN P n) (hp : p ∈ P \ (γ : Set α)) :
    insert p γ ∈ configSpaceN P (n + 1) := by
  have hp' : p ∉ γ := fun h ↦ hp.2 (Finset.mem_coe.mpr h)
  exact Finset.cons_eq_insert p γ hp' ▸ cons_mem_configSpaceN hγ hp.1 hp'

/-- The full space `Γ(P)` of finite point configurations supported in `P`. -/
def configSpace (P : Set α) : Set (Finset α) := {γ : Finset α | (γ : Set α) ⊆ P}
/-- Defining formula for `configSpace`. -/
theorem configSpace_def (P : Set α) : configSpace P = {γ : Finset α | (γ : Set α) ⊆ P} := rfl
@[simp, grind =] theorem mem_configSpace_iff {P : Set α} {γ : Finset α} :
    γ ∈ configSpace P ↔ (γ : Set α) ⊆ P := Iff.rfl
/-- The empty configuration belongs to `configSpace P`. -/
theorem empty_mem_configSpace (P : Set α) : (∅ : Finset α) ∈ configSpace P := by simp
/-- Every `n`-point configuration in `P` belongs to `configSpace P`. -/
theorem configSpaceN_subset_configSpace (P : Set α) (n : ℕ) :
    configSpaceN P n ⊆ configSpace P := fun _ hγ ↦ hγ.1

/-- Decomposition `Γ(P) = ⋃ n : ℕ, Γ_n(P)` of the finite configuration space by cardinality. -/
theorem configSpace_eq_iUnion_configSpaceN (P : Set α) :
    configSpace P = ⋃ n : ℕ, configSpaceN P n := by
  ext γ; simp only [mem_configSpace_iff, mem_iUnion, mem_configSpaceN_iff]
  exact ⟨fun h ↦ ⟨γ.card, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- Distinct cardinality strata `configSpaceN P m` and `configSpaceN P n` are disjoint. -/
theorem pairwise_disjoint_configSpaceN (P : Set α) :
    Pairwise (fun m n : ℕ ↦ Disjoint (configSpaceN P m) (configSpaceN P n)) :=
  fun _ _ hmn ↦ Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.2.symm.trans hn.2)

/-- Finiteness of `configSpace P` when `P` is finite. -/
theorem finite_configSpace_of_finite {P : Set α} (hP : P.Finite) : (configSpace P).Finite :=
  (hP.toFinset.powerset.finite_toSet).subset fun _ hγ ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun _ hx ↦ hP.mem_toFinset.mpr (hγ hx))

/-- Finiteness of `configSpaceN P n` when `P` is finite. -/
theorem finite_configSpaceN_of_finite {P : Set α} (hP : P.Finite) (n : ℕ) :
    (configSpaceN P n).Finite :=
  (finite_configSpace_of_finite hP).subset (configSpaceN_subset_configSpace P n)

/-- On `(S : Set α)` for `S : Finset α`, `configSpaceN ↑S n` equals `S.powersetCard n`. -/
theorem configSpaceN_coe_finset (S : Finset α) (n : ℕ) :
    configSpaceN (S : Set α) n = (S.powersetCard n : Set (Finset α)) := by
  ext γ; simp [Finset.mem_powersetCard]

/-- Nonemptiness criterion: `(configSpaceN P n).Nonempty` holds iff `(n : ℕ∞) ≤ P.encard`. -/
theorem configSpaceN_nonempty_iff {P : Set α} {n : ℕ} :
    (configSpaceN P n).Nonempty ↔ (n : ℕ∞) ≤ P.encard := by
  refine ⟨fun ⟨γ, hγP, hcard⟩ ↦ ?_, fun hn ↦ ?_⟩
  · rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard]; exact Set.encard_mono hγP
  · obtain ⟨t, htP, hncard⟩ := Set.exists_subset_encard_eq hn
    have htfin : t.Finite := Set.encard_ne_top_iff.mp (by rw [hncard]; exact WithTop.coe_ne_top)
    refine ⟨htfin.toFinset, by simpa using htP, WithTop.coe_injective ?_⟩
    simpa [hncard] using (Set.encard_coe_eq_coe_finsetCard htfin.toFinset).symm

/-- If `(S : Set α) ⊆ P` and `n ≤ S.card`, then `configSpaceN P n` is nonempty. -/
theorem configSpaceN_nonempty_of_finset_subset {P : Set α} {S : Finset α} {n : ℕ}
    (hSP : (S : Set α) ⊆ P) (hn : n ≤ S.card) : (configSpaceN P n).Nonempty := by
  obtain ⟨γ, hγS, hcard⟩ := Finset.exists_subset_card_eq hn
  exact ⟨γ, (Finset.coe_subset.mpr hγS).trans hSP, hcard⟩

end ConfigSpace

/-! ### Global Configuration Optimization Problem and Strong Greedy Method -/

section GlobalCopAndStrongGreedy
variable {α : Type*} {P : Set α} {ℒ : Finset α → ℝ}

/-- Global `n`-point COP minimizer: `γ ∈ configSpaceN P n` minimizes `ℒ` over `configSpaceN P n`. -/
def IsGlobalCopMinimizer (P : Set α) (n : ℕ) (ℒ : Finset α → ℝ) (γ : Finset α) : Prop :=
  γ ∈ configSpaceN P n ∧ ∀ η ∈ configSpaceN P n, ℒ γ ≤ ℒ η
/-- Defining formula for `IsGlobalCopMinimizer`. -/
theorem isGlobalCopMinimizer_def (P : Set α) (n : ℕ) (ℒ : Finset α → ℝ) (γ : Finset α) :
    IsGlobalCopMinimizer P n ℒ γ =
      (γ ∈ configSpaceN P n ∧ ∀ η ∈ configSpaceN P n, ℒ γ ≤ ℒ η) := rfl
@[simp, grind =] theorem isGlobalCopMinimizer_iff {n : ℕ} {γ : Finset α} :
    IsGlobalCopMinimizer P n ℒ γ ↔
      γ ∈ configSpaceN P n ∧ ∀ η ∈ configSpaceN P n, ℒ γ ≤ ℒ η := Iff.rfl
/-- Bridge identifying `IsGlobalCopMinimizer P n ℒ γ` with `IsMinOn ℒ (configSpaceN P n) γ`. -/
theorem isGlobalCopMinimizer_iff_isMinOn {n : ℕ} {γ : Finset α} :
    IsGlobalCopMinimizer P n ℒ γ ↔ γ ∈ configSpaceN P n ∧ IsMinOn ℒ (configSpaceN P n) γ := Iff.rfl

/-- On any finite domain `P` with `(configSpaceN P n).Nonempty`, a global COP minimizer exists. -/
theorem exists_isGlobalCopMinimizer_of_finite {n : ℕ} (hP : P.Finite)
    (hne : (configSpaceN P n).Nonempty) (ℒ : Finset α → ℝ) :
    ∃ γ, IsGlobalCopMinimizer P n ℒ γ := by
  have hfin := finite_configSpaceN_of_finite hP n
  obtain ⟨γ, hγmem, hγmin⟩ :=
    Finset.exists_min_image hfin.toFinset ℒ ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  exact ⟨γ, hfin.mem_toFinset.mp hγmem, fun η hη ↦ hγmin η (hfin.mem_toFinset.mpr hη)⟩

/-- Strong greedy single-step update: `p ∈ P \ γ` minimizes the updated loss among all `q ∈ P \ γ`,
formulated via `Finset.cons` without `[DecidableEq α]`. -/
def IsStrongGreedyUpdate (P : Set α) (ℒ : Finset α → ℝ) (γ : Finset α) (p : α) : Prop :=
  ∃ hp : p ∉ γ, p ∈ P ∧ ∀ q ∈ P, ∀ (hq : q ∉ γ), ℒ (γ.cons p hp) ≤ ℒ (γ.cons q hq)
/-- Defining formula for `IsStrongGreedyUpdate`. -/
theorem isStrongGreedyUpdate_def (P : Set α) (ℒ : Finset α → ℝ) (γ : Finset α) (p : α) :
    IsStrongGreedyUpdate P ℒ γ p =
      (∃ hp : p ∉ γ, p ∈ P ∧ ∀ q ∈ P, ∀ (hq : q ∉ γ), ℒ (γ.cons p hp) ≤ ℒ (γ.cons q hq)) := rfl
@[simp, grind =] theorem isStrongGreedyUpdate_iff {γ : Finset α} {p : α} :
    IsStrongGreedyUpdate P ℒ γ p ↔
      ∃ hp : p ∉ γ, p ∈ P ∧ ∀ q ∈ P, ∀ (hq : q ∉ γ), ℒ (γ.cons p hp) ≤ ℒ (γ.cons q hq) := Iff.rfl
/-- A strong greedy update `p` does not belong to `γ`. -/
theorem IsStrongGreedyUpdate.notMem_config {γ : Finset α} {p : α}
    (h : IsStrongGreedyUpdate P ℒ γ p) : p ∉ γ := h.choose
/-- A strong greedy update `p` belongs to `P \ γ`. -/
theorem IsStrongGreedyUpdate.mem_diff {γ : Finset α} {p : α}
    (h : IsStrongGreedyUpdate P ℒ γ p) : p ∈ P \ (γ : Set α) :=
  ⟨h.choose_spec.1, fun hp ↦ h.notMem_config (Finset.mem_coe.mp hp)⟩

/-- Characterization of `IsStrongGreedyUpdate` via `insert` under `[DecidableEq α]`. -/
theorem isStrongGreedyUpdate_iff_insert [DecidableEq α] {γ : Finset α} {p : α} :
    IsStrongGreedyUpdate P ℒ γ p ↔
      p ∈ P \ (γ : Set α) ∧ ∀ q ∈ P \ (γ : Set α), ℒ (insert p γ) ≤ ℒ (insert q γ) := by
  refine ⟨fun ⟨hp, hpP, hmin⟩ ↦ ⟨⟨hpP, hp⟩, fun q hq ↦ ?_⟩,
    fun ⟨⟨hpP, hp⟩, hmin⟩ ↦ ⟨hp, hpP, fun q hqP hq ↦ ?_⟩⟩
  · have hq' : q ∉ γ := hq.2; simpa [Finset.cons_eq_insert] using hmin q hq.1 hq'
  · simpa [Finset.cons_eq_insert] using hmin q ⟨hqP, hq⟩

/-- Characterization of `IsStrongGreedyUpdate` via `γ ∪ {p}` under `[DecidableEq α]`. -/
theorem isStrongGreedyUpdate_iff_union [DecidableEq α] {γ : Finset α} {p : α} :
    IsStrongGreedyUpdate P ℒ γ p ↔
      p ∈ P \ (γ : Set α) ∧ ∀ q ∈ P \ (γ : Set α), ℒ (γ ∪ {p}) ≤ ℒ (γ ∪ {q}) := by
  rw [isStrongGreedyUpdate_iff_insert]; simp

/-- Adjoining a strong greedy update `p` to `γ ∈ configSpaceN P j` yields an element of
`configSpaceN P (j + 1)`. -/
theorem IsStrongGreedyUpdate.cons_mem_configSpaceN {j : ℕ} {γ : Finset α} {p : α}
    (hγ : γ ∈ configSpaceN P j) (hp : IsStrongGreedyUpdate P ℒ γ p)
    (hp_notMem : p ∉ γ := hp.notMem_config) :
    γ.cons p hp_notMem ∈ configSpaceN P (j + 1) :=
  Optimization.cons_mem_configSpaceN hγ hp.mem_diff.1 hp_notMem

/-- Inserting a strong greedy update `p` into `γ ∈ configSpaceN P j` yields an element of
`configSpaceN P (j + 1)`. -/
theorem IsStrongGreedyUpdate.insert_mem_configSpaceN [DecidableEq α] {j : ℕ} {γ : Finset α} {p : α}
    (hγ : γ ∈ configSpaceN P j) (hp : IsStrongGreedyUpdate P ℒ γ p) :
    insert p γ ∈ configSpaceN P (j + 1) :=
  Optimization.insert_mem_configSpaceN hγ hp.mem_diff

/-- A sequence `γ : ℕ → Finset α` is a *strong greedy sequence* on `P` for loss `ℒ` if `γ 1 = {p₁}`
(`p₁ ∈ P`) and each `γ (j + 1)` (`j ≥ 1`) adjoins a strong greedy update `p ∈ P \ γ j`. -/
def IsStrongGreedySeq (P : Set α) (ℒ : Finset α → ℝ) (γ : ℕ → Finset α) : Prop :=
  (∃ p₁ ∈ P, γ 1 = {p₁}) ∧
    ∀ j ≥ 1, ∃ (p : α) (hp : p ∉ γ j),
      IsStrongGreedyUpdate P ℒ (γ j) p ∧ γ (j + 1) = (γ j).cons p hp
/-- Defining formula for `IsStrongGreedySeq`. -/
theorem isStrongGreedySeq_def (P : Set α) (ℒ : Finset α → ℝ) (γ : ℕ → Finset α) :
    IsStrongGreedySeq P ℒ γ = ((∃ p₁ ∈ P, γ 1 = {p₁}) ∧ ∀ j ≥ 1, ∃ (p : α) (hp : p ∉ γ j),
      IsStrongGreedyUpdate P ℒ (γ j) p ∧ γ (j + 1) = (γ j).cons p hp) := rfl
@[simp, grind =] theorem isStrongGreedySeq_iff {γ : ℕ → Finset α} :
    IsStrongGreedySeq P ℒ γ ↔ (∃ p₁ ∈ P, γ 1 = {p₁}) ∧ ∀ j ≥ 1, ∃ (p : α) (hp : p ∉ γ j),
      IsStrongGreedyUpdate P ℒ (γ j) p ∧ γ (j + 1) = (γ j).cons p hp := Iff.rfl
/-- Characterization of `IsStrongGreedySeq` via `insert` under `[DecidableEq α]`. -/
theorem isStrongGreedySeq_iff_insert [DecidableEq α] {γ : ℕ → Finset α} :
    IsStrongGreedySeq P ℒ γ ↔ (∃ p₁ ∈ P, γ 1 = {p₁}) ∧
      ∀ j ≥ 1, ∃ p, IsStrongGreedyUpdate P ℒ (γ j) p ∧ γ (j + 1) = insert p (γ j) := by
  rw [isStrongGreedySeq_iff]; refine and_congr_right' (forall₂_congr fun j _ ↦ ?_)
  exact ⟨fun ⟨p, _, hu, hn⟩ ↦ ⟨p, hu, by simpa [Finset.cons_eq_insert] using hn⟩,
    fun ⟨p, hu, hn⟩ ↦ ⟨p, hu.notMem_config, hu, by simpa [Finset.cons_eq_insert] using hn⟩⟩

/-- Every configuration `γ j` (`j ≥ 1`) of a strong greedy sequence lies in `configSpaceN P j`. -/
theorem IsStrongGreedySeq.mem_configSpaceN {γ : ℕ → Finset α} (h : IsStrongGreedySeq P ℒ γ)
    {j : ℕ} (hj : 1 ≤ j) : γ j ∈ configSpaceN P j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m with
  | zero => obtain ⟨p₁, hp₁, hγ₁⟩ := h.1; exact hγ₁ ▸ singleton_mem_configSpaceN_one_iff.mpr hp₁
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    obtain ⟨p, hp, hupd, hnext⟩ := h.2 (m + 1) hm1
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hnext]
    exact hupd.cons_mem_configSpaceN (ih hm1) hp

/-- Configurations along a strong greedy sequence are nested for `1 ≤ i ≤ j`. -/
theorem IsStrongGreedySeq.subset_of_le {γ : ℕ → Finset α} (h : IsStrongGreedySeq P ℒ γ)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : γ i ⊆ γ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p, hp, _, hnext⟩ := h.2 (i + k) (by omega)
    rw [Nat.add_succ, hnext]; exact (ih (Nat.le_add_right i k)).trans (Finset.subset_cons hp)

end GlobalCopAndStrongGreedy

/-! ### GSM Max-Loss Structure and Objective Axioms -/

section GsmObjective
/-- Continuous worst-case parameter loss `sup_{p ∈ P} J(p, γ)` via `sSup`. -/
noncomputable def maxLoss {α : Type*} (P : Set α) (J : α → Finset α → ℝ) (γ : Finset α) : ℝ :=
  sSup ((fun p ↦ J p γ) '' P)
/-- Defining formula for `maxLoss`. -/
theorem maxLoss_def {α : Type*} (P : Set α) (J : α → Finset α → ℝ) (γ : Finset α) :
    maxLoss P J γ = sSup ((fun p ↦ J p γ) '' P) := rfl

variable {α : Type*} [PseudoMetricSpace α]

/-- Structural axioms for a GSM pointwise error objective `J : α → Finset α → ℝ` on domain `P` with
Lipschitz constant `L_J : ℝ≥0`: nonnegativity, `L_J`-Lipschitz continuity in the parameter,
vanishing on `γ`, and configuration antitonicity. -/
class IsGsmObjective (P : Set α) (J : α → Finset α → ℝ) (L_J : ℝ≥0) : Prop where
  /-- Pointwise nonnegativity on `P` for configurations supported in `P`. -/
  nonneg : ∀ p ∈ P, ∀ γ : Finset α, (γ : Set α) ⊆ P → 0 ≤ J p γ
  /-- Uniform `L_J`-Lipschitz continuity in the parameter on `P`. -/
  lipschitzOn : ∀ γ : Finset α, (γ : Set α) ⊆ P → LipschitzOnWith L_J (fun p ↦ J p γ) P
  /-- Vanishing at every parameter point belonging to `γ`. -/
  vanish_mem : ∀ γ : Finset α, (γ : Set α) ⊆ P → ∀ p ∈ γ, J p γ = 0
  /-- Antitonicity under configuration inclusion `γ₁ ⊆ γ₂ ⊆ P`. -/
  antitone_config :
    ∀ p ∈ P, ∀ ⦃γ₁ γ₂ : Finset α⦄, (γ₂ : Set α) ⊆ P → γ₁ ⊆ γ₂ → J p γ₂ ≤ J p γ₁

/-- Explicit conjunction characterization of `IsGsmObjective P J L_J`. -/
theorem isGsmObjective_iff (P : Set α) (J : α → Finset α → ℝ) (L_J : ℝ≥0) :
    IsGsmObjective P J L_J ↔
      (∀ p ∈ P, ∀ γ : Finset α, (γ : Set α) ⊆ P → 0 ≤ J p γ) ∧
        (∀ γ : Finset α, (γ : Set α) ⊆ P → LipschitzOnWith L_J (fun p ↦ J p γ) P) ∧
        (∀ γ : Finset α, (γ : Set α) ⊆ P → ∀ p ∈ γ, J p γ = 0) ∧
        (∀ p ∈ P, ∀ ⦃γ₁ γ₂ : Finset α⦄, (γ₂ : Set α) ⊆ P → γ₁ ⊆ γ₂ → J p γ₂ ≤ J p γ₁) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Relaxing the Lipschitz constant `L₁ ≤ L₂` preserves `IsGsmObjective`. -/
theorem IsGsmObjective.mono_lipschitz {P : Set α} {J : α → Finset α → ℝ} {L₁ L₂ : ℝ≥0}
    [h : IsGsmObjective P J L₁] (hL : L₁ ≤ L₂) : IsGsmObjective P J L₂ where
  nonneg := h.nonneg
  lipschitzOn γ hγ := (h.lipschitzOn γ hγ).weaken hL
  vanish_mem := h.vanish_mem
  antitone_config := h.antitone_config

/-- Restricting the domain to `Q ⊆ P` preserves `IsGsmObjective`. -/
theorem IsGsmObjective.mono_domain {P Q : Set α} {J : α → Finset α → ℝ} {L_J : ℝ≥0}
    [h : IsGsmObjective P J L_J] (hQP : Q ⊆ P) : IsGsmObjective Q J L_J where
  nonneg p hp γ hγ := h.nonneg p (hQP hp) γ (hγ.trans hQP)
  lipschitzOn γ hγ := (h.lipschitzOn γ (hγ.trans hQP)).mono hQP
  vanish_mem γ hγ := h.vanish_mem γ (hγ.trans hQP)
  antitone_config p hp _ _ hγ₂ hsub := h.antitone_config p (hQP hp) (hγ₂.trans hQP) hsub

section CompactMaxLoss
variable {P : Set α} {J : α → Finset α → ℝ}

/-- Under `IsGsmObjective P J L_J`, `p ↦ J p γ` is continuous on `P` whenever `γ ⊆ P`. -/
theorem continuousOn_gsmObjective {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J] {γ : Finset α}
    (hγ : (γ : Set α) ⊆ P) : ContinuousOn (fun p ↦ J p γ) P := (hobj.lipschitzOn γ hγ).continuousOn

/-- Pointwise Lipschitz difference bound `|J p γ - J q γ| ≤ L_J * dist p q` on `P`. -/
theorem abs_sub_gsmObjective_le {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J] {γ : Finset α}
    (hγ : (γ : Set α) ⊆ P) {p q : α} (hp : p ∈ P) (hq : q ∈ P) :
    |J p γ - J q γ| ≤ L_J * dist p q := by
  simpa [Real.dist_eq] using (hobj.lipschitzOn γ hγ).dist_le_mul p hp q hq

/-- On compact `P`, `(fun p ↦ J p γ) '' P` is bounded above whenever `γ ⊆ P`. -/
theorem bddAbove_image_gsmObjective_of_isCompact {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J]
    (hP : IsCompact P) {γ : Finset α} (hγ : (γ : Set α) ⊆ P) :
    BddAbove ((fun p ↦ J p γ) '' P) :=
  (hP.image_of_continuousOn (hobj.lipschitzOn γ hγ).continuousOn).bddAbove

/-- On compact `P`, `J p γ ≤ maxLoss P J γ` holds for every `p ∈ P` and `γ ⊆ P`. -/
theorem le_maxLoss_of_isCompact {L_J : ℝ≥0} [IsGsmObjective P J L_J] (hP : IsCompact P)
    {γ : Finset α} (hγ : (γ : Set α) ⊆ P) {p : α} (hp : p ∈ P) : J p γ ≤ maxLoss P J γ :=
  le_csSup (bddAbove_image_gsmObjective_of_isCompact (J := J) (L_J := L_J) hP hγ) ⟨p, hp, rfl⟩

/-- On any compact nonempty domain `P`, `maxLoss P J γ` is attained at some `pStar ∈ P`. -/
theorem exists_mem_eq_maxLoss_of_isCompact {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J]
    (hP : IsCompact P) (hPne : P.Nonempty) {γ : Finset α} (hγ : (γ : Set α) ⊆ P) :
    ∃ pStar ∈ P, J pStar γ = maxLoss P J γ ∧ IsMaxOn (fun p ↦ J p γ) P pStar := by
  obtain ⟨pStar, hpStar, hmax⟩ := hP.exists_isMaxOn hPne (hobj.lipschitzOn γ hγ).continuousOn
  refine ⟨pStar, hpStar, le_antisymm
    (le_maxLoss_of_isCompact (J := J) (L_J := L_J) hP hγ hpStar) ?_, hmax⟩
  rw [maxLoss_def]; exact csSup_le (hPne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)

/-- On any compact nonempty domain `P`, `0 ≤ maxLoss P J γ` whenever `γ ⊆ P`. -/
theorem maxLoss_nonneg_of_isCompact {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J]
    (hP : IsCompact P) (hPne : P.Nonempty) {γ : Finset α} (hγ : (γ : Set α) ⊆ P) :
    0 ≤ maxLoss P J γ := by
  obtain ⟨p, hp⟩ := hPne
  exact (hobj.nonneg p hp γ hγ).trans (le_maxLoss_of_isCompact (J := J) (L_J := L_J) hP hγ hp)

/-- Enlarging `γ₁ ⊆ γ₂ ⊆ P` on a compact nonempty domain `P` never increases `maxLoss P J`. -/
theorem maxLoss_antitone_of_isCompact {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J]
    (hP : IsCompact P) (hPne : P.Nonempty) {γ₁ γ₂ : Finset α} (hγ₂ : (γ₂ : Set α) ⊆ P)
    (hsub : γ₁ ⊆ γ₂) : maxLoss P J γ₂ ≤ maxLoss P J γ₁ := by
  have hγ₁ : (γ₁ : Set α) ⊆ P := (Finset.coe_subset.mpr hsub).trans hγ₂
  rw [maxLoss_def]; refine csSup_le (hPne.image _) ?_; rintro _ ⟨p, hp, rfl⟩
  exact (hobj.antitone_config p hp hγ₂ hsub).trans
    (le_maxLoss_of_isCompact (J := J) (L_J := L_J) hP hγ₁ hp)

end CompactMaxLoss
end GsmObjective

/-! ### Discrete Greedy Sampling Method (GSM) -/

section DiscreteGsm
section StepChoice
variable {α : Type*}

/-- Discrete GSM step selection: `p ∈ S \ γ` maximizes `q ↦ J q γ` over all `q ∈ S \ γ`,
formulated on `(S : Set α) \ (γ : Set α)` without `[DecidableEq α]`. -/
def IsGsmStepChoice (S : Finset α) (J : α → Finset α → ℝ) (γ : Finset α) (p : α) : Prop :=
  p ∈ (S : Set α) \ (γ : Set α) ∧ ∀ q ∈ (S : Set α) \ (γ : Set α), J q γ ≤ J p γ
/-- Defining formula for `IsGsmStepChoice`. -/
theorem isGsmStepChoice_def (S : Finset α) (J : α → Finset α → ℝ) (γ : Finset α) (p : α) :
    IsGsmStepChoice S J γ p =
      (p ∈ (S : Set α) \ (γ : Set α) ∧ ∀ q ∈ (S : Set α) \ (γ : Set α), J q γ ≤ J p γ) := rfl
@[simp, grind =] theorem isGsmStepChoice_iff {S : Finset α} {J : α → Finset α → ℝ} {γ : Finset α}
    {p : α} : IsGsmStepChoice S J γ p ↔
      p ∈ (S : Set α) \ (γ : Set α) ∧ ∀ q ∈ (S : Set α) \ (γ : Set α), J q γ ≤ J p γ := Iff.rfl
/-- A GSM step choice belongs to `S`. -/
theorem IsGsmStepChoice.mem_sample {S : Finset α} {J : α → Finset α → ℝ} {γ : Finset α} {p : α}
    (h : IsGsmStepChoice S J γ p) : p ∈ S := Finset.mem_coe.mp h.1.1
/-- A GSM step choice does not belong to `γ`. -/
theorem IsGsmStepChoice.notMem_config {S : Finset α} {J : α → Finset α → ℝ} {γ : Finset α} {p : α}
    (h : IsGsmStepChoice S J γ p) : p ∉ γ := fun hp ↦ h.1.2 (Finset.mem_coe.mpr hp)
/-- Characterization of `IsGsmStepChoice` via `S \ γ : Finset α` under `[DecidableEq α]`. -/
theorem isGsmStepChoice_iff_sdiff [DecidableEq α] {S : Finset α} {J : α → Finset α → ℝ}
    {γ : Finset α} {p : α} :
    IsGsmStepChoice S J γ p ↔ p ∈ S \ γ ∧ ∀ q ∈ S \ γ, J q γ ≤ J p γ := by
  simp [IsGsmStepChoice, Finset.mem_sdiff]

/-- Existence of a discrete GSM step maximizer whenever `S \ γ` is nonempty. -/
theorem exists_isGsmStepChoice {S : Finset α} {J : α → Finset α → ℝ} {γ : Finset α}
    (hne : ((S : Set α) \ (γ : Set α)).Nonempty) : ∃ p, IsGsmStepChoice S J γ p := by
  have hfin : ((S : Set α) \ (γ : Set α)).Finite := S.finite_toSet.subset Set.sdiff_subset
  obtain ⟨p, hpmem, hpmax⟩ := Finset.exists_max_image hfin.toFinset (fun q ↦ J q γ)
    ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  exact ⟨p, hfin.mem_toFinset.mp hpmem, fun q hq ↦ hpmax q (hfin.mem_toFinset.mpr hq)⟩

/-- Chosen discrete GSM maximizer in `(S : Set α) \ (γ : Set α)` when nonempty. -/
noncomputable def gsmChoosePoint (S : Finset α) (J : α → Finset α → ℝ) (γ : Finset α)
    (hne : ((S : Set α) \ (γ : Set α)).Nonempty) : α :=
  (exists_isGsmStepChoice (J := J) hne).choose
/-- `gsmChoosePoint` satisfies `IsGsmStepChoice S J γ`. -/
theorem gsmChoosePoint_spec {S : Finset α} {J : α → Finset α → ℝ} {γ : Finset α}
    (hne : ((S : Set α) \ (γ : Set α)).Nonempty) :
    IsGsmStepChoice S J γ (gsmChoosePoint S J γ hne) :=
  (exists_isGsmStepChoice (J := J) hne).choose_spec
/-- `gsmChoosePoint` does not belong to `γ`. -/
theorem gsmChoosePoint_notMem_config {S : Finset α} {J : α → Finset α → ℝ} {γ : Finset α}
    (hne : ((S : Set α) \ (γ : Set α)).Nonempty) : gsmChoosePoint S J γ hne ∉ γ :=
  (gsmChoosePoint_spec hne).notMem_config

/-- Single iteration operator of the Greedy Sampling Method on `(γ, err) : Finset α × ℝ` with
tolerance `tol`. -/
noncomputable def gsmStep (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ)
    (state : Finset α × ℝ) : Finset α × ℝ :=
  @dite _ (tol < state.2 ∧ ((S : Set α) \ (state.1 : Set α)).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦ (state.1.cons (gsmChoosePoint S J state.1 h.2) (gsmChoosePoint_notMem_config h.2),
      J (gsmChoosePoint S J state.1 h.2) state.1))
    (fun _ ↦ state)
/-- Defining formula for `gsmStep`. -/
theorem gsmStep_def (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (state : Finset α × ℝ) :
    gsmStep S J tol state =
      @dite _ (tol < state.2 ∧ ((S : Set α) \ (state.1 : Set α)).Nonempty)
        (Classical.propDecidable _)
        (fun h ↦ (state.1.cons (gsmChoosePoint S J state.1 h.2) (gsmChoosePoint_notMem_config h.2),
          J (gsmChoosePoint S J state.1 h.2) state.1))
        (fun _ ↦ state) := rfl
/-- Evaluation of `gsmStep` in an active iteration (`tol < err` and `S \ γ` nonempty). -/
theorem gsmStep_of_active {S : Finset α} {J : α → Finset α → ℝ} {tol : ℝ} {γ : Finset α}
    {err : ℝ} (htol : tol < err) (hne : ((S : Set α) \ (γ : Set α)).Nonempty) :
    gsmStep S J tol (γ, err) =
      (γ.cons (gsmChoosePoint S J γ hne) (gsmChoosePoint_notMem_config hne),
        J (gsmChoosePoint S J γ hne) γ) := by simp [gsmStep, htol, hne]
/-- Evaluation of `gsmStep` when `err ≤ tol` or `S ⊆ γ`. -/
theorem gsmStep_of_not_active {S : Finset α} {J : α → Finset α → ℝ} {tol : ℝ}
    {state : Finset α × ℝ}
    (hstop : ¬ (tol < state.2 ∧ ((S : Set α) \ (state.1 : Set α)).Nonempty)) :
    gsmStep S J tol state = state := by simp [gsmStep, hstop]

/-- Iterated GSM state trajectory starting from `({p₀}, tol + 1)`. -/
noncomputable def gsmIter (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (p₀ : α) :
    ℕ → Finset α × ℝ
  | 0 => ({p₀}, tol + 1)
  | k + 1 => gsmStep S J tol (gsmIter S J tol p₀ k)
@[simp, grind =] theorem gsmIter_zero (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (p₀ : α) :
    gsmIter S J tol p₀ 0 = ({p₀}, tol + 1) := rfl
@[simp, grind =] theorem gsmIter_succ (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (p₀ : α)
    (k : ℕ) : gsmIter S J tol p₀ (k + 1) = gsmStep S J tol (gsmIter S J tol p₀ k) := rfl

/-- Relational `K`-step active execution trace of the Greedy Sampling Method on domain `P` with
sample set `S`, objective `J`, and tolerance `tol`. -/
def IsGsmRun (P : Set α) (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (K : ℕ)
    (γ : ℕ → Finset α) (p : ℕ → α) : Prop :=
  (S : Set α) ⊆ P ∧ (∃ p₀ ∈ P, γ 0 = {p₀}) ∧
    ∀ k < K, (∀ m, k = m + 1 → tol < J (p m) (γ m)) ∧
      ∃ hp : p k ∉ γ k, IsGsmStepChoice S J (γ k) (p k) ∧ γ (k + 1) = (γ k).cons (p k) hp
/-- Defining formula for `IsGsmRun`. -/
theorem isGsmRun_def (P : Set α) (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (K : ℕ)
    (γ : ℕ → Finset α) (p : ℕ → α) :
    IsGsmRun P S J tol K γ p = ((S : Set α) ⊆ P ∧ (∃ p₀ ∈ P, γ 0 = {p₀}) ∧
      ∀ k < K, (∀ m, k = m + 1 → tol < J (p m) (γ m)) ∧
        ∃ hp : p k ∉ γ k, IsGsmStepChoice S J (γ k) (p k) ∧ γ (k + 1) = (γ k).cons (p k) hp) := rfl
@[simp, grind =] theorem isGsmRun_iff {P : Set α} {S : Finset α} {J : α → Finset α → ℝ} {tol : ℝ}
    {K : ℕ} {γ : ℕ → Finset α} {p : ℕ → α} :
    IsGsmRun P S J tol K γ p ↔ (S : Set α) ⊆ P ∧ (∃ p₀ ∈ P, γ 0 = {p₀}) ∧
      ∀ k < K, (∀ m, k = m + 1 → tol < J (p m) (γ m)) ∧
        ∃ hp : p k ∉ γ k, IsGsmStepChoice S J (γ k) (p k) ∧ γ (k + 1) = (γ k).cons (p k) hp :=
  Iff.rfl

/-- Characterization of `IsGsmRun` via `insert` under `[DecidableEq α]`. -/
theorem isGsmRun_iff_insert [DecidableEq α] {P : Set α} {S : Finset α} {J : α → Finset α → ℝ}
    {tol : ℝ} {K : ℕ} {γ : ℕ → Finset α} {p : ℕ → α} :
    IsGsmRun P S J tol K γ p ↔ (S : Set α) ⊆ P ∧ (∃ p₀ ∈ P, γ 0 = {p₀}) ∧
      ∀ k < K, (∀ m, k = m + 1 → tol < J (p m) (γ m)) ∧
        IsGsmStepChoice S J (γ k) (p k) ∧ γ (k + 1) = insert (p k) (γ k) := by
  rw [isGsmRun_iff]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun k _ ↦ and_congr_right' ?_))
  exact ⟨fun ⟨_, hc, hn⟩ ↦ ⟨hc, by simpa [Finset.cons_eq_insert] using hn⟩,
    fun ⟨hc, hn⟩ ↦ ⟨hc.notMem_config, hc, by simpa [Finset.cons_eq_insert] using hn⟩⟩

section RunProperties
variable {P : Set α} {S : Finset α} {J : α → Finset α → ℝ} {tol : ℝ} {K : ℕ}
  {γ : ℕ → Finset α} {p : ℕ → α}

/-- At step `k ≤ K` of a GSM run, `γ k` belongs to `configSpaceN P (k + 1)`. -/
theorem IsGsmRun.mem_configSpaceN (h : IsGsmRun P S J tol K γ p) {k : ℕ} (hk : k ≤ K) :
    γ k ∈ configSpaceN P (k + 1) := by
  induction k with
  | zero => obtain ⟨p₀, hp₀, hγ₀⟩ := h.2.1; exact hγ₀ ▸ singleton_mem_configSpaceN_one_iff.mpr hp₀
  | succ k ih =>
    have hkK : k < K := Nat.lt_of_succ_le hk
    obtain ⟨_, hp, hc, hn⟩ := h.2.2 k hkK
    exact hn ▸ Optimization.cons_mem_configSpaceN (ih (Nat.le_of_lt hkK)) (h.1 hc.mem_sample) hp

/-- Every configuration `γ k` (`k ≤ K`) along a GSM run has cardinality `k + 1`. -/
theorem IsGsmRun.card_config (h : IsGsmRun P S J tol K γ p) {k : ℕ} (hk : k ≤ K) :
    (γ k).card = k + 1 := (h.mem_configSpaceN hk).2

/-- Configurations along a GSM run are nested: `γ i ⊆ γ j` for `i ≤ j ≤ K`. -/
theorem IsGsmRun.config_mono (h : IsGsmRun P S J tol K γ p) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    γ i ⊆ γ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m with
  | zero => simp
  | succ m ih =>
    have him : i + m < K := by omega
    obtain ⟨_, hp, _, hn⟩ := h.2.2 (i + m) him
    rw [Nat.add_succ, hn]
    exact (ih (Nat.le_add_right i m) (Nat.le_of_lt him)).trans (Finset.subset_cons hp)

/-- At each active GSM step `k < K`, the remaining sample count in `S \ γ` drops by `1`. -/
theorem IsGsmRun.ncard_diff_succ (h : IsGsmRun P S J tol K γ p) {k : ℕ} (hk : k < K) :
    ((S : Set α) \ (γ (k + 1) : Set α)).ncard + 1 = ((S : Set α) \ (γ k : Set α)).ncard := by
  obtain ⟨_, hp, hc, hn⟩ := h.2.2 k hk
  have hdiff : (S : Set α) \ (γ (k + 1) : Set α) = ((S : Set α) \ (γ k : Set α)) \ {p k} := by
    rw [hn]; ext x
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_cons, Set.mem_singleton_iff]; tauto
  rw [hdiff]
  exact Set.ncard_sdiff_singleton_add_one hc.1 (S.finite_toSet.subset Set.sdiff_subset)

/-- `Finset` cardinality version of remaining-sample decrement under `[DecidableEq α]`. -/
theorem IsGsmRun.card_sdiff_succ [DecidableEq α] (h : IsGsmRun P S J tol K γ p) {k : ℕ}
    (hk : k < K) : (S \ γ (k + 1)).card + 1 = (S \ γ k).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Finset.coe_sdiff, Finset.coe_sdiff]
  exact h.ncard_diff_succ hk

/-- Unconditional finite termination bound: every active GSM run has length `K ≤ S.card`. -/
theorem IsGsmRun.length_le_card (h : IsGsmRun P S J tol K γ p) : K ≤ S.card := by
  have hcons : ∀ k ≤ K,
      ((S : Set α) \ (γ k : Set α)).ncard + k = ((S : Set α) \ (γ 0 : Set α)).ncard := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hkK := Nat.lt_of_succ_le hk
      have := h.ncard_diff_succ hkK; have := ih (Nat.le_of_lt hkK); omega
  have := hcons K le_rfl
  have : ((S : Set α) \ (γ 0 : Set α)).ncard ≤ S.card := by
    simpa using Set.ncard_le_ncard (Set.sdiff_subset (s := (S : Set α))) S.finite_toSet
  omega

end RunProperties

/-- Within at most `S.card` steps, `gsmIter` reaches a stationary termination state satisfying
`err ≤ tol ∨ (S : Set α) ⊆ γ`. -/
theorem exists_le_card_gsmIter_fixed (S : Finset α) (J : α → Finset α → ℝ) (tol : ℝ) (p₀ : α) :
    ∃ k ≤ S.card, gsmStep S J tol (gsmIter S J tol p₀ k) = gsmIter S J tol p₀ k ∧
      ((gsmIter S J tol p₀ k).2 ≤ tol ∨ (S : Set α) ⊆ ((gsmIter S J tol p₀ k).1 : Set α)) := by
  by_contra hcontra; push Not at hcontra
  have hact : ∀ k ≤ S.card, tol < (gsmIter S J tol p₀ k).2 ∧
      ((S : Set α) \ ((gsmIter S J tol p₀ k).1 : Set α)).Nonempty := fun k hk ↦ by
    by_contra hnot
    have hstop := hcontra k hk (gsmStep_of_not_active (S := S) (J := J) (tol := tol) hnot)
    exact hnot ⟨hstop.1, Set.nonempty_iff_ne_empty.mpr fun he ↦ hstop.2 (Set.sdiff_eq_empty.mp he)⟩
  let pSeq : ℕ → α := fun k ↦
    if hk : k ≤ S.card then gsmChoosePoint S J (gsmIter S J tol p₀ k).1 (hact k hk).2 else p₀
  have hrun : IsGsmRun Set.univ S J tol (S.card + 1) (fun k ↦ (gsmIter S J tol p₀ k).1) pSeq := by
    refine ⟨Set.subset_univ _, ⟨p₀, trivial, rfl⟩, fun k hk ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
    · subst hm; have hm_le := Nat.le_of_succ_le (Nat.lt_succ_iff.mp hk)
      have hstep := congrArg Prod.snd
        (gsmStep_of_active (S := S) (J := J) (hact m hm_le).1 (hact m hm_le).2)
      simpa [pSeq, hm_le, hstep] using (hact (m + 1) (Nat.lt_succ_iff.mp hk)).1
    · have hk_le := Nat.lt_succ_iff.mp hk
      have hp_eq : pSeq k = gsmChoosePoint S J (gsmIter S J tol p₀ k).1 (hact k hk_le).2 := by
        simp [pSeq, hk_le]
      refine ⟨hp_eq ▸ gsmChoosePoint_notMem_config (hact k hk_le).2,
        hp_eq ▸ gsmChoosePoint_spec (hact k hk_le).2, ?_⟩
      simpa [pSeq, hk_le] using
        congrArg Prod.fst (gsmStep_of_active (S := S) (J := J) (hact k hk_le).1 (hact k hk_le).2)
  exact Nat.not_succ_le_self S.card hrun.length_le_card

end StepChoice

section MetricProperties
variable {α : Type*} [PseudoMetricSpace α] {P : Set α} {S : Finset α} {J : α → Finset α → ℝ}

/-- Under `IsGsmObjective P J L_J`, `∃ q ∈ S, 0 < J q γ` with `γ ⊆ P` implies `(S \ γ).Nonempty`. -/
theorem diff_nonempty_of_exists_pos {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J] {γ : Finset α}
    (hγ : (γ : Set α) ⊆ P) (hpos : ∃ q ∈ S, 0 < J q γ) : ((S : Set α) \ (γ : Set α)).Nonempty := by
  obtain ⟨q, hqS, hqpos⟩ := hpos
  exact ⟨q, Finset.mem_coe.mpr hqS, fun hqγ ↦ by
    linarith [hobj.vanish_mem γ hγ q (Finset.mem_coe.mp hqγ)]⟩

/-- Under `IsGsmObjective P J L_J` (`S ⊆ P`, `γ ⊆ P`), maximizing `J · γ` over `S \ γ` is
equivalent to belonging to `S \ γ` and maximizing `J · γ` over *all* of `S`. -/
theorem isGsmStepChoice_iff_forall_mem_sample {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J]
    {γ : Finset α} (hSP : (S : Set α) ⊆ P) (hγ : (γ : Set α) ⊆ P) {p : α} :
    IsGsmStepChoice S J γ p ↔ p ∈ (S : Set α) \ (γ : Set α) ∧ ∀ q ∈ S, J q γ ≤ J p γ := by
  refine ⟨fun hp ↦ ⟨hp.1, fun q hqS ↦ ?_⟩,
    fun ⟨hp, hmax⟩ ↦ ⟨hp, fun q hq ↦ hmax q (Finset.mem_coe.mp hq.1)⟩⟩
  by_cases hqγ : q ∈ γ
  · rw [hobj.vanish_mem γ hγ q hqγ]; exact hobj.nonneg p (hSP hp.1.1) γ hγ
  · exact hp.2 q ⟨Finset.mem_coe.mpr hqS, hqγ⟩

/-- Under `IsGsmObjective P J L_J`, if `γ ⊆ P` and `∃ q ∈ S, 0 < J q γ`, then `S \ γ` is nonempty
and `IsGsmStepChoice S J γ p` holds iff `p ∈ S \ γ` and `∀ q ∈ S, J q γ ≤ J p γ`. -/
theorem nonempty_diff_and_isGsmStepChoice_iff_of_exists_pos {L_J : ℝ≥0}
    [hobj : IsGsmObjective P J L_J] {γ : Finset α} (hγ : (γ : Set α) ⊆ P)
    (hpos : ∃ q ∈ S, 0 < J q γ) (p : α) :
    ((S : Set α) \ (γ : Set α)).Nonempty ∧
      (IsGsmStepChoice S J γ p ↔ p ∈ (S : Set α) \ (γ : Set α) ∧ ∀ q ∈ S, J q γ ≤ J p γ) := by
  refine ⟨diff_nonempty_of_exists_pos (P := P) (L_J := L_J) hγ hpos, ?_⟩
  obtain ⟨q₀, hq₀S, hq₀pos⟩ := hpos
  have hq₀_notMem : q₀ ∉ γ := fun h ↦ by linarith [hobj.vanish_mem γ hγ q₀ h]
  refine ⟨fun hp ↦ ⟨hp.1, fun q hqS ↦ ?_⟩,
    fun ⟨hp, hmax⟩ ↦ ⟨hp, fun q hq ↦ hmax q (Finset.mem_coe.mp hq.1)⟩⟩
  by_cases hqγ : q ∈ γ
  · rw [hobj.vanish_mem γ hγ q hqγ]
    exact (hq₀pos.trans_le (hp.2 q₀ ⟨Finset.mem_coe.mpr hq₀S, hq₀_notMem⟩)).le
  · exact hp.2 q ⟨Finset.mem_coe.mpr hqS, hqγ⟩

/-- When `∃ q ∈ S, 0 < J q γ` holds (`γ ⊆ P`), `IsGsmStepChoice S J γ p` is equivalent to `p ∈ S`
maximizing `J · γ` over all of `S`. -/
theorem isGsmStepChoice_iff_mem_and_forall_le_of_exists_pos {L_J : ℝ≥0}
    [hobj : IsGsmObjective P J L_J] {γ : Finset α} (hγ : (γ : Set α) ⊆ P)
    (hpos : ∃ q ∈ S, 0 < J q γ) {p : α} :
    IsGsmStepChoice S J γ p ↔ p ∈ S ∧ ∀ q ∈ S, J q γ ≤ J p γ := by
  rw [(nonempty_diff_and_isGsmStepChoice_iff_of_exists_pos (P := P) (L_J := L_J) hγ hpos p).2]
  refine ⟨fun ⟨hp, hmax⟩ ↦ ⟨Finset.mem_coe.mp hp.1, hmax⟩,
    fun ⟨hpS, hmax⟩ ↦ ⟨⟨Finset.mem_coe.mpr hpS, ?_⟩, hmax⟩⟩
  obtain ⟨q₀, hq₀S, hq₀pos⟩ := hpos
  exact fun hpγ ↦ by linarith [hobj.vanish_mem γ hγ p (Finset.mem_coe.mp hpγ), hmax q₀ hq₀S]

/-- Under `IsGsmObjective P J L_J`, `J p γ` at any GSM step choice equals
`S.sup' hS (fun q ↦ J q γ)`. -/
theorem IsGsmStepChoice.eq_sup' {L_J : ℝ≥0} [IsGsmObjective P J L_J] {γ : Finset α} {p : α}
    (hp : IsGsmStepChoice S J γ p) (hSP : (S : Set α) ⊆ P) (hγ : (γ : Set α) ⊆ P)
    (hS : S.Nonempty := ⟨p, hp.mem_sample⟩) : J p γ = S.sup' hS (fun q ↦ J q γ) :=
  le_antisymm (Finset.le_sup' (fun q ↦ J q γ) hp.mem_sample)
    (Finset.sup'_le hS _ ((isGsmStepChoice_iff_forall_mem_sample (L_J := L_J) hSP hγ).mp hp).2)

/-- Monotonicity of the discrete training-set maximum error `S.sup' hS (fun q ↦ J q (γ k))` along
any GSM run under `IsGsmObjective P J L_J`. -/
theorem IsGsmRun.sup'_error_antitone {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J] {tol : ℝ}
    {K : ℕ} {γ : ℕ → Finset α} {p : ℕ → α} (h : IsGsmRun P S J tol K γ p) (hS : S.Nonempty)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    S.sup' hS (fun q ↦ J q (γ j)) ≤ S.sup' hS (fun q ↦ J q (γ i)) :=
  Finset.sup'_le hS _ fun q hqS ↦
    (hobj.antitone_config q (h.1 hqS) (h.mem_configSpaceN hj).1 (h.config_mono hij hj)).trans
      (Finset.le_sup' (fun r ↦ J r (γ i)) hqS)

/-- One-step monotonicity `J (p (k + 1)) (γ (k + 1)) ≤ J (p k) (γ k)` of the selected GSM step
error along any GSM run under `IsGsmObjective P J L_J`. -/
theorem IsGsmRun.step_error_antitone_succ {L_J : ℝ≥0} [hobj : IsGsmObjective P J L_J] {tol : ℝ}
    {K : ℕ} {γ : ℕ → Finset α} {p : ℕ → α} (h : IsGsmRun P S J tol K γ p) {k : ℕ}
    (hk : k + 1 < K) : J (p (k + 1)) (γ (k + 1)) ≤ J (p k) (γ k) := by
  obtain ⟨_, _, hck, _⟩ := h.2.2 k (Nat.lt_of_succ_lt hk)
  obtain ⟨_, _, hcn, _⟩ := h.2.2 (k + 1) hk
  have hsub : γ k ⊆ γ (k + 1) := h.config_mono (Nat.le_succ k) (Nat.le_of_lt hk)
  exact (hobj.antitone_config (p (k + 1)) (h.1 hcn.mem_sample)
    (h.mem_configSpaceN (Nat.le_of_lt hk)).1 hsub).trans
    (hck.2 (p (k + 1)) ⟨hcn.1.1, fun hmem ↦ hcn.notMem_config (hsub hmem)⟩)

/-- Multi-step monotonicity `J (p j) (γ j) ≤ J (p i) (γ i)` of the selected GSM step error for
`i ≤ j < K`. -/
theorem IsGsmRun.step_error_antitone {L_J : ℝ≥0} [IsGsmObjective P J L_J] {tol : ℝ} {K : ℕ}
    {γ : ℕ → Finset α} {p : ℕ → α} (h : IsGsmRun P S J tol K γ p) {i j : ℕ} (hij : i ≤ j)
    (hj : j < K) : J (p j) (γ j) ≤ J (p i) (γ i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact (h.step_error_antitone_succ (L_J := L_J) hj).trans
      (ih (Nat.le_add_right i m) (Nat.lt_of_succ_lt hj))

/-- Lipschitz covering (dispersion) error bound: if `S ⊆ P` is a nonempty finite `h`-covering of
`P` (`∀ x ∈ P, ∃ s ∈ S, dist x s ≤ h`), then `maxLoss P J γ ≤ S.sup' hS (fun s ↦ J s γ) + L_J * h`
for every `γ ⊆ P`. -/
theorem maxLoss_le_sup'_add_mul_of_covering {L_J : ℝ≥0} [IsGsmObjective P J L_J]
    (hSP : (S : Set α) ⊆ P) (hS : S.Nonempty) {γ : Finset α} (hγ : (γ : Set α) ⊆ P) {h : ℝ}
    (hcov : ∀ x ∈ P, ∃ s ∈ S, dist x s ≤ h) :
    maxLoss P J γ ≤ S.sup' hS (fun s ↦ J s γ) + L_J * h := by
  rw [maxLoss_def]; refine csSup_le ((hS.to_set.mono hSP).image _) ?_
  rintro _ ⟨x, hxP, rfl⟩; obtain ⟨s, hsS, hxs⟩ := hcov x hxP
  have hsub :=
    (le_abs_self _).trans (abs_sub_gsmObjective_le (J := J) (L_J := L_J) hγ hxP (hSP hsS))
  have hmul := mul_le_mul_of_nonneg_left hxs (NNReal.coe_nonneg L_J)
  linarith [Finset.le_sup' (fun t ↦ J t γ) hsS]

end MetricProperties

section TensorGrid

/-- Exponential sample count of a `d`-dimensional constant tensor-product grid:
`(Fintype.piFinset (fun _ : Fin d ↦ G)).card = G.card ^ d`. -/
theorem card_piFinset_const {α : Type*} (d : ℕ) (G : Finset α) :
    (Fintype.piFinset (fun _ : Fin d ↦ G)).card = G.card ^ d := by simp

/-- Euclidean `d`-dimensional tensor-product sample grid in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanGridSamples (d : ℕ) (G : Finset ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset (fun _ : Fin d ↦ G)).map (WithLp.equiv 2 (Fin d → ℝ)).symm.toEmbedding
/-- Defining formula for `euclideanGridSamples`. -/
theorem euclideanGridSamples_def (d : ℕ) (G : Finset ℝ) :
    euclideanGridSamples d G =
      (Fintype.piFinset (fun _ : Fin d ↦ G)).map (WithLp.equiv 2 (Fin d → ℝ)).symm.toEmbedding :=
  rfl
@[simp, grind =] theorem card_euclideanGridSamples (d : ℕ) (G : Finset ℝ) :
    (euclideanGridSamples d G).card = G.card ^ d := by simp [euclideanGridSamples]
/-- If `(G : Set ℝ) ⊆ I`, `euclideanGridSamples d G` belongs to `configSpaceN` of
`{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I}` with cardinality `G.card ^ d`. -/
theorem euclideanGridSamples_mem_configSpaceN {d : ℕ} {G : Finset ℝ} {I : Set ℝ}
    (hGI : (G : Set ℝ) ⊆ I) :
    euclideanGridSamples d G ∈
      configSpaceN {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ I} (G.card ^ d) := by
  classical
  refine ⟨fun x hx i ↦ ?_, card_euclideanGridSamples d G⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
  exact hGI (Fintype.mem_piFinset.mp hy i)

end TensorGrid
end DiscreteGsm

/-! ### Non-Vacuity, Sharpness, and Suboptimality Witnesses -/

section Witnesses

/-- Distance from `p` to `γ`, capped by `C` on `∅` so that configuration antitonicity holds across
all `γ₁ ⊆ γ₂` including `γ₁ = ∅` whenever `C` bounds `diam P`. -/
noncomputable def cappedConfigDist {α : Type*} [PseudoMetricSpace α] (C : ℝ) (p : α)
    (γ : Finset α) : ℝ :=
  if h : γ.Nonempty then γ.inf' h (fun q ↦ dist p q) else C
/-- Defining formula for `cappedConfigDist`. -/
theorem cappedConfigDist_def {α : Type*} [PseudoMetricSpace α] (C : ℝ) (p : α) (γ : Finset α) :
    cappedConfigDist C p γ = if h : γ.Nonempty then γ.inf' h (fun q ↦ dist p q) else C := rfl
@[simp, grind =] theorem cappedConfigDist_empty {α : Type*} [PseudoMetricSpace α] (C : ℝ) (p : α) :
    cappedConfigDist C p ∅ = C := by simp [cappedConfigDist]
/-- Evaluation of `cappedConfigDist` on a nonempty configuration `γ`. -/
theorem cappedConfigDist_of_nonempty {α : Type*} [PseudoMetricSpace α] (C : ℝ) (p : α)
    {γ : Finset α} (h : γ.Nonempty) :
    cappedConfigDist C p γ = γ.inf' h (fun q ↦ dist p q) := by simp [cappedConfigDist, h]

private lemma inf'_dist_sub_le {α : Type*} [PseudoMetricSpace α] {γ : Finset α} (h : γ.Nonempty)
    (x y : α) : γ.inf' h (fun q ↦ dist x q) - γ.inf' h (fun q ↦ dist y q) ≤ dist x y := by
  have hle : γ.inf' h (fun q ↦ dist x q) - dist x y ≤ γ.inf' h (fun q ↦ dist y q) :=
    Finset.le_inf' h _ fun q hq ↦ by
      linarith [Finset.inf'_le (fun r ↦ dist x r) hq, dist_triangle x y q]
  linarith

/-- On any pseudometric domain `P` of diameter at most `C ≥ 0`, `cappedConfigDist C` is a
`1`-Lipschitz `IsGsmObjective` on `P`. -/
theorem isGsmObjective_cappedConfigDist {α : Type*} [PseudoMetricSpace α] {P : Set α} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ C) :
    IsGsmObjective P (cappedConfigDist C) 1 where
  nonneg _ _ _ _ := by
    rw [cappedConfigDist_def]; split_ifs with h
    · exact Finset.le_inf' h _ fun _ _ ↦ dist_nonneg
    · exact hC0
  lipschitzOn γ _ := by
    refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, cappedConfigDist_def]
    split_ifs with h
    · exact abs_sub_le_iff.mpr ⟨inf'_dist_sub_le h x y, dist_comm y x ▸ inf'_dist_sub_le h y x⟩
    · simp
  vanish_mem γ _ p hp := by
    have hne : γ.Nonempty := ⟨p, hp⟩
    rw [cappedConfigDist_of_nonempty C p hne]
    exact le_antisymm ((Finset.inf'_le (fun q ↦ dist p q) hp).trans_eq (dist_self p))
      (Finset.le_inf' hne _ fun _ _ ↦ dist_nonneg)
  antitone_config p hp γ₁ γ₂ hγ₂ hsub := by
    by_cases h₁ : γ₁.Nonempty
    · rw [cappedConfigDist_of_nonempty C p h₁, cappedConfigDist_of_nonempty C p (h₁.mono hsub)]
      exact Finset.le_inf' h₁ _ fun q hq ↦ Finset.inf'_le (fun r ↦ dist p r) (hsub hq)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h₁, cappedConfigDist_empty]
      by_cases h₂ : γ₂.Nonempty
      · obtain ⟨q, hq⟩ := h₂; rw [cappedConfigDist_of_nonempty C p ⟨q, hq⟩]
        exact (Finset.inf'_le (fun r ↦ dist p r) hq).trans (hC p hp q (hγ₂ hq))
      · rw [Finset.not_nonempty_iff_eq_empty.mp h₂, cappedConfigDist_empty]

/-- The compact unit square `[0, 1]^2` inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
/-- Defining formula for `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl
/-- The origin `0` belongs to `unitSquare`. -/
theorem zero_mem_unitSquare : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare := fun _ ↦ by simp
/-- `unitSquare` is nonempty. -/
theorem unitSquare_nonempty : unitSquare.Nonempty := ⟨0, zero_mem_unitSquare⟩

/-- `unitSquare` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  have heq : unitSquare = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; exact ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin 2) ℝ x, fun i _ ↦ hx i, by simp⟩,
      fun ⟨y, hy, hx⟩ i ↦ hx ▸ hy i (Set.mem_univ i)⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- Every pair of points in `unitSquare` has Euclidean distance at most `2`. -/
theorem dist_le_two_of_mem_unitSquare {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) : dist x y ≤ 2 := by
  rw [dist_eq_norm]
  have hcoord : ∀ i : Fin 2, ‖(x - y) i‖ ^ 2 ≤ 1 := fun i ↦ by
    have habs : |x i - y i| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
    simpa [Real.norm_eq_abs, sq_le_one_iff_abs_le_one] using habs
  have hsq : ‖x - y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith [hcoord 0, hcoord 1]
  nlinarith [norm_nonneg (x - y)]

private noncomputable def unitDiag (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ t)
private lemma unitDiag_mem_unitSquare {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    unitDiag t ∈ unitSquare := fun _ ↦ ⟨h0, h1⟩
private lemma unitDiag_one_ne_zero : unitDiag 1 ≠ 0 := fun h0 ↦ by
  have hc : (unitDiag 1) 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num [unitDiag] at hc

/-- Positive `[Nontrivial]` witness: `cappedConfigDist 2` is a `1`-Lipschitz `IsGsmObjective` on
`unitSquare ⊆ EuclideanSpace ℝ (Fin 2)` with strictly positive values outside `{0}`. -/
theorem isGsmObjective_unitSquare_cappedConfigDist :
    IsGsmObjective unitSquare (cappedConfigDist 2) 1 ∧
      ∃ p ∈ unitSquare, 0 < cappedConfigDist 2 p {0} := by
  refine ⟨isGsmObjective_cappedConfigDist (by norm_num)
    (fun _ hx _ hy ↦ dist_le_two_of_mem_unitSquare hx hy),
    unitDiag 1, unitDiag_mem_unitSquare zero_le_one le_rfl, ?_⟩
  rw [cappedConfigDist_of_nonempty 2 (unitDiag 1) (Finset.singleton_nonempty 0),
    Finset.inf'_singleton, dist_zero_right]
  exact norm_pos_iff.mpr unitDiag_one_ne_zero

/-- Sharpness negative witness on `unitSquare ⊆ EuclideanSpace ℝ (Fin 2)`: `cappedConfigDist 0`
(defaulting to `0` on `∅`, like `Metric.infDist · ∅`) fails `IsGsmObjective` for every
`L_J : ℝ≥0` because `antitone_config` is violated between `∅` and `{0}`. -/
theorem not_isGsmObjective_unitSquare_cappedConfigDist_zero (L_J : ℝ≥0) :
    ¬ IsGsmObjective unitSquare (cappedConfigDist 0) L_J := by
  intro hobj
  have hγ : (({0} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      unitSquare := by
    rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr zero_mem_unitSquare
  have hant := hobj.antitone_config (unitDiag 1) (unitDiag_mem_unitSquare zero_le_one le_rfl)
    hγ (Finset.empty_subset {0})
  rw [cappedConfigDist_empty, cappedConfigDist_of_nonempty 0 (unitDiag 1)
    (Finset.singleton_nonempty 0), Finset.inf'_singleton, dist_zero_right] at hant
  linarith [norm_pos_iff.mpr unitDiag_one_ne_zero]

/-- Positive and negative `[Nontrivial]` witnesses for `IsGsmRun` and `IsGsmStepChoice` on
`unitSquare ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isGsmRun_and_not_unitSquare :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (γ : ℕ → Finset (EuclideanSpace ℝ (Fin 2)))
      (p : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsGsmRun unitSquare S (cappedConfigDist 2) (1 / 2) 1 γ p ∧
        ¬ IsGsmStepChoice S (cappedConfigDist 2) (γ 0) 0 ∧
        ¬ IsGsmRun unitSquare S (cappedConfigDist 2) (1 / 2) 1 γ (fun _ ↦ 0) := by
  classical
  refine ⟨{0, unitDiag 1}, fun k ↦ if k = 0 then {0} else {0, unitDiag 1},
    fun _ ↦ unitDiag 1, ?_, fun h0 ↦ h0.notMem_config (by simp), fun hrun ↦ ?_⟩
  · rw [isGsmRun_iff_insert]
    refine ⟨fun x hx ↦ ?_, ⟨0, zero_mem_unitSquare, rfl⟩, fun k hk ↦ ?_⟩
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxe
      · exact zero_mem_unitSquare
      · exact Finset.mem_singleton.mp hxe ▸ unitDiag_mem_unitSquare zero_le_one le_rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      rw [isGsmStepChoice_iff]
      refine ⟨(fun _ hm ↦ by cases hm), ⟨⟨by simp, by simp [unitDiag_one_ne_zero]⟩, fun q hq ↦ ?_⟩,
        by simp [Finset.pair_comm]⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq.1) with rfl | hqe
      · exact False.elim (hq.2 (by simp))
      · rw [Finset.mem_singleton.mp hqe]
  · obtain ⟨_, _, h0, _⟩ := hrun.2.2 0 Nat.zero_lt_one; exact h0.notMem_config (by simp)

/-- Explicit `[Nontrivial]` suboptimality witness on `unitSquare ⊆ EuclideanSpace ℝ (Fin 2)`:
there exist a nonnegative loss `ℒ`, an infinite strong greedy sequence `γ` on `unitSquare`, and a
global `2`-point COP minimizer `η` such that `γ 2` is not a global `2`-point COP minimizer,
while the constant empty sequence fails `IsStrongGreedySeq`. -/
theorem exists_strongGreedySeq_not_isGlobalCopMinimizer_two :
    ∃ (ℒ : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ)
      (γ : ℕ → Finset (EuclideanSpace ℝ (Fin 2)))
      (η : Finset (EuclideanSpace ℝ (Fin 2))),
      (∀ ξ, 0 ≤ ℒ ξ) ∧ IsStrongGreedySeq unitSquare ℒ γ ∧
        ¬ IsStrongGreedySeq unitSquare ℒ (fun _ ↦ ∅) ∧
        IsGlobalCopMinimizer unitSquare 2 ℒ η ∧ ¬ IsGlobalCopMinimizer unitSquare 2 ℒ (γ 2) := by
  classical
  have hdiag_inj : Function.Injective unitDiag := fun _ _ h ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  let seqPt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ unitDiag ((k : ℝ) / ((k : ℝ) + 1))
  have hseq_mem : ∀ k : ℕ, seqPt k ∈ unitSquare := fun k ↦
    unitDiag_mem_unitSquare (by positivity)
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  have hseq_inj : Function.Injective seqPt := fun i j hij ↦ by
    have hi0 : ((i : ℝ) + 1) ≠ 0 := by positivity
    have hj0 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have := (div_eq_div_iff hi0 hj0).mp (hdiag_inj hij)
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let a := seqPt 1; let b := seqPt 2; let c := seqPt 0
  have hab : a ≠ b := fun h ↦ by have := hseq_inj h; omega
  have hac : a ≠ c := fun h ↦ by have := hseq_inj h; omega
  have hbc : b ≠ c := fun h ↦ by have := hseq_inj h; omega
  have hbc_ne_ab : ({a, b} : Finset _) ≠ {b, c} := fun h ↦ by
    rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self a {b}) with hab' | hac'
    · exact hab hab'
    · exact hac (Finset.mem_singleton.mp hac')
  let ℒ : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun ξ ↦ if ξ = {b, c} then 0 else if ξ = {a, b} then 1 else 2
  let γ : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ (Finset.range j).image (fun m ↦ seqPt (m + 1))
  have hγ_succ : ∀ j : ℕ, γ (j + 1) = insert (seqPt (j + 1)) (γ j) := fun j ↦ by
    simp [γ, Finset.range_add_one]
  have hnotMem : ∀ j : ℕ, seqPt (j + 1) ∉ γ j := fun j hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
    have := hseq_inj heq; have := Finset.mem_range.mp hm; omega
  have hcard : ∀ j : ℕ, (γ j).card = j := fun j ↦ by
    induction j with
    | zero => simp [γ]
    | succ j ih => rw [hγ_succ j, Finset.card_insert_of_notMem (hnotMem j), ih]
  have hγ1 : γ 1 = {a} := by simp [γ, a]
  have hγ2 : γ 2 = {a, b} := by rw [hγ_succ 1, hγ1, Finset.pair_comm]
  have hbc_cfg : ({b, c} : Finset _) ∈ configSpaceN unitSquare 2 := by
    refine ⟨fun x hx ↦ ?_, Finset.card_pair hbc⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxc
    · exact hseq_mem 2
    · exact Finset.mem_singleton.mp hxc ▸ hseq_mem 0
  refine ⟨ℒ, γ, {b, c}, fun ξ ↦ by dsimp only [ℒ]; split_ifs <;> norm_num, ?_,
    fun h ↦ by obtain ⟨p₁, _, hp₁⟩ := h.1; exact Finset.singleton_ne_empty p₁ hp₁.symm,
    ⟨hbc_cfg, fun ξ _ ↦ by simp only [ℒ, ↓reduceIte]; split_ifs <;> norm_num⟩, ?_⟩
  · rw [isStrongGreedySeq_iff_insert]
    refine ⟨⟨a, hseq_mem 1, hγ1⟩, fun j hj ↦ ⟨seqPt (j + 1), ?_, hγ_succ j⟩⟩
    rw [isStrongGreedyUpdate_iff_insert]
    refine ⟨⟨hseq_mem (j + 1), hnotMem j⟩, fun q hq ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [hγ1] at hq ⊢
      have hba : insert b {a} = {a, b} := Finset.pair_comm b a
      have hLb : ℒ (insert (seqPt 2) {a}) = 1 := by
        change ℒ (insert b {a}) = 1; rw [hba]; simp [ℒ, hbc_ne_ab]
      rw [hLb]
      have hq_bc : insert q {a} ≠ {b, c} := fun h ↦ by
        rcases Finset.mem_insert.mp
          (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) with hab' | hac'
        · exact hab hab'
        · exact hac (Finset.mem_singleton.mp hac')
      by_cases hqb : q = b
      · rw [hqb, hba]; simp [ℒ, hbc_ne_ab]
      · have hq_ab : insert q {a} ≠ {a, b} := fun h ↦ by
          rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self q {a}) with hqa | hqb'
          · exact hq.2 (by simp [hqa])
          · exact hqb (Finset.mem_singleton.mp hqb')
        simp [ℒ, hq_bc, hq_ab]
    · have h3 : ∀ r, r ∉ γ j → 3 ≤ (insert r (γ j)).card := fun r hr ↦ by
        rw [Finset.card_insert_of_notMem hr, hcard j]; omega
      have hne : ∀ r, r ∉ γ j → insert r (γ j) ≠ {b, c} ∧ insert r (γ j) ≠ {a, b} := fun r hr ↦
        ⟨fun h ↦ by have := h ▸ h3 r hr; have := Finset.card_le_two (a := b) (b := c); omega,
         fun h ↦ by have := h ▸ h3 r hr; have := Finset.card_le_two (a := a) (b := b); omega⟩
      obtain ⟨h1, h2⟩ := hne (seqPt (j + 1)) (hnotMem j)
      obtain ⟨h3', h4'⟩ := hne q hq.2
      simp [ℒ, h1, h2, h3', h4']
  · intro hmin; have hle := hmin.2 {b, c} hbc_cfg
    rw [hγ2] at hle; simp [ℒ, hbc_ne_ab] at hle; linarith

end Witnesses

end Optimization
