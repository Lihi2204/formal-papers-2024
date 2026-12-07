module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.MeasureTheory.Measure.Atom

import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Nonconformity Measures, Exchangeable Scores, and Rank Pivot Uniformity

Formalization of the nonconformity score framework, leave-one-out exchangeability, rank pivot
uniformity, and Dempster–Hill identity nonconformity measure in Section 2 of
`manuscript_mfgf_risk.tex`.

## Main declarations

- `IsSymmetricNonconformity`, `isSymmetricNonconformity_def`, `isSymmetricNonconformity_iff`:
  permutation invariance of a nonconformity measure `Ψ : (Fin n → 𝒴) → 𝒴 → ℝ` in its first `n`
  coordinates.
- `leaveOneOutScore`, `leaveOneOutScore_def`, `leaveOneOutScore_apply`,
  `measurable_leaveOneOutScore`, `leaveOneOutScore_comp_perm`: leave-one-out scores
  `t_i(Y_i) := Ψ(Y_{-i}^{n+1}, Y_i)` and permutation equivariance.
- `isExchangeable_leaveOneOutScore`, `isExchangeable_leaveOneOutScore_pi`: exchangeability of
  leave-one-out scores for exchangeable and i.i.d. samples.
- `mfgfRank`, `mfgfRank_def`, `mfgfRank_comp_perm`, `bijOn_mfgfRank_Icc_of_injective`: ascending
  rank in `{1, ..., n + 1}`, permutation equivariance, and bijectivity when scores are pairwise
  distinct.
- `measureReal_mfgfRank_eq_of_isExchangeable`, `measureReal_mfgfRank_leaveOneOutScore_pi`: discrete
  uniform distribution of the rank pivot on `{1, ..., n + 1}`.
- `dhNonconformity`, `ae_injective_dhNonconformity_pi`, `measureReal_mfgfRank_dhNonconformity_pi`:
  Dempster–Hill identity nonconformity measure `t_i(Y_i) = Y_i`, almost-sure tie-freeness for
  atomless laws (`[NullSingletonClass P]`), and uniform rank distribution.

## Source correspondence

- `manuscript_mfgf_risk.tex` (`arXiv:2405.10458v1`):
  - Section 2 (Eq. (1), `manuscript_mfgf_risk.tex:121-123`): `IsSymmetricNonconformity`,
    `leaveOneOutScore`, `isExchangeable_leaveOneOutScore`, `mfgfRank`,
    `measureReal_mfgfRank_eq_of_isExchangeable`, `measureReal_mfgfRank_leaveOneOutScore_pi`.
  - Section 3.1 (Dempster–Hill setup, `manuscript_mfgf_risk.tex:193`): `dhNonconformity`,
    `ae_injective_dhNonconformity_pi`, `measureReal_mfgfRank_dhNonconformity_pi`.
-/

public section

namespace Papers.arxiv_2405_10458

open ProbabilityTheory MeasureTheory Set Finset

section NonconformityAndLeaveOneOut

/-- A nonconformity measure `Ψ : (Fin n → 𝒴) → 𝒴 → ℝ` is symmetric if it is invariant under
permutations of its first `n` coordinates. -/
@[expose] def IsSymmetricNonconformity {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → 𝒴) (y : 𝒴), Ψ (u ∘ σ) y = Ψ u y

/-- Definitional unfolding of `IsSymmetricNonconformity`. -/
lemma isSymmetricNonconformity_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) :
    IsSymmetricNonconformity Ψ =
      (∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → 𝒴) (y : 𝒴), Ψ (u ∘ σ) y = Ψ u y) := rfl

/-- Characterization of `IsSymmetricNonconformity`. -/
@[simp, grind =]
lemma isSymmetricNonconformity_iff {n : ℕ} {𝒴 : Type*} {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} :
    IsSymmetricNonconformity Ψ ↔
      ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → 𝒴) (y : 𝒴), Ψ (u ∘ σ) y = Ψ u y := Iff.rfl

/-- Leave-one-out nonconformity score `t_i(z_i) := Ψ(z_{-i}^{n+1}, z_i)` induced by `Ψ` on a
tuple `z : Fin (n + 1) → 𝒴`. -/
@[expose] def leaveOneOutScore {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) : ℝ :=
  Ψ (Fin.removeNth i z) (z i)

/-- Definitional unfolding of `leaveOneOutScore`. -/
lemma leaveOneOutScore_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒴) :
    leaveOneOutScore Ψ z = fun i ↦ Ψ (Fin.removeNth i z) (z i) := rfl

/-- Pointwise evaluation of `leaveOneOutScore`. -/
@[simp, grind =]
lemma leaveOneOutScore_apply {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    leaveOneOutScore Ψ z i = Ψ (Fin.removeNth i z) (z i) := rfl

private lemma measurable_removeNth {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴] (i : Fin (n + 1)) :
    Measurable (Fin.removeNth i : (Fin (n + 1) → 𝒴) → (Fin n → 𝒴)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)

/-- Joint measurability of `Ψ` implies measurability of `leaveOneOutScore Ψ`. -/
theorem measurable_leaveOneOutScore {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ : Measurable (Function.uncurry Ψ)) :
    Measurable (leaveOneOutScore Ψ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hpair : Measurable (fun z : Fin (n + 1) → 𝒴 ↦ (Fin.removeNth i z, z i)) :=
    (measurable_removeNth i).prodMk (measurable_pi_apply i)
  exact hΨ.comp hpair

private lemma exists_perm_removeNth_comp_perm {n : ℕ} {𝒴 : Type*}
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ z : Fin (n + 1) → 𝒴,
      Fin.removeNth i (z ∘ σ) = (Fin.removeNth (σ i) z) ∘ τ := by
  classical
  let A : Set (Fin (n + 1)) := {j | j ≠ i}
  let B : Set (Fin (n + 1)) := {k | k ≠ σ i}
  have heqA : ∀ j : Fin n, i.succAbove j ∈ A := fun j ↦ Fin.succAbove_ne i j
  have heqB : ∀ k : Fin n, (σ i).succAbove k ∈ B := fun k ↦ Fin.succAbove_ne (σ i) k
  let eA : Fin n ≃ A := Equiv.ofBijective (fun j ↦ ⟨i.succAbove j, heqA j⟩)
    ⟨fun j₁ j₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨a, ha⟩ ↦ by
       have hai : a ≠ i := ha
       obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hai
       exact ⟨j, Subtype.ext hj⟩⟩
  let eB : Fin n ≃ B := Equiv.ofBijective (fun k ↦ ⟨(σ i).succAbove k, heqB k⟩)
    ⟨fun k₁ k₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨b, hb⟩ ↦ by
       have hbi : b ≠ σ i := hb
       obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hbi
       exact ⟨k, Subtype.ext hk⟩⟩
  let eAB : A ≃ B :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨σ a, fun h ↦ ha (σ.injective h)⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨σ.symm b, fun h ↦ hb (by simp [← h])⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (σ.symm_apply_apply a)
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (σ.apply_symm_apply b) }
  let τ : Equiv.Perm (Fin n) := (eA.trans eAB).trans eB.symm
  refine ⟨τ, fun z ↦ funext fun j ↦ ?_⟩
  have hval : (σ i).succAbove (τ j) = σ (i.succAbove j) := by
    have h1 : eB (τ j) = eAB (eA j) := eB.apply_symm_apply _
    exact congrArg Subtype.val h1
  simp only [Fin.removeNth_apply, Function.comp_apply, hval]

/-- Permutation equivariance of leave-one-out scores for any symmetric nonconformity measure. -/
theorem leaveOneOutScore_comp_perm {n : ℕ} {𝒴 : Type*} {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    (hΨ : IsSymmetricNonconformity Ψ) (σ : Equiv.Perm (Fin (n + 1)))
    (z : Fin (n + 1) → 𝒴) :
    leaveOneOutScore Ψ (z ∘ σ) = (leaveOneOutScore Ψ z) ∘ σ := by
  ext i
  obtain ⟨τ, hτ⟩ := exists_perm_removeNth_comp_perm σ i
  simp only [leaveOneOutScore_apply, Function.comp_apply]
  rw [hτ z]
  exact hΨ τ (Fin.removeNth (σ i) z) (z (σ i))

/-- Leave-one-out scores of an exchangeable random vector under a symmetric measurable nonconformity
measure remain exchangeable. -/
theorem isExchangeable_leaveOneOutScore {n : ℕ} {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {Y : Ω → Fin (n + 1) → 𝒴} {μ : Measure Ω}
    (hY : IsExchangeable Y μ) (hY_meas : AEMeasurable Y μ)
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ_sym : IsSymmetricNonconformity Ψ)
    (hΨ_meas : Measurable (Function.uncurry Ψ)) :
    IsExchangeable (fun ω ↦ leaveOneOutScore Ψ (Y ω)) μ := by
  intro σ
  have hScore_meas : Measurable (leaveOneOutScore Ψ) :=
    measurable_leaveOneOutScore hΨ_meas
  have h_eq : (fun ω j ↦ leaveOneOutScore Ψ (Y ω) (σ j)) =
      leaveOneOutScore Ψ ∘ (fun ω j ↦ Y ω (σ j)) := by
    ext ω j
    exact (congrFun (leaveOneOutScore_comp_perm hΨ_sym σ (Y ω)) j).symm
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable hScore_meas.aemeasurable
    (aemeasurable_comp_perm hY_meas σ), hY σ,
    AEMeasurable.map_map_of_aemeasurable hScore_meas.aemeasurable hY_meas]
  rfl

/-- Leave-one-out scores of i.i.d. observations `Measure.pi (fun _ : Fin (n + 1) ↦ P)` under a
symmetric measurable nonconformity measure are exchangeable. -/
theorem isExchangeable_leaveOneOutScore_pi {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) [IsProbabilityMeasure P] {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    (hΨ_sym : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ)) :
    IsExchangeable (leaveOneOutScore Ψ : (Fin (n + 1) → 𝒴) → Fin (n + 1) → ℝ)
      (Measure.pi fun _ : Fin (n + 1) ↦ P) := by
  have hY : IsExchangeable (id : (Fin (n + 1) → 𝒴) → Fin (n + 1) → 𝒴)
      (Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    IsExchangeable.of_iIndepFun_of_identDistrib
      (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ P) fun _ ↦ aemeasurable_id)
      (fun i j ↦
        ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, by
          change Measure.map (Function.eval i) (Measure.pi fun _ ↦ P) =
            Measure.map (Function.eval j) (Measure.pi fun _ ↦ P)
          rw [(measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).map_eq,
            (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) j).map_eq]⟩)
  exact isExchangeable_leaveOneOutScore hY aemeasurable_id hΨ_sym hΨ_meas

end NonconformityAndLeaveOneOut

section RankPivot

/-- One-based ascending rank of coordinate `i` in `s : Fin (n + 1) → ℝ`:
`1 + #{j | s j < s i}`, taking values in `{1, ..., n + 1}`. -/
@[expose] noncomputable def mfgfRank {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℕ :=
  1 + (Finset.univ.filter fun j : Fin (n + 1) ↦ s j < s i).card

/-- Definitional unfolding of `mfgfRank`. -/
lemma mfgfRank_def {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    mfgfRank s i = 1 + (Finset.univ.filter fun j : Fin (n + 1) ↦ s j < s i).card := rfl

/-- `mfgfRank s i` is always at least `1`. -/
lemma one_le_mfgfRank {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : 1 ≤ mfgfRank s i := by
  simp [mfgfRank_def]

/-- `mfgfRank s i` is always at most `n + 1`. -/
lemma mfgfRank_le {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : mfgfRank s i ≤ n + 1 := by
  rw [mfgfRank_def]
  have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ s j < s i) ⊆ Finset.univ.erase i := by
    intro j hj
    have hlt : s j < s i := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨fun hji ↦ (lt_irrefl _ (hji ▸ hlt)), Finset.mem_univ j⟩
  have hcard : (Finset.univ.filter fun j : Fin (n + 1) ↦ s j < s i).card ≤ n := by
    calc (Finset.univ.filter fun j : Fin (n + 1) ↦ s j < s i).card
        ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = n := by simp
  omega

/-- Every rank `mfgfRank s i` lies in `Finset.Icc 1 (n + 1)`. -/
lemma mfgfRank_mem_Icc {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    mfgfRank s i ∈ Finset.Icc 1 (n + 1) :=
  Finset.mem_Icc.mpr ⟨one_le_mfgfRank s i, mfgfRank_le s i⟩

/-- Permutation equivariance of `mfgfRank`: `mfgfRank (s ∘ σ) i = mfgfRank s (σ i)`. -/
@[simp, grind =]
lemma mfgfRank_comp_perm {n : ℕ} (s : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    mfgfRank (s ∘ σ) i = mfgfRank s (σ i) := by
  rw [mfgfRank_def, mfgfRank_def]
  congr 1
  exact Finset.card_equiv σ (fun j ↦ by simp [Function.comp_apply])

/-- Strict monotonicity of `mfgfRank s` in `s i`: `s i < s j` implies
`mfgfRank s i < mfgfRank s j`. -/
lemma mfgfRank_lt_mfgfRank_of_lt {n : ℕ} {s : Fin (n + 1) → ℝ} {i j : Fin (n + 1)}
    (hs : s i < s j) : mfgfRank s i < mfgfRank s j := by
  rw [mfgfRank_def, mfgfRank_def]
  have hsub : (Finset.univ.filter fun k ↦ s k < s i) ⊆
      (Finset.univ.filter fun k ↦ s k < s j) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hs⟩
  have hne : (Finset.univ.filter fun k ↦ s k < s i) ≠
      (Finset.univ.filter fun k ↦ s k < s j) := by
    intro heq
    have hi_mem : i ∈ Finset.univ.filter (fun k ↦ s k < s j) := by simp [hs]
    rw [← heq] at hi_mem
    exact lt_irrefl (s i) (Finset.mem_filter.mp hi_mem).2
  exact Nat.add_lt_add_left (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)) 1

/-- When all entries of `s : Fin (n + 1) → ℝ` are distinct, `mfgfRank s` is a bijection from
`Set.univ` onto `Set.Icc 1 (n + 1)`. -/
theorem bijOn_mfgfRank_Icc_of_injective {n : ℕ} {s : Fin (n + 1) → ℝ}
    (hs : Function.Injective s) :
    Set.BijOn (mfgfRank s) Set.univ (Set.Icc 1 (n + 1)) := by
  have hinj : Function.Injective (mfgfRank s) := by
    intro i j hij
    rcases lt_trichotomy (s i) (s j) with hlt | heq | hgt
    · exact False.elim ((mfgfRank_lt_mfgfRank_of_lt hlt).ne hij)
    · exact hs heq
    · exact False.elim ((mfgfRank_lt_mfgfRank_of_lt hgt).ne hij.symm)
  have hmaps : Set.MapsTo (mfgfRank s) Set.univ (Set.Icc 1 (n + 1)) := fun i _ ↦ by
    simpa only [Finset.coe_Icc] using Finset.mem_coe.mpr (mfgfRank_mem_Icc s i)
  have hfin : (Finset.univ : Finset (Fin (n + 1))).image (mfgfRank s) = Finset.Icc 1 (n + 1) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact mfgfRank_mem_Icc s i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc]
      omega
  refine ⟨hmaps, hinj.injOn, fun v hv ↦ ?_⟩
  have hv' : v ∈ (Finset.univ : Finset (Fin (n + 1))).image (mfgfRank s) := by
    rw [hfin]
    exact Finset.mem_Icc.mpr hv
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv'
  exact ⟨i, Set.mem_univ i, hi⟩

/-- Measurability of `s ↦ mfgfRank s i` on `Fin (n + 1) → ℝ`. -/
theorem measurable_mfgfRank {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun s : Fin (n + 1) → ℝ ↦ mfgfRank s i) := by
  classical
  have h_eq : (fun s : Fin (n + 1) → ℝ ↦ mfgfRank s i) =
      fun s ↦ 1 + ∑ j : Fin (n + 1), if s j < s i then (1 : ℕ) else 0 := by
    ext s
    rw [mfgfRank_def, Finset.card_filter]
  rw [h_eq]
  refine Measurable.const_add (Finset.measurable_sum _ fun j _ ↦ ?_) 1
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- **Rank pivot uniformity.** For any exchangeable, a.e.-measurable real score vector
`S : Ω → Fin (n + 1) → ℝ` on a probability space `(Ω, μ)` with a.s. distinct entries, the rank
`mfgfRank (S ω) i` of every coordinate `i` follows the discrete uniform distribution on
`{1, ..., n + 1}`. -/
theorem measureReal_mfgfRank_eq_of_isExchangeable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Fin (n + 1) → ℝ}
    (hS : IsExchangeable S μ) (hS_meas : AEMeasurable S μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (S ω)) (i : Fin (n + 1))
    {v : ℕ} (hv : v ∈ Finset.Icc 1 (n + 1)) :
    μ.real {ω : Ω | mfgfRank (S ω) i = v} = 1 / ((n : ℝ) + 1) := by
  have hmeas_evt : ∀ j : Fin (n + 1), MeasurableSet {s : Fin (n + 1) → ℝ | mfgfRank s j = v} :=
    fun j ↦ (measurable_mfgfRank j) (MeasurableSet.singleton v)
  have heq_coord : ∀ j : Fin (n + 1),
      μ.real {ω : Ω | mfgfRank (S ω) j = v} = μ.real {ω : Ω | mfgfRank (S ω) i = v} := by
    intro j
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i j
    have hperm := hS.measureReal_preimage_comp_perm hS_meas σ (hmeas_evt j)
    have hset : {ω : Ω | (fun k ↦ S ω (σ k)) ∈ {s : Fin (n + 1) → ℝ | mfgfRank s j = v}} =
        {ω : Ω | mfgfRank (S ω) i = v} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      change mfgfRank (S ω ∘ σ) j = v ↔ mfgfRank (S ω) i = v
      rw [mfgfRank_comp_perm, show σ j = i from Equiv.swap_apply_right i j]
    rw [hset] at hperm
    exact hperm.symm
  have hpart :
      Set.Pairwise (↑(Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
        (Function.onFun Disjoint
          (fun j : Fin (n + 1) ↦ {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v})) := by
    intro j₁ _ j₂ _ hne
    change Disjoint {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j₁ = v}
      {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j₂ = v}
    rw [Set.disjoint_left]
    intro ω ⟨hω_inj, h1⟩ ⟨_, h2⟩
    exact hne ((bijOn_mfgfRank_Icc_of_injective hω_inj).injOn (Set.mem_univ j₁)
      (Set.mem_univ j₂) (h1.trans h2.symm))
  have hnull_meas : ∀ j : Fin (n + 1),
      NullMeasurableSet {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v} μ := by
    intro j
    have h_ae : ({ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v} : Set Ω) =ᵐ[μ]
        {ω : Ω | mfgfRank (S ω) j = v} := by
      filter_upwards [hinj] with ω hω
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
    have hm_j : NullMeasurableSet {ω : Ω | mfgfRank (S ω) j = v} μ :=
      ((hmeas_evt j).preimage hS_meas.measurable_mk).nullMeasurableSet.congr <| by
        filter_upwards [hS_meas.ae_eq_mk] with ω hω
        simp [hω]
    exact hm_j.congr h_ae.symm
  have hunion_ae :
      (⋃ j : Fin (n + 1), {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v}) =ᵐ[μ]
        Set.univ := by
    filter_upwards [hinj] with ω hω
    have hv_mem : v ∈ Set.Icc 1 (n + 1) := Finset.mem_Icc.mp hv
    obtain ⟨j, _, hj⟩ := (bijOn_mfgfRank_Icc_of_injective hω).surjOn hv_mem
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨j, hω, hj⟩⟩
  have hsum_meas :
      (∑ j : Fin (n + 1), μ.real {ω : Ω | mfgfRank (S ω) j = v}) = 1 := by
    have h1 : ∀ j : Fin (n + 1),
        μ.real {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v} =
          μ.real {ω : Ω | mfgfRank (S ω) j = v} := fun j ↦ by
      refine measureReal_congr ?_
      filter_upwards [hinj] with ω hω
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
    simp_rw [← h1]
    have h_bi : μ.real (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))),
          {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v}) =
        ∑ j : Fin (n + 1),
          μ.real {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v} := by
      rw [measureReal_biUnion_finset₀ (s := Finset.univ)
        (fun j₁ hj₁ j₂ hj₂ hne ↦ (hpart hj₁ hj₂ hne).aedisjoint)
        (fun j _ ↦ hnull_meas j)]
    rw [← h_bi]
    have hunion_eq :
        (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))),
          {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v}) =
          (⋃ j : Fin (n + 1),
            {ω : Ω | Function.Injective (S ω) ∧ mfgfRank (S ω) j = v}) := by
      simp
    rw [hunion_eq, measureReal_congr hunion_ae, probReal_univ]
  simp_rw [heq_coord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_meas
  have hn_pos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) * μ.real {ω : Ω | mfgfRank (S ω) i = v} = 1 := hsum_meas
  push_cast at hcast
  exact eq_div_of_mul_eq hn_pos (by linarith)

/-- Rank pivot uniformity for leave-one-out scores of i.i.d. observations under
`Measure.pi (fun _ : Fin (n + 1) ↦ P)` when scores are a.s. distinct. -/
theorem measureReal_mfgfRank_leaveOneOutScore_pi {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) [IsProbabilityMeasure P] {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    (hΨ_sym : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hinj : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ P), Function.Injective (leaveOneOutScore Ψ z))
    (i : Fin (n + 1)) {v : ℕ} (hv : v ∈ Finset.Icc 1 (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) ↦ P).real {z | mfgfRank (leaveOneOutScore Ψ z) i = v} =
      1 / ((n : ℝ) + 1) :=
  measureReal_mfgfRank_eq_of_isExchangeable
    (isExchangeable_leaveOneOutScore_pi P hΨ_sym hΨ_meas)
    (measurable_leaveOneOutScore hΨ_meas).aemeasurable hinj i hv

end RankPivot

section DempsterHill

/-- The Dempster–Hill identity nonconformity measure `Ψ(u, y) := y`. -/
@[expose] def dhNonconformity (n : ℕ) (_ : Fin n → ℝ) (y : ℝ) : ℝ := y

/-- Definitional unfolding of `dhNonconformity`. -/
lemma dhNonconformity_def (n : ℕ) (u : Fin n → ℝ) (y : ℝ) : dhNonconformity n u y = y := rfl

/-- Evaluation of `dhNonconformity`. -/
@[simp, grind =]
lemma dhNonconformity_apply (n : ℕ) (u : Fin n → ℝ) (y : ℝ) : dhNonconformity n u y = y := rfl

/-- The Dempster–Hill nonconformity measure is symmetric in its first `n` arguments. -/
theorem isSymmetricNonconformity_dhNonconformity (n : ℕ) :
    IsSymmetricNonconformity (dhNonconformity n) := by
  intro _ _ _; rfl

/-- The Dempster–Hill nonconformity measure is jointly measurable. -/
theorem measurable_uncurry_dhNonconformity (n : ℕ) :
    Measurable (Function.uncurry (dhNonconformity n)) :=
  measurable_snd

/-- For the Dempster–Hill identity nonconformity measure, `leaveOneOutScore (dhNonconformity n) z`
equals `z`. -/
@[simp, grind =]
theorem leaveOneOutScore_dhNonconformity {n : ℕ} (z : Fin (n + 1) → ℝ) :
    leaveOneOutScore (dhNonconformity n) z = z := by
  ext i; simp

private lemma measure_pi_coord_eq_zero_of_nullSingleton {m : ℕ} (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] {i j : Fin m} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin m ↦ P) {z : Fin m → ℝ | z i = z j} = 0 := by
  let ρ := Measure.pi fun _ : Fin m ↦ P
  have hmap_pair : ρ.map (fun z : Fin m → ℝ ↦ (z i, z j)) = P.prod P := by
    have hind : iIndepFun (fun k (z : Fin m → ℝ) ↦ z k) ρ :=
      iIndepFun_pi (μ := fun _ : Fin m ↦ P) fun _ ↦ aemeasurable_id
    have hij_fun : IndepFun (fun z : Fin m → ℝ ↦ z i)
        (fun z : Fin m → ℝ ↦ z j) ρ := hind.indepFun hij
    rw [hij_fun.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq,
      (measurePreserving_eval (fun _ : Fin m ↦ P) j).map_eq]
  have hm_pair : Measurable (fun z : Fin m → ℝ ↦ (z i, z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hdiag : MeasurableSet ({p : ℝ × ℝ | p.1 = p.2}) :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {z : Fin m → ℝ | z i = z j} =
      (fun z : Fin m → ℝ ↦ (z i, z j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply hm_pair hdiag, hmap_pair, Measure.prod_apply hdiag]
  have hnull : ∀ x : ℝ, P (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
    have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
      ext y; simp [eq_comm]
    rw [heq, measure_singleton]
  simp_rw [hnull]
  exact lintegral_zero

/-- Under an atomless real probability law `[NullSingletonClass P]`, an i.i.d. sample
`z : Fin m → ℝ` is almost surely injective (no ties). -/
theorem ae_injective_pi {m : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin m ↦ P), Function.Injective z := by
  have hpair : ∀ p : Fin m × Fin m,
      ∀ᵐ z ∂(Measure.pi fun _ : Fin m ↦ P), p.1 ≠ p.2 → z p.1 ≠ z p.2 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hij)
    · rw [ae_iff]
      have hset : {z : Fin m → ℝ | ¬ (i ≠ j → z i ≠ z j)} =
          {z : Fin m → ℝ | z i = z j} := by
        ext z; simp [hij]
      rw [hset]
      exact measure_pi_coord_eq_zero_of_nullSingleton P hij
  rw [← ae_all_iff] at hpair
  filter_upwards [hpair] with z hz i j heq
  by_contra hij
  exact hz (i, j) hij heq

/-- Under an atomless real probability law `[NullSingletonClass P]`, an i.i.d. sample
`z : Fin (n + 1) → ℝ` is almost surely injective (no ties). -/
theorem ae_injective_dhNonconformity_pi {n : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ P),
      Function.Injective (leaveOneOutScore (dhNonconformity n) z) := by
  simp_rw [leaveOneOutScore_dhNonconformity]
  exact ae_injective_pi P

/-- Discrete uniform rank distribution in the Dempster–Hill setup under any atomless real
probability measure `P` (`[NullSingletonClass P]`). -/
theorem measureReal_mfgfRank_dhNonconformity_pi {n : ℕ} (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (i : Fin (n + 1))
    {v : ℕ} (hv : v ∈ Finset.Icc 1 (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) ↦ P).real
        {z | mfgfRank (leaveOneOutScore (dhNonconformity n) z) i = v} =
      1 / ((n : ℝ) + 1) :=
  measureReal_mfgfRank_leaveOneOutScore_pi P (isSymmetricNonconformity_dhNonconformity n)
    (measurable_uncurry_dhNonconformity n) (ae_injective_dhNonconformity_pi P) i hv

end DempsterHill

end Papers.arxiv_2405_10458
