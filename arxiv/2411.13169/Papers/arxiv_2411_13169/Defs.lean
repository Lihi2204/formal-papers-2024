module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Li Shen, Zerui Tao, Yan Sun,
   Guodong Zheng, Dacheng Tao, "A Unified Analysis for Finite Weight Averaging",
   arXiv:2411.13169 (v1), https://arxiv.org/abs/2411.13169. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import PaperLib.Probability.EmpiricalProcess.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem Setup, Uniform Stability, FWA Updates, and Gradient Expansiveness

Shared definitions, update identities, gradient expansiveness properties, and the
generalization-in-expectation theorem for the formalization of
*A Unified Analysis for Finite Weight Averaging* (`arXiv:2411.13169v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.13169».popRisk`, `Papers.«arxiv-2411.13169».empRisk`,
  `Papers.«arxiv-2411.13169».genError`: population risk, empirical risk, and generalization error
  stated on `ProbabilityTheory.populationRisk` and `ProbabilityTheory.empiricalExpectation`.
* `Papers.«arxiv-2411.13169».DifferInAtMostOne`, `Papers.«arxiv-2411.13169».IsUniformlyStable`,
  `Papers.«arxiv-2411.13169».generalization_in_expectation`: uniform stability and the
  Hardt–Recht–Singer generalization-in-expectation bound proved from product-measure symmetry.
* `Papers.«arxiv-2411.13169».sgdStep`, `Papers.«arxiv-2411.13169».sgdIterate`,
  `Papers.«arxiv-2411.13169».fwaIterate`, `Papers.«arxiv-2411.13169».fwaIterate_succ_eq_sub`:
  SGD and FWA update rules, SGD/SWA specializations, and the cumulative-gradient telescoping
  identity.
* `Papers.«arxiv-2411.13169».norm_grad_le_of_lipschitz`,
  `Papers.«arxiv-2411.13169».norm_sgdStep_sub_le_of_convex_smooth`,
  `Papers.«arxiv-2411.13169».norm_sgdStep_sub_le_of_smooth`: gradient-norm bound under Lipschitz
  continuity, non-expansiveness for convex `β`-smooth functions (`α ≤ 2 / β`), and
  `(1 + α * β)`-expansiveness for smooth non-convex functions.

## Source correspondence

Corresponds to `preliminary.tex` and
`appendix.tex` (`arXiv:2411.13169v1`):
* Population risk, empirical risk, and generalization error (`preliminary.tex:3-10`, Eq. (1)).
* Lipschitz gradient bound (`preliminary.tex:12-15`, Assumption `\label{$L$-Lipschitz}`).
* SGD and FWA update rules and Remark 1 specializations (`preliminary.tex:41-78`,
  `\label{SGD-rules}`, `\label{FWA-rules}`, `\label{rem-1}`, `\label{lemma-FWA-update}`;
  `appendix.tex:2-22`, `\label{pro-FWA-update}`).
* Expansiveness properties (`preliminary.tex:81-85`, Lemma `\label{lemma}`; `appendix.tex:24-49`,
  `\label{pro-lemma}`).
* Uniform stability and generalization in expectation (`preliminary.tex:97-110`,
  Definition `\label{E-stab}` and Theorem `\label{Generalization in Expectation}`).

## Formalization notes

None in `preliminary.tex`. (In `appendix.tex:14`, `\label{pro-FWA-update}`, an intermediate algebra
line omits the leading minus sign on the gradient sum before restoring it in `appendix.tex:20`.)
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace Topology

namespace Papers.arxiv_2411_13169

/-! ### 1. Population Risk, Empirical Risk, and Uniform Stability -/

section RiskAndStability

variable {E Z : Type*}

/-- Population risk `R_𝒟[w] = ∫ z, F w z ∂D` of parameter `w` under data distribution `D`. -/
def popRisk [MeasurableSpace Z] (D : Measure Z) (F : E → Z → ℝ) (w : E) : ℝ :=
  ProbabilityTheory.populationRisk D F w

theorem popRisk_def [MeasurableSpace Z] (D : Measure Z) (F : E → Z → ℝ) (w : E) :
    popRisk D F w = ProbabilityTheory.populationRisk D F w := by rfl

@[simp] theorem popRisk_apply [MeasurableSpace Z] (D : Measure Z) (F : E → Z → ℝ) (w : E) :
    popRisk D F w = ∫ z, F w z ∂D := by
  rw [popRisk_def, ProbabilityTheory.populationRisk_apply]

/-- Empirical risk `R_S[w] = n⁻¹ * ∑ i, F w (S i)` of parameter `w` on sample `S : Fin n → Z`. -/
def empRisk {n : ℕ} (F : E → Z → ℝ) (S : Fin n → Z) (w : E) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (F w)

theorem empRisk_def {n : ℕ} (F : E → Z → ℝ) (S : Fin n → Z) (w : E) :
    empRisk F S w = ProbabilityTheory.empiricalExpectation S (F w) := by rfl

@[simp] theorem empRisk_apply {n : ℕ} (F : E → Z → ℝ) (S : Fin n → Z) (w : E) :
    empRisk F S w = (n : ℝ)⁻¹ * ∑ i : Fin n, F w (S i) := by
  rw [empRisk_def, ProbabilityTheory.empiricalExpectation_def]
  simp

/-- Generalization error `R_S[w] - R_𝒟[w]` of parameter `w` on sample `S`. -/
def genError [MeasurableSpace Z] {n : ℕ} (D : Measure Z) (F : E → Z → ℝ) (S : Fin n → Z)
    (w : E) : ℝ :=
  empRisk F S w - popRisk D F w

theorem genError_def [MeasurableSpace Z] {n : ℕ} (D : Measure Z) (F : E → Z → ℝ) (S : Fin n → Z)
    (w : E) : genError D F S w = empRisk F S w - popRisk D F w := by rfl

@[simp] theorem genError_apply [MeasurableSpace Z] {n : ℕ} (D : Measure Z) (F : E → Z → ℝ)
    (S : Fin n → Z) (w : E) :
    genError D F S w = (n : ℝ)⁻¹ * ∑ i : Fin n, F w (S i) - ∫ z, F w z ∂D := by
  rw [genError_def, empRisk_apply, popRisk_apply]

/-- Two datasets `S, S' : Fin n → Z` differ in at most one coordinate. -/
def DifferInAtMostOne {n : ℕ} (S S' : Fin n → Z) : Prop :=
  (∃ i : Fin n, ∀ j : Fin n, j ≠ i → S j = S' j) ∨ S = S'

theorem differInAtMostOne_def {n : ℕ} (S S' : Fin n → Z) :
    DifferInAtMostOne S S' = ((∃ i : Fin n, ∀ j : Fin n, j ≠ i → S j = S' j) ∨ S = S') := by rfl

@[simp] theorem differInAtMostOne_iff {n : ℕ} {S S' : Fin n → Z} :
    DifferInAtMostOne S S' ↔ (∃ i : Fin n, ∀ j : Fin n, j ≠ i → S j = S' j) ∨ S = S' := by
  rw [differInAtMostOne_def]

/-- Symmetry of `DifferInAtMostOne`. -/
theorem DifferInAtMostOne.symm {n : ℕ} {S S' : Fin n → Z} (h : DifferInAtMostOne S S') :
    DifferInAtMostOne S' S := by
  rw [differInAtMostOne_iff] at h ⊢
  rcases h with ⟨i, hi⟩ | rfl
  · exact Or.inl ⟨i, fun j hj ↦ (hi j hj).symm⟩
  · exact Or.inr rfl

/-- Updating a single coordinate of `S` yields a dataset differing in at most one coordinate. -/
theorem differInAtMostOne_update {n : ℕ} [DecidableEq (Fin n)] (S : Fin n → Z) (i : Fin n)
    (z : Z) : DifferInAtMostOne S (Function.update S i z) :=
  differInAtMostOne_iff.mpr <| Or.inl ⟨i, fun _ hj ↦ (Function.update_of_ne hj z S).symm⟩

/-- A randomized algorithm `A` is `ε`-uniformly stable with respect to loss `F` if for all
datasets `S, S'` differing in at most one example and every `z : Z`,
`∫ ω, (F (A S ω) z - F (A S' ω) z) ∂μ ≤ ε`. -/
def IsUniformlyStable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : (Fin n → Z) → Ω → E) (μ : Measure Ω) (F : E → Z → ℝ) (ε : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, DifferInAtMostOne S S' → ∀ z : Z,
    ∫ ω, (F (A S ω) z - F (A S' ω) z) ∂μ ≤ ε

theorem isUniformlyStable_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : (Fin n → Z) → Ω → E) (μ : Measure Ω) (F : E → Z → ℝ) (ε : ℝ) :
    IsUniformlyStable A μ F ε =
      (∀ S S' : Fin n → Z, DifferInAtMostOne S S' → ∀ z : Z,
        ∫ ω, (F (A S ω) z - F (A S' ω) z) ∂μ ≤ ε) := by rfl

@[simp] theorem isUniformlyStable_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : (Fin n → Z) → Ω → E} {μ : Measure Ω} {F : E → Z → ℝ} {ε : ℝ} :
    IsUniformlyStable A μ F ε ↔
      ∀ S S' : Fin n → Z, DifferInAtMostOne S S' → ∀ z : Z,
        ∫ ω, (F (A S ω) z - F (A S' ω) z) ∂μ ≤ ε := by
  rw [isUniformlyStable_def]

/-- Symmetric absolute-value bound implied by `IsUniformlyStable`. -/
theorem IsUniformlyStable.abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : (Fin n → Z) → Ω → E} {μ : Measure Ω} {F : E → Z → ℝ} {ε : ℝ}
    (hstab : IsUniformlyStable A μ F ε) {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S')
    (z : Z) : |∫ ω, (F (A S ω) z - F (A S' ω) z) ∂μ| ≤ ε := by
  refine abs_le.2 ⟨?_, (isUniformlyStable_iff.mp hstab) S S' hdiff z⟩
  have hsym := (isUniformlyStable_iff.mp hstab) S' S hdiff.symm z
  have hneg : ∫ ω, (F (A S' ω) z - F (A S ω) z) ∂μ =
      -∫ ω, (F (A S ω) z - F (A S' ω) z) ∂μ := by
    rw [← integral_neg]
    congr 1; ext ω; ring
  linarith

private noncomputable def swapUpdateEquiv {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (i : Fin n) :
    ((Fin n → Z) × Z) ≃ᵐ ((Fin n → Z) × Z) :=
  let piEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) (Fin.last n)
  let swapFin : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap (Fin.castSucc i) (Fin.last n)
  let eSwap := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Z) swapFin
  MeasurableEquiv.prodComm.trans
    (piEquiv.symm.trans (eSwap.trans (piEquiv.trans MeasurableEquiv.prodComm)))

private lemma swapUpdateEquiv_apply {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (i : Fin n) [DecidableEq (Fin n)] (p : (Fin n → Z) × Z) :
    swapUpdateEquiv i p = (Function.update p.1 i p.2, p.1 i) := by
  rcases p with ⟨S, z'⟩
  let swapFin : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap (Fin.castSucc i) (Fin.last n)
  ext1
  · funext j
    simp only [swapUpdateEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodComm,
      MeasurableEquiv.coe_mk, Equiv.prodComm_apply, Prod.swap,
      MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.insertNthEquiv_apply]
    by_cases hj : j = i
    · subst hj
      have h1 : (Fin.last n).succAbove j = swapFin (Fin.last n) := by
        simp [swapFin, Fin.succAbove_last]
      rw [h1, MeasurableEquiv.piCongrLeft_apply_apply]
      simp [Fin.insertNth_apply_same]
    · have hne1 : Fin.castSucc j ≠ Fin.castSucc i := by simpa [Fin.ext_iff] using hj
      have hne2 : Fin.castSucc j ≠ Fin.last n := Fin.castSucc_ne_last j
      have h1 : (Fin.last n).succAbove j = swapFin (Fin.castSucc j) := by
        simp [swapFin, Fin.succAbove_last, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [h1, MeasurableEquiv.piCongrLeft_apply_apply]
      have h2 : Fin.castSucc j = (Fin.last n).succAbove j := by simp [Fin.succAbove_last]
      rw [h2, Fin.insertNth_apply_succAbove, Function.update_of_ne hj]
  · simp only [swapUpdateEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodComm,
      MeasurableEquiv.coe_mk, Equiv.prodComm_apply, Prod.swap,
      MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_symm_apply, Fin.insertNthEquiv_apply]
    have hswap : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Z) swapFin)
        (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Z) (Fin.last n) z' S) (Fin.last n) =
        Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Z) (Fin.last n) z' S (Fin.castSucc i) := by
      calc (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Z) swapFin)
              (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Z) (Fin.last n) z' S) (Fin.last n)
          = (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Z) swapFin)
              (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Z) (Fin.last n) z' S)
              (swapFin (Fin.castSucc i)) := by simp [swapFin]
        _ = Fin.insertNth (α := fun _ : Fin (n + 1) ↦ Z) (Fin.last n) z' S
              (Fin.castSucc i) :=
              MeasurableEquiv.piCongrLeft_apply_apply _ _ _
    rw [hswap]
    have h2 : Fin.castSucc i = (Fin.last n).succAbove i := by simp [Fin.succAbove_last]
    rw [h2, Fin.insertNth_apply_succAbove]

private lemma measurePreserving_swapUpdateEquiv {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (D : Measure Z) [IsProbabilityMeasure D] (i : Fin n) :
    MeasurePreserving (swapUpdateEquiv i)
      ((Measure.pi (fun _ : Fin n ↦ D)).prod D)
      ((Measure.pi (fun _ : Fin n ↦ D)).prod D) := by
  let piEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) (Fin.last n)
  have hpi_mp : MeasurePreserving piEquiv
      (Measure.pi (fun _ : Fin (n + 1) ↦ D))
      (D.prod (Measure.pi (fun _ : Fin n ↦ D))) := by
    simpa [piEquiv] using (MeasureTheory.measurePreserving_piFinSuccAbove
      (α := fun _ : Fin (n + 1) ↦ Z) (fun _ ↦ D) (Fin.last n))
  let swapFin : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap (Fin.castSucc i) (Fin.last n)
  let eSwap := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ Z) swapFin
  have heSwap_mp : MeasurePreserving eSwap
      (Measure.pi (fun _ : Fin (n + 1) ↦ D))
      (Measure.pi (fun _ : Fin (n + 1) ↦ D)) := by
    simpa [eSwap] using (MeasureTheory.measurePreserving_piCongrLeft
      (α := fun _ : Fin (n + 1) ↦ Z) (fun _ ↦ D) swapFin)
  have hprodSwap_mp : MeasurePreserving (MeasurableEquiv.prodComm : ((Fin n → Z) × Z) ≃ᵐ _)
      ((Measure.pi (fun _ : Fin n ↦ D)).prod D)
      (D.prod (Measure.pi (fun _ : Fin n ↦ D))) :=
    Measure.measurePreserving_swap
  have hprodSwap_mp' : MeasurePreserving (MeasurableEquiv.prodComm : (Z × (Fin n → Z)) ≃ᵐ _)
      (D.prod (Measure.pi (fun _ : Fin n ↦ D)))
      ((Measure.pi (fun _ : Fin n ↦ D)).prod D) :=
    Measure.measurePreserving_swap
  exact hprodSwap_mp'.comp (hpi_mp.comp (heSwap_mp.comp (hpi_mp.symm.comp hprodSwap_mp)))

/-- If a randomized algorithm `A` is `ε`-uniformly stable, then the absolute expected difference
between empirical risk and population risk over i.i.d. samples `S ~ Dⁿ` and internal randomness
`ω ~ μ` is at most `ε`. -/
theorem generalization_in_expectation {Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (D : Measure Z) [IsProbabilityMeasure D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : (Fin n → Z) → Ω → E) (F : E → Z → ℝ) {ε : ℝ}
    (hstab : IsUniformlyStable A μ F ε)
    (h_int : Integrable (fun p : ((Fin n → Z) × Z) × Ω ↦ F (A p.1.1 p.2) p.1.2)
      (((Measure.pi (fun _ : Fin n ↦ D)).prod D).prod μ))
    (h_int_diag : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Z) × Ω ↦ F (A p.1 p.2) (p.1 i))
        ((Measure.pi (fun _ : Fin n ↦ D)).prod μ)) :
    |∫ S : Fin n → Z, ∫ ω : Ω, genError D F S (A S ω) ∂μ ∂(Measure.pi (fun _ : Fin n ↦ D))| ≤
      ε := by
  classical
  let μS : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  let μSZ : Measure ((Fin n → Z) × Z) := μS.prod D
  have : IsProbabilityMeasure μS := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure μSZ := Measure.prod.instIsProbabilityMeasure (μ := μS) (ν := D)
  let mid : (Fin n → Z) × (Z × Ω) ≃ᵐ (Fin n → Z) × (Ω × Z) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  let rot : (((Fin n → Z) × Z) × Ω) ≃ᵐ ((Fin n → Z) × Ω) × Z :=
    MeasurableEquiv.prodAssoc.trans (mid.trans MeasurableEquiv.prodAssoc.symm)
  have hrot_mp : MeasurePreserving rot (μSZ.prod μ) ((μS.prod μ).prod D) := by
    have hassoc1 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : (((Fin n → Z) × Z) × Ω) ≃ᵐ ((Fin n → Z) × (Z × Ω)))
        (μSZ.prod μ) (μS.prod (D.prod μ)) := MeasureTheory.measurePreserving_prodAssoc μS D μ
    have hassoc2 : MeasurePreserving
        ((MeasurableEquiv.prodAssoc : (((Fin n → Z) × Ω) × Z) ≃ᵐ ((Fin n → Z) × (Ω × Z))).symm)
        (μS.prod (μ.prod D)) ((μS.prod μ).prod D) :=
      (MeasureTheory.measurePreserving_prodAssoc μS μ D).symm
    have hmid : MeasurePreserving mid (μS.prod (D.prod μ)) (μS.prod (μ.prod D)) := by
      change MeasurePreserving (Prod.map id Prod.swap) _ _
      exact MeasureTheory.MeasurePreserving.prod (MeasurePreserving.id (μ := μS))
        (Measure.measurePreserving_swap (μ := D) (ν := μ))
    exact hassoc2.comp (hmid.comp hassoc1)
  have hrot_apply : ∀ q : ((Fin n → Z) × Z) × Ω, rot q = ((q.1.1, q.2), q.1.2) :=
    fun _ ↦ rfl
  have h_int2 : Integrable (fun q : ((Fin n → Z) × Ω) × Z ↦ F (A q.1.1 q.1.2) q.2)
      ((μS.prod μ).prod D) := by
    rw [← hrot_mp.integrable_comp_emb rot.measurableEmbedding]
    exact h_int
  have h_int_ω_z : Integrable (fun p : (Fin n → Z) × Ω ↦ popRisk D F (A p.1 p.2))
      (μS.prod μ) := by
    simpa [popRisk_apply] using h_int2.integral_prod_left
  have hint_S_ω : Integrable (fun p : (Fin n → Z) × Ω ↦ empRisk F p.1 (A p.1 p.2))
      (μS.prod μ) := by
    have he : (fun p : (Fin n → Z) × Ω ↦ empRisk F p.1 (A p.1 p.2)) =
        fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F (A p.1 p.2) (p.1 i) := by
      funext p; exact empRisk_apply F p.1 (A p.1 p.2)
    rw [he]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int_diag i).const_mul _
  have hint_S : ∀ i : Fin n,
      Integrable (fun S : Fin n → Z ↦ ∫ ω : Ω, F (A S ω) (S i) ∂μ) μS :=
    fun i ↦ (h_int_diag i).integral_prod_left
  have h_pop_eq :
      ∫ S : Fin n → Z, ∫ ω : Ω, popRisk D F (A S ω) ∂μ ∂μS =
        ∫ p : (Fin n → Z) × Z, ∫ ω : Ω, F (A p.1 ω) p.2 ∂μ ∂μSZ := by
    have h1 :
        ∫ p : ((Fin n → Z) × Z) × Ω, F (A p.1.1 p.2) p.1.2 ∂(μSZ.prod μ) =
          ∫ q : (Fin n → Z) × Z, ∫ ω : Ω, F (A q.1 ω) q.2 ∂μ ∂μSZ :=
      integral_prod (fun p : ((Fin n → Z) × Z) × Ω ↦ F (A p.1.1 p.2) p.1.2) h_int
    have h2 :
        ∫ p : ((Fin n → Z) × Z) × Ω, F (A p.1.1 p.2) p.1.2 ∂(μSZ.prod μ) =
          ∫ S : Fin n → Z, ∫ ω : Ω, popRisk D F (A S ω) ∂μ ∂μS := by
      have hcomp := hrot_mp.integral_comp'
        (g := fun q : ((Fin n → Z) × Ω) × Z ↦ F (A q.1.1 q.1.2) q.2)
      simp only [hrot_apply] at hcomp
      rw [hcomp, integral_prod _ h_int2, integral_prod _ h_int2.integral_prod_left]
      simp only [popRisk_apply]
    exact h2.symm.trans h1
  have h_emp_eq :
      ∫ S : Fin n → Z, ∫ ω : Ω, empRisk F S (A S ω) ∂μ ∂μS =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z, ∫ ω : Ω, F (A p.1 ω) (p.1 i) ∂μ ∂μSZ := by
    have h_sum_int :
        ∫ S : Fin n → Z, ∫ ω : Ω, empRisk F S (A S ω) ∂μ ∂μS =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ S : Fin n → Z, ∫ ω : Ω, F (A S ω) (S i) ∂μ ∂μS := by
      have h_swap_sum :
          ∫ S : Fin n → Z, ∫ ω : Ω, empRisk F S (A S ω) ∂μ ∂μS =
            ∫ S : Fin n → Z,
              (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω : Ω, F (A S ω) (S i) ∂μ ∂μS := by
        rw [← integral_prod _ hint_S_ω]
        have heq1 : ∫ p : (Fin n → Z) × Ω, empRisk F p.1 (A p.1 p.2) ∂(μS.prod μ) =
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ p : (Fin n → Z) × Ω, F (A p.1 p.2) (p.1 i) ∂(μS.prod μ) := by
          simp_rw [empRisk_apply, integral_const_mul]
          rw [integral_finsetSum Finset.univ fun i _ ↦ h_int_diag i]
        rw [heq1]
        have heq2 : ∑ i : Fin n,
              ∫ p : (Fin n → Z) × Ω, F (A p.1 p.2) (p.1 i) ∂(μS.prod μ) =
            ∑ i : Fin n, ∫ S : Fin n → Z, ∫ ω : Ω, F (A S ω) (S i) ∂μ ∂μS :=
          Finset.sum_congr rfl fun i _ ↦ integral_prod _ (h_int_diag i)
        rw [heq2, ← integral_finsetSum Finset.univ fun i _ ↦ hint_S i, ← integral_const_mul]
      rw [h_swap_sum, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_S i]
    rw [h_sum_int]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using (integral_fun_fst (μ := μS) (ν := D)
      (fun S : Fin n → Z ↦ ∫ ω : Ω, F (A S ω) (S i) ∂μ)).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_pop_swap (i : Fin n) :
      ∫ p : (Fin n → Z) × Z, ∫ ω : Ω, F (A p.1 ω) p.2 ∂μ ∂μSZ =
        ∫ p : (Fin n → Z) × Z,
          ∫ ω : Ω, F (A (Function.update p.1 i p.2) ω) (p.1 i) ∂μ ∂μSZ := by
    have hmp := measurePreserving_swapUpdateEquiv D i
    have hcomp := hmp.integral_comp' (f := swapUpdateEquiv i)
      (g := fun q : (Fin n → Z) × Z ↦ ∫ ω : Ω, F (A q.1 ω) q.2 ∂μ)
    simp only [swapUpdateEquiv_apply] at hcomp
    exact hcomp.symm
  have h_gen_split :
      ∫ S : Fin n → Z, ∫ ω : Ω, genError D F S (A S ω) ∂μ ∂μS =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z, ∫ ω : Ω,
            (F (A p.1 ω) (p.1 i) - F (A (Function.update p.1 i p.2) ω) (p.1 i)) ∂μ ∂μSZ := by
    have hint_emp : Integrable (fun S : Fin n → Z ↦ ∫ ω : Ω, empRisk F S (A S ω) ∂μ) μS :=
      hint_S_ω.integral_prod_left
    have hint_pop : Integrable (fun S : Fin n → Z ↦ ∫ ω : Ω, popRisk D F (A S ω) ∂μ) μS :=
      h_int_ω_z.integral_prod_left
    have hint_ae : ∀ᵐ S ∂μS,
        Integrable (fun ω : Ω ↦ empRisk F S (A S ω)) μ ∧
          Integrable (fun ω : Ω ↦ popRisk D F (A S ω)) μ :=
      hint_S_ω.prod_right_ae.and h_int_ω_z.prod_right_ae
    have h_diff_S :
        ∫ S : Fin n → Z, ∫ ω : Ω, genError D F S (A S ω) ∂μ ∂μS =
          (∫ S : Fin n → Z, ∫ ω : Ω, empRisk F S (A S ω) ∂μ ∂μS) -
            (∫ S : Fin n → Z, ∫ ω : Ω, popRisk D F (A S ω) ∂μ ∂μS) := by
      rw [← integral_sub hint_emp hint_pop]
      refine integral_congr_ae ?_
      filter_upwards [hint_ae] with S ⟨hS1, hS2⟩
      simp_rw [genError_def]
      exact integral_sub hS1 hS2
    rw [h_diff_S, h_emp_eq, h_pop_eq]
    have h_avg_pop :
        ∫ p : (Fin n → Z) × Z, ∫ ω : Ω, F (A p.1 ω) p.2 ∂μ ∂μSZ =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p : (Fin n → Z) × Z,
            ∫ ω : Ω, F (A (Function.update p.1 i p.2) ω) (p.1 i) ∂μ ∂μSZ := by
      have hconst : ∑ i : Fin n, ∫ p : (Fin n → Z) × Z,
            ∫ ω : Ω, F (A (Function.update p.1 i p.2) ω) (p.1 i) ∂μ ∂μSZ =
          ∑ _i : Fin n, ∫ p : (Fin n → Z) × Z, ∫ ω : Ω, F (A p.1 ω) p.2 ∂μ ∂μSZ :=
        Finset.sum_congr rfl fun i _ ↦ (h_pop_swap i).symm
      rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]
    rw [h_avg_pop, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_A : Integrable
        (fun p : (Fin n → Z) × Z ↦ ∫ ω : Ω, F (A p.1 ω) (p.1 i) ∂μ) μSZ :=
      ((h_int_diag i).integral_prod_left).comp_fst D
    have hint_B : Integrable (fun p : (Fin n → Z) × Z ↦
        ∫ ω : Ω, F (A (Function.update p.1 i p.2) ω) (p.1 i) ∂μ) μSZ := by
      have hmp := measurePreserving_swapUpdateEquiv D i
      have hint_q : Integrable (fun q : (Fin n → Z) × Z ↦ ∫ ω : Ω, F (A q.1 ω) q.2 ∂μ) μSZ :=
        h_int.integral_prod_left
      simpa [Function.comp_def, swapUpdateEquiv_apply] using
        hmp.integrable_comp_of_integrable hint_q
    rw [← integral_sub hint_A hint_B]
    refine integral_congr_ae ?_
    have h_ae1 : ∀ᵐ p ∂μSZ, Integrable (fun ω ↦ F (A p.1 ω) (p.1 i)) μ := by
      have hmp : MeasurePreserving
          (Prod.map (Prod.fst : (Fin n → Z) × Z → Fin n → Z) (id : Ω → Ω))
          (μSZ.prod μ) (μS.prod μ) :=
        MeasureTheory.MeasurePreserving.prod MeasureTheory.measurePreserving_fst
          (MeasurePreserving.id (μ := μ))
      have h_prod : Integrable (fun q : ((Fin n → Z) × Z) × Ω ↦ F (A q.1.1 q.2) (q.1.1 i))
          (μSZ.prod μ) :=
        hmp.integrable_comp_of_integrable (h_int_diag i)
      exact h_prod.prod_right_ae
    have h_ae2 : ∀ᵐ p ∂μSZ,
        Integrable (fun ω ↦ F (A (Function.update p.1 i p.2) ω) (p.1 i)) μ := by
      have h_prod : Integrable
          (fun q : ((Fin n → Z) × Z) × Ω ↦ F (A (Function.update q.1.1 i q.1.2) q.2) (q.1.1 i))
          (μSZ.prod μ) := by
        have hmp := MeasureTheory.MeasurePreserving.prod
          (measurePreserving_swapUpdateEquiv D i) (MeasurePreserving.id (μ := μ))
        simpa [Function.comp_def, Prod.map_apply, swapUpdateEquiv_apply] using
          hmp.integrable_comp_of_integrable h_int
      exact h_prod.prod_right_ae
    filter_upwards [h_ae1, h_ae2] with p hp1 hp2
    exact (integral_sub hp1 hp2).symm
  rw [h_gen_split, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hterm : ∀ i : Fin n,
      |∫ p : (Fin n → Z) × Z, ∫ ω : Ω,
        (F (A p.1 ω) (p.1 i) - F (A (Function.update p.1 i p.2) ω) (p.1 i)) ∂μ ∂μSZ| ≤ ε :=
    fun i ↦ by
      calc |∫ p : (Fin n → Z) × Z, ∫ ω : Ω,
            (F (A p.1 ω) (p.1 i) - F (A (Function.update p.1 i p.2) ω) (p.1 i)) ∂μ ∂μSZ|
          ≤ ∫ p : (Fin n → Z) × Z, |∫ ω : Ω,
              (F (A p.1 ω) (p.1 i) - F (A (Function.update p.1 i p.2) ω) (p.1 i)) ∂μ| ∂μSZ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _p : (Fin n → Z) × Z, ε ∂μSZ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const ε) (Eventually.of_forall fun p ↦ ?_)
            exact hstab.abs_integral_sub_le (differInAtMostOne_update p.1 i p.2) (p.1 i)
        _ = ε := by simp
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ∫ p : (Fin n → Z) × Z, ∫ ω : Ω,
          (F (A p.1 ω) (p.1 i) - F (A (Function.update p.1 i p.2) ω) (p.1 i)) ∂μ ∂μSZ|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |∫ p : (Fin n → Z) × Z, ∫ ω : Ω,
          (F (A p.1 ω) (p.1 i) - F (A (Function.update p.1 i p.2) ω) (p.1 i)) ∂μ ∂μSZ| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε := by
        gcongr; exact hterm _
    _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne', one_mul]

end RiskAndStability

/-! ### 2. SGD, FWA Updates, Lipschitz Gradients, and Expansiveness -/

section UpdatesAndExpansiveness

variable {E Z : Type*}

/-- One step of stochastic gradient descent `w - α • grad w`. -/
def sgdStep [Sub E] [SMul ℝ E] (grad : E → E) (α : ℝ) (w : E) : E :=
  w - α • grad w

theorem sgdStep_def [Sub E] [SMul ℝ E] (grad : E → E) (α : ℝ) (w : E) :
    sgdStep grad α w = w - α • grad w := by rfl

@[simp] theorem sgdStep_apply [Sub E] [SMul ℝ E] (grad : E → E) (α : ℝ) (w : E) :
    sgdStep grad α w = w - α • grad w := by rfl

/-- Unconstrained SGD trajectory: `w 0 = w₀` and
`w (t + 1) = w t - α (t + 1) • gradF (w t) (S (idx t))`. -/
def sgdIterate [Sub E] [SMul ℝ E] {n : ℕ} (gradF : E → Z → E) (S : Fin n → Z)
    (α : ℕ → ℝ) (w₀ : E) (idx : ℕ → Fin n) : ℕ → E
  | 0 => w₀
  | t + 1 => sgdStep (fun w ↦ gradF w (S (idx t))) (α (t + 1))
      (sgdIterate gradF S α w₀ idx t)

@[simp] theorem sgdIterate_zero [Sub E] [SMul ℝ E] {n : ℕ} (gradF : E → Z → E)
    (S : Fin n → Z) (α : ℕ → ℝ) (w₀ : E) (idx : ℕ → Fin n) :
    sgdIterate gradF S α w₀ idx 0 = w₀ := by rfl

@[simp] theorem sgdIterate_succ [Sub E] [SMul ℝ E] {n : ℕ} (gradF : E → Z → E)
    (S : Fin n → Z) (α : ℕ → ℝ) (w₀ : E) (idx : ℕ → Fin n) (t : ℕ) :
    sgdIterate gradF S α w₀ idx (t + 1) =
      sgdIterate gradF S α w₀ idx t -
        α (t + 1) • gradF (sgdIterate gradF S α w₀ idx t) (S (idx t)) := by
  rfl

/-- `sgdIterate ... t` depends only on the sample indices `idx s` for `s < t`. -/
theorem sgdIterate_congr_idx [Sub E] [SMul ℝ E] {n : ℕ} (gradF : E → Z → E)
    (S : Fin n → Z) (α : ℕ → ℝ) (w₀ : E) {idx₁ idx₂ : ℕ → Fin n} {t : ℕ}
    (hidx : ∀ s : ℕ, s < t → idx₁ s = idx₂ s) :
    sgdIterate gradF S α w₀ idx₁ t = sgdIterate gradF S α w₀ idx₂ t := by
  induction t with
  | zero => simp only [sgdIterate_zero]
  | succ s ih =>
    rw [sgdIterate_succ, sgdIterate_succ, hidx s (Nat.lt_succ_self s),
      ih fun k hk ↦ hidx k (Nat.lt_succ_of_lt hk)]

/-- Two SGD trajectories on datasets `S, S'` differing only at `i₀` coincide up to step `m`
whenever `idx s ≠ i₀` for all `s < m`. -/
theorem sgdIterate_eq_of_no_hit [Sub E] [SMul ℝ E] {n : ℕ} (gradF : E → Z → E)
    {S S' : Fin n → Z} (α : ℕ → ℝ) (w₀ : E) (idx : ℕ → Fin n) {i₀ : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ i₀ → S j = S' j) :
    ∀ m : ℕ, (∀ s < m, idx s ≠ i₀) →
      sgdIterate gradF S α w₀ idx m = sgdIterate gradF S' α w₀ idx m
  | 0, _ => by simp only [sgdIterate_zero]
  | m + 1, h => by
    rw [sgdIterate_succ, sgdIterate_succ,
      sgdIterate_eq_of_no_hit gradF α w₀ idx hdiff m (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)),
      hdiff (idx m) (h m (Nat.lt_succ_self m))]

/-- Finite Weight Averaging (FWA) iterate:
`w̄_T^k = k⁻¹ • ∑ j ∈ Icc 1 k, ρ j • w (T - k + j)`. -/
def fwaIterate [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) (ρ : ℕ → ℝ) (T k : ℕ) : E :=
  (k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k, ρ j • w (T - k + j)

theorem fwaIterate_def [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) (ρ : ℕ → ℝ) (T k : ℕ) :
    fwaIterate w ρ T k = (k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k, ρ j • w (T - k + j) := by rfl

/-- Shifted-index representation `k⁻¹ • ∑ i ∈ Icc (T - k + 1) T, ρ (i - (T - k)) • w i` of
`fwaIterate` when `k ≤ T`. -/
theorem fwaIterate_eq_sum_Icc [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) (ρ : ℕ → ℝ)
    {T k : ℕ} (hkT : k ≤ T) :
    fwaIterate w ρ T k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (T - k + 1) T, ρ (i - (T - k)) • w i := by
  rw [fwaIterate_def]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ T - k + j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro _ _ _ _ h; omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    exact ⟨i - (T - k), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; simp

/-- Congruence of `fwaIterate` with respect to the weight sequence on `Finset.Icc 1 k`. -/
theorem fwaIterate_congr_rho [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) {ρ₁ ρ₂ : ℕ → ℝ}
    {T k : ℕ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ₁ j = ρ₂ j) :
    fwaIterate w ρ₁ T k = fwaIterate w ρ₂ T k := by
  rw [fwaIterate_def, fwaIterate_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hρ j hj]

/-- When `k = 1`, `ρ 1 = 1`, and `1 ≤ T`, `fwaIterate` reduces to the last iterate `w T`. -/
@[simp] theorem fwaIterate_one [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) {ρ : ℕ → ℝ}
    (hρ : ρ 1 = 1) {T : ℕ} (hT : 1 ≤ T) :
    fwaIterate w ρ T 1 = w T := by
  rw [fwaIterate_def]
  have h1 : T - 1 + 1 = T := by omega
  simp [hρ, h1]

/-- When `k = T` and `ρ j = 1` on `Finset.Icc 1 T`, `fwaIterate` reduces to the full-trajectory
uniform average (SWA) `T⁻¹ • ∑ i ∈ Finset.Icc 1 T, w i`. -/
theorem fwaIterate_self_unit [AddCommMonoid E] [Module ℝ E] (w : ℕ → E) {ρ : ℕ → ℝ} {T : ℕ}
    (hρ : ∀ j ∈ Finset.Icc 1 T, ρ j = 1) :
    fwaIterate w ρ T T = (T : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 T, w i := by
  rw [fwaIterate_def, Nat.sub_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [zero_add, hρ j hj, one_smul]

/-- Recursive update identity for FWA along an SGD trajectory: for `k ≤ T`,
`w̄_{T+1}^k = w̄_T^k - k⁻¹ • ∑ j ∈ Icc 1 k, ρ j • α (T - k + j + 1) • grad_j`. -/
theorem fwaIterate_succ_eq_sub [AddCommGroup E] [Module ℝ E] {n : ℕ} (gradF : E → Z → E)
    (S : Fin n → Z) (α : ℕ → ℝ) (w₀ : E) (idx : ℕ → Fin n) (ρ : ℕ → ℝ)
    {T k : ℕ} (hkT : k ≤ T) :
    fwaIterate (sgdIterate gradF S α w₀ idx) ρ (T + 1) k =
      fwaIterate (sgdIterate gradF S α w₀ idx) ρ T k -
        (k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k,
          ρ j • α (T - k + j + 1) •
            gradF (sgdIterate gradF S α w₀ idx (T - k + j)) (S (idx (T - k + j))) := by
  set w := sgdIterate gradF S α w₀ idx
  have h_diff :
      (k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k, ρ j • w (T + 1 - k + j) -
        (k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k, ρ j • w (T - k + j) =
      -((k : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 k,
        ρ j • α (T - k + j + 1) • gradF (w (T - k + j)) (S (idx (T - k + j)))) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : T + 1 - k + j = (T - k + j) + 1 := by omega
    rw [← smul_sub, ← smul_neg, hidx]
    dsimp only [w]
    rw [sgdIterate_succ, sub_sub_cancel_left]
  rw [fwaIterate_def, fwaIterate_def, sub_eq_add_neg, ← h_diff]
  abel

/-- If `F : E → ℝ` is `L`-Lipschitz (`0 ≤ L`) with gradient `g x` at `x`, then `‖g x‖ ≤ L`. -/
theorem norm_grad_le_of_lipschitz [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 ≤ L) {F : E → ℝ} {g : E → E} {x : E}
    (hLip : ∀ u v : E, |F u - F v| ≤ L * ‖u - v‖)
    (hfd : HasFDerivAt F (innerSL ℝ (g x)) x) : ‖g x‖ ≤ L := by
  by_cases h0 : ‖g x‖ = 0
  · rw [h0]; exact hL
  · have hpos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • g x) (g x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g x)).const_add x
    have hf0 : HasFDerivAt F (innerSL ℝ (g x)) (x + (0 : ℝ) • g x) := by
      simpa only [zero_smul, add_zero] using hfd
    have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • g x)) (‖g x‖ ^ 2) 0 := by
      simpa [Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt (0 : ℝ) hγ
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ • (F (x + (0 + t) • g x) - F (x + (0 : ℝ) • g x)) ≤ L * ‖g x‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul]
      refine (div_le_div_of_nonneg_right ((le_abs_self _).trans (hLip _ x)) ht.le).trans_eq ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]; field_simp [ht.ne']
    exact le_of_mul_le_mul_right
      (by simpa [sq] using le_of_tendsto hd.tendsto_slope_zero_right hev) hpos

/-- Gradient step non-expansiveness: if `F` is convex and `β`-smooth (`0 < β`), and
`0 ≤ α ≤ 2 / β`, then `‖sgdStep gradF α u - sgdStep gradF α v‖ ≤ ‖u - v‖`. -/
theorem norm_sgdStep_sub_le_of_convex_smooth [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} {F : E → ℝ} {gradF : E → E} (hβ_pos : 0 < β)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad β F gradF)
    {α : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ 2 / β) (u v : E) :
    ‖sgdStep gradF α u - sgdStep gradF α v‖ ≤ ‖u - v‖ := by
  have hcoco : ‖gradF u - gradF v‖ ^ 2 ≤ β * ⟪gradF u - gradF v, u - v⟫_ℝ :=
    TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hβ_pos hconv
      hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq u v
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdiff : sgdStep gradF α u - sgdStep gradF α v = (u - v) - α • (gradF u - gradF v) := by
    simp only [sgdStep_apply]
    rw [smul_sub]
    abel
  rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, mul_pow,
    real_inner_smul_right]
  have h1 : β⁻¹ * ‖gradF u - gradF v‖ ^ 2 ≤ ⟪u - v, gradF u - gradF v⟫_ℝ := by
    have h1' := mul_le_mul_of_nonneg_left hcoco (inv_nonneg.mpr hβ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul, real_inner_comm] at h1'
    exact h1'
  have h2 : 2 * α * (β⁻¹ * ‖gradF u - gradF v‖ ^ 2) ≤ 2 * (α * ⟪u - v, gradF u - gradF v⟫_ℝ) := by
    rw [← mul_assoc 2 α]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : α ^ 2 * ‖gradF u - gradF v‖ ^ 2 ≤ 2 * α * (β⁻¹ * ‖gradF u - gradF v‖ ^ 2) := by
    have hcoeff : α ^ 2 ≤ 2 * α * β⁻¹ := by
      have hsub : 0 ≤ α * (2 / β - α) := mul_nonneg hα0 (sub_nonneg.mpr hαβ)
      rw [div_eq_mul_inv] at hsub
      linarith
    have h3' := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖gradF u - gradF v‖)
    rwa [mul_assoc (2 * α)] at h3'
  linarith

/-- Gradient step `(1 + α * β)`-expansiveness: if `F` is `β`-smooth and `0 ≤ α`, then
`‖sgdStep gradF α u - sgdStep gradF α v‖ ≤ (1 + α * β) * ‖u - v‖`. -/
theorem norm_sgdStep_sub_le_of_smooth [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad β F gradF)
    {α : ℝ} (hα0 : 0 ≤ α) (u v : E) :
    ‖sgdStep gradF α u - sgdStep gradF α v‖ ≤ (1 + α * β) * ‖u - v‖ := by
  have hdiff : sgdStep gradF α u - sgdStep gradF α v = (u - v) - α • (gradF u - gradF v) := by
    simp only [sgdStep_apply]
    rw [smul_sub]
    abel
  rw [hdiff]
  calc ‖(u - v) - α • (gradF u - gradF v)‖
      ≤ ‖u - v‖ + ‖α • (gradF u - gradF v)‖ := norm_sub_le _ _
    _ = ‖u - v‖ + α * ‖gradF u - gradF v‖ := by rw [norm_smul, Real.norm_of_nonneg hα0]
    _ ≤ ‖u - v‖ + α * (β * ‖u - v‖) := by
        gcongr; exact hsmooth.lipschitz u v
    _ = (1 + α * β) * ‖u - v‖ := by ring

end UpdatesAndExpansiveness

end Papers.arxiv_2411_13169
