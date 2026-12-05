module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2406_04222.HilbertKernels
public import Papers.arxiv_2406_04222.KernelTheory
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.PoissonFKG
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Wall-Space Poisson Point Processes and Percolations from Kernels

Wall structures for square roots of conditionally negative definite kernels and the one-parameter
Poisson wall-percolation construction on connected locally finite graphs for `arXiv:2406.04222v4`
("Coarse embeddability, $L^1$-compression and Percolations on General Graphs" by Chiranjib
Mukherjee and Konstantin Recke), proved under standard Lean axioms.

## Main declarations
- `isMeasureDefiniteKernel_sqrt_of_isCondNegDefKernel`, `lemma_RS`, `lemma_RS_toReal`.
- `wallPoissonConfig`, `wallPoissonIntensity`, `wallPoissonPercolation`,
  `satisfiesFKG_wallPoissonPercolation`, `wallPoissonPercolation_edgeOpenEvent`,
  `twoPointFun_wallPoissonPercolation_le`, `expNeg_le_twoPointFun_wallPoissonPercolation`,
  `exp_le_twoPointFun_wallPoissonPercolation_of_le`.
- `prop_GeneralConstruction`, `prop_GeneralConstruction_of_pos`, `cor_ConstructionL1`,
  `cor_ConstructionL1_of_pos`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`):
  - `\label{lemma-RS}`: `isMeasureDefiniteKernel_sqrt_of_isCondNegDefKernel`, `lemma_RS`,
    `lemma_RS_toReal`.
  - `\label{section-ConstructionPerc}`, `\label{prop-GeneralConstruction}`,
    `\label{equ-GeneralConstructionMarginals}`, `\label{equ-GeneralConstructionTPF}`:
    `wallPoissonConfig`, `wallPoissonIntensity`, `wallPoissonPercolation`,
    `prop_GeneralConstruction`, `prop_GeneralConstruction_of_pos`.
  - `\label{cor-ConstructionL1}`, `\label{equ-L1ConstructionMarginals}`,
    `\label{equ-L1ConstructionTPF}`: `cor_ConstructionL1`, `cor_ConstructionL1_of_pos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_04222

universe u

/-! ### 1. Wall Structures Associated to Conditionally Negative Definite Kernels -/

section WallStructuresCND

/-- Over any countable set $X$, the pointwise square root $(x, y) \mapsto \sqrt{k(x, y)}$ of a
conditionally negative definite kernel $k$ is measure definite. -/
theorem isMeasureDefiniteKernel_sqrt_of_isCondNegDefKernel {X : Type u} [Countable X]
    {k : X → X → ℝ} (hk : IsCondNegDefKernel k) :
    IsMeasureDefiniteKernel (fun x y : X ↦ Real.sqrt (k x y)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have h0 : (fun x y : X ↦ Real.sqrt (k x y)) = (0 : X → X → ℝ) := by
      ext x; exact isEmptyElim x
    exact h0 ▸ IsMeasureDefiniteKernel.zero
  · obtain ⟨e, he⟩ := exists_surjective_nat X
    let F (n : ℕ) : Finset X := (Finset.range (n + 1)).image e
    have hx₀ : ∀ n : ℕ, e 0 ∈ F n := fun n ↦
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩
    let retr (n : ℕ) (x : X) : F n := if hx : x ∈ F n then ⟨x, hx⟩ else ⟨e 0, hx₀ n⟩
    have hkF : ∀ n : ℕ, IsCondNegDefKernel (fun a b : F n ↦ k a.1 b.1) := fun n ↦
      isCondNegDefKernel_iff.mpr
        ⟨fun a b ↦ hk.nonneg a.1 b.1, fun a ↦ hk.diag_zero a.1, fun a b ↦ hk.symm a.1 b.1,
          fun m v c hc ↦ (isCondNegDefKernel_iff.mp hk).2.2.2 m (fun i ↦ (v i).1) c hc⟩
    have hmd_seq : ∀ n : ℕ,
        IsMeasureDefiniteKernel (fun x y : X ↦ Real.sqrt (k (retr n x).1 (retr n y).1)) :=
      fun n ↦ (prop_L1_MD (exists_isL1Kernel_sqrt_of_finite (hkF n))).comp (retr n)
    refine prop_MD_PW_convergence hmd_seq fun x y ↦ ?_
    obtain ⟨n₁, rfl⟩ := he x
    obtain ⟨n₂, rfl⟩ := he y
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨max n₁ n₂, fun n hn ↦ ?_⟩)
    have h₁ : e n₁ ∈ F n := Finset.mem_image.mpr
      ⟨n₁, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left n₁ n₂).trans hn)), rfl⟩
    have h₂ : e n₂ ∈ F n := Finset.mem_image.mpr
      ⟨n₂, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right n₁ n₂).trans hn)), rfl⟩
    simp [retr, h₁, h₂]

/-- Every conditionally negative definite kernel $k$ on a countable set $X$ admits a regular,
$\sigma$-finite, locally finite Borel measure $\mu$ on `WallSpace X` satisfying
$\mu(S_x \triangle S_y) = \sqrt{k(x, y)}$. -/
theorem lemma_RS {X : Type u} [Countable X] {k : X → X → ℝ} (hk : IsCondNegDefKernel k) :
    ∃ μ : Measure (WallSpace X), Measure.Regular μ ∧ SigmaFinite μ ∧ IsLocallyFiniteMeasure μ ∧
      ∀ x y : X, ENNReal.ofReal (Real.sqrt (k x y)) = μ (symmDiff (wallCut x) (wallCut y)) := by
  obtain ⟨μ, hreg, hσ, hloc, hμ⟩ :=
    lemma_CSV (Or.inl (isMeasureDefiniteKernel_sqrt_of_isCondNegDefKernel hk))
  exact ⟨μ, hreg, hσ, hloc, fun x y ↦ (hμ x y).2⟩

/-- Real-valued `.toReal` companion to `lemma_RS` on `WallSpace X`. -/
theorem lemma_RS_toReal {X : Type u} [Countable X] {k : X → X → ℝ} (hk : IsCondNegDefKernel k) :
    ∃ μ : Measure (WallSpace X), Measure.Regular μ ∧ SigmaFinite μ ∧ IsLocallyFiniteMeasure μ ∧
      (∀ x y : X, ENNReal.ofReal (Real.sqrt (k x y)) = μ (symmDiff (wallCut x) (wallCut y))) ∧
      ∀ x y : X, (μ (symmDiff (wallCut x) (wallCut y))).toReal = Real.sqrt (k x y) := by
  obtain ⟨μ, hreg, hσ, hloc, hμ⟩ := lemma_RS hk
  exact ⟨μ, hreg, hσ, hloc, hμ, fun x y ↦ by
    rw [← hμ x y, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]⟩

end WallStructuresCND

/-! ### 2. Wall-Space Poisson Point Process Bond Percolation Engine -/

section WallSpacePoissonEngine

/-- Bond percolation configuration $\omega_t \in \{0, 1\}^{E(G)}$ induced at intensity parameter
$t \in \mathbb{R}$ by a measure $\xi$ on `WallSpace V × ℝ`: an edge $e$ is open iff
$\xi(W_e \times [0, t)) = 0$. -/
noncomputable def wallPoissonConfig {V : Type u} (G : SimpleGraph V) (t : ℝ)
    (ξ : Measure (WallSpace V × ℝ)) : G.edgeSet → Bool :=
  fun e ↦ @decide (ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0) (Classical.propDecidable _)

/-- Unfolding identity for `wallPoissonConfig`. -/
theorem wallPoissonConfig_def {V : Type u} (G : SimpleGraph V) (t : ℝ) :
    wallPoissonConfig G t = fun ξ e ↦
      @decide (ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0) (Classical.propDecidable _) := by
  rfl

/-- Edge $e$ is open in `wallPoissonConfig G t ξ` iff $\xi(W_e \times [0, t)) = 0$. -/
@[simp, grind =] theorem wallPoissonConfig_apply_eq_true {V : Type u} (G : SimpleGraph V) (t : ℝ)
    (ξ : Measure (WallSpace V × ℝ)) (e : G.edgeSet) :
    wallPoissonConfig G t ξ e = true ↔ ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0 := by
  rw [wallPoissonConfig_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Edge $e$ is closed in `wallPoissonConfig G t ξ` iff $\xi(W_e \times [0, t)) \ne 0$. -/
@[simp, grind =] theorem wallPoissonConfig_apply_eq_false {V : Type u} (G : SimpleGraph V) (t : ℝ)
    (ξ : Measure (WallSpace V × ℝ)) (e : G.edgeSet) :
    wallPoissonConfig G t ξ e = false ↔ ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) ≠ 0 := by
  rw [wallPoissonConfig_def]
  exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- Measurability of `wallPoissonConfig G t` from the Giry $\sigma$-algebra to the product
$\sigma$-algebra on $E(G) \to \mathrm{Bool}$. -/
theorem measurable_wallPoissonConfig {V : Type u} (G : SimpleGraph V) (t : ℝ) :
    Measurable (wallPoissonConfig G t) := by
  classical
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hB : MeasurableSet (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) :=
    (measurableSet_edgeWalls G e).prod measurableSet_Ico
  have hZ : MeasurableSet {ξ : Measure (WallSpace V × ℝ) |
      ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
  have heq : (fun ξ ↦ wallPoissonConfig G t ξ e) =
      fun ξ ↦ if ξ ∈ {ξ : Measure (WallSpace V × ℝ) |
        ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0} then true else false := by
    ext ξ
    by_cases h : ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0
    · simp [h]
    · simp [h]
  rw [heq]
  exact Measurable.ite hZ measurable_const measurable_const

/-- Monotone decreasing coupling in time: for $s \le t$, every open edge in
`wallPoissonConfig G t ξ` is also open in `wallPoissonConfig G s ξ`. -/
theorem wallPoissonConfig_anti_time {V : Type u} (G : SimpleGraph V) {s t : ℝ} (hst : s ≤ t)
    (ξ : Measure (WallSpace V × ℝ)) :
    wallPoissonConfig G t ξ ≤ wallPoissonConfig G s ξ := fun e ↦ by
  cases ht : wallPoissonConfig G t ξ e
  · exact Bool.false_le _
  · have hs : ξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) s) = 0 :=
      measure_mono_null (Set.prod_mono_right (Set.Ico_subset_Ico_right hst))
        ((wallPoissonConfig_apply_eq_true G t ξ e).mp ht)
    rw [(wallPoissonConfig_apply_eq_true G s ξ e).mpr hs]

/-- Antitonicity of `t ↦ wallPoissonConfig G t`. -/
theorem antitone_wallPoissonConfig {V : Type u} (G : SimpleGraph V) :
    Antitone (wallPoissonConfig G) :=
  fun _ _ hst ξ ↦ wallPoissonConfig_anti_time G hst ξ

/-- Antitonicity of `wallPoissonConfig G t` with respect to the measure order on
`Measure (WallSpace V × ℝ)`. -/
theorem wallPoissonConfig_anti_measure {V : Type u} (G : SimpleGraph V) (t : ℝ) :
    Antitone (wallPoissonConfig G t) := fun ξ₁ ξ₂ hξ e ↦ by
  cases h₂ : wallPoissonConfig G t ξ₂ e
  · exact Bool.false_le _
  · have h₁ : ξ₁ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t) = 0 :=
      le_bot_iff.mp ((hξ (edgeWalls G e ×ˢ Set.Ico (0 : ℝ) t)).trans_eq
        ((wallPoissonConfig_apply_eq_true G t ξ₂ e).mp h₂))
    rw [(wallPoissonConfig_apply_eq_true G t ξ₁ e).mpr h₁]

/-- Product intensity measure $\mu \otimes (\mathrm{Leb}|_{[0, \infty)})$ on `WallSpace V × ℝ`. -/
noncomputable def wallPoissonIntensity {V : Type u}
    (μ : Measure (WallSpace V)) : Measure (WallSpace V × ℝ) :=
  μ.prod (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))

/-- Unfolding identity for `wallPoissonIntensity`. -/
theorem wallPoissonIntensity_def {V : Type u} (μ : Measure (WallSpace V)) :
    wallPoissonIntensity μ = μ.prod (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) := by rfl

/-- If $\mu$ is $\sigma$-finite on `WallSpace V`, then `wallPoissonIntensity μ` is
$\sigma$-finite. -/
instance instSigmaFiniteWallPoissonIntensity {V : Type u} (μ : Measure (WallSpace V))
    [SigmaFinite μ] : SigmaFinite (wallPoissonIntensity μ) := by
  rw [wallPoissonIntensity_def]; infer_instance

/-- Bond percolation law $P_t = (\Lambda_\mu.\mathrm{poissonLaw}).\mathrm{map}(\omega_t)$ at
intensity parameter $t \in \mathbb{R}$. -/
noncomputable def wallPoissonPercolation {V : Type u} (G : SimpleGraph V)
    (μ : Measure (WallSpace V)) [SigmaFinite μ] (t : ℝ) : Measure (G.edgeSet → Bool) :=
  (wallPoissonIntensity μ).poissonLaw.map (wallPoissonConfig G t)

/-- Unfolding identity for `wallPoissonPercolation`. -/
theorem wallPoissonPercolation_def {V : Type u} (G : SimpleGraph V)
    (μ : Measure (WallSpace V)) [SigmaFinite μ] (t : ℝ) :
    wallPoissonPercolation G μ t =
      (wallPoissonIntensity μ).poissonLaw.map (wallPoissonConfig G t) := by rfl

/-- Every `wallPoissonPercolation G μ t` is a probability measure on `G.edgeSet → Bool`. -/
instance instIsProbabilityMeasureWallPoissonPercolation {V : Type u} (G : SimpleGraph V)
    (μ : Measure (WallSpace V)) [SigmaFinite μ] (t : ℝ) :
    IsProbabilityMeasure (wallPoissonPercolation G μ t) :=
  ⟨by rw [wallPoissonPercolation_def, Measure.map_apply (measurable_wallPoissonConfig G t)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Positive associations (Harris–FKG inequality) for `wallPoissonPercolation G μ t`. -/
theorem satisfiesFKG_wallPoissonPercolation {V : Type u} (G : SimpleGraph V)
    (μ : Measure (WallSpace V)) [SigmaFinite μ] (t : ℝ) :
    SatisfiesFKG G (wallPoissonPercolation G μ t) := by
  rw [satisfiesFKG_iff]
  intro A B hA hB hmA hmB
  let f := wallPoissonConfig G t
  have hf : Measurable f := measurable_wallPoissonConfig G t
  have hLA : IsLowerSet (f ⁻¹' A) :=
    fun _ _ hξ h₂ ↦ hA (wallPoissonConfig_anti_measure G t hξ) h₂
  have hLB : IsLowerSet (f ⁻¹' B) :=
    fun _ _ hξ h₂ ↦ hB (wallPoissonConfig_anti_measure G t hξ) h₂
  rw [wallPoissonPercolation_def, map_measureReal_apply hf hmA, map_measureReal_apply hf hmB,
    map_measureReal_apply hf (hmA.inter hmB), Set.preimage_inter]
  exact ProbabilityTheory.poissonLaw_real_mul_le_inter_of_isLowerSet (wallPoissonIntensity μ)
    hLA hLB (hmA.preimage hf) (hmB.preimage hf)

private lemma coe_expNeg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0) : ℝ) = Real.exp (-r) := by
  have hcoe : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal r hr]

private lemma poissonLaw_real_void {Y : Type*} [MeasurableSpace Y] (Λ : Measure Y) [SigmaFinite Λ]
    {B : Set Y} (hB : MeasurableSet B) :
    (Λ.poissonLaw).real {ξ : Measure Y | ξ B = 0} = ((ENNReal.expNeg (Λ B) : ℝ≥0) : ℝ) := by
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  by_cases hfin : Λ B < ⊤
  · have hmap_eq : Λ.poissonLaw.map (fun ξ : Measure Y ↦ ξ B) =
        (poissonMeasure (Λ B).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) :=
      (hPRM.hasLaw hB hfin).map_eq
    have hmeas : Λ.poissonLaw {ξ : Measure Y | ξ B = 0} =
        poissonMeasure (Λ B).toNNReal {0} := by
      calc Λ.poissonLaw ((fun ξ : Measure Y ↦ ξ B) ⁻¹' {(0 : ℝ≥0∞)})
          = (Λ.poissonLaw.map (fun ξ : Measure Y ↦ ξ B)) {(0 : ℝ≥0∞)} :=
            (Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton 0)).symm
        _ = ((poissonMeasure (Λ B).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) {(0 : ℝ≥0∞)} := by
            rw [hmap_eq]
        _ = poissonMeasure (Λ B).toNNReal ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}) :=
            Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)
        _ = poissonMeasure (Λ B).toNNReal {0} := by
            congr 1; ext n; simp
    rw [measureReal_def, hmeas, ← measureReal_def,
      TauCeti.Probability.poissonMeasure_real_singleton_zero, ← ENNReal.coe_toNNReal hfin.ne,
      ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _), ENNReal.toNNReal_coe]
  · have htop : Λ B = ⊤ := top_unique (le_of_not_gt hfin)
    have hnull : Λ.poissonLaw {ξ : Measure Y | ξ B ≠ ⊤} = 0 := ae_iff.mp (hPRM.ae_eq_top hB htop)
    have hsub : {ξ : Measure Y | ξ B = 0} ⊆ {ξ : Measure Y | ξ B ≠ ⊤} :=
      fun _ hξ hξ_top ↦ ENNReal.top_ne_zero (hξ_top.symm.trans hξ)
    rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero, htop,
      ENNReal.expNeg_top, NNReal.coe_zero]

private lemma wallPoissonIntensity_prod_Ico {V : Type u} (μ : Measure (WallSpace V))
    (A : Set (WallSpace V)) (t : ℝ) :
    wallPoissonIntensity μ (A ×ˢ Set.Ico (0 : ℝ) t) = ENNReal.ofReal t * μ A := by
  rw [wallPoissonIntensity_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr Set.Ico_subset_Ici_self, Real.volume_Ico, sub_zero, mul_comm]

/-- Exact single-edge marginal of `wallPoissonPercolation G μ t` for $t \ge 0$. -/
theorem wallPoissonPercolation_edgeOpenEvent {V : Type u} (G : SimpleGraph V)
    (μ : Measure (WallSpace V)) [SigmaFinite μ] {w : V → V → ℝ}
    (hw0 : ∀ u v : V, 0 ≤ w u v)
    (hw : ∀ u v : V, ENNReal.ofReal (w u v) = μ (symmDiff (wallCut u) (wallCut v)))
    {t : ℝ} (ht : 0 ≤ t) {u v : V} (he : s(u, v) ∈ G.edgeSet) :
    (wallPoissonPercolation G μ t).real (edgeOpenEvent G ⟨s(u, v), he⟩) =
      Real.exp (-t * w u v) := by
  let e : G.edgeSet := ⟨s(u, v), he⟩
  let B : Set (WallSpace V × ℝ) := symmDiff (wallCut u) (wallCut v) ×ˢ Set.Ico (0 : ℝ) t
  have hB : MeasurableSet B :=
    ((measurableSet_wallCut u).symmDiff (measurableSet_wallCut v)).prod measurableSet_Ico
  have hpre : wallPoissonConfig G t ⁻¹' edgeOpenEvent G e = {ξ | ξ B = 0} := by
    ext ξ; simp [e, B]
  have hΛB : wallPoissonIntensity μ B = ENNReal.ofReal (t * w u v) := by
    rw [wallPoissonIntensity_prod_Ico, ← hw u v, ← ENNReal.ofReal_mul ht]
  rw [wallPoissonPercolation_def,
    map_measureReal_apply (measurable_wallPoissonConfig G t) (measurableSet_edgeOpenEvent G e),
    hpre, poissonLaw_real_void (wallPoissonIntensity μ) hB, hΛB,
    coe_expNeg_ofReal (mul_nonneg ht (hw0 u v)), neg_mul]

private lemma walk_symmDiff_prod_eq_zero {V : Type u} {G : SimpleGraph V} {t : ℝ}
    {ξ : Measure (WallSpace V × ℝ)} :
    ∀ {x y : V}, (G.bondOpenGraph (wallPoissonConfig G t ξ)).Walk x y →
      ξ (symmDiff (wallCut x) (wallCut y) ×ˢ Set.Ico (0 : ℝ) t) = 0
  | _, _, .nil => by simp
  | x, y, .cons (v := z) hadj p => by
    obtain ⟨hxz, hopen⟩ := (G.bondOpenGraph_adj (wallPoissonConfig G t ξ) x z).mp hadj
    simp only [wallPoissonConfig_apply_eq_true, edgeWalls_mk] at hopen
    have hsub : symmDiff (wallCut x) (wallCut y) ×ˢ Set.Ico (0 : ℝ) t ⊆
        (symmDiff (wallCut x) (wallCut z) ×ˢ Set.Ico (0 : ℝ) t) ∪
          (symmDiff (wallCut z) (wallCut y) ×ˢ Set.Ico (0 : ℝ) t) := by
      rintro ⟨c, s⟩ ⟨hcs, hs⟩
      rcases symmDiff_triangle (wallCut x) (wallCut z) (wallCut y) hcs with h | h
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, hs⟩
    exact measure_mono_null hsub (measure_union_null hopen (walk_symmDiff_prod_eq_zero p))

/-- Two-point connectivity upper bound $\tau_t(u, v) \le \exp(-t w(u, v))$ for
`wallPoissonPercolation G μ t` when $t \ge 0$. -/
theorem twoPointFun_wallPoissonPercolation_le {V : Type u} [Countable V] (G : SimpleGraph V)
    (μ : Measure (WallSpace V)) [SigmaFinite μ] {w : V → V → ℝ}
    (hw0 : ∀ u v : V, 0 ≤ w u v)
    (hw : ∀ u v : V, ENNReal.ofReal (w u v) = μ (symmDiff (wallCut u) (wallCut v)))
    {t : ℝ} (ht : 0 ≤ t) (u v : V) :
    twoPointFun G (wallPoissonPercolation G μ t) u v ≤ Real.exp (-t * w u v) := by
  let B : Set (WallSpace V × ℝ) := symmDiff (wallCut u) (wallCut v) ×ˢ Set.Ico (0 : ℝ) t
  have hB : MeasurableSet B :=
    ((measurableSet_wallCut u).symmDiff (measurableSet_wallCut v)).prod measurableSet_Ico
  have hsub : wallPoissonConfig G t ⁻¹' G.bondConnEvent u v ⊆ {ξ | ξ B = 0} := by
    intro ξ hξ
    obtain ⟨p⟩ := (G.mem_bondConnEvent u v (wallPoissonConfig G t ξ)).mp hξ
    exact walk_symmDiff_prod_eq_zero p
  have hΛB : wallPoissonIntensity μ B = ENNReal.ofReal (t * w u v) := by
    rw [wallPoissonIntensity_prod_Ico, ← hw u v, ← ENNReal.ofReal_mul ht]
  rw [twoPointFun_def, wallPoissonPercolation_def,
    map_measureReal_apply (measurable_wallPoissonConfig G t) (G.measurableSet_bondConnEvent u v)]
  refine (measureReal_mono hsub).trans_eq ?_
  rw [poissonLaw_real_void (wallPoissonIntensity μ) hB, hΛB,
    coe_expNeg_ofReal (mul_nonneg ht (hw0 u v)), neg_mul]

private def walkWalls {V : Type u} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → Set (WallSpace V)
  | _, _, .nil => ∅
  | u, _, .cons (v := z) _ q => symmDiff (wallCut u) (wallCut z) ∪ walkWalls q

private lemma measurableSet_walkWalls {V : Type u} {G : SimpleGraph V} :
    ∀ {u v : V} (q : G.Walk u v), MeasurableSet (walkWalls q)
  | _, _, .nil => MeasurableSet.empty
  | u, _, .cons (v := z) _ q =>
    ((measurableSet_wallCut u).symmDiff (measurableSet_wallCut z)).union
      (measurableSet_walkWalls q)

private lemma reachable_of_walkWalls_prod_eq_zero {V : Type u} {G : SimpleGraph V} {t : ℝ}
    {ξ : Measure (WallSpace V × ℝ)} :
    ∀ {u v : V} (q : G.Walk u v),
      ξ (walkWalls q ×ˢ Set.Ico (0 : ℝ) t) = 0 →
        (G.bondOpenGraph (wallPoissonConfig G t ξ)).Reachable u v
  | _, _, .nil, _ => .rfl
  | u, _, .cons (v := z) hadj q, hzero => by
    have h₁ : ξ (symmDiff (wallCut u) (wallCut z) ×ˢ Set.Ico (0 : ℝ) t) = 0 :=
      measure_mono_null (Set.prod_mono_left Set.subset_union_left) hzero
    have h₂ : ξ (walkWalls q ×ˢ Set.Ico (0 : ℝ) t) = 0 :=
      measure_mono_null (Set.prod_mono_left Set.subset_union_right) hzero
    have hadj_open : (G.bondOpenGraph (wallPoissonConfig G t ξ)).Adj u z :=
      (G.bondOpenGraph_adj _ u z).mpr ⟨hadj, by simp [h₁]⟩
    exact hadj_open.reachable.trans (reachable_of_walkWalls_prod_eq_zero q h₂)

private lemma measure_walkWalls_le {V : Type u} {G : SimpleGraph V} (μ : Measure (WallSpace V))
    {w : V → V → ℝ}
    (hw : ∀ x y : V, ENNReal.ofReal (w x y) = μ (symmDiff (wallCut x) (wallCut y))) :
    ∀ {u v : V} (q : G.Walk u v),
      μ (walkWalls q) ≤ edgeKernelSup G w * (q.length : ℝ≥0∞)
  | _, _, .nil => by simp [walkWalls]
  | u, _, .cons (v := z) hadj q => by
    calc μ (symmDiff (wallCut u) (wallCut z) ∪ walkWalls q)
        ≤ μ (symmDiff (wallCut u) (wallCut z)) + μ (walkWalls q) := measure_union_le _ _
      _ = ENNReal.ofReal (w u z) + μ (walkWalls q) := by rw [← hw u z]
      _ ≤ edgeKernelSup G w + edgeKernelSup G w * (q.length : ℝ≥0∞) :=
          add_le_add (le_edgeKernelSup hadj) (measure_walkWalls_le μ hw q)
      _ = edgeKernelSup G w * ((SimpleGraph.Walk.cons hadj q).length : ℝ≥0∞) := by
          rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]

/-- Unconditional `ENNReal.expNeg` geodesic lower bound on the two-point function of
`wallPoissonPercolation G μ t` on any connected countable graph $G$. -/
theorem expNeg_le_twoPointFun_wallPoissonPercolation {V : Type u} [Countable V]
    (G : SimpleGraph V) (hG : G.Connected) (μ : Measure (WallSpace V)) [SigmaFinite μ]
    {w : V → V → ℝ}
    (hw : ∀ x y : V, ENNReal.ofReal (w x y) = μ (symmDiff (wallCut x) (wallCut y)))
    (t : ℝ) (u v : V) :
    ((ENNReal.expNeg (ENNReal.ofReal t * edgeKernelSup G w * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) ≤
      twoPointFun G (wallPoissonPercolation G μ t) u v := by
  let q : G.Walk u v := hG.geodesicWalk u v
  let B : Set (WallSpace V × ℝ) := walkWalls q ×ˢ Set.Ico (0 : ℝ) t
  have hB : MeasurableSet B := (measurableSet_walkWalls q).prod measurableSet_Ico
  have hsub : {ξ | ξ B = 0} ⊆ wallPoissonConfig G t ⁻¹' G.bondConnEvent u v := fun ξ hξ ↦
    (G.mem_bondConnEvent u v _).mpr (reachable_of_walkWalls_prod_eq_zero q hξ)
  have hwalk : μ (walkWalls q) ≤ edgeKernelSup G w * (G.dist u v : ℝ≥0∞) := by
    simpa only [q, hG.geodesicWalk_length u v] using measure_walkWalls_le μ hw q
  have hΛ_le : wallPoissonIntensity μ B ≤
      ENNReal.ofReal t * edgeKernelSup G w * (G.dist u v : ℝ≥0∞) := by
    rw [wallPoissonIntensity_prod_Ico, mul_assoc]
    exact mul_le_mul_of_nonneg_left hwalk zero_le
  have hexp_le : ((ENNReal.expNeg
        (ENNReal.ofReal t * edgeKernelSup G w * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) ≤
      (wallPoissonIntensity μ).poissonLaw.real {ξ | ξ B = 0} := by
    rw [poissonLaw_real_void (wallPoissonIntensity μ) hB]
    exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hΛ_le)
  rw [twoPointFun_def, wallPoissonPercolation_def,
    map_measureReal_apply (measurable_wallPoissonConfig G t) (G.measurableSet_bondConnEvent u v)]
  exact hexp_le.trans (measureReal_mono hsub)

/-- Real-exponential geodesic lower bound $\exp(-t \delta d_G(u, v)) \le \tau_t(u, v)$ whenever
$w(x, y) \le \delta$ across all edges $x \sim_G y$. -/
theorem exp_le_twoPointFun_wallPoissonPercolation_of_le {V : Type u} [Countable V]
    (G : SimpleGraph V) (hG : G.Connected) (μ : Measure (WallSpace V)) [SigmaFinite μ]
    {w : V → V → ℝ}
    (hw : ∀ x y : V, ENNReal.ofReal (w x y) = μ (symmDiff (wallCut x) (wallCut y)))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ : ∀ x y : V, G.Adj x y → w x y ≤ δ) (u v : V) :
    Real.exp (-t * δ * (G.dist u v : ℝ)) ≤
      twoPointFun G (wallPoissonPercolation G μ t) u v := by
  have hsup : edgeKernelSup G w ≤ ENNReal.ofReal δ :=
    edgeKernelSup_le_iff.mpr fun x y hadj ↦ ENNReal.ofReal_le_ofReal (hδ x y hadj)
  have hmul : ENNReal.ofReal t * edgeKernelSup G w * (G.dist u v : ℝ≥0∞) ≤
      ENNReal.ofReal (t * δ * (G.dist u v : ℝ)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg ht hδ0), ENNReal.ofReal_mul ht, ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup zero_le) zero_le
  have hlow : Real.exp (-t * δ * (G.dist u v : ℝ)) ≤
      ((ENNReal.expNeg
        (ENNReal.ofReal t * edgeKernelSup G w * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) := by
    rw [show -t * δ * (G.dist u v : ℝ) = -(t * δ * (G.dist u v : ℝ)) by ring,
      ← coe_expNeg_ofReal (mul_nonneg (mul_nonneg ht hδ0) (Nat.cast_nonneg _))]
    exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmul)
  exact hlow.trans (expNeg_le_twoPointFun_wallPoissonPercolation G hG μ hw t u v)

/-- Real-exponential geodesic lower bound using `(edgeKernelSup G w).toReal` when
`edgeKernelSup G w ≠ ⊤`. -/
theorem exp_le_twoPointFun_wallPoissonPercolation_of_ne_top {V : Type u} [Countable V]
    (G : SimpleGraph V) (hG : G.Connected) (μ : Measure (WallSpace V)) [SigmaFinite μ]
    {w : V → V → ℝ} (hw0 : ∀ x y : V, 0 ≤ w x y)
    (hw : ∀ x y : V, ENNReal.ofReal (w x y) = μ (symmDiff (wallCut x) (wallCut y)))
    (hfin : edgeKernelSup G w ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) (u v : V) :
    Real.exp (-t * (edgeKernelSup G w).toReal * (G.dist u v : ℝ)) ≤
      twoPointFun G (wallPoissonPercolation G μ t) u v :=
  exp_le_twoPointFun_wallPoissonPercolation_of_le G hG μ hw ht ENNReal.toReal_nonneg
    (fun x y hadj ↦ by
      rw [← ENNReal.toReal_ofReal (hw0 x y)]
      exact ENNReal.toReal_mono hfin (le_edgeKernelSup hadj)) u v

end WallSpacePoissonEngine

/-! ### 3. Coupled Percolation Families from Conditionally Negative Definite and $L^1$-Kernels -/

section PercolationsFromKernels

/-- One-parameter monotonically decreasing coupled family of FKG general bond percolations
associated to a conditionally negative definite kernel $k$ on a locally finite connected graph
$G$. -/
theorem prop_GeneralConstruction {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) {k : V → V → ℝ} (hk : IsCondNegDefKernel k) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (ω : ℝ → Ω → G.edgeSet → Bool),
      (∀ t : ℝ, Measurable (ω t)) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → ∀ z : Ω, ω t z ≤ ω s z) ∧
      ∀ t : ℝ, 0 < t →
        IsProbabilityMeasure (Q.map (ω t)) ∧
        SatisfiesFKG G (Q.map (ω t)) ∧
        (∀ u v : V, ∀ he : s(u, v) ∈ G.edgeSet,
          (Q.map (ω t)).real (edgeOpenEvent G ⟨s(u, v), he⟩) =
            Real.exp (-t * Real.sqrt (k u v))) ∧
        (∀ u v : V,
          ((ENNReal.expNeg (ENNReal.ofReal t *
              edgeKernelSup G (fun x y ↦ Real.sqrt (k x y)) * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) ≤
            twoPointFun G (Q.map (ω t)) u v ∧
          twoPointFun G (Q.map (ω t)) u v ≤ Real.exp (-t * Real.sqrt (k u v))) ∧
        (∀ {δ : ℝ}, 0 ≤ δ → (∀ x y : V, G.Adj x y → Real.sqrt (k x y) ≤ δ) →
          ∀ u v : V, Real.exp (-t * δ * (G.dist u v : ℝ)) ≤
            twoPointFun G (Q.map (ω t)) u v) := by
  have : Countable V := hG.countable_of_locallyFinite
  obtain ⟨μ, _, hσ, _, hμ⟩ := lemma_RS hk
  refine ⟨Measure (WallSpace V × ℝ), inferInstance, (wallPoissonIntensity μ).poissonLaw,
    inferInstance, wallPoissonConfig G, measurable_wallPoissonConfig G,
    fun s t _ hst z ↦ wallPoissonConfig_anti_time G hst z, fun t ht ↦ ?_⟩
  change IsProbabilityMeasure (wallPoissonPercolation G μ t) ∧
    SatisfiesFKG G (wallPoissonPercolation G μ t) ∧ _
  refine ⟨inferInstance, satisfiesFKG_wallPoissonPercolation G μ t,
    fun u v he ↦ wallPoissonPercolation_edgeOpenEvent G μ
      (fun x y ↦ Real.sqrt_nonneg _) hμ ht.le he,
    fun u v ↦ ⟨expNeg_le_twoPointFun_wallPoissonPercolation G hG μ hμ t u v,
      twoPointFun_wallPoissonPercolation_le G μ (fun x y ↦ Real.sqrt_nonneg _) hμ ht.le u v⟩,
    fun hδ0 hδ u v ↦
      exp_le_twoPointFun_wallPoissonPercolation_of_le G hG μ hμ ht.le hδ0 hδ u v⟩

/-- Single-parameter specialization of `prop_GeneralConstruction` at a fixed intensity $t > 0$. -/
theorem prop_GeneralConstruction_of_pos {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) {k : V → V → ℝ} (hk : IsCondNegDefKernel k) {t : ℝ} (ht : 0 < t) :
    ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
      SatisfiesFKG G P ∧
      (∀ u v : V, ∀ he : s(u, v) ∈ G.edgeSet,
        P.real (edgeOpenEvent G ⟨s(u, v), he⟩) = Real.exp (-t * Real.sqrt (k u v))) ∧
      (∀ u v : V,
        ((ENNReal.expNeg (ENNReal.ofReal t *
            edgeKernelSup G (fun x y ↦ Real.sqrt (k x y)) * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) ≤
          twoPointFun G P u v ∧
        twoPointFun G P u v ≤ Real.exp (-t * Real.sqrt (k u v))) ∧
      (∀ {δ : ℝ}, 0 ≤ δ → (∀ x y : V, G.Adj x y → Real.sqrt (k x y) ≤ δ) →
        ∀ u v : V, Real.exp (-t * δ * (G.dist u v : ℝ)) ≤ twoPointFun G P u v) := by
  obtain ⟨_, _, Q, _, ω, _, _, hfam⟩ := prop_GeneralConstruction G hG hk
  obtain ⟨hprob, hfkg, hmarg, htp, hδ⟩ := hfam t ht
  exact ⟨Q.map (ω t), hprob, hfkg, hmarg, htp, hδ⟩

/-- One-parameter monotonically decreasing coupled family of FKG general bond percolations
associated to a measure definite kernel or an $L^1$-kernel $k$ on a locally finite connected
graph $G$. -/
theorem cor_ConstructionL1 {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) {k : V → V → ℝ} (hk : IsMeasureDefiniteKernel k ∨ IsL1Kernel k) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (ω : ℝ → Ω → G.edgeSet → Bool),
      (∀ t : ℝ, Measurable (ω t)) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → ∀ z : Ω, ω t z ≤ ω s z) ∧
      ∀ t : ℝ, 0 < t →
        IsProbabilityMeasure (Q.map (ω t)) ∧
        SatisfiesFKG G (Q.map (ω t)) ∧
        (∀ u v : V, ∀ he : s(u, v) ∈ G.edgeSet,
          (Q.map (ω t)).real (edgeOpenEvent G ⟨s(u, v), he⟩) = Real.exp (-t * k u v)) ∧
        (∀ u v : V,
          ((ENNReal.expNeg (ENNReal.ofReal t *
              edgeKernelSup G k * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) ≤
            twoPointFun G (Q.map (ω t)) u v ∧
          twoPointFun G (Q.map (ω t)) u v ≤ Real.exp (-t * k u v)) ∧
        (∀ {δ : ℝ}, 0 ≤ δ → (∀ x y : V, G.Adj x y → k x y ≤ δ) →
          ∀ u v : V, Real.exp (-t * δ * (G.dist u v : ℝ)) ≤
            twoPointFun G (Q.map (ω t)) u v) := by
  have : Countable V := hG.countable_of_locallyFinite
  obtain ⟨μ, _, hσ, _, hμ⟩ := lemma_CSV hk
  refine ⟨Measure (WallSpace V × ℝ), inferInstance, (wallPoissonIntensity μ).poissonLaw,
    inferInstance, wallPoissonConfig G, measurable_wallPoissonConfig G,
    fun s t _ hst z ↦ wallPoissonConfig_anti_time G hst z, fun t ht ↦ ?_⟩
  change IsProbabilityMeasure (wallPoissonPercolation G μ t) ∧
    SatisfiesFKG G (wallPoissonPercolation G μ t) ∧ _
  refine ⟨inferInstance, satisfiesFKG_wallPoissonPercolation G μ t,
    fun u v he ↦ wallPoissonPercolation_edgeOpenEvent G μ (fun x y ↦ (hμ x y).1)
      (fun x y ↦ (hμ x y).2) ht.le he,
    fun u v ↦ ⟨expNeg_le_twoPointFun_wallPoissonPercolation G hG μ (fun x y ↦ (hμ x y).2)
        t u v,
      twoPointFun_wallPoissonPercolation_le G μ (fun x y ↦ (hμ x y).1)
        (fun x y ↦ (hμ x y).2) ht.le u v⟩,
    fun hδ0 hδ u v ↦
      exp_le_twoPointFun_wallPoissonPercolation_of_le G hG μ (fun x y ↦ (hμ x y).2)
        ht.le hδ0 hδ u v⟩

/-- Single-parameter specialization of `cor_ConstructionL1` at a fixed intensity $t > 0$. -/
theorem cor_ConstructionL1_of_pos {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) {k : V → V → ℝ} (hk : IsMeasureDefiniteKernel k ∨ IsL1Kernel k)
    {t : ℝ} (ht : 0 < t) :
    ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
      SatisfiesFKG G P ∧
      (∀ u v : V, ∀ he : s(u, v) ∈ G.edgeSet,
        P.real (edgeOpenEvent G ⟨s(u, v), he⟩) = Real.exp (-t * k u v)) ∧
      (∀ u v : V,
        ((ENNReal.expNeg (ENNReal.ofReal t *
            edgeKernelSup G k * (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) ≤ twoPointFun G P u v ∧
        twoPointFun G P u v ≤ Real.exp (-t * k u v)) ∧
      (∀ {δ : ℝ}, 0 ≤ δ → (∀ x y : V, G.Adj x y → k x y ≤ δ) →
        ∀ u v : V, Real.exp (-t * δ * (G.dist u v : ℝ)) ≤ twoPointFun G P u v) := by
  obtain ⟨_, _, Q, _, ω, _, _, hfam⟩ := cor_ConstructionL1 G hG hk
  obtain ⟨hprob, hfkg, hmarg, htp, hδ⟩ := hfam t ht
  exact ⟨Q.map (ω t), hprob, hfkg, hmarg, htp, hδ⟩

end PercolationsFromKernels

end Papers.arxiv_2406_04222
