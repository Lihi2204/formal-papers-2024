module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.WaveAndMapDefs
public import Papers.arxiv_2409_16564.GlowModel
import Papers.arxiv_2409_16564.GlowWitnesses

/-!
# Well-Posedness of Normalizing Flow Regularization

This module establishes the coercivity and compactness infrastructure and proves existence,
stability, and convergence of regularized MAP reconstructions for normalizing flow regularization
in photoacoustic tomography (`arXiv:2409.16564`, Section `sec:3.2` of `glow_3rd_clean.tex`). It
also constructs a concrete intended-domain witness using `GlowFlow.coerciveExample` and the
non-injective linear forward projection `projFstCLM`.

## Main declarations

* **Coercivity, compact sublevels, and minimizer existence**:
  `Papers.arxiv_2409_16564.isCoercive_iff_cobounded`,
  `Papers.arxiv_2409_16564.isCoercive_iff_tendsto_norm`,
  `Papers.arxiv_2409_16564.isBounded_sublevel_of_isCoercive`,
  `Papers.arxiv_2409_16564.isCompact_sublevel_of_continuous_isCoercive`,
  `Papers.arxiv_2409_16564.exists_isMinOn_of_continuous_isCoercive`,
  `Papers.arxiv_2409_16564.exists_isMinOn_univ_of_continuous_isCoercive`,
  `Papers.arxiv_2409_16564.continuous_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.isCoercive_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.isDeepPriorSol_iff_eq_sInf`,
  `Papers.arxiv_2409_16564.isDeepPriorSol_iff_eq_sInf_of_continuous_isCoercive`,
  `Papers.arxiv_2409_16564.exists_isDeepPriorSol`,
  `Papers.arxiv_2409_16564.isMinOn_tikhonovMapObj_zero_iff`,
  `Papers.arxiv_2409_16564.isMinOn_tikhonovMapObj_zero_iff_eq`.
* **Well-posedness of the regularized objective**:
  `Papers.arxiv_2409_16564.thm_1_existence`,
  `Papers.arxiv_2409_16564.isMinOn_of_tendsto_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.isMinOn_of_subseq_tendsto_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.thm_1_stability`,
  `Papers.arxiv_2409_16564.isDeepPriorSol_of_subseq_tendsto`,
  `Papers.arxiv_2409_16564.thm_1_convergence`.
* **Concrete Glow flow witness**:
  `Papers.arxiv_2409_16564.projFstCLM`,
  `Papers.arxiv_2409_16564.projFstCLM_def`,
  `Papers.arxiv_2409_16564.projFstCLM_apply`,
  `Papers.arxiv_2409_16564.not_injective_projFstCLM`,
  `Papers.arxiv_2409_16564.coerciveExample_isMinOn_tikhonovMapObj`,
  `Papers.arxiv_2409_16564.coerciveExample_isDeepPriorSol_iff`,
  `Papers.arxiv_2409_16564.coerciveExample_thm_1_existence`,
  `Papers.arxiv_2409_16564.coerciveExample_thm_1_stability`,
  `Papers.arxiv_2409_16564.coerciveExample_thm_1_convergence`,
  `Papers.arxiv_2409_16564.coerciveExample_stability_witness`,
  `Papers.arxiv_2409_16564.coerciveExample_convergence_witness`.

## Source correspondence

* `sec:3.2`, `eq:obj-glow`, `eq:deep-prior-solu`: regularized MAP objective, deep-prior solutions,
  and coercivity and sublevel compactness infrastructure.
* `the:1`: `thm_1_existence`, `thm_1_stability`, `thm_1_convergence`, together with
  `isMinOn_of_tendsto_tikhonovMapObj` and `isDeepPriorSol_of_subseq_tendsto` (repaired to require
  explicit continuity and coercivity of `R`, while making the standing `∀ k, 0 < lamSeq k`
  positivity assumption explicit in the convergence statement).

## Formalization notes

Statements corresponding to `the:1` make continuity and coercivity of the regularizer `R` explicit
hypotheses, since general Glow architectures need not yield coercive regularizers
(`Papers/arxiv_2409_16564/README.md`).
-/

public section

namespace Papers.arxiv_2409_16564

open Filter Metric Set
open scoped Topology

/-! ### 1. Coercivity, Compact Sublevels, and Variational Objective Infrastructure -/

section CoercivityAndCompactness

/-- On a finite-dimensional real normed space, coercivity along the cocompact filter is
equivalent to tending to `+∞` along the cobounded filter. -/
theorem isCoercive_iff_cobounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : E → ℝ) :
    IsCoercive R ↔ Tendsto R (Bornology.cobounded E) atTop := by
  rw [isCoercive_iff, Metric.cobounded_eq_cocompact]

/-- On a finite-dimensional real normed space, `IsCoercive R` holds if and only if for every
threshold `M : ℝ`, there exists `C : ℝ` such that `M ≤ R x` whenever `C ≤ ‖x‖`. -/
theorem isCoercive_iff_tendsto_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : E → ℝ) :
    IsCoercive R ↔ ∀ M : ℝ, ∃ C : ℝ, ∀ x : E, C ≤ ‖x‖ → M ≤ R x := by
  rw [isCoercive_iff_cobounded,
    Filter.hasBasis_cobounded_norm.tendsto_iff Filter.atTop_basis]
  simp

/-- Every sublevel set `{x : E | R x ≤ t}` of a coercive functional `R` on a finite-dimensional
real normed space is bounded. -/
theorem isBounded_sublevel_of_isCoercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : E → ℝ} (hCoerc : IsCoercive R) (t : ℝ) :
    Bornology.IsBounded {x : E | R x ≤ t} := by
  obtain ⟨C, hC⟩ := (isCoercive_iff_tendsto_norm R).mp hCoerc (t + 1)
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦ ?_⟩
  by_contra hlt
  have hle : C ≤ ‖x‖ := le_of_not_ge hlt
  have h1 : t + 1 ≤ R x := hC x hle
  have h2 : R x ≤ t := hx
  linarith

/-- Every sublevel set `{x : E | R x ≤ t}` of a continuous coercive functional `R` on a
finite-dimensional real normed space is compact (and hence closed and bounded). -/
theorem isCompact_sublevel_of_continuous_isCoercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R : E → ℝ} (hR : Continuous R)
    (hCoerc : IsCoercive R) (t : ℝ) :
    IsCompact {x : E | R x ≤ t} := by
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_le hR continuous_const)
    (isBounded_sublevel_of_isCoercive hCoerc t)

/-- A continuous coercive functional `R : E → ℝ` attains a minimum on every nonempty closed
subset `S : Set E`. -/
theorem exists_isMinOn_of_continuous_isCoercive {E : Type*} [TopologicalSpace E] {R : E → ℝ}
    (hR : Continuous R) (hCoerc : IsCoercive R) {S : Set E} (hS : IsClosed S)
    (hSne : S.Nonempty) :
    ∃ x ∈ S, IsMinOn R S x := by
  obtain ⟨x₀, hx₀⟩ := hSne
  rw [isCoercive_iff] at hCoerc
  have hc : ∀ᶠ x in cocompact E ⊓ 𝓟 S, R x₀ ≤ R x :=
    (hCoerc.eventually_ge_atTop (R x₀)).filter_mono inf_le_left
  exact hR.continuousOn.exists_isMinOn' hS hx₀ hc

/-- A continuous coercive functional `R : E → ℝ` on a nonempty topological space attains a global
minimum on `Set.univ`. -/
theorem exists_isMinOn_univ_of_continuous_isCoercive {E : Type*} [TopologicalSpace E] [Nonempty E]
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) :
    ∃ x₀ : E, IsMinOn R Set.univ x₀ := by
  obtain ⟨x₀, _, hx₀⟩ := exists_isMinOn_of_continuous_isCoercive hR hCoerc isClosed_univ
    Set.univ_nonempty
  exact ⟨x₀, hx₀⟩

/-- Continuity of the regularized MAP objective `tikhonovMapObj F R lam y` when `R` is
continuous. -/
theorem continuous_tikhonovMapObj {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) {R : E → ℝ}
    (hR : Continuous R) (lam : ℝ) (y : G) :
    Continuous (tikhonovMapObj F R lam y) := by
  have heq : tikhonovMapObj F R lam y =
      fun x ↦ (1 / 2 : ℝ) * ‖y - F x‖ ^ 2 + lam * R x :=
    funext fun x ↦ tikhonovMapObj_apply F R lam y x
  rw [heq]
  fun_prop

/-- Coercivity of the regularized MAP objective `tikhonovMapObj F R lam y` when `0 < lam` and
`R` is coercive. -/
theorem isCoercive_tikhonovMapObj {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) {R : E → ℝ}
    (hCoerc : IsCoercive R) {lam : ℝ} (hlam : 0 < lam) (y : G) :
    IsCoercive (tikhonovMapObj F R lam y) := by
  rw [isCoercive_iff] at hCoerc ⊢
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_) (hCoerc.const_mul_atTop hlam)
  rw [tikhonovMapObj_apply]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖y - F x‖ ^ 2 := by positivity
  linarith

/-- Equivalence (`eq:deep-prior-solu`, `glow_3rd_clean.tex:472`) between `IsDeepPriorSol F R y x`
and `F x = y ∧ R x = sInf (R '' {z | F z = y})` whenever `R` is bounded below on the fiber
`{z | F z = y}`. -/
theorem isDeepPriorSol_iff_eq_sInf {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) (R : E → ℝ) (y : G) (x : E)
    (hBdd : BddBelow (R '' {z : E | F z = y})) :
    IsDeepPriorSol F R y x ↔ F x = y ∧ R x = sInf (R '' {z : E | F z = y}) := by
  rw [isDeepPriorSol_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm ?_ (csInf_le hBdd ⟨x, hx, rfl⟩)⟩
    refine le_csInf ⟨R x, x, hx, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmin z hz
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun z hz ↦ ?_⟩
    rw [heq]
    exact csInf_le hBdd ⟨z, hz, rfl⟩

/-- Unconditional `sInf` equivalence (`eq:deep-prior-solu`, `glow_3rd_clean.tex:472`) for
continuous coercive regularizers `R`: `IsDeepPriorSol F R y x` holds iff `F x = y` and
`R x = sInf (R '' {z | F z = y})`. -/
theorem isDeepPriorSol_iff_eq_sInf_of_continuous_isCoercive {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) (y : G) (x : E) :
    IsDeepPriorSol F R y x ↔ F x = y ∧ R x = sInf (R '' {z : E | F z = y}) := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_univ_of_continuous_isCoercive hR hCoerc
  refine isDeepPriorSol_iff_eq_sInf F R y x ⟨R x₀, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact hx₀ (mem_univ z)

/-- Existence of a deep-prior solution to `F x = y` when `R` is continuous and coercive and the
linear inverse problem `F x = y` is consistent. -/
theorem exists_isDeepPriorSol {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) {R : E → ℝ}
    (hR : Continuous R) (hCoerc : IsCoercive R) {y : G} (hy : ∃ x : E, F x = y) :
    ∃ xPlus : E, IsDeepPriorSol F R y xPlus := by
  let S : Set E := {x : E | F x = y}
  have hS : IsClosed S := isClosed_singleton.preimage F.continuous
  obtain ⟨xPlus, hxPlus_mem, hxPlus_min⟩ :=
    exists_isMinOn_of_continuous_isCoercive hR hCoerc hS hy
  refine ⟨xPlus, (isDeepPriorSol_iff F R y xPlus).mpr ⟨hxPlus_mem, fun z hz ↦ ?_⟩⟩
  exact hxPlus_min hz

/-- At regularization weight `lam = 0`, global minimizers of `tikhonovMapObj F R 0 y` coincide
with global minimizers of the squared data misfit `z ↦ ‖F z - y‖ ^ 2`. -/
theorem isMinOn_tikhonovMapObj_zero_iff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G) (R : E → ℝ) (y : G) (x : E) :
    IsMinOn (tikhonovMapObj F R 0 y) Set.univ x ↔
      IsMinOn (fun z ↦ ‖F z - y‖ ^ 2) Set.univ x := by
  have heq : ∀ z : E, tikhonovMapObj F R 0 y z = (1 / 2 : ℝ) * ‖F z - y‖ ^ 2 := fun z ↦ by
    rw [tikhonovMapObj_apply, zero_mul, add_zero, norm_sub_rev]
  constructor
  · intro hx z hz
    have hle : tikhonovMapObj F R 0 y x ≤ tikhonovMapObj F R 0 y z := hx hz
    rw [heq x, heq z] at hle
    change ‖F x - y‖ ^ 2 ≤ ‖F z - y‖ ^ 2
    linarith
  · intro hx z hz
    have hle : ‖F x - y‖ ^ 2 ≤ ‖F z - y‖ ^ 2 := hx hz
    change tikhonovMapObj F R 0 y x ≤ tikhonovMapObj F R 0 y z
    rw [heq x, heq z]
    linarith

/-- When `y` lies in the range of `F`, a point `x` minimizes `tikhonovMapObj F R 0 y` globally
if and only if `F x = y`. -/
theorem isMinOn_tikhonovMapObj_zero_iff_eq {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G)
    (R : E → ℝ) {y : G} (hy : ∃ z : E, F z = y) (x : E) :
    IsMinOn (tikhonovMapObj F R 0 y) Set.univ x ↔ F x = y := by
  rw [isMinOn_tikhonovMapObj_zero_iff]
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hy
    have hle : ‖F x - y‖ ^ 2 ≤ ‖F z - y‖ ^ 2 := hx (mem_univ z)
    rw [hz, sub_self, norm_zero, zero_pow two_ne_zero] at hle
    have hsq : ‖F x - y‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hnorm : ‖F x - y‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hx z _
    change ‖F x - y‖ ^ 2 ≤ ‖F z - y‖ ^ 2
    rw [hx, sub_self, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

end CoercivityAndCompactness

/-! ### 2. Well-Posedness: Existence, Stability, and Convergence -/

section WellPosednessTheorems

/-- **Existence**: on a finite-dimensional real normed space `E`, for any continuous linear
forward operator `F : E →L[ℝ] G`, continuous coercive regularizer `R : E → ℝ`, observation
`y : G`, and regularization weight `0 < lam`, the regularized MAP objective
`tikhonovMapObj F R lam y` admits at least one global minimizer. -/
theorem thm_1_existence {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E →L[ℝ] G)
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) (y : G) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ x : E, IsMinOn (tikhonovMapObj F R lam y) Set.univ x := by
  let J := tikhonovMapObj F R lam y
  have hJc : Continuous J := continuous_tikhonovMapObj F hR lam y
  have hJcoerc : IsCoercive J := isCoercive_tikhonovMapObj F hCoerc hlam y
  let S : Set E := {x : E | J x ≤ J 0}
  have hSc : IsCompact S := isCompact_sublevel_of_continuous_isCoercive hJc hJcoerc (J 0)
  have h0S : (0 : E) ∈ S := show J 0 ≤ J 0 from le_rfl
  have hSne : S.Nonempty := ⟨0, h0S⟩
  obtain ⟨x, hxS, hxmin⟩ := hSc.exists_isMinOn hSne hJc.continuousOn
  refine ⟨x, fun z _ ↦ ?_⟩
  by_cases hzS : z ∈ S
  · exact hxmin hzS
  · have hlt : J 0 < J z := lt_of_not_ge hzS
    exact (hxmin h0S).trans hlt.le

/-- Any limit `xLim` of global minimizers `xSeq k` of `tikhonovMapObj F R lam (ySeq k)` where
`ySeq → y` is a global minimizer of `tikhonovMapObj F R lam y`. -/
theorem isMinOn_of_tendsto_tikhonovMapObj {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {lam : ℝ} {ySeq : ℕ → G} {y : G} (hy : Tendsto ySeq atTop (𝓝 y))
    {xSeq : ℕ → E} {xLim : E} (hx : Tendsto xSeq atTop (𝓝 xLim))
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F R lam (ySeq k)) Set.univ (xSeq k)) :
    IsMinOn (tikhonovMapObj F R lam y) Set.univ xLim := by
  intro z _
  have hlhs : Tendsto (fun k ↦ tikhonovMapObj F R lam (ySeq k) (xSeq k)) atTop
      (𝓝 (tikhonovMapObj F R lam y xLim)) := by
    have hsub : Tendsto (fun k ↦ ySeq k - F (xSeq k)) atTop (𝓝 (y - F xLim)) :=
      hy.sub (F.continuous.continuousAt.tendsto.comp hx)
    have hnorm : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖ySeq k - F (xSeq k)‖ ^ 2 + lam * R (xSeq k))
        atTop (𝓝 ((1 / 2 : ℝ) * ‖y - F xLim‖ ^ 2 + lam * R xLim)) :=
      (tendsto_const_nhds.mul (hsub.norm.pow 2)).add
        (tendsto_const_nhds.mul (hR.continuousAt.tendsto.comp hx))
    simpa [tikhonovMapObj_apply] using hnorm
  have hrhs : Tendsto (fun k ↦ tikhonovMapObj F R lam (ySeq k) z) atTop
      (𝓝 (tikhonovMapObj F R lam y z)) := by
    have hsub : Tendsto (fun k ↦ ySeq k - F z) atTop (𝓝 (y - F z)) :=
      hy.sub tendsto_const_nhds
    have hnorm : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖ySeq k - F z‖ ^ 2 + lam * R z)
        atTop (𝓝 ((1 / 2 : ℝ) * ‖y - F z‖ ^ 2 + lam * R z)) :=
      (tendsto_const_nhds.mul (hsub.norm.pow 2)).add tendsto_const_nhds
    simpa [tikhonovMapObj_apply] using hnorm
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall fun k ↦ hmin k (mem_univ z))

/-- Any convergent subsequence limit `xLim` of global minimizers `xSeq k` of
`tikhonovMapObj F R lam (ySeq k)` with `ySeq → y` is a global minimizer of
`tikhonovMapObj F R lam y`. -/
theorem isMinOn_of_subseq_tendsto_tikhonovMapObj {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ}
    (hR : Continuous R) {lam : ℝ} {ySeq : ℕ → G} {y : G} (hy : Tendsto ySeq atTop (𝓝 y))
    {xSeq : ℕ → E}
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F R lam (ySeq k)) Set.univ (xSeq k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : E}
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) :
    IsMinOn (tikhonovMapObj F R lam y) Set.univ xLim := by
  exact isMinOn_of_tendsto_tikhonovMapObj hR (hy.comp hφ.tendsto_atTop) hx (fun n ↦ hmin (φ n))

/-- **Stability**: for `0 < lam`, `R` continuous and coercive on a finite-dimensional real normed
space `E`, `ySeq → y`, and `xSeq k` minimizing `tikhonovMapObj F R lam (ySeq k)`, there exists a
subsequence `xSeq ∘ φ` converging to a global minimizer `xLim` of `tikhonovMapObj F R lam y`. -/
theorem thm_1_stability {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G}
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) {lam : ℝ} (hlam : 0 < lam)
    {ySeq : ℕ → G} {y : G} (hy : Tendsto ySeq atTop (𝓝 y)) {xSeq : ℕ → E}
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F R lam (ySeq k)) Set.univ (xSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : E, Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
      IsMinOn (tikhonovMapObj F R lam y) Set.univ xLim := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hy.cauchySeq.isBounded_range
  let t : ℝ := ((1 / 2 : ℝ) * B ^ 2 + lam * R 0) / lam
  have hx_sub : ∀ k : ℕ, xSeq k ∈ {x : E | R x ≤ t} := fun k ↦ by
    have hle : tikhonovMapObj F R lam (ySeq k) (xSeq k) ≤
        tikhonovMapObj F R lam (ySeq k) 0 := hmin k (mem_univ (0 : E))
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply, map_zero, sub_zero] at hle
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖ySeq k - F (xSeq k)‖ ^ 2 := by positivity
    have hyB : ‖ySeq k‖ ≤ B := hB (ySeq k) ⟨k, rfl⟩
    have hyB2 : ‖ySeq k‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg (ySeq k)]
    have hmul : lam * R (xSeq k) ≤ (1 / 2 : ℝ) * B ^ 2 + lam * R 0 := by linarith
    exact (le_div_iff₀ hlam).mpr (by linarith)
  have hK : IsCompact {x : E | R x ≤ t} :=
    isCompact_sublevel_of_continuous_isCoercive hR hCoerc t
  obtain ⟨xLim, _, φ, hφ, hxLim⟩ := hK.tendsto_subseq hx_sub
  exact ⟨φ, hφ, xLim, hxLim, isMinOn_of_subseq_tendsto_tikhonovMapObj hR hy hmin hφ hxLim⟩

/-- Every convergent subsequence limit `xLim` of minimizers `xSeq k` of
`tikhonovMapObj F R (lamSeq k) (ySeq k)` under vanishing noise
`‖F xStar - ySeq k‖ ≤ deltaSeq k → 0` and parameter schedule `0 < lamSeq k`, `lamSeq k → 0`,
`deltaSeq k ^ 2 / lamSeq k → 0` is a deep-prior solution of `F x = F xStar`. -/
theorem isDeepPriorSol_of_subseq_tendsto {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G} {R : E → ℝ} (hR : Continuous R)
    (xStar : E) {ySeq : ℕ → G} {deltaSeq lamSeq : ℕ → ℝ} {xSeq : ℕ → E}
    (hlamPos : ∀ k, 0 < lamSeq k) (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖F xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F R (lamSeq k) (ySeq k)) Set.univ (xSeq k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : E}
    (hxLim : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim)) :
    IsDeepPriorSol F R (F xStar) xLim := by
  have hopt : ∀ (z : E), F z = F xStar → ∀ n : ℕ,
      (1 / 2 : ℝ) * ‖ySeq (φ n) - F (xSeq (φ n))‖ ^ 2 + lamSeq (φ n) * R (xSeq (φ n)) ≤
        (1 / 2 : ℝ) * deltaSeq (φ n) ^ 2 + lamSeq (φ n) * R z := fun z hz n ↦ by
    have hle : tikhonovMapObj F R (lamSeq (φ n)) (ySeq (φ n)) (xSeq (φ n)) ≤
        tikhonovMapObj F R (lamSeq (φ n)) (ySeq (φ n)) z := hmin (φ n) (mem_univ z)
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have hnz : ‖ySeq (φ n) - F z‖ ≤ deltaSeq (φ n) := by
      rw [hz, norm_sub_rev]
      exact hdeltaBound (φ n)
    have hsq : ‖ySeq (φ n) - F z‖ ^ 2 ≤ deltaSeq (φ n) ^ 2 := by
      nlinarith [norm_nonneg (ySeq (φ n) - F z)]
    linarith
  have hmisfit_le : ∀ n : ℕ,
      (1 / 2 : ℝ) * ‖ySeq (φ n) - F (xSeq (φ n))‖ ^ 2 ≤
        (1 / 2 : ℝ) * deltaSeq (φ n) ^ 2 + lamSeq (φ n) * (R xStar - R (xSeq (φ n))) :=
    fun n ↦ by linarith [hopt xStar rfl n]
  have hlamφ : Tendsto (lamSeq ∘ φ) atTop (𝓝 0) := hlam.comp hφ.tendsto_atTop
  have hdeltaφ : Tendsto (deltaSeq ∘ φ) atTop (𝓝 0) := hdelta.comp hφ.tendsto_atTop
  have hRφ : Tendsto (fun n ↦ R (xSeq (φ n))) atTop (𝓝 (R xLim)) :=
    hR.continuousAt.tendsto.comp hxLim
  have hrhs_zero : Tendsto (fun n ↦ (1 / 2 : ℝ) * deltaSeq (φ n) ^ 2 +
      lamSeq (φ n) * (R xStar - R (xSeq (φ n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * deltaSeq (φ n) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hdeltaφ.pow 2)
    have h2 : Tendsto (fun n ↦ lamSeq (φ n) * (R xStar - R (xSeq (φ n)))) atTop (𝓝 0) := by
      simpa using hlamφ.mul (tendsto_const_nhds.sub hRφ)
    simpa using h1.add h2
  have hmisfit_sq : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖ySeq (φ n) - F (xSeq (φ n))‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero
      (fun n ↦ by positivity) hmisfit_le
  have hnorm_sq : Tendsto (fun n ↦ ‖ySeq (φ n) - F (xSeq (φ n))‖ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hmisfit_sq (a := (2 : ℝ))
  have hnorm_diff : Tendsto (fun n ↦ ‖ySeq (φ n) - F (xSeq (φ n))‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖ySeq (φ n) - F (xSeq (φ n))‖ ^ 2)) atTop
        (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hy_norm : Tendsto (fun n ↦ ‖F xStar - ySeq (φ n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdeltaφ
      (fun n ↦ norm_nonneg _) (fun n ↦ hdeltaBound (φ n))
  have hFx_norm : Tendsto (fun n ↦ ‖F (xSeq (φ n)) - F xStar‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hnorm_diff.add hy_norm) (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    calc ‖F (xSeq (φ n)) - F xStar‖
        = ‖(F (xSeq (φ n)) - ySeq (φ n)) + (ySeq (φ n) - F xStar)‖ := by
            congr 1; abel
      _ ≤ ‖F (xSeq (φ n)) - ySeq (φ n)‖ + ‖ySeq (φ n) - F xStar‖ := norm_add_le _ _
      _ = ‖ySeq (φ n) - F (xSeq (φ n))‖ + ‖F xStar - ySeq (φ n)‖ := by
            rw [norm_sub_rev (F (xSeq (φ n))) (ySeq (φ n)),
              norm_sub_rev (ySeq (φ n)) (F xStar)]
  have hFx_star : Tendsto (fun n ↦ F (xSeq (φ n))) atTop (𝓝 (F xStar)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hFx_norm
  have hFx_lim : Tendsto (fun n ↦ F (xSeq (φ n))) atTop (𝓝 (F xLim)) :=
    F.continuous.continuousAt.tendsto.comp hxLim
  have hFeq : F xLim = F xStar := tendsto_nhds_unique hFx_lim hFx_star
  refine (isDeepPriorSol_iff F R (F xStar) xLim).mpr ⟨hFeq, fun z hz ↦ ?_⟩
  have hRz_le : ∀ n : ℕ, R (xSeq (φ n)) ≤ (1 / 2 : ℝ) * (deltaSeq (φ n) ^ 2 / lamSeq (φ n)) +
      R z := fun n ↦ by
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖ySeq (φ n) - F (xSeq (φ n))‖ ^ 2 := by positivity
    have hmul : lamSeq (φ n) * R (xSeq (φ n)) ≤
        (1 / 2 : ℝ) * deltaSeq (φ n) ^ 2 + lamSeq (φ n) * R z := by
      linarith [hopt z hz n]
    have hdiv : R (xSeq (φ n)) ≤
        ((1 / 2 : ℝ) * deltaSeq (φ n) ^ 2 + lamSeq (φ n) * R z) / lamSeq (φ n) :=
      (le_div_iff₀ (hlamPos (φ n))).mpr (by linarith)
    have hrw : ((1 / 2 : ℝ) * deltaSeq (φ n) ^ 2 + lamSeq (φ n) * R z) / lamSeq (φ n) =
        (1 / 2 : ℝ) * (deltaSeq (φ n) ^ 2 / lamSeq (φ n)) + R z := by
      field_simp [ne_of_gt (hlamPos (φ n))]
    linarith
  have hratioφ : Tendsto (fun n ↦ (1 / 2 : ℝ) * (deltaSeq (φ n) ^ 2 / lamSeq (φ n)) + R z)
      atTop (𝓝 (R z)) := by
    simpa using (tendsto_const_nhds.mul (hratio.comp hφ.tendsto_atTop)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hRφ hratioφ (Filter.Eventually.of_forall hRz_le)

/-- **Convergence**: on a finite-dimensional real normed space `E`, under `Continuous R`,
`IsCoercive R`, `0 < lamSeq k`, `lamSeq k → 0`, `‖F xStar - ySeq k‖ ≤ deltaSeq k → 0`, and
`deltaSeq k ^ 2 / lamSeq k → 0`, any sequence of minimizers `xSeq k` of
`tikhonovMapObj F R (lamSeq k) (ySeq k)` admits a convergent subsequence, and the limit of every
convergent subsequence minimizes `tikhonovMapObj F R 0 (F xStar)` and is a deep-prior solution of
`F x = F xStar`. -/
theorem thm_1_convergence {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E →L[ℝ] G}
    {R : E → ℝ} (hR : Continuous R) (hCoerc : IsCoercive R) (xStar : E) {ySeq : ℕ → G}
    {deltaSeq lamSeq : ℕ → ℝ} {xSeq : ℕ → E} (hlamPos : ∀ k, 0 < lamSeq k)
    (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖F xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (tikhonovMapObj F R (lamSeq k) (ySeq k)) Set.univ (xSeq k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : E, Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
      IsMinOn (tikhonovMapObj F R 0 (F xStar)) Set.univ xLim ∧
        IsDeepPriorSol F R (F xStar) xLim) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : E), StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
        IsMinOn (tikhonovMapObj F R 0 (F xStar)) Set.univ xLim ∧
          IsDeepPriorSol F R (F xStar) xLim := by
  have hall : ∀ (ψ : ℕ → ℕ) (xLim : E), StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
      IsMinOn (tikhonovMapObj F R 0 (F xStar)) Set.univ xLim ∧
        IsDeepPriorSol F R (F xStar) xLim := fun ψ xLim hψ hxLim ↦ by
    have hDeep : IsDeepPriorSol F R (F xStar) xLim :=
      isDeepPriorSol_of_subseq_tendsto hR xStar hlamPos hlam hdeltaBound hdelta hratio hmin hψ
        hxLim
    have hZero : IsMinOn (tikhonovMapObj F R 0 (F xStar)) Set.univ xLim :=
      (isMinOn_tikhonovMapObj_zero_iff_eq F R ⟨xStar, rfl⟩ xLim).mpr
        ((isDeepPriorSol_iff F R (F xStar) xLim).mp hDeep).1
    exact ⟨hZero, hDeep⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hratio.cauchySeq.isBounded_range
  let t : ℝ := (1 / 2 : ℝ) * B + R xStar
  have hx_sub : ∀ k : ℕ, xSeq k ∈ {x : E | R x ≤ t} := fun k ↦ by
    have hle : tikhonovMapObj F R (lamSeq k) (ySeq k) (xSeq k) ≤
        tikhonovMapObj F R (lamSeq k) (ySeq k) xStar := hmin k (mem_univ xStar)
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply] at hle
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖ySeq k - F (xSeq k)‖ ^ 2 := by positivity
    have hn : ‖ySeq k - F xStar‖ ≤ deltaSeq k := by
      rw [norm_sub_rev]
      exact hdeltaBound k
    have hsq : ‖ySeq k - F xStar‖ ^ 2 ≤ deltaSeq k ^ 2 := by
      nlinarith [norm_nonneg (ySeq k - F xStar)]
    have hmul : lamSeq k * R (xSeq k) ≤ (1 / 2 : ℝ) * deltaSeq k ^ 2 + lamSeq k * R xStar := by
      linarith
    have hdiv : R (xSeq k) ≤
        ((1 / 2 : ℝ) * deltaSeq k ^ 2 + lamSeq k * R xStar) / lamSeq k :=
      (le_div_iff₀ (hlamPos k)).mpr (by linarith)
    have hrw : ((1 / 2 : ℝ) * deltaSeq k ^ 2 + lamSeq k * R xStar) / lamSeq k =
        (1 / 2 : ℝ) * (deltaSeq k ^ 2 / lamSeq k) + R xStar := by
      field_simp [ne_of_gt (hlamPos k)]
    have hratioB : deltaSeq k ^ 2 / lamSeq k ≤ B :=
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hB _ ⟨k, rfl⟩)
    change R (xSeq k) ≤ 1 / 2 * B + R xStar
    linarith
  have hK : IsCompact {x : E | R x ≤ t} :=
    isCompact_sublevel_of_continuous_isCoercive hR hCoerc t
  obtain ⟨xLim, _, φ, hφ, hxLim⟩ := hK.tendsto_subseq hx_sub
  obtain ⟨hZero, hDeep⟩ := hall φ xLim hφ hxLim
  exact ⟨⟨φ, hφ, xLim, hxLim, hZero, hDeep⟩, hall⟩

end WellPosednessTheorems

/-! ### 3. Concrete Intended-Domain Witness (`GlowFlow.coerciveExample`) -/

section ConcreteGlowWitness

/-- Non-injective continuous linear forward operator `(x₀, x₁) ↦ x₀` from
`EuclideanSpace ℝ (Fin 2)` to `EuclideanSpace ℝ (Fin 1)`. -/
def projFstCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 ![x 0]
  map_add' x y := by
    ext i
    fin_cases i
    simp
  map_smul' c x := by
    ext i
    fin_cases i
    simp
  cont := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (![x 0] : Fin 1 → ℝ) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      simpa using (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_id
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hcont

theorem projFstCLM_def (x : EuclideanSpace ℝ (Fin 2)) :
    projFstCLM x = WithLp.toLp 2 ![x 0] := by rfl

@[simp, grind =]
theorem projFstCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    projFstCLM x = WithLp.toLp 2 ![x 0] := by rfl

/-- The forward projection `projFstCLM` is non-injective. -/
theorem not_injective_projFstCLM : ¬ Function.Injective projFstCLM := by
  intro hinj
  have heq : projFstCLM (WithLp.toLp 2 ![0, 0]) = projFstCLM (WithLp.toLp 2 ![0, 1]) := by
    simp
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hinj heq)
  simp at h1

/-- Explicit global minimizer of `tikhonovMapObj projFstCLM R lam y` for
`R := GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu` and `0 < lam`. -/
theorem coerciveExample_isMinOn_tikhonovMapObj (y : EuclideanSpace ℝ (Fin 1)) {lam : ℝ}
    (hlam : 0 < lam) :
    IsMinOn
      (tikhonovMapObj projFstCLM
        (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam y)
      Set.univ (WithLp.toLp 2 ![(y 0 - lam) / (1 + lam), 0]) := by
  intro z _
  let xMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(y 0 - lam) / (1 + lam), 0]
  have hval : ∀ w : EuclideanSpace ℝ (Fin 2),
      tikhonovMapObj projFstCLM
        (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam y w =
        (1 / 2 : ℝ) * (y 0 - w 0) ^ 2 + lam * ((1 / 2 : ℝ) * ((w 0 + 1) ^ 2 + (w 1) ^ 2)) :=
    fun w ↦ by
      rw [tikhonovMapObj_apply, projFstCLM_apply, GlowFlow.coerciveExample_regularizer,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
  change tikhonovMapObj projFstCLM
      (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam y xMin ≤
    tikhonovMapObj projFstCLM
      (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam y z
  rw [hval xMin, hval z]
  have hx0 : xMin 0 = (y 0 - lam) / (1 + lam) := rfl
  have hx1 : xMin 1 = 0 := rfl
  rw [hx0, hx1]
  have hdiff : ((1 / 2 : ℝ) * (y 0 - z 0) ^ 2 +
      lam * ((1 / 2 : ℝ) * ((z 0 + 1) ^ 2 + (z 1) ^ 2))) -
      ((1 / 2 : ℝ) * (y 0 - (y 0 - lam) / (1 + lam)) ^ 2 +
        lam * ((1 / 2 : ℝ) * (((y 0 - lam) / (1 + lam) + 1) ^ 2 + (0 : ℝ) ^ 2))) =
      ((1 + lam) / 2) * (z 0 - (y 0 - lam) / (1 + lam)) ^ 2 + (lam / 2) * (z 1) ^ 2 := by
    have h1lam : (1 + lam : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hnonneg : 0 ≤ ((1 + lam) / 2) * (z 0 - (y 0 - lam) / (1 + lam)) ^ 2 +
      (lam / 2) * (z 1) ^ 2 := by positivity
  linarith

/-- Characterization of deep-prior solutions for `projFstCLM` and
`GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu`. -/
theorem coerciveExample_isDeepPriorSol_iff (y : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsDeepPriorSol projFstCLM
      (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) y x ↔
      x = WithLp.toLp 2 ![y 0, 0] := by
  rw [isDeepPriorSol_iff]
  constructor
  · rintro ⟨hFx, hmin⟩
    have hx0 : x 0 = y 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hFx
      simpa using h
    let xCand : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0, 0]
    have hFxCand : projFstCLM xCand = y := by
      ext i
      fin_cases i
      simp [xCand]
    have hle := hmin xCand hFxCand
    rw [GlowFlow.coerciveExample_regularizer, GlowFlow.coerciveExample_regularizer] at hle
    have hxc0 : xCand 0 = y 0 := rfl
    have hxc1 : xCand 1 = 0 := rfl
    rw [hx0, hxc0, hxc1] at hle
    have hx1sq : (x 1) ^ 2 ≤ 0 := by linarith
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hx1sq (sq_nonneg _))
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · rintro rfl
    refine ⟨?_, fun z hz ↦ ?_⟩
    · ext i
      fin_cases i
      simp
    · have hz0 : z 0 = y 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
        simpa using h
      rw [GlowFlow.coerciveExample_regularizer, GlowFlow.coerciveExample_regularizer]
      have hx0 : (WithLp.toLp 2 ![y 0, 0] : EuclideanSpace ℝ (Fin 2)) 0 = y 0 := rfl
      have hx1 : (WithLp.toLp 2 ![y 0, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      rw [hx0, hx1, hz0]
      nlinarith [sq_nonneg (z 1)]

/-- Existence instantiation on `GlowFlow.coerciveExample` and `projFstCLM`. -/
theorem coerciveExample_thm_1_existence (y : EuclideanSpace ℝ (Fin 1)) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      IsMinOn
        (tikhonovMapObj projFstCLM
          (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam y)
        Set.univ x := by
  exact thm_1_existence projFstCLM GlowFlow.continuous_coerciveExample_regularizer
    GlowFlow.isCoercive_coerciveExample_regularizer y hlam

/-- Stability instantiation on `GlowFlow.coerciveExample` and `projFstCLM`. -/
theorem coerciveExample_thm_1_stability {lam : ℝ} (hlam : 0 < lam)
    {ySeq : ℕ → EuclideanSpace ℝ (Fin 1)} {y : EuclideanSpace ℝ (Fin 1)}
    (hy : Tendsto ySeq atTop (𝓝 y)) {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ k, IsMinOn
      (tikhonovMapObj projFstCLM
        (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam (ySeq k))
      Set.univ (xSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin 2),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn
          (tikhonovMapObj projFstCLM
            (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) lam y)
          Set.univ xLim := by
  exact thm_1_stability GlowFlow.continuous_coerciveExample_regularizer
    GlowFlow.isCoercive_coerciveExample_regularizer hlam hy hmin

/-- Convergence instantiation on `GlowFlow.coerciveExample` and `projFstCLM`. -/
theorem coerciveExample_thm_1_convergence (xStar : EuclideanSpace ℝ (Fin 2))
    {ySeq : ℕ → EuclideanSpace ℝ (Fin 1)} {deltaSeq lamSeq : ℕ → ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)} (hlamPos : ∀ k, 0 < lamSeq k)
    (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hdeltaBound : ∀ k, ‖projFstCLM xStar - ySeq k‖ ≤ deltaSeq k)
    (hdelta : Tendsto deltaSeq atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn
      (tikhonovMapObj projFstCLM
        (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
        (lamSeq k) (ySeq k))
      Set.univ (xSeq k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin 2),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn
          (tikhonovMapObj projFstCLM
            (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
            0 (projFstCLM xStar))
          Set.univ xLim ∧
        IsDeepPriorSol projFstCLM
          (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
          (projFstCLM xStar) xLim) ∧
      ∀ (ψ : ℕ → ℕ) (xLim : EuclideanSpace ℝ (Fin 2)),
        StrictMono ψ → Tendsto (xSeq ∘ ψ) atTop (𝓝 xLim) →
          IsMinOn
            (tikhonovMapObj projFstCLM
              (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
              0 (projFstCLM xStar))
            Set.univ xLim ∧
          IsDeepPriorSol projFstCLM
            (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
            (projFstCLM xStar) xLim := by
  exact thm_1_convergence GlowFlow.continuous_coerciveExample_regularizer
    GlowFlow.isCoercive_coerciveExample_regularizer xStar hlamPos hlam hdeltaBound hdelta hratio
    hmin

/-- Concrete stability witness on `GlowFlow.coerciveExample` and `projFstCLM` for the non-constant
noisy sequence `ySeq k = (2 + 1 / (k + 1),)` at `lam = 1`. -/
theorem coerciveExample_stability_witness :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![2 + 1 / ((k : ℝ) + 1)]
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![(ySeq k 0 - 1) / (1 + 1), 0]
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin 2),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn
          (tikhonovMapObj projFstCLM
            (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) 1 y)
          Set.univ xLim := by
  intro y ySeq xSeq
  have hy : Tendsto ySeq atTop (𝓝 y) := by
    have hcoord : Tendsto (fun k : ℕ ↦ ![(2 : ℝ) + 1 / ((k : ℝ) + 1)]) atTop
        (𝓝 ![(2 : ℝ)]) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.tendsto.comp hcoord
  have hmin : ∀ k, IsMinOn
      (tikhonovMapObj projFstCLM
        (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu) 1 (ySeq k))
      Set.univ (xSeq k) :=
    fun k ↦ coerciveExample_isMinOn_tikhonovMapObj (ySeq k) one_pos
  exact coerciveExample_thm_1_stability one_pos hy hmin

/-- Concrete convergence witness on `GlowFlow.coerciveExample` and `projFstCLM` at
`xStar = (2, 5)`, illustrating convergence along `lamSeq k = deltaSeq k = 1 / (k + 1)` to the
unique deep-prior solution `(2, 0) ≠ xStar`. -/
theorem coerciveExample_convergence_witness :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
    let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![2 + 1 / ((k : ℝ) + 1)]
    let lamSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![(ySeq k 0 - lamSeq k) / (1 + lamSeq k), 0]
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xLim : EuclideanSpace ℝ (Fin 2),
      Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) ∧
        IsMinOn
          (tikhonovMapObj projFstCLM
            (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
            0 (projFstCLM xStar))
          Set.univ xLim ∧
        IsDeepPriorSol projFstCLM
          (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
          (projFstCLM xStar) xLim ∧
        xLim = WithLp.toLp 2 ![2, 0] := by
  intro xStar ySeq lamSeq xSeq
  let deltaSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hlamPos : ∀ k, 0 < lamSeq k := fun k ↦ by positivity
  have hlam : Tendsto lamSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdelta : Tendsto deltaSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdeltaBound : ∀ k, ‖projFstCLM xStar - ySeq k‖ ≤ deltaSeq k := fun k ↦ by
    have hsq : ‖projFstCLM xStar - ySeq k‖ ^ 2 = (deltaSeq k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [xStar, ySeq, deltaSeq, Real.norm_eq_abs, sq_abs]
    have hpos : 0 ≤ deltaSeq k := by positivity
    nlinarith [norm_nonneg (projFstCLM xStar - ySeq k)]
  have hratio : Tendsto (fun k ↦ deltaSeq k ^ 2 / lamSeq k) atTop (𝓝 0) := by
    have heq : (fun k ↦ deltaSeq k ^ 2 / lamSeq k) = lamSeq := funext fun k ↦ by
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [deltaSeq, lamSeq]
      field_simp
    rw [heq]
    exact hlam
  have hmin : ∀ k, IsMinOn
      (tikhonovMapObj projFstCLM
        (GlowFlow.coerciveExample.regularizer NeuralNetwork.continuous_relu)
        (lamSeq k) (ySeq k))
      Set.univ (xSeq k) :=
    fun k ↦ coerciveExample_isMinOn_tikhonovMapObj (ySeq k) (hlamPos k)
  obtain ⟨⟨φ, hφ, xLim, hxLim, hZero, hDeep⟩, _⟩ :=
    coerciveExample_thm_1_convergence xStar hlamPos hlam hdeltaBound hdelta hratio hmin
  have hxLim_eq : xLim = WithLp.toLp 2 ![2, 0] :=
    (coerciveExample_isDeepPriorSol_iff (projFstCLM xStar) xLim).mp hDeep |>.trans (by
      ext i
      fin_cases i
      · simp [xStar]
      · simp)
  exact ⟨φ, hφ, xLim, hxLim, hZero, hDeep, hxLim_eq⟩

end ConcreteGlowWitness

end Papers.arxiv_2409_16564
