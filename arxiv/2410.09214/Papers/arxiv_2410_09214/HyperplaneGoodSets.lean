module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxExtension
public import Papers.arxiv_2410_09214.CubeSkeleton
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Good Coordinate Hyperplanes, Collar Slice Bounds, and Adapted Open Cubes

This module formalizes Definitions 7.8–7.9 (`\label{defn:good_hyperplanes}`) and the first part
of Lemma 7.10 (`\label{eq:cube_eta_bound}`, `\label{eq:corner_small}`, `\label{eq:cube_eta_unique}`)
of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields,
the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Good coordinate hyperplanes and collar slice bounds** (Definitions 7.8–7.9,
  `\label{defn:good_hyperplanes}`, lines 2910–2957):
  `badHyperplaneSetMu`, `volume_badHyperplaneSetMu`, `hyperplaneCollarLimit`,
  `tendstoWeakStarOn_coordHalfSpacePos_of_notMem`, `tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem`,
  `variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le`,
  `variation_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le`,
  `lintegral_hyperplaneCollarLimit_le`, `integrable_hyperplaneCollarLimit_toReal`,
  `badHyperplaneSetSigma`, `countable_badHyperplaneSetSigma`, `volume_badHyperplaneSetSigma`.
- **Strong adaptedness and two-sided collar weak-* limits on good cubes** (Lemma 7.10,
  `\label{eq:cube_eta_bound}`, `\label{eq:corner_small}`, `\label{eq:cube_eta_unique}`,
  lines 2959–3043):
  `HasNullCubeTwoSkeleton`, `cubeCollarLimit`, `cubeCollarLimit_cubeTwoSkeleton`,
  `cubeCollarLimit_restrict_coordHyperplane_lower`,
  `cubeCollarLimit_restrict_coordHyperplane_upper`, `openCube_mem_strongAdaptedOpenClass`,
  `compl_closure_openCube_mem_globalStrongAdaptedOpenClass`, `tendstoWeakStarOn_openCube`,
  `tendstoWeakStarOn_compl_closure_openCube`, `existsUnique_cubeCollarLimit`, and
  `exists_measurable_badHyperplane_superset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

local notation "Euc" => EuclideanSpace ℝ
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))

/-! ### 1. Good coordinate hyperplanes and collar slice bounds -/

section GoodHyperplanes

variable {n : ℕ}

/-- Exceptional parameter set $\mathcal{N}_{i,\mu} \subseteq \mathbb{R}$ of coordinate hyperplanes
where either $(\mu \mathbin{\llcorner} \Omega)(\partial H_{i,+}^t) \neq 0$ or the upper and lower
scaled half-space collars fail to converge weakly-* on $\Omega$ to a common measure. -/
def badHyperplaneSetMu (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) (i : Fin n) :
    Set ℝ :=
  {t : ℝ | μ (Ω ∩ coordHyperplane i t) = 0 ∧
    ∃ ν : Measure (Euc (Fin n)),
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t)) ν ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t)) ν}ᶜ

theorem badHyperplaneSetMu_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) (i : Fin n) :
    badHyperplaneSetMu Ω μ i =
      {t : ℝ | μ (Ω ∩ coordHyperplane i t) = 0 ∧
        ∃ ν : Measure (Euc (Fin n)),
          TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t)) ν ∧
          TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t)) ν}ᶜ :=
  (rfl)

@[simp, grind =] theorem notMem_badHyperplaneSetMu_iff {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {i : Fin n} {t : ℝ} :
    t ∉ badHyperplaneSetMu Ω μ i ↔
      μ (Ω ∩ coordHyperplane i t) = 0 ∧
      ∃ ν : Measure (Euc (Fin n)),
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t)) ν ∧
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t)) ν := by
  rw [badHyperplaneSetMu_def, mem_compl_iff, not_not, mem_ofPred_eq]

/-- For open $\Omega \subseteq \mathbb{R}^n$ and finite $\mu$ concentrated on $\Omega$, the
exceptional coordinate-hyperplane set `badHyperplaneSetMu Ω μ i` has Lebesgue measure zero. -/
theorem volume_badHyperplaneSetMu {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) :
    volume (badHyperplaneSetMu Ω μ i) = 0 := by
  rw [← compl_mem_ae_iff]
  filter_upwards [ae_tendstoWeakStarOn_coordHalfSpace hΩ hμΩ i] with t ht
  obtain ⟨ν, _, _, _, hpos, _, hneg, hnull, _, _⟩ := ht
  rw [mem_compl_iff, notMem_badHyperplaneSetMu_iff]; exact ⟨hnull, ν, hpos, hneg⟩

/-- Common two-sided collar weak-* limit measure $\mu_{H_{i,+}^t}^{n-1} = \mu_{H_{i,-}^t}^{n-1}$ on
$\Omega \cap \{x_i = t\}$ for $t \notin \mathcal{N}_{i,\mu}$, totalized to `0` otherwise. -/
noncomputable def hyperplaneCollarLimit (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (i : Fin n) (t : ℝ) : Measure (Euc (Fin n)) := by
  classical
  exact if h : ∃ ν : Measure (Euc (Fin n)),
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t)) ν ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t)) ν
    then h.choose else 0

theorem hyperplaneCollarLimit_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (i : Fin n) (t : ℝ) :
    hyperplaneCollarLimit Ω μ i t = (by
      classical
      exact if h : ∃ ν : Measure (Euc (Fin n)),
          TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t)) ν ∧
          TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t)) ν
        then h.choose else 0) := (rfl)

/-- `hyperplaneCollarLimit Ω μ i t` is always a finite measure. -/
instance instIsFiniteMeasureHyperplaneCollarLimit (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) (i : Fin n) (t : ℝ) :
    IsFiniteMeasure (hyperplaneCollarLimit Ω μ i t) := by
  classical
  rw [hyperplaneCollarLimit_def]
  split_ifs with h
  · exact h.choose_spec.1.isFiniteMeasure
  · infer_instance

/-- For open `Ω`, `hyperplaneCollarLimit Ω μ i t` is concentrated on `Ω ∩ coordHyperplane i t`. -/
theorem isMeasureConcentratedOn_hyperplaneCollarLimit {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (μ : Measure (Euc (Fin n))) (i : Fin n) (t : ℝ) :
    IsMeasureConcentratedOn (hyperplaneCollarLimit Ω μ i t) (Ω ∩ coordHyperplane i t) := by
  classical
  rw [hyperplaneCollarLimit_def]
  split_ifs with h
  · simpa [frontier_coordHalfSpacePos] using
      (IsCollarWeakStarLimit.of_tendstoWeakStarOn_nhdsWithin
        h.choose_spec.1).isMeasureConcentratedOn_inter_frontier hΩ (isOpen_coordHalfSpacePos i t)
  · exact isMeasureConcentratedOn_zero _

/-- For $t \notin \mathcal{N}_{i,\mu}$, $\mu(\Omega \cap \{x_i = t\}) = 0$. -/
theorem measure_inter_coordHyperplane_eq_zero_of_notMem {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    μ (Ω ∩ coordHyperplane i t) = 0 :=
  (notMem_badHyperplaneSetMu_iff.mp ht).1

/-- When $\mu$ is concentrated on $\Omega$ and $t \notin \mathcal{N}_{i,\mu}$,
$\mu(\{x_i = t\}) = 0$. -/
theorem measure_coordHyperplane_eq_zero_of_notMem {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (hμΩ : IsMeasureConcentratedOn μ Ω) {i : Fin n} {t : ℝ}
    (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    μ (coordHyperplane i t) = 0 := by
  classical
  exact measure_mono_null (fun x hx ↦ if hxΩ : x ∈ Ω then Or.inr ⟨hxΩ, hx⟩ else Or.inl hxΩ)
    (measure_union_null (isMeasureConcentratedOn_iff.mp hμΩ)
      (measure_inter_coordHyperplane_eq_zero_of_notMem ht))

/-- Upper half-space collar weak-* convergence to `hyperplaneCollarLimit` for
$t \notin \mathcal{N}_{i,\mu}$. -/
theorem tendstoWeakStarOn_coordHalfSpacePos_of_notMem {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t))
      (hyperplaneCollarLimit Ω μ i t) := by
  classical
  have hex := (notMem_badHyperplaneSetMu_iff.mp ht).2
  rw [hyperplaneCollarLimit_def]; split_ifs
  exact hex.choose_spec.1

/-- Lower half-space collar weak-* convergence to `hyperplaneCollarLimit` for
$t \notin \mathcal{N}_{i,\mu}$. -/
theorem tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t))
      (hyperplaneCollarLimit Ω μ i t) := by
  classical
  have hex := (notMem_badHyperplaneSetMu_iff.mp ht).2
  rw [hyperplaneCollarLimit_def]; split_ifs
  exact hex.choose_spec.2

/-- Uniqueness of `hyperplaneCollarLimit` from upper half-space collar convergence on open `Ω`. -/
theorem hyperplaneCollarLimit_eq_of_tendstoWeakStarOn_pos {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ ν : Measure (Euc (Fin n))} {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i)
    (hν : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i t)) ν) :
    hyperplaneCollarLimit Ω μ i t = ν :=
  tendstoWeakStarOn_unique hΩ (tendstoWeakStarOn_coordHalfSpacePos_of_notMem ht) hν

/-- Uniqueness of `hyperplaneCollarLimit` from lower half-space collar convergence on open `Ω`. -/
theorem hyperplaneCollarLimit_eq_of_tendstoWeakStarOn_neg {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ ν : Measure (Euc (Fin n))} {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i)
    (hν : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i t)) ν) :
    hyperplaneCollarLimit Ω μ i t = ν :=
  tendstoWeakStarOn_unique hΩ (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem ht) hν

/-- Concentration of `extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t)` on
`Ω ∩ coordHyperplane i t`. -/
@[simp] theorem isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpacePos
    (Ω : Set (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (i : Fin n) (t : ℝ) :
    IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t))
      (Ω ∩ coordHyperplane i t) := by
  simpa [frontier_coordHalfSpacePos] using
    isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t)

/-- Concentration of `extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i t)` on
`Ω ∩ coordHyperplane i t`. -/
@[simp] theorem isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpaceNeg
    (Ω : Set (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (i : Fin n) (t : ℝ) :
    IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i t))
      (Ω ∩ coordHyperplane i t) := by
  simpa [frontier_coordHalfSpaceNeg] using
    isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i t)

/-- Total-variation bound for `extendedCauchyFluxMeasure` on an upper coordinate half-space
($t \notin \mathcal{N}_{i,\mu}$). -/
theorem variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t)).variation ≤
      hyperplaneCollarLimit Ω μ i t :=
  variation_extendedCauchyFluxMeasure_le hℱ (isOpen_coordHalfSpacePos i t)
    (tendstoWeakStarOn_coordHalfSpacePos_of_notMem ht)

/-- Total-variation bound for `extendedCauchyFluxMeasure` on a lower coordinate half-space
($t \notin \mathcal{N}_{i,\mu}$). -/
theorem variation_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i t)).variation ≤
      hyperplaneCollarLimit Ω μ i t :=
  variation_extendedCauchyFluxMeasure_le hℱ (isOpen_coordHalfSpaceNeg i t)
    (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem ht)

/-- Pointwise Borel bound for `extendedCauchyFluxMeasure` on an upper coordinate half-space
($t \notin \mathcal{N}_{i,\mu}$). -/
theorem abs_extendedCauchyFluxMeasure_coordHalfSpacePos_le {Ω S : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t) S| ≤
      (hyperplaneCollarLimit Ω μ i t S).toReal :=
  abs_extendedCauchyFluxMeasure_apply_le hℱ (isOpen_coordHalfSpacePos i t)
    (tendstoWeakStarOn_coordHalfSpacePos_of_notMem ht)

/-- Pointwise Borel bound for `extendedCauchyFluxMeasure` on a lower coordinate half-space
($t \notin \mathcal{N}_{i,\mu}$). -/
theorem abs_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le {Ω S : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {i : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetMu Ω μ i) :
    |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i t) S| ≤
      (hyperplaneCollarLimit Ω μ i t S).toReal :=
  abs_extendedCauchyFluxMeasure_apply_le hℱ (isOpen_coordHalfSpaceNeg i t)
    (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem ht)

private lemma exists_measurable_hyperplaneCollarLimit_rep {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) (M : ℕ) :
    ∃ μAc : ℝ → Measure (Euc (Fin n)),
      (∀ r, IsFiniteMeasure (μAc r)) ∧ Measurable μAc ∧
      (∀ B, MeasurableSet B → ∫⁻ r in Ioi (0 : ℝ), μAc r B ∂volume ≤ μ B) ∧
      ∀ᵐ s ∂(volume : Measure ℝ), -(M : ℝ) < s →
        s ∉ badHyperplaneSetMu Ω μ i ∧ hyperplaneCollarLimit Ω μ i s = μAc (s + (M : ℝ)) := by
  let U : Set (Euc (Fin n)) := coordHalfSpacePos i (-(M : ℝ))
  let e : Euc (Fin n) := EuclideanSpace.single i 1
  have hU : IsOpen U := isOpen_coordHalfSpacePos i (-(M : ℝ))
  have hU_ne : U.Nonempty := ⟨(-(M : ℝ) + 1) • e, by simp [U, e]⟩
  have hU_univ : U ≠ Set.univ := fun huniv ↦ by
    have hmem : (-(M : ℝ) - 1) • e ∈ U := huniv ▸ Set.mem_univ _
    simp [U, e] at hmem; linarith
  obtain ⟨τSing, μAc, μSing, _, _, hτ_sing, _, _, hfin, hmeas, hconc, _, hset, hint⟩ :=
    exists_nonneg_levelSetDisintegration_decomp hU hU_ne hU_univ (μ.restrict U)
      (isMeasureConcentratedOn_restrict_self μ hU.measurableSet)
  have hae := (ae_restrict_iff' measurableSet_Ioi).mp
    (ae_tendstoWeakStarOn_parallelSet_of_disintegration hΩ hμΩ hU hU_ne hU_univ
      hτ_sing hfin hmeas hconc hset hint)
  refine ⟨μAc, fun r ↦ (hfin r).1,
    Measure.measurable_of_measurable_coe μAc (fun B hB ↦ (hmeas B hB).1),
    fun B hB ↦ le_self_add.trans ((hset B hB).symm.trans_le (Measure.restrict_le_self B)), ?_⟩
  filter_upwards [(measurePreserving_add_right volume (M : ℝ)).quasiMeasurePreserving.ae hae]
    with s hs hsM
  obtain ⟨_, _, hpos_Ω, _, _, _, hmin_Ω, hnull_s, -⟩ := hs (mem_Ioi.mpr (by linarith))
  have hpar_eq : parallelSet U (s + (M : ℝ)) = coordHalfSpacePos i s := by simp [U]
  have hcompl_eq : (closure (parallelSet U (s + (M : ℝ))))ᶜ = coordHalfSpaceNeg i s := by simp [U]
  have hneg_col_eq : ∀ ε : ℝ, collarScaledMeasure Ω μ (coordHalfSpaceNeg i s) ε =
      ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ (parallelSet U (s + (M : ℝ) - ε) \
        closure (parallelSet U (s + (M : ℝ))))) := fun ε ↦ by
    rw [← hcompl_eq, collarScaledMeasure_def,
      exteriorCollar_parallelSet_coordHalfSpacePos_eq i (-(M : ℝ)) (s + (M : ℝ)) ε]
  rw [hpar_eq, frontier_coordHalfSpacePos] at hnull_s; rw [hpar_eq] at hpos_Ω
  have hneg_Ω : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i s))
      (μAc (s + (M : ℝ))) := by simpa [funext hneg_col_eq] using hmin_Ω
  have hnotMem : s ∉ badHyperplaneSetMu Ω μ i :=
    notMem_badHyperplaneSetMu_iff.mpr ⟨hnull_s, μAc (s + (M : ℝ)), hpos_Ω, hneg_Ω⟩
  exact ⟨hnotMem, hyperplaneCollarLimit_eq_of_tendstoWeakStarOn_pos hΩ hnotMem hpos_Ω⟩

/-- A Borel null superset of `badHyperplaneSetMu Ω μ i` together with a measurable finite-measure
representation `νRep` coinciding with `hyperplaneCollarLimit Ω μ i` outside that null set. -/
theorem exists_measurable_badHyperplane_superset {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) :
    ∃ (N : Set ℝ) (νRep : ℝ → Measure (Euc (Fin n))),
      MeasurableSet N ∧ volume N = 0 ∧ badHyperplaneSetMu Ω μ i ⊆ N ∧
      (∀ s, IsFiniteMeasure (νRep s)) ∧ Measurable νRep ∧
      ∀ s, s ∉ N → hyperplaneCollarLimit Ω μ i s = νRep s := by
  choose μAc hfin hμAc_m _ haeM using exists_measurable_hyperplaneCollarLimit_rep hΩ hμΩ i
  let EM : ℕ → Set ℝ := fun M ↦ toMeasurable volume
    {s : ℝ | -(M : ℝ) < s ∧ ¬ (s ∉ badHyperplaneSetMu Ω μ i ∧
      hyperplaneCollarLimit Ω μ i s = μAc M (s + (M : ℝ)))}
  have hEM_null (M : ℕ) : volume (EM M) = 0 := by
    rw [measure_toMeasurable, ← compl_mem_ae_iff]
    filter_upwards [haeM M] with s hs ⟨hsM, hbad⟩ using hbad (hs hsM)
  let M₀ : ℝ → ℕ := fun s ↦ ⌈-s⌉₊ + 1
  have hM₀_meas : Measurable M₀ := (Measurable.nat_ceil measurable_neg).add_const 1
  let νRep : ℝ → Measure (Euc (Fin n)) := fun s ↦ μAc (M₀ s) (s + (M₀ s : ℝ))
  have hνRep_m : Measurable νRep := by
    refine Measure.measurable_of_measurable_coe νRep fun B hB ↦ ?_
    have heq : (fun s : ℝ ↦ νRep s B) = fun s ↦ ∑' M : ℕ,
        ({t : ℝ | M₀ t = M}).indicator (fun t ↦ μAc M (t + (M : ℝ)) B) s := by
      ext s; rw [tsum_eq_single (M₀ s)]
      · simp [νRep]
      · intro M hne
        exact Set.indicator_of_notMem (fun (h : M₀ s = M) ↦ hne h.symm) _
    rw [heq]
    exact Measurable.tsum fun M ↦ (((Measure.measurable_coe hB).comp (hμAc_m M)).comp
      (measurable_id.add_const (M : ℝ))).indicator (hM₀_meas (measurableSet_singleton M))
  refine ⟨toMeasurable volume (badHyperplaneSetMu Ω μ i) ∪ ⋃ M : ℕ, EM M, νRep,
    (measurableSet_toMeasurable _ _).union
      (MeasurableSet.iUnion fun _ ↦ measurableSet_toMeasurable _ _),
    measure_union_null ((measure_toMeasurable _).trans (volume_badHyperplaneSetMu hΩ hμΩ i))
      (measure_iUnion_null hEM_null),
    (subset_toMeasurable _ _).trans subset_union_left,
    fun s ↦ hfin (M₀ s) _, hνRep_m, fun s hsN ↦ ?_⟩
  have hlt : -(M₀ s : ℝ) < s := by dsimp [M₀]; push_cast; linarith [Nat.le_ceil (-s)]
  have hs_good : ¬ (-(M₀ s : ℝ) < s ∧ ¬ (s ∉ badHyperplaneSetMu Ω μ i ∧
      hyperplaneCollarLimit Ω μ i s = μAc (M₀ s) (s + (M₀ s : ℝ)))) :=
    fun hbad ↦ hsN (Or.inr (mem_iUnion.mpr ⟨M₀ s, subset_toMeasurable _ _ hbad⟩))
  push Not at hs_good; exact (hs_good hlt).2

/-- For any Borel set `B`, `t ↦ hyperplaneCollarLimit Ω μ i t B` is Lebesgue a.e. measurable. -/
theorem aemeasurable_hyperplaneCollarLimit_apply {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    AEMeasurable (fun t : ℝ ↦ hyperplaneCollarLimit Ω μ i t B) volume := by
  obtain ⟨_, νRep, _, hN_null, _, _, hν_m, hν_eq⟩ :=
    exists_measurable_badHyperplane_superset hΩ hμΩ i
  refine ((Measure.measurable_coe hB).comp hν_m).aemeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with t ht
  exact congrArg (· B) (hν_eq t ht).symm

/-- **Disintegration upper bound on coordinate hyperplanes**: for any Borel set `B`,
$\int_{\mathbb{R}}^- \mu_{H_{i,+}^t}^{n-1}(B)\,\mathrm{d}t \le \mu(B)$. -/
theorem lintegral_hyperplaneCollarLimit_le {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    ∫⁻ t : ℝ, hyperplaneCollarLimit Ω μ i t B ∂volume ≤ μ B := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ hyperplaneCollarLimit Ω μ i t B
  have hper_M (M : ℕ) : ∫⁻ t in Ioi (-(M : ℝ)), f t ∂volume ≤ μ B := by
    obtain ⟨μAc, _, _, hbound, hae⟩ := exists_measurable_hyperplaneCollarLimit_rep hΩ hμΩ i M
    have hcongr : ∀ᵐ s ∂(volume.restrict (Ioi (-(M : ℝ)))), f s = μAc (s + (M : ℝ)) B := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with s hs hsM using congrArg (· B) (hs hsM).2
    rw [lintegral_congr_ae hcongr]
    have hind : (fun s : ℝ ↦ (Ioi (-(M : ℝ))).indicator (fun t ↦ μAc (t + (M : ℝ)) B) s) =
        fun s ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ μAc r B) (s + (M : ℝ)) := by
      ext s; by_cases hs : s ∈ Ioi (-(M : ℝ))
      · have hs' : s + (M : ℝ) ∈ Ioi (0 : ℝ) := by simp at hs ⊢; linarith
        simp [hs, hs']
      · have hs' : s + (M : ℝ) ∉ Ioi (0 : ℝ) := by simp at hs ⊢; linarith
        simp [hs, hs']
    have heq : ∫⁻ s in Ioi (-(M : ℝ)), μAc (s + (M : ℝ)) B ∂volume =
        ∫⁻ r in Ioi (0 : ℝ), μAc r B ∂volume := by
      conv_lhs => rw [← lintegral_indicator measurableSet_Ioi, hind]
      conv_rhs => rw [← lintegral_indicator measurableSet_Ioi]
      exact (measurePreserving_add_right volume (M : ℝ)).lintegral_comp_emb
        (MeasurableEquiv.addRight (M : ℝ)).measurableEmbedding
        ((Ioi (0 : ℝ)).indicator fun r ↦ μAc r B)
    exact heq.trans_le (hbound B hB)
  have hsup : (fun t ↦ ⨆ M : ℕ, (Ioi (-(M : ℝ))).indicator f t) = f := by
    ext t; obtain ⟨M₀, hM₀⟩ := exists_nat_gt (-t)
    exact le_antisymm (iSup_le fun M ↦ Set.indicator_le_self _ f t)
      (le_iSup_of_le M₀ (by rw [Set.indicator_of_mem (mem_Ioi.mpr (by linarith))]))
  have hae_meas := aemeasurable_hyperplaneCollarLimit_apply hΩ hμΩ i hB
  change ∫⁻ t : ℝ, f t ∂volume ≤ μ B
  rw [← hsup, lintegral_iSup' (fun M ↦ hae_meas.indicator measurableSet_Ioi)
    (ae_of_all _ fun t M₁ M₂ hle ↦ Set.indicator_le_indicator_of_subset
      (fun s hs ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hs, (Nat.cast_le.mpr hle : (M₁ : ℝ) ≤ M₂)]))
      (fun _ ↦ bot_le) t)]
  exact iSup_le fun M ↦ (lintegral_indicator measurableSet_Ioi f).trans_le (hper_M M)

/-- Real-valued Lebesgue integrability of `t ↦ (hyperplaneCollarLimit Ω μ i t B).toReal`. -/
theorem integrable_hyperplaneCollarLimit_toReal {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    Integrable (fun t : ℝ ↦ (hyperplaneCollarLimit Ω μ i t B).toReal) volume :=
  ⟨(aemeasurable_hyperplaneCollarLimit_apply hΩ hμΩ i hB).ennreal_toReal.aestronglyMeasurable,
    (lintegral_mono fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le).trans_lt
      ((lintegral_hyperplaneCollarLimit_le hΩ hμΩ i hB).trans_lt (measure_lt_top μ B))⟩

/-- Real-valued integral upper bound
$\int_{\mathbb{R}} (\mu_{H_{i,+}^t}^{n-1}(B)).\mathrm{toReal}\,\mathrm{d}t \le
(\mu B).\mathrm{toReal}$. -/
theorem integral_hyperplaneCollarLimit_toReal_le {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    ∫ t : ℝ, (hyperplaneCollarLimit Ω μ i t B).toReal ∂volume ≤ (μ B).toReal := by
  have hint := integrable_hyperplaneCollarLimit_toReal hΩ hμΩ i hB
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_mono (measure_ne_top μ B)
    ((lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans
      (lintegral_hyperplaneCollarLimit_le hΩ hμΩ i hB))

/-- If a Borel set `B` satisfies `μ B = 0`, then `hyperplaneCollarLimit Ω μ i t B = 0` for
Lebesgue-a.e. `t ∈ ℝ`. -/
theorem ae_hyperplaneCollarLimit_eq_zero_of_measure_eq_zero {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) (hμB : μ B = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), hyperplaneCollarLimit Ω μ i t B = 0 :=
  (lintegral_eq_zero_iff' (aemeasurable_hyperplaneCollarLimit_apply hΩ hμΩ i hB)).mp
    (nonpos_iff_eq_zero.mp ((lintegral_hyperplaneCollarLimit_le hΩ hμΩ i hB).trans_eq hμB))

/-- Exceptional parameter set $\mathcal{M}_{i,\sigma} = \{t \in \mathbb{R} :
|\sigma|(\partial H_{i,+}^t) \neq 0\}$ of coordinate hyperplanes carrying nonzero `σ`-variation. -/
def badHyperplaneSetSigma (σ : SignM n) (i : Fin n) : Set ℝ :=
  {t : ℝ | σ.variation (coordHyperplane i t) ≠ 0}

theorem badHyperplaneSetSigma_def (σ : SignM n) (i : Fin n) :
    badHyperplaneSetSigma σ i = {t : ℝ | σ.variation (coordHyperplane i t) ≠ 0} := (rfl)

@[simp, grind =] theorem mem_badHyperplaneSetSigma {σ : SignM n} {i : Fin n} {t : ℝ} :
    t ∈ badHyperplaneSetSigma σ i ↔ σ.variation (coordHyperplane i t) ≠ 0 := Iff.rfl

@[grind =] theorem notMem_badHyperplaneSetSigma_iff {σ : SignM n} {i : Fin n} {t : ℝ} :
    t ∉ badHyperplaneSetSigma σ i ↔ σ.variation (coordHyperplane i t) = 0 := not_not

/-- `badHyperplaneSetSigma σ i` is at most countable. -/
theorem countable_badHyperplaneSetSigma (σ : SignM n) (i : Fin n) :
    (badHyperplaneSetSigma σ i).Countable :=
  countable_coordHyperplane_measure_ne_zero σ.variation i

/-- `badHyperplaneSetSigma σ i` has Lebesgue measure zero. -/
theorem volume_badHyperplaneSetSigma (σ : SignM n) (i : Fin n) :
    volume (badHyperplaneSetSigma σ i) = 0 :=
  volume_coordHyperplane_measure_ne_zero σ.variation i

/-- When $t \notin \mathcal{M}_{i,\sigma}$, every Borel subset of `coordHyperplane i t` has zero
`σ`-measure. -/
theorem apply_eq_zero_of_subset_coordHyperplane_of_notMem {σ : SignM n} {i : Fin n} {t : ℝ}
    (ht : t ∉ badHyperplaneSetSigma σ i) {B : Set (Euc (Fin n))} (hB : MeasurableSet B)
    (hsub : B ⊆ coordHyperplane i t) :
    σ B = 0 :=
  (VectorMeasure.variation_apply_eq_zero (measurableSet_coordHyperplane i t)).mp
    (notMem_badHyperplaneSetSigma_iff.mp ht) B hsub hB

end GoodHyperplanes

/-! ### 2. Lemma 7.10: Strong adaptedness and collar weak-* limits on good cubes -/

section GoodCubeCollarLimits

variable {n : ℕ}

/-- Condition `\eqref{eq:corner_small}` ($\mu_{H_{i,+}^{a_i}}^{n-1}(\partial^2 Q) =
\mu_{H_{i,-}^{b_i}}^{n-1}(\partial^2 Q) = 0$ for all $i$) ensuring that face collar limits place
zero mass on the cube $2$-skeleton `cubeTwoSkeleton a b`. -/
def HasNullCubeTwoSkeleton (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (a b : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    hyperplaneCollarLimit Ω μ i (a i) (cubeTwoSkeleton a b) = 0 ∧
    hyperplaneCollarLimit Ω μ i (b i) (cubeTwoSkeleton a b) = 0

theorem hasNullCubeTwoSkeleton_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (a b : Fin n → ℝ) :
    HasNullCubeTwoSkeleton Ω μ a b =
      (∀ i : Fin n,
        hyperplaneCollarLimit Ω μ i (a i) (cubeTwoSkeleton a b) = 0 ∧
        hyperplaneCollarLimit Ω μ i (b i) (cubeTwoSkeleton a b) = 0) := (rfl)

@[simp, grind =] theorem hasNullCubeTwoSkeleton_iff {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {a b : Fin n → ℝ} :
    HasNullCubeTwoSkeleton Ω μ a b ↔
      ∀ i : Fin n,
        hyperplaneCollarLimit Ω μ i (a i) (cubeTwoSkeleton a b) = 0 ∧
        hyperplaneCollarLimit Ω μ i (b i) (cubeTwoSkeleton a b) = 0 := Iff.rfl

/-- Surface collar limit measure $\mu_Q^{n-1}$ of an open coordinate cube $Q = Q(a, b)$, given by
the sum of its $2n$ coordinate-face restrictions of `hyperplaneCollarLimit`. -/
noncomputable def cubeCollarLimit (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (a b : Fin n → ℝ) : Measure (Euc (Fin n)) :=
  ∑ i : Fin n,
    ((hyperplaneCollarLimit Ω μ i (a i)).restrict
        (frontier (openCube a b) ∩ coordHyperplane i (a i)) +
      (hyperplaneCollarLimit Ω μ i (b i)).restrict
        (frontier (openCube a b) ∩ coordHyperplane i (b i)))

theorem cubeCollarLimit_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (a b : Fin n → ℝ) :
    cubeCollarLimit Ω μ a b = ∑ i : Fin n,
      ((hyperplaneCollarLimit Ω μ i (a i)).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (a i)) +
        (hyperplaneCollarLimit Ω μ i (b i)).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (b i))) := (rfl)

/-- `cubeCollarLimit Ω μ a b` is always a finite Borel measure. -/
instance instIsFiniteMeasureCubeCollarLimit (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (a b : Fin n → ℝ) : IsFiniteMeasure (cubeCollarLimit Ω μ a b) := by
  rw [cubeCollarLimit_def]; infer_instance

private lemma measure_finset_sum_eval {ι : Type*} (s : Finset ι) (ν : ι → Measure (Euc (Fin n)))
    (B : Set (Euc (Fin n))) : (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, ih, Finset.sum_insert hat]

/-- `cubeCollarLimit Ω μ a b` is always concentrated on `frontier (openCube a b)`. -/
theorem isMeasureConcentratedOn_cubeCollarLimit (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (a b : Fin n → ℝ) :
    IsMeasureConcentratedOn (cubeCollarLimit Ω μ a b) (frontier (openCube a b)) := by
  rw [isMeasureConcentratedOn_iff, cubeCollarLimit_def, measure_finset_sum_eval]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfr : MeasurableSet (frontier (openCube a b)) := isClosed_frontier.measurableSet
  have hemp (t : ℝ) :
      (frontier (openCube a b))ᶜ ∩ (frontier (openCube a b) ∩ coordHyperplane i t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨hn, h, _⟩ ↦ hn h
  simp [Measure.restrict_apply hfr.compl, hemp]

/-- Under `HasNullCubeTwoSkeleton Ω μ a b`, `cubeCollarLimit Ω μ a b` assigns zero measure to
`cubeTwoSkeleton a b`. -/
theorem cubeCollarLimit_cubeTwoSkeleton {Ω : Set (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {a b : Fin n → ℝ} (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    cubeCollarLimit Ω μ a b (cubeTwoSkeleton a b) = 0 := by
  rw [cubeCollarLimit_def, measure_finset_sum_eval]
  exact Finset.sum_eq_zero fun i _ ↦ add_eq_zero.mpr
    ⟨nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (hskel i).1),
     nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (hskel i).2)⟩

private lemma cubeCollarLimit_restrict_coordHyperplane_side {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {a b : Fin n → ℝ} (hab : ∀ j : Fin n, a j < b j)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (i : Fin n) (side : Bool) :
    (cubeCollarLimit Ω μ a b).restrict
        (coordHyperplane i (if side then b i else a i) ∩ frontier (openCube a b)) =
      (hyperplaneCollarLimit Ω μ i (if side then b i else a i)).restrict
        (coordHyperplane i (if side then b i else a i) ∩ frontier (openCube a b)) := by
  let c : ℝ := if side then b i else a i
  let c' : ℝ := if side then a i else b i
  have hcc' : c ≠ c' := by cases side <;> [exact (hab i).ne; exact (hab i).ne']
  have hF_meas : MeasurableSet (coordHyperplane i c ∩ frontier (openCube a b)) :=
    (measurableSet_coordHyperplane i c).inter isClosed_frontier.measurableSet
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB, cubeCollarLimit_def,
    measure_finset_sum_eval, Finset.sum_eq_single i]
  · rw [add_apply, Measure.restrict_apply (hB.inter hF_meas),
      Measure.restrict_apply (hB.inter hF_meas)]
    have heq : B ∩ (coordHyperplane i c ∩ frontier (openCube a b)) ∩
        (frontier (openCube a b) ∩ coordHyperplane i c) =
        B ∩ (coordHyperplane i c ∩ frontier (openCube a b)) := by
      ext x; simp only [mem_inter_iff]; tauto
    have hemp : B ∩ (coordHyperplane i c ∩ frontier (openCube a b)) ∩
        (frontier (openCube a b) ∩ coordHyperplane i c') = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨_, hxc, _⟩, _, hxc'⟩ ↦
        Set.disjoint_left.mp (disjoint_coordHyperplane_of_ne i hcc') hxc hxc'
    cases side <;> simp only [↓reduceIte, Bool.false_eq_true, c, c'] at heq hemp ⊢
    · rw [heq, hemp, measure_empty, add_zero]
    · rw [heq, hemp, measure_empty, zero_add]
  · intro j _ hji
    rw [add_apply, Measure.restrict_apply (hB.inter hF_meas),
      Measure.restrict_apply (hB.inter hF_meas)]
    have hsub_skel (d : ℝ) (hd : d = a j ∨ d = b j) :
        B ∩ (coordHyperplane i c ∩ frontier (openCube a b)) ∩
          (frontier (openCube a b) ∩ coordHyperplane j d) ⊆ cubeTwoSkeleton a b := by
      rintro x ⟨⟨_, hxi, hxfr⟩, _, hxj⟩
      rw [frontier_openCube hab] at hxfr; rw [mem_coordHyperplane] at hxi hxj
      exact mem_cubeTwoSkeleton.mpr ⟨hxfr.1, i, j, hji.symm,
        (by cases side <;> [left; right] <;> exact hxi),
        hd.imp (fun h ↦ hxj.trans h) (fun h ↦ hxj.trans h)⟩
    rw [measure_mono_null (hsub_skel (a j) (Or.inl rfl)) (hskel j).1,
      measure_mono_null (hsub_skel (b j) (Or.inr rfl)) (hskel j).2, add_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Lower-face restriction identity (`\eqref{eq:cube_eta_bound}`, line 2977):
$\mu_Q^{n-1} \mathbin{\llcorner} (\partial H_{i,+}^{a_i} \cap \partial Q) =
\mu_{H_{i,+}^{a_i}}^{n-1} \mathbin{\llcorner} (\partial H_{i,+}^{a_i} \cap \partial Q)$. -/
theorem cubeCollarLimit_restrict_coordHyperplane_lower {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {a b : Fin n → ℝ} (hab : ∀ j : Fin n, a j < b j)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (i : Fin n) :
    (cubeCollarLimit Ω μ a b).restrict (coordHyperplane i (a i) ∩ frontier (openCube a b)) =
      (hyperplaneCollarLimit Ω μ i (a i)).restrict
        (coordHyperplane i (a i) ∩ frontier (openCube a b)) :=
  cubeCollarLimit_restrict_coordHyperplane_side hab hskel i false

/-- Upper-face restriction identity (`\eqref{eq:cube_eta_bound}`, line 2979):
$\mu_Q^{n-1} \mathbin{\llcorner} (\partial H_{i,-}^{b_i} \cap \partial Q) =
\mu_{H_{i,-}^{b_i}}^{n-1} \mathbin{\llcorner} (\partial H_{i,-}^{b_i} \cap \partial Q)$. -/
theorem cubeCollarLimit_restrict_coordHyperplane_upper {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {a b : Fin n → ℝ} (hab : ∀ j : Fin n, a j < b j)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (i : Fin n) :
    (cubeCollarLimit Ω μ a b).restrict (coordHyperplane i (b i) ∩ frontier (openCube a b)) =
      (hyperplaneCollarLimit Ω μ i (b i)).restrict
        (coordHyperplane i (b i) ∩ frontier (openCube a b)) :=
  cubeCollarLimit_restrict_coordHyperplane_side hab hskel i true

private lemma open_inter_closure_eq_of_inter_eq' {O X Y : Set (Euc (Fin n))} (hO : IsOpen O)
    (heq : O ∩ X = O ∩ Y) : O ∩ closure X = O ∩ closure Y :=
  have h {A B : Set (Euc (Fin n))} (hab : O ∩ A = O ∩ B) : O ∩ closure A ⊆ O ∩ closure B :=
    fun _ ⟨hxO, hxcl⟩ ↦ ⟨hxO,
      closure_mono Set.inter_subset_right (hab ▸ hO.inter_closure ⟨hxO, hxcl⟩)⟩
  Subset.antisymm (h heq) (h heq.symm)

private lemma collarWeakStarLimit_restrict_open_eq {Ω U V C : Set (Euc (Fin n))}
    {μ νU νV : Measure (Euc (Fin n))} (hU : IsOpen U) (hV : IsOpen V) (hC : IsOpen C)
    (hCΩ : C ⊆ Ω) (heq : C ∩ U = C ∩ V) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hlimU : TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U (ε k)) νU)
    (hlimV : TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ V (ε k)) νV) :
    νU.restrict C = νV.restrict C := by
  let _ := hlimU.isFiniteMeasure; let _ := hlimV.isFiniteMeasure
  have hint_eq (φ : Euc (Fin n) → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ C) : ∫ x, φ x ∂νU = ∫ x, φ x ∂νV := by
    obtain ⟨δ, hδ_pos, hthick⟩ := hc.isCompact.exists_thickening_subset_open hC hs
    let r : ℝ := δ / 3; have hr_pos : 0 < r := by dsimp [r]; positivity
    let O : Set (Euc (Fin n)) := Metric.thickening r (tsupport φ)
    have hO_sub_C : O ⊆ C :=
      (Metric.thickening_mono (by dsimp [r]; linarith) (tsupport φ)).trans hthick
    have hpar_eq {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < r) :
        O ∩ parallelSet U s = O ∩ parallelSet V s := by
      have hdir {A B : Set (Euc (Fin n))} (hA : IsOpen A) (hB : IsOpen B)
          (hAB : C ∩ A = C ∩ B) : O ∩ parallelSet A s ⊆ O ∩ parallelSet B s := by
        rintro y ⟨hyO, hy_par⟩
        rw [parallelSet_of_pos A hs_pos] at hy_par; obtain ⟨hyA, hdA⟩ := hy_par
        rw [infEDist_frontier_eq_infEDist_compl hA hyA] at hdA
        have hyB : y ∈ B := ((hAB ▸ ⟨hO_sub_C hyO, hyA⟩ : y ∈ C ∩ B)).2
        refine ⟨hyO, (parallelSet_of_pos B hs_pos).symm ▸ ⟨hyB, ?_⟩⟩
        rw [infEDist_frontier_eq_infEDist_compl hB hyB]
        refine (lt_min hdA ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hs_lt)).trans_le
          (le_iInf₂ fun z hzB ↦ ?_)
        by_cases hzC : z ∈ C
        · exact (min_le_left _ _).trans
            (Metric.infEDist_le_edist_of_mem fun hzA ↦ hzB ((hAB ▸ ⟨hzC, hzA⟩ : z ∈ C ∩ B)).2)
        · obtain ⟨p, hp, hyp⟩ := Metric.mem_thickening_iff.mp hyO
          have hge : 2 * r ≤ dist y z := by
            by_contra! hlt
            exact hzC (hthick (Metric.mem_thickening_iff.mpr ⟨p, hp, by
              dsimp [r] at hyp hlt; linarith [dist_triangle z y p, dist_comm y z]⟩))
          exact (min_le_right _ _).trans
            ((ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (edist_dist y z).symm)
      exact Subset.antisymm (hdir hU hV heq) (hdir hV hU heq.symm)
    have hev : ∀ᶠ k in atTop, ∫ x, φ x ∂(collarScaledMeasure Ω μ U (ε k)) =
        ∫ x, φ x ∂(collarScaledMeasure Ω μ V (ε k)) := by
      filter_upwards [(tendsto_order.mp hε_lim).2 r hr_pos] with k hk_lt
      have hcl_eq :=
        open_inter_closure_eq_of_inter_eq' Metric.isOpen_thickening (hpar_eq (hε_pos k) hk_lt)
      have hOUV : O ∩ U = O ∩ V := by
        have h := congrArg (O ∩ ·) heq
        rwa [← inter_assoc, ← inter_assoc, inter_eq_left.mpr hO_sub_C] at h
      have hcol_O : O ∩ (Ω ∩ (U \ closure (parallelSet U (ε k)))) =
          O ∩ (Ω ∩ (V \ closure (parallelSet V (ε k)))) := by
        ext x; constructor <;> rintro ⟨hxO, hxΩ, hx1, hx2⟩
        · exact ⟨hxO, hxΩ, ((hOUV ▸ ⟨hxO, hx1⟩ : x ∈ O ∩ V)).2,
            fun hcl ↦ hx2 ((hcl_eq.symm ▸ ⟨hxO, hcl⟩ : x ∈ O ∩ _)).2⟩
        · exact ⟨hxO, hxΩ, ((hOUV.symm ▸ ⟨hxO, hx1⟩ : x ∈ O ∩ U)).2,
            fun hcl ↦ hx2 ((hcl_eq ▸ ⟨hxO, hcl⟩ : x ∈ O ∩ _)).2⟩
      have h1 (S : Set (Euc (Fin n))) :
          ∫ x in Ω ∩ S, φ x ∂μ = ∫ x in O ∩ (Ω ∩ S), φ x ∂μ := by
        rw [← Measure.restrict_restrict Metric.isOpen_thickening.measurableSet,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hx (Metric.self_subset_thickening hr_pos (tsupport φ) hm)]
      rw [collarScaledMeasure_def, collarScaledMeasure_def, integral_smul_measure,
        integral_smul_measure, h1, h1 (V \ _), hcol_O]
    exact tendsto_nhds_unique (hlimU.tendsto_integral hφ hc (hs.trans hCΩ))
      ((hlimV.tendsto_integral hφ hc (hs.trans hCΩ)).congr' (hev.mono fun _ hk ↦ hk.symm))
  have hle_dir (m₁ m₂ : Measure (Euc (Fin n))) (_ : IsFiniteMeasure m₁) (_ : IsFiniteMeasure m₂)
      (h : ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ C →
        ∫ x, φ x ∂m₁ = ∫ x, φ x ∂m₂) :
      m₁.restrict C ≤ m₂.restrict C :=
    measure_le_restrict_of_forall_nonneg_integral_le hC
      (isMeasureConcentratedOn_restrict_self m₁ hC.measurableSet) fun φ hφ hc hs _ ↦ by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hs hm), h φ hφ hc hs]
  exact le_antisymm (hle_dir νU νV inferInstance inferInstance hint_eq)
    (hle_dir νV νU inferInstance inferInstance fun φ hφ hc hs ↦ (hint_eq φ hφ hc hs).symm)

private lemma tendstoWeakStarOn_nhdsWithin_of_unique_isCollarWeakStarLimit
    {Ω U : Set (Euc (Fin n))} {μ ν₀ : Measure (Euc (Fin n))}
    [IsFiniteMeasure ν₀] (hν₀_conc : IsMeasureConcentratedOn ν₀ Ω)
    (hU_str : U ∈ globalStrongAdaptedOpenClass Ω μ)
    (huniq : ∀ ν, IsCollarWeakStarLimit Ω μ U ν → ν = ν₀) :
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν₀ := by
  refine tendstoWeakStarOn_iff.mpr ⟨hν₀_conc, inferInstance, fun φ hφ hc hsupp ↦ ?_⟩
  obtain ⟨hU_open, hU_ls⟩ := mem_globalStrongAdaptedOpenClass.mp hU_str
  have hU_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, collarScaledMeasure Ω μ U s Set.univ ≤
      collarLimSup (μ.restrict Ω) U + 1 := by
    have hlt : Filter.limsup
        (fun s : ℝ ↦ ENNReal.ofReal s⁻¹ * (μ.restrict Ω) (U \ closure (parallelSet U s)))
        (𝓝[>] 0) < collarLimSup (μ.restrict Ω) U + 1 :=
      (collarLimSup_eq_limsup_sdiff_closure_parallelSet _ _).symm ▸
        ENNReal.lt_add_right
          (by rw [← collarLimSup_eq_limsup_sdiff_closure_parallelSet]; exact hU_ls.ne) one_ne_zero
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)] with s hs
      using (collarScaledMeasure_univ Ω μ hU_open s).trans_le hs.le
  refine Filter.tendsto_of_subseq_tendsto fun ε hε_nhds ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((hε_nhds.eventually self_mem_nhdsWithin).and (hε_nhds.eventually hU_ev))
  let r : ℕ → ℝ := fun k ↦ ε (k + K₀)
  obtain ⟨ψ, lam, hψ_mono, _, _, hweak⟩ :=
    exists_subseq_tendstoWeakStarOn Ω (fun k ↦ collarScaledMeasure Ω μ U (r k))
      (ENNReal.add_lt_top.mpr ⟨hU_ls, ENNReal.one_lt_top⟩)
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2)
  have hlam_eq : lam = ν₀ := huniq lam (isCollarWeakStarLimit_iff.mpr
    ⟨fun k ↦ r (ψ k), fun k ↦ (hK₀ (ψ k + K₀) (Nat.le_add_left K₀ (ψ k))).1,
      ((hε_nhds.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat K₀)).comp
        hψ_mono.tendsto_atTop, hweak⟩)
  subst hlam_eq
  exact ⟨fun k ↦ ψ k + K₀, hweak.tendsto_integral hφ hc hsupp⟩

private lemma biInter_mem_globalStrongAdaptedOpenClass {ι : Type*} {s : Finset ι}
    {W : Set (Euc (Fin n))} {μ : Measure (Euc (Fin n))} {U : ι → Set (Euc (Fin n))}
    (hU : ∀ i ∈ s, U i ∈ globalStrongAdaptedOpenClass W μ) :
    (⋂ i ∈ s, U i) ∈ globalStrongAdaptedOpenClass W μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [mem_globalStrongAdaptedOpenClass]
  | insert a t hat ih =>
    rw [Finset.set_biInter_insert]
    exact inter_mem_globalStrongAdaptedOpenClass (hU a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

private lemma biUnion_mem_globalStrongAdaptedOpenClass {ι : Type*} {s : Finset ι}
    {W : Set (Euc (Fin n))} {μ : Measure (Euc (Fin n))} {U : ι → Set (Euc (Fin n))}
    (hU : ∀ i ∈ s, U i ∈ globalStrongAdaptedOpenClass W μ) :
    (⋃ i ∈ s, U i) ∈ globalStrongAdaptedOpenClass W μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [mem_globalStrongAdaptedOpenClass]
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_globalStrongAdaptedOpenClass (hU a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- **Strong adaptedness of a good open cube** (Lemma 7.10, line 2965): if $Q = Q(a, b) \Subset
\Omega$ has $a_i, b_i \notin \mathcal{N}_{i,\mu}$ for all $i$, then
$Q \in \widetilde{\mathcal{O}}_\mu$. -/
theorem openCube_mem_strongAdaptedOpenClass {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i) :
    openCube a b ∈ strongAdaptedOpenClass Ω μ := by
  obtain ⟨δ, hδ_pos, hsub_δ⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hQΩ
  let E := exhaustionDomain Ω δ
  have hQE : IsCompactlyContained (openCube a b) E := hsub_δ δ hδ_pos le_rfl
  have hEΩ : IsCompactlyContained E Ω := isCompactlyContained_exhaustionDomain hΩ hδ_pos
  have hQ_eq : openCube a b = ⋂ i ∈ (Finset.univ : Finset (Fin n)),
      (coordHalfSpacePos i (a i) ∩ coordHalfSpaceNeg i (b i)) := by
    ext x; simp [mem_openCube, mem_Ioo, mem_coordHalfSpacePos, mem_coordHalfSpaceNeg]
  have hQ_glE : openCube a b ∈ globalStrongAdaptedOpenClass E μ := by
    rw [hQ_eq]
    refine biInter_mem_globalStrongAdaptedOpenClass fun i _ ↦
      inter_mem_globalStrongAdaptedOpenClass
        (mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hEΩ (isOpen_coordHalfSpacePos i _)
          (tendstoWeakStarOn_coordHalfSpacePos_of_notMem (hgood i).1))
        (mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hEΩ (isOpen_coordHalfSpaceNeg i _)
          (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem (hgood i).2))
  rw [mem_strongAdaptedOpenClass_iff_global]
  refine ⟨hQΩ, mem_globalStrongAdaptedOpenClass.mpr ⟨isOpen_openCube a b, ?_⟩⟩
  rw [collarLimSup_eq_limsup_sdiff_closure_parallelSet]
  have hE_ls := (mem_globalStrongAdaptedOpenClass.mp hQ_glE).2
  rw [collarLimSup_eq_limsup_sdiff_closure_parallelSet] at hE_ls
  refine (Filter.limsup_congr (Eventually.of_forall fun ε ↦ ?_)).trans_lt hE_ls
  have hm : MeasurableSet (openCube a b \ closure (parallelSet (openCube a b) ε)) :=
    ((isOpen_openCube a b).sdiff isClosed_closure).measurableSet
  rw [Measure.restrict_apply hm, Measure.restrict_apply hm,
    inter_eq_left.mpr (sdiff_subset.trans hQΩ.subset),
    inter_eq_left.mpr (sdiff_subset.trans hQE.subset)]

/-- **Strong adaptedness of the exterior of a good cube** (Lemma 7.10, line 2965): if
$Q = Q(a, b) \Subset \Omega$ ($a_i < b_i$) has $a_i, b_i \notin \mathcal{N}_{i,\mu}$ for all $i$,
then $(\overline{Q})^{\mathrm{c}} \in \widetilde{\mathcal{O}}_\mu$. -/
theorem compl_closure_openCube_mem_globalStrongAdaptedOpenClass {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i) :
    (closure (openCube a b))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ := by
  obtain ⟨δ, hδ_pos, hsub_δ⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hQΩ
  let E := exhaustionDomain Ω δ
  have hQE : IsCompactlyContained (openCube a b) E := hsub_δ δ hδ_pos le_rfl
  have hEΩ : IsCompactlyContained E Ω := isCompactlyContained_exhaustionDomain hΩ hδ_pos
  have hUc_eq : (closure (openCube a b))ᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      (coordHalfSpaceNeg i (a i) ∪ coordHalfSpacePos i (b i)) := by
    rw [compl_closure_openCube hab]; simp
  have hUc_glE : (closure (openCube a b))ᶜ ∈ globalStrongAdaptedOpenClass E μ := by
    rw [hUc_eq]
    refine biUnion_mem_globalStrongAdaptedOpenClass fun i _ ↦
      union_mem_globalStrongAdaptedOpenClass
        (mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hEΩ (isOpen_coordHalfSpaceNeg i _)
          (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem (hgood i).1))
        (mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hEΩ (isOpen_coordHalfSpacePos i _)
          (tendstoWeakStarOn_coordHalfSpacePos_of_notMem (hgood i).2))
  obtain ⟨η, hη_pos, hη_sub⟩ := hQΩ.isCompact_closure.exists_thickening_subset_open
    (isOpen_exhaustionDomain hΩ δ) hQE.closure_subset
  refine mem_globalStrongAdaptedOpenClass.mpr ⟨isClosed_closure.isOpen_compl, ?_⟩
  rw [collarLimSup_compl_closure_eq]
  have hE_ls := (mem_globalStrongAdaptedOpenClass.mp hUc_glE).2
  rw [collarLimSup_compl_closure_eq] at hE_ls
  refine (Filter.limsup_congr ?_).trans_lt hE_ls
  filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε ⟨hε_pos, hε_lt⟩
  have hsub_E : parallelSet (openCube a b) (-ε) \ closure (openCube a b) ⊆ E := by
    rw [parallelSet_of_neg _ (neg_lt_zero.mpr hε_pos), neg_neg]
    exact sdiff_subset.trans ((Metric.thickening_subset_of_subset ε subset_closure).trans
      ((Metric.thickening_mono hε_lt.le _).trans hη_sub))
  have hm : MeasurableSet (parallelSet (openCube a b) (-ε) \ closure (openCube a b)) := by
    rw [parallelSet_of_neg _ (neg_lt_zero.mpr hε_pos)]
    exact (Metric.isOpen_thickening.sdiff isClosed_closure).measurableSet
  rw [Measure.restrict_apply hm, Measure.restrict_apply hm,
    inter_eq_left.mpr (hsub_E.trans hEΩ.subset), inter_eq_left.mpr hsub_E]

/-- Open $i$-th lower or upper face of `openCube a b` (disjoint from the $2$-skeleton). -/
def cubeOpenFace (a b : Fin n → ℝ) (p : Fin n × Bool) : Set (Euc (Fin n)) :=
  (frontier (openCube a b) \ cubeTwoSkeleton a b) ∩
    coordHyperplane p.1 (if p.2 then b p.1 else a p.1)

theorem cubeOpenFace_def (a b : Fin n → ℝ) (p : Fin n × Bool) :
    cubeOpenFace a b p =
      (frontier (openCube a b) \ cubeTwoSkeleton a b) ∩
        coordHyperplane p.1 (if p.2 then b p.1 else a p.1) :=
  (rfl)

theorem measurableSet_cubeOpenFace (a b : Fin n → ℝ) (p : Fin n × Bool) :
    MeasurableSet (cubeOpenFace a b p) :=
  (isClosed_frontier.measurableSet.diff (measurableSet_cubeTwoSkeleton a b)).inter
    (measurableSet_coordHyperplane _ _)

theorem biUnion_cubeOpenFace_eq {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    (⋃ p ∈ (Finset.univ : Finset (Fin n × Bool)), cubeOpenFace a b p) =
      frontier (openCube a b) \ cubeTwoSkeleton a b := by
  ext x; constructor
  · intro hx; obtain ⟨p, _, hp⟩ := mem_iUnion₂.mp hx; exact hp.1
  · rintro ⟨hxfr, hxnsk⟩
    have hx' := hxfr; rw [frontier_openCube_eq_iUnion_faces hab, mem_iUnion] at hx'
    obtain ⟨i, hxa | hxb⟩ := hx'
    · exact mem_biUnion (Finset.mem_univ (i, false)) ⟨⟨hxfr, hxnsk⟩, by simpa using hxa.2⟩
    · exact mem_biUnion (Finset.mem_univ (i, true)) ⟨⟨hxfr, hxnsk⟩, by simpa using hxb.2⟩

theorem pairwiseDisjoint_cubeOpenFace {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    ((Finset.univ : Finset (Fin n × Bool)) : Set (Fin n × Bool)).PairwiseDisjoint
      (cubeOpenFace a b) :=
  fun _ _ _ _ hpq ↦ pairwise_disjoint_openFaces hab hpq

theorem cubeCollar_inter_frontier_eq {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    {r : Fin n → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_le : ∀ i, r i ≤ b i - a i) (p : Fin n × Bool) :
    openCube (Function.update a p.1 ((if p.2 then b p.1 else a p.1) - r p.1))
        (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + r p.1)) ∩
        frontier (openCube a b) = cubeOpenFace a b p := by
  rcases p with ⟨i, false | true⟩
  · exact collarPos_inter_frontier_openCube hab i (hr_pos i) (hr_le i)
  · exact collarNeg_inter_frontier_openCube hab i (hr_pos i) (hr_le i)

private lemma eq_cubeCollarLimit_of_face_collar_restrict {Ω : Set (Euc (Fin n))}
    {μ lam : Measure (Euc (Fin n))} {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω) (hskel : HasNullCubeTwoSkeleton Ω μ a b)
    (hlam_conc : IsMeasureConcentratedOn lam (frontier (openCube a b)))
    (hlam_skel : lam (cubeTwoSkeleton a b) = 0)
    (hface : ∀ p : Fin n × Bool,
      lam.restrict (Ω ∩ openCube (Function.update a p.1
          ((if p.2 then b p.1 else a p.1) - (b p.1 - a p.1) / 2))
        (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + (b p.1 - a p.1) / 2))) =
      (hyperplaneCollarLimit Ω μ p.1 (if p.2 then b p.1 else a p.1)).restrict
        (Ω ∩ openCube (Function.update a p.1
            ((if p.2 then b p.1 else a p.1) - (b p.1 - a p.1) / 2))
          (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + (b p.1 - a p.1) / 2)))) :
    lam = cubeCollarLimit Ω μ a b := by
  classical
  let Q := openCube a b
  have hfr_m : MeasurableSet (frontier Q) := isClosed_frontier.measurableSet
  have hsk_m : MeasurableSet (cubeTwoSkeleton a b) := measurableSet_cubeTwoSkeleton a b
  have hF_m : MeasurableSet (frontier Q \ cubeTwoSkeleton a b) := hfr_m.diff hsk_m
  have hfr_Ω : frontier Q ⊆ Ω := frontier_subset_closure.trans hQΩ.closure_subset
  have hval_on_F (ν : Measure (Euc (Fin n))) (hν_conc : IsMeasureConcentratedOn ν (frontier Q))
      (hν_sk : ν (cubeTwoSkeleton a b) = 0) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
      ν B = ∑ p : Fin n × Bool, ν (B ∩ cubeOpenFace a b p) := by
    have h1 : ν B = ν (B ∩ frontier Q) := by
      conv_lhs => rw [← (isMeasureConcentratedOn_iff_restrict_eq_self hfr_m).mp hν_conc,
        Measure.restrict_apply hB]
    have h2 : B ∩ frontier Q =
        (B ∩ (frontier Q \ cubeTwoSkeleton a b)) ∪ (B ∩ (frontier Q ∩ cubeTwoSkeleton a b)) := by
      ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
    have hBF_eq : B ∩ (frontier Q \ cubeTwoSkeleton a b) =
        ⋃ p ∈ (Finset.univ : Finset (Fin n × Bool)), (B ∩ cubeOpenFace a b p) := by
      rw [← biUnion_cubeOpenFace_eq hab, inter_iUnion₂]
    have hdisj_sk : Disjoint (B ∩ (frontier Q \ cubeTwoSkeleton a b))
        (B ∩ (frontier Q ∩ cubeTwoSkeleton a b)) :=
      disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.2 hx₂.2.2
    have hdisj_BF : ((Finset.univ : Finset (Fin n × Bool)) : Set (Fin n × Bool)).PairwiseDisjoint
        fun p ↦ B ∩ cubeOpenFace a b p := fun p hp q hq hpq ↦
      (pairwiseDisjoint_cubeOpenFace hab hp hq hpq).mono inter_subset_right inter_subset_right
    rw [h1, h2, measure_union hdisj_sk (hB.inter (hfr_m.inter hsk_m)),
      measure_mono_null (inter_subset_right.trans inter_subset_right) hν_sk, add_zero, hBF_eq,
      measure_biUnion_finset hdisj_BF fun p _ ↦ hB.inter (measurableSet_cubeOpenFace a b p)]
  ext B hB
  rw [hval_on_F lam hlam_conc hlam_skel hB,
    hval_on_F (cubeCollarLimit Ω μ a b) (isMeasureConcentratedOn_cubeCollarLimit Ω μ a b)
      (cubeCollarLimit_cubeTwoSkeleton hskel) hB]
  refine Finset.sum_congr rfl fun ⟨i, side⟩ _ ↦ ?_
  let C := openCube (Function.update a i ((if side then b i else a i) - (b i - a i) / 2))
    (Function.update b i ((if side then b i else a i) + (b i - a i) / 2))
  have hface_eq : (Ω ∩ C) ∩ frontier Q = cubeOpenFace a b (i, side) := by
    rw [inter_assoc, inter_comm C (frontier Q), ← inter_assoc,
      inter_eq_self_of_subset_right hfr_Ω, inter_comm]
    exact cubeCollar_inter_frontier_eq hab (fun j ↦ half_pos (sub_pos.mpr (hab j)))
      (fun j ↦ half_le_self (sub_pos.mpr (hab j)).le) (i, side)
  have hsub_C : B ∩ cubeOpenFace a b (i, side) ⊆ Ω ∩ C :=
    inter_subset_right.trans (hface_eq ▸ inter_subset_left)
  have hsub_F : B ∩ cubeOpenFace a b (i, side) ⊆
      coordHyperplane i (if side then b i else a i) ∩ frontier Q :=
    inter_subset_right.trans fun _ hx ↦ ⟨hx.2, hx.1.1⟩
  rw [← Measure.restrict_eq_self lam hsub_C, hface (i, side), Measure.restrict_eq_self _ hsub_C,
    ← Measure.restrict_eq_self (cubeCollarLimit Ω μ a b) hsub_F,
    cubeCollarLimit_restrict_coordHyperplane_side hab hskel i side,
    Measure.restrict_eq_self _ hsub_F]

/-- Every sequential interior collar weak-* limit of a good cube `openCube a b` equals
`cubeCollarLimit Ω μ a b`. -/
theorem isCollarWeakStarLimit_openCube_eq {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ lam : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b)
    (hlam : IsCollarWeakStarLimit Ω μ (openCube a b) lam) :
    lam = cubeCollarLimit Ω μ a b := by
  have hlam_conc : IsMeasureConcentratedOn lam (frontier (openCube a b)) :=
    hlam.isMeasureConcentratedOn_frontier hΩ (isOpen_openCube a b) hQΩ.closure_subset
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hlam
  have heps_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Eventually.of_forall hε_pos)
  let U : Fin n × Bool → Set (Euc (Fin n)) := fun p ↦
    if p.2 then coordHalfSpaceNeg p.1 (b p.1) else coordHalfSpacePos p.1 (a p.1)
  let ν : Fin n × Bool → Measure (Euc (Fin n)) := fun p ↦
    hyperplaneCollarLimit Ω μ p.1 (if p.2 then b p.1 else a p.1)
  have hU_open (p : Fin n × Bool) : IsOpen (U p) := by
    rcases p with ⟨i, false | true⟩ <;>
      [exact isOpen_coordHalfSpacePos i _; exact isOpen_coordHalfSpaceNeg i _]
  have hν_nhds (p : Fin n × Bool) :
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U p)) (ν p) := by
    rcases p with ⟨i, false | true⟩ <;>
      [exact tendstoWeakStarOn_coordHalfSpacePos_of_notMem (hgood i).1;
       exact tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem (hgood i).2]
  have hlam_skel : lam (cubeTwoSkeleton a b) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hemp : cubeTwoSkeleton a b = ∅ := by
        ext x; simp only [mem_cubeTwoSkeleton, mem_empty_iff_false, iff_false, not_and, not_exists]
        intro _ i; exact Fin.elim0 i
      simp [hemp]
    · have hinter : (⋂ p ∈ (Finset.univ : Finset (Fin n × Bool)), U p) = openCube a b := by
        ext x; simp [U, mem_openCube, mem_Ioo, mem_coordHalfSpacePos, mem_coordHalfSpaceNeg]
      have hle := collarWeakStarLimit_biInter_le_sum hΩ ⟨(⟨0, hn⟩, false), Finset.mem_univ _⟩
        (fun p _ ↦ hU_open p) ν hε_pos hε_lim (hinter ▸ hweak)
        (fun p _ ↦ (hν_nhds p).comp_tendsto heps_nhds) (fun p _ ↦ Or.inr (hν_nhds p))
        (cubeTwoSkeleton a b)
      refine nonpos_iff_eq_zero.mp (hle.trans ((Finset.sum_le_sum fun p _ ↦
        measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)).trans_eq
          (Finset.sum_eq_zero fun ⟨i, side⟩ _ ↦ ?_)))
      cases side <;> [exact (hskel i).1; exact (hskel i).2]
  refine eq_cubeCollarLimit_of_face_collar_restrict hab hQΩ hskel hlam_conc hlam_skel fun p ↦ ?_
  let C := Ω ∩ openCube (Function.update a p.1
      ((if p.2 then b p.1 else a p.1) - (b p.1 - a p.1) / 2))
    (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + (b p.1 - a p.1) / 2))
  have heqC : C ∩ openCube a b = C ∩ U p := by
    rcases p with ⟨i, false | true⟩ <;> dsimp [C, U]
    · rw [inter_assoc, collarPos_inter_openCube i (half_le_self (sub_pos.mpr (hab i)).le),
        ← inter_assoc]
    · rw [inter_assoc, collarNeg_inter_openCube i (half_le_self (sub_pos.mpr (hab i)).le),
        ← inter_assoc]
  exact collarWeakStarLimit_restrict_open_eq (isOpen_openCube a b) (hU_open p)
    (hΩ.inter (isOpen_openCube _ _)) inter_subset_left heqC hε_pos hε_lim hweak
    ((hν_nhds p).comp_tendsto heps_nhds)

/-- Every sequential exterior collar weak-* limit of `(closure (openCube a b))ᶜ` equals
`cubeCollarLimit Ω μ a b`. -/
theorem isCollarWeakStarLimit_compl_closure_openCube_eq {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ lam : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b)
    (hlam : IsCollarWeakStarLimit Ω μ (closure (openCube a b))ᶜ lam) :
    lam = cubeCollarLimit Ω μ a b := by
  have hlam_conc : IsMeasureConcentratedOn lam (frontier (openCube a b)) := by
    have hc := hlam.isMeasureConcentratedOn_inter_frontier hΩ isClosed_closure.isOpen_compl
    rw [frontier_compl] at hc; exact hc.mono (inter_subset_right.trans frontier_closure_subset)
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hlam
  have heps_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Eventually.of_forall hε_pos)
  let U : Fin n × Bool → Set (Euc (Fin n)) := fun p ↦
    if p.2 then coordHalfSpacePos p.1 (b p.1) else coordHalfSpaceNeg p.1 (a p.1)
  let ν : Fin n × Bool → Measure (Euc (Fin n)) := fun p ↦
    hyperplaneCollarLimit Ω μ p.1 (if p.2 then b p.1 else a p.1)
  have hU_open (p : Fin n × Bool) : IsOpen (U p) := by
    rcases p with ⟨i, false | true⟩ <;>
      [exact isOpen_coordHalfSpaceNeg i _; exact isOpen_coordHalfSpacePos i _]
  have hν_nhds (p : Fin n × Bool) :
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U p)) (ν p) := by
    rcases p with ⟨i, false | true⟩ <;>
      [exact tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem (hgood i).1;
       exact tendstoWeakStarOn_coordHalfSpacePos_of_notMem (hgood i).2]
  have hlam_skel : lam (cubeTwoSkeleton a b) = 0 := by
    have hunion : (⋃ p ∈ (Finset.univ : Finset (Fin n × Bool)), U p) =
        (closure (openCube a b))ᶜ := by
      rw [compl_closure_openCube hab]; ext x; simp [U]
    have hle := collarWeakStarLimit_biUnion_le_sum hΩ (Finset.univ : Finset (Fin n × Bool))
      (fun p _ ↦ hU_open p) ν hε_pos hε_lim (hunion ▸ hweak)
      (fun p _ ↦ (hν_nhds p).comp_tendsto heps_nhds) (fun p _ ↦ Or.inr (hν_nhds p))
      (cubeTwoSkeleton a b)
    refine nonpos_iff_eq_zero.mp (hle.trans ((Finset.sum_le_sum fun p _ ↦
      measure_mono Set.inter_subset_left).trans_eq (Finset.sum_eq_zero fun ⟨i, side⟩ _ ↦ ?_)))
    cases side <;> [exact (hskel i).1; exact (hskel i).2]
  refine eq_cubeCollarLimit_of_face_collar_restrict hab hQΩ hskel hlam_conc hlam_skel fun p ↦ ?_
  let C := Ω ∩ openCube (Function.update a p.1
      ((if p.2 then b p.1 else a p.1) - (b p.1 - a p.1) / 2))
    (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + (b p.1 - a p.1) / 2))
  have heqC : C ∩ (closure (openCube a b))ᶜ = C ∩ U p := by
    rcases p with ⟨i, false | true⟩ <;> dsimp [C, U]
    · rw [inter_assoc, collarPos_inter_compl_closure_openCube hab i
        (half_le_self (sub_pos.mpr (hab i)).le), ← inter_assoc]
    · rw [inter_assoc, collarNeg_inter_compl_closure_openCube hab i
        (half_le_self (sub_pos.mpr (hab i)).le), ← inter_assoc]
  exact collarWeakStarLimit_restrict_open_eq isClosed_closure.isOpen_compl (hU_open p)
    (hΩ.inter (isOpen_openCube _ _)) inter_subset_left heqC hε_pos hε_lim hweak
    ((hν_nhds p).comp_tendsto heps_nhds)

/-- **Interior collar weak-* convergence on a good cube** (Lemma 7.10,
`\eqref{eq:cube_eta_unique}`). -/
theorem tendstoWeakStarOn_openCube {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (openCube a b))
      (cubeCollarLimit Ω μ a b) :=
  tendstoWeakStarOn_nhdsWithin_of_unique_isCollarWeakStarLimit
    ((isMeasureConcentratedOn_cubeCollarLimit Ω μ a b).mono
      (frontier_subset_closure.trans hQΩ.closure_subset))
    (mem_strongAdaptedOpenClass_iff_global.mp
      (openCube_mem_strongAdaptedOpenClass hΩ hQΩ hgood)).2
    fun _ hν ↦ isCollarWeakStarLimit_openCube_eq hΩ hab hQΩ hgood hskel hν

/-- **Exterior collar weak-* convergence on a good cube** (Lemma 7.10,
`\eqref{eq:cube_eta_unique}`): `(closure (openCube a b))ᶜ \ closure (parallelSet ... ε)` has
the same weak-* limit `cubeCollarLimit Ω μ a b` as the interior collar of `openCube a b`. -/
theorem tendstoWeakStarOn_compl_closure_openCube {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (closure (openCube a b))ᶜ)
      (cubeCollarLimit Ω μ a b) :=
  tendstoWeakStarOn_nhdsWithin_of_unique_isCollarWeakStarLimit
    ((isMeasureConcentratedOn_cubeCollarLimit Ω μ a b).mono
      (frontier_subset_closure.trans hQΩ.closure_subset))
    (compl_closure_openCube_mem_globalStrongAdaptedOpenClass hΩ hab hQΩ hgood)
    fun _ hν ↦ isCollarWeakStarLimit_compl_closure_openCube_eq hΩ hab hQΩ hgood hskel hν

/-- **Unique two-sided collar weak-* limit measure on a good cube** (Lemma 7.10,
`\label{eq:cube_eta_bound}`, `\label{eq:cube_eta_unique}`). -/
theorem existsUnique_cubeCollarLimit {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    ∃! ν : Measure (Euc (Fin n)),
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (openCube a b)) ν ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (closure (openCube a b))ᶜ) ν :=
  ⟨cubeCollarLimit Ω μ a b,
    ⟨tendstoWeakStarOn_openCube hΩ hab hQΩ hgood hskel,
      tendstoWeakStarOn_compl_closure_openCube hΩ hab hQΩ hgood hskel⟩,
    fun _ ⟨h₁, _⟩ ↦ tendstoWeakStarOn_unique hΩ h₁
      (tendstoWeakStarOn_openCube hΩ hab hQΩ hgood hskel)⟩

end GoodCubeCollarLimits

end Papers.arxiv_2410_09214
