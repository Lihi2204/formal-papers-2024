module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicVectorFields
public import Papers.arxiv_2401_08137.DiscreteOrbits
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Nonautonomous Periodic Flows, Spatial Cutoffs, and Omega-Limit Trajectories

Global two-sided flows, period-`T` Poincaré homeomorphisms, and precompact-orbit spatial cutoff
extensions supporting Sections 4 and 5 of Gao–Zhou (`arXiv:2401.08137v1`):
1. Spatial cutoff near compact `K ⊆ Ω`: `exists_cthickening_compact_subset_open`, `cutoffWeight`,
   `cutoffField`, and uniform spatial Lipschitz bound `exists_lipschitzWith_cutoffField`.
2. Global two-sided flow `nonautFlow` (`hasDerivAt_nonautFlow`, `nonautFlow_eq_of_hasDerivAt`,
   `nonautFlow_comp`, `nonautFlow_shift_period`, `dist_nonautFlow_le`) and `poincareHomeomorph`
   (`poincareHomeomorph_zpow_apply`, `nonautFlow_poincareHomeomorph_zpow`).
3. Limit-set trajectories `omega_limit_global_sol_of_compact_forwardOrbit`,
   `omegaLimit_subset_orbitClosure`, `nonautFlow_mem_orbitClosure_of_mem_omegaLimit`, and
   `eventually_nonautFlow_mem_open_of_mem_omegaLimit`, plus non-vacuity witness
   `exists_compact_forwardOrbit_witness`.

## Source correspondence & errata
Supports Section 4 (`main.tex` L871–1363) and Section 5 (`main.tex` L1434–1449) of Gao–Zhou
(`arXiv:2401.08137v1`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Spatial cutoff of `C¹` `T`-periodic vector fields near compact subsets -/

section CutoffField

/-- Any compact `K ⊆ Ω` (`Ω` open) admits `ε > 0` with compact `Metric.cthickening ε K ⊆ Ω`. -/
theorem exists_cthickening_compact_subset_open {n : ℕ} {Ω K : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ ε > 0, IsCompact (Metric.cthickening ε K) ∧ Metric.cthickening ε K ⊆ Ω := by
  obtain ⟨ε, hε, hsub⟩ := hK_comp.exists_cthickening_subset_open hΩ hK_sub
  exact ⟨ε, hε, hK_comp.cthickening, hsub⟩

private lemma mem_cthickening_iff_infDist_le {α : Type*} [PseudoMetricSpace α] {K : Set α}
    (hK : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) {x : α} :
    x ∈ Metric.cthickening r K ↔ Metric.infDist x K ≤ r := by
  rw [Metric.mem_cthickening_iff]
  exact ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hK) hr

/-- Piecewise-linear cutoff weight equal to `1` on `Metric.cthickening (ε / 4) K` and `0` outside
`Metric.cthickening (ε / 2) K`. -/
noncomputable def cutoffWeight {n : ℕ} (K : Set (Fin n → ℝ)) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  min 1 (max 0 (2 - 4 * Metric.infDist x K / ε))

/-- Defining equality for `cutoffWeight`. -/
theorem cutoffWeight_def {n : ℕ} (K : Set (Fin n → ℝ)) (ε : ℝ) (x : Fin n → ℝ) :
    cutoffWeight K ε x = min 1 (max 0 (2 - 4 * Metric.infDist x K / ε)) := (rfl)

/-- `cutoffWeight K ε x` is nonnegative. -/
theorem cutoffWeight_nonneg {n : ℕ} (K : Set (Fin n → ℝ)) (ε : ℝ) (x : Fin n → ℝ) :
    0 ≤ cutoffWeight K ε x := le_min zero_le_one (le_max_left _ _)

/-- `cutoffWeight K ε x` is at most `1`. -/
theorem cutoffWeight_le_one {n : ℕ} (K : Set (Fin n → ℝ)) (ε : ℝ) (x : Fin n → ℝ) :
    cutoffWeight K ε x ≤ 1 := min_le_left _ _

/-- On `Metric.cthickening (ε / 4) K` (`0 < ε`), `cutoffWeight K ε` equals `1`. -/
theorem cutoffWeight_eq_one_of_mem_cthickening {n : ℕ} {K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) {x : Fin n → ℝ} (hx : x ∈ Metric.cthickening (ε / 4) K) :
    cutoffWeight K ε x = 1 := by
  have hne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.cthickening_empty] at hx; exact hx
  have hdist := (mem_cthickening_iff_infDist_le hne (by positivity)).mp hx
  have hfrac : 4 * Metric.infDist x K / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
  have hge : 1 ≤ 2 - 4 * Metric.infDist x K / ε := by linarith
  rw [cutoffWeight_def]; simp [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]

/-- On `Metric.thickening (ε / 4) K` (`0 < ε`), `cutoffWeight K ε` equals `1`. -/
theorem cutoffWeight_eq_one_of_mem_thickening {n : ℕ} {K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) {x : Fin n → ℝ} (hx : x ∈ Metric.thickening (ε / 4) K) :
    cutoffWeight K ε x = 1 :=
  cutoffWeight_eq_one_of_mem_cthickening hε (Metric.thickening_subset_cthickening _ _ hx)

/-- On `K` (`0 < ε`), `cutoffWeight K ε` equals `1`. -/
theorem cutoffWeight_eq_one_of_mem {n : ℕ} {K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) {x : Fin n → ℝ} (hx : x ∈ K) : cutoffWeight K ε x = 1 :=
  cutoffWeight_eq_one_of_mem_cthickening hε (Metric.self_subset_cthickening K hx)

/-- Outside `Metric.cthickening (ε / 2) K` (`K.Nonempty`, `0 < ε`), `cutoffWeight K ε` vanishes. -/
theorem cutoffWeight_eq_zero_of_notMem_cthickening {n : ℕ} {K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hK_ne : K.Nonempty) {x : Fin n → ℝ}
    (hx : x ∉ Metric.cthickening (ε / 2) K) : cutoffWeight K ε x = 0 := by
  have hdist : ε / 2 < Metric.infDist x K := by
    by_contra! hle; exact hx ((mem_cthickening_iff_infDist_le hK_ne (by positivity)).mpr hle)
  have hgt : 2 < 4 * Metric.infDist x K / ε := (lt_div_iff₀ hε).mpr (by linarith)
  rw [cutoffWeight_def]; simp [max_eq_left (by linarith : 2 - 4 * Metric.infDist x K / ε ≤ 0)]

/-- For `0 < ε`, `cutoffWeight K ε` is globally `(4 / ε)`-Lipschitz on `Fin n → ℝ`. -/
theorem lipschitzWith_cutoffWeight {n : ℕ} (K : Set (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (4 / ε).toNNReal (cutoffWeight K ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, cutoffWeight_def, cutoffWeight_def]
  set ax := 2 - 4 * Metric.infDist x K / ε; set ay := 2 - 4 * Metric.infDist y K / ε
  have hmin : |min 1 (max 0 ax) - min 1 (max 0 ay)| ≤ |max 0 ax - max 0 ay| := by
    simpa [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 ax - max 0 ay))] using
      abs_min_sub_min_le_max (1 : ℝ) (max 0 ax) 1 (max 0 ay)
  have hmax : |max 0 ax - max 0 ay| ≤ |ax - ay| := by
    simpa [sub_self, abs_zero, max_eq_right (abs_nonneg (ax - ay))] using
      abs_max_sub_max_le_max (0 : ℝ) ax 0 ay
  have hinf : |Metric.infDist y K - Metric.infDist x K| ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm y x] using
      (Metric.lipschitz_infDist_pt K).dist_le_mul y x
  refine (hmin.trans hmax).trans ?_
  rw [show ax - ay = (4 / ε) * (Metric.infDist y K - Metric.infDist x K) by dsimp [ax, ay]; ring,
    abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left hinf (by positivity)

/-- Spatial cutoff of `f` supported on `Ω` via `cutoffWeight K ε`. -/
noncomputable def cutoffField {n : ℕ} (Ω K : Set (Fin n → ℝ)) (ε : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := by
  classical exact if x ∈ Ω then cutoffWeight K ε x • f t x else 0

/-- Defining equality for `cutoffField`. -/
theorem cutoffField_def {n : ℕ} (Ω K : Set (Fin n → ℝ)) (ε : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin n → ℝ) :
    cutoffField Ω K ε f t x =
      by classical exact if x ∈ Ω then cutoffWeight K ε x • f t x else 0 := (rfl)

/-- Evaluation of `cutoffField` at `x ∈ Ω`. -/
@[simp, grind =]
theorem cutoffField_of_mem {n : ℕ} {Ω K : Set (Fin n → ℝ)} {ε : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin n → ℝ} (hx : x ∈ Ω) :
    cutoffField Ω K ε f t x = cutoffWeight K ε x • f t x := by classical simp [cutoffField_def, hx]

/-- Evaluation of `cutoffField` at `x ∉ Ω`. -/
@[simp, grind =]
theorem cutoffField_of_notMem {n : ℕ} {Ω K : Set (Fin n → ℝ)} {ε : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin n → ℝ} (hx : x ∉ Ω) :
    cutoffField Ω K ε f t x = 0 := by classical simp [cutoffField_def, hx]

/-- Piecewise evaluation of `cutoffField` with an explicit decidable membership instance. -/
theorem cutoffField_apply {n : ℕ} (Ω K : Set (Fin n → ℝ)) [DecidablePred (· ∈ Ω)] (ε : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin n → ℝ) :
    cutoffField Ω K ε f t x = if x ∈ Ω then cutoffWeight K ε x • f t x else 0 := by
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- On `Metric.thickening (ε / 4) K` (`Metric.cthickening ε K ⊆ Ω`), `cutoffField` equals `f`. -/
theorem cutoffField_eq_of_mem_thickening {n : ℕ} {Ω K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hcthick : Metric.cthickening ε K ⊆ Ω) (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) {x : Fin n → ℝ} (hx : x ∈ Metric.thickening (ε / 4) K) :
    cutoffField Ω K ε f t x = f t x := by
  rw [cutoffField_of_mem (hcthick (Metric.thickening_subset_cthickening_of_le (by linarith) K hx)),
    cutoffWeight_eq_one_of_mem_thickening hε hx, one_smul]

/-- On `K`, `cutoffField` agrees with `f`. -/
theorem cutoffField_eq_of_mem {n : ℕ} {Ω K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hcthick : Metric.cthickening ε K ⊆ Ω) (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) {x : Fin n → ℝ} (hx : x ∈ K) : cutoffField Ω K ε f t x = f t x :=
  cutoffField_eq_of_mem_thickening hε hcthick f t
    (Metric.self_subset_thickening (by positivity) K hx)

/-- Outside `Metric.cthickening (ε / 2) K`, `cutoffField` vanishes identically. -/
theorem cutoffField_eq_zero_of_notMem_cthickening {n : ℕ} {Ω K : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hK_ne : K.Nonempty) (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) {x : Fin n → ℝ} (hx : x ∉ Metric.cthickening (ε / 2) K) :
    cutoffField Ω K ε f t x = 0 := by
  by_cases hxΩ : x ∈ Ω
  · rw [cutoffField_of_mem hxΩ, cutoffWeight_eq_zero_of_notMem_cthickening hε hK_ne hx, zero_smul]
  · exact cutoffField_of_notMem hxΩ

/-- Spatial cutoff promotes time-periodicity on `Ω` to global time-periodicity on `Fin n → ℝ`. -/
theorem cutoffField_periodic {n : ℕ} (Ω K : Set (Fin n → ℝ)) (ε : ℝ)
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {T : ℝ}
    (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x) :
    ∀ t x, cutoffField Ω K ε f (t + T) x = cutoffField Ω K ε f t x := fun t x ↦ by
  by_cases hx : x ∈ Ω
  · simp [hx, hf_per t x hx]
  · simp [hx]

/-- Spatial cutoff of a jointly continuous field on `ℝ × Ω` is continuous in time. -/
theorem continuous_cutoffField_time {n : ℕ} {Ω K : Set (Fin n → ℝ)} (ε : ℝ)
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Ω)) :
    ∀ x : Fin n → ℝ, Continuous (fun t ↦ cutoffField Ω K ε f t x) := fun x ↦ by
  by_cases hx : x ∈ Ω
  · have hft := hf_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun t ↦ ⟨Set.mem_univ t, hx⟩
    have hsm : Continuous (fun t ↦ cutoffWeight K ε x • f t x) :=
      (continuous_const : Continuous (fun _ : ℝ ↦ cutoffWeight K ε x)).smul hft
    simpa only [cutoffField_of_mem hx] using hsm
  · simpa only [cutoffField_of_notMem hx] using continuous_const

/-- **Global spatial Lipschitz bound for `cutoffField`** on `Fin n → ℝ`. -/
theorem exists_lipschitzWith_cutoffField {n : ℕ} {Ω K : Set (Fin n → ℝ)} {ε T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ : IsOpen Ω) (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (hε : 0 < ε) (hcthick : Metric.cthickening ε K ⊆ Ω)
    (hT : 0 < T) (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x)
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω)) :
    ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (cutoffField Ω K ε f t) := by
  let S : Set (ℝ × (Fin n → ℝ)) := Set.Icc 0 T ×ˢ Metric.cthickening ε K
  have hS_comp : IsCompact S := isCompact_Icc.prod hK_comp.cthickening
  have hS_sub : S ⊆ Set.univ ×ˢ Ω := Set.prod_mono (Set.subset_univ _) hcthick
  obtain ⟨Mf0, hMf0⟩ := hS_comp.exists_bound_of_continuousOn (hf_c1.continuousOn.mono hS_sub)
  have hopen : IsOpen (Set.univ ×ˢ Ω) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hΩ
  have hcont_fd : ContinuousOn (fderiv ℝ (Function.uncurry f)) (Set.univ ×ˢ Ω) :=
    (hf_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_of_isOpen (𝕜 := ℝ) hopen hp).symm
  obtain ⟨Md0, hMd0⟩ := hS_comp.exists_bound_of_continuousOn (hcont_fd.mono hS_sub)
  let Mf : ℝ := max Mf0 0; let Md : ℝ := max Md0 0
  have hMf_nn : 0 ≤ Mf := le_max_right Mf0 0; have hMd_nn : 0 ≤ Md := le_max_right Md0 0
  have hMf : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Metric.cthickening ε K, ‖f t x‖ ≤ Mf :=
    fun t ht x hx ↦ (hMf0 (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  have hdiff_on : DifferentiableOn ℝ (Function.uncurry f) (Set.univ ×ˢ Ω) :=
    hf_c1.differentiableOn one_ne_zero
  have hMd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Metric.cthickening ε K,
      DifferentiableAt ℝ (f t) x ∧ ‖fderiv ℝ (f t) x‖ ≤ Md := fun t ht x hx ↦ by
    have hmem : (t, x) ∈ Set.univ ×ˢ Ω := ⟨Set.mem_univ t, hcthick hx⟩
    have hdp : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
      hdiff_on.differentiableAt (hopen.mem_nhds hmem)
    have hslice : HasFDerivAt (f t)
        ((fderiv ℝ (Function.uncurry f) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)))
        x := hdp.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
    refine ⟨hslice.differentiableAt, ?_⟩; rw [hslice.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul ((hMd0 (t, x) ⟨ht, hx⟩).trans (le_max_left _ _))
        hinr (norm_nonneg _) hMd_nn).trans_eq (mul_one _)
  let L : ℝ≥0 := (8 * Mf / ε + Md).toNNReal
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) T, LipschitzWith L (cutoffField Ω K ε f t) := fun t ht ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have hhalf := Metric.cthickening_mono (show ε / 2 ≤ ε by linarith) K
    have hw_lip : ∀ a b, |cutoffWeight K ε a - cutoffWeight K ε b| ≤ (4 / ε) * ‖a - b‖ :=
      fun a b ↦ by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs,
          Real.coe_toNNReal _ (show 0 ≤ 4 / ε by positivity)] using
          (lipschitzWith_cutoffWeight K hε).dist_le_mul a b
    have hnot : ∀ a b, a ∈ Metric.cthickening (ε / 2) K → b ∉ Metric.cthickening (ε / 2) K →
        ‖cutoffField Ω K ε f t a - cutoffField Ω K ε f t b‖ ≤ (8 * Mf / ε + Md) * ‖a - b‖ :=
      fun a b ha hb ↦ by
        rw [cutoffField_eq_zero_of_notMem_cthickening hε hK_ne f t hb, sub_zero,
          cutoffField_of_mem (hcthick (hhalf ha)), norm_smul, Real.norm_eq_abs,
          show |cutoffWeight K ε a| = |cutoffWeight K ε a - cutoffWeight K ε b| by
            rw [cutoffWeight_eq_zero_of_notMem_cthickening hε hK_ne hb, sub_zero]]
        have h48 : 4 * Mf / ε ≤ 8 * Mf / ε + Md :=
          (div_le_div_of_nonneg_right (by linarith) hε.le).trans (le_add_of_nonneg_right hMd_nn)
        calc |cutoffWeight K ε a - cutoffWeight K ε b| * ‖f t a‖
            ≤ ((4 / ε) * ‖a - b‖) * Mf :=
              mul_le_mul (hw_lip a b) (hMf t ht a (hhalf ha)) (norm_nonneg _) (by positivity)
          _ = (4 * Mf / ε) * ‖a - b‖ := by ring
          _ ≤ (8 * Mf / ε + Md) * ‖a - b‖ := mul_le_mul_of_nonneg_right h48 (norm_nonneg _)
    by_cases hx : x ∈ Metric.cthickening (ε / 2) K <;>
      by_cases hy : y ∈ Metric.cthickening (ε / 2) K
    · have hf_diff : ‖f t x - f t y‖ ≤ max Md (4 * Mf / ε) * ‖x - y‖ := by
        by_cases hxy : ‖y - x‖ ≤ ε / 2
        · have hball : Metric.closedBall x (ε / 2) ⊆ Metric.cthickening ε K := fun z hz ↦
            (mem_cthickening_iff_infDist_le hK_ne hε.le).mpr <|
              (Metric.infDist_le_infDist_add_dist.trans (add_le_add
                ((mem_cthickening_iff_infDist_le hK_ne (by positivity)).mp hx)
                (Metric.mem_closedBall.mp hz))).trans_eq (add_halves ε)
          have hmv := (convex_closedBall x (ε / 2)).norm_image_sub_le_of_norm_fderiv_le
            (fun z hz ↦ (hMd t ht z (hball hz)).1) (fun z hz ↦ (hMd t ht z (hball hz)).2)
            (Metric.mem_closedBall_self (by positivity))
            (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hxy))
          rw [norm_sub_rev (f t y) (f t x), norm_sub_rev y x] at hmv
          exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        · have hgt : ε / 2 < ‖x - y‖ := by rw [norm_sub_rev]; exact lt_of_not_ge hxy
          have htri : ‖f t x - f t y‖ ≤ 2 * Mf :=
            (norm_sub_le _ _).trans (by linarith [hMf t ht x (hhalf hx), hMf t ht y (hhalf hy)])
          have heq : (4 * Mf / ε) * (ε / 2) = 2 * Mf := by field_simp [hε.ne']; ring
          have h2m : 2 * Mf ≤ (4 * Mf / ε) * ‖x - y‖ := by
            linarith [mul_le_mul_of_nonneg_left hgt.le (show 0 ≤ 4 * Mf / ε by positivity)]
          exact htri.trans (h2m.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      have hwy : |cutoffWeight K ε y| ≤ 1 := by
        rw [abs_of_nonneg (cutoffWeight_nonneg K ε y)]; exact cutoffWeight_le_one K ε y
      have hmax : max Md (4 * Mf / ε) ≤ 4 * Mf / ε + Md :=
        max_le (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right hMd_nn)
      calc ‖cutoffField Ω K ε f t x - cutoffField Ω K ε f t y‖
          = ‖(cutoffWeight K ε x - cutoffWeight K ε y) • f t x +
              cutoffWeight K ε y • (f t x - f t y)‖ := by
            rw [cutoffField_of_mem (hcthick (hhalf hx)), cutoffField_of_mem (hcthick (hhalf hy)),
              sub_smul, smul_sub]; abel_nf
        _ ≤ |cutoffWeight K ε x - cutoffWeight K ε y| * ‖f t x‖ +
              |cutoffWeight K ε y| * ‖f t x - f t y‖ := by
            simpa only [norm_smul, Real.norm_eq_abs] using
              norm_add_le ((cutoffWeight K ε x - cutoffWeight K ε y) • f t x)
                (cutoffWeight K ε y • (f t x - f t y))
        _ ≤ ((4 / ε) * ‖x - y‖) * Mf + 1 * (max Md (4 * Mf / ε) * ‖x - y‖) :=
            add_le_add (mul_le_mul (hw_lip x y) (hMf t ht x (hhalf hx)) (norm_nonneg _)
              (by positivity)) (mul_le_mul hwy hf_diff (norm_nonneg _) zero_le_one)
        _ ≤ (8 * Mf / ε + Md) * ‖x - y‖ := by
            have : 4 * Mf / ε + max Md (4 * Mf / ε) ≤ 8 * Mf / ε + Md := calc
              4 * Mf / ε + max Md (4 * Mf / ε) ≤ 4 * Mf / ε + (4 * Mf / ε + Md) :=
                add_le_add le_rfl hmax
              _ = 8 * Mf / ε + Md := by ring
            calc ((4 / ε) * ‖x - y‖) * Mf + 1 * (max Md (4 * Mf / ε) * ‖x - y‖)
                = (4 * Mf / ε + max Md (4 * Mf / ε)) * ‖x - y‖ := by ring
              _ ≤ (8 * Mf / ε + Md) * ‖x - y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    · exact hnot x y hx hy
    · rw [norm_sub_rev (cutoffField Ω K ε f t x) _, norm_sub_rev x y]; exact hnot y x hy hx
    · rw [cutoffField_eq_zero_of_notMem_cthickening hε hK_ne f t hx,
        cutoffField_eq_zero_of_notMem_cthickening hε hK_ne f t hy, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
  refine ⟨L, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / T⌋; let τ : ℝ := t - (k : ℝ) * T
  have hfl := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hlt := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  have hper : ∀ x, cutoffField Ω K ε f t x = cutoffField Ω K ε f τ x := fun x ↦ by
    simpa only [τ, sub_add_cancel] using Function.Periodic.int_mul
      (f := fun s ↦ cutoffField Ω K ε f s x) (fun s ↦ cutoffField_periodic Ω K ε hf_per s x) k τ
  simpa only [funext hper] using hIcc τ ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩

end CutoffField

/-! ### Global two-sided flow and Poincaré homeomorphism -/

section NonautFlowAndPoincare

/-- Global two-sided flow `nonautFlow g t₀ t x₀` for `x'(t) = g t (x t)` on `Fin n → ℝ`. -/
noncomputable def nonautFlow {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ t : ℝ) (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  if t₀ ≤ t then ODE.poincareReturnMap g t₀ (t - t₀) x₀
  else ODE.poincareReturnMap (fun s y ↦ -g (-s) y) (-t₀) (t₀ - t) x₀

/-- Defining equality for `nonautFlow`. -/
theorem nonautFlow_def {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ t : ℝ) (x₀ : Fin n → ℝ) :
    nonautFlow g t₀ t x₀ =
      if t₀ ≤ t then ODE.poincareReturnMap g t₀ (t - t₀) x₀
      else ODE.poincareReturnMap (fun s y ↦ -g (-s) y) (-t₀) (t₀ - t) x₀ := (rfl)
/-- Forward-time evaluation `nonautFlow g t₀ t x₀` when `t₀ ≤ t`. -/
theorem nonautFlow_of_le {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ t : ℝ) (ht : t₀ ≤ t) (x₀ : Fin n → ℝ) :
    nonautFlow g t₀ t x₀ = ODE.poincareReturnMap g t₀ (t - t₀) x₀ := by simp [nonautFlow_def, ht]
/-- Backward-time evaluation `nonautFlow g t₀ t x₀` when `t < t₀`. -/
theorem nonautFlow_of_lt {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ t : ℝ) (ht : t < t₀) (x₀ : Fin n → ℝ) :
    nonautFlow g t₀ t x₀ = ODE.poincareReturnMap (fun s y ↦ -g (-s) y) (-t₀) (t₀ - t) x₀ := by
  simp [nonautFlow_def, not_le_of_gt ht]
/-- At `t = t₀`, `nonautFlow g t₀ t₀ x₀ = x₀`. -/
@[simp, grind =]
theorem nonautFlow_self {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ : ℝ) (x₀ : Fin n → ℝ) : nonautFlow g t₀ t₀ x₀ = x₀ := by
  simp [nonautFlow_of_le g t₀ t₀ le_rfl x₀]

private lemma continuous_reflectedField {n : ℕ} {g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg_cont : ∀ x, Continuous (fun t ↦ g t x)) : ∀ x, Continuous (fun s ↦ -g (-s) x) :=
  fun x ↦ ((hg_cont x).comp continuous_neg).neg

private lemma lipschitzWith_reflectedField {n : ℕ} {g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : ℝ≥0} (hg_lip : ∀ t, LipschitzWith L (g t)) :
    ∀ s, LipschitzWith L (fun y ↦ -g (-s) y) := fun s ↦
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa only [dist_neg_neg] using (hg_lip (-s)).dist_le_mul y z

section FlowProperties

variable {n : ℕ} {g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0}
  (hg_cont : ∀ x, Continuous (fun t ↦ g t x)) (hg_lip : ∀ t, LipschitzWith L (g t))
include hg_cont hg_lip

private lemma exists_sol_on_Ioo_through {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (x₀ : Fin n → ℝ) :
    ∃ u : ℝ → Fin n → ℝ, ContinuousOn u (Set.Icc a b) ∧ u t₀ = x₀ ∧
      (∀ τ ∈ Set.Ioo a b, HasDerivAt u (g τ (u τ)) τ) ∧
      ∀ τ ∈ Set.Icc a b, u τ = nonautFlow g t₀ τ x₀ := by
  obtain ⟨uF, huF_cont, huF_init, huF_dIcc, huF_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hb.le
      (fun x ↦ (hg_cont x).continuousOn) (fun s _ ↦ hg_lip s) x₀
  let gRev : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s y ↦ -g (-s) y
  obtain ⟨vR, hvR_cont, hvR_init, hvR_dIcc, hvR_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (show -t₀ ≤ -a by linarith)
      (fun x ↦ (continuous_reflectedField hg_cont x).continuousOn)
      (fun s _ ↦ lipschitzWith_reflectedField hg_lip s) x₀
  let uB : ℝ → Fin n → ℝ := fun τ ↦ vR (-τ)
  have hmaps : MapsTo (fun s : ℝ ↦ -s) (Set.Icc a t₀) (Set.Icc (-t₀) (-a)) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have huB_dIcc : ∀ τ ∈ Set.Icc a t₀, HasDerivWithinAt uB (g τ (uB τ)) (Set.Icc a t₀) τ :=
    fun τ hτ ↦ by
      simpa only [Function.comp_def, neg_one_smul, gRev, neg_neg, uB] using
        (hvR_dIcc (-τ) (hmaps hτ)).scomp τ (hasDerivAt_neg τ).hasDerivWithinAt hmaps
  have huB_dIoo : ∀ τ ∈ Set.Ioo a t₀, HasDerivAt uB (g τ (uB τ)) τ :=
    fun τ hτ ↦ (huB_dIcc τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  let u : ℝ → Fin n → ℝ := fun τ ↦ if t₀ ≤ τ then uF τ else uB τ
  have hu_init : u t₀ = x₀ := by simp [u, huF_init]
  have hu_eq_F : Set.EqOn u uF (Set.Icc t₀ b) := fun τ hτ ↦ by simp [u, hτ.1]
  have hu_eq_B : Set.EqOn u uB (Set.Icc a t₀) := fun τ hτ ↦ by
    rcases hτ.2.eq_or_lt with rfl | hlt
    · rw [hu_init]; exact hvR_init.symm
    · simp [u, not_le_of_gt hlt]
  have hu_cont : ContinuousOn u (Set.Icc a b) := by
    rw [← Set.Icc_union_Icc_eq_Icc ha.le hb.le]
    exact ((hvR_cont.comp continuous_neg.continuousOn hmaps).congr hu_eq_B).union_of_isClosed
      (huF_cont.congr hu_eq_F) isClosed_Icc isClosed_Icc
  have hu_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt u (g τ (u τ)) τ := fun τ hτ ↦ by
    rcases lt_trichotomy τ t₀ with hlt | rfl | hgt
    · exact ((huB_dIoo τ ⟨hτ.1, hlt⟩).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hlt) fun s hs ↦
          hu_eq_B ⟨hs.1.le, hs.2.le⟩)).congr_deriv (by rw [hu_eq_B ⟨hτ.1.le, hlt.le⟩])
    · have hright : HasDerivWithinAt u (g τ (u τ)) (Set.Ici τ) τ :=
        ((huF_dIcc τ ⟨le_rfl, hb.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (Ico_mem_nhdsGE hb) fun s hs ↦ ⟨hs.1, hs.2.le⟩)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ico_mem_nhdsGE hb) fun s hs ↦ hu_eq_F ⟨hs.1, hs.2.le⟩)
          (by rw [hu_init, huF_init]) |>.congr_deriv (by rw [hu_init, huF_init])
      have hleft : HasDerivWithinAt u (g τ (u τ)) (Set.Iic τ) τ :=
        ((huB_dIcc τ ⟨ha.le, le_rfl⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (Ioc_mem_nhdsLE ha) fun s hs ↦ ⟨hs.1.le, hs.2⟩)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioc_mem_nhdsLE ha) fun s hs ↦ hu_eq_B ⟨hs.1.le, hs.2⟩)
          (by rw [hu_init]; exact hvR_init.symm) |>.congr_deriv
          (congr_arg (g τ) (hvR_init.trans hu_init.symm))
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · exact ((huF_dIoo τ ⟨hgt, hτ.2⟩).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hgt hτ.2) fun s hs ↦
          hu_eq_F ⟨hs.1.le, hs.2.le⟩)).congr_deriv (by rw [hu_eq_F ⟨hgt.le, hτ.2.le⟩])
  have hu_flow : ∀ τ ∈ Set.Icc a b, u τ = nonautFlow g t₀ τ x₀ := fun τ hτ ↦ by
    rcases le_or_gt t₀ τ with hle | hlt
    · rw [nonautFlow_of_le g t₀ τ hle, ← huF_init]
      have hret := ODE.poincareReturnMap_eq_of_sol (f := g) (t₀ := t₀) (ω := τ - t₀) (L := L)
        (sub_nonneg.mpr hle) (fun x ↦ (hg_cont x).continuousOn) (fun s _ ↦ hg_lip s)
        (huF_cont.mono (Set.Icc_subset_Icc_right (by linarith [hτ.2])))
        (fun s hs ↦ huF_dIoo s ⟨hs.1, by linarith [hs.2, hτ.2]⟩)
      rw [add_sub_cancel] at hret; exact (hu_eq_F ⟨hle, hτ.2⟩).trans hret.symm
    · rw [nonautFlow_of_lt g t₀ τ hlt, ← hvR_init]
      have hret := ODE.poincareReturnMap_eq_of_sol (f := gRev) (t₀ := -t₀) (ω := t₀ - τ) (L := L)
        (sub_nonneg.mpr hlt.le) (fun x ↦ (continuous_reflectedField hg_cont x).continuousOn)
        (fun s _ ↦ lipschitzWith_reflectedField hg_lip s)
        (hvR_cont.mono (Set.Icc_subset_Icc_right (by linarith [hτ.1])))
        (fun s hs ↦ hvR_dIoo s ⟨hs.1, by linarith [hs.2, hτ.1]⟩)
      rw [show -t₀ + (t₀ - τ) = -τ by ring] at hret
      exact (hu_eq_B ⟨hτ.1, hlt.le⟩).trans hret.symm
  exact ⟨u, hu_cont, hu_init, hu_deriv, hu_flow⟩

/-- `τ ↦ nonautFlow g t₀ τ x₀` has derivative `g t (nonautFlow g t₀ t x₀)` at every `t : ℝ`. -/
theorem hasDerivAt_nonautFlow (t₀ t : ℝ) (x₀ : Fin n → ℝ) :
    HasDerivAt (fun τ ↦ nonautFlow g t₀ τ x₀) (g t (nonautFlow g t₀ t x₀)) t := by
  have ht : t ∈ Set.Ioo (min t₀ t - 1) (max t₀ t + 1) :=
    ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  obtain ⟨u, _, _, hu_deriv, hu_flow⟩ := exists_sol_on_Ioo_through hg_cont hg_lip
    (a := min t₀ t - 1) (b := max t₀ t + 1) (t₀ := t₀)
    (by linarith [min_le_left t₀ t]) (by linarith [le_max_left t₀ t]) x₀
  exact ((hu_deriv t ht).congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    fun s hs ↦ (hu_flow s (Ioo_subset_Icc_self hs)).symm)).congr_deriv
    (by rw [hu_flow t (Ioo_subset_Icc_self ht)])

/-- **Interval uniqueness for `nonautFlow`** on `Icc a b`. -/
theorem nonautFlow_eq_of_hasDerivAt {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {x₀ : Fin n → ℝ}
    {y : ℝ → Fin n → ℝ} (hy_cont : ContinuousOn y (Set.Icc a b)) (hy_init : y t₀ = x₀)
    (hy_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt y (g t (y t)) t) :
    ∀ t ∈ Set.Icc a b, y t = nonautFlow g t₀ t x₀ := fun t ht ↦ by
  rcases le_or_gt t₀ t with hle | hlt
  · rw [nonautFlow_of_le g t₀ t hle, ← hy_init]
    have hret := ODE.poincareReturnMap_eq_of_sol (f := g) (t₀ := t₀) (ω := t - t₀) (L := L)
      (sub_nonneg.mpr hle) (fun x ↦ (hg_cont x).continuousOn) (fun s _ ↦ hg_lip s)
      (hy_cont.mono fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans (by linarith [ht.2])⟩)
      (fun s hs ↦ hy_deriv s ⟨ht₀.1.trans_lt hs.1, by linarith [hs.2, ht.2]⟩)
    simpa only [add_sub_cancel] using hret.symm
  · rw [nonautFlow_of_lt g t₀ t hlt, ← hy_init]
    let gRev : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s z ↦ -g (-s) z
    let z : ℝ → Fin n → ℝ := fun s ↦ y (-s)
    have hmaps : MapsTo (fun s : ℝ ↦ -s) (Set.Icc (-t₀) (-t₀ + (t₀ - t))) (Set.Icc a b) :=
      fun s hs ↦ ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht₀.2]⟩
    have hret := ODE.poincareReturnMap_eq_of_sol (f := gRev) (t₀ := -t₀) (ω := t₀ - t) (L := L)
      (sub_nonneg.mpr hlt.le) (fun x ↦ (continuous_reflectedField hg_cont x).continuousOn)
      (fun s _ ↦ lipschitzWith_reflectedField hg_lip s)
      (hy_cont.comp continuous_neg.continuousOn hmaps) fun s hs ↦ by
        simpa only [Function.comp_def, neg_one_smul, gRev, z, neg_neg] using
          (hy_deriv (-s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht₀.2]⟩).scomp s
            (hasDerivAt_neg s)
    rw [show -t₀ + (t₀ - t) = -t by ring] at hret
    simpa only [Function.comp_def, z, neg_neg] using hret.symm

/-- **Global uniqueness for `nonautFlow`** on `ℝ`. -/
theorem nonautFlow_eq_of_hasDerivAt_univ {t₀ : ℝ} {x₀ : Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy_init : y t₀ = x₀) (hy_deriv : ∀ t : ℝ, HasDerivAt y (g t (y t)) t) :
    ∀ t : ℝ, y t = nonautFlow g t₀ t x₀ := fun t ↦
  nonautFlow_eq_of_hasDerivAt hg_cont hg_lip ⟨min_le_left _ _, le_max_left _ _⟩
    (continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt).continuousOn
    hy_init (fun s _ ↦ hy_deriv s) t ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Two-parameter flow cocycle property**:
`nonautFlow g t₁ t₂ (nonautFlow g t₀ t₁ x₀) = nonautFlow g t₀ t₂ x₀`. -/
theorem nonautFlow_comp (t₀ t₁ t₂ : ℝ) (x₀ : Fin n → ℝ) :
    nonautFlow g t₁ t₂ (nonautFlow g t₀ t₁ x₀) = nonautFlow g t₀ t₂ x₀ :=
  (nonautFlow_eq_of_hasDerivAt_univ hg_cont hg_lip (t₀ := t₁) rfl
    (fun s ↦ hasDerivAt_nonautFlow hg_cont hg_lip t₀ s x₀) t₂).symm

/-- **Period-shift invariance of `nonautFlow`** for `T`-periodic fields. -/
theorem nonautFlow_shift_period {T : ℝ} (hg_per : ∀ t x, g (t + T) x = g t x)
    (k : ℤ) (t₀ t : ℝ) (x₀ : Fin n → ℝ) :
    nonautFlow g (t₀ + (k : ℝ) * T) (t + (k : ℝ) * T) x₀ = nonautFlow g t₀ t x₀ := by
  let y : ℝ → Fin n → ℝ := fun τ ↦ nonautFlow g t₀ (τ - (k : ℝ) * T) x₀
  have hy_deriv : ∀ τ : ℝ, HasDerivAt y (g τ (y τ)) τ := fun τ ↦ by
    have hper : g (τ - (k : ℝ) * T) (y τ) = g τ (y τ) := by
      simpa only [sub_add_cancel] using (Function.Periodic.int_mul (f := fun s ↦ g s (y τ))
        (fun s ↦ hg_per s (y τ)) k (τ - (k : ℝ) * T)).symm
    simpa only [y, Function.comp_def, one_smul, hper] using
      (hasDerivAt_nonautFlow hg_cont hg_lip t₀ (τ - (k : ℝ) * T) x₀).scomp τ
        ((hasDerivAt_id' τ).sub_const ((k : ℝ) * T))
  simpa only [y, add_sub_cancel_right] using (nonautFlow_eq_of_hasDerivAt_univ hg_cont hg_lip
    (by dsimp [y]; rw [add_sub_cancel_right, nonautFlow_self]) hy_deriv (t + (k : ℝ) * T)).symm

/-- **Exponential Grönwall bound for `nonautFlow`**:
`dist (nonautFlow g t₀ t x₀) (nonautFlow g t₀ t y₀) ≤ Real.exp (L * |t - t₀|) * dist x₀ y₀`. -/
theorem dist_nonautFlow_le (t₀ t : ℝ) (x₀ y₀ : Fin n → ℝ) :
    dist (nonautFlow g t₀ t x₀) (nonautFlow g t₀ t y₀) ≤
      Real.exp ((L : ℝ) * |t - t₀|) * dist x₀ y₀ := by
  have hx_d := fun s ↦ hasDerivAt_nonautFlow hg_cont hg_lip t₀ s x₀
  have hy_d := fun s ↦ hasDerivAt_nonautFlow hg_cont hg_lip t₀ s y₀
  have hcont : ContinuousOn (fun τ ↦ nonautFlow g t₀ τ x₀ - nonautFlow g t₀ τ y₀)
      (Set.Icc (min t₀ t) (max t₀ t)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ ((hx_d s).sub (hy_d s)).continuousAt).continuousOn
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := ‖x₀ - y₀‖) (K := (L : ℝ))
    (ε := 0) ⟨min_le_left _ _, le_max_left _ _⟩ hcont (fun s _ ↦ (hx_d s).sub (hy_d s))
    (by simp only [nonautFlow_self]; exact le_rfl)
    (fun s _ ↦ by simpa only [add_zero] using (hg_lip s).norm_sub_le _ _)
    t ⟨min_le_right _ _, le_max_right _ _⟩
  simpa only [gronwallBound_ε0, dist_eq_norm, mul_comm] using hgr

/-- `x₀ ↦ nonautFlow g t₀ t x₀` is `exp (L * |t - t₀|)`-Lipschitz on `Fin n → ℝ`. -/
theorem lipschitzWith_nonautFlow_space (t₀ t : ℝ) :
    LipschitzWith (Real.exp ((L : ℝ) * |t - t₀|)).toNNReal (fun x₀ ↦ nonautFlow g t₀ t x₀) := by
  refine LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]; exact dist_nonautFlow_le hg_cont hg_lip t₀ t x₀ y₀

/-- Spatial continuity of `x₀ ↦ nonautFlow g t₀ t x₀` on `Fin n → ℝ`. -/
theorem continuous_nonautFlow_space (t₀ t : ℝ) : Continuous (fun x₀ ↦ nonautFlow g t₀ t x₀) :=
  (lipschitzWith_nonautFlow_space hg_cont hg_lip t₀ t).continuous

end FlowProperties

/-- **Period-`T` Poincaré homeomorphism** of a globally Lipschitz `T`-periodic nonautonomous ODE
on `Fin n → ℝ`. -/
noncomputable def poincareHomeomorph {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (T : ℝ) (hT : 0 < T) {L : ℝ≥0} (hg_per : ∀ t x, g (t + T) x = g t x)
    (hg_cont : ∀ x, Continuous (fun t ↦ g t x)) (hg_lip : ∀ t, LipschitzWith L (g t)) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun x := ODE.poincareReturnMap g 0 T x
  invFun y := nonautFlow g 0 (-T) y
  left_inv x := by
    dsimp only
    rw [show ODE.poincareReturnMap g 0 T x = nonautFlow g 0 T x by
      rw [nonautFlow_of_le g 0 T hT.le, sub_zero]]
    have hsh := nonautFlow_shift_period hg_cont hg_lip hg_per 1 0 (-T) (nonautFlow g 0 T x)
    simp only [Int.cast_one, one_mul, zero_add, neg_add_cancel] at hsh
    rw [← hsh, nonautFlow_comp hg_cont hg_lip 0 T 0 x, nonautFlow_self]
  right_inv y := by
    dsimp only
    rw [show ODE.poincareReturnMap g 0 T (nonautFlow g 0 (-T) y) =
        nonautFlow g 0 T (nonautFlow g 0 (-T) y) by
      rw [nonautFlow_of_le g 0 T hT.le, sub_zero]]
    have hsh := nonautFlow_shift_period hg_cont hg_lip hg_per (-1) 0 T (nonautFlow g 0 (-T) y)
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add, add_neg_cancel] at hsh
    rw [← hsh, nonautFlow_comp hg_cont hg_lip 0 (-T) 0 y, nonautFlow_self]
  continuous_toFun :=
    ODE.continuous_poincareReturnMap hT.le (fun x ↦ (hg_cont x).continuousOn) (fun t _ ↦ hg_lip t)
  continuous_invFun := continuous_nonautFlow_space hg_cont hg_lip 0 (-T)

section PoincareOps

variable {n : ℕ} (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (T : ℝ) (hT : 0 < T) {L : ℝ≥0}
  (hg_per : ∀ t x, g (t + T) x = g t x) (hg_cont : ∀ x, Continuous (fun t ↦ g t x))
  (hg_lip : ∀ t, LipschitzWith L (g t))

local notation "P" => poincareHomeomorph g T hT hg_per hg_cont hg_lip

/-- Forward evaluation of `poincareHomeomorph` equals `nonautFlow g 0 T x`. -/
@[simp, grind =]
theorem poincareHomeomorph_apply (x : Fin n → ℝ) : P x = nonautFlow g 0 T x := by
  change ODE.poincareReturnMap g 0 T x = nonautFlow g 0 T x
  rw [nonautFlow_of_le g 0 T hT.le, sub_zero]

/-- Forward evaluation of `poincareHomeomorph` equals `ODE.poincareReturnMap g 0 T x`. -/
theorem poincareHomeomorph_apply_eq_poincareReturnMap (x : Fin n → ℝ) :
    P x = ODE.poincareReturnMap g 0 T x := (rfl)

/-- Inverse evaluation of `poincareHomeomorph` equals `nonautFlow g 0 (-T) y`. -/
@[simp, grind =]
theorem poincareHomeomorph_symm_apply (y : Fin n → ℝ) :
    (P).symm y = nonautFlow g 0 (-T) y := (rfl)

/-- Integer power `(P ^ k) x` evaluates `nonautFlow g 0 (kT) x`. -/
theorem poincareHomeomorph_zpow_apply (k : ℤ) (x : Fin n → ℝ) :
    ((P ^ k) x) = nonautFlow g 0 ((k : ℝ) * T) x := by
  have hstep : ∀ (m : ℤ) (s : ℝ),
      nonautFlow g 0 s (nonautFlow g 0 ((m : ℝ) * T) x) = nonautFlow g 0 (s + (m : ℝ) * T) x :=
    fun m s ↦ by
      have hsh := nonautFlow_shift_period hg_cont hg_lip hg_per m 0 s
        (nonautFlow g 0 ((m : ℝ) * T) x)
      rw [zero_add] at hsh; rw [← hsh, nonautFlow_comp hg_cont hg_lip]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ihm =>
    rw [add_comm (m : ℤ) 1, Dynamics.homeomorph_zpow_add_apply, zpow_one]
    change P ((P ^ (m : ℤ)) x) = _; rw [ihm, poincareHomeomorph_apply, hstep]; push_cast; ring_nf
  | pred m ihm =>
    rw [show (-(m : ℤ) - 1) = (-1 : ℤ) + -(m : ℤ) by omega, Dynamics.homeomorph_zpow_add_apply,
      ← Dynamics.homeomorph_symm_zpow_apply P 1, zpow_one]
    change (P).symm ((P ^ (-(m : ℤ))) x) = _
    rw [ihm, poincareHomeomorph_symm_apply, hstep]; push_cast; ring_nf

/-- Natural iterate `(P^[m]) x` evaluates `nonautFlow g 0 (mT) x`. -/
theorem poincareHomeomorph_iterate_apply (m : ℕ) (x : Fin n → ℝ) :
    ((P^[m]) x) = nonautFlow g 0 ((m : ℝ) * T) x := by
  rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate]
  simpa only [Int.cast_natCast] using poincareHomeomorph_zpow_apply g T hT hg_per hg_cont hg_lip m x

/-- Flow-Poincaré intertwining `nonautFlow g 0 t ((P ^ k) x) = nonautFlow g 0 (t + kT) x`. -/
theorem nonautFlow_poincareHomeomorph_zpow (k : ℤ) (t : ℝ) (x : Fin n → ℝ) :
    nonautFlow g 0 t ((P ^ k) x) = nonautFlow g 0 (t + (k : ℝ) * T) x := by
  rw [poincareHomeomorph_zpow_apply]
  have hsh := nonautFlow_shift_period hg_cont hg_lip hg_per k 0 t (nonautFlow g 0 ((k : ℝ) * T) x)
  rw [zero_add] at hsh; rw [← hsh, nonautFlow_comp hg_cont hg_lip]

/-- Forward iterate intertwining `nonautFlow g 0 t ((P^[m]) x) = nonautFlow g 0 (t + mT) x`. -/
theorem nonautFlow_poincareHomeomorph_iterate (m : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    nonautFlow g 0 t ((P^[m]) x) = nonautFlow g 0 (t + (m : ℝ) * T) x := by
  rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate]
  simpa only [Int.cast_natCast] using
    nonautFlow_poincareHomeomorph_zpow g T hT hg_per hg_cont hg_lip m t x

/-- Forward invariance `P '' ω^P(x₀) = ω^P(x₀)` for `poincareHomeomorph`. -/
theorem image_omegaLimit_eq (x₀ : Fin n → ℝ) :
    ⇑P '' Dynamics.discreteOmegaLimit ⇑P x₀ = Dynamics.discreteOmegaLimit ⇑P x₀ :=
  image_discreteOmegaLimit_eq _ x₀
/-- Inverse invariance `P.symm '' ω^P(x₀) = ω^P(x₀)` for `poincareHomeomorph`. -/
theorem symm_image_omegaLimit_eq (x₀ : Fin n → ℝ) :
    ⇑(P).symm '' Dynamics.discreteOmegaLimit ⇑P x₀ = Dynamics.discreteOmegaLimit ⇑P x₀ :=
  symm_image_discreteOmegaLimit_eq _ x₀

end PoincareOps
end NonautFlowAndPoincare

/-! ### Limit-set trajectory theorem for compact forward-orbit closures in `Ω` -/

section OmegaLimitTrajectories

/-- The closure `closure (φ₀ '' Set.Ici 0)` of a forward trajectory is nonempty. -/
theorem forwardOrbitClosure_nonempty {n : ℕ} (φ₀ : ℝ → Fin n → ℝ) :
    (closure (φ₀ '' Set.Ici (0 : ℝ))).Nonempty :=
  ⟨φ₀ 0, subset_closure ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩

/-- On `[0, ∞)`, `φ₀` coincides with `nonautFlow (cutoffField Ω K ε f) 0 · x₀`. -/
theorem sol_eq_nonautFlow_cutoffField {n : ℕ} {Ω : Set (Fin n → ℝ)} {ε : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    (hε : 0 < ε) (hcthick : Metric.cthickening ε (closure (φ₀ '' Set.Ici 0)) ⊆ Ω)
    (hg_cont : ∀ x, Continuous (fun t ↦ cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t x))
    (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t))
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) :
    ∀ t : ℝ, 0 ≤ t →
      φ₀ t = nonautFlow (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f) 0 t x₀ := fun t ht ↦ by
  refine nonautFlow_eq_of_hasDerivAt hg_cont hg_lip ⟨le_rfl, ht⟩
    (hφ₀_cont.mono Set.Icc_subset_Ici_self) hφ₀_init (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
  rw [cutoffField_eq_of_mem hε hcthick f s (subset_closure ⟨s, hs.1.le, rfl⟩)]
  exact hφ₀_deriv s hs.1

section CutoffLimitOrbit

variable {n : ℕ} {Ω : Set (Fin n → ℝ)} {ε T : ℝ}
  {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
  (hε : 0 < ε) (hT : 0 < T)
  (hcthick : Metric.cthickening ε (closure (φ₀ '' Set.Ici 0)) ⊆ Ω)
  (hg_per : ∀ t x, cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f (t + T) x =
    cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t x)
  (hg_cont : ∀ x, Continuous (fun t ↦ cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t x))
  (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t))
  (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
  (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
include hε hcthick hφ₀_init hφ₀_cont hφ₀_deriv

local notation "cutoffP" =>
  poincareHomeomorph (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f) T hT hg_per hg_cont hg_lip

/-- Discrete iterates `(P^[m]) x₀` of the cutoff Poincaré homeomorphism equal `φ₀ (mT)`. -/
theorem poincareHomeomorph_iterate_eq_sol (m : ℕ) : ((cutoffP)^[m]) x₀ = φ₀ ((m : ℝ) * T) := by
  rw [poincareHomeomorph_iterate_apply]
  exact (sol_eq_nonautFlow_cutoffField hε hcthick hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv
    ((m : ℝ) * T) (by positivity)).symm

private lemma closure_forwardOrbit_poincare_subset :
    closure (Dynamics.forwardOrbit ⇑cutoffP x₀) ⊆ closure (φ₀ '' Set.Ici 0) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨m, rfl⟩; dsimp only
  rw [poincareHomeomorph_iterate_eq_sol hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont
    hφ₀_deriv]
  exact subset_closure ⟨(m : ℝ) * T, Set.mem_Ici.mpr (by positivity), rfl⟩

private lemma isCompact_closure_forwardOrbit_poincare
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) :
    IsCompact (closure (Dynamics.forwardOrbit ⇑cutoffP x₀)) :=
  hK_comp.of_isClosed_subset isClosed_closure <|
    closure_forwardOrbit_poincare_subset hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv

/-- `Dynamics.discreteOmegaLimit ⇑P x₀` is contained in `K = closure (φ₀ '' Set.Ici 0)`. -/
theorem omegaLimit_subset_orbitClosure :
    Dynamics.discreteOmegaLimit ⇑cutoffP x₀ ⊆ closure (φ₀ '' Set.Ici 0) :=
  (discreteOmegaLimit_subset_closure_forwardOrbit _ x₀).trans <|
    closure_forwardOrbit_poincare_subset hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv
/-- Nonemptiness of `Dynamics.discreteOmegaLimit ⇑P x₀` when `K` is compact. -/
theorem nonempty_omegaLimit (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) :
    (Dynamics.discreteOmegaLimit ⇑cutoffP x₀).Nonempty :=
  nonempty_discreteOmegaLimit_of_isCompact_closure <|
    isCompact_closure_forwardOrbit_poincare hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp
/-- Compactness of `Dynamics.discreteOmegaLimit ⇑P x₀` when `K` is compact. -/
theorem isCompact_omegaLimit (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0))) :
    IsCompact (Dynamics.discreteOmegaLimit ⇑cutoffP x₀) :=
  isCompact_discreteOmegaLimit_of_isCompact_closure <|
    isCompact_closure_forwardOrbit_poincare hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hK_comp

/-- Every `y ∈ Dynamics.discreteOmegaLimit ⇑P x₀` generates a global two-sided solution of
`x'(t) = f t (x t)` inside `K ⊆ Ω`. -/
theorem nonautFlow_mem_orbitClosure_of_mem_omegaLimit {y : Fin n → ℝ}
    (hy : y ∈ Dynamics.discreteOmegaLimit ⇑cutoffP x₀) (t : ℝ) :
    nonautFlow (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f) 0 t y ∈ closure (φ₀ '' Set.Ici 0) ∧
    nonautFlow (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f) 0 t y ∈ Ω ∧
    HasDerivAt (fun τ ↦ nonautFlow (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f) 0 τ y)
      (f t (nonautFlow (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f) 0 t y)) t := by
  let K := closure (φ₀ '' Set.Ici (0 : ℝ)); let g := cutoffField Ω K ε f
  let P := poincareHomeomorph g T hT hg_per hg_cont hg_lip
  obtain ⟨m, hm_strict, hm_tend⟩ := mem_discreteOmegaLimit_iff_exists_strictMono_tendsto.mp hy
  have hflow_tend : Filter.Tendsto (fun k ↦ nonautFlow g 0 t ((P^[m k]) x₀)) Filter.atTop
      (𝓝 (nonautFlow g 0 t y)) :=
    (continuous_nonautFlow_space hg_cont hg_lip 0 t).continuousAt.tendsto.comp hm_tend
  have hev_mem : ∀ᶠ k in Filter.atTop, nonautFlow g 0 t ((P^[m k]) x₀) ∈ K := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (max 0 (-t / T)), fun k hk ↦ ?_⟩
    have hpos : 0 ≤ t + (m k : ℝ) * T := by
      have h1 : -t / T ≤ (m k : ℝ) := ((le_max_right 0 (-t / T)).trans (Nat.le_ceil _)).trans
        (Nat.cast_le.mpr (hk.trans (hm_strict.id_le k)))
      linarith [(div_le_iff₀ hT).mp h1]
    rw [nonautFlow_poincareHomeomorph_iterate, ← sol_eq_nonautFlow_cutoffField hε hcthick hg_cont
      hg_lip hφ₀_init hφ₀_cont hφ₀_deriv (t + (m k : ℝ) * T) hpos]
    exact subset_closure ⟨t + (m k : ℝ) * T, hpos, rfl⟩
  have hmem_K : nonautFlow g 0 t y ∈ K := isClosed_closure.mem_of_tendsto hflow_tend hev_mem
  have hderiv := hasDerivAt_nonautFlow hg_cont hg_lip 0 t y
  rw [cutoffField_eq_of_mem hε hcthick f t hmem_K] at hderiv
  exact ⟨hmem_K, hcthick (Metric.self_subset_cthickening K hmem_K), hderiv⟩

end CutoffLimitOrbit

/-- Finite-time open neighborhood trapping inside `Metric.thickening (ε / 4) K ⊆ Ω` on `Icc a b`. -/
theorem eventually_nonautFlow_mem_open_of_mem_omegaLimit {n : ℕ} {Ω K : Set (Fin n → ℝ)}
    {ε : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0}
    (hε : 0 < ε) (hcthick : Metric.cthickening ε K ⊆ Ω)
    (hg_cont : ∀ x, Continuous (fun t ↦ cutoffField Ω K ε f t x))
    (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω K ε f t))
    {y : Fin n → ℝ} {a b : ℝ}
    (hy_flow : ∀ t ∈ Set.Icc a b, nonautFlow (cutoffField Ω K ε f) 0 t y ∈ K) :
    ∃ r > 0, ∀ z ∈ Metric.ball y r,
      (∀ t ∈ Set.Icc a b,
        nonautFlow (cutoffField Ω K ε f) 0 t z ∈ Metric.thickening (ε / 4) K ∧
        nonautFlow (cutoffField Ω K ε f) 0 t z ∈ Ω) ∧
      ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun τ ↦ nonautFlow (cutoffField Ω K ε f) 0 τ z)
          (f t (nonautFlow (cutoffField Ω K ε f) 0 t z)) t := by
  let g := cutoffField Ω K ε f; let M : ℝ := max |a| |b|
  let r : ℝ := (ε / 4) / Real.exp ((L : ℝ) * M)
  refine ⟨r, div_pos (by positivity) (Real.exp_pos _), fun z hz ↦ ?_⟩
  have hmem : ∀ t ∈ Set.Icc a b,
      nonautFlow g 0 t z ∈ Metric.thickening (ε / 4) K ∧ nonautFlow g 0 t z ∈ Ω := fun t ht ↦ by
    have ht_abs : |t| ≤ M := abs_le.mpr
      ⟨(show -M ≤ a by dsimp [M]; linarith [neg_abs_le a, le_max_left |a| |b|]).trans ht.1,
       ht.2.trans (by dsimp [M]; linarith [le_abs_self b, le_max_right |a| |b|])⟩
    have hdist : dist (nonautFlow g 0 t z) (nonautFlow g 0 t y) < ε / 4 := calc
      dist (nonautFlow g 0 t z) (nonautFlow g 0 t y)
          ≤ Real.exp ((L : ℝ) * |t|) * dist z y := by
            simpa only [sub_zero] using dist_nonautFlow_le hg_cont hg_lip 0 t z y
      _ ≤ Real.exp ((L : ℝ) * M) * dist z y :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_abs L.2)) dist_nonneg
      _ < Real.exp ((L : ℝ) * M) * r :=
          mul_lt_mul_of_pos_left (Metric.mem_ball.mp hz) (Real.exp_pos _)
      _ = ε / 4 := mul_div_cancel₀ _ (Real.exp_pos _).ne'
    have hthick := Metric.mem_thickening_iff.mpr ⟨nonautFlow g 0 t y, hy_flow t ht, hdist⟩
    exact ⟨hthick, hcthick ((Metric.thickening_subset_cthickening_of_le (by linarith) K) hthick)⟩
  refine ⟨hmem, fun t ht ↦ ?_⟩
  have hd := hasDerivAt_nonautFlow hg_cont hg_lip 0 t z
  rwa [cutoffField_eq_of_mem_thickening hε hcthick f t (hmem t (Ioo_subset_Icc_self ht)).1] at hd

/-- **Main limit-set trajectory package** for a forward solution `φ₀` on `[0, ∞)` of a `C¹`
`T`-periodic field `f` on open `Ω` whose forward-orbit closure `K = closure (φ₀ '' Ici 0)` is
compact and contained in `Ω`. -/
theorem omega_limit_global_sol_of_compact_forwardOrbit {n : ℕ} {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {φ₀ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    (hT : 0 < T) (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x)
    (hφ₀_init : φ₀ 0 = x₀) (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t)
    (hK_comp : IsCompact (closure (φ₀ '' Set.Ici 0)))
    (hK_sub : closure (φ₀ '' Set.Ici 0) ⊆ Ω) :
    ∃ (ε : ℝ) (_ : 0 < ε) (_ : Metric.cthickening ε (closure (φ₀ '' Set.Ici 0)) ⊆ Ω)
      (L : ℝ≥0)
      (hg_per : ∀ t x, cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f (t + T) x =
        cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t x)
      (hg_cont : ∀ x, Continuous (fun t ↦ cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t x))
      (hg_lip : ∀ t, LipschitzWith L (cutoffField Ω (closure (φ₀ '' Set.Ici 0)) ε f t)),
      let K := closure (φ₀ '' Set.Ici (0 : ℝ))
      let g := cutoffField Ω K ε f
      let P := poincareHomeomorph g T hT hg_per hg_cont hg_lip
      (∀ t ≥ 0, φ₀ t = nonautFlow g 0 t x₀) ∧
      (∀ m : ℕ, (P^[m]) x₀ = φ₀ ((m : ℝ) * T)) ∧
      Dynamics.discreteOmegaLimit ⇑P x₀ ⊆ K ∧
      (Dynamics.discreteOmegaLimit ⇑P x₀).Nonempty ∧
      IsCompact (Dynamics.discreteOmegaLimit ⇑P x₀) ∧
      ⇑P '' Dynamics.discreteOmegaLimit ⇑P x₀ = Dynamics.discreteOmegaLimit ⇑P x₀ ∧
      ⇑P.symm '' Dynamics.discreteOmegaLimit ⇑P x₀ = Dynamics.discreteOmegaLimit ⇑P x₀ ∧
      (∀ y ∈ Dynamics.discreteOmegaLimit ⇑P x₀, ∀ t : ℝ,
        nonautFlow g 0 t y ∈ K ∧ nonautFlow g 0 t y ∈ Ω ∧
        HasDerivAt (fun τ ↦ nonautFlow g 0 τ y) (f t (nonautFlow g 0 t y)) t) ∧
      (∀ (y : Fin n → ℝ) (a b : ℝ), (∀ t ∈ Set.Icc a b, nonautFlow g 0 t y ∈ K) →
        ∃ r > 0, ∀ z ∈ Metric.ball y r,
          (∀ t ∈ Set.Icc a b,
            nonautFlow g 0 t z ∈ Metric.thickening (ε / 4) K ∧ nonautFlow g 0 t z ∈ Ω) ∧
          ∀ t ∈ Set.Ioo a b,
            HasDerivAt (fun τ ↦ nonautFlow g 0 τ z) (f t (nonautFlow g 0 t z)) t) := by
  let K := closure (φ₀ '' Set.Ici (0 : ℝ))
  obtain ⟨ε, hε, _, hcthick⟩ := exists_cthickening_compact_subset_open hΩ_open hK_comp hK_sub
  obtain ⟨L, hg_lip⟩ := exists_lipschitzWith_cutoffField hΩ_open hK_comp
    (forwardOrbitClosure_nonempty φ₀) hε hcthick hT hf_per hf_c1
  have hg_per : ∀ t x, cutoffField Ω K ε f (t + T) x = cutoffField Ω K ε f t x :=
    cutoffField_periodic Ω K ε hf_per
  have hg_cont : ∀ x, Continuous (fun t ↦ cutoffField Ω K ε f t x) :=
    continuous_cutoffField_time ε hf_c1.continuousOn
  refine ⟨ε, hε, hcthick, L, hg_per, hg_cont, hg_lip,
    sol_eq_nonautFlow_cutoffField hε hcthick hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv,
    poincareHomeomorph_iterate_eq_sol hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv,
    omegaLimit_subset_orbitClosure hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv,
    nonempty_omegaLimit hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp,
    isCompact_omegaLimit hε hT hcthick hg_per hg_cont hg_lip hφ₀_init hφ₀_cont hφ₀_deriv hK_comp,
    image_omegaLimit_eq _ T hT hg_per hg_cont hg_lip x₀,
    symm_image_omegaLimit_eq _ T hT hg_per hg_cont hg_lip x₀,
    fun y hy t ↦ nonautFlow_mem_orbitClosure_of_mem_omegaLimit hε hT hcthick hg_per hg_cont hg_lip
      hφ₀_init hφ₀_cont hφ₀_deriv hy t,
    fun y a b hy_flow ↦ eventually_nonautFlow_mem_open_of_mem_omegaLimit hε hcthick hg_cont hg_lip
      hy_flow⟩

end OmegaLimitTrajectories

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness for `omega_limit_global_sol_of_compact_forwardOrbit` on the proper open ball
`Metric.ball 0 2 ⊆ Fin 1 → ℝ` under `x' = -x` (`T = 1`, `φ₀(t) = exp(-t)`). -/
theorem exists_compact_forwardOrbit_witness :
    ∃ (Ω : Set (Fin 1 → ℝ)) (f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (φ₀ : ℝ → Fin 1 → ℝ) (x₀ : Fin 1 → ℝ),
      Ω ≠ Set.univ ∧ IsOpen Ω ∧
      ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω) ∧
      (∀ t x, f (t + 1) x = f t x) ∧
      φ₀ 0 = x₀ ∧ ContinuousOn φ₀ (Set.Ici 0) ∧
      (∀ t ∈ Set.Ioi 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      IsCompact (closure (φ₀ '' Set.Ici 0)) ∧
      closure (φ₀ '' Set.Ici 0) ⊆ Ω := by
  let Ω : Set (Fin 1 → ℝ) := Metric.ball 0 2
  let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ -x
  let φ₀ : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-t)
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hsub : closure (φ₀ '' Set.Ici (0 : ℝ)) ⊆ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
    refine closure_minimal (fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp only [φ₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [Set.mem_Ici.mp ht]
  refine ⟨Ω, f, φ₀, x₀, fun h ↦ ?_, Metric.isOpen_ball, (contDiff_snd.neg).contDiffOn,
    fun _ _ ↦ rfl, by ext; simp [φ₀, x₀],
    (continuous_pi fun _ ↦ Real.continuous_exp.comp continuous_neg).continuousOn, fun t _ ↦ ?_,
    (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure hsub,
    hsub.trans (Metric.closedBall_subset_ball one_lt_two)⟩
  · have hmem : (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ Ω := h.symm ▸ Set.mem_univ _
    have h0 := (norm_le_pi_norm (fun _ : Fin 1 ↦ (3 : ℝ)) 0).trans_lt
      (by simpa [Ω, dist_zero_right] using hmem : ‖(fun _ : Fin 1 ↦ (3 : ℝ))‖ < 2)
    norm_num at h0
  · rw [hasDerivAt_pi]; intro _
    change HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t
    simpa only [mul_neg_one] using (hasDerivAt_neg t).exp

end Witnesses

end Papers.arxiv_2401_08137
