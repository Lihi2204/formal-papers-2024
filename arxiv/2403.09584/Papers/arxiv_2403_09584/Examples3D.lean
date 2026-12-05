module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2403_09584.Examples2D
import Papers.arxiv_2403_09584.FourierSlices2D
import Papers.arxiv_2403_09584.NewtonianCalculus3D
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Three-Dimensional Newtonian Potential Examples (`\label{examples2}`, Parts 2 & 3)

Formalization of the 3D Newtonian potential quasi-normality and quasi-split normality results in
Lemma `examples2` (`\label{examples2}`) of Tristram de Piro, *Functions Analytic at Infinity and
Normality* (`arXiv:2403.09584v1`), proved under standard Lean axioms:

* Lemma 0.15, part 2 (`newtonianPotential3D_isQuasiNormal3D_closedBall` and
  `newtonianPotential3D_isQuasiNormal3D` when `tsupport ρ ⊆ Metric.ball 0 1`), and
* Lemma 0.15, part 3 (`newtonianPotential3D_isQuasiSplitNormal3D`): global ($W = \emptyset$)
  3D quasi-split normality for smooth compactly supported $\rho : \mathbb{R}^3 \to \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2403.09584».newtonianPotential3D_isQuasiNormal3D_closedBall`,
  `Papers.«arxiv-2403.09584».newtonianPotential3D_isQuasiNormal3D`: Lemma 0.15, part 2.
* `Papers.«arxiv-2403.09584».newtonianPotential3D_isQuasiSplitNormal3D`: Lemma 0.15, part 3.

## Source correspondence

* Lemma 0.15 (3D Newtonian potential):
  `newtonianPotential3D_isQuasiNormal3D_closedBall`, `newtonianPotential3D_isQuasiNormal3D`,
  `newtonianPotential3D_isQuasiSplitNormal3D`.

## Formalization notes

Lemma 0.15 (`main.tex:636–640`) requires $\mathrm{tsupport}\,\rho \subseteq B(0, 1)$
when $W = \mathrm{tsupport}\,\rho$ (`newtonianPotential3D_isQuasiNormal3D`); without it, a merely
continuous compactly supported density $\rho \ge 0$ ($\rho \ne 0$) whose support meets
$\{\|p\| > 1\}$ can have unbounded $\partial_x^2 f$ near $\partial(\mathrm{tsupport}\,\rho)$ (see
`Papers/arxiv-2403.09584/PotentialCounterexamples.lean` and `README.md#formalization-notes`).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### Two-Dimensional Slice Transfer and Main 3D Theorems (`\label{examples2}`) -/

private lemma sliceZ3_decay_of_3D {f : Euclid3 → ℝ} {W : Set Euclid3}
    (hWc : IsClosed W) (hf_sm : ContDiffOn ℝ ∞ f Wᶜ)
    (hvmd : IsVeryModerateDecrease3D W f)
    (hdx : IsModerateDecreaseN3D 2 W (partialDeriv3 1 0 0 f))
    (hdy : IsModerateDecreaseN3D 2 W (partialDeriv3 0 1 0 f)) (z : ℝ) :
    IsVeryModerateDecrease2D (sliceSetZ3 W z) (sliceZ3 f z) ∧
    IsModerateDecrease2D (sliceSetZ3 W z) (fun q ↦ fderiv ℝ (sliceZ3 f z) q e20) ∧
    IsModerateDecrease2D (sliceSetZ3 W z) (fun q ↦ fderiv ℝ (sliceZ3 f z) q e21) := by
  obtain ⟨C₀, hC₀, hv⟩ := hvmd
  obtain ⟨C₁, hC₁, hx⟩ := hdx
  obtain ⟨C₂, hC₂, hy⟩ := hdy
  have hf_fderiv : ∀ q ∈ (sliceSetZ3 W z)ᶜ,
      fderiv ℝ (sliceZ3 f z) q e20 = partialDeriv3 1 0 0 f (vec3 (q 0) (q 1) z) ∧
      fderiv ℝ (sliceZ3 f z) q e21 = partialDeriv3 0 1 0 f (vec3 (q 0) (q 1) z) := fun q hq ↦ by
    have hd : DifferentiableAt ℝ f (vec3 (q 0) (q 1) z) :=
      (hf_sm.differentiableOn (by simp)).differentiableAt (hWc.isOpen_compl.mem_nhds hq)
    have hc := (hd.hasFDerivAt.comp q (hasFDerivAt_vec3_z2 z q)).fderiv
    change (fderiv ℝ (f ∘ fun r : Euclid2 ↦ vec3 (r 0) (r 1) z) q) e20 = _ ∧
      (fderiv ℝ (f ∘ fun r : Euclid2 ↦ vec3 (r 0) (r 1) z) q) e21 = _
    rw [hc]
    constructor <;> simp [e20_def, e21_def]
  refine ⟨⟨C₀, hC₀, fun q hq hq1 ↦ ?_⟩, ⟨C₁, hC₁, fun q hq hq1 ↦ ?_⟩,
    ⟨C₂, hC₂, fun q hq hq1 ↦ ?_⟩⟩
  · have hle : ‖q‖ ≤ ‖vec3 (q 0) (q 1) z‖ := by
      simpa [vec2_eta] using norm_vec2_le_norm_vec3_xy (q 0) (q 1) z
    exact (hv _ hq (hq1.trans_le hle)).trans
      (div_le_div_of_nonneg_left hC₀.le (zero_lt_one.trans hq1) hle)
  · have hle : ‖q‖ ≤ ‖vec3 (q 0) (q 1) z‖ := by
      simpa [vec2_eta] using norm_vec2_le_norm_vec3_xy (q 0) (q 1) z
    dsimp only; rw [(hf_fderiv q hq).1]
    exact (hx _ hq (hq1.trans_le hle)).trans
      (div_le_div_of_nonneg_left hC₁.le (sq_pos_of_pos (zero_lt_one.trans hq1))
        (pow_le_pow_left₀ (norm_nonneg _) hle 2))
  · have hle : ‖q‖ ≤ ‖vec3 (q 0) (q 1) z‖ := by
      simpa [vec2_eta] using norm_vec2_le_norm_vec3_xy (q 0) (q 1) z
    dsimp only; rw [(hf_fderiv q hq).2]
    exact (hy _ hq (hq1.trans_le hle)).trans
      (div_le_div_of_nonneg_left hC₂.le (sq_pos_of_pos (zero_lt_one.trans hq1))
        (pow_le_pow_left₀ (norm_nonneg _) hle 2))

private lemma newtonianPotential3D_isQuasiNormal3D_of_decay {ρ : Euclid3 → ℝ} {W : Set Euclid3}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    (hWc : IsClosed W) (hWb : Bornology.IsBounded W) (hKW : tsupport ρ ⊆ W)
    (hvmd : IsVeryModerateDecrease3D W (newtonianPotential3D ρ))
    (hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) W (partialDeriv3 i j k (newtonianPotential3D ρ))) :
    IsQuasiNormal3D W (newtonianPotential3D ρ) := by
  obtain ⟨hpot_sm, _⟩ := contDiffOn_and_partialDeriv3_newtonianPotential3D hρ_cont hρ_supp
  have hf_sm : ContDiffOn ℝ ∞ (newtonianPotential3D ρ) Wᶜ :=
    hpot_sm.mono (compl_subset_compl.mpr hKW)
  have hisom_props : ∀ (L : Euclid3 ≃ₗᵢ[ℝ] Euclid3),
      Continuous (ρ ∘ L) ∧ HasCompactSupport (ρ ∘ L) ∧ (∀ q, 0 ≤ (ρ ∘ L) q) ∧ (ρ ∘ L) ≠ 0 ∧
      IsClosed (L ⁻¹' W) ∧ Bornology.IsBounded (L ⁻¹' W) ∧ tsupport (ρ ∘ L) ⊆ L ⁻¹' W :=
    fun L ↦ by
      have hss : HasCompactSupport (ρ ∘ L) := by
        rw [HasCompactSupport, tsupport_comp_isometry3]
        exact L.toHomeomorph.isCompact_preimage.mpr hρ_supp
      have hsne : (ρ ∘ L) ≠ 0 := fun h ↦ hρ_ne (funext fun q ↦ by
        have := congr_fun h (L.symm q); simpa using this)
      have hbd' : Bornology.IsBounded (L ⁻¹' W) := by
        obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
        refine isBounded_iff_forall_norm_le.mpr ⟨R, fun q hq ↦ ?_⟩
        rw [← L.norm_map]; simpa [Metric.mem_closedBall, dist_zero_right] using hR hq
      have hKW' : tsupport (ρ ∘ L) ⊆ L ⁻¹' W := by
        rw [tsupport_comp_isometry3]; exact preimage_mono hKW
      exact ⟨hρ_cont.comp L.continuous, hss, fun q ↦ hρ_nn (L q), hsne,
        hWc.preimage L.continuous, hbd', hKW'⟩
  have hsliceZ_qn : ∀ (L : Euclid3 ≃ₗᵢ[ℝ] Euclid3),
      IsVeryModerateDecrease3D (L ⁻¹' W) (newtonianPotential3D (ρ ∘ L)) →
      IsModerateDecreaseN3D 2 (L ⁻¹' W) (partialDeriv3 1 0 0 (newtonianPotential3D (ρ ∘ L))) →
      IsModerateDecreaseN3D 2 (L ⁻¹' W) (partialDeriv3 0 1 0 (newtonianPotential3D (ρ ∘ L))) →
      ∀ z : ℝ, IsQuasiNormal2D (sliceSetZ3 (L ⁻¹' W) z)
        (sliceZ3 (newtonianPotential3D (ρ ∘ L)) z) :=
    fun L hvL hxL hyL z ↦ by
      obtain ⟨hcL, hsL, hnnL, hneL, hWcL, hWbL, hKWL⟩ := hisom_props L
      obtain ⟨hsmL_ts, _⟩ := contDiffOn_and_partialDeriv3_newtonianPotential3D hcL hsL
      have hsmL : ContDiffOn ℝ ∞ (newtonianPotential3D (ρ ∘ L)) (L ⁻¹' W)ᶜ :=
        hsmL_ts.mono (compl_subset_compl.mpr hKWL)
      have hsb := isClosed_isBounded_sliceSetZ3 hWcL hWbL z
      have hsmZ : ContDiffOn ℝ ∞ (sliceZ3 (newtonianPotential3D (ρ ∘ L)) z)
          (sliceSetZ3 (L ⁻¹' W) z)ᶜ :=
        hsmL.comp (contDiff_vec3_z2 z).contDiffOn fun _ hq ↦ hq
      obtain ⟨hv2, hx2, hy2⟩ := sliceZ3_decay_of_3D hWcL hsmL hvL hxL hyL z
      obtain ⟨hc1, hs1, hnn1, hne1, hWc1, hWb1, hKW1⟩ := hisom_props (swapYZ3.trans L)
      obtain ⟨hc2, hs2, hnn2, hne2, hWc2, hWb2, hKW2⟩ := hisom_props (cycleXYZ3.trans L)
      have hX2_eq : ∀ x : ℝ, sliceX2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) z) x =
          sliceXY3 (newtonianPotential3D (ρ ∘ (swapYZ3.trans L))) x z := fun x ↦ funext fun y ↦ by
        change newtonianPotential3D (ρ ∘ L) (vec3 x y z) =
          newtonianPotential3D ((ρ ∘ L) ∘ swapYZ3) (vec3 x z y)
        rw [← newtonianPotential3D_comp_isometry swapYZ3 (ρ ∘ L), swapYZ3_vec3]
      have hX2_set : ∀ x : ℝ, sliceSetX2 (sliceSetZ3 (L ⁻¹' W) z) x =
          sliceSetXY3 ((swapYZ3.trans L) ⁻¹' W) x z := fun x ↦ by
        ext y; simp [sliceSetX2_def, sliceSetZ3_def, sliceSetXY3_def]
      have hY2_eq : ∀ y : ℝ, sliceY2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) z) y =
          sliceXY3 (newtonianPotential3D (ρ ∘ (cycleXYZ3.trans L))) y z :=
        fun y ↦ funext fun x ↦ by
          change newtonianPotential3D (ρ ∘ L) (vec3 x y z) =
            newtonianPotential3D ((ρ ∘ L) ∘ cycleXYZ3) (vec3 y z x)
          rw [← newtonianPotential3D_comp_isometry cycleXYZ3 (ρ ∘ L), cycleXYZ3_vec3]
      have hY2_set : ∀ y : ℝ, sliceSetY2 (sliceSetZ3 (L ⁻¹' W) z) y =
          sliceSetXY3 ((cycleXYZ3.trans L) ⁻¹' W) y z := fun y ↦ by
        ext x; simp [sliceSetY2_def, sliceSetZ3_def, sliceSetXY3_def]
      obtain ⟨R₀1, hR₀1, B1, hB1, hZ1, _⟩ :=
        sliceXY3_zero_bounds_newtonianPotential3D hc1 hs1 hnn1 hne1 hWb1 hKW1
      obtain ⟨R₀2, hR₀2, B2, hB2, hZ2, _⟩ :=
        sliceXY3_zero_bounds_newtonianPotential3D hc2 hs2 hnn2 hne2 hWb2 hKW2
      refine ⟨hsb.1, hsb.2, hsmZ, fun x ↦ ?_, fun y ↦ ?_, hv2, hx2, hy2,
        max R₀1 R₀2, lt_max_of_lt_left hR₀1, max B1 B2, lt_max_of_lt_left hB1,
        fun x hx k hk ↦ ?_, fun y hy k hk ↦ ?_⟩
      · have hsm_x : ContDiffOn ℝ ∞ (sliceX2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) z) x)
            (sliceSetX2 (sliceSetZ3 (L ⁻¹' W) z) x)ᶜ :=
          hsmZ.comp (contDiff_vec2_right x).contDiffOn fun _ hy ↦ hy
        rw [hX2_eq x, hX2_set x] at hsm_x ⊢
        exact sliceXY3_isAnalyticAtInfinity_newtonianPotential3D hc1 hs1 hWc1 hWb1 x z hsm_x
      · have hsm_y : ContDiffOn ℝ ∞ (sliceY2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) z) y)
            (sliceSetY2 (sliceSetZ3 (L ⁻¹' W) z) y)ᶜ :=
          hsmZ.comp (contDiff_vec2_left y).contDiffOn fun _ hx ↦ hx
        rw [hY2_eq y, hY2_set y] at hsm_y ⊢
        exact sliceXY3_isAnalyticAtInfinity_newtonianPotential3D hc2 hs2 hWc2 hWb2 y z hsm_y
      · rw [hX2_eq x, hX2_set x]
        have hnx : R₀1 < ‖vec2 x z‖ :=
          ((le_max_left R₀1 R₀2).trans_lt hx).trans_le (abs_fst_le_norm_vec2 x z)
        obtain ⟨a, ha, L', ⟨hL0, hLB⟩, hsub⟩ := hZ1 x z hnx k hk
        exact ⟨a, ha, L', ⟨hL0, hLB.trans (le_max_left B1 B2)⟩, hsub⟩
      · rw [hY2_eq y, hY2_set y]
        have hny : R₀2 < ‖vec2 y z‖ :=
          ((le_max_right R₀1 R₀2).trans_lt hy).trans_le (abs_fst_le_norm_vec2 y z)
        obtain ⟨a, ha, L', ⟨hL0, hLB⟩, hsub⟩ := hZ2 y z hny k hk
        exact ⟨a, ha, L', ⟨hL0, hLB.trans (le_max_right B1 B2)⟩, hsub⟩
  have hisom_decay : ∀ (L : Euclid3 ≃ₗᵢ[ℝ] Euclid3),
      IsVeryModerateDecrease3D (L ⁻¹' W) (newtonianPotential3D (ρ ∘ L)) ∧
      IsModerateDecreaseN3D 2 (L ⁻¹' W) (partialDeriv3 1 0 0 (newtonianPotential3D (ρ ∘ L))) ∧
      IsModerateDecreaseN3D 2 (L ⁻¹' W) (partialDeriv3 0 1 0 (newtonianPotential3D (ρ ∘ L))) :=
    fun L ↦ by
      obtain ⟨C₀, hC₀, hv⟩ := hvmd
      have hvL : IsVeryModerateDecrease3D (L ⁻¹' W) (newtonianPotential3D (ρ ∘ L)) :=
        ⟨C₀, hC₀, fun p hp hp1 ↦ by
          rw [← newtonianPotential3D_comp_isometry L ρ p, ← L.norm_map p]
          exact hv (L p) hp (by rwa [L.norm_map])⟩
      have hdf : ∀ v : Euclid3, ‖v‖ = 1 →
          IsModerateDecreaseN3D 2 (L ⁻¹' W)
            (fun p ↦ fderiv ℝ (newtonianPotential3D (ρ ∘ L)) p v) := fun v hv1 ↦ by
        obtain ⟨Cx, hCx, hbx⟩ := hpderiv 1 0 0 (by omega)
        obtain ⟨Cy, hCy, hby⟩ := hpderiv 0 1 0 (by omega)
        obtain ⟨Cz, hCz, hbz⟩ := hpderiv 0 0 1 (by omega)
        refine ⟨Cx + Cy + Cz, by positivity, fun p hp hp1 ↦ ?_⟩
        have hdL : DifferentiableAt ℝ (newtonianPotential3D ρ) (L p) :=
          (hf_sm.differentiableOn (by simp)).differentiableAt (hWc.isOpen_compl.mem_nhds hp)
        have heq_f : newtonianPotential3D (ρ ∘ L) = newtonianPotential3D ρ ∘ L :=
          funext fun q ↦ (newtonianPotential3D_comp_isometry L ρ q).symm
        have hfd : fderiv ℝ (newtonianPotential3D (ρ ∘ L)) p v =
            fderiv ℝ (newtonianPotential3D ρ) (L p) (L v) := by
          rw [heq_f, (hdL.hasFDerivAt.comp p L.toContinuousLinearEquiv.hasFDerivAt).fderiv]; rfl
        have hLv : L v = (L v 0) • e30 + (L v 1) • e31 + (L v 2) • e32 := by
          rw [← vec3_eq_smul, vec3_eta]
        have hc0 : |L v 0| ≤ 1 := (abs_coord3_le_norm (L v) 0).trans_eq (by rw [L.norm_map, hv1])
        have hc1 : |L v 1| ≤ 1 := (abs_coord3_le_norm (L v) 1).trans_eq (by rw [L.norm_map, hv1])
        have hc2 : |L v 2| ≤ 1 := (abs_coord3_le_norm (L v) 2).trans_eq (by rw [L.norm_map, hv1])
        have hpL1 : 1 < ‖L p‖ := by rwa [L.norm_map]
        dsimp only; rw [hfd, hLv, map_add, map_add, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hbx' := hbx (L p) hp hpL1; rw [L.norm_map] at hbx'
        have hby' := hby (L p) hp hpL1; rw [L.norm_map] at hby'
        have hbz' := hbz (L p) hp hpL1; rw [L.norm_map] at hbz'
        simp only [partialDeriv3_succ_x_eq, partialDeriv3_zero_succ_y_eq,
          partialDeriv3_zero_zero_succ_z_eq, partialDeriv3_zero_eq] at hbx' hby' hbz'
        have ht0 : |L v 0 * fderiv ℝ (newtonianPotential3D ρ) (L p) e30| ≤ Cx / ‖p‖ ^ 2 := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc0).trans hbx'
        have ht1 : |L v 1 * fderiv ℝ (newtonianPotential3D ρ) (L p) e31| ≤ Cy / ‖p‖ ^ 2 := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hby'
        have ht2 : |L v 2 * fderiv ℝ (newtonianPotential3D ρ) (L p) e32| ≤ Cz / ‖p‖ ^ 2 := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc2).trans hbz'
        calc |L v 0 * _ + L v 1 * _ + L v 2 * _|
            ≤ |L v 0 * _ + L v 1 * _| + |L v 2 * _| := abs_add_le _ _
          _ ≤ |L v 0 * _| + |L v 1 * _| + |L v 2 * _| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ Cx / ‖p‖ ^ 2 + Cy / ‖p‖ ^ 2 + Cz / ‖p‖ ^ 2 := add_le_add (add_le_add ht0 ht1) ht2
          _ = (Cx + Cy + Cz) / ‖p‖ ^ 2 := by ring
      have he30 : ‖e30‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e30_def, norm_vec3_sq]; norm_num
      have he31 : ‖e31‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e31_def, norm_vec3_sq]; norm_num
      exact ⟨hvL, by simpa using hdf e30 he30, by simpa using hdf e31 he31⟩
  obtain ⟨hc_yz, hs_yz, hnn_yz, hne_yz, _, hWb_yz, hKW_yz⟩ := hisom_props swapYZ3
  obtain ⟨hc_cy, hs_cy, hnn_cy, hne_cy, _, hWb_cy, hKW_cy⟩ := hisom_props cycleXYZ3
  obtain ⟨R₀_xy, hR₀_xy, B_xy, hB_xy, _, hZ_xy⟩ :=
    sliceXY3_zero_bounds_newtonianPotential3D hρ_cont hρ_supp hρ_nn hρ_ne hWb hKW
  obtain ⟨R₀_xz, hR₀_xz, B_xz, hB_xz, _, hZ_xz⟩ :=
    sliceXY3_zero_bounds_newtonianPotential3D hc_yz hs_yz hnn_yz hne_yz hWb_yz hKW_yz
  obtain ⟨R₀_yz, hR₀_yz, B_yz, hB_yz, _, hZ_yz⟩ :=
    sliceXY3_zero_bounds_newtonianPotential3D hc_cy hs_cy hnn_cy hne_cy hWb_cy hKW_cy
  let R₀_all : ℝ := max (max R₀_xy R₀_xz) R₀_yz
  let R_all : ℝ := 8 * max (max B_xy B_xz) B_yz
  have hmono_int : ∀ {R₁ R₂ : ℝ} {Z : Set ℝ}, R₁ ≤ R₂ →
      InBoundedIntervals 4 R₁ Z → InBoundedIntervals 4 R₂ Z :=
    fun hle ⟨n, a, b, hn, hab, hsum, hcov⟩ ↦ ⟨n, a, b, hn, hab, hsum.trans hle, hcov⟩
  refine ⟨hWc, hWb, hf_sm,
    fun x ↦ ?_, fun y ↦ ?_, fun z ↦ ?_, hvmd, hpderiv,
    R₀_all, lt_max_of_lt_left (lt_max_of_lt_left hR₀_xy), 4, R_all,
    mul_pos (by norm_num) (lt_max_of_lt_left (lt_max_of_lt_left hB_xy)),
    fun x y hs m hm ↦ ?_, fun x z hs m hm ↦ ?_, fun y z hs m hm ↦ ?_⟩
  · obtain ⟨hvL, hxL, hyL⟩ := hisom_decay cycleXYZ3
    have h1 := hsliceZ_qn cycleXYZ3 hvL hxL hyL x
    have hset : sliceSetZ3 (cycleXYZ3 ⁻¹' W) x = sliceSetX3 W x := by
      ext q; simp [sliceSetZ3_def, sliceSetX3_def]
    have hfun : sliceZ3 (newtonianPotential3D (ρ ∘ cycleXYZ3)) x =
        sliceX3 (newtonianPotential3D ρ) x := funext fun q ↦ by
      dsimp [sliceZ3_def, sliceX3_def]
      rw [← newtonianPotential3D_comp_isometry cycleXYZ3 ρ, cycleXYZ3_vec3]
    rwa [hset, hfun] at h1
  · obtain ⟨hvL, hxL, hyL⟩ := hisom_decay swapYZ3
    have h1 := hsliceZ_qn swapYZ3 hvL hxL hyL y
    have hset : sliceSetZ3 (swapYZ3 ⁻¹' W) y = sliceSetY3 W y := by
      ext q; simp [sliceSetZ3_def, sliceSetY3_def]
    have hfun : sliceZ3 (newtonianPotential3D (ρ ∘ swapYZ3)) y =
        sliceY3 (newtonianPotential3D ρ) y := funext fun q ↦ by
      dsimp [sliceZ3_def, sliceY3_def]
      rw [← newtonianPotential3D_comp_isometry swapYZ3 ρ, swapYZ3_vec3]
    rwa [hset, hfun] at h1
  · exact hsliceZ_qn (LinearIsometryEquiv.refl ℝ Euclid3) hvmd
      (hpderiv 1 0 0 (by omega)) (hpderiv 0 1 0 (by omega)) z
  · exact hmono_int (mul_le_mul_of_nonneg_left
      ((le_max_left B_xy B_xz).trans (le_max_left _ _)) (by norm_num))
      (hZ_xy x y (((le_max_left R₀_xy R₀_xz).trans (le_max_left _ _)).trans_lt hs) m hm)
  · have hset : sliceSetXZ3 W x z = sliceSetXY3 (swapYZ3 ⁻¹' W) x z := by
      ext y; simp [sliceSetXZ3_def, sliceSetXY3_def]
    have hfun : sliceXZ3 (newtonianPotential3D ρ) x z =
        sliceXY3 (newtonianPotential3D (ρ ∘ swapYZ3)) x z := funext fun y ↦ by
      dsimp [sliceXZ3_def, sliceXY3_def]
      rw [← newtonianPotential3D_comp_isometry swapYZ3 ρ, swapYZ3_vec3]
    rw [hset, hfun]
    exact hmono_int (mul_le_mul_of_nonneg_left
      ((le_max_right B_xy B_xz).trans (le_max_left _ _)) (by norm_num))
      (hZ_xz x z (((le_max_right R₀_xy R₀_xz).trans (le_max_left _ _)).trans_lt hs) m hm)
  · have hset : sliceSetYZ3 W y z = sliceSetXY3 (cycleXYZ3 ⁻¹' W) y z := by
      ext x; simp [sliceSetYZ3_def, sliceSetXY3_def]
    have hfun : sliceYZ3 (newtonianPotential3D ρ) y z =
        sliceXY3 (newtonianPotential3D (ρ ∘ cycleXYZ3)) y z := funext fun x ↦ by
      dsimp [sliceYZ3_def, sliceXY3_def]
      rw [← newtonianPotential3D_comp_isometry cycleXYZ3 ρ, cycleXYZ3_vec3]
    rw [hset, hfun]
    exact hmono_int (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      (hZ_yz y z ((le_max_right _ R₀_yz).trans_lt hs) m hm)

/-- Lemma `\label{examples2}`, part 2a: If $\rho \ge 0$ is continuous, nonzero, and supported in
`Metric.ball 0 (R₀ / 2)` for $R_0 > 0$, then `newtonianPotential3D ρ` is quasi-normal outside
`Metric.closedBall 0 R₀`. -/
theorem newtonianPotential3D_isQuasiNormal3D_closedBall {ρ : Euclid3 → ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nonneg : ∀ q : Euclid3, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    (hsub : tsupport ρ ⊆ Metric.ball 0 (R₀ / 2)) :
    IsQuasiNormal3D (Metric.closedBall 0 R₀) (newtonianPotential3D ρ) := by
  have hKW : tsupport ρ ⊆ Metric.closedBall 0 R₀ := hsub.trans fun q hq ↦ by
    have h1 : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖q‖ ≤ R₀)
  obtain ⟨hvmd, hpderiv⟩ := newtonianPotential3D_decay_of_lower (c := 1 / 2) (by norm_num)
    hKW hρ_cont hρ_supp fun p hp _ q hq ↦ by
      have hpR : R₀ < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have hqR : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hq
      linarith [norm_sub_norm_le p q]
  exact newtonianPotential3D_isQuasiNormal3D_of_decay hρ_cont hρ_supp hρ_nonneg hρ_ne
    Metric.isClosed_closedBall Metric.isBounded_closedBall hKW hvmd hpderiv

/-- Lemma 0.15, part 2b: If $\rho \ge 0$ is continuous, nonzero,
and satisfies `tsupport ρ ⊆ Metric.ball 0 1`, then `newtonianPotential3D ρ` is quasi-normal
outside `tsupport ρ`. -/
theorem newtonianPotential3D_isQuasiNormal3D {ρ : Euclid3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nonneg : ∀ q : Euclid3, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    (hsub : tsupport ρ ⊆ Metric.ball 0 1) :
    IsQuasiNormal3D (tsupport ρ) (newtonianPotential3D ρ) := by
  have hne : ∃ q₀ : Euclid3, ρ q₀ ≠ 0 := by by_contra h; push Not at h; exact hρ_ne (funext h)
  obtain ⟨q₀, hq₀⟩ := hne
  have hKne : (tsupport ρ).Nonempty := ⟨q₀, subset_tsupport ρ (Function.mem_support.mpr hq₀)⟩
  obtain ⟨q₁, hq₁K, hmax⟩ := hρ_supp.exists_isMaxOn hKne continuous_norm.continuousOn
  have hq₁_lt : ‖q₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hq₁K
  obtain ⟨hvmd, hpderiv⟩ := newtonianPotential3D_decay_of_lower (sub_pos.mpr hq₁_lt)
    Subset.rfl hρ_cont hρ_supp fun p _ hp1 q hq ↦ by
      have htri := norm_sub_norm_le p q
      have hqn : ‖q‖ ≤ ‖q₁‖ := isMaxOn_iff.mp hmax q hq
      nlinarith [norm_nonneg q₁]
  exact newtonianPotential3D_isQuasiNormal3D_of_decay hρ_cont hρ_supp hρ_nonneg hρ_ne
    (isClosed_tsupport _) hρ_supp.isBounded Subset.rfl hvmd hpderiv

private lemma partialDeriv3_neg :
    ∀ (i j k : ℕ) (f : Euclid3 → ℝ) (p : Euclid3),
      partialDeriv3 i j k (fun q ↦ -f q) p = -partialDeriv3 i j k f p
  | 0, 0, 0, _, _ => by simp
  | i + 1, j, k, f, p => by
      have heq : (fun q ↦ fderiv ℝ (fun r ↦ -f r) q e30) = fun q ↦ -fderiv ℝ f q e30 :=
        funext fun q ↦ by change fderiv ℝ (-f) q e30 = _; rw [fderiv_neg]; rfl
      rw [partialDeriv3_succ_x_eq, heq, partialDeriv3_neg i j k, partialDeriv3_succ_x_eq]
  | 0, j + 1, k, f, p => by
      have heq : (fun q ↦ fderiv ℝ (fun r ↦ -f r) q e31) = fun q ↦ -fderiv ℝ f q e31 :=
        funext fun q ↦ by change fderiv ℝ (-f) q e31 = _; rw [fderiv_neg]; rfl
      rw [partialDeriv3_zero_succ_y_eq, heq, partialDeriv3_neg 0 j k, partialDeriv3_zero_succ_y_eq]
  | 0, 0, k + 1, f, p => by
      have heq : (fun q ↦ fderiv ℝ (fun r ↦ -f r) q e32) = fun q ↦ -fderiv ℝ f q e32 :=
        funext fun q ↦ by change fderiv ℝ (-f) q e32 = _; rw [fderiv_neg]; rfl
      rw [partialDeriv3_zero_zero_succ_z_eq, heq, partialDeriv3_neg 0 0 k,
        partialDeriv3_zero_zero_succ_z_eq]
termination_by i j k => i + j + k

/-- Negating a 3D quasi-normal function preserves `IsQuasiNormal3D`. -/
lemma isQuasiNormal3D_neg {W : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : IsQuasiNormal3D W f) : IsQuasiNormal3D W (fun p ↦ -f p) := by
  obtain ⟨hWc, hWb, hsm, hX, hY, hZ, ⟨C₀, hC₀, hvmd⟩, hpderiv,
    ⟨R₀, hR₀, S, R, hR, hZXY, hZXZ, hZYZ⟩⟩ := hf
  refine ⟨hWc, hWb, hsm.neg,
    fun x ↦ isQuasiNormal2D_neg (hX x),
    fun y ↦ isQuasiNormal2D_neg (hY y),
    fun z ↦ isQuasiNormal2D_neg (hZ z),
    ⟨C₀, hC₀, fun p hp hp1 ↦ by simpa using hvmd p hp hp1⟩,
    fun i j k h1 ↦ by
      obtain ⟨C, hC, hb⟩ := hpderiv i j k h1
      exact ⟨C, hC, fun p hp hp1 ↦ by rw [partialDeriv3_neg, abs_neg]; exact hb p hp hp1⟩,
    R₀, hR₀, S, R, hR,
    fun x y hs m hm ↦ by
      obtain ⟨n, a, b, hn, hab, hsum, hcov⟩ := hZXY x y hs m hm
      refine ⟨n, a, b, hn, hab, hsum, fun z ⟨hzW, hzz⟩ ↦ hcov ⟨hzW, ?_⟩⟩
      change iteratedDeriv m (-sliceXY3 f x y) z = 0 at hzz
      rw [iteratedDeriv_neg] at hzz; exact neg_eq_zero.mp hzz,
    fun x z hs m hm ↦ by
      obtain ⟨n, a, b, hn, hab, hsum, hcov⟩ := hZXZ x z hs m hm
      refine ⟨n, a, b, hn, hab, hsum, fun y ⟨hyW, hyz⟩ ↦ hcov ⟨hyW, ?_⟩⟩
      change iteratedDeriv m (-sliceXZ3 f x z) y = 0 at hyz
      rw [iteratedDeriv_neg] at hyz; exact neg_eq_zero.mp hyz,
    fun y z hs m hm ↦ by
      obtain ⟨n, a, b, hn, hab, hsum, hcov⟩ := hZYZ y z hs m hm
      refine ⟨n, a, b, hn, hab, hsum, fun x ⟨hxW, hxz⟩ ↦ hcov ⟨hxW, ?_⟩⟩
      change iteratedDeriv m (-sliceYZ3 f y z) x = 0 at hxz
      rw [iteratedDeriv_neg] at hxz; exact neg_eq_zero.mp hxz⟩

/-- Lemma `\label{examples2}`, part 3: If $\rho : \mathbb{R}^3 \to \mathbb{R}$ is smooth and
compactly supported (including $\rho \neq 0$ as stated in the paper), then `newtonianPotential3D ρ`
is globally quasi-split normal ($W = \emptyset$). -/
theorem newtonianPotential3D_isQuasiSplitNormal3D {ρ : Euclid3 → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_supp : HasCompactSupport ρ) :
    IsQuasiSplitNormal3D ∅ (newtonianPotential3D ρ) := by
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  obtain ⟨M₀, hKM₀⟩ := hρ_supp.isBounded.subset_ball 0
  let M : ℝ := max M₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hKM : tsupport ρ ⊆ Metric.ball 0 M := fun q hq ↦ by
    have hlt : ‖q‖ < M₀ := by simpa [Metric.mem_ball, dist_zero_right] using hKM₀ hq
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hlt (le_max_left M₀ 2)
  let f := newtonianPotential3D ρ
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]; intro p₀
    let R : ℝ := ‖p₀‖ + 1; let K_R : Set Euclid3 := Metric.closedBall 0 (M + R)
    let μ : Measure Euclid3 := volume.withDensity (fun z : Euclid3 ↦ ENNReal.ofReal ‖z‖⁻¹)
    have hμ_fin : μ K_R ≠ ⊤ := by
      rw [withDensity_apply _ measurableSet_closedBall]
      have hfin3 : (Module.finrank ℝ Euclid3 : ℝ) = 3 := by simp
      have hint := (TauCeti.integrableOn_norm_rpow_ball (E := Euclid3) (mu := volume)
        (s := -1) (by rw [hfin3]; norm_num) (R := M + R + 1)).setLIntegral_lt_top
      have hsub : K_R ⊆ Metric.ball (0 : Euclid3) (M + R + 1) := fun z hz ↦ by
        have h : ‖z‖ ≤ M + R := by simpa [K_R, Metric.mem_closedBall, dist_zero_right] using hz
        simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖z‖ < M + R + 1)
      have hle1 : ∫⁻ z in K_R, ENNReal.ofReal ‖z‖⁻¹ ≤
          ∫⁻ z in Metric.ball (0 : Euclid3) (M + R + 1), ENNReal.ofReal ‖z‖⁻¹ :=
        lintegral_mono_set hsub
      have heq2 : ∫⁻ z in Metric.ball (0 : Euclid3) (M + R + 1), ENNReal.ofReal ‖z‖⁻¹ =
          ∫⁻ z in Metric.ball (0 : Euclid3) (M + R + 1), ENNReal.ofReal (‖z‖ ^ (-1 : ℝ)) :=
        setLIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [Real.rpow_neg_one]
      exact ((hle1.trans_eq heq2).trans_lt hint).ne
    have hF_eq : EqOn f (fun p ↦ ∫ z in K_R, ρ (p - z) ∂μ) (Metric.ball 0 R) := fun p hp ↦ by
      dsimp [f, newtonianPotential3D_def]
      rw [← integral_sub_left_eq_self (fun q ↦ ρ q * ‖p - q‖⁻¹) volume p]
      simp_rw [sub_sub_cancel]
      have hcomp0 : ∀ z ∈ K_Rᶜ, ρ (p - z) * ‖z‖⁻¹ = 0 := fun z hz ↦ by
        have hz_gt : M + R < ‖z‖ := by
          simpa [K_R, Metric.mem_closedBall, dist_zero_right] using hz
        have hp_lt : ‖p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hp
        have hnz : p - z ∉ tsupport ρ := fun hm ↦ by
          have hpm : ‖p - z‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hm
          rw [norm_sub_rev] at hpm; linarith [norm_sub_norm_le z p]
        simp [image_eq_zero_of_notMem_tsupport hnz]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0,
        setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun z ↦ ρ (p - z))
          measurableSet_closedBall]
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul, mul_comm]
    have hf_ball : ContDiffOn ℝ ∞ f (Metric.ball 0 R) :=
      (contDiffOn_integral_of_continuousOn_iteratedFDeriv (F := fun p z ↦ ρ (p - z))
        Metric.isOpen_ball (isCompact_closedBall 0 (M + R)) hμ_fin
        (hρ_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
        (fun _ _ ↦ (hρ_smooth.comp (contDiff_id.sub contDiff_const)).contDiffOn) fun m ↦ by
          have hm : Continuous (iteratedFDeriv ℝ m ρ) := continuous_iff_continuousAt.mpr fun x ↦
            ((ContinuousOn.continuousOn_iteratedFDeriv hρ_smooth.contDiffOn isOpen_univ (by simp))
              x (mem_univ x)).continuousAt (isOpen_univ.mem_nhds (mem_univ x))
          refine (hm.comp (continuous_fst.sub continuous_snd)).continuousOn.congr fun pz _ ↦ ?_
          change iteratedFDeriv ℝ m (fun x ↦ ρ (x - pz.2)) pz.1 =
            iteratedFDeriv ℝ m ρ (pz.1 - pz.2)
          exact iteratedFDeriv_comp_sub _ _ _).congr hF_eq
    exact hf_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (by
      simp [Metric.mem_ball, dist_zero_right, R]))
  let R₀ : ℝ := 2 * M + 1
  have hR₀ : 0 < R₀ := by positivity
  have hsub_R₀ : tsupport ρ ⊆ Metric.ball 0 (R₀ / 2) := hKM.trans fun q hq ↦ by
    have : ‖q‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hq
    simpa [Metric.mem_ball, dist_zero_right, R₀] using (by linarith : ‖q‖ < (2 * M + 1) / 2)
  obtain ⟨⟨C₀, hC₀, hvmd_out⟩, hpderiv_out⟩ :=
    newtonianPotential3D_decay_of_lower (W := Metric.closedBall 0 R₀) (c := 1 / 2) (by norm_num)
      (hsub_R₀.trans fun q hq ↦ by
        have : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hq
        simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖q‖ ≤ R₀))
      hρ_cont hρ_supp fun p hp _ q hq ↦ by
        have hpR : R₀ < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
        have hqR : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsub_R₀ hq
        linarith [norm_sub_norm_le p q]
  have hmod_ext : ∀ (n : ℕ) (g : Euclid3 → ℝ) (Cg : ℝ), 0 < Cg →
      (∀ p ∈ (Metric.closedBall (0 : Euclid3) R₀)ᶜ, 1 < ‖p‖ → |g p| ≤ Cg / ‖p‖ ^ n) →
      Continuous g → ∃ C > 0, ∀ p : Euclid3, 1 < ‖p‖ → |g p| ≤ C / ‖p‖ ^ n :=
    fun n g Cg _ hg_out hg_cont ↦ by
      obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (0 : Euclid3) R₀).exists_bound_of_continuousOn
        hg_cont.continuousOn
      refine ⟨max Cg (max Bg 0 * R₀ ^ n) + 1, by positivity, fun p hp1 ↦ ?_⟩
      by_cases hpR : R₀ < ‖p‖
      · exact (hg_out p (by simpa [Metric.mem_closedBall, dist_zero_right] using hpR) hp1).trans
          (div_le_div_of_nonneg_right
            ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
      · push Not at hpR
        have hpB : |g p| ≤ max Bg 0 := by
          have hb := hBg p (by simpa [Metric.mem_closedBall, dist_zero_right] using hpR)
          rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
        rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hp1) n)]
        calc |g p| * ‖p‖ ^ n ≤ max Bg 0 * R₀ ^ n :=
              mul_le_mul hpB (pow_le_pow_left₀ (norm_nonneg _) hpR n) (by positivity)
                (le_max_right _ _)
          _ ≤ max Cg (max Bg 0 * R₀ ^ n) + 1 :=
              (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C₀', hC₀', hvmd_p⟩ := hmod_ext 1 f C₀ hC₀
    (fun p hp hp1 ↦ by simpa using hvmd_out p hp hp1) hf_smooth.continuous
  have hpderiv_global : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) ∅ (partialDeriv3 i j k f) := fun i j k h1 ↦ by
    obtain ⟨Cg, hCg, hg_out⟩ := hpderiv_out i j k h1
    have hg_cont : Continuous (partialDeriv3 i j k f) :=
      contDiffOn_univ.mp (contDiffOn_partialDeriv3 isOpen_univ hf_smooth.contDiffOn i j k)
        |>.continuous
    obtain ⟨Cg', hCg', hg_all⟩ := hmod_ext (i + j + k + 1) _ Cg hCg hg_out hg_cont
    exact ⟨Cg', hCg', fun p _ hp1 ↦ hg_all p hp1⟩
  let ψ : Euclid3 → ℝ := fun q ↦ max 0 (1 - ‖q‖)
  let ρs : ℝ → Euclid3 → ℝ := fun s q ↦ max (s * ρ q) 0 + ψ q
  have hsupp_s_sub : ∀ s : ℝ, Function.support (ρs s) ⊆ tsupport ρ ∪ Metric.closedBall 0 1 :=
    fun s q hq ↦ by
      by_cases h1 : q ∈ tsupport ρ
      · exact Or.inl h1
      · refine Or.inr ?_
        have hρ0 : ρ q = 0 := image_eq_zero_of_notMem_tsupport h1
        have hψ0 : ψ q ≠ 0 := by intro h; exact hq (by simp [ρs, hρ0, h])
        have hq1 : ‖q‖ ≤ 1 := by
          by_contra hlt; push Not at hlt; exact hψ0 (max_eq_left (by linarith))
        simpa [Metric.mem_closedBall, dist_zero_right] using hq1
  have hsupp_s : ∀ s : ℝ, HasCompactSupport (ρs s) := fun s ↦
    HasCompactSupport.of_support_subset_isCompact (hρ_supp.union (isCompact_closedBall 0 1))
      (hsupp_s_sub s)
  have hbranch :
      ∀ s : ℝ, IsQuasiNormal3D (Metric.closedBall 0 R₀) (newtonianPotential3D (ρs s)) :=
    fun s ↦ by
      have hts_sub : tsupport (ρs s) ⊆ Metric.ball 0 (R₀ / 2) :=
        (closure_minimal (hsupp_s_sub s)
          ((isClosed_tsupport _).union Metric.isClosed_closedBall)).trans
          (by rintro q (hq | hq)
              · exact hsub_R₀ hq
              · have hq1 : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
                simpa [Metric.mem_ball, dist_zero_right, R₀] using
                  (by linarith : ‖q‖ < (2 * M + 1) / 2))
      have hne_s : ρs s ≠ 0 := fun h ↦ by
        have h0 := congr_fun h 0; simp only [Pi.zero_apply] at h0
        have hψ0 : ψ 0 = 1 := by simp [ψ]
        have hge : 1 ≤ ρs s 0 := by dsimp [ρs]; linarith [le_max_right (s * ρ 0) 0]
        linarith
      exact newtonianPotential3D_isQuasiNormal3D_closedBall hR₀ (by fun_prop) (hsupp_s s)
        (fun q ↦ add_nonneg (le_max_right _ _) (le_max_left _ _)) hne_s hts_sub
  let f₁ : Euclid3 → ℝ := newtonianPotential3D (ρs 1)
  let f₂ : Euclid3 → ℝ := fun p ↦ -newtonianPotential3D (ρs (-1)) p
  have hf₁ : IsQuasiNormal3D (Metric.closedBall 0 R₀) f₁ := hbranch 1
  have hf₂ : IsQuasiNormal3D (Metric.closedBall 0 R₀) f₂ := isQuasiNormal3D_neg (hbranch (-1))
  have hsplit : ∀ p : Euclid3, f p = f₁ p + f₂ p := fun p ↦ by
    dsimp only [f, f₁, f₂, newtonianPotential3D_def]
    have heq : (fun q ↦ ρ q * ‖p - q‖⁻¹) =
        fun q ↦ ρs 1 q * ‖p - q‖⁻¹ - ρs (-1) q * ‖p - q‖⁻¹ := funext fun q ↦ by
      dsimp [ρs]; rcases le_or_gt 0 (ρ q) with h | h
      · rw [one_mul, neg_one_mul, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [one_mul, neg_one_mul, max_eq_right h.le, max_eq_left (by linarith)]; ring
    rw [heq, integral_sub (integrable_newtonianKernel3D (by fun_prop) (hsupp_s 1) p)
      (integrable_newtonianKernel3D (by fun_prop) (hsupp_s (-1)) p)]
    ring
  have h2d_qsn : ∀ (L : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (w : ℝ),
      IsQuasiSplitNormal2D ∅ (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) := fun L w ↦ by
    have hL_sm : ContDiff ℝ ∞ (newtonianPotential3D (ρ ∘ L)) := by
      rw [show newtonianPotential3D (ρ ∘ L) = f ∘ L from
        funext fun p ↦ (newtonianPotential3D_comp_isometry L ρ p).symm]
      exact hf_smooth.comp L.toContinuousLinearEquiv.contDiff
    have hsmZ : ContDiff ℝ ∞ (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) :=
      hL_sm.comp (contDiff_vec3_z2 w)
    have hc1 : Continuous (ρ ∘ (swapYZ3.trans L)) := hρ_cont.comp (swapYZ3.trans L).continuous
    have hs1 : HasCompactSupport (ρ ∘ (swapYZ3.trans L)) := by
      rw [HasCompactSupport, tsupport_comp_isometry3]
      exact (swapYZ3.trans L).toHomeomorph.isCompact_preimage.mpr hρ_supp
    have hc2 : Continuous (ρ ∘ (cycleXYZ3.trans L)) := hρ_cont.comp (cycleXYZ3.trans L).continuous
    have hs2 : HasCompactSupport (ρ ∘ (cycleXYZ3.trans L)) := by
      rw [HasCompactSupport, tsupport_comp_isometry3]
      exact (cycleXYZ3.trans L).toHomeomorph.isCompact_preimage.mpr hρ_supp
    have hXa : ∀ x : ℝ, IsAnalyticAtInfinity (sliceSetX2 ∅ x)
        (sliceX2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) x) := fun x ↦ by
      have hsm_x : ContDiffOn ℝ ∞ (sliceX2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) x)
          (sliceSetX2 ∅ x)ᶜ := (hsmZ.comp (contDiff_vec2_right x)).contDiffOn
      have hfun : sliceX2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) x =
          sliceXY3 (newtonianPotential3D (ρ ∘ (swapYZ3.trans L))) x w := funext fun y ↦ by
        change newtonianPotential3D (ρ ∘ L) (vec3 x y w) =
          newtonianPotential3D ((ρ ∘ L) ∘ swapYZ3) (vec3 x w y)
        rw [← newtonianPotential3D_comp_isometry swapYZ3 (ρ ∘ L), swapYZ3_vec3]
      have hset : sliceSetX2 (∅ : Set Euclid2) x = sliceSetXY3 ∅ x w := rfl
      rw [hfun, hset] at hsm_x ⊢
      exact sliceXY3_isAnalyticAtInfinity_newtonianPotential3D hc1 hs1
        isClosed_empty Bornology.isBounded_empty x w hsm_x
    have hYa : ∀ y : ℝ, IsAnalyticAtInfinity (sliceSetY2 ∅ y)
        (sliceY2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) y) := fun y ↦ by
      have hsm_y : ContDiffOn ℝ ∞ (sliceY2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) y)
          (sliceSetY2 ∅ y)ᶜ := (hsmZ.comp (contDiff_vec2_left y)).contDiffOn
      have hfun : sliceY2 (sliceZ3 (newtonianPotential3D (ρ ∘ L)) w) y =
          sliceXY3 (newtonianPotential3D (ρ ∘ (cycleXYZ3.trans L))) y w := funext fun x ↦ by
        change newtonianPotential3D (ρ ∘ L) (vec3 x y w) =
          newtonianPotential3D ((ρ ∘ L) ∘ cycleXYZ3) (vec3 y w x)
        rw [← newtonianPotential3D_comp_isometry cycleXYZ3 (ρ ∘ L), cycleXYZ3_vec3]
      have hset : sliceSetY2 (∅ : Set Euclid2) y = sliceSetXY3 ∅ y w := rfl
      rw [hfun, hset] at hsm_y ⊢
      exact sliceXY3_isAnalyticAtInfinity_newtonianPotential3D hc2 hs2
        isClosed_empty Bornology.isBounded_empty y w hsm_y
    have hvL : IsVeryModerateDecrease3D ∅ (newtonianPotential3D (ρ ∘ L)) :=
      ⟨C₀', hC₀', fun p _ hp1 ↦ by
        rw [← newtonianPotential3D_comp_isometry L ρ p, ← L.norm_map p]
        simpa using hvmd_p (L p) (by rwa [L.norm_map])⟩
    have hdfL : ∀ v : Euclid3, ‖v‖ = 1 →
        IsModerateDecreaseN3D 2 ∅ (fun p ↦ fderiv ℝ (newtonianPotential3D (ρ ∘ L)) p v) :=
      fun v hv1 ↦ by
        obtain ⟨Cx, hCx, hbx⟩ := hpderiv_global 1 0 0 (by omega)
        obtain ⟨Cy, hCy, hby⟩ := hpderiv_global 0 1 0 (by omega)
        obtain ⟨Cz, hCz, hbz⟩ := hpderiv_global 0 0 1 (by omega)
        refine ⟨Cx + Cy + Cz, by positivity, fun p _ hp1 ↦ ?_⟩
        have heq_f : newtonianPotential3D (ρ ∘ L) = f ∘ L :=
          funext fun q ↦ (newtonianPotential3D_comp_isometry L ρ q).symm
        have hfd : fderiv ℝ (newtonianPotential3D (ρ ∘ L)) p v = fderiv ℝ f (L p) (L v) := by
          rw [heq_f, ((hf_smooth.differentiable (by simp) (L p)).hasFDerivAt.comp p
            L.toContinuousLinearEquiv.hasFDerivAt).fderiv]; rfl
        have hLv : L v = (L v 0) • e30 + (L v 1) • e31 + (L v 2) • e32 := by
          rw [← vec3_eq_smul, vec3_eta]
        have hc0 : |L v 0| ≤ 1 := (abs_coord3_le_norm (L v) 0).trans_eq (by rw [L.norm_map, hv1])
        have hc1' : |L v 1| ≤ 1 := (abs_coord3_le_norm (L v) 1).trans_eq (by rw [L.norm_map, hv1])
        have hc2' : |L v 2| ≤ 1 := (abs_coord3_le_norm (L v) 2).trans_eq (by rw [L.norm_map, hv1])
        have hpL1 : 1 < ‖L p‖ := by rwa [L.norm_map]
        dsimp only; rw [hfd, hLv, map_add, map_add, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hbx' := hbx (L p) (by simp) hpL1; rw [L.norm_map] at hbx'
        have hby' := hby (L p) (by simp) hpL1; rw [L.norm_map] at hby'
        have hbz' := hbz (L p) (by simp) hpL1; rw [L.norm_map] at hbz'
        simp only [partialDeriv3_succ_x_eq, partialDeriv3_zero_succ_y_eq,
          partialDeriv3_zero_zero_succ_z_eq, partialDeriv3_zero_eq] at hbx' hby' hbz'
        have ht0 : |L v 0 * fderiv ℝ f (L p) e30| ≤ Cx / ‖p‖ ^ 2 := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc0).trans hbx'
        have ht1 : |L v 1 * fderiv ℝ f (L p) e31| ≤ Cy / ‖p‖ ^ 2 := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc1').trans hby'
        have ht2 : |L v 2 * fderiv ℝ f (L p) e32| ≤ Cz / ‖p‖ ^ 2 := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc2').trans hbz'
        calc |L v 0 * _ + L v 1 * _ + L v 2 * _|
            ≤ |L v 0 * _ + L v 1 * _| + |L v 2 * _| := abs_add_le _ _
          _ ≤ |L v 0 * _| + |L v 1 * _| + |L v 2 * _| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ Cx / ‖p‖ ^ 2 + Cy / ‖p‖ ^ 2 + Cz / ‖p‖ ^ 2 := add_le_add (add_le_add ht0 ht1) ht2
          _ = (Cx + Cy + Cz) / ‖p‖ ^ 2 := by ring
    have he30 : ‖e30‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e30_def, norm_vec3_sq]; norm_num
    have he31 : ‖e31‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e31_def, norm_vec3_sq]; norm_num
    obtain ⟨hv2, hx2, hy2⟩ := sliceZ3_decay_of_3D isClosed_empty hL_sm.contDiffOn hvL
      (by simpa using hdfL e30 he30) (by simpa using hdfL e31 he31) w
    have hqn_mono : ∀ {g2 : Euclid2 → ℝ} {W₂ : Set Euclid2},
        W₂ ⊆ Metric.closedBall 0 R₀ → IsQuasiNormal2D W₂ g2 →
        IsQuasiNormal2D (Metric.closedBall 0 R₀) g2 :=
      fun hsubW ⟨_, _, hsm2, hXa2, hYa2, ⟨C0, hC0, hv2'⟩, ⟨C1, hC1, hx2'⟩, ⟨C2, hC2, hy2'⟩,
        ⟨R0', hR0', B', hB', hzX2, hzY2⟩⟩ ↦ by
          have hana_mono : ∀ {W₁ W₁' : Set ℝ} {h : ℝ → ℝ}, W₁ ⊆ W₁' → IsClosed W₁' →
              Bornology.IsBounded W₁' → IsAnalyticAtInfinity W₁ h → IsAnalyticAtInfinity W₁' h :=
            fun {W₁ W₁' h} hsub1 hcl1 hbd1 ⟨_, _, hsm1, ⟨ε₁, hε₁, a, ha⟩, ⟨ε₂, hε₂, b, hb⟩⟩ ↦ by
              obtain ⟨S, hS⟩ := hbd1.subset_closedBall 0
              let S' : ℝ := max S 1
              have hS1 : 0 < S' + 1 := by positivity
              have hS_le : S ≤ S' := le_max_left S 1
              refine ⟨hcl1, hbd1, hsm1.mono (compl_subset_compl.mpr hsub1),
                ⟨min ε₁ (1 / (S' + 1)), by positivity, a, fun t ht ↦ ?_⟩,
                ⟨min ε₂ (1 / (S' + 1)), by positivity, b, fun t ht ↦ ?_⟩⟩
              · have ht1 : t ∈ Ioo 0 ε₁ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
                refine ⟨fun hW' ↦ ?_, (ha t ht1).2.1, (ha t ht1).2.2⟩
                have ht_lt : t < 1 / (S' + 1) := ht.2.trans_le (min_le_right _ _)
                have hinv_gt : S' + 1 < t⁻¹ := by
                  rw [one_div] at ht_lt
                  exact (lt_inv_comm₀ ht.1 hS1).mp ht_lt
                have hle_S : |t⁻¹| ≤ S := by
                  simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hS hW'
                linarith [le_abs_self t⁻¹, hS_le]
              · have ht2 : t ∈ Ioo (-ε₂) 0 :=
                  ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, ht.2⟩
                refine ⟨fun hW' ↦ ?_, (hb t ht2).2.1, (hb t ht2).2.2⟩
                have ht_gt : -(1 / (S' + 1)) < t :=
                  (neg_le_neg (min_le_right _ _)).trans_lt ht.1
                have hinv_gt : S' + 1 < |t⁻¹| := by
                  have hpos_nt : 0 < -t := neg_pos.mpr ht.2
                  have hlt_nt : -t < (S' + 1)⁻¹ := by rw [one_div] at ht_gt; linarith
                  have h1 : S' + 1 < (-t)⁻¹ := (lt_inv_comm₀ hpos_nt hS1).mp hlt_nt
                  rwa [abs_inv, abs_of_neg ht.2]
                have hle_S : |t⁻¹| ≤ S := by
                  simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hS hW'
                linarith [hS_le]
          refine ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall,
            hsm2.mono (compl_subset_compl.mpr hsubW),
            fun x ↦ hana_mono (fun y hy ↦ hsubW hy)
              (isClosed_isBounded_sliceSetX2 Metric.isClosed_closedBall
                Metric.isBounded_closedBall x).1
              (isClosed_isBounded_sliceSetX2 Metric.isClosed_closedBall
                Metric.isBounded_closedBall x).2 (hXa2 x),
            fun y ↦ hana_mono (fun x hx ↦ hsubW hx)
              (isClosed_isBounded_sliceSetY2 Metric.isClosed_closedBall
                Metric.isBounded_closedBall y).1
              (isClosed_isBounded_sliceSetY2 Metric.isClosed_closedBall
                Metric.isBounded_closedBall y).2 (hYa2 y),
            ⟨C0, hC0, fun q hq hq1 ↦ hv2' q (compl_subset_compl.mpr hsubW hq) hq1⟩,
            ⟨C1, hC1, fun q hq hq1 ↦ hx2' q (compl_subset_compl.mpr hsubW hq) hq1⟩,
            ⟨C2, hC2, fun q hq hq1 ↦ hy2' q (compl_subset_compl.mpr hsubW hq) hq1⟩,
            R0', hR0', B', hB',
            fun x hx k hk ↦ by
              obtain ⟨a, ha, L', hL', hsub'⟩ := hzX2 x hx k hk
              exact ⟨a, ha, L', hL', fun y ⟨hy1, hy2⟩ ↦ hsub' ⟨fun hyW ↦ hy1 (hsubW hyW), hy2⟩⟩,
            fun y hy k hk ↦ by
              obtain ⟨a, ha, L', hL', hsub'⟩ := hzY2 y hy k hk
              exact ⟨a, ha, L', hL', fun x ⟨hx1, hx2⟩ ↦ hsub' ⟨fun hxW ↦ hx1 (hsubW hxW), hx2⟩⟩⟩
    have hsub_slice : sliceSetZ3 (Metric.closedBall 0 R₀) w ⊆ Metric.closedBall 0 R₀ :=
      fun q hq ↦ by
        have h1 : ‖vec3 (q 0) (q 1) w‖ ≤ R₀ := by
          simpa [sliceSetZ3_def, Metric.mem_closedBall, dist_zero_right] using hq
        have h2 : ‖q‖ ≤ ‖vec3 (q 0) (q 1) w‖ := by
          simpa [vec2_eta] using norm_vec2_le_norm_vec3_xy (q 0) (q 1) w
        simpa [Metric.mem_closedBall, dist_zero_right] using h2.trans h1
    have hbranch_L : ∀ s : ℝ, IsQuasiNormal3D (Metric.closedBall 0 R₀)
        (newtonianPotential3D ((ρs s) ∘ L)) := fun s ↦ by
      have hcL : Continuous ((ρs s) ∘ L) := (by fun_prop : Continuous (ρs s)).comp L.continuous
      have hsL : HasCompactSupport ((ρs s) ∘ L) := by
        rw [HasCompactSupport, tsupport_comp_isometry3]
        exact L.toHomeomorph.isCompact_preimage.mpr (hsupp_s s)
      have hne_sL : ((ρs s) ∘ L) ≠ 0 := fun h ↦ by
        have h0 := congr_fun h 0; simp only [Function.comp_apply, map_zero, Pi.zero_apply] at h0
        have hψ0 : ψ 0 = 1 := by simp [ψ]
        have hge : 1 ≤ ρs s 0 := by dsimp [ρs]; linarith [le_max_right (s * ρ 0) 0]
        linarith
      have hts_sL : tsupport ((ρs s) ∘ L) ⊆ Metric.ball 0 (R₀ / 2) := by
        rw [tsupport_comp_isometry3]
        intro q hq
        have hts_sub : tsupport (ρs s) ⊆ Metric.ball 0 (R₀ / 2) :=
          (closure_minimal (hsupp_s_sub s)
            ((isClosed_tsupport _).union Metric.isClosed_closedBall)).trans
            (by rintro r (hr | hr)
                · exact hsub_R₀ hr
                · have hr1 : ‖r‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hr
                  simpa [Metric.mem_ball, dist_zero_right, R₀] using
                    (by linarith : ‖r‖ < (2 * M + 1) / 2))
        have hLq := hts_sub hq
        simpa [Metric.mem_ball, dist_zero_right] using hLq
      exact newtonianPotential3D_isQuasiNormal3D_closedBall hR₀ hcL hsL
        (fun q ↦ add_nonneg (le_max_right _ _) (le_max_left _ _)) hne_sL hts_sL
    refine ⟨isClosed_empty, Bornology.isBounded_empty, hsmZ.contDiffOn, hXa, hYa, hv2, hx2, hy2,
      R₀, hR₀, sliceZ3 (newtonianPotential3D ((ρs 1) ∘ L)) w,
      sliceZ3 (fun p ↦ -newtonianPotential3D ((ρs (-1)) ∘ L) p) w,
      hqn_mono hsub_slice ((hbranch_L 1).2.2.2.2.2.1 w),
      hqn_mono hsub_slice ((isQuasiNormal3D_neg (hbranch_L (-1))).2.2.2.2.2.1 w),
      fun q _ ↦ ?_⟩
    dsimp [sliceZ3_def]
    rw [← newtonianPotential3D_comp_isometry L ρ, ← newtonianPotential3D_comp_isometry L (ρs 1),
      ← newtonianPotential3D_comp_isometry L (ρs (-1))]
    exact hsplit (L (vec3 (q 0) (q 1) w))
  refine ⟨isClosed_empty, Bornology.isBounded_empty, hf_smooth.contDiffOn,
    fun x ↦ ?_, fun y ↦ ?_, fun z ↦ ?_,
    ⟨C₀', hC₀', fun p _ hp1 ↦ by simpa using hvmd_p p hp1⟩, hpderiv_global,
    R₀, hR₀, f₁, f₂, hf₁, hf₂, fun p _ ↦ hsplit p⟩
  · have h1 := h2d_qsn cycleXYZ3 x
    have hfun : sliceZ3 (newtonianPotential3D (ρ ∘ cycleXYZ3)) x = sliceX3 f x :=
      funext fun q ↦ by
        dsimp [sliceZ3_def, sliceX3_def, f]
        rw [← newtonianPotential3D_comp_isometry cycleXYZ3 ρ, cycleXYZ3_vec3]
    rwa [hfun] at h1
  · have h1 := h2d_qsn swapYZ3 y
    have hfun : sliceZ3 (newtonianPotential3D (ρ ∘ swapYZ3)) y = sliceY3 f y :=
      funext fun q ↦ by
        dsimp [sliceZ3_def, sliceY3_def, f]
        rw [← newtonianPotential3D_comp_isometry swapYZ3 ρ, swapYZ3_vec3]
    rwa [hfun] at h1
  · exact h2d_qsn (LinearIsometryEquiv.refl ℝ Euclid3) z

end Papers.arxiv_2403_09584
