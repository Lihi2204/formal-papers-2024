module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2412_09590.NonlocalDissipationLSC

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.PartitionOfUnity

/-!
# Product Weak Convergence for Density and Momentum Differences

This module proves weak $L^\gamma$ product-density convergence and weak $L^r$
($r = 2\gamma / (\gamma + 1)$) product-momentum difference convergence against bounded measurable
space-time weights (`arXiv:2412.09590 (v1)`, Section 3, `\eqref{today7}`–`\eqref{today15}`),
uniformly across the full range $\lambda \in (0, 1)$ without requiring a positive lower density
bound, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».tendsto_integral_prod_density_density`: weak $L^\gamma$ convergence of
  $\varrho_k(t, x)\varrho_k(t, y)$ to $\langle \nu^2_{t, x, y}; s_1 s_2\rangle$ against bounded
  measurable space-time weights.
- `Papers.«arxiv-2412.09590».tendsto_integral_prod_density_vel_diff`: weak $L^r$ convergence of
  $\varrho_k(t, x)\varrho_k(t, y)(\mathbf{u}_k(t, x) - \mathbf{u}_k(t, y))$ to
  $\langle \nu^2_{t, x, y}; s_1 s_2 (\mathbf{v}_1 - \mathbf{v}_2)\rangle$.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (`\eqref{today7}`–`\eqref{today15}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

/-! ### 1. Separable-to-$L^\infty$ weak $L^p$ product convergence engine -/

/-- Borel space instance on `AddCircle (2 * Real.pi)` via `AddCosetSpace.borelSpace`. -/
scoped instance instBorelSpaceAddCircleTwoPi : BorelSpace (AddCircle (2 * Real.pi)) :=
  AddCosetSpace.borelSpace
private noncomputable def timeTent (T h t : ℝ) : ℝ :=
  min 1 (max 0 ((t - h) / h)) * min 1 (max 0 ((T - h - t) / h))
private lemma continuous_timeTent (T h : ℝ) : Continuous (timeTent T h) :=
  (continuous_const.min (continuous_const.max
    ((continuous_id.sub continuous_const).div_const h))).mul
    (continuous_const.min (continuous_const.max
      ((continuous_const.sub continuous_id).div_const h)))
private lemma timeTent_mem_Icc (T h t : ℝ) : timeTent T h t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (le_min zero_le_one (le_max_left _ _)) (le_min zero_le_one (le_max_left _ _)),
    (mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (le_min zero_le_one (le_max_left _ _)) zero_le_one).trans_eq (one_mul 1)⟩

private lemma timeTent_eq_zero_of_notMem {T h t : ℝ} (hh : 0 < h) (ht : t ∉ Ioo 0 T) :
    timeTent T h t = 0 := by
  dsimp only [timeTent]; rcases le_or_gt t 0 with hle | hgt
  · have hneg : (t - h) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    rw [max_eq_left hneg, min_eq_right zero_le_one, zero_mul]
  · have hge : T ≤ t := not_lt.mp fun hlt ↦ ht ⟨hgt, hlt⟩
    have hneg : (T - h - t) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    rw [max_eq_left hneg, min_eq_right zero_le_one, mul_zero]

private lemma timeTent_eq_one_of_mem {T h t : ℝ} (hh : 0 < h)
    (ht : t ∈ Icc (2 * h) (T - 2 * h)) : timeTent T h t = 1 := by
  have h1 : 1 ≤ (t - h) / h := (le_div_iff₀ hh).mpr (by linarith [ht.1])
  have h2 : 1 ≤ (T - h - t) / h := (le_div_iff₀ hh).mpr (by linarith [ht.2])
  dsimp only [timeTent]; rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1,
    max_eq_right (zero_le_one.trans h2), min_eq_left h2, mul_one]

private lemma add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  calc (a + b) ^ q
      ≤ (2 * max a b) ^ q :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hq.le
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha q)
        · rw [max_eq_left hab]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb q)

private lemma exists_separable_uniform_approx {d : ℕ} {T h δ : ℝ} (_hT : 0 < T) (hh : 0 < h)
    {g : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ} (hg : Continuous g) (hδ : 0 < δ) :
    ∃ (N : ℕ) (η : Fin N → ℝ → ℝ) (ψ₁ ψ₂ : Fin N → C(PeriodicTorus d, ℝ)),
      (∀ m, Continuous (η m) ∧ ∀ t, t ∉ Ioo 0 T → η m t = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ x y : PeriodicTorus d,
        |timeTent T h t * g (t, x, y) - ∑ m : Fin N, η m t * ψ₁ m x * ψ₂ m y| ≤ δ := by
  classical
  let K_P : Set (ℝ × PeriodicTorus d × PeriodicTorus d) :=
    Icc 0 T ×ˢ (univ : Set (PeriodicTorus d)) ×ˢ (univ : Set (PeriodicTorus d))
  have hKP_comp : IsCompact K_P := isCompact_Icc.prod (isCompact_univ.prod isCompact_univ)
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKP_comp.uniformContinuousOn_of_continuous hg.continuousOn) δ hδ
  obtain ⟨St, hSt_cov⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T))).elim_finite_subcover
      (fun s : Icc (0 : ℝ) T ↦ Subtype.val ⁻¹' ball (s : ℝ) r)
      (fun _ ↦ isOpen_ball.preimage continuous_subtype_val)
      (fun s _ ↦ mem_iUnion.mpr ⟨s, mem_ball_self hr⟩)
  obtain ⟨Sx, hSx_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : PeriodicTorus d ↦ ball z r) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  let eSt : Fin St.card ≃ St := St.equivFin.symm
  let t_pt : Fin St.card → ℝ := fun i ↦ ((eSt i).1 : ℝ)
  have ht_mem : ∀ i : Fin St.card, t_pt i ∈ Icc 0 T := fun i ↦ (eSt i).1.2
  have hcov_t : Icc (0 : ℝ) T ⊆ ⋃ i : Fin St.card, ball (t_pt i) r := fun t ht ↦ by
    have hm := hSt_cov (mem_univ (⟨t, ht⟩ : Icc (0 : ℝ) T)); rw [mem_iUnion₂] at hm
    rcases hm with ⟨s, hsSt, hts⟩
    rw [mem_preimage, mem_ball] at hts
    exact mem_iUnion.mpr ⟨eSt.symm ⟨s, hsSt⟩, by simpa [t_pt] using hts⟩
  obtain ⟨α, hα_supp, hα_sum, hα_Icc, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun _ : Fin St.card ↦ isOpen_ball) isCompact_Icc hcov_t
  let eSx : Fin Sx.card ≃ Sx := Sx.equivFin.symm
  let z_pt : Fin Sx.card → PeriodicTorus d := fun j ↦ (eSx j).1
  have hcov_x : (univ : Set (PeriodicTorus d)) ⊆ ⋃ j : Fin Sx.card, ball (z_pt j) r := fun x hx ↦ by
    have hm := hSx_cov hx; rw [mem_iUnion₂] at hm
    rcases hm with ⟨w, hwSx, hxw⟩
    exact mem_iUnion.mpr ⟨eSx.symm ⟨w, hwSx⟩, by simpa [z_pt] using hxw⟩
  obtain ⟨ψ, hψ_supp, hψ_sum, hψ_Icc, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun _ : Fin Sx.card ↦ isOpen_ball) isCompact_univ hcov_x
  let eqv1 : Fin (Sx.card * Sx.card) ≃ Fin Sx.card × Fin Sx.card := finProdFinEquiv.symm
  let eqv : Fin (St.card * (Sx.card * Sx.card)) ≃ Fin St.card × (Fin Sx.card × Fin Sx.card) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) eqv1)
  let N : ℕ := St.card * (Sx.card * Sx.card)
  let η : Fin N → ℝ → ℝ := fun m t ↦
    g (t_pt (eqv m).1, z_pt (eqv m).2.1, z_pt (eqv m).2.2) * timeTent T h t * α (eqv m).1 t
  let ψ₁ : Fin N → C(PeriodicTorus d, ℝ) := fun m ↦ ψ (eqv m).2.1
  let ψ₂ : Fin N → C(PeriodicTorus d, ℝ) := fun m ↦ ψ (eqv m).2.2
  refine ⟨N, η, ψ₁, ψ₂, fun m ↦ ⟨((continuous_const.mul (continuous_timeTent T h)).mul
    (α (eqv m).1).continuous), fun t ht ↦ by
      dsimp only [η]; rw [timeTent_eq_zero_of_notMem hh ht, mul_zero, zero_mul]⟩,
    fun t ht x y ↦ ?_⟩
  have hsum_t : ∑ i : Fin St.card, α i t = 1 := by simpa using hα_sum ht
  have hsum_x : ∀ w : PeriodicTorus d, ∑ j : Fin Sx.card, ψ j w = 1 := fun w ↦ by
    simpa using hψ_sum (mem_univ w)
  have hsum_all : ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
      α i t * ψ j x * ψ l y = 1 := by
    calc ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card, α i t * ψ j x * ψ l y
        = ∑ i : Fin St.card, ∑ j : Fin Sx.card, (α i t * ψ j x) * ∑ l : Fin Sx.card, ψ l y :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
      _ = ∑ i : Fin St.card, α i t * ∑ j : Fin Sx.card, ψ j x := by
          simp_rw [hsum_x y, mul_one, ← Finset.mul_sum]
      _ = 1 := by simp_rw [hsum_x x, mul_one, hsum_t]
  have hreindex : ∑ m : Fin N, η m t * ψ₁ m x * ψ₂ m y =
      timeTent T h t * ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
        g (t_pt i, z_pt j, z_pt l) * (α i t * ψ j x * ψ l y) := by
    dsimp only [η, ψ₁, ψ₂]
    rw [Equiv.sum_comp eqv (fun p : Fin St.card × (Fin Sx.card × Fin Sx.card) ↦
      g (t_pt p.1, z_pt p.2.1, z_pt p.2.2) * timeTent T h t * α p.1 t *
        ψ p.2.1 x * ψ p.2.2 y), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hreindex, ← mul_sub]; have htent := timeTent_mem_Icc T h t
  rw [abs_mul, abs_of_nonneg htent.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) htent.2).trans ?_
  have h1 : g (t, x, y) - ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
      g (t_pt i, z_pt j, z_pt l) * (α i t * ψ j x * ψ l y) =
      ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
        (g (t, x, y) - g (t_pt i, z_pt j, z_pt l)) * (α i t * ψ j x * ψ l y) := by
    conv_lhs => rw [← mul_one (g (t, x, y)), ← hsum_all]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul]
  rw [h1]
  calc |∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
        (g (t, x, y) - g (t_pt i, z_pt j, z_pt l)) * (α i t * ψ j x * ψ l y)|
      ≤ ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
          |(g (t, x, y) - g (t_pt i, z_pt j, z_pt l)) * (α i t * ψ j x * ψ l y)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
          δ * (α i t * ψ j x * ψ l y) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ by
          have h_nn : 0 ≤ α i t * ψ j x * ψ l y :=
            mul_nonneg (mul_nonneg (hα_Icc i t).1 (hψ_Icc j x).1) (hψ_Icc l y).1
          rw [abs_mul, abs_of_nonneg h_nn]
          by_cases h0 : α i t = 0 ∨ ψ j x = 0 ∨ ψ l y = 0
          · rcases h0 with h0 | h0 | h0 <;> simp [h0]
          · push Not at h0
            have hd_prod : dist (t, (x, y)) (t_pt i, (z_pt j, z_pt l)) < r := by
              rw [Prod.dist_eq, Prod.dist_eq]
              exact max_lt (hα_supp i (subset_tsupport (α i) h0.1))
                (max_lt (hψ_supp j (subset_tsupport (ψ j) h0.2.1))
                  (hψ_supp l (subset_tsupport (ψ l) h0.2.2)))
            have hdiff := huc (t, (x, y)) ⟨ht, mem_univ _, mem_univ _⟩
              (t_pt i, (z_pt j, z_pt l)) ⟨ht_mem i, mem_univ _, mem_univ _⟩ hd_prod
            rw [Real.dist_eq] at hdiff; exact mul_le_mul_of_nonneg_right hdiff.le h_nn
    _ = δ := by
        have hpull : (∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
            δ * (α i t * ψ j x * ψ l y)) =
            δ * ∑ i : Fin St.card, ∑ j : Fin Sx.card, ∑ l : Fin Sx.card,
              α i t * ψ j x * ψ l y := by simp only [Finset.mul_sum]
        rw [hpull, hsum_all, mul_one]

private lemma tendsto_integral_mul_of_separable_of_rpow_bound {d : ℕ} {T p_exp M_p : ℝ}
    (hT : 0 < T) (hp : 1 < p_exp) (hMp0 : 0 ≤ M_p)
    {F : ℕ → ℝ × PeriodicTorus d × PeriodicTorus d → ℝ}
    {F_lim : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ}
    (hF_m : ∀ k, AEStronglyMeasurable (F k) ((volume.restrict (Ioo 0 T)).prod volume))
    (hF_lim_m : AEStronglyMeasurable F_lim ((volume.restrict (Ioo 0 T)).prod volume))
    (hF_rpow : ∀ k, Integrable (fun q ↦ |F k q| ^ p_exp) ((volume.restrict (Ioo 0 T)).prod volume) ∧
      ∫ q, |F k q| ^ p_exp ∂((volume.restrict (Ioo 0 T)).prod volume) ≤ M_p)
    (hF_lim_rpow : Integrable (fun q ↦ |F_lim q| ^ p_exp)
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      ∫ q, |F_lim q| ^ p_exp ∂((volume.restrict (Ioo 0 T)).prod volume) ≤ M_p)
    (hsep : ∀ (η : ℝ → ℝ), Continuous η → (∀ t, t ∉ Ioo 0 T → η t = 0) →
      ∀ (ψ₁ ψ₂ : C(PeriodicTorus d, ℝ)),
        Tendsto (fun k ↦ ∫ q, (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * F k q
          ∂((volume.restrict (Ioo 0 T)).prod volume)) atTop
          (𝓝 (∫ q, (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * F_lim q
            ∂((volume.restrict (Ioo 0 T)).prod volume))))
    {W : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ}
    (hW_m : AEStronglyMeasurable W ((volume.restrict (Ioo 0 T)).prod volume))
    (hW_bd : ∃ B : ℝ, ∀ᵐ q ∂((volume.restrict (Ioo 0 T)).prod volume), |W q| ≤ B) :
    Tendsto (fun k ↦ ∫ q, W q * F k q ∂((volume.restrict (Ioo 0 T)).prod volume)) atTop
      (𝓝 (∫ q, W q * F_lim q ∂((volume.restrict (Ioo 0 T)).prod volume))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_P := inferInstance
  obtain ⟨B_W, hBW⟩ := hW_bd
  let B' : ℝ := max B_W 0 + 1
  have hB'_pos : 0 < B' := by positivity
  have hW_le : ∀ᵐ q ∂μ_P, ‖W q‖ ≤ B' :=
    hBW.mono fun q hq ↦ by
      rw [Real.norm_eq_abs]; exact hq.trans ((le_max_left _ _).trans (by linarith))
  let q_exp : ℝ := p_exp.conjExponent
  have hpq : p_exp.HolderConjugate q_exp := Real.HolderConjugate.conjExponent hp
  have hp_pos : 0 < p_exp := zero_lt_one.trans hp
  have hq_pos : 0 < q_exp := hpq.symm.pos
  have hF_int1 : ∀ k, Integrable (F k) μ_P := fun k ↦
    integrable_of_integrable_norm_rpow (hF_m k) hp.le
      (by simpa only [Real.norm_eq_abs] using (hF_rpow k).1)
  have hF_lim_int1 : Integrable F_lim μ_P :=
    integrable_of_integrable_norm_rpow hF_lim_m hp.le
      (by simpa only [Real.norm_eq_abs] using hF_lim_rpow.1)
  rw [Metric.tendsto_atTop]; intro ε hε
  let α : ℝ := ((ε / (8 * (M_p + 1))) ^ (1 / p_exp))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hα_term : (α ^ p_exp / p_exp) * M_p ≤ ε / 8 := by
    have hpow : α ^ p_exp = ε / (8 * (M_p + 1)) := by
      dsimp only [α]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hpow]
    calc (ε / (8 * (M_p + 1)) / p_exp) * M_p
        ≤ (ε / (8 * (M_p + 1))) * (M_p + 1) :=
          mul_le_mul (div_le_self (by positivity) hp.le)
            (le_add_of_nonneg_right zero_le_one) hMp0 (by positivity)
      _ = ε / 8 := by field_simp
  let C_α : ℝ := α⁻¹ ^ q_exp / q_exp
  have hCα_pos : 0 < C_α := by positivity
  let η_target : ℝ := (ε / 8) / C_α
  have hη_pos : 0 < η_target := div_pos (by positivity) hCα_pos
  let δ₁ : ℝ := η_target / (3 * 4 ^ q_exp)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hW_memLp : MemLp W (ENNReal.ofReal q_exp) μ_P := MemLp.of_bound hW_m B' hW_le
  obtain ⟨g, hg_int_le, _⟩ :=
    hW_memLp.exists_boundedContinuous_integral_rpow_sub_le hq_pos hδ₁_pos
  set V_tor2 : ℝ := (2 * Real.pi) ^ d * (2 * Real.pi) ^ d
  have hV_pos : 0 < V_tor2 := by positivity
  let h : ℝ := min (T / 8) (δ₁ / (4 * (‖g‖ ^ q_exp + 1) * V_tor2))
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  let δ₂ : ℝ := (δ₁ / (T * V_tor2 + 1)) ^ (1 / q_exp)
  have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨N, η_s, ψ₁_s, ψ₂_s, hη_s, hS_approx⟩ :=
    exists_separable_uniform_approx hT hh_pos g.continuous hδ₂_pos
  let S : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ :=
    fun q ↦ ∑ m : Fin N, η_s m q.1 * ψ₁_s m q.2.1 * ψ₂_s m q.2.2
  have hS_cont : Continuous S := by
    have haux : ∀ s : Finset (Fin N),
        Continuous (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          ∑ m ∈ s, η_s m q.1 * ψ₁_s m q.2.1 * ψ₂_s m q.2.2) := fun s ↦ by
      refine Finset.induction_on s (by simpa using continuous_const) fun m s hm ih ↦ ?_
      simp_rw [Finset.sum_insert hm]
      exact ((((hη_s m).1.comp continuous_fst).mul
        ((ψ₁_s m).continuous.comp (continuous_fst.comp continuous_snd))).mul
        ((ψ₂_s m).continuous.comp (continuous_snd.comp continuous_snd))).add ih
    exact haux Finset.univ
  have hS_bd_Icc : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      q.1 ∈ Icc 0 T → |S q| ≤ ‖g‖ + δ₂ := by
    rintro ⟨t, x, y⟩ hq
    have h1 := hS_approx t hq x y; rw [abs_sub_comm] at h1
    have h2 : |timeTent T h t * g (t, x, y)| ≤ ‖g‖ := by
      rw [abs_mul, abs_of_nonneg (timeTent_mem_Icc T h t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (timeTent_mem_Icc T h t).2).trans
        (Real.norm_eq_abs _ ▸ BoundedContinuousFunction.norm_coe_le_norm g (t, x, y))
    have htri := abs_add_le (S (t, x, y) - timeTent T h t * g (t, x, y))
      (timeTent T h t * g (t, x, y))
    rw [sub_add_cancel] at htri; dsimp only [S] at htri ⊢; linarith
  have hWS_bd : ∀ᵐ q ∂μ_P, |W q - S q| ≤ B' + (‖g‖ + δ₂) := by
    filter_upwards [hW_le, Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqW hqt
    rw [Real.norm_eq_abs] at hqW
    exact (abs_sub _ _).trans (add_le_add hqW (hS_bd_Icc q (Ioo_subset_Icc_self hqt)))
  have hWS_q_int : Integrable (fun q ↦ |W q - S q| ^ q_exp) μ_P :=
    Integrable.of_bound
      (((hW_m.sub hS_cont.aestronglyMeasurable).norm.aemeasurable.pow_const
        q_exp).aestronglyMeasurable.congr (Eventually.of_forall fun q ↦ by simp [Real.norm_eq_abs]))
      ((B' + (‖g‖ + δ₂)) ^ q_exp)
      (hWS_bd.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) hq hq_pos.le)
  -- Bound `∫ |W - S|^q ∂μ_P ≤ η_target`
  have hWS_q_le : ∫ q, |W q - S q| ^ q_exp ∂μ_P ≤ η_target := by
    have h1_int : Integrable (fun q ↦ ‖W q - g q‖ ^ q_exp) μ_P :=
      Integrable.of_bound
        (((hW_m.sub g.continuous.aestronglyMeasurable).norm.aemeasurable.pow_const
          q_exp).aestronglyMeasurable)
        ((B' + ‖g‖) ^ q_exp)
        (hW_le.mono fun q hqW ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add hqW
              (BoundedContinuousFunction.norm_coe_le_norm g q))) hq_pos.le)
    have h2_cont : Continuous (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        |(1 - timeTent T h q.1) * g q| ^ q_exp) :=
      (((continuous_const.sub ((continuous_timeTent T h).comp continuous_fst)).mul
        g.continuous).abs).rpow_const fun _ ↦ Or.inr hq_pos.le
    have h2_int : Integrable (fun q ↦ |(1 - timeTent T h q.1) * g q| ^ q_exp) μ_P :=
      Integrable.of_bound h2_cont.aestronglyMeasurable (‖g‖ ^ q_exp)
        (Eventually.of_forall fun q ↦ by
          have ht := timeTent_mem_Icc T h q.1
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq_pos.le
          rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans
            (Real.norm_eq_abs _ ▸ BoundedContinuousFunction.norm_coe_le_norm g q))
    have h3_cont : Continuous (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        |timeTent T h q.1 * g q - S q| ^ q_exp) :=
      (((((continuous_timeTent T h).comp continuous_fst).mul g.continuous).sub
        hS_cont).abs).rpow_const fun _ ↦ Or.inr hq_pos.le
    have h3_int : Integrable (fun q ↦ |timeTent T h q.1 * g q - S q| ^ q_exp) μ_P :=
      Integrable.of_bound h3_cont.aestronglyMeasurable (δ₂ ^ q_exp)
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
          fun q hqt ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _)
              (hS_approx q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) hq_pos.le)
    have hvol_S : (volume : Measure (PeriodicTorus d × PeriodicTorus d)).real univ = V_tor2 := by
      change (volume.prod volume).real univ = V_tor2
      rw [← Set.univ_prod_univ, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real_def, volume_real_periodicTorus_univ]
    have h2_le : ∫ q, |(1 - timeTent T h q.1) * g q| ^ q_exp ∂μ_P ≤ δ₁ := by
      let E_bad : Set ℝ := (Icc (2 * h) (T - 2 * h))ᶜ
      have hE_meas : MeasurableSet E_bad := isClosed_Icc.measurableSet.compl
      have hbad_vol : μ_T.real E_bad ≤ 4 * h := by
        have hsub : E_bad ∩ Ioo 0 T ⊆ Ioo 0 (2 * h) ∪ Ioo (T - 2 * h) T :=
          fun t ⟨htc, ht0, htT⟩ ↦ by
            rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at htc
            exact htc.imp (fun h1 ↦ ⟨ht0, h1⟩) (fun h2 ↦ ⟨h2, htT⟩)
        have hm_le : μ_T E_bad ≤ ENNReal.ofReal (4 * h) := by
          rw [Measure.restrict_apply hE_meas]
          calc volume (E_bad ∩ Ioo 0 T)
              ≤ volume (Ioo 0 (2 * h) ∪ Ioo (T - 2 * h) T) := measure_mono hsub
            _ ≤ volume (Ioo 0 (2 * h)) + volume (Ioo (T - 2 * h) T) := measure_union_le _ _
            _ = ENNReal.ofReal (2 * h) + ENNReal.ofReal (2 * h) := by
                rw [Real.volume_Ioo, Real.volume_Ioo, sub_zero,
                  show T - (T - 2 * h) = 2 * h by ring]
            _ = ENNReal.ofReal (4 * h) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      let ind_bad : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ :=
        (E_bad ×ˢ (univ : Set (PeriodicTorus d × PeriodicTorus d))).indicator (fun _ ↦ ‖g‖ ^ q_exp)
      have hind_int : Integrable ind_bad μ_P :=
        (integrable_const (‖g‖ ^ q_exp)).indicator (hE_meas.prod MeasurableSet.univ)
      have hpt_bad : ∀ q, |(1 - timeTent T h q.1) * g q| ^ q_exp ≤ ind_bad q := fun q ↦ by
        by_cases hq : q.1 ∈ E_bad
        · dsimp only [ind_bad]; rw [indicator_of_mem (show q ∈ E_bad ×ˢ univ from ⟨hq, mem_univ _⟩)]
          have ht := timeTent_mem_Icc T h q.1
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq_pos.le
          rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans
            (Real.norm_eq_abs _ ▸ BoundedContinuousFunction.norm_coe_le_norm g q)
        · rw [mem_compl_iff, Classical.not_not] at hq
          dsimp only [ind_bad]; rw [indicator_of_notMem (show q ∉ E_bad ×ˢ univ from fun hm ↦
            absurd hq hm.1), timeTent_eq_one_of_mem hh_pos hq, sub_self, zero_mul,
            abs_zero, Real.zero_rpow hq_pos.ne']
      calc ∫ q, |(1 - timeTent T h q.1) * g q| ^ q_exp ∂μ_P
          ≤ ∫ q, ind_bad q ∂μ_P := integral_mono h2_int hind_int hpt_bad
        _ = μ_P.real (E_bad ×ˢ univ) * ‖g‖ ^ q_exp := by
            dsimp only [ind_bad]
            rw [integral_indicator_const _ (hE_meas.prod MeasurableSet.univ), smul_eq_mul]
        _ = (μ_T.real E_bad * V_tor2) * ‖g‖ ^ q_exp := by
            rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
              ← Measure.real_def, hvol_S]
        _ ≤ (4 * h * V_tor2) * (‖g‖ ^ q_exp + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hbad_vol hV_pos.le)
              (by linarith) (by positivity) (by positivity)
        _ ≤ δ₁ := by
            have hm := mul_le_mul_of_nonneg_right
              (min_le_right _ _ : h ≤ δ₁ / (4 * (‖g‖ ^ q_exp + 1) * V_tor2))
              (show 0 ≤ 4 * V_tor2 * (‖g‖ ^ q_exp + 1) by positivity)
            have hsimp : (δ₁ / (4 * (‖g‖ ^ q_exp + 1) * V_tor2)) *
                (4 * V_tor2 * (‖g‖ ^ q_exp + 1)) = δ₁ := by
              field_simp [hV_pos.ne', (show 0 < ‖g‖ ^ q_exp + 1 by positivity).ne']
            linarith [show (4 * h * V_tor2) * (‖g‖ ^ q_exp + 1) =
              h * (4 * V_tor2 * (‖g‖ ^ q_exp + 1)) by ring]
    have h3_le : ∫ q, |timeTent T h q.1 * g q - S q| ^ q_exp ∂μ_P ≤ δ₁ := by
      have hvol_P : μ_P.real univ = T * V_tor2 := by
        rw [← Set.univ_prod_univ, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
          Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le,
          ← Measure.real_def, hvol_S]
      calc ∫ q, |timeTent T h q.1 * g q - S q| ^ q_exp ∂μ_P
          ≤ ∫ _q, δ₂ ^ q_exp ∂μ_P :=
            integral_mono_ae h3_int (integrable_const _)
              ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
                fun q hqt ↦ Real.rpow_le_rpow (abs_nonneg _)
                  (hS_approx q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) hq_pos.le)
        _ = (T * V_tor2) * δ₂ ^ q_exp := by rw [integral_const, hvol_P, smul_eq_mul]
        _ ≤ (T * V_tor2 + 1) * δ₂ ^ q_exp :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ₁ := by
            dsimp only [δ₂]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one,
              mul_div_cancel₀ _ (by positivity)]
    -- Combine via `add_rpow_le_two_rpow` twice
    have hpt_3 : ∀ q, |W q - S q| ^ q_exp ≤
        4 ^ q_exp * (‖W q - g q‖ ^ q_exp + (|(1 - timeTent T h q.1) * g q| ^ q_exp +
          |timeTent T h q.1 * g q - S q| ^ q_exp)) := fun q ↦ by
      have htri1 : |W q - S q| ≤ ‖W q - g q‖ +
          (|(1 - timeTent T h q.1) * g q| + |timeTent T h q.1 * g q - S q|) := by
        have hsplit : W q - S q = (W q - g q) +
            ((1 - timeTent T h q.1) * g q + (timeTent T h q.1 * g q - S q)) := by ring
        rw [hsplit, Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      have hr1 := (Real.rpow_le_rpow (abs_nonneg _) htri1 hq_pos.le).trans
        (add_rpow_le_two_rpow (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)) hq_pos)
      have hr2 := add_rpow_le_two_rpow (abs_nonneg ((1 - timeTent T h q.1) * g q))
        (abs_nonneg (timeTent T h q.1 * g q - S q)) hq_pos
      have h2_le_4 : (2 : ℝ) ^ q_exp ≤ 4 ^ q_exp :=
        Real.rpow_le_rpow zero_le_two (by norm_num) hq_pos.le
      have h22 : (2 : ℝ) ^ q_exp * 2 ^ q_exp = 4 ^ q_exp := by
        rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
      have hm1 : 2 ^ q_exp * ‖W q - g q‖ ^ q_exp ≤ 4 ^ q_exp * ‖W q - g q‖ ^ q_exp :=
        mul_le_mul_of_nonneg_right h2_le_4 (Real.rpow_nonneg (norm_nonneg _) _)
      have hm2 := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ (2 : ℝ) ^ q_exp by positivity)
      linarith [show 2 ^ q_exp * (2 ^ q_exp * (|(1 - timeTent T h q.1) * g q| ^ q_exp +
          |timeTent T h q.1 * g q - S q| ^ q_exp)) =
        4 ^ q_exp * (|(1 - timeTent T h q.1) * g q| ^ q_exp +
          |timeTent T h q.1 * g q - S q| ^ q_exp) by rw [← mul_assoc, h22]]
    calc ∫ q, |W q - S q| ^ q_exp ∂μ_P
        ≤ ∫ q, 4 ^ q_exp * (‖W q - g q‖ ^ q_exp +
            (|(1 - timeTent T h q.1) * g q| ^ q_exp +
              |timeTent T h q.1 * g q - S q| ^ q_exp)) ∂μ_P :=
          integral_mono hWS_q_int
            ((int_add_fn h1_int (int_add_fn h2_int h3_int)).const_mul (4 ^ q_exp)) hpt_3
      _ = 4 ^ q_exp * ((∫ q, ‖W q - g q‖ ^ q_exp ∂μ_P) +
            ((∫ q, |(1 - timeTent T h q.1) * g q| ^ q_exp ∂μ_P) +
              (∫ q, |timeTent T h q.1 * g q - S q| ^ q_exp ∂μ_P))) := by
          rw [integral_const_mul, integral_add_fn' h1_int (int_add_fn h2_int h3_int),
            integral_add_fn' h2_int h3_int]
      _ ≤ 4 ^ q_exp * (δ₁ + (δ₁ + δ₁)) :=
          mul_le_mul_of_nonneg_left (add_le_add hg_int_le (add_le_add h2_le h3_le))
            (by positivity)
      _ = η_target := by dsimp only [δ₁]; field_simp; ring
  -- Step 3: Young-inequality tail bound valid for every `G` with `∫ |G|^p ≤ M_p`
  have hyoung_err : ∀ {G_fn : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ},
      Integrable G_fn μ_P → Integrable (fun q ↦ |G_fn q| ^ p_exp) μ_P →
      (∫ q, |G_fn q| ^ p_exp ∂μ_P ≤ M_p) →
      |(∫ q, W q * G_fn q ∂μ_P) - (∫ q, S q * G_fn q ∂μ_P)| ≤ ε / 4 := by
    intro G_fn hG1 hGp hGp_bd
    have hWG_int : Integrable (fun q ↦ W q * G_fn q) μ_P :=
      hG1.bdd_mul (c := B') hW_m hW_le
    have hSG_int : Integrable (fun q ↦ S q * G_fn q) μ_P :=
      hG1.bdd_mul (c := ‖g‖ + δ₂) hS_cont.aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
          fun q hqt ↦ by rw [Real.norm_eq_abs]; exact hS_bd_Icc q (Ioo_subset_Icc_self hqt))
    rw [← integral_sub hWG_int hSG_int]
    have hpt_y : ∀ q, ‖W q * G_fn q - S q * G_fn q‖ ≤
        C_α * |W q - S q| ^ q_exp + (α ^ p_exp / p_exp) * |G_fn q| ^ p_exp := fun q ↦ by
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      have hmul_eq : |W q - S q| * |G_fn q| = (α * |G_fn q|) * (α⁻¹ * |W q - S q|) := by
        field_simp [hα_pos.ne']
      rw [hmul_eq]
      have hy := Real.young_inequality_of_nonneg (mul_nonneg hα_pos.le (abs_nonneg (G_fn q)))
        (mul_nonneg (inv_nonneg.mpr hα_pos.le) (abs_nonneg (W q - S q))) hpq
      rw [Real.mul_rpow hα_pos.le (abs_nonneg (G_fn q)),
        Real.mul_rpow (inv_nonneg.mpr hα_pos.le) (abs_nonneg (W q - S q))] at hy
      exact hy.trans_eq (by dsimp only [C_α]; ring)
    calc |∫ q, (W q * G_fn q - S q * G_fn q) ∂μ_P|
        ≤ ∫ q, ‖W q * G_fn q - S q * G_fn q‖ ∂μ_P :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ q, (C_α * |W q - S q| ^ q_exp +
            (α ^ p_exp / p_exp) * |G_fn q| ^ p_exp) ∂μ_P :=
          integral_mono (int_sub_fn hWG_int hSG_int).norm
            (int_add_fn (hWS_q_int.const_mul C_α) (hGp.const_mul _)) hpt_y
      _ = C_α * (∫ q, |W q - S q| ^ q_exp ∂μ_P) +
            (α ^ p_exp / p_exp) * (∫ q, |G_fn q| ^ p_exp ∂μ_P) := by
          rw [integral_add_fn' (hWS_q_int.const_mul C_α) (hGp.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ C_α * η_target + (α ^ p_exp / p_exp) * M_p :=
          add_le_add (mul_le_mul_of_nonneg_left hWS_q_le hCα_pos.le)
            (mul_le_mul_of_nonneg_left hGp_bd (by positivity))
      _ ≤ ε / 8 + ε / 8 := by
          have hc : C_α * η_target = ε / 8 := mul_div_cancel₀ _ hCα_pos.ne'
          linarith
      _ = ε / 4 := by ring
  -- Step 4: Convergence on the finite separable sum `S`
  have hS_tend : Tendsto (fun k ↦ ∫ q, S q * F k q ∂μ_P) atTop
      (𝓝 (∫ q, S q * F_lim q ∂μ_P)) := by
    have hterm_int : ∀ {G_fn : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ},
        Integrable G_fn μ_P → ∀ m : Fin N,
          Integrable (fun q ↦ (η_s m q.1 * ψ₁_s m q.2.1 * ψ₂_s m q.2.2) * G_fn q) μ_P := by
      intro G_fn hG m
      obtain ⟨Cm, hCm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T).image
        (hη_s m).1.abs).bddAbove
      let Bm : ℝ := (max Cm 0) * ‖ψ₁_s m‖ * ‖ψ₂_s m‖
      exact hG.bdd_mul (c := Bm)
        (((((hη_s m).1.comp continuous_fst).mul
          ((ψ₁_s m).continuous.comp (continuous_fst.comp continuous_snd))).mul
          ((ψ₂_s m).continuous.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable)
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
          fun q hqt ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |η_s m q.1| ≤ max Cm 0 :=
              (hCm ⟨q.1, Ioo_subset_Icc_self hqt, rfl⟩).trans (le_max_left _ _)
            have h2 : |ψ₁_s m q.2.1| ≤ ‖ψ₁_s m‖ :=
              Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (ψ₁_s m) q.2.1
            have h3 : |ψ₂_s m q.2.2| ≤ ‖ψ₂_s m‖ :=
              Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (ψ₂_s m) q.2.2
            exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) h3
              (abs_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _)))
    have hsum_tend := tendsto_sum_finset Finset.univ fun m _ ↦
      hsep (η_s m) (hη_s m).1 (hη_s m).2 (ψ₁_s m) (ψ₂_s m)
    have hlhs : ∀ k, (∑ m : Fin N, ∫ q, (η_s m q.1 * ψ₁_s m q.2.1 * ψ₂_s m q.2.2) * F k q ∂μ_P) =
        ∫ q, S q * F k q ∂μ_P := fun k ↦ by
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hterm_int (hF_int1 k) m]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [S]; rw [Finset.sum_mul])
    have hrhs : (∑ m : Fin N, ∫ q, (η_s m q.1 * ψ₁_s m q.2.1 * ψ₂_s m q.2.2) * F_lim q ∂μ_P) =
        ∫ q, S q * F_lim q ∂μ_P := by
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hterm_int hF_lim_int1 m]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [S]; rw [Finset.sum_mul])
    rw [← hrhs]; exact hsum_tend.congr hlhs
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hS_tend (ε / 3) (by positivity)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have he1 := hyoung_err (hF_int1 k) (hF_rpow k).1 (hF_rpow k).2
  have he2 := hyoung_err hF_lim_int1 hF_lim_rpow.1 hF_lim_rpow.2
  have he3 := hK₀ k hk; rw [Real.dist_eq] at he3 ⊢
  have ht1 := abs_sub_le (∫ q, W q * F k q ∂μ_P) (∫ q, S q * F k q ∂μ_P) (∫ q, W q * F_lim q ∂μ_P)
  have ht2 := abs_sub_le (∫ q, S q * F k q ∂μ_P) (∫ q, S q * F_lim q ∂μ_P) (∫ q, W q * F_lim q ∂μ_P)
  rw [abs_sub_comm (∫ q, S q * F_lim q ∂μ_P)] at ht2; linarith

/-! ### 2. Weak $L^\gamma$ product-density and weak $L^r$ product-momentum-difference limits -/

/-- Weak $L^\gamma$ convergence of $\varrho_k(t, x)\varrho_k(t, y)$ to
$\langle \nu^2_{t, x, y}; s_1 s_2\rangle$ against bounded measurable space-time weights. -/
theorem tendsto_integral_prod_density_density {d : ℕ} {T γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {W : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ}
    (hW_m : AEStronglyMeasurable W ((volume.restrict (Ioo 0 T)).prod volume))
    (hW_bd : ∃ B : ℝ, ∀ᵐ q ∂((volume.restrict (Ioo 0 T)).prod volume), |W q| ≤ B) :
    Tendsto (fun k ↦ ∫ q, W q * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2)
      ∂((volume.restrict (Ioo 0 T)).prod volume)) atTop
      (𝓝 (∫ q, W q * youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)
        ∂((volume.restrict (Ioo 0 T)).prod volume))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hγ_gt1 : 1 < γ := by linarith
  have hγ1_nn : 0 ≤ γ - 1 := by linarith
  let qmp1 : QuasiMeasurePreserving
      (Prod.map id (Prod.fst : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst
  let qmp2 : QuasiMeasurePreserving
      (Prod.map id (Prod.snd : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd
  have hF_m : ∀ k, AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ ρ k q.1 q.2.1 * ρ k q.1 q.2.2) μ_P :=
    fun k ↦ continuous_mul.comp_aestronglyMeasurable
      (((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1).prodMk
        ((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2))
  have hF_lim_sm : StronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)) := by
    rw [binaryTensorYoungMeasure_def]
    exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
      (((continuous_stateDensity d).comp continuous_fst).mul
        ((continuous_stateDensity d).comp continuous_snd)).stronglyMeasurable
  set M_γ : ℝ := T * ((γ - 1) * E₀) ^ 2
  have hMγ0 : 0 ≤ M_γ := by positivity
  have hF_rpow : ∀ k, Integrable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ |ρ k q.1 q.2.1 * ρ k q.1 q.2.2| ^ γ) μ_P ∧
      ∫ q, |ρ k q.1 q.2.1 * ρ k q.1 q.2.2| ^ γ ∂μ_P ≤ M_γ := fun k ↦ by
    have hm_r : AEStronglyMeasurable
        (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ |ρ k q.1 q.2.1 * ρ k q.1 q.2.2| ^ γ) μ_P :=
      ((hF_m k).norm.aemeasurable.pow_const γ).aestronglyMeasurable.congr
        (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs])
    have hlint : ∫⁻ q, ‖|ρ k q.1 q.2.1 * ρ k q.1 q.2.2| ^ γ‖ₑ ∂μ_P ≤ ENNReal.ofReal M_γ := by
      rw [lintegral_prod _ hm_r.eNorm]
      calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
              ‖|ρ k t p.1 * ρ k t p.2| ^ γ‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal (((γ - 1) * E₀) ^ 2) ∂μ_T :=
            lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
              obtain ⟨_, _, hγ_i, hγ_b, _, _, _, _, _, _, _, _, _, _⟩ := hlim.slice_bounds k t htG
              have hnn : ∀ x, 0 ≤ ρ k t x :=
                fun x ↦ hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) x
              have hp_eq : ∀ p : PeriodicTorus d × PeriodicTorus d,
                  |ρ k t p.1 * ρ k t p.2| ^ γ = ρ k t p.1 ^ γ * ρ k t p.2 ^ γ := fun p ↦ by
                rw [abs_of_nonneg (mul_nonneg (hnn p.1) (hnn p.2)),
                  Real.mul_rpow (hnn p.1) (hnn p.2)]
              have hp_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
                  ρ k t p.1 ^ γ * ρ k t p.2 ^ γ) volume := by
                rw [Measure.volume_eq_prod]; exact hγ_i.mul_prod hγ_i
              simp_rw [hp_eq]
              have hnn_p : ∀ p : PeriodicTorus d × PeriodicTorus d,
                  0 ≤ ρ k t p.1 ^ γ * ρ k t p.2 ^ γ := fun p ↦
                mul_nonneg (Real.rpow_nonneg (hnn p.1) γ) (Real.rpow_nonneg (hnn p.2) γ)
              have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
                  ‖ρ k t p.1 ^ γ * ρ k t p.2 ^ γ‖ₑ =
                  ENNReal.ofReal ((∫ x, ρ k t x ^ γ) * (∫ y, ρ k t y ^ γ)) := by
                have hi := (ofReal_integral_eq_lintegral_ofReal hp_int
                  (Eventually.of_forall hnn_p)).symm
                have hprod_eq : ∫ p : PeriodicTorus d × PeriodicTorus d,
                    ρ k t p.1 ^ γ * ρ k t p.2 ^ γ =
                    (∫ x, ρ k t x ^ γ) * (∫ y, ρ k t y ^ γ) := by
                  rw [Measure.volume_eq_prod]
                  exact integral_prod_mul (fun x ↦ ρ k t x ^ γ) (fun y ↦ ρ k t y ^ γ)
                rw [← hprod_eq]; simpa only [Real.eNorm_eq_ofReal (hnn_p _)] using hi
              rw [h1, sq]; exact ENNReal.ofReal_le_ofReal (mul_le_mul hγ_b hγ_b
                (integral_nonneg_of_ae (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hnn x) γ))
                (by positivity)))
        _ = ENNReal.ofReal M_γ := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hint : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        |ρ k q.1 q.2.1 * ρ k q.1 q.2.2| ^ γ) μ_P :=
      ⟨hm_r, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hMγ0,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) γ)]
    simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) γ)] using hlint
  have hmom_lim := young_slice_moments_of_energy hγ hE₀ hlim.young_ν hlim.energy_bdd_slice
  have hF_lim_rpow : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      |youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ) μ_P ∧
      ∫ q, |youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ ∂μ_P ≤ M_γ := by
    have hm_r : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        |youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ) μ_P :=
      ((hF_lim_sm.norm.measurable.pow_const γ).aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs])
    have hfac : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) =
          youngDensity (ν (q.1, q.2.1)) * youngDensity (ν (q.1, q.2.2)) := fun q ↦ by
      rw [binaryTensorYoungMeasure_def,
        youngPairing_fiberBinaryTensorMeasure_mul hlim.young_ν q.1 q.2.1 q.2.2,
        youngDensity_def, youngDensity_def]
    have hlint : ∫⁻ q, ‖|youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ‖ₑ ∂μ_P ≤ ENNReal.ofReal M_γ := by
      rw [lintegral_prod _ hm_r.eNorm]
      calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
              ‖|youngPairing (binaryTensorYoungMeasure ν (t, p))
                (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal (((γ - 1) * E₀) ^ 2) ∂μ_T :=
            lintegral_mono_ae (hmom_lim.mono fun t ht ↦ by
              have hγ_i := ht.2.2.2.2.1; have hγ_b := ht.2.2.2.2.2.1
              have hnn : ∀ x, 0 ≤ youngDensity (ν (t, x)) := fun x ↦ by
                rw [youngDensity_def, youngPairing_apply]
                exact integral_nonneg_of_ae (Eventually.of_forall stateDensity_nonneg)
              have hp_eq : ∀ p : PeriodicTorus d × PeriodicTorus d,
                  |youngPairing (binaryTensorYoungMeasure ν (t, p))
                    (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ =
                    youngDensity (ν (t, p.1)) ^ γ * youngDensity (ν (t, p.2)) ^ γ := fun p ↦ by
                rw [hfac (t, p), abs_of_nonneg (mul_nonneg (hnn p.1) (hnn p.2)),
                  Real.mul_rpow (hnn p.1) (hnn p.2)]
              simp_rw [hp_eq]
              have hp_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
                  youngDensity (ν (t, p.1)) ^ γ * youngDensity (ν (t, p.2)) ^ γ) volume := by
                rw [Measure.volume_eq_prod]; exact hγ_i.mul_prod hγ_i
              have hnn_p : ∀ p : PeriodicTorus d × PeriodicTorus d,
                  0 ≤ youngDensity (ν (t, p.1)) ^ γ * youngDensity (ν (t, p.2)) ^ γ := fun p ↦
                mul_nonneg (Real.rpow_nonneg (hnn p.1) γ) (Real.rpow_nonneg (hnn p.2) γ)
              have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
                  ‖youngDensity (ν (t, p.1)) ^ γ * youngDensity (ν (t, p.2)) ^ γ‖ₑ =
                  ENNReal.ofReal ((∫ x, youngDensity (ν (t, x)) ^ γ) *
                    (∫ y, youngDensity (ν (t, y)) ^ γ)) := by
                have hi := (ofReal_integral_eq_lintegral_ofReal hp_int
                  (Eventually.of_forall hnn_p)).symm
                have hprod_eq : ∫ p : PeriodicTorus d × PeriodicTorus d,
                    youngDensity (ν (t, p.1)) ^ γ * youngDensity (ν (t, p.2)) ^ γ =
                    (∫ x, youngDensity (ν (t, x)) ^ γ) * (∫ y, youngDensity (ν (t, y)) ^ γ) := by
                  rw [Measure.volume_eq_prod]
                  exact integral_prod_mul (fun x ↦ youngDensity (ν (t, x)) ^ γ)
                    (fun y ↦ youngDensity (ν (t, y)) ^ γ)
                rw [← hprod_eq]; simpa only [Real.eNorm_eq_ofReal (hnn_p _)] using hi
              rw [h1, sq]; exact ENNReal.ofReal_le_ofReal (mul_le_mul hγ_b hγ_b
                (integral_nonneg_of_ae (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hnn x) γ))
                (by positivity)))
        _ = ENNReal.ofReal M_γ := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hint : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        |youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2)| ^ γ) μ_P :=
      ⟨hm_r, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hMγ0,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) γ)]
    simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) γ)] using hlint
  refine tendsto_integral_mul_of_separable_of_rpow_bound hT hγ_gt1 hMγ0 hF_m
    hF_lim_sm.aestronglyMeasurable hF_rpow hF_lim_rpow (fun η hη_c _ ψ₁ ψ₂ ↦ ?_) hW_m hW_bd
  obtain ⟨Cη, hCη⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T).image hη_c.abs).bddAbove
  let Bη : ℝ := max Cη 0
  set M_ρ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  have hMρ0 : 0 ≤ M_ρ := by positivity
  have hsep_m : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) μ_P :=
    (((hη_c.comp continuous_fst).mul
      ((ψ₁.continuous.comp (continuous_fst.comp continuous_snd)))).mul
      (ψ₂.continuous.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable
  have hsep_bd : ∀ᵐ q ∂μ_P, |η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2| ≤ Bη * ‖ψ₁‖ * ‖ψ₂‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqt
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ((hCη ⟨q.1, Ioo_subset_Icc_self hqt, rfl⟩).trans (le_max_left _ _))
      (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₁ q.2.1) (abs_nonneg _)
      (le_max_right _ _))
      (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₂ q.2.2) (abs_nonneg _)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _))
  have hk_prod_int : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2)) μ_P := fun k ↦
    (integrable_of_integrable_norm_rpow (hF_m k) hγ_gt1.le
      (by simpa only [Real.norm_eq_abs] using (hF_rpow k).1)).bdd_mul hsep_m
      (hsep_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hlim_prod_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)) μ_P :=
    (integrable_of_integrable_norm_rpow hF_lim_sm.aestronglyMeasurable hγ_gt1.le
      (by simpa only [Real.norm_eq_abs] using hF_lim_rpow.1)).bdd_mul hsep_m
      (hsep_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hlhs_fub : ∀ k, (∫ q, (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) *
      (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) ∂μ_P) =
      ∫ t, η t * ((∫ x, ρ k t x * ψ₁ x) * (∫ y, ρ k t y * ψ₂ y)) ∂μ_T := fun k ↦ by
    rw [integral_prod _ (hk_prod_int k)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    have heq_p : (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (η t * ψ₁ p.1 * ψ₂ p.2) * (ρ k t p.1 * ρ k t p.2)) =
        fun p ↦ η t * ((ρ k t p.1 * ψ₁ p.1) * (ρ k t p.2 * ψ₂ p.2)) := funext fun _ ↦ by ring
    rw [integral_congr_ae (Eventually.of_forall (congrFun heq_p)), integral_const_mul]
    congr 1; rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun x ↦ ρ k t x * ψ₁ x) (fun y ↦ ρ k t y * ψ₂ y)
  have hrhs_fub : (∫ q, (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) *
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) ∂μ_P) =
      ∫ t, η t * ((∫ x, youngDensity (ν (t, x)) * ψ₁ x) *
        (∫ y, youngDensity (ν (t, y)) * ψ₂ y)) ∂μ_T := by
    rw [integral_prod _ hlim_prod_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    have heq_p : (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (η t * ψ₁ p.1 * ψ₂ p.2) * youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2)) =
        fun p ↦ η t * ((youngDensity (ν (t, p.1)) * ψ₁ p.1) *
          (youngDensity (ν (t, p.2)) * ψ₂ p.2)) := funext fun p ↦ by
      rw [binaryTensorYoungMeasure_def,
        youngPairing_fiberBinaryTensorMeasure_mul hlim.young_ν t p.1 p.2,
        youngDensity_def, youngDensity_def]; ring
    rw [integral_congr_ae (Eventually.of_forall (congrFun heq_p)), integral_const_mul]
    congr 1; rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun x ↦ youngDensity (ν (t, x)) * ψ₁ x)
      (fun y ↦ youngDensity (ν (t, y)) * ψ₂ y)
  rw [hrhs_fub]
  refine (tendsto_integral_of_dominated_convergence
    (fun _ ↦ Bη * ((M_ρ * ‖ψ₁‖) * (M_ρ * ‖ψ₂‖)))
    (fun k ↦ by
      have hm1 := (continuous_mul.comp_aestronglyMeasurable
        ((hlim.ρ_meas k).prodMk (ψ₁.continuous.comp continuous_snd).aestronglyMeasurable)
        ).integral_prod_right'
      have hm2 := (continuous_mul.comp_aestronglyMeasurable
        ((hlim.ρ_meas k).prodMk (ψ₂.continuous.comp continuous_snd).aestronglyMeasurable)
        ).integral_prod_right'
      exact continuous_mul.comp_aestronglyMeasurable
        (hη_c.aestronglyMeasurable.prodMk
          (continuous_mul.comp_aestronglyMeasurable (hm1.prodMk hm2))))
    (integrable_const _) (fun k ↦ ?_)
    (by
      filter_upwards [hlim.cweak_density ψ₁, hlim.cweak_density ψ₂] with t ht1 ht2
      exact tendsto_const_nhds.mul (ht1.mul ht2))).congr fun k ↦ (hlhs_fub k).symm
  filter_upwards [ae_mem_of_diff_null (hlim.G_null k), ae_restrict_mem measurableSet_Ioo]
    with t htG htIoo
  obtain ⟨_, _, _, _, hρ_i, hρ_b, _, _, _, _, _, _, _, _⟩ := hlim.slice_bounds k t htG
  have hρ_n_le : ∫ x, ‖ρ k t x‖ ≤ M_ρ := by
    simpa only [Real.norm_of_nonneg (hlim.ρ_nonneg k t (Ioo_subset_Icc_self htIoo) _)] using hρ_b
  have hb1 := (mul_cont_bound_of_integrable hρ_i hρ_n_le ψ₁.continuous (norm_nonneg ψ₁)
    fun x ↦ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₁ x).2
  have hb2 := (mul_cont_bound_of_integrable hρ_i hρ_n_le ψ₂.continuous (norm_nonneg ψ₂)
    fun y ↦ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₂ y).2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul ((hCη ⟨t, Ioo_subset_Icc_self htIoo, rfl⟩).trans (le_max_left _ _))
    (mul_le_mul hb1 hb2 (abs_nonneg _) (mul_nonneg hMρ0 (norm_nonneg _)))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)

/-- Weak $L^r$ ($r = 2\gamma / (\gamma + 1)$) convergence of
$\varrho_k(t, x)\varrho_k(t, y)(\mathbf{u}_k(t, x) - \mathbf{u}_k(t, y))$ to
$\langle \nu^2_{t, x, y}; s_1 s_2 (\mathbf{v}_1 - \mathbf{v}_2)\rangle$ against bounded measurable
space-time vector fields. -/
theorem tendsto_integral_prod_density_vel_diff {d : ℕ} {T γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {W : ℝ × PeriodicTorus d × PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hW_m : AEStronglyMeasurable W ((volume.restrict (Ioo 0 T)).prod volume))
    (hW_bd : ∃ B : ℝ, ∀ᵐ q ∂((volume.restrict (Ioo 0 T)).prod volume), ‖W q‖ ≤ B) :
    Tendsto (fun k ↦ ∫ q,
      (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) * ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W q⟫
      ∂((volume.restrict (Ioo 0 T)).prod volume)) atTop
      (𝓝 (∫ q, youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, W q⟫)
        ∂((volume.restrict (Ioo 0 T)).prod volume))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  set r := momentumExp γ
  have hr_gt1 : 1 < r := one_lt_momentumExp hγ
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hγ1_nn : 0 ≤ γ - 1 := by linarith
  let qmp1 : QuasiMeasurePreserving
      (Prod.map id (Prod.fst : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst
  let qmp2 : QuasiMeasurePreserving
      (Prod.map id (Prod.snd : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd
  set M_ρ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  set M_m : ℝ := (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀
  set B_r : ℝ := 2 ^ r * (2 * (M_ρ * (max (γ - 1) 2 * E₀)))
  have hMρ0 : 0 ≤ M_ρ := by positivity
  have hMm0 : 0 ≤ M_m := by positivity
  have hBr0 : 0 ≤ B_r := by positivity
  have hmom_lim := young_slice_moments_of_energy hγ hE₀ hlim.young_ν hlim.energy_bdd_slice
  let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hmom_e : ∀ (i : Fin d) {μ : Measure (StateSpace d)} [IsProbabilityMeasure μ],
      Integrable (energyIntegrand γ) μ →
      Integrable (@stateDensity d) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z * stateVel z i) μ := by
    intro i μ _ hE
    have hE' : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ :=
      (hE.const_mul (max (γ - 1) 2)).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
            (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
          exact stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
    obtain ⟨_, hs, hsv, _⟩ := integrable_state_moments_of_energy hγ hE'
    exact ⟨hs, hsv, ((projL i).integrable_comp hsv).congr
      (Eventually.of_forall fun _ ↦ by simp [projL])⟩
  have hb_symm : ∀ {g1 g2 : PeriodicTorus d → ℝ},
      (∀ x, 0 ≤ g1 x) → Integrable g1 volume → (∫ x, g1 x ≤ max (γ - 1) 2 * E₀) →
      Integrable g2 volume → (∫ y, g2 y ≤ M_ρ) →
      ∫ p : PeriodicTorus d × PeriodicTorus d, 2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2) ≤
        B_r := by
    intro g1 g2 hg1_nn hg1_i hg1_b hg2_i hg2_b
    have hg12_v : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g1 p.1 * g2 p.2)
        volume := by rw [Measure.volume_eq_prod]; exact hg1_i.mul_prod hg2_i
    have hg21_v : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g2 p.1 * g1 p.2)
        volume := by rw [Measure.volume_eq_prod]; exact hg2_i.mul_prod hg1_i
    rw [integral_const_mul, integral_add_fn' hg12_v hg21_v]
    have hp12 : ∫ p : PeriodicTorus d × PeriodicTorus d, g1 p.1 * g2 p.2 =
        (∫ x, g1 x) * (∫ y, g2 y) := by rw [Measure.volume_eq_prod]; exact integral_prod_mul _ _
    have hp21 : ∫ p : PeriodicTorus d × PeriodicTorus d, g2 p.1 * g1 p.2 =
        (∫ x, g2 x) * (∫ y, g1 y) := by rw [Measure.volume_eq_prod]; exact integral_prod_mul _ _
    rw [hp12, hp21]
    have h1 := mul_le_mul hg2_b hg1_b (integral_nonneg_of_ae (Eventually.of_forall hg1_nn)) hMρ0
    dsimp only [B_r]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [show (∫ x, g1 x) * (∫ y, g2 y) = (∫ y, g2 y) * (∫ x, g1 x) by ring]
  -- Coordinate-wise scalar limit for each `i : Fin d`
  have hcoord : ∀ i : Fin d,
      let F_k : ℕ → ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun k q ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * (u k q.1 q.2.1 i - u k q.1 q.2.2 i)
      let F_l : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i))
      (∀ k, Integrable (fun q ↦ W q i * F_k k q) μ_P) ∧
      Integrable (fun q ↦ W q i * F_l q) μ_P ∧
      Tendsto (fun k ↦ ∫ q, W q i * F_k k q ∂μ_P) atTop
        (𝓝 (∫ q, W q i * F_l q ∂μ_P)) := fun i ↦ by
    let F_k : ℕ → ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun k q ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * (u k q.1 q.2.1 i - u k q.1 q.2.2 i)
    let F_l : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i))
    have hFk_m : ∀ k, AEStronglyMeasurable (F_k k) μ_P := fun k ↦ by
      have hρ1 := (hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1
      have hρ2 := (hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2
      have hu1 := (projL i).continuous.comp_aestronglyMeasurable
        ((hlim.u_meas k).comp_quasiMeasurePreserving qmp1)
      have hu2 := (projL i).continuous.comp_aestronglyMeasurable
        ((hlim.u_meas k).comp_quasiMeasurePreserving qmp2)
      exact continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable (hρ1.prodMk hρ2)).prodMk (hu1.sub hu2))
    have hFl_sm : StronglyMeasurable F_l := by
      dsimp only [F_l]; rw [binaryTensorYoungMeasure_def]
      exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
        ((((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).mul
          (((projL i).continuous.comp
            ((continuous_stateVel d).comp continuous_fst)).sub
            ((projL i).continuous.comp
              ((continuous_stateVel d).comp continuous_snd)))).stronglyMeasurable
    -- Uniform `L^r(μ_P)` bound `T * B_r` on `F_k k`
    have hFk_rpow : ∀ k, Integrable (fun q ↦ |F_k k q| ^ r) μ_P ∧
        ∫ q, |F_k k q| ^ r ∂μ_P ≤ T * B_r := fun k ↦ by
      have hm_r : AEStronglyMeasurable (fun q ↦ |F_k k q| ^ r) μ_P :=
        ((hFk_m k).norm.aemeasurable.pow_const r).aestronglyMeasurable.congr
          (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs])
      have hlint : ∫⁻ q, ‖|F_k k q| ^ r‖ₑ ∂μ_P ≤ ENNReal.ofReal (T * B_r) := by
        rw [lintegral_prod _ hm_r.eNorm]
        calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d, ‖|F_k k (t, p)| ^ r‖ₑ) ∂μ_T
            ≤ ∫⁻ _t, ENNReal.ofReal B_r ∂μ_T :=
              lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
                obtain ⟨hρm, hum, hγ_i, hγ_b, _, _, _, _, _, _, hmr_i, hmr_b, _, _⟩ :=
                  hlim.slice_bounds k t htG
                have hnn : ∀ x, 0 ≤ ρ k t x :=
                  fun x ↦ hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) x
                let g1 : PeriodicTorus d → ℝ := fun x ↦ (ρ k t x * ‖u k t x‖) ^ r
                let g2 : PeriodicTorus d → ℝ := fun y ↦ 1 + ρ k t y ^ γ
                have hg2_i : Integrable g2 volume := int_add_fn (integrable_const 1) hγ_i
                have hdom_p : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
                    2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2)) volume := by
                  rw [Measure.volume_eq_prod]
                  exact (int_add_fn (hmr_i.mul_prod hg2_i) (hg2_i.mul_prod hmr_i)).const_mul _
                have hpt_p : ∀ p : PeriodicTorus d × PeriodicTorus d,
                    |F_k k (t, p)| ^ r ≤ 2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2) :=
                  fun ⟨x, y⟩ ↦ by
                    have h1 : |F_k k (t, x, y)| ≤
                        (ρ k t x * ‖u k t x‖) * ρ k t y + ρ k t x * (ρ k t y * ‖u k t y‖) := by
                      dsimp only [F_k]
                      rw [abs_mul, abs_of_nonneg (mul_nonneg (hnn x) (hnn y))]
                      have hi_le : |u k t x i - u k t y i| ≤ ‖u k t x‖ + ‖u k t y‖ :=
                        (abs_sub _ _).trans (add_le_add
                          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u k t x) i)
                          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u k t y) i))
                      exact (mul_le_mul_of_nonneg_left hi_le (mul_nonneg (hnn x) (hnn y))).trans_eq
                        (by ring)
                    have hr1 := (Real.rpow_le_rpow (abs_nonneg _) h1 hr_pos.le).trans
                      (add_rpow_le_two_rpow
                        (mul_nonneg (mul_nonneg (hnn x) (norm_nonneg _)) (hnn y))
                        (mul_nonneg (hnn x) (mul_nonneg (hnn y) (norm_nonneg _))) hr_pos)
                    rw [Real.mul_rpow (mul_nonneg (hnn x) (norm_nonneg _)) (hnn y),
                      Real.mul_rpow (hnn x) (mul_nonneg (hnn y) (norm_nonneg _))] at hr1
                    have hxr : ρ k t x ^ r ≤ g2 x := by
                      rcases le_total (ρ k t x) 1 with hle | hle
                      · have : ρ k t x ^ r ≤ 1 := Real.rpow_le_one (hnn x) hle hr_pos.le
                        dsimp only [g2]; linarith [Real.rpow_nonneg (hnn x) γ]
                      · have := Real.rpow_le_rpow_of_exponent_le hle (momentumExp_le hγ)
                        dsimp only [g2]; linarith
                    have hyr : ρ k t y ^ r ≤ g2 y := by
                      rcases le_total (ρ k t y) 1 with hle | hle
                      · have : ρ k t y ^ r ≤ 1 := Real.rpow_le_one (hnn y) hle hr_pos.le
                        dsimp only [g2]; linarith [Real.rpow_nonneg (hnn y) γ]
                      · have := Real.rpow_le_rpow_of_exponent_le hle (momentumExp_le hγ)
                        dsimp only [g2]; linarith
                    exact hr1.trans (mul_le_mul_of_nonneg_left
                      (add_le_add
                        (mul_le_mul_of_nonneg_left hyr (Real.rpow_nonneg
                          (mul_nonneg (hnn x) (norm_nonneg _)) r))
                        (mul_le_mul_of_nonneg_right hxr (Real.rpow_nonneg
                          (mul_nonneg (hnn y) (norm_nonneg _)) r)))
                      (by positivity))
                have hm_slice : AEStronglyMeasurable
                    (fun p : PeriodicTorus d × PeriodicTorus d ↦ |F_k k (t, p)| ^ r) volume := by
                  rw [Measure.volume_eq_prod]
                  have hm_prod := continuous_mul.comp_aestronglyMeasurable
                    ((continuous_mul.comp_aestronglyMeasurable
                      ((hρm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
                        (hρm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
                      ).prodMk
                      (((projL i).continuous.comp_aestronglyMeasurable
                        (hum.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).sub
                        ((projL i).continuous.comp_aestronglyMeasurable
                          (hum.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))))
                  exact (hm_prod.norm.aemeasurable.pow_const r).aestronglyMeasurable.congr
                    (Eventually.of_forall fun _ ↦ by
                      simp only [Real.norm_eq_abs, F_k, projL, EuclideanSpace.proj,
                        PiLp.proj_apply]; rfl)
                have hint_s : Integrable
                    (fun p : PeriodicTorus d × PeriodicTorus d ↦ |F_k k (t, p)| ^ r) volume :=
                  hdom_p.mono' hm_slice (Eventually.of_forall fun p ↦ by
                    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hpt_p p)
                have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d, ‖|F_k k (t, p)| ^ r‖ₑ =
                    ENNReal.ofReal (∫ p, |F_k k (t, p)| ^ r) := by
                  simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)] using
                    (ofReal_integral_eq_lintegral_ofReal hint_s
                      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)).symm
                rw [h1]; refine ENNReal.ofReal_le_ofReal
                  ((integral_mono hint_s hdom_p hpt_p).trans ?_)
                have hg2_bd : ∫ y, g2 y ≤ M_ρ := by
                  dsimp only [g2, M_ρ]
                  rw [integral_add_fn' (integrable_const 1) hγ_i, integral_const,
                    volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
                  exact add_le_add le_rfl hγ_b
                exact hb_symm (fun x ↦ Real.rpow_nonneg (mul_nonneg (hnn x) (norm_nonneg _)) r)
                  hmr_i hmr_b hg2_i hg2_bd)
          _ = ENNReal.ofReal (T * B_r) := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                ← ENNReal.ofReal_mul hBr0, mul_comm]
      have hint : Integrable (fun q ↦ |F_k k q| ^ r) μ_P :=
        ⟨hm_r, hlint.trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨hint, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hBr0),
        ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
      simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)] using hlint
    -- Factorization of `F_l (t, x, y)` for a.e. `t` and a.e. `(x, y)`
    have hFl_fac : ∀ᵐ t ∂μ_T, ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        F_l (t, p) = youngMomentum (ν (t, p.1)) i * youngDensity (ν (t, p.2)) -
          youngDensity (ν (t, p.1)) * youngMomentum (ν (t, p.2)) i := by
      filter_upwards [hlim.energy_bdd_slice] with t ⟨ht_z, _, _⟩
      have hae_p : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
          Integrable (energyIntegrand γ) (ν (t, p.1)) ∧
          Integrable (energyIntegrand γ) (ν (t, p.2)) := by
        rw [Measure.volume_eq_prod]
        exact (Measure.quasiMeasurePreserving_fst.ae ht_z).and
          (Measure.quasiMeasurePreserving_snd.ae ht_z)
      filter_upwards [hae_p] with ⟨x, y⟩ ⟨hxE, hyE⟩
      have := hlim.young_ν.isProbabilityMeasure (t, x)
      have := hlim.young_ν.isProbabilityMeasure (t, y)
      obtain ⟨hsx, hsvx, hmx⟩ := hmom_e i hxE
      obtain ⟨hsy, hsvy, hmy⟩ := hmom_e i hyE
      let μ₂ := binaryTensorYoungMeasure ν (t, x, y)
      have hμ₂ : μ₂ = (ν (t, x)).prod (ν (t, y)) := binaryTensorYoungMeasure_apply ν t x y
      have hi1 : Integrable (fun w : StateSpace d × StateSpace d ↦
          (stateDensity w.1 * stateVel w.1 i) * stateDensity w.2) μ₂ := by
        rw [hμ₂]; exact hmx.mul_prod hsy
      have hi2 : Integrable (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * (stateDensity w.2 * stateVel w.2 i)) μ₂ := by
        rw [hμ₂]; exact hsx.mul_prod hmy
      dsimp only [F_l]
      rw [youngPairing_apply,
        integral_congr_ae (Eventually.of_forall fun w : StateSpace d × StateSpace d ↦
          show stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i) =
            (stateDensity w.1 * stateVel w.1 i) * stateDensity w.2 -
            stateDensity w.1 * (stateDensity w.2 * stateVel w.2 i) by ring),
        integral_sub hi1 hi2]
      change (∫ w, (stateDensity w.1 * stateVel w.1 i) * stateDensity w.2 ∂μ₂) -
          (∫ w, stateDensity w.1 * (stateDensity w.2 * stateVel w.2 i) ∂μ₂) = _
      rw [hμ₂, integral_prod_mul (fun z ↦ stateDensity z * stateVel z i) stateDensity,
        integral_prod_mul stateDensity (fun z ↦ stateDensity z * stateVel z i),
        ← youngPairing_apply, ← youngPairing_apply,
        ← youngPairing_apply, ← youngPairing_apply, youngDensity_def, youngDensity_def]
      have hmc : ∀ {q : ℝ × PeriodicTorus d},
          Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) (ν q) →
          youngPairing (ν q) (fun z ↦ stateDensity z * stateVel z i) = youngMomentum (ν q) i := by
        intro q hq
        rw [youngMomentum_def, youngVecPairing_def, youngPairing_apply]
        simpa only [projL, EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
          (projL i).integral_comp_comm hq
      rw [hmc hsvx, hmc hsvy]
    -- Uniform `L^r(μ_P)` bound `T * B_r` on `F_l`
    have hFl_rpow : Integrable (fun q ↦ |F_l q| ^ r) μ_P ∧
        ∫ q, |F_l q| ^ r ∂μ_P ≤ T * B_r := by
      have hm_r : AEStronglyMeasurable (fun q ↦ |F_l q| ^ r) μ_P :=
        ((hFl_sm.norm.measurable.pow_const r).aestronglyMeasurable).congr
          (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs])
      have hlint : ∫⁻ q, ‖|F_l q| ^ r‖ₑ ∂μ_P ≤ ENNReal.ofReal (T * B_r) := by
        rw [lintegral_prod _ hm_r.eNorm]
        calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d, ‖|F_l (t, p)| ^ r‖ₑ) ∂μ_T
            ≤ ∫⁻ _t, ENNReal.ofReal B_r ∂μ_T :=
              lintegral_mono_ae ((hmom_lim.and hFl_fac).mono fun t ⟨ht, hfac_t⟩ ↦ by
                have hγ_i := ht.2.2.2.2.1
                have hγ_b := ht.2.2.2.2.2.1
                have hmr_i := ht.2.2.2.2.2.2.1
                have hmr_b := ht.2.2.2.2.2.2.2.1
                have hnn : ∀ x, 0 ≤ youngDensity (ν (t, x)) := fun x ↦ by
                  rw [youngDensity_def, youngPairing_apply]
                  exact integral_nonneg_of_ae (Eventually.of_forall stateDensity_nonneg)
                let g1 : PeriodicTorus d → ℝ := fun x ↦ ‖youngMomentum (ν (t, x))‖ ^ r
                let g2 : PeriodicTorus d → ℝ := fun y ↦ 1 + youngDensity (ν (t, y)) ^ γ
                have hg2_i : Integrable g2 volume := int_add_fn (integrable_const 1) hγ_i
                have hdom_p : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
                    2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2)) volume := by
                  rw [Measure.volume_eq_prod]
                  exact (int_add_fn (hmr_i.mul_prod hg2_i) (hg2_i.mul_prod hmr_i)).const_mul _
                have hae_le : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
                    |F_l (t, p)| ^ r ≤ 2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2) := by
                  filter_upwards [hfac_t] with ⟨x, y⟩ hxy
                  rw [hxy]
                  have h1 : |youngMomentum (ν (t, x)) i * youngDensity (ν (t, y)) -
                      youngDensity (ν (t, x)) * youngMomentum (ν (t, y)) i| ≤
                      ‖youngMomentum (ν (t, x))‖ * youngDensity (ν (t, y)) +
                      youngDensity (ν (t, x)) * ‖youngMomentum (ν (t, y))‖ :=
                    (abs_sub _ _).trans (add_le_add
                      (by rw [abs_mul, abs_of_nonneg (hnn y)]
                          exact mul_le_mul_of_nonneg_right
                            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i) (hnn y))
                      (by rw [abs_mul, abs_of_nonneg (hnn x)]
                          exact mul_le_mul_of_nonneg_left
                            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i) (hnn x)))
                  have hr1 := (Real.rpow_le_rpow (abs_nonneg _) h1 hr_pos.le).trans
                    (add_rpow_le_two_rpow (mul_nonneg (norm_nonneg _) (hnn y))
                      (mul_nonneg (hnn x) (norm_nonneg _)) hr_pos)
                  rw [Real.mul_rpow (norm_nonneg _) (hnn y),
                    Real.mul_rpow (hnn x) (norm_nonneg _)] at hr1
                  have hxr : youngDensity (ν (t, x)) ^ r ≤ g2 x := by
                    rcases le_total (youngDensity (ν (t, x))) 1 with hle | hle
                    · have := Real.rpow_le_one (hnn x) hle hr_pos.le
                      dsimp only [g2]; linarith [Real.rpow_nonneg (hnn x) γ]
                    · have := Real.rpow_le_rpow_of_exponent_le hle (momentumExp_le hγ)
                      dsimp only [g2]; linarith
                  have hyr : youngDensity (ν (t, y)) ^ r ≤ g2 y := by
                    rcases le_total (youngDensity (ν (t, y))) 1 with hle | hle
                    · have := Real.rpow_le_one (hnn y) hle hr_pos.le
                      dsimp only [g2]; linarith [Real.rpow_nonneg (hnn y) γ]
                    · have := Real.rpow_le_rpow_of_exponent_le hle (momentumExp_le hγ)
                      dsimp only [g2]; linarith
                  exact hr1.trans (mul_le_mul_of_nonneg_left
                    (add_le_add
                      (mul_le_mul_of_nonneg_left hyr (Real.rpow_nonneg (norm_nonneg _) r))
                      (mul_le_mul_of_nonneg_right hxr (Real.rpow_nonneg (norm_nonneg _) r)))
                    (by positivity))
                have hm_s : AEStronglyMeasurable
                    (fun p : PeriodicTorus d × PeriodicTorus d ↦ |F_l (t, p)| ^ r) volume :=
                  (((hFl_sm.comp_measurable
                    ((measurable_const (a := t)).prodMk measurable_id)).norm.measurable.pow_const
                    r).aestronglyMeasurable).congr
                    (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs]; rfl)
                have hint_s := hdom_p.mono' hm_s (hae_le.mono fun p hp ↦ by
                  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hp)
                have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d, ‖|F_l (t, p)| ^ r‖ₑ =
                    ENNReal.ofReal (∫ p, |F_l (t, p)| ^ r) := by
                  simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)] using
                    (ofReal_integral_eq_lintegral_ofReal hint_s
                      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)).symm
                rw [h1]; refine ENNReal.ofReal_le_ofReal
                  ((integral_mono_ae hint_s hdom_p hae_le).trans ?_)
                have hg2_bd : ∫ y, g2 y ≤ M_ρ := by
                  dsimp only [g2, M_ρ]
                  rw [integral_add_fn' (integrable_const 1) hγ_i, integral_const,
                    volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
                  exact add_le_add le_rfl hγ_b
                exact hb_symm (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
                  hmr_i hmr_b hg2_i hg2_bd)
          _ = ENNReal.ofReal (T * B_r) := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                ← ENNReal.ofReal_mul hBr0, mul_comm]
      have hint : Integrable (fun q ↦ |F_l q| ^ r) μ_P :=
        ⟨hm_r, hlint.trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨hint, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hBr0),
        ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
      simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)] using hlint
    obtain ⟨B_W, hBW⟩ := hW_bd
    have hWi_m : AEStronglyMeasurable (fun q ↦ W q i) μ_P :=
      (projL i).continuous.comp_aestronglyMeasurable hW_m
    have hWi_bd : ∀ᵐ q ∂μ_P, |W q i| ≤ max B_W 0 :=
      hBW.mono fun q hq ↦ (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (W q) i).trans
        (hq.trans (le_max_left _ _))
    have hWi_Fk_int : ∀ k, Integrable (fun q ↦ W q i * F_k k q) μ_P := fun k ↦
      (integrable_of_integrable_norm_rpow (hFk_m k) hr_gt1.le
        (by simpa only [Real.norm_eq_abs] using (hFk_rpow k).1)).bdd_mul hWi_m
        (hWi_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
    have hWi_Fl_int : Integrable (fun q ↦ W q i * F_l q) μ_P :=
      (integrable_of_integrable_norm_rpow hFl_sm.aestronglyMeasurable hr_gt1.le
        (by simpa only [Real.norm_eq_abs] using hFl_rpow.1)).bdd_mul hWi_m
        (hWi_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
    refine ⟨hWi_Fk_int, hWi_Fl_int, ?_⟩
    refine tendsto_integral_mul_of_separable_of_rpow_bound hT hr_gt1 (mul_nonneg hT.le hBr0)
      hFk_m hFl_sm.aestronglyMeasurable hFk_rpow hFl_rpow (fun η hη_c _ ψ₁ ψ₂ ↦ ?_)
      hWi_m ⟨max B_W 0, hWi_bd⟩
    -- Separable test convergence for `F_k` -> `F_l`
    obtain ⟨Cη, hCη⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T).image hη_c.abs).bddAbove
    let Bη : ℝ := max Cη 0
    have hsep_m : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) μ_P :=
      (((hη_c.comp continuous_fst).mul
        (ψ₁.continuous.comp (continuous_fst.comp continuous_snd))).mul
        (ψ₂.continuous.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable
    have hsep_bd : ∀ᵐ q ∂μ_P, |η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2| ≤ Bη * ‖ψ₁‖ * ‖ψ₂‖ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hqt
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul
        ((hCη ⟨q.1, Ioo_subset_Icc_self hqt, rfl⟩).trans (le_max_left _ _))
        (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₁ q.2.1) (abs_nonneg _)
        (le_max_right _ _))
        (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₂ q.2.2) (abs_nonneg _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    have hk_sep_int : ∀ k, Integrable (fun q ↦ (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * F_k k q) μ_P :=
      fun k ↦ (integrable_of_integrable_norm_rpow (hFk_m k) hr_gt1.le
        (by simpa only [Real.norm_eq_abs] using (hFk_rpow k).1)).bdd_mul hsep_m
        (hsep_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
    have hl_sep_int : Integrable (fun q ↦ (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * F_l q) μ_P :=
      (integrable_of_integrable_norm_rpow hFl_sm.aestronglyMeasurable hr_gt1.le
        (by simpa only [Real.norm_eq_abs] using hFl_rpow.1)).bdd_mul hsep_m
        (hsep_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
    have hlhs_fub : ∀ k, (∫ q, (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * F_k k q ∂μ_P) =
        ∫ t, η t * ((∫ x, (ρ k t x * u k t x i) * ψ₁ x) * (∫ y, ρ k t y * ψ₂ y) -
          (∫ x, ρ k t x * ψ₁ x) * (∫ y, (ρ k t y * u k t y i) * ψ₂ y)) ∂μ_T := fun k ↦ by
      rw [integral_prod _ (hk_sep_int k)]
      refine integral_congr_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ ?_)
      dsimp only
      obtain ⟨_, _, _, _, hρ_i, _, _, _, _, _, _, _, hm_i, _⟩ := hlim.slice_bounds k t htG
      have hmi_i : Integrable (fun x ↦ ρ k t x * u k t x i) volume :=
        ((projL i).integrable_comp hm_i).congr (Eventually.of_forall fun _ ↦ by simp [projL])
      have hm1 : Integrable (fun x ↦ (ρ k t x * u k t x i) * ψ₁ x) volume :=
        (hmi_i.bdd_mul ψ₁.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm ψ₁ x)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hm2 : Integrable (fun y ↦ ρ k t y * ψ₂ y) volume :=
        (hρ_i.bdd_mul ψ₂.continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ContinuousMap.norm_coe_le_norm ψ₂ y)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hm3 : Integrable (fun x ↦ ρ k t x * ψ₁ x) volume :=
        (hρ_i.bdd_mul ψ₁.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm ψ₁ x)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hm4 : Integrable (fun y ↦ (ρ k t y * u k t y i) * ψ₂ y) volume :=
        (hmi_i.bdd_mul ψ₂.continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ContinuousMap.norm_coe_le_norm ψ₂ y)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hp12 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          ((ρ k t p.1 * u k t p.1 i) * ψ₁ p.1) * (ρ k t p.2 * ψ₂ p.2)) volume := by
        rw [Measure.volume_eq_prod]; exact hm1.mul_prod hm2
      have hp34 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (ρ k t p.1 * ψ₁ p.1) * ((ρ k t p.2 * u k t p.2 i) * ψ₂ p.2)) volume := by
        rw [Measure.volume_eq_prod]; exact hm3.mul_prod hm4
      have heq_p : (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (η t * ψ₁ p.1 * ψ₂ p.2) * F_k k (t, p)) =
          fun p ↦ η t * (((ρ k t p.1 * u k t p.1 i) * ψ₁ p.1) * (ρ k t p.2 * ψ₂ p.2) -
            (ρ k t p.1 * ψ₁ p.1) * ((ρ k t p.2 * u k t p.2 i) * ψ₂ p.2)) :=
        funext fun _ ↦ by dsimp only [F_k]; ring
      rw [integral_congr_ae (Eventually.of_forall (congrFun heq_p)), integral_const_mul,
        integral_sub hp12 hp34]
      congr 1; rw [Measure.volume_eq_prod,
        integral_prod_mul (fun x ↦ (ρ k t x * u k t x i) * ψ₁ x) (fun y ↦ ρ k t y * ψ₂ y),
        integral_prod_mul (fun x ↦ ρ k t x * ψ₁ x) (fun y ↦ (ρ k t y * u k t y i) * ψ₂ y)]
    have hrhs_fub : (∫ q, (η q.1 * ψ₁ q.2.1 * ψ₂ q.2.2) * F_l q ∂μ_P) =
        ∫ t, η t * ((∫ x, youngMomentum (ν (t, x)) i * ψ₁ x) *
          (∫ y, youngDensity (ν (t, y)) * ψ₂ y) -
          (∫ x, youngDensity (ν (t, x)) * ψ₁ x) *
          (∫ y, youngMomentum (ν (t, y)) i * ψ₂ y)) ∂μ_T := by
      rw [integral_prod _ hl_sep_int]
      refine integral_congr_ae ((hmom_lim.and hFl_fac).mono fun t ⟨ht, hfac_t⟩ ↦ ?_)
      dsimp only
      have hρ_i := ht.1; have hm_i := ht.2.2.2.2.2.2.2.2.1
      have hmi_i : Integrable (fun x ↦ youngMomentum (ν (t, x)) i) volume :=
        ((projL i).integrable_comp hm_i).congr (Eventually.of_forall fun _ ↦ rfl)
      have hm1 : Integrable (fun x ↦ youngMomentum (ν (t, x)) i * ψ₁ x) volume :=
        (hmi_i.bdd_mul ψ₁.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm ψ₁ x)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hm2 : Integrable (fun y ↦ youngDensity (ν (t, y)) * ψ₂ y) volume :=
        (hρ_i.bdd_mul ψ₂.continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ContinuousMap.norm_coe_le_norm ψ₂ y)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hm3 : Integrable (fun x ↦ youngDensity (ν (t, x)) * ψ₁ x) volume :=
        (hρ_i.bdd_mul ψ₁.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm ψ₁ x)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hm4 : Integrable (fun y ↦ youngMomentum (ν (t, y)) i * ψ₂ y) volume :=
        (hmi_i.bdd_mul ψ₂.continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ContinuousMap.norm_coe_le_norm ψ₂ y)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hp12 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (youngMomentum (ν (t, p.1)) i * ψ₁ p.1) *
            (youngDensity (ν (t, p.2)) * ψ₂ p.2)) volume := by
        rw [Measure.volume_eq_prod]; exact hm1.mul_prod hm2
      have hp34 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (youngDensity (ν (t, p.1)) * ψ₁ p.1) *
            (youngMomentum (ν (t, p.2)) i * ψ₂ p.2)) volume := by
        rw [Measure.volume_eq_prod]; exact hm3.mul_prod hm4
      have hae_p : (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (η t * ψ₁ p.1 * ψ₂ p.2) * F_l (t, p)) =ᵐ[volume]
          fun p ↦ η t * ((youngMomentum (ν (t, p.1)) i * ψ₁ p.1) *
              (youngDensity (ν (t, p.2)) * ψ₂ p.2) -
            (youngDensity (ν (t, p.1)) * ψ₁ p.1) *
              (youngMomentum (ν (t, p.2)) i * ψ₂ p.2)) :=
        hfac_t.mono fun p hp ↦ by dsimp only; rw [hp]; ring
      rw [integral_congr_ae hae_p, integral_const_mul, integral_sub hp12 hp34]
      congr 1; rw [Measure.volume_eq_prod,
        integral_prod_mul (fun x ↦ youngMomentum (ν (t, x)) i * ψ₁ x)
          (fun y ↦ youngDensity (ν (t, y)) * ψ₂ y),
        integral_prod_mul (fun x ↦ youngDensity (ν (t, x)) * ψ₁ x)
          (fun y ↦ youngMomentum (ν (t, y)) i * ψ₂ y)]
    let Ψ₁ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun x ↦ ψ₁ x • EuclideanSpace.single i (1 : ℝ), ψ₁.continuous.smul continuous_const⟩
    let Ψ₂ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun y ↦ ψ₂ y • EuclideanSpace.single i (1 : ℝ), ψ₂.continuous.smul continuous_const⟩
    have hcweak_m1 : ∀ᵐ t ∂μ_T,
        Tendsto (fun k ↦ ∫ x, (ρ k t x * u k t x i) * ψ₁ x) atTop
          (𝓝 (∫ x, youngMomentum (ν (t, x)) i * ψ₁ x)) :=
      (hlim.cweak_momentum Ψ₁).mono fun t ht ↦ by
        have hl : ∀ k, (∫ x, ⟪ρ k t x • u k t x, Ψ₁ x⟫) = ∫ x, (ρ k t x * u k t x i) * ψ₁ x :=
          fun k ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
            change ⟪ρ k t x • u k t x, ψ₁ x • EuclideanSpace.single i (1 : ℝ)⟫ = _
            rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; dsimp only
            rw [starRingEnd_apply, star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul,
              mul_comm (ψ₁ x)])
        have hr : (∫ x, ⟪youngMomentum (ν (t, x)), Ψ₁ x⟫) =
            ∫ x, youngMomentum (ν (t, x)) i * ψ₁ x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            change ⟪youngMomentum (ν (t, x)), ψ₁ x • EuclideanSpace.single i (1 : ℝ)⟫ = _
            rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; dsimp only
            rw [starRingEnd_apply, star_trivial, one_mul, mul_comm (ψ₁ x)])
        rw [← hr]; exact ht.congr hl
    have hcweak_m2 : ∀ᵐ t ∂μ_T,
        Tendsto (fun k ↦ ∫ y, (ρ k t y * u k t y i) * ψ₂ y) atTop
          (𝓝 (∫ y, youngMomentum (ν (t, y)) i * ψ₂ y)) :=
      (hlim.cweak_momentum Ψ₂).mono fun t ht ↦ by
        have hl : ∀ k, (∫ y, ⟪ρ k t y • u k t y, Ψ₂ y⟫) = ∫ y, (ρ k t y * u k t y i) * ψ₂ y :=
          fun k ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
            change ⟪ρ k t y • u k t y, ψ₂ y • EuclideanSpace.single i (1 : ℝ)⟫ = _
            rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; dsimp only
            rw [starRingEnd_apply, star_trivial, one_mul, PiLp.smul_apply, smul_eq_mul,
              mul_comm (ψ₂ y)])
        have hr : (∫ y, ⟪youngMomentum (ν (t, y)), Ψ₂ y⟫) =
            ∫ y, youngMomentum (ν (t, y)) i * ψ₂ y :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by
            change ⟪youngMomentum (ν (t, y)), ψ₂ y • EuclideanSpace.single i (1 : ℝ)⟫ = _
            rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; dsimp only
            rw [starRingEnd_apply, star_trivial, one_mul, mul_comm (ψ₂ y)])
        rw [← hr]; exact ht.congr hl
    rw [hrhs_fub]
    refine (tendsto_integral_of_dominated_convergence
      (fun _ ↦ Bη * (2 * ((M_m * ‖ψ₁‖) * (M_ρ * ‖ψ₂‖) + (M_ρ * ‖ψ₁‖) * (M_m * ‖ψ₂‖))))
      (fun k ↦ by
        have hmi_m : AEStronglyMeasurable
            (fun q : ℝ × PeriodicTorus d ↦ ρ k q.1 q.2 * u k q.1 q.2 i) μ_Q :=
          continuous_mul.comp_aestronglyMeasurable ((hlim.ρ_meas k).prodMk
            ((projL i).continuous.comp_aestronglyMeasurable (hlim.u_meas k)))
        have hm1 := (continuous_mul.comp_aestronglyMeasurable
          (hmi_m.prodMk (ψ₁.continuous.comp continuous_snd).aestronglyMeasurable)
          ).integral_prod_right'
        have hm2 := (continuous_mul.comp_aestronglyMeasurable
          ((hlim.ρ_meas k).prodMk (ψ₂.continuous.comp continuous_snd).aestronglyMeasurable)
          ).integral_prod_right'
        have hm3 := (continuous_mul.comp_aestronglyMeasurable
          ((hlim.ρ_meas k).prodMk (ψ₁.continuous.comp continuous_snd).aestronglyMeasurable)
          ).integral_prod_right'
        have hm4 := (continuous_mul.comp_aestronglyMeasurable
          (hmi_m.prodMk (ψ₂.continuous.comp continuous_snd).aestronglyMeasurable)
          ).integral_prod_right'
        exact continuous_mul.comp_aestronglyMeasurable
          (hη_c.aestronglyMeasurable.prodMk
            ((continuous_mul.comp_aestronglyMeasurable (hm1.prodMk hm2)).sub
              (continuous_mul.comp_aestronglyMeasurable (hm3.prodMk hm4)))))
      (integrable_const _) (fun k ↦ ?_)
      (by
        filter_upwards [hcweak_m1, hlim.cweak_density ψ₂, hlim.cweak_density ψ₁, hcweak_m2]
          with t hm1 hr2 hr1 hm2
        exact tendsto_const_nhds.mul ((hm1.mul hr2).sub (hr1.mul hm2)))).congr
      fun k ↦ (hlhs_fub k).symm
    filter_upwards [ae_mem_of_diff_null (hlim.G_null k), ae_restrict_mem measurableSet_Ioo]
      with t htG htIoo
    obtain ⟨_, _, _, _, hρ_i, hρ_b, _, _, _, _, _, _, hm_i, hm_b⟩ := hlim.slice_bounds k t htG
    have hρ_n_le : ∫ x, ‖ρ k t x‖ ≤ M_ρ := by
      simpa only [Real.norm_of_nonneg (hlim.ρ_nonneg k t (Ioo_subset_Icc_self htIoo) _)] using hρ_b
    have hci : Integrable (fun x ↦ ρ k t x * u k t x i) volume :=
      ((projL i).integrable_comp hm_i).congr (Eventually.of_forall fun _ ↦ by simp [projL])
    have hci_bd : ∫ x, ‖ρ k t x * u k t x i‖ ≤ M_m :=
      (integral_mono hci.norm hm_i.norm fun x ↦ by
        simpa only [PiLp.smul_apply, smul_eq_mul] using
          PiLp.norm_apply_le (ρ k t x • u k t x) i).trans hm_b
    have hb1 := (mul_cont_bound_of_integrable hci hci_bd ψ₁.continuous (norm_nonneg ψ₁)
      fun x ↦ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₁ x).2
    have hb2 := (mul_cont_bound_of_integrable hρ_i hρ_n_le ψ₂.continuous (norm_nonneg ψ₂)
      fun y ↦ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₂ y).2
    have hb3 := (mul_cont_bound_of_integrable hρ_i hρ_n_le ψ₁.continuous (norm_nonneg ψ₁)
      fun x ↦ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₁ x).2
    have hb4 := (mul_cont_bound_of_integrable hci hci_bd ψ₂.continuous (norm_nonneg ψ₂)
      fun y ↦ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ₂ y).2
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff_le : |(∫ x, (ρ k t x * u k t x i) * ψ₁ x) * (∫ y, ρ k t y * ψ₂ y) -
        (∫ x, ρ k t x * ψ₁ x) * (∫ y, (ρ k t y * u k t y i) * ψ₂ y)| ≤
        2 * ((M_m * ‖ψ₁‖) * (M_ρ * ‖ψ₂‖) + (M_ρ * ‖ψ₁‖) * (M_m * ‖ψ₂‖)) := by
      have hp1 : |(∫ x, (ρ k t x * u k t x i) * ψ₁ x) * (∫ y, ρ k t y * ψ₂ y)| ≤
          (M_m * ‖ψ₁‖) * (M_ρ * ‖ψ₂‖) := by
        rw [abs_mul]; exact mul_le_mul hb1 hb2 (abs_nonneg _) (mul_nonneg hMm0 (norm_nonneg _))
      have hp2 : |(∫ x, ρ k t x * ψ₁ x) * (∫ y, (ρ k t y * u k t y i) * ψ₂ y)| ≤
          (M_ρ * ‖ψ₁‖) * (M_m * ‖ψ₂‖) := by
        rw [abs_mul]; exact mul_le_mul hb3 hb4 (abs_nonneg _) (mul_nonneg hMρ0 (norm_nonneg _))
      have hsub_le := (abs_sub _ _).trans (add_le_add hp1 hp2)
      have hnn_rhs : 0 ≤ (M_m * ‖ψ₁‖) * (M_ρ * ‖ψ₂‖) + (M_ρ * ‖ψ₁‖) * (M_m * ‖ψ₂‖) :=
        by positivity
      linarith
    exact mul_le_mul ((hCη ⟨t, Ioo_subset_Icc_self htIoo, rfl⟩).trans (le_max_left _ _))
      hdiff_le (abs_nonneg _) (le_max_right _ _)
  -- Sum over `i : Fin d`
  have hsum_tend := tendsto_sum_finset Finset.univ fun i _ ↦ (hcoord i).2.2
  have hlhs : ∀ k, (∑ i : Fin d, ∫ q, W q i *
      (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * (u k q.1 q.2.1 i - u k q.1 q.2.2 i)) ∂μ_P) =
      ∫ q, (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) * ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W q⟫ ∂μ_P :=
    fun k ↦ by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1 k]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_); dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply]; ring
  have hrhs : (∑ i : Fin d, ∫ q, W q i * youngPairing (binaryTensorYoungMeasure ν q)
      (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)) ∂μ_P) =
      ∫ q, youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, W q⟫) ∂μ_P := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).2.1]
    have hm_E : Measurable (fun r : ℝ × PeriodicTorus d ↦
        ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r)) := by
      have hp : Measurable (fun p : (ℝ × PeriodicTorus d) × StateSpace d ↦
          ‖energyIntegrand γ p.2‖ₑ) :=
        ((continuous_energyIntegrand (by linarith : 0 ≤ γ)).comp continuous_snd).measurable.eNorm
      simpa only [IsYoungMeasure.toKernel_apply] using
        hp.lintegral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
    have hae_Q : ∀ᵐ r ∂μ_Q, Integrable (energyIntegrand γ) (ν r) := by
      have hm_set : MeasurableSet {r : ℝ × PeriodicTorus d |
          ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤} := measurableSet_lt hm_E measurable_const
      have hae_lt : ∀ᵐ r ∂μ_Q, ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤ := by
        rw [ae_iff, show {r : ℝ × PeriodicTorus d | ¬∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤} =
            {r : ℝ × PeriodicTorus d | ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤}ᶜ from rfl,
          Measure.prod_apply hm_set.compl]
        exact (lintegral_congr_ae (hlim.energy_bdd_slice.mono fun t ht ↦
          (ae_iff.mp (ht.1.mono fun _ hx ↦ hx.2) :
            volume {x | ¬∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν (t, x)) < ⊤} = 0))).trans (by simp)
      exact hae_lt.mono fun r hr ↦
        ⟨(continuous_energyIntegrand (by linarith : 0 ≤ γ)).aestronglyMeasurable, hr⟩
    refine integral_congr_ae ?_
    filter_upwards [qmp1.ae hae_Q, qmp2.ae hae_Q] with q hq1 hq2
    dsimp only [Prod.map, id] at hq1 hq2
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.1)
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.2)
    have hi_q : ∀ i : Fin d, Integrable (fun w : StateSpace d × StateSpace d ↦
        W q i * (stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)))
        (binaryTensorYoungMeasure ν q) := fun i ↦ by
      obtain ⟨hs1, _, hm1⟩ := hmom_e i hq1
      obtain ⟨hs2, _, hm2⟩ := hmom_e i hq2
      have hμ₂ := binaryTensorYoungMeasure_apply ν q.1 q.2.1 q.2.2
      have hsub : Integrable (fun w : StateSpace d × StateSpace d ↦
          (stateDensity w.1 * stateVel w.1 i) * stateDensity w.2 -
          stateDensity w.1 * (stateDensity w.2 * stateVel w.2 i))
          (binaryTensorYoungMeasure ν q) := by
        rw [hμ₂]; exact int_sub_fn (hm1.mul_prod hs2) (hs1.mul_prod hm2)
      exact (hsub.const_mul (W q i)).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hterm_eq : ∀ i : Fin d,
        W q i * youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)) =
        ∫ w, W q i * (stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i))
          ∂(binaryTensorYoungMeasure ν q) := fun i ↦ by
      rw [youngPairing_apply, ← integral_const_mul]
    simp_rw [hterm_eq]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_q i, youngPairing_apply]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply]; ring
  rw [← hrhs]; exact hsum_tend.congr hlhs

end Papers.arxiv_2412_09590
