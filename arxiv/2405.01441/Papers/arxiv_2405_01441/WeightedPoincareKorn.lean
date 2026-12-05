module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.GaussianPoincareKorn
public import Papers.arxiv_2405_01441.WeightedKorn

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Poincaré--Korn Inequality and Proposition 1 (`C_P(μ) < ∞ ⇒ C_{PK}(μ) < ∞`)

Smooth weighted Poincaré--Korn inequality on $C_c^\infty(\mathbb{R}^n, \mathbb{R}^n)$,
bump-function mollification and radial-cutoff extension to all admissible Poincaré--Korn fields
$u \in \mathcal{C}(\mu)$, and Proposition 1 of Thomas A. Courtade and Max Fathi, *Stability of the
Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.exists_poincareKornInequality_of_poincareInequality`: existence of a
  finite Poincaré--Korn constant from `Measure.PoincareInequality`.
- `Papers.arxiv_2405_01441.poincareKornConstant_lt_top_of_poincareConstant_lt_top`,
  `Papers.arxiv_2405_01441.poincareKornConstant_lt_top_of_poincareConstant_lt_top_opNorm`:
  Proposition 1 Part B (`C_P(μ) < ∞ ⇒ C_{PK}(μ) < ∞`) in Hilbert--Schmidt and operator-norm
  Hessian formulations.
- `Papers.arxiv_2405_01441.proposition_one`: full Proposition 1 (`main.tex` lines 109--113,
  citing `[CDHMM, Theorem 1]`).

## Source correspondence

- Section 1 (`main.tex` lines 109--113, Proposition 1): $C_{PK}(\gamma) = 1$ ($n \ge 2$) and
  $C_P(\mu) < \infty \Rightarrow C_{PK}(\mu) < \infty$ under
  $\forall \varepsilon > 0,\,\exists C_\varepsilon > 0 : \|\nabla^2 \phi(x)\|^2 \le \varepsilon
  |\nabla \phi(x)|^2 + C_\varepsilon$.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes` for the
minus-sign typo in `main.tex` line 83.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

local notation "Euc" n:max => EuclideanSpace ℝ (Fin n)

private lemma poincareKorn_contDiff_hasCompactSupport_of_korn {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hμc : IsCenteredMeasure μ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P)
    {C_K : ℝ} (_hCK_pos : 0 < C_K)
    (hkorn : ∀ {w : Euc n → Euc n},
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∃ A : antisymCLMSubmodule (Euc n),
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) ∂μ ≤
          C_K * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ)
    {w : Euc n → Euc n}
    (hw_cd : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) :
    let w₀ : Euc n → Euc n := fun x ↦ w x - ∫ y, w y ∂μ
    ∫ x, ‖w₀ x - antisymProj μ w₀ x‖ ^ 2 ∂μ ≤
      (max C_P 0 * C_K) * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
  intro w₀
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_withDensity_exp_neg hφ.continuous hμ
  have hμ2 : MemLp (id : Euc n → Euc n) 2 μ := memLp_id_two_of_poincareInequality hP
  obtain ⟨A, hA_korn⟩ := hkorn hw_cd hw_supp
  have hw_lp : MemLp w 2 μ := hw_cd.continuous.memLp_of_hasCompactSupport hw_supp
  have hw₀_lp : MemLp w₀ 2 μ := hw_lp.sub (memLp_const _)
  let z : Euc n → Euc n := fun x ↦ w₀ x - A.1 x
  have hz_cd : ContDiff ℝ ∞ z := (hw_cd.sub contDiff_const).sub A.1.contDiff
  have hA_lp : MemLp (fun x ↦ A.1 x) 2 μ := hμ2.continuousLinearMap_comp A.1
  have hz_lp : MemLp z 2 μ := hw₀_lp.sub hA_lp
  have hz_mean : ∫ x, z x ∂μ = 0 := by
    have hA_mean : ∫ x, A.1 x ∂μ = 0 := by
      simpa [hμc.integral_id] using A.1.integral_comp_comm hμc.integrable_id
    have hw₀_mean : ∫ x, w₀ x ∂μ = 0 := by
      dsimp [w₀]
      rw [integral_sub (hw_lp.integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    dsimp [z]
    rw [integral_sub (hw₀_lp.integrable one_le_two) (hA_lp.integrable one_le_two),
      hw₀_mean, hA_mean, sub_self]
  have hz_fd (x : Euc n) : fderiv ℝ z x = fderiv ℝ w x - A.1 := by
    have h1 := (hw_cd.differentiable (by simp) x).hasFDerivAt
    have h2 := hasFDerivAt_const (𝕜 := ℝ) (∫ y, w y ∂μ) x
    have heq : z = (w - fun _ ↦ ∫ y, w y ∂μ) - (A.1 : Euc n → Euc n) := rfl
    rw [heq, ((h1.sub h2).sub A.1.hasFDerivAt).fderiv, sub_zero]
  have hdw_lp : MemLp (fderiv ℝ w) 2 μ :=
    (hw_cd.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hw_supp.fderiv ℝ)
  have hdz_lp : MemLp (fderiv ℝ z) 2 μ := by
    rw [funext hz_fd]
    exact hdw_lp.sub (memLp_const A.1)
  -- Coordinatewise Poincaré inequality on `zk k x = ⟪z x, b k⟫_ℝ`.
  let zk : Fin n → Euc n → ℝ := fun k x ↦ ⟪z x, b k⟫_ℝ
  have hzk_cd (k : Fin n) : ContDiff ℝ ∞ (zk k) := hz_cd.inner ℝ contDiff_const
  have hzk_lp (k : Fin n) : MemLp (zk k) 2 μ :=
    (hz_lp.continuousLinearMap_comp (innerSL ℝ (b k))).congr_norm
      (hz_cd.continuous.inner continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by dsimp [zk]; rw [real_inner_comm])
  have hzk_fd (k : Fin n) (x : Euc n) :
      fderiv ℝ (zk k) x = (innerSL ℝ (b k)).comp (fderiv ℝ w x - A.1) := by
    have heq : zk k = (innerSL ℝ (b k)) ∘ z := by
      funext y; simp [zk, real_inner_comm]
    rw [heq, ((innerSL ℝ (b k)).hasFDerivAt.comp x
      ((hz_cd.differentiable (by simp) x).hasFDerivAt)).fderiv, hz_fd x]
  have hzk_fd_norm_lp (k : Fin n) : MemLp (fun x ↦ ‖fderiv ℝ (zk k) x‖) 2 μ := by
    have h1 : MemLp (fun x ↦ (innerSL ℝ (b k)).comp (fderiv ℝ z x)) 2 μ :=
      hdz_lp.continuousLinearMap_comp
        (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ (innerSL ℝ (b k)))
    refine h1.norm.congr_norm
      (((hzk_cd k).continuous_fderiv (by simp)).norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [hzk_fd k x, hz_fd x])
  have hzk_mean (k : Fin n) : ∫ x, zk k x ∂μ = 0 := by
    have h := (innerSL ℝ (b k)).integral_comp_comm (hz_lp.integrable one_le_two)
    have h2 : ∫ x, ⟪b k, z x⟫_ℝ ∂μ = 0 := by
      simpa [hz_mean] using h
    simpa only [zk, real_inner_comm (b k)] using h2
  have hzk_poinc (k : Fin n) :
      ∫ x, zk k x ^ 2 ∂μ ≤ max C_P 0 * ∫ x, ‖fderiv ℝ (zk k) x‖ ^ 2 ∂μ := by
    have hp := hP.apply (zk k) (hzk_cd k) (hzk_lp k) (hzk_fd_norm_lp k)
    have hvar : variance (zk k) μ = ∫ x, zk k x ^ 2 ∂μ := by
      rw [variance_eq_integral (hzk_cd k).continuous.aemeasurable, hzk_mean k]
      simp only [sub_zero]
    rw [hvar] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_left C_P 0)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hfd_zk_sq (k : Fin n) (x : Euc n) :
      ‖fderiv ℝ (zk k) x‖ ^ 2 = ∑ j : Fin n, ⟪(fderiv ℝ w x - A.1) (b j), b k⟫_ℝ ^ 2 := by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv, ← b.sum_sq_inner_left (gradient (zk k) x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_gradient_left, hzk_fd k x, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm (b k)]
  have hi_zk2 (k : Fin n) : Integrable (fun x ↦ zk k x ^ 2) μ := by
    simpa using (hzk_lp k).integrable_sq
  have hi_fzk2 (k : Fin n) : Integrable (fun x ↦ ‖fderiv ℝ (zk k) x‖ ^ 2) μ := by
    simpa using (hzk_fd_norm_lp k).integrable_sq
  have hz_sq_le :
      ∫ x, ‖z x‖ ^ 2 ∂μ ≤ max C_P 0 * ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) ∂μ := by
    have hz_pt (x : Euc n) : ‖z x‖ ^ 2 = ∑ k : Fin n, zk k x ^ 2 :=
      (b.sum_sq_inner_left (z x)).symm
    have hhs_pt (x : Euc n) :
        (∑ k : Fin n, ‖fderiv ℝ (zk k) x‖ ^ 2) = TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) := by
      simp_rw [hfd_zk_sq]
      rw [Finset.sum_comm, eucHsSq_euclideanSpace_eq_sum]
    calc ∫ x, ‖z x‖ ^ 2 ∂μ
        = ∑ k : Fin n, ∫ x, zk k x ^ 2 ∂μ := by
          rw [integral_congr_ae (ae_of_all _ hz_pt), integral_finsetSum _ fun k _ ↦ hi_zk2 k]
      _ ≤ ∑ k : Fin n, max C_P 0 * ∫ x, ‖fderiv ℝ (zk k) x‖ ^ 2 ∂μ :=
          Finset.sum_le_sum fun k _ ↦ hzk_poinc k
      _ = max C_P 0 * ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) ∂μ := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ ↦ hi_fzk2 k,
            integral_congr_ae (ae_of_all _ hhs_pt)]
  have hproj_le : ∫ x, ‖w₀ x - antisymProj μ w₀ x‖ ^ 2 ∂μ ≤ ∫ x, ‖z x‖ ^ 2 ∂μ := by
    rw [integral_norm_sub_antisymProj_sq_eq_iInf hμ2 hw₀_lp]
    have hbdd : BddBelow
        (Set.range fun B : antisymCLMSubmodule (Euc n) ↦ ∫ x, ‖w₀ x - B.1 x‖ ^ 2 ∂μ) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
    exact ciInf_le hbdd A
  exact hproj_le.trans (hz_sq_le.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hA_korn (le_max_right C_P 0)))

private lemma tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub_measure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : MemLp (id : E → E) 2 μ)
    {g : E → E} {f : ℕ → E → E}
    (hg : MemLp g 2 μ) (hf : ∀ k, MemLp (f k) 2 μ)
    (htend : Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦
        let wk : E → E := fun x ↦ f k x - ∫ y, f k y ∂μ
        ∫ x, ‖wk x - antisymProj μ wk x‖ ^ 2 ∂μ)
      atTop
      (𝓝
        (let w : E → E := fun x ↦ g x - ∫ y, g y ∂μ
        ∫ x, ‖w x - antisymProj μ w x‖ ^ 2 ∂μ)) := by
  have hmean : Tendsto (fun k ↦ ∫ y, f k y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htend (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdiff_lp : MemLp (f k - g) 2 μ := (hf k).sub hg
    have h1 := hdiff_lp.integral_norm_le_mul_eLpNorm (p := 2) one_le_two
    simp only [measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h1
    have h2 : ‖(∫ y, f k y ∂μ) - ∫ y, g y ∂μ‖ ≤ ∫ y, ‖(f k - g) y‖ ∂μ := by
      rw [← integral_sub ((hf k).integrable one_le_two) (hg.integrable one_le_two)]
      exact norm_integral_le_integral_norm _
    have h4 : (eLpNorm (f k - g) 2 μ).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN k hk)).trans
        (ENNReal.toReal_ofReal (half_pos hε).le).le
    rw [dist_eq_norm]
    exact ((h2.trans h1).trans h4).trans_lt (half_lt_self hε)
  let wk : ℕ → E → E := fun k x ↦ f k x - ∫ y, f k y ∂μ
  let w : E → E := fun x ↦ g x - ∫ y, g y ∂μ
  have hwk_lp (k : ℕ) : MemLp (wk k) 2 μ := (hf k).sub (memLp_const _)
  have hw_lp : MemLp w 2 μ := hg.sub (memLp_const _)
  have hwk_tend : Tendsto (fun k ↦ eLpNorm (wk k - w) 2 μ) atTop (𝓝 0) := by
    have hsub (k : ℕ) : wk k - w = (f k - g) - fun _ ↦ (∫ y, f k y ∂μ) - ∫ y, g y ∂μ := by
      funext x; dsimp only [wk, w, Pi.sub_apply]; abel
    simp_rw [hsub]
    have hmean_enn :
        Tendsto (fun k ↦ ENNReal.ofReal ‖(∫ y, f k y ∂μ) - ∫ y, g y ∂μ‖) atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun k ↦ ‖(∫ y, f k y ∂μ) - ∫ y, g y ∂μ‖) atTop (𝓝 0) := by
        simpa using (hmean.sub_const (∫ y, g y ∂μ)).norm
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hsub0
      rwa [ENNReal.ofReal_zero] at hc
    have hadd : Tendsto
        (fun k ↦ eLpNorm (f k - g) 2 μ + ENNReal.ofReal ‖(∫ y, f k y ∂μ) - ∫ y, g y ∂μ‖)
        atTop (𝓝 0) := by
      simpa only [add_zero] using htend.add hmean_enn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    calc eLpNorm ((f k - g) - fun _ ↦ (∫ y, f k y ∂μ) - ∫ y, g y ∂μ) 2 μ
        ≤ eLpNorm (f k - g) 2 μ +
            eLpNorm (fun _ : E ↦ (∫ y, f k y ∂μ) - ∫ y, g y ∂μ) 2 μ :=
          eLpNorm_sub_le one_le_two
      _ = eLpNorm (f k - g) 2 μ + ENNReal.ofReal ‖(∫ y, f k y ∂μ) - ∫ y, g y ∂μ‖ := by
          rw [eLpNorm_const' _ (by norm_num) (by norm_num), ofReal_norm]
          simp
  let rk : ℕ → E → E := fun k x ↦ wk k x - antisymProj μ (wk k) x
  let r : E → E := fun x ↦ w x - antisymProj μ w x
  have hrk_lp (k : ℕ) : MemLp (rk k) 2 μ :=
    (hwk_lp k).sub (hμ2.continuousLinearMap_comp (antisymProj μ (wk k)))
  have hr_lp : MemLp r 2 μ :=
    hw_lp.sub (hμ2.continuousLinearMap_comp (antisymProj μ w))
  have hrk_tend : Tendsto (fun k ↦ eLpNorm (rk k - r) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwk_tend
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    have hdiff_eq : rk k - r = fun x ↦ (wk k - w) x - antisymProj μ (wk k - w) x := by
      ext x
      dsimp only [rk, r, Pi.sub_apply]
      rw [antisymProj_sub hμ2 (hwk_lp k) hw_lp, sub_apply]
      abel
    have hdiff_lp : MemLp (rk k - r) 2 μ := (hrk_lp k).sub hr_lp
    have hwk_diff_lp : MemLp (wk k - w) 2 μ := (hwk_lp k).sub hw_lp
    have hint_le : ∫ x, ‖(rk k - r) x‖ ^ 2 ∂μ ≤ ∫ x, ‖(wk k - w) x‖ ^ 2 ∂μ := by
      have hbdd : BddBelow
          (Set.range fun A : antisymCLMSubmodule E ↦ ∫ x, ‖(wk k - w) x - A.1 x‖ ^ 2 ∂μ) :=
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
      simp_rw [hdiff_eq]
      rw [integral_norm_sub_antisymProj_sq_eq_iInf hμ2 hwk_diff_lp]
      simpa using ciInf_le hbdd 0
    have hint_rpow_le :
        ∫ x, ‖(rk k - r) x‖ ^ (2 : ℝ≥0∞).toReal ∂μ ≤
          ∫ x, ‖(wk k - w) x‖ ^ (2 : ℝ≥0∞).toReal ∂μ := by
      simpa [ENNReal.toReal_ofNat] using hint_le
    rw [hdiff_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      hwk_diff_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ by positivity) hint_rpow_le (by positivity))
  exact MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hr_lp hrk_lp hrk_tend

private lemma tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub_euclidean {n : ℕ}
    {μ : Measure (Euc n)}
    {G : Euc n → Euc n →L[ℝ] Euc n}
    {F : ℕ → Euc n → Euc n →L[ℝ] Euc n}
    (hG : MemLp G 2 μ) (hF : ∀ k, MemLp (F k) 2 μ)
    (htend : Tendsto (fun k ↦ eLpNorm (F k - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, TauCeti.PDE.eucHsSq (F k x) ∂μ) atTop
      (𝓝 (∫ x, TauCeti.PDE.eucHsSq (G x) ∂μ)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ev : Fin n → Fin n → (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ :=
    fun j l ↦ (innerSL ℝ (b l)).comp (ContinuousLinearMap.apply ℝ (Euc n) (b j))
  have hev_apply (j l : Fin n) (T : Euc n →L[ℝ] Euc n) : ev j l T = ⟪T (b j), b l⟫_ℝ := by
    simp [ev, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hG_jl (j l : Fin n) : MemLp (fun x ↦ ev j l (G x)) 2 μ :=
    hG.continuousLinearMap_comp (ev j l)
  have hF_jl (k : ℕ) (j l : Fin n) : MemLp (fun x ↦ ev j l (F k x)) 2 μ :=
    (hF k).continuousLinearMap_comp (ev j l)
  have htend_jl (j l : Fin n) :
      Tendsto (fun k ↦ ∫ x, ‖ev j l (F k x)‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ x, ‖ev j l (G x)‖ ^ 2 ∂μ)) := by
    refine MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hG_jl j l)
      (fun k ↦ hF_jl k j l) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    have hmeas : AEStronglyMeasurable ((fun x ↦ ev j l (F k x)) - fun x ↦ ev j l (G x)) μ :=
      ((hF_jl k j l).sub (hG_jl j l)).aestronglyMeasurable
    refine eLpNorm_mono_ae hmeas (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← map_sub, hev_apply, Real.norm_eq_abs]
    calc |⟪(F k x - G x) (b j), b l⟫_ℝ|
        ≤ ‖(F k x - G x) (b j)‖ * ‖b l‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖F k x - G x‖ * ‖b j‖) * ‖b l‖ :=
          mul_le_mul_of_nonneg_right ((F k x - G x).le_opNorm (b j)) (norm_nonneg _)
      _ = ‖(F k - G) x‖ := by simp [b.orthonormal.1 j, b.orthonormal.1 l]
  have hsum_tend :
      Tendsto (fun k ↦ ∑ j : Fin n, ∑ l : Fin n, ∫ x, ‖ev j l (F k x)‖ ^ 2 ∂μ) atTop
        (𝓝 (∑ j : Fin n, ∑ l : Fin n, ∫ x, ‖ev j l (G x)‖ ^ 2 ∂μ)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun l _ ↦ htend_jl j l
  have hF_eq (k : ℕ) :
      (∑ j : Fin n, ∑ l : Fin n, ∫ x, ‖ev j l (F k x)‖ ^ 2 ∂μ) =
        ∫ x, TauCeti.PDE.eucHsSq (F k x) ∂μ := by
    have hi (j l : Fin n) : Integrable (fun x ↦ ‖ev j l (F k x)‖ ^ 2) μ := by
      simpa using (hF_jl k j l).integrable_sq
    rw [Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun l _ ↦ hi j l).symm,
      ← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hi j l]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [eucHsSq_euclideanSpace_eq_sum (F k x)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [hev_apply, Real.norm_eq_abs, sq_abs]
  have hG_eq :
      (∑ j : Fin n, ∑ l : Fin n, ∫ x, ‖ev j l (G x)‖ ^ 2 ∂μ) =
        ∫ x, TauCeti.PDE.eucHsSq (G x) ∂μ := by
    have hi (j l : Fin n) : Integrable (fun x ↦ ‖ev j l (G x)‖ ^ 2) μ := by
      simpa using (hG_jl j l).integrable_sq
    rw [Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun l _ ↦ hi j l).symm,
      ← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hi j l]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [eucHsSq_euclideanSpace_eq_sum (G x)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [hev_apply, Real.norm_eq_abs, sq_abs]
  simpa only [hF_eq, hG_eq] using hsum_tend

private lemma memLp_volume_of_memLp_exp_neg_of_supported {n : ℕ}
    {φ : Euc n → ℝ} (hφ : Continuous φ)
    {μ : Measure (Euc n)}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {F : Type*} [NormedAddCommGroup F]
    {g : Euc n → F} {R : ℝ}
    (hg_lp : MemLp g 2 μ)
    (hg_supp : ∀ x, x ∉ Metric.closedBall (0 : Euc n) R → g x = 0) :
    MemLp g 2 volume := by
  let R₀ : ℝ := max R 0
  have hcomp : IsCompact (Metric.closedBall (0 : Euc n) R₀) := isCompact_closedBall 0 R₀
  have hne : (Metric.closedBall (0 : Euc n) R₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x_min, _, hmin⟩ := hcomp.exists_isMinOn hne (Real.continuous_exp.comp hφ.neg).continuousOn
  let c₀ : ℝ := Real.exp (-φ x_min)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hc₀_ne : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
  have hc₀_top : ENNReal.ofReal c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun x : Euc n ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
    (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal
  have hva : (volume : Measure (Euc n)) ≪ μ := by
    intro s hs0
    obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs0
    rw [hμ, withDensity_apply _ ht_meas, lintegral_eq_zero_iff' hmeas.aemeasurable] at ht0
    change ∀ᵐ x ∂volume.restrict t, ENNReal.ofReal (Real.exp (-φ x)) = 0 at ht0
    rw [ae_restrict_iff' ht_meas] at ht0
    have hae : ∀ᵐ x ∂(volume : Measure (Euc n)), x ∉ t := by
      filter_upwards [ht0] with x hx hxt
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-φ x))).ne' (hx hxt)
    exact measure_mono_null hst (by simpa using ae_iff.mp hae)
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (hg_lp.aestronglyMeasurable.mono_ac hva), ENNReal.toReal_ofNat]
  have hμ_fin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hg_lp.aestronglyMeasurable).mp hg_lp.eLpNorm_lt_top
  have hdens_meas : AEMeasurable (fun x : Euc n ↦ ENNReal.ofReal (Real.exp (-φ x))) volume :=
    hmeas.aemeasurable
  have hg_aem : AEMeasurable (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) := by
    rw [← hμ]; exact hg_lp.aestronglyMeasurable.eNorm.pow_const _
  rw [hμ, lintegral_withDensity_eq_lintegral_mul₀' hdens_meas hg_aem] at hμ_fin
  have hdom : ENNReal.ofReal c₀ * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) * ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul' _ _ hc₀_top]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Euc n) R
    · have hxR₀ : x ∈ Metric.closedBall (0 : Euc n) R₀ :=
        Metric.closedBall_subset_closedBall (le_max_left R 0) hx
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hmin hxR₀)) (by positivity)
    · simp [hg_supp x hx]
  rcases ENNReal.mul_lt_top_iff.mp (hdom.trans_lt hμ_fin) with ⟨_, hfin⟩ | h0 | h0
  · exact hfin
  · exact absurd h0 hc₀_ne
  · rw [h0]; simp

private lemma eLpNorm_exp_neg_le_of_supported {n : ℕ}
    {φ : Euc n → ℝ} (hφ : Continuous φ)
    {μ : Measure (Euc n)}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {F : Type*} [NormedAddCommGroup F]
    {R : ℝ} (_hR : 0 ≤ R) {Mφ : ℝ} (hMφ_pos : 0 < Mφ)
    (hMφ : ∀ x ∈ Metric.closedBall (0 : Euc n) R, Real.exp (-φ x) ≤ Mφ)
    {h : Euc n → F} (hh_vol : MemLp h 2 volume)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : Euc n) R → h x = 0) :
    MemLp h 2 μ ∧
      eLpNorm h 2 μ ≤ ENNReal.ofReal (Real.sqrt Mφ) * eLpNorm h 2 volume := by
  have hac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous volume _
  have hh_aem : AEStronglyMeasurable h μ := hh_vol.aestronglyMeasurable.mono_ac hac
  have hdens_meas : AEMeasurable (fun x : Euc n ↦ ENNReal.ofReal (Real.exp (-φ x))) volume :=
    (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal.aemeasurable
  have hh_aem_wd : AEMeasurable (fun x ↦ ‖h x‖ₑ ^ (2 : ℝ))
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) := by
    rw [← hμ]; exact hh_aem.eNorm.pow_const _
  have hlint_le :
      ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal Mφ * ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul₀' hdens_meas hh_aem_wd,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Euc n) R
    · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hMφ x hx)) (by positivity)
    · simp [hh_supp x hx]
  have hvol_fin : ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hh_vol.aestronglyMeasurable).mp hh_vol.eLpNorm_lt_top
  have hμ_lp : MemLp h 2 μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hh_aem, ENNReal.toReal_ofNat]
    exact hlint_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_fin)
  refine ⟨hμ_lp, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh_aem,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh_vol.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal Mφ * ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = (ENNReal.ofReal Mφ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt Mφ) *
          (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hMφ_pos]

private lemma conv_normedBump_eq_zero_outside {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φb : ContDiffBump (0 : Euc n)} (hφ_le_one : φb.rOut ≤ 1)
    {R₀ : ℝ} {h : Euc n → F} (hh_out : ∀ x, x ∉ Metric.closedBall (0 : Euc n) R₀ → h x = 0)
    (x : Euc n) (hx : x ∉ Metric.closedBall (0 : Euc n) (R₀ + 1)) :
    (φb.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x = 0 := by
  rw [convolution_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, Pi.zero_apply]
  by_cases ht : ‖t‖ < φb.rOut
  · have hxt : x - t ∉ Metric.closedBall (0 : Euc n) R₀ := by
      intro hmem
      apply hx
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
      have ht1 : ‖t‖ ≤ 1 := ht.le.trans hφ_le_one
      linarith
    rw [hh_out (x - t) hxt, smul_zero]
  · push Not at ht
    have h0 : φb t = 0 := φb.zero_of_le_dist (by rwa [dist_zero_right])
    have hn0 : φb.normed volume t = 0 := by simp [ContDiffBump.normed_def, h0]
    rw [hn0, zero_smul]

private lemma poincareKorn_differentiable_hasCompactSupport_of_korn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμc : IsCenteredMeasure μ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P)
    {C_K : ℝ} (_hCK_pos : 0 < C_K)
    (hkorn : ∀ {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∃ A : antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)),
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) ∂μ ≤
          C_K * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_diff : Differentiable ℝ g) (hg_supp : HasCompactSupport g)
    (hg_lp : MemLp g 2 μ) (hg_sym : MemLp (symGrad g) 2 μ) :
    let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ g x - ∫ y, g y ∂μ
    ∫ x, ‖w x - antisymProj μ w x‖ ^ 2 ∂μ ≤
      (max C_P 0 * C_K) * ∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂μ := by
  intro w
  have hμ2 : MemLp (id : Euc n → Euc n) 2 μ := memLp_id_two_of_poincareInequality hP
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : Euc n)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hg_out (x : Euc n) (hx : x ∉ Metric.closedBall (0 : Euc n) (max R 0)) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hts ↦
      hx (Metric.closedBall_subset_closedBall (le_max_left R 0) (hR hts))
  have hsym_out (x : Euc n) (hx : x ∉ Metric.closedBall (0 : Euc n) (max R 0)) :
      symGrad g x = 0 := by
    have hf0 : fderiv ℝ g x = 0 := by
      refine (hasFDerivAt_zero_of_eventually_const (0 : Euc n) ?_).fderiv
      filter_upwards [hg_supp.isClosed.isOpen_compl.mem_nhds fun hts ↦
        hx (Metric.closedBall_subset_closedBall (le_max_left R 0) (hR hts))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [symGrad_def, hf0]
  have hg_vol : MemLp g 2 volume :=
    memLp_volume_of_memLp_exp_neg_of_supported hφ.continuous hμ hg_lp hg_out
  have hsym_vol : MemLp (symGrad g) 2 volume :=
    memLp_volume_of_memLp_exp_neg_of_supported hφ.continuous hμ hg_sym hsym_out
  -- Maximum of `exp(-φ)` on `closedBall 0 R₁`.
  obtain ⟨x_max, _, hmax⟩ := (isCompact_closedBall (0 : Euc n) R₁).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR₁_pos.le⟩
    (Real.continuous_exp.comp hφ.continuous.neg).continuousOn
  let Mφ : ℝ := Real.exp (-φ x_max)
  have hMφ_pos : 0 < Mφ := Real.exp_pos _
  let φb : ℕ → ContDiffBump (0 : Euc n) := fun k ↦
    { rIn := ((k : ℝ) + 1)⁻¹ / 2
      rOut := ((k : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ_rOut : Tendsto (fun k ↦ (φb k).rOut) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hφ_le_one (k : ℕ) : (φb k).rOut ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let f : ℕ → Euc n → Euc n :=
    fun k ↦ (φb k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hf_cd (k : ℕ) : ContDiff ℝ ∞ (f k) :=
    (φb k).hasCompactSupport_normed.contDiff_convolution_left (n := (⊤ : ℕ∞))
      (ContinuousLinearMap.lsmul ℝ ℝ) (φb k).contDiff_normed
      hg_diff.continuous.locallyIntegrable
  have hf_supp (k : ℕ) : HasCompactSupport (f k) :=
    (φb k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_supp
  have hsym_f (k : ℕ) :
      symGrad (f k) =
        (φb k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] symGrad g :=
    funext fun x ↦ symGrad_convolution_eq (φb k) hg_diff hg_supp hsym_vol x
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hf_vol (k : ℕ) : MemLp (f k) 2 volume :=
    (Lp.memLp (TauCeti.normedBumpLp h2ne (φb k) volume (hg_vol.toLp g))).ae_eq
      (TauCeti.normedBumpLp_ae_eq_convolution h2ne (φb k) hg_vol)
  have hsym_f_vol (k : ℕ) : MemLp (symGrad (f k)) 2 volume := by
    rw [hsym_f]
    exact (Lp.memLp (TauCeti.normedBumpLp h2ne (φb k) volume (hsym_vol.toLp (symGrad g)))).ae_eq
      (TauCeti.normedBumpLp_ae_eq_convolution h2ne (φb k) hsym_vol)
  have hf_lp (k : ℕ) : MemLp (f k) 2 μ :=
    (eLpNorm_exp_neg_le_of_supported hφ.continuous hμ hR₁_pos.le hMφ_pos hmax (hf_vol k)
      (conv_normedBump_eq_zero_outside (hφ_le_one k) hg_out)).1
  have hsym_f_lp (k : ℕ) : MemLp (symGrad (f k)) 2 μ :=
    (eLpNorm_exp_neg_le_of_supported hφ.continuous hμ hR₁_pos.le hMφ_pos hmax (hsym_f_vol k)
      fun x hx ↦ by
        rw [hsym_f k]
        exact conv_normedBump_eq_zero_outside (hφ_le_one k) hsym_out x hx).1
  have hf_tend : Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ) atTop (𝓝 0) := by
    have hvol_t := TauCeti.tendsto_eLpNorm_normed_convolution_sub h2ne hφ_rOut hg_vol
    have hmul_t : Tendsto
        (fun k ↦ ENNReal.ofReal (Real.sqrt Mφ) * eLpNorm (f k - g) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hvol_t (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_t
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    exact (eLpNorm_exp_neg_le_of_supported hφ.continuous hμ hR₁_pos.le hMφ_pos hmax
      ((hf_vol k).sub hg_vol) fun x hx ↦ by
        have h1 := conv_normedBump_eq_zero_outside (hφ_le_one k) hg_out x hx
        have h2 := hg_out x fun hm ↦
          hx (Metric.closedBall_subset_closedBall (by dsimp [R₁]; linarith) hm)
        dsimp only [f, Pi.sub_apply]; rw [h1, h2, sub_zero]).2
  have hsym_tend : Tendsto (fun k ↦ eLpNorm (symGrad (f k) - symGrad g) 2 μ) atTop (𝓝 0) := by
    have hvol_t := TauCeti.tendsto_eLpNorm_normed_convolution_sub h2ne hφ_rOut hsym_vol
    have hmul_t : Tendsto
        (fun k ↦ ENNReal.ofReal (Real.sqrt Mφ) *
          eLpNorm (((φb k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] symGrad g) -
            symGrad g) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hvol_t (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_t
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    rw [hsym_f k]
    have hconv_lp :
        MemLp ((φb k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] symGrad g) 2 volume :=
      hsym_f k ▸ hsym_f_vol k
    exact (eLpNorm_exp_neg_le_of_supported hφ.continuous hμ hR₁_pos.le hMφ_pos hmax
      (hconv_lp.sub hsym_vol) fun x hx ↦ by
        have h1 := conv_normedBump_eq_zero_outside (hφ_le_one k) hsym_out x hx
        have h2 := hsym_out x fun hm ↦
          hx (Metric.closedBall_subset_closedBall (by dsimp [R₁]; linarith) hm)
        dsimp only [Pi.sub_apply]; rw [h1, h2, sub_zero]).2
  have hlim_lhs := tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub_measure hμ2 hg_lp hf_lp hf_tend
  have hlim_rhs :
      Tendsto (fun k ↦ (max C_P 0 * C_K) * ∫ x, TauCeti.PDE.eucHsSq (symGrad (f k) x) ∂μ) atTop
        (𝓝 ((max C_P 0 * C_K) * ∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂μ)) :=
    (tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub_euclidean hg_sym hsym_f_lp
      hsym_tend).const_mul (max C_P 0 * C_K)
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦
    poincareKorn_contDiff_hasCompactSupport_of_korn hφ hμc hμ hP _hCK_pos hkorn
      (hf_cd k) (hf_supp k)

/-! ### 4. Proposition 1 Part B and Full Proposition 1 -/

private lemma exists_radial_cutoff_admissible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {u : E → E} (hu : IsAdmissiblePKField μ u) :
    ∃ um : ℕ → E → E,
      (∀ m, Differentiable ℝ (um m)) ∧
      (∀ m, HasCompactSupport (um m)) ∧
      (∀ m, MemLp (um m) 2 μ) ∧
      (∀ m, MemLp (symGrad (um m)) 2 μ) ∧
      Tendsto (fun m ↦ eLpNorm (um m - u) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ eLpNorm (symGrad (um m) - symGrad u) 2 μ) atTop (𝓝 0) := by
  let χ : ContDiffBump (0 : E) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  have hχ_cd : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨Bχ, hBχ⟩ :=
    (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hχ_cd.continuous_fderiv one_ne_zero)
  let Bχ' : ℝ := max Bχ 0
  have hBχ'_nn : 0 ≤ Bχ' := le_max_right _ _
  let r : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hr_pos (m : ℕ) : 0 < r m := by dsimp only [r]; positivity
  have hr_le_one (m : ℕ) : r m ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    simpa [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let χm : ℕ → E → ℝ := fun m x ↦ χ (r m • x)
  let um : ℕ → E → E := fun m x ↦ χm m x • u x
  have hχm_cd (m : ℕ) : ContDiff ℝ 1 (χm m) := hχ_cd.comp (contDiff_id.const_smul (r m))
  have hχm_bd (m : ℕ) (x : E) : ‖χm m x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ.nonneg' _)]; exact χ.le_one
  have hdχm_bd (m : ℕ) (x : E) : ‖fderiv ℝ (χm m) x‖ ≤ Bχ' * r m := by
    have hd : HasFDerivAt (χm m) (r m • fderiv ℝ χ (r m • x)) x := by
      have h1 : HasFDerivAt (fun y : E ↦ r m • y) (r m • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul (r m)
      refine ((hχ_cd.differentiable one_ne_zero (r m • x)).hasFDerivAt.comp x h1).congr_fderiv ?_
      ext v; simp
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (hr_pos m).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hBχ (r m • x)).trans (le_max_left _ _)) (hr_pos m).le
  have hum_diff (m : ℕ) : Differentiable ℝ (um m) :=
    ((hχm_cd m).differentiable one_ne_zero).smul hu.differentiable
  have hum_supp (m : ℕ) : HasCompactSupport (um m) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((m : ℝ) + 1))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hdist : χ.rOut ≤ dist (r m • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hr_pos m).le]
      dsimp only [χ, r]
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      have heq : 2 * ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ = 2 := by field_simp
      nlinarith [hr_pos m]
    exact hx (by dsimp only [um, χm]; rw [χ.zero_of_le_dist hdist, zero_smul])
  have hum_lp (m : ℕ) : MemLp (um m) 2 μ :=
    hu.memLp.mono ((hum_diff m).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]
        calc ‖χm m x‖ * ‖u x‖ ≤ 1 * ‖u x‖ :=
              mul_le_mul_of_nonneg_right (hχm_bd m x) (norm_nonneg _)
          _ = ‖u x‖ := one_mul _)
  have hsym_um (m : ℕ) (x : E) :
      symGrad (um m) x =
        χm m x • symGrad u x + TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x)) := by
    have hd : HasFDerivAt (um m)
        (χm m x • fderiv ℝ u x + (fderiv ℝ (χm m) x).smulRight (u x)) x := by
      change HasFDerivAt (χm m • u) _ x
      simpa [add_comm] using
        ((hχm_cd m).differentiable one_ne_zero x).hasFDerivAt.smul (hu.differentiable x).hasFDerivAt
    rw [symGrad_def, hd.fderiv, map_add, map_smul, symGrad_def]
  have hsym_um_lp (m : ℕ) : MemLp (symGrad (um m)) 2 μ := by
    have h1 : MemLp (fun x ↦ χm m x • symGrad u x) 2 μ :=
      hu.memLp_symGrad.mono
        (((hχm_cd m).continuous.aestronglyMeasurable.smul hu.memLp_symGrad.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          calc ‖χm m x‖ * ‖symGrad u x‖ ≤ 1 * ‖symGrad u x‖ :=
                mul_le_mul_of_nonneg_right (hχm_bd m x) (norm_nonneg _)
            _ = ‖symGrad u x‖ := one_mul _)
    have h2 : MemLp (fun x ↦ TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x))) 2 μ :=
      (hu.memLp.const_smul (Bχ' * r m)).mono
        ((TauCeti.PDE.symPartL.continuous.comp
          (isBoundedBilinearMap_smulRight.continuous.comp
            (((hχm_cd m).continuous_fderiv one_ne_zero).prodMk
              hu.differentiable.continuous))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          calc ‖TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x))‖
              ≤ ‖(fderiv ℝ (χm m) x).smulRight (u x)‖ := TauCeti.PDE.norm_symPartL_le _
            _ ≤ ‖fderiv ℝ (χm m) x‖ * ‖u x‖ := (ContinuousLinearMap.norm_smulRight_apply _ _).le
            _ ≤ (Bχ' * r m) * ‖u x‖ :=
                mul_le_mul_of_nonneg_right (hdχm_bd m x) (norm_nonneg _)
            _ = ‖(Bχ' * r m) • u x‖ := by
                rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hBχ'_nn (hr_pos m).le)])
    exact (h1.add h2).ae_eq (ae_of_all _ fun x ↦ by dsimp; rw [hsym_um m x])
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hum_tend : Tendsto (fun m ↦ eLpNorm (um m - u) 2 μ) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto h2ne
      (Eventually.of_forall fun m ↦ (hum_lp m).aestronglyMeasurable) hu.memLp (C := 2)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have h1 : ‖um m x - u x‖ ≤ 2 * ‖u x‖ := by
        calc ‖χm m x • u x - u x‖ ≤ ‖χm m x • u x‖ + ‖u x‖ := norm_sub_le _ _
          _ ≤ 1 * ‖u x‖ + ‖u x‖ := by
              rw [norm_smul]
              exact add_le_add (mul_le_mul_of_nonneg_right (hχm_bd m x) (norm_nonneg (u x))) le_rfl
          _ = 2 * ‖u x‖ := by ring
      calc ‖um m x - u x‖ₑ = ENNReal.ofReal ‖um m x - u x‖ := (ofReal_norm (um m x - u x)).symm
        _ ≤ ENNReal.ofReal (2 * ‖u x‖) := ENNReal.ofReal_le_ofReal h1
        _ = ↑(2 : ℝ≥0) * ‖u x‖ₑ := by
            rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm (u x)]; norm_num
    · have h0 : Tendsto (fun m ↦ r m • x) atTop (𝓝 0) := by
        simpa using hr_tend.smul_const x
      have hev : ∀ᶠ m in atTop, um m x = u x := by
        filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with m hm
        rw [dist_zero_right] at hm
        have h1 : χm m x = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hm.le)
        dsimp only [um]; rw [h1, one_smul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hsym_tend : Tendsto (fun m ↦ eLpNorm (symGrad (um m) - symGrad u) 2 μ) atTop (𝓝 0) := by
    let bound : E → ℝ := fun x ↦ 2 * ‖symGrad u x‖ + Bχ' * ‖u x‖
    have hbound_lp : MemLp bound 2 μ :=
      (hu.memLp_symGrad.norm.const_mul 2).add (hu.memLp.norm.const_mul Bχ')
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto h2ne
      (Eventually.of_forall fun m ↦ (hsym_um_lp m).aestronglyMeasurable) hbound_lp (C := 1)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
      have hnonneg : 0 ≤ bound x := by dsimp only [bound]; positivity
      rw [Real.norm_of_nonneg hnonneg, hsym_um m x]
      have hrew :
          χm m x • symGrad u x + TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x)) -
            symGrad u x =
          (χm m x - 1) • symGrad u x +
            TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x)) := by
        rw [sub_smul, one_smul]; abel
      rw [hrew]
      calc ‖(χm m x - 1) • symGrad u x +
            TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x))‖
          ≤ ‖(χm m x - 1) • symGrad u x‖ +
              ‖TauCeti.PDE.symPartL ((fderiv ℝ (χm m) x).smulRight (u x))‖ := norm_add_le _ _
        _ ≤ 2 * ‖symGrad u x‖ + (Bχ' * r m) * ‖u x‖ := by
            refine add_le_add ?_ ?_
            · rw [norm_smul]
              have hχ1 : ‖χm m x - 1‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by linarith [hχm_bd m x, norm_one (α := ℝ)])
              exact mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
            · exact (TauCeti.PDE.norm_symPartL_le _).trans
                ((ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
                  (mul_le_mul_of_nonneg_right (hdχm_bd m x) (norm_nonneg _)))
        _ ≤ 2 * ‖symGrad u x‖ + Bχ' * ‖u x‖ := by
            have hbr : (Bχ' * r m) * ‖u x‖ ≤ Bχ' * ‖u x‖ := by
              calc (Bχ' * r m) * ‖u x‖
                  ≤ (Bχ' * 1) * ‖u x‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hr_le_one m) hBχ'_nn) (norm_nonneg _)
                _ = Bχ' * ‖u x‖ := by ring
            linarith
    · have h0 : Tendsto (fun m ↦ r m • x) atTop (𝓝 0) := by
        simpa using hr_tend.smul_const x
      have hev : ∀ᶠ m in atTop, symGrad (um m) x = symGrad u x := by
        filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with m hm
        rw [dist_zero_right] at hm
        have h1 : χm m x = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hm.le)
        have hd0 : fderiv ℝ (χm m) x = 0 := by
          refine (hasFDerivAt_zero_of_eventually_const (1 : ℝ) ?_).fderiv
          have hopen : IsOpen {y : E | ‖r m • y‖ < 1} :=
            isOpen_lt (continuous_id.const_smul (r m)).norm continuous_const
          filter_upwards [hopen.mem_nhds hm] with y hy
          exact χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le)
        simp [hsym_um m x, h1, hd0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨um, hum_diff, hum_supp, hum_lp, hsym_um_lp, hum_tend, hsym_tend⟩

/-- **Existence of a finite Poincaré--Korn inequality from a scalar Poincaré inequality**
(quantitative form of Proposition 1, Part B, `main.tex` lines 109--113): if $d\mu = e^{-\phi}\,dx$
is a centered probability measure with $\phi \in C^2(\mathbb{R}^n)$ satisfying
$\forall \varepsilon > 0,\,\exists C_\varepsilon > 0 : \|\nabla^2 \phi(x)\|_{\mathrm{HS}}^2 \le
\varepsilon \|\nabla \phi(x)\|^2 + C_\varepsilon$, and `Measure.PoincareInequality μ C_P` holds,
then there exists $C \ge 0$ such that `PoincareKornInequality μ C` holds. -/
theorem exists_poincareKornInequality_of_poincareInequality {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμc : IsCenteredMeasure μ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P) :
    ∃ C : ℝ≥0, PoincareKornInequality μ C := by
  have hμ2 : MemLp (id : Euc n → Euc n) 2 μ := memLp_id_two_of_poincareInequality hP
  obtain ⟨C_K, hCK_pos, hkorn⟩ := exists_weightedKornInequality_witness hφ hφ_hess hμ hP
  let C_val : ℝ := (max C_P 0 * C_K) / 2
  have hC_nn : 0 ≤ C_val := by dsimp [C_val]; positivity
  let C_nn : ℝ≥0 := ⟨C_val, hC_nn⟩
  refine ⟨C_nn, (poincareKornInequality_iff_of_memLp_id hμ2).mpr fun u hu ↦ ?_⟩
  have h2C : 2 * (C_nn : ℝ) = max C_P 0 * C_K := by
    change 2 * ((max C_P 0 * C_K) / 2) = _; ring
  rw [h2C]
  obtain ⟨um, hum_diff, hum_supp, hum_lp, hsym_um_lp, hum_tend, hsym_tend⟩ :=
    exists_radial_cutoff_admissible hu
  have hlim_lhs := tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub_measure hμ2 hu.memLp hum_lp hum_tend
  have hlim_rhs :
      Tendsto (fun m ↦ (max C_P 0 * C_K) * ∫ x, TauCeti.PDE.eucHsSq (symGrad (um m) x) ∂μ) atTop
        (𝓝 ((max C_P 0 * C_K) * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ)) :=
    (tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub_euclidean
      hu.memLp_symGrad hsym_um_lp hsym_tend).const_mul (max C_P 0 * C_K)
  have hmain := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun m ↦
    poincareKorn_differentiable_hasCompactSupport_of_korn hφ hμc hμ hP hCK_pos hkorn
      (hum_diff m) (hum_supp m) (hum_lp m) (hsym_um_lp m)
  dsimp only at hmain
  simp_rw [hu.integral_eq_zero, sub_zero] at hmain
  rwa [integral_norm_sub_antisymProj_sq_eq_iInf hμ2 hu.memLp] at hmain

/-- **Proposition 1, Part B (Hilbert--Schmidt Hessian formulation)** (`main.tex` lines 109--113,
citing `[CDHMM, Theorem 1]`): if $d\mu = e^{-\phi}\,dx$ is a centered probability measure on
$\mathbb{R}^n$ with $\phi \in C^2(\mathbb{R}^n)$ satisfying
$$\forall \varepsilon > 0,\,\exists C_\varepsilon > 0 :
  \|\nabla^2 \phi(x)\|_{\mathrm{HS}}^2 \le \varepsilon \|\nabla \phi(x)\|^2 + C_\varepsilon,$$
then $C_P(\mu) < \infty \Rightarrow C_{PK}(\mu) < \infty$. -/
theorem poincareKornConstant_lt_top_of_poincareConstant_lt_top {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμc : IsCenteredMeasure μ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (hCP : μ.poincareConstant < ⊤) :
    poincareKornConstant μ < ⊤ := by
  obtain ⟨C_P, hP, _⟩ := Measure.poincareConstant_lt_iff.mp hCP
  obtain ⟨C_PK, hPK⟩ := exists_poincareKornInequality_of_poincareInequality hφ hφ_hess hμc hμ hP
  exact poincareKornConstant_lt_iff.mpr ⟨C_PK, hPK, ENNReal.coe_lt_top⟩

/-- **Proposition 1, Part B (operator-norm Hessian formulation)** (`main.tex` lines 109--113):
since $\|\nabla^2 \phi(x)\|_{\mathrm{HS}}^2 \le n \|\nabla^2 \phi(x)\|_{\mathrm{op}}^2$, the
operator-norm growth hypothesis
$\forall \varepsilon > 0,\,\exists C_\varepsilon > 0 : \|\nabla^2 \phi(x)\|_{\mathrm{op}}^2 \le
\varepsilon \|\nabla \phi(x)\|^2 + C_\varepsilon$ likewise implies
$C_P(\mu) < \infty \Rightarrow C_{PK}(\mu) < \infty$. -/
theorem poincareKornConstant_lt_top_of_poincareConstant_lt_top_opNorm {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, ‖fderiv ℝ (gradient φ) x‖ ^ 2 ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμc : IsCenteredMeasure μ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (hCP : μ.poincareConstant < ⊤) :
    poincareKornConstant μ < ⊤ := by
  refine poincareKornConstant_lt_top_of_poincareConstant_lt_top hφ (fun ε hε ↦ ?_) hμc hμ hCP
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨Cε, hCε_pos, hbd⟩ := hφ_hess (ε / ((n : ℝ) + 1)) (div_pos hε hn1)
  refine ⟨((n : ℝ) + 1) * Cε, mul_pos hn1 hCε_pos, fun x ↦ ?_⟩
  have hhs : TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤
      (n : ℝ) * ‖fderiv ℝ (gradient φ) x‖ ^ 2 := by
    simpa using TauCeti.PDE.hsNormSq_le_finrank_mul_opNorm_sq (fderiv ℝ (gradient φ) x)
  have hle1 : (n : ℝ) * ‖fderiv ℝ (gradient φ) x‖ ^ 2 ≤
      ((n : ℝ) + 1) * ‖fderiv ℝ (gradient φ) x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖fderiv ℝ (gradient φ) x‖]
  have hle2 : ((n : ℝ) + 1) * ‖fderiv ℝ (gradient φ) x‖ ^ 2 ≤
      ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1) * ‖gradient φ x‖ ^ 2 + Cε) :=
    mul_le_mul_of_nonneg_left (hbd x) hn1.le
  have heq : ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1) * ‖gradient φ x‖ ^ 2 + Cε) =
      ε * ‖gradient φ x‖ ^ 2 + ((n : ℝ) + 1) * Cε := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hn1.ne']
  exact (hhs.trans hle1).trans (hle2.trans_eq heq)

/-- **Proposition 1** (`main.tex` lines 109--113, citing `[CDHMM, Theorem 1]`):
1. In any dimension $n \ge 2$, the standard Gaussian measure $\gamma$ on $\mathbb{R}^n$ satisfies
   $C_{PK}(\gamma) = 1$.
2. If a centered probability measure $d\mu = e^{-\phi}\,dx$ of class $C^2$ on $\mathbb{R}^n$
   satisfies $\forall \varepsilon > 0,\,\exists C_\varepsilon > 0 :
   \|\nabla^2 \phi(x)\|_{\mathrm{HS}}^2 \le \varepsilon \|\nabla \phi(x)\|^2 + C_\varepsilon$,
   then $C_P(\mu) < \infty \Rightarrow C_{PK}(\mu) < \infty$. -/
theorem proposition_one {n : ℕ} (hn : 2 ≤ n) :
    poincareKornConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) = 1 ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 φ →
        (∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
          ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε) →
        ∀ {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ],
          IsCenteredMeasure μ →
          μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) →
          μ.poincareConstant < ⊤ → poincareKornConstant μ < ⊤ :=
  ⟨poincareKornConstant_stdGaussian_euclideanSpace hn,
    fun {_} hφ hφ_hess {_} _ hμc hμ hCP ↦
      poincareKornConstant_lt_top_of_poincareConstant_lt_top hφ hφ_hess hμc hμ hCP⟩

end Papers.arxiv_2405_01441
