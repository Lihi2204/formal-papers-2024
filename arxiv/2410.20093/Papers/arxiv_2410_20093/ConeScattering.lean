module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20093.Defs
public import Papers.arxiv_2410_20093.HilbertFourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Estimates, Smoothness, and Hilbert Symmetry of Cone Scattering Data

Theory under standard Lean axioms for Section 2 of Maxim N. Demchenko, *Existence of a solution
to the scattering problem for the ultrahyperbolic equation*, `arXiv:2410.20093v1` (second half:
rapid-decay estimate on `coneScatteringSpectrum A`, joint `C^∞` smoothness of
`twoSphereParamExt (coneScatteringAmplitude A)`, Hausdorff--Young `L^q` integrability, and
antipodal Hilbert-transform symmetry).

## Main declarations

* `Papers.«arxiv-2410.20093».norm_coneScatteringSpectrum_le`,
  `contDiffOn_twoSphereParamExt_coneScatteringAmplitude`, `memLp_coneScatteringAmplitude`,
  `coneScatteringSpectrum_neg_eq`, `coneScatteringAmplitude_neg_eq`

## Source correspondence

Section 2 (scattering-data decay, smoothness, integrability, and Hilbert symmetry)
of `main.tex` (`arXiv:2410.20093v1`).
-/

public section

open Asymptotics Filter InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set Topology
open scoped FourierTransform NNReal Real RealInnerProductSpace SchwartzMap

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "ℝ≥0∞" => ENNReal
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private lemma norm_sphere_val_one {m : ℕ} (ζ : 𝕊[m]) : ‖(ζ : 𝔼[m])‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ζ.2

private lemma ae_ne_zero_volume : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
  rw [ae_iff]; simp

private lemma integrableOn_rpow_mul_one_add_rpow_Ioi {a : ℝ} {ℓ : ℕ}
    (ha : -1 < a) (hℓ : a + 1 < (ℓ : ℝ)) :
    IntegrableOn (fun r : ℝ ↦ r ^ a * (1 + r) ^ (-(ℓ : ℝ))) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ a * (1 + r) ^ (-(ℓ : ℝ))) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    refine ((Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).mul ?_).continuousWithinAt
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp_of_eq
      (continuousAt_const.add continuousAt_id) rfl
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  refine ⟨?_, ?_⟩
  · refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha).mono'
      ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, _⟩
    have h1 : (1 + r) ^ (-(ℓ : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
        (by linarith [Nat.cast_nonneg (α := ℝ) ℓ] : -(ℓ : ℝ) ≤ 0)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) h1
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : a - (ℓ : ℝ) < -1) zero_lt_one).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have h1 : (1 + r) ^ (-(ℓ : ℝ)) ≤ r ^ (-(ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (by linarith) _)), sub_eq_add_neg, Real.rpow_add hr0]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)

/-! ### Section 2: Estimates and Hilbert Symmetry of `coneScatteringAmplitude A` -/

/-- Uniform bound `‖f̌(θ, ω, r)‖ ≤ C |r|^{-1 + ε} (1 + |r|)^{-ℓ}` on `r ≠ 0` under
`(\ref{U-cond-pointwise})`. -/
theorem norm_coneScatteringSpectrum_le {d n : ℕ} {ε : ℝ} {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    (ℓ : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (r : ℝ), r ≠ 0 →
      ‖coneScatteringSpectrum A θ ω r‖ ≤ C' * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := by
  obtain ⟨C, hC⟩ := hA_bound ℓ
  let c₀ : ℝ := (2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1)
  refine ⟨c₀ * max C 0, mul_nonneg (by positivity) (le_max_right C 0), fun θ ω r hr ↦ ?_⟩
  have hpi_norm : ‖(((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)‖ = c₀ :=
    Complex.norm_of_nonneg (by positivity)
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · rw [coneScatteringSpectrum_of_neg A θ ω hrneg]
    have hexp_norm : ‖Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))‖ =
        1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hrpos' : 0 < -r := neg_pos.mpr hrneg
    have hA_le := (hC (-θ) (-ω) (-r) hrpos').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hrpos'.le _))
      (Real.rpow_nonneg (by linarith) _))
    rw [norm_mul, norm_mul, norm_mul, hpi_norm, hexp_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hrpos'.le _), abs_of_neg hrneg]
    calc c₀ * (-r) ^ (-((d + n : ℝ) / 2) + 1) * ‖A (-θ) (-ω) (-r)‖
        ≤ c₀ * (-r) ^ (-((d + n : ℝ) / 2) + 1) *
            (max C 0 * (-r) ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + -r) ^ (-(ℓ : ℝ))) := by gcongr
      _ = (c₀ * max C 0) *
            ((-r) ^ (-((d + n : ℝ) / 2) + 1) * (-r) ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε)) *
            (1 + -r) ^ (-(ℓ : ℝ)) := by ring
      _ = (c₀ * max C 0) * (-r) ^ (-1 + ε) * (1 + -r) ^ (-(ℓ : ℝ)) := by
          rw [← Real.rpow_add hrpos']; congr 3; push_cast; ring
  · rw [coneScatteringSpectrum_of_pos A θ ω hrpos]
    have hexp_norm : ‖Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))‖ =
        1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hA_le := (hC θ ω r hrpos).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hrpos.le _))
      (Real.rpow_nonneg (by linarith) _))
    rw [norm_mul, norm_mul, norm_mul, hpi_norm, hexp_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hrpos.le _), abs_of_pos hrpos]
    calc c₀ * r ^ (-((d + n : ℝ) / 2) + 1) * ‖A θ ω r‖
        ≤ c₀ * r ^ (-((d + n : ℝ) / 2) + 1) *
            (max C 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) := by gcongr
      _ = (c₀ * max C 0) *
            (r ^ (-((d + n : ℝ) / 2) + 1) * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε)) *
            (1 + r) ^ (-(ℓ : ℝ)) := by ring
      _ = (c₀ * max C 0) * r ^ (-1 + ε) * (1 + r) ^ (-(ℓ : ℝ)) := by
          rw [← Real.rpow_add hrpos]; congr 3; push_cast; ring

private lemma norm_iteratedFDeriv_comp_clm_right_of_contDiffAt {G E : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : G →L[ℝ] E) {f : E → ℂ} {x : G} {m : ℕ} (hf : ContDiffAt ℝ m f (P x)) :
    ‖iteratedFDeriv ℝ m (f ∘ P) x‖ ≤ ‖iteratedFDeriv ℝ m f (P x)‖ * ‖P‖ ^ m := by
  have heq : ∀ (k : ℕ) (z : G), ContDiffAt ℝ k f (P z) →
      ∀ (vs : Fin k → G), iteratedFDeriv ℝ k (f ∘ P) z vs =
        iteratedFDeriv ℝ k f (P z) (fun i ↦ P (vs i)) := by
    intro k; induction k with
    | zero => intro z _ vs; simp
    | succ k ih =>
      intro z hfz vs
      have hfz' : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ k f (P y) :=
        (P.continuous.continuousAt.eventually (hfz.eventually (by simp))).mono fun y hy ↦
          hy.of_le (by exact_mod_cast Nat.le_succ k)
      have hev : (fun y ↦ iteratedFDeriv ℝ k (f ∘ P) y (Fin.tail vs)) =ᶠ[𝓝 z]
          fun y ↦ iteratedFDeriv ℝ k f (P y) (fun i ↦ P (Fin.tail vs i)) :=
        hfz'.mono fun y hy ↦ ih y hy (Fin.tail vs)
      have hdiff_f : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (P z) :=
        hfz.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hdiff_lhs : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f ∘ P)) z :=
        (hfz.comp z P.contDiff.contDiffAt).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self k)
      let evCLM : (E [×k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ (fun i ↦ P (Fin.tail vs i))
      let ev0 : (E [×k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ (Fin.tail fun i ↦ P (vs i))
      have hd_rhs : HasFDerivAt (fun y ↦ evCLM (iteratedFDeriv ℝ k f (P y)))
          (evCLM.comp ((fderiv ℝ (iteratedFDeriv ℝ k f) (P z)).comp P)) z :=
        evCLM.hasFDerivAt.comp z (hdiff_f.hasFDerivAt.comp z P.hasFDerivAt)
      have hd0 : HasFDerivAt (fun y ↦ ev0 (iteratedFDeriv ℝ k f y))
          (ev0.comp (fderiv ℝ (iteratedFDeriv ℝ k f) (P z))) (P z) :=
        ev0.hasFDerivAt.comp (P z) hdiff_f.hasFDerivAt
      rw [hdiff_lhs.iteratedFDeriv_succ_apply_left', hdiff_f.iteratedFDeriv_succ_apply_left',
        hev.fderiv_eq]
      change (fderiv ℝ (fun y ↦ evCLM (iteratedFDeriv ℝ k f (P y))) z) (vs 0) =
        (fderiv ℝ (fun y ↦ ev0 (iteratedFDeriv ℝ k f y)) (P z)) (P (vs 0))
      rw [hd_rhs.fderiv, hd0.fderiv]
      simp [evCLM, ev0, Fin.tail]
      rfl
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) m)) fun vs ↦ ?_
  rw [heq m x hf vs]
  calc ‖iteratedFDeriv ℝ m f (P x) (fun i ↦ P (vs i))‖
      ≤ ‖iteratedFDeriv ℝ m f (P x)‖ * ∏ i : Fin m, ‖P (vs i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ m f (P x)‖ * ∏ i : Fin m, ‖P‖ * ‖vs i‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        gcongr with i; exact P.le_opNorm (vs i)
    _ = ‖iteratedFDeriv ℝ m f (P x)‖ * ‖P‖ ^ m * ∏ i : Fin m, ‖vs i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma iteratedFDeriv_exp_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (k : ℕ) (z : E) (vs : Fin k → E) :
    iteratedFDeriv ℝ k (fun w ↦ Complex.exp (L w)) z vs =
      Complex.exp (L z) * ∏ i : Fin k, L (vs i) := by
  have hg_deriv : ∀ w : E,
      HasFDerivAt (fun u ↦ Complex.exp (L u)) (Complex.exp (L w) • L) w := fun w ↦ by
    have he := ((Complex.hasDerivAt_exp (L w)).hasFDerivAt.restrictScalars ℝ).comp w L.hasFDerivAt
    refine he.congr_fderiv ?_
    ext u; simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun w ↦ Complex.exp (L w))) z :=
      (Complex.contDiff_exp.comp L.contDiff).differentiable_iteratedFDeriv
        (WithTop.natCast_lt_top k) z
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hcongr : (fun w ↦ iteratedFDeriv ℝ k (fun w' ↦ Complex.exp (L w')) w (Fin.tail vs)) =
        fun w ↦ Complex.exp (L w) * ∏ i : Fin k, L (Fin.tail vs i) :=
      funext fun w ↦ ih w (Fin.tail vs)
    rw [hcongr]
    have hd : HasFDerivAt
        (fun w ↦ Complex.exp (L w) * ∏ i : Fin k, L (Fin.tail vs i))
        ((∏ i : Fin k, L (Fin.tail vs i)) • (Complex.exp (L z) • L)) z :=
      ((hg_deriv z).mul_const _).congr_fderiv (by ext u; simp [mul_comm])
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]
    ring

private noncomputable def coneScatteringKernelPos (d n : ℕ) (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (xyp : (𝔼[d] × 𝔼[n]) × ℝ) (r : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
    ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (r : ℂ) * (xyp.2 : ℂ)) *
    twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) xyp.1

private noncomputable def coneScatteringKernelNeg (d n : ℕ) (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (xyp : (𝔼[d] × 𝔼[n]) × ℝ) (r : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
    ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (r : ℂ) * (xyp.2 : ℂ)) *
    twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) (-xyp.1.1, -xyp.1.2)

private lemma contDiffOn_coneScatteringKernels {d n : ℕ} {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    {W : Set ((𝔼[d] × 𝔼[n]) × ℝ)}
    (hW_sub : W ⊆ (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ)
    {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ ∞ (fun z ↦ coneScatteringKernelPos d n A z r) W ∧
      ContDiffOn ℝ ∞ (fun z ↦ coneScatteringKernelNeg d n A z r) W := by
  have hcd1 : ContDiffOn ℝ ∞ (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
      twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) z.1) W :=
    (hA_smooth r hr).comp contDiff_fst.contDiffOn fun z hz ↦ (hW_sub hz).1
  have hcd2 : ContDiffOn ℝ ∞ (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
      twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) (-z.1.1, -z.1.2)) W :=
    (hA_smooth r hr).comp (contDiff_fst.fst.neg.prodMk contDiff_fst.snd.neg).contDiffOn
      fun z hz ↦ ⟨neg_ne_zero.mpr (hW_sub hz).1.1, neg_ne_zero.mpr (hW_sub hz).1.2⟩
  have he1 : ContDiff ℝ ∞ (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
      Complex.exp (-Complex.I * (r : ℂ) * (z.2 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have he2 : ContDiff ℝ ∞ (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
      Complex.exp (Complex.I * (r : ℂ) * (z.2 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  exact ⟨(contDiffOn_const.mul he1.contDiffOn).mul hcd1,
    (contDiffOn_const.mul he2.contDiffOn).mul hcd2⟩

private lemma norm_iteratedFDeriv_coneScatteringKernel_le {d n : ℕ}
    {ε : ℝ} {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    (hA_bound : ∀ ℓ : ℕ, ∀ α : (Fin d → ℕ) × (Fin n → ℕ), ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' r) ζ σ‖ ≤
        C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    {W : Set ((𝔼[d] × 𝔼[n]) × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hW_r₀ : ∀ xyp ∈ W, r₀ ≤ ‖xyp.1.1‖ ∧ r₀ ≤ ‖xyp.1.2‖)
    (k j : ℕ) (hj : j ≤ k) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ (xyp : (𝔼[d] × 𝔼[n]) × ℝ), xyp ∈ W → ∀ r : Set.Ioi (0 : ℝ),
        ‖iteratedFDeriv ℝ j (fun z ↦
          coneScatteringKernelPos d n A z r.1 + coneScatteringKernelNeg d n A z r.1) xyp‖ ≤
          C_j * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - ((k + 2 : ℕ) : ℝ))) := by
  let c₀ : ℂ := (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)
  let c_pos : ℂ := c₀ * Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  let c_neg : ℂ := c₀ * Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))
  let M_ℓ : ℕ := k + 2
  have hB_tot_ex : ∃ B_tot : ℝ, 0 ≤ B_tot ∧
      ∀ (r : Set.Ioi (0 : ℝ)) (α : (Fin d → ℕ) × (Fin n → ℕ)), multiIndexOrder α ≤ k →
        ∀ (θ : 𝕊[d]) (ω : 𝕊[n]),
          ‖twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ r.1) θ ω‖ ≤
            B_tot * r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r.1) ^ (-(M_ℓ : ℝ)) := by
    choose C_fn hC_fn using fun α : (Fin d → ℕ) × (Fin n → ℕ) ↦ hA_bound M_ℓ α
    let S := (Finset.range (k + 1)).biUnion (prodMultiIndices d n)
    refine ⟨∑ α ∈ S, max (C_fn α) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
      fun ⟨r, hr⟩ α hα θ ω ↦ ?_⟩
    have hαS : α ∈ S := Finset.mem_biUnion.mpr
      ⟨multiIndexOrder α, Finset.mem_range.mpr (Nat.lt_succ_of_le hα), mem_prodMultiIndices.mpr rfl⟩
    have hr0 : 0 < r := hr
    calc ‖twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ r) θ ω‖
        ≤ C_fn α * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M_ℓ : ℝ)) :=
          hC_fn α θ ω r hr
      _ ≤ max (C_fn α) 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M_ℓ : ℝ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ (∑ α ∈ S, max (C_fn α) 0) * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) *
            (1 + r) ^ (-(M_ℓ : ℝ)) := by
          gcongr; exact Finset.single_le_sum (fun β _ ↦ le_max_right (C_fn β) 0) hαS
  obtain ⟨B_tot, hB_tot_nn, hB_tot⟩ := hB_tot_ex
  let c₀_norm : ℝ := (2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1)
  have hc₀_nn : 0 ≤ c₀_norm := Real.rpow_nonneg (by positivity) _
  let D_k : ℝ := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * (twoSphereHomogBoundConst d n (j - i) r₀ * B_tot)
  let C_j : ℝ := 2 * (c₀_norm * D_k)
  have hD_nn : 0 ≤ D_k := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (twoSphereHomogBoundConst_nonneg d n (j - i) hr₀_pos.le) hB_tot_nn)
  refine ⟨C_j, by positivity, fun xyp hxyp r ↦ ?_⟩
  have hxyp_r0 := hW_r₀ xyp hxyp
  let g_r := fun ζ σ ↦ A ζ σ r.1
  have hce_norm_le : ∀ (s_sign : ℝ) (i : ℕ), |s_sign| = 1 →
      ‖iteratedFDeriv ℝ i (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
        Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ))) xyp‖ ≤
        r.1 ^ i := by
    intro s_sign i hs_abs
    let L_s : ((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] ℂ :=
      ((s_sign : ℂ) * Complex.I * (r.1 : ℂ)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (𝔼[d] × 𝔼[n]) ℝ))
    have hL_eq : (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
        Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ))) =
        fun z ↦ Complex.exp (L_s z) := by
      funext z; dsimp only [L_s]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul]
    have hLs_norm : ‖L_s‖ ≤ r.1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ r.2.le fun ⟨_, t⟩ ↦ ?_
      dsimp only [L_s]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg r.2.le,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) r.2.le
    have hexp_norm : ‖Complex.exp (L_s xyp)‖ = 1 := by
      dsimp only [L_s]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul]
      rw [show ((s_sign : ℂ) * Complex.I * (r.1 : ℂ)) * (xyp.2 : ℂ) =
          ((s_sign * r.1 * xyp.2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hL_eq]
    refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg r.2.le i) fun vs ↦ ?_
    rw [iteratedFDeriv_exp_clm_apply L_s i xyp vs, norm_mul, hexp_norm, one_mul, norm_prod]
    calc (∏ t_idx : Fin i, ‖L_s (vs t_idx)‖)
        ≤ ∏ t_idx : Fin i, r.1 * ‖vs t_idx‖ := by
          gcongr with t_idx
          exact (L_s.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLs_norm (norm_nonneg _))
      _ = r.1 ^ i * ∏ t_idx : Fin i, ‖vs t_idx‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_term_bd : ∀ (c_ph : ℂ) (s_sign : ℝ) (neg_sign : ℝ),
      ‖c_ph‖ = c₀_norm → |s_sign| = 1 → (neg_sign = 1 ∨ neg_sign = -1) →
      ‖iteratedFDeriv ℝ j (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
          c_ph * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
            twoSphereHomogExt g_r (neg_sign • z.1.1, neg_sign • z.1.2)) xyp‖ ≤
        (c₀_norm * D_k) * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
    intro c_ph s_sign neg_sign hc_norm hs_abs hns
    let c_fac : ℂ := c_ph * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)
    let e_r : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦
      Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ))
    let H_r : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦
      twoSphereHomogExt g_r (neg_sign • z.1.1, neg_sign • z.1.2)
    have hK_eq : (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
        c_ph * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
          twoSphereHomogExt g_r (neg_sign • z.1.1, neg_sign • z.1.2)) =
        fun z ↦ c_fac * (e_r z * H_r z) := by
      funext z; dsimp only [c_fac, e_r, H_r]; ring
    have he_cd : ContDiffOn ℝ ∞ e_r W :=
      (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn
    have hH_cd : ContDiffOn ℝ ∞ H_r W := by
      have hns_ne : neg_sign ≠ 0 := by rcases hns with rfl | rfl <;> norm_num
      have hmap : ContDiff ℝ ∞ (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
          (neg_sign • z.1.1, neg_sign • z.1.2)) :=
        ((contDiff_const (c := neg_sign)).smul contDiff_fst.fst).prodMk
          ((contDiff_const (c := neg_sign)).smul contDiff_fst.snd)
      exact (hA_smooth r.1 r.2).comp hmap.contDiffOn fun z hz ↦
        ⟨smul_ne_zero hns_ne (hW_sub hz).1.1, smul_ne_zero hns_ne (hW_sub hz).1.2⟩
    have hprod_cd : ContDiffOn ℝ ∞ (fun z ↦ e_r z * H_r z) W := he_cd.mul hH_cd
    have hsmul_fn : (fun z ↦ c_fac * (e_r z * H_r z)) =
        c_fac • (fun z ↦ e_r z * H_r z) := funext fun z ↦ smul_eq_mul c_fac _
    rw [hK_eq, ← iteratedFDerivWithin_of_isOpen j hW_open hxyp, hsmul_fn,
      iteratedFDerivWithin_const_smul_apply
        ((hprod_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp)
        (hW_open.uniqueDiffOn) hxyp, norm_smul c_fac _]
    have hcf_norm : ‖c_fac‖ = c₀_norm * r.1 ^ (-((d + n : ℝ) / 2) + 1) := by
      dsimp only [c_fac]; rw [norm_mul, hc_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg r.2.le _)]
    have hmul_le := norm_iteratedFDerivWithin_mul_le he_cd hH_cd hW_open.uniqueDiffOn hxyp
      (n := j) (by simp)
    have hH_deriv_le : ∀ m' : ℕ, m' ≤ j →
        ‖iteratedFDerivWithin ℝ m' H_r W xyp‖ ≤
          twoSphereHomogBoundConst d n m' r₀ *
            (B_tot * r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r.1) ^ (-(M_ℓ : ℝ))) := by
      intro m' hm'
      rw [iteratedFDerivWithin_of_isOpen m' hW_open hxyp]
      let P : ((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] (𝔼[d] × 𝔼[n]) :=
        (neg_sign • ContinuousLinearMap.id ℝ (𝔼[d] × 𝔼[n])).comp
          (ContinuousLinearMap.fst ℝ (𝔼[d] × 𝔼[n]) ℝ)
      have hP_norm : ‖P‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨⟨u, v⟩, t⟩ ↦ ?_
        dsimp only [P]
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
        rw [norm_smul, Real.norm_eq_abs,
          show |neg_sign| = 1 by rcases hns with rfl | rfl <;> simp, one_mul, one_mul]
        exact le_max_left ‖(u, v)‖ ‖t‖
      have hH_comp : H_r = (twoSphereHomogExt g_r) ∘ P := by
        funext z; dsimp only [H_r, P]
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
        rfl
      rw [hH_comp]
      have h2sp_at : ContDiffAt ℝ m' (twoSphereHomogExt g_r) (P xyp) := by
        have hmemP : P xyp ∈ (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) := by
          have hns_ne : neg_sign ≠ 0 := by rcases hns with rfl | rfl <;> norm_num
          dsimp only [P]
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
          exact ⟨smul_ne_zero hns_ne (hW_sub hxyp).1.1, smul_ne_zero hns_ne (hW_sub hxyp).1.2⟩
        exact ((hA_smooth r.1 r.2).contDiffAt
          ((isOpen_compl_singleton.prod isOpen_compl_singleton).mem_nhds hmemP)).of_le
          (mod_cast le_top)
      have h_clm := norm_iteratedFDeriv_comp_clm_right_of_contDiffAt P h2sp_at
      have hnormP_x : r₀ ≤ ‖(P xyp).1‖ ∧ r₀ ≤ ‖(P xyp).2‖ := by
        change r₀ ≤ ‖neg_sign • xyp.1.1‖ ∧ r₀ ≤ ‖neg_sign • xyp.1.2‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          show |neg_sign| = 1 by rcases hns with rfl | rfl <;> simp, one_mul, one_mul]
        exact hxyp_r0
      have h2sp_bd := norm_iteratedFDeriv_twoSphereHomogExt_le (hA_smooth r.1 r.2)
        (fun α hα θ ω ↦ hB_tot r α hα θ ω) hr₀_pos hnormP_x.1 hnormP_x.2 (hm'.trans hj)
      have hr0 : 0 < r.1 := r.2
      calc ‖iteratedFDeriv ℝ m' (twoSphereHomogExt g_r ∘ P) xyp‖
          ≤ ‖iteratedFDeriv ℝ m' (twoSphereHomogExt g_r) (P xyp)‖ * ‖P‖ ^ m' := h_clm
        _ ≤ (twoSphereHomogBoundConst d n m' r₀ *
              (B_tot * r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r.1) ^ (-(M_ℓ : ℝ)))) *
              1 ^ m' := by
            gcongr
            exact mul_nonneg (twoSphereHomogBoundConst_nonneg d n m' hr₀_pos.le)
              (mul_nonneg (mul_nonneg hB_tot_nn (Real.rpow_nonneg hr0.le _))
                (Real.rpow_nonneg (by linarith) _))
        _ = twoSphereHomogBoundConst d n m' r₀ *
              (B_tot * r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r.1) ^ (-(M_ℓ : ℝ))) := by
            rw [one_pow, mul_one]
    have he_le : ∀ i ∈ Finset.range (j + 1),
        ‖iteratedFDerivWithin ℝ i e_r W xyp‖ ≤ (1 + r.1) ^ j := fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hW_open hxyp]
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hr0 : 0 < r.1 := r.2
      calc ‖iteratedFDeriv ℝ i e_r xyp‖
          ≤ r.1 ^ i := hce_norm_le s_sign i hs_abs
        _ ≤ (1 + r.1) ^ i := pow_le_pow_left₀ hr0.le (by linarith) i
        _ ≤ (1 + r.1) ^ j := pow_le_pow_right₀ (by linarith) hi_le
    have hsum_le : ‖iteratedFDerivWithin ℝ j (fun z ↦ e_r z * H_r z) W xyp‖ ≤
        D_k * (r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
      have hr0 : 0 < r.1 := r.2
      calc ‖iteratedFDerivWithin ℝ j (fun z ↦ e_r z * H_r z) W xyp‖
          ≤ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i e_r W xyp‖ *
                ‖iteratedFDerivWithin ℝ (j - i) H_r W xyp‖ := hmul_le
        _ ≤ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (1 + r.1) ^ j *
                (twoSphereHomogBoundConst d n (j - i) r₀ *
                  (B_tot * r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) *
                    (1 + r.1) ^ (-(M_ℓ : ℝ)))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hle1 := he_le i hi
            have hle2 := hH_deriv_le (j - i) (Nat.sub_le j i)
            gcongr
        _ = D_k * (r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) *
              ((1 + r.1) ^ (j : ℝ) * (1 + r.1) ^ (-(M_ℓ : ℝ)))) := by
            rw [Real.rpow_natCast]; dsimp only [D_k]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = D_k * (r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) *
              (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
            rw [← Real.rpow_add (by linarith), ← sub_eq_add_neg]
    calc ‖c_fac‖ * ‖iteratedFDerivWithin ℝ j (fun z ↦ e_r z * H_r z) W xyp‖
        ≤ (c₀_norm * r.1 ^ (-((d + n : ℝ) / 2) + 1)) *
            (D_k * (r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) *
              (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ)))) := by
          rw [hcf_norm]
          exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hc₀_nn (Real.rpow_nonneg r.2.le _))
      _ = (c₀_norm * D_k) *
            ((r.1 ^ (-((d + n : ℝ) / 2) + 1) * r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε)) *
              (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by ring
      _ = (c₀_norm * D_k) * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
          rw [← Real.rpow_add r.2]; congr 3; push_cast; ring
  have hcpos_norm : ‖c_pos‖ = c₀_norm := by
    dsimp only [c_pos, c₀, c₀_norm]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcneg_norm : ‖c_neg‖ = c₀_norm := by
    dsimp only [c_neg, c₀, c₀_norm]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hKpos_bd : ‖iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelPos d n A z r.1) xyp‖ ≤
      (c₀_norm * D_k) * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
    have h_eq' : (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦ coneScatteringKernelPos d n A z r.1) = fun z ↦
        c_pos * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          Complex.exp ((-1 : ℝ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
          twoSphereHomogExt g_r ((1 : ℝ) • z.1.1, (1 : ℝ) • z.1.2) := by
      funext z; dsimp only [coneScatteringKernelPos, g_r, c_pos, c₀]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_smul]
    rw [h_eq']
    exact h_term_bd c_pos (-1) 1 hcpos_norm (by simp) (Or.inl rfl)
  have hKneg_bd : ‖iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelNeg d n A z r.1) xyp‖ ≤
      (c₀_norm * D_k) * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
    have h_eq' : (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦ coneScatteringKernelNeg d n A z r.1) = fun z ↦
        c_neg * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          Complex.exp ((1 : ℝ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
          twoSphereHomogExt g_r ((-1 : ℝ) • z.1.1, (-1 : ℝ) • z.1.2) := by
      funext z; dsimp only [coneScatteringKernelNeg, g_r, c_neg, c₀]
      simp only [Complex.ofReal_one, one_mul, neg_one_smul]
    rw [h_eq']
    exact h_term_bd c_neg 1 (-1) hcneg_norm (by simp) (Or.inr rfl)
  obtain ⟨hKpos_cd, hKneg_cd⟩ := contDiffOn_coneScatteringKernels hA_smooth hW_sub r.2
  have hadd_f :
      (fun z ↦ coneScatteringKernelPos d n A z r.1 + coneScatteringKernelNeg d n A z r.1) =
      (fun z ↦ coneScatteringKernelPos d n A z r.1) +
        (fun z ↦ coneScatteringKernelNeg d n A z r.1) := rfl
  rw [hadd_f, ← iteratedFDerivWithin_of_isOpen j hW_open hxyp,
    iteratedFDerivWithin_add_apply ((hKpos_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp)
      ((hKneg_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp) hW_open.uniqueDiffOn hxyp,
    iteratedFDerivWithin_of_isOpen j hW_open hxyp,
    iteratedFDerivWithin_of_isOpen j hW_open hxyp]
  calc ‖iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelPos d n A z r.1) xyp +
          iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelNeg d n A z r.1) xyp‖
      ≤ ‖iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelPos d n A z r.1) xyp‖ +
          ‖iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelNeg d n A z r.1) xyp‖ :=
        norm_add_le _ _
    _ ≤ (c₀_norm * D_k) * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) +
          (c₀_norm * D_k) * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) :=
        add_le_add hKpos_bd hKneg_bd
    _ = C_j * (r.1 ^ (-1 + ε) * (1 + r.1) ^ ((j : ℝ) - (M_ℓ : ℝ))) := by
        dsimp only [C_j]; ring

private lemma twoSphereHomogExt_sub {d n : ℕ} (f g : 𝕊[d] → 𝕊[n] → ℂ) :
    twoSphereHomogExt (fun θ ω ↦ f θ ω - g θ ω) =
      twoSphereHomogExt f - twoSphereHomogExt g := by
  funext ⟨x, y⟩
  by_cases hx : x = 0
  · simp [twoSphereHomogExt_def, hx]
  · by_cases hy : y = 0
    · simp [twoSphereHomogExt_def, hy]
    · rw [Pi.sub_apply, twoSphereHomogExt_of_ne_zero _ hx hy,
        twoSphereHomogExt_of_ne_zero _ hx hy, twoSphereHomogExt_of_ne_zero _ hx hy]

private lemma eventually_norm_twoSpherePartialDeriv_sub_le {d n : ℕ}
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    (hA_joint_deriv : ∀ α : (Fin d → ℕ) × (Fin n → ℕ),
      ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ p.2) p.1.1 p.1.2)
        (Set.univ ×ˢ Set.Ioi 0))
    (j : ℕ) (r_pt : Set.Ioi (0 : ℝ)) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ r in 𝓝 r_pt,
      ∀ α : (Fin d → ℕ) × (Fin n → ℕ), multiIndexOrder α ≤ j →
        ∀ (θ : 𝕊[d]) (ω : 𝕊[n]),
          ‖twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ r.1 - A ζ σ r_pt.1) θ ω‖ ≤ ε' := by
  let g_diff : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → 𝕊[d] → 𝕊[n] → ℂ := fun r₁ r₀ θ ω ↦
    A θ ω r₁.1 - A θ ω r₀.1
  have htwo_sub : ∀ (r₁ r₀ : Set.Ioi (0 : ℝ)),
      twoSphereHomogExt (g_diff r₁ r₀) =
        twoSphereHomogExt (fun ζ σ ↦ A ζ σ r₁.1) - twoSphereHomogExt (fun ζ σ ↦ A ζ σ r₀.1) :=
    fun r₁ r₀ ↦ twoSphereHomogExt_sub _ _
  let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
  have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
  have hpd_sub : ∀ (r₁ r₀ : Set.Ioi (0 : ℝ)) (α : (Fin d → ℕ) × (Fin n → ℕ))
      (θ : 𝕊[d]) (ω : 𝕊[n]),
      twoSpherePartialDeriv α (g_diff r₁ r₀) θ ω =
        twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ r₁.1) θ ω -
          twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ r₀.1) θ ω := by
    intro r₁ r₀ α θ ω
    rw [twoSpherePartialDeriv_def, twoSpherePartialDeriv_def, twoSpherePartialDeriv_def,
      htwo_sub]
    have h_fold_sub : ∀ (vs : List (𝔼[d] × 𝔼[n])) {F₁ F₂ : (𝔼[d] × 𝔼[n]) → ℂ}
        {S₀ : Set (𝔼[d] × 𝔼[n])}, IsOpen S₀ →
        ContDiffOn ℝ ∞ F₁ S₀ → ContDiffOn ℝ ∞ F₂ S₀ → ∀ z ∈ S₀,
        (vs.foldr (fun v H w ↦ lineDeriv ℝ H w v) (F₁ - F₂) z =
          vs.foldr (fun v H w ↦ lineDeriv ℝ H w v) F₁ z -
            vs.foldr (fun v H w ↦ lineDeriv ℝ H w v) F₂ z) ∧
        ContDiffOn ℝ ∞ (vs.foldr (fun v H w ↦ lineDeriv ℝ H w v) F₁) S₀ ∧
        ContDiffOn ℝ ∞ (vs.foldr (fun v H w ↦ lineDeriv ℝ H w v) F₂) S₀ := by
      intro vs; induction vs with
      | nil => intro F₁ F₂ _ _ h1 h2 z _; exact ⟨rfl, h1, h2⟩
      | cons v vs ih =>
        intro F₁ F₂ S₀ hS h1 h2 z hz
        obtain ⟨_, ha1, ha2⟩ := ih hS h1 h2 z hz
        have hev := Filter.eventuallyEq_of_mem (hS.mem_nhds hz) fun w hw ↦ (ih hS h1 h2 w hw).1
        have hd1 := (ha1.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hz)
        have hd2 := (ha2.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hz)
        have hd_sub : DifferentiableAt ℝ
            (fun w ↦ vs.foldr (fun v' H w' ↦ lineDeriv ℝ H w' v') F₁ w -
              vs.foldr (fun v' H w' ↦ lineDeriv ℝ H w' v') F₂ w) z := hd1.sub hd2
        have ha1' : ContDiffOn ℝ ∞
            (fun w ↦ lineDeriv ℝ (vs.foldr (fun v' H w' ↦ lineDeriv ℝ H w' v') F₁) w v) S₀ :=
          ((ha1.fderiv_of_isOpen hS le_rfl).clm_apply contDiffOn_const).congr fun w hw ↦
            ((ha1.differentiableOn (by simp)).differentiableAt
              (hS.mem_nhds hw)).lineDeriv_eq_fderiv
        have ha2' : ContDiffOn ℝ ∞
            (fun w ↦ lineDeriv ℝ (vs.foldr (fun v' H w' ↦ lineDeriv ℝ H w' v') F₂) w v) S₀ :=
          ((ha2.fderiv_of_isOpen hS le_rfl).clm_apply contDiffOn_const).congr fun w hw ↦
            ((ha2.differentiableOn (by simp)).differentiableAt
              (hS.mem_nhds hw)).lineDeriv_eq_fderiv
        dsimp only [List.foldr_cons]
        refine ⟨?_, ha1', ha2'⟩
        rw [hev.lineDeriv_eq, hd_sub.lineDeriv_eq_fderiv,
          hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv]
        change (fderiv ℝ
            (List.foldr (fun v' H w' ↦ lineDeriv ℝ H w' v') F₁ vs -
              List.foldr (fun v' H w' ↦ lineDeriv ℝ H w' v') F₂ vs) z) v = _
        rw [fderiv_sub hd1 hd2, sub_apply]
    have h_inner_sub : ∀ (l₁ : List (Fin d)) (l₂ : List (Fin n)) {F₁ F₂ : 𝔼[d] × 𝔼[n] → ℂ},
        ContDiffOn ℝ ∞ F₁ V → ContDiffOn ℝ ∞ F₂ V → ∀ z ∈ V,
        (l₁.foldr
          (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[α.1 i] G)
          (l₂.foldr
            (fun j G ↦ (fun H xy ↦ lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G)
            (F₁ - F₂)) z =
        l₁.foldr
          (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[α.1 i] G)
          (l₂.foldr
            (fun j G ↦ (fun H xy ↦ lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G)
            F₁) z -
        l₁.foldr
          (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[α.1 i] G)
          (l₂.foldr
            (fun j G ↦ (fun H xy ↦ lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G)
            F₂) z) := by
      intro l₁ l₂ F₁ F₂ h1 h2 z hz
      let ds : List (𝔼[d] × 𝔼[n]) :=
        (l₁.flatMap fun i ↦ List.replicate (α.1 i) (EuclideanSpace.single i 1, (0 : 𝔼[n]))) ++
        (l₂.flatMap fun j ↦ List.replicate (α.2 j) ((0 : 𝔼[d]), EuclideanSpace.single j 1))
      have hrep : ∀ (m' : ℕ) (v : 𝔼[d] × 𝔼[n]) (X : 𝔼[d] × 𝔼[n] → ℂ),
          (List.replicate m' v).foldr (fun u H w ↦ lineDeriv ℝ H w u) X =
            (fun H w ↦ lineDeriv ℝ H w v)^[m'] X := fun m' v X ↦ by
        induction m' with
        | zero => rfl
        | succ m' ih => simp [List.replicate_succ, Function.iterate_succ_apply', ih]
      have hflat : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
          (X : 𝔼[d] × 𝔼[n] → ℂ),
          (l.flatMap fun i ↦ List.replicate (m' i) (dir i)).foldr
              (fun u H w ↦ lineDeriv ℝ H w u) X =
            l.foldr (fun i G ↦ (fun H w ↦ lineDeriv ℝ H w (dir i))^[m' i] G) X := by
        intro ι l m' dir X
        induction l with
        | nil => rfl
        | cons i is ih =>
          rw [List.flatMap_cons, List.foldr_append, ih, List.foldr_cons, hrep]
      have hds_eq : ∀ X : 𝔼[d] × 𝔼[n] → ℂ,
          ds.foldr (fun u H w ↦ lineDeriv ℝ H w u) X =
            l₁.foldr (fun i G ↦ (fun H xy ↦
                lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[α.1 i] G)
              (l₂.foldr (fun j G ↦ (fun H xy ↦
                lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G) X) := fun X ↦ by
        dsimp only [ds]
        rw [List.foldr_append,
          hflat l₁ (fun i ↦ α.1 i) (fun i ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n]))),
          hflat l₂ (fun j ↦ α.2 j) (fun j ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1))]
      rw [← hds_eq, ← hds_eq, ← hds_eq]
      exact (h_fold_sub ds hV_open h1 h2 z hz).1
    have hθωV : ((θ : 𝔼[d]), (ω : 𝔼[n])) ∈ V := ⟨norm_ne_zero_iff.mp
      (by rw [norm_sphere_val_one]; exact one_ne_zero),
      norm_ne_zero_iff.mp (by rw [norm_sphere_val_one]; exact one_ne_zero)⟩
    rw [prodEuclidPartialDeriv_def, prodEuclidPartialDeriv_def, prodEuclidPartialDeriv_def]
    exact h_inner_sub (List.finRange d) (List.finRange n)
      (hA_smooth r₁.1 r₁.2) (hA_smooth r₀.1 r₀.2) ((θ : 𝔼[d]), (ω : 𝔼[n])) hθωV
  let S := (Finset.range (j + 1)).biUnion (prodMultiIndices d n)
  have h_for_α : ∀ α ∈ S, ∀ᶠ r in 𝓝 r_pt, ∀ (θ : 𝕊[d]) (ω : 𝕊[n]),
      ‖twoSpherePartialDeriv α (g_diff r r_pt) θ ω‖ ≤ ε' := by
    intro α _
    let Fα : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) → ℂ := fun q ↦
      twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ q.2.1) q.1.1 q.1.2
    have hFα_cont : Continuous Fα :=
      (continuousOn_iff_continuous_domRestrict.mp (hA_joint_deriv α)).comp
        (Continuous.subtype_mk
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun q ↦ ⟨mem_univ _, q.2.2⟩)
    have htube : ∀ θω : 𝕊[d] × 𝕊[n],
        ∃ u ∈ 𝓝 θω, ∃ v ∈ 𝓝 r_pt, ∀ p ∈ u, ∀ r ∈ v, ‖Fα (p, r) - Fα (p, r_pt)‖ < ε' := by
      intro θω
      have hc := hFα_cont.continuousAt (x := (θω, r_pt))
      obtain ⟨w, hw, hw_dist⟩ := Metric.continuousAt_iff.mp hc (ε' / 2) (half_pos hε')
      have hball : Metric.ball (θω, r_pt) w ∈ 𝓝 (θω, r_pt) := Metric.ball_mem_nhds _ hw
      rw [nhds_prod_eq] at hball
      obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hball
      refine ⟨u, hu, v, hv, fun p hp r hr ↦ ?_⟩
      have h1 := hw_dist (Metric.mem_ball.mp (huv (Set.mk_mem_prod hp hr)))
      have h2 := hw_dist (Metric.mem_ball.mp (huv (Set.mk_mem_prod hp (mem_of_mem_nhds hv))))
      rw [Complex.dist_eq] at h1 h2
      calc ‖Fα (p, r) - Fα (p, r_pt)‖
          ≤ ‖Fα (p, r) - Fα (θω, r_pt)‖ + ‖Fα (θω, r_pt) - Fα (p, r_pt)‖ :=
            norm_sub_le_norm_sub_add_norm_sub ..
        _ = ‖Fα (p, r) - Fα (θω, r_pt)‖ + ‖Fα (p, r_pt) - Fα (θω, r_pt)‖ := by
            rw [norm_sub_rev (Fα (θω, r_pt))]
        _ < ε' / 2 + ε' / 2 := add_lt_add h1 h2
        _ = ε' := add_halves _
    choose u_fn hu_mem v_fn hv_mem huv_bd using htube
    have huniv : (Set.univ : Set (𝕊[d] × 𝕊[n])) ⊆ ⋃ θω, interior (u_fn θω) := fun p _ ↦
      mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr (hu_mem p)⟩
    obtain ⟨T, hT⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (𝕊[d] × 𝕊[n]))).elim_finite_subcover
        (fun θω ↦ interior (u_fn θω)) (fun _ ↦ isOpen_interior) huniv
    have hv_inter : (⋂ θω ∈ T, v_fn θω) ∈ 𝓝 r_pt :=
      (Filter.biInter_finset_mem T).mpr fun θω _ ↦ hv_mem θω
    filter_upwards [hv_inter] with r hr θ ω
    simp only [mem_iInter] at hr
    obtain ⟨θω, hθωT, hmem_u⟩ := mem_iUnion₂.mp (hT (mem_univ (θ, ω)))
    rw [hpd_sub r r_pt α θ ω]
    exact (huv_bd θω (θ, ω) (interior_subset hmem_u) r (hr θω hθωT)).le
  have hall : (∀ᶠ r in 𝓝 r_pt, ∀ α ∈ S, ∀ (θ : 𝕊[d]) (ω : 𝕊[n]),
      ‖twoSpherePartialDeriv α (g_diff r r_pt) θ ω‖ ≤ ε') :=
    (Filter.eventually_all_finset S).mpr h_for_α
  refine hall.mono fun r hr α hα θ ω ↦ hr α
    (Finset.mem_biUnion.mpr ⟨multiIndexOrder α, Finset.mem_range.mpr (Nat.lt_succ_of_le hα),
      mem_prodMultiIndices.mpr rfl⟩) θ ω

private lemma norm_iteratedFDeriv_const_mul_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hW_open : IsOpen W) {xyp : E} (hxyp : xyp ∈ W)
    (j : ℕ) (a_c : ℂ) (f₁ f₂ : E → ℂ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁)
    (hf₁ : ContDiffOn ℝ ∞ f₁ W) (hf₂ : ContDiffOn ℝ ∞ f₂ W)
    (hb₁ : ∀ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i f₁ xyp‖ ≤ B₁)
    (hb₂ : ∀ m' ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m' f₂ xyp‖ ≤ B₂) :
    ‖iteratedFDeriv ℝ j (fun z ↦ a_c * (f₁ z * f₂ z)) xyp‖ ≤
      ‖a_c‖ * ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B₁ * B₂)) := by
  rw [← iteratedFDerivWithin_of_isOpen j hW_open hxyp]
  have h1 : (fun z ↦ a_c * (f₁ z * f₂ z)) = a_c • fun z ↦ f₁ z * f₂ z := by
    funext z; simp [smul_eq_mul]
  rw [h1, iteratedFDerivWithin_const_smul_apply
      (((hf₁.mul hf₂).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
      hW_open.uniqueDiffOn hxyp,
    norm_smul a_c _]
  have hm := norm_iteratedFDerivWithin_mul_le hf₁ hf₂ hW_open.uniqueDiffOn hxyp
    (n := j) (by simp)
  have hsum :
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f₁ W xyp‖ *
          ‖iteratedFDerivWithin ℝ (j - i) f₂ W xyp‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B₁ * B₂) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen i hW_open hxyp,
      iteratedFDerivWithin_of_isOpen (j - i) hW_open hxyp, mul_assoc]
    have hi' : j - i ∈ Finset.range (j + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le j i))
    have h1e := hb₁ i hi
    have h2H := hb₂ (j - i) hi'
    gcongr
  exact mul_le_mul_of_nonneg_left
    (hm.trans (hsum.trans_eq (Finset.sum_mul ..).symm)) (norm_nonneg _)

private lemma three_term_eps_bound {S E H A δ : ℝ} (hS : 0 < S) (hE : 0 < E) (hH : 0 < H)
    (hA : 0 < A) (hδ : 0 < δ) :
    let ε₁ := δ / (4 * (S * ((E * H) + A * H + A * E)))
    (S * (E * H) * ε₁ + S * (A * H) * ε₁) + S * (A * E) * ε₁ < δ := by
  intro ε₁; have hM : 0 < S * ((E * H) + A * H + A * E) := by positivity
  have h1 : (S * (E * H) * ε₁ + S * (A * H) * ε₁) + S * (A * E) * ε₁ =
      (S * ((E * H) + A * H + A * E)) * ε₁ := by ring
  rw [h1]; dsimp only [ε₁]; field_simp [hM.ne']; linarith

private lemma continuous_iteratedFDeriv_coneScatteringKernel {d n : ℕ}
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    (hA_joint_deriv : ∀ α : (Fin d → ℕ) × (Fin n → ℕ),
      ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ p.2) p.1.1 p.1.2)
        (Set.univ ×ˢ Set.Ioi 0))
    {W : Set ((𝔼[d] × 𝔼[n]) × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hW_r₀ : ∀ xyp ∈ W, r₀ ≤ ‖xyp.1.1‖ ∧ r₀ ≤ ‖xyp.1.2‖)
    {xyp : (𝔼[d] × 𝔼[n]) × ℝ} (hxyp : xyp ∈ W) (j : ℕ) :
    Continuous (fun r : Set.Ioi (0 : ℝ) ↦
      iteratedFDeriv ℝ j (fun z ↦
        coneScatteringKernelPos d n A z r.1 + coneScatteringKernelNeg d n A z r.1) xyp) := by
  let c₀ : ℂ := (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)
  let c_pos : ℂ := c₀ * Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  let c_neg : ℂ := c₀ * Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))
  have hxyp_r0 := hW_r₀ xyp hxyp
  let g_diff : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → 𝕊[d] → 𝕊[n] → ℂ := fun r₁ r₀ θ ω ↦
    A θ ω r₁.1 - A θ ω r₀.1
  have htwo_sub : ∀ (r₁ r₀ : Set.Ioi (0 : ℝ)),
      twoSphereHomogExt (g_diff r₁ r₀) =
        twoSphereHomogExt (fun ζ σ ↦ A ζ σ r₁.1) - twoSphereHomogExt (fun ζ σ ↦ A ζ σ r₀.1) :=
    fun r₁ r₀ ↦ twoSphereHomogExt_sub _ _
  have hcd_diff : ∀ (r₁ r₀ : Set.Ioi (0 : ℝ)),
      ContDiffOn ℝ ∞ (twoSphereHomogExt (g_diff r₁ r₀))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) :=
    fun r₁ r₀ ↦ (htwo_sub r₁ r₀) ▸ (hA_smooth r₁.1 r₁.2).sub (hA_smooth r₀.1 r₀.2)
  let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
  have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
  rw [continuous_iff_continuousAt]
  intro r_pt
  have h_sphere_unif : ∀ {ε' : ℝ}, 0 < ε' → ∀ᶠ r in 𝓝 r_pt,
      ∀ α : (Fin d → ℕ) × (Fin n → ℕ), multiIndexOrder α ≤ j →
        ∀ (θ : 𝕊[d]) (ω : 𝕊[n]),
          ‖twoSpherePartialDeriv α (g_diff r r_pt) θ ω‖ ≤ ε' :=
    fun hε' ↦ eventually_norm_twoSpherePartialDeriv_sub_le hA_smooth hA_joint_deriv j r_pt hε'
  have h_term_cont : ∀ (c_ph : ℂ) (s_sign neg_sign : ℝ), (neg_sign = 1 ∨ neg_sign = -1) →
      ContinuousAt (fun r : Set.Ioi (0 : ℝ) ↦
        iteratedFDeriv ℝ j (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
          c_ph * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
            twoSphereHomogExt (fun ζ σ ↦ A ζ σ r.1)
              (neg_sign • z.1.1, neg_sign • z.1.2)) xyp) r_pt := by
    intro c_ph s_sign neg_sign hns
    rw [Metric.continuousAt_iff]
    intro δ hδ
    let a_fn : Set.Ioi (0 : ℝ) → ℂ := fun r ↦
      c_ph * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)
    let e_fn : Set.Ioi (0 : ℝ) → ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun r z ↦
      Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ))
    let H_fn : Set.Ioi (0 : ℝ) → ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun r z ↦
      twoSphereHomogExt (fun ζ σ ↦ A ζ σ r.1) (neg_sign • z.1.1, neg_sign • z.1.2)
    let P : ((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] (𝔼[d] × 𝔼[n]) :=
      (neg_sign • ContinuousLinearMap.id ℝ (𝔼[d] × 𝔼[n])).comp
        (ContinuousLinearMap.fst ℝ (𝔼[d] × 𝔼[n]) ℝ)
    have hP_norm : ‖P‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨⟨u, v⟩, t⟩ ↦ ?_
      dsimp only [P]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
      rw [norm_smul, Real.norm_eq_abs, show |neg_sign| = 1 by rcases hns with rfl | rfl <;> simp,
        one_mul, one_mul]
      exact le_max_left _ _
    have ha_cont : ContinuousAt a_fn r_pt := by
      refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
      exact (Real.continuousAt_rpow_const _ _ (Or.inl r_pt.2.ne')).comp
        continuous_subtype_val.continuousAt
    have he_cont_i : ∀ i : ℕ, ContinuousAt (fun r : Set.Ioi (0 : ℝ) ↦
        iteratedFDeriv ℝ i (e_fn r) xyp) r_pt := by
      intro i
      let L_r : Set.Ioi (0 : ℝ) → ((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] ℂ := fun r ↦
        ((s_sign : ℂ) * Complex.I * (r.1 : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (𝔼[d] × 𝔼[n]) ℝ))
      have he_eq : ∀ r, e_fn r = fun z ↦ Complex.exp (L_r r z) := fun r ↦ by
        funext z; dsimp only [e_fn, L_r]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul]
      let prodL : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ (((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] ℂ))
          (ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ (𝔼[d] × 𝔼[n]) × ℝ) ℂ) :=
        ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin i) ℂ).restrictScalars
          ℝ).compContinuousLinearMapLRight
      have h_it_eq : ∀ r : Set.Ioi (0 : ℝ),
          iteratedFDeriv ℝ i (e_fn r) xyp =
            (Complex.exp (L_r r xyp)) • prodL (fun _ : Fin i ↦ L_r r) := by
        intro r; ext vs; rw [he_eq r, iteratedFDeriv_exp_clm_apply (L_r r) i xyp vs]
        simp [prodL, smul_eq_mul]
      simp_rw [h_it_eq]
      have hL_cont : Continuous L_r := by dsimp only [L_r]; fun_prop
      have hexp_cont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ Complex.exp (L_r r xyp)) :=
        Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℝ ℂ xyp).continuous.comp hL_cont)
      exact hexp_cont.continuousAt.smul
        ((prodL.cont.comp (continuous_pi fun _ ↦ hL_cont)).continuousAt)
    have hH_cd : ∀ r, ContDiffOn ℝ ∞ (H_fn r) W := fun r ↦ by
      have hns_ne : neg_sign ≠ 0 := by rcases hns with rfl | rfl <;> norm_num
      have hmap : ContDiff ℝ ∞ (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦ (neg_sign • z.1.1, neg_sign • z.1.2)) :=
        ((contDiff_const (c := neg_sign)).smul contDiff_fst.fst).prodMk
          ((contDiff_const (c := neg_sign)).smul contDiff_fst.snd)
      exact (hA_smooth r.1 r.2).comp hmap.contDiffOn
        fun z hz ↦ ⟨smul_ne_zero hns_ne (hW_sub hz).1.1, smul_ne_zero hns_ne (hW_sub hz).1.2⟩
    have hH_cont_m : ∀ m' : ℕ, m' ≤ j → ContinuousAt (fun r : Set.Ioi (0 : ℝ) ↦
        iteratedFDeriv ℝ m' (H_fn r) xyp) r_pt := by
      intro m' hm'
      rw [Metric.continuousAt_iff]
      intro η hη
      let C_H : ℝ := twoSphereHomogBoundConst d n m' r₀ + 1
      have hC_H : 0 < C_H := by
        have := twoSphereHomogBoundConst_nonneg d n m' hr₀_pos.le; linarith
      refine Metric.eventually_nhds_iff.mp ((h_sphere_unif (ε' := η / (2 * C_H))
        (by positivity)).mono fun r hr ↦ ?_)
      have hsub_fn : H_fn r - H_fn r_pt =
          (twoSphereHomogExt (g_diff r r_pt)) ∘ P := by
        funext z
        simp only [Pi.sub_apply, H_fn, htwo_sub, Function.comp_apply, P,
          ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
        rfl
      have h2sp_at : ContDiffAt ℝ m' (twoSphereHomogExt (g_diff r r_pt)) (P xyp) := by
        have hns_ne : neg_sign ≠ 0 := by rcases hns with rfl | rfl <;> norm_num
        have hmemP : P xyp ∈ V := by
          dsimp only [P]
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
          exact ⟨smul_ne_zero hns_ne (hW_sub hxyp).1.1, smul_ne_zero hns_ne (hW_sub hxyp).1.2⟩
        exact ((hcd_diff r r_pt).contDiffAt (hV_open.mem_nhds hmemP)).of_le (mod_cast le_top)
      have hnormP_x : r₀ ≤ ‖(P xyp).1‖ ∧ r₀ ≤ ‖(P xyp).2‖ := by
        change r₀ ≤ ‖neg_sign • xyp.1.1‖ ∧ r₀ ≤ ‖neg_sign • xyp.1.2‖
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          show |neg_sign| = 1 by rcases hns with rfl | rfl <;> simp, one_mul, one_mul]
        exact hxyp_r0
      have hbd := norm_iteratedFDeriv_twoSphereHomogExt_le (hcd_diff r r_pt)
        (fun α hα θ ω ↦ hr α (hα.trans hm') θ ω) hr₀_pos hnormP_x.1 hnormP_x.2 le_rfl
      have h_clm := norm_iteratedFDeriv_comp_clm_right_of_contDiffAt P h2sp_at
      rw [dist_eq_norm, ← iteratedFDerivWithin_of_isOpen m' hW_open hxyp,
        ← iteratedFDerivWithin_of_isOpen m' hW_open hxyp,
        ← iteratedFDerivWithin_sub_apply (((hH_cd r).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
          (((hH_cd r_pt).of_le (mod_cast le_top)).contDiffWithinAt hxyp) hW_open.uniqueDiffOn hxyp,
        hsub_fn, iteratedFDerivWithin_of_isOpen m' hW_open hxyp]
      calc ‖iteratedFDeriv ℝ m' (twoSphereHomogExt (g_diff r r_pt) ∘ P) xyp‖
          ≤ ‖iteratedFDeriv ℝ m' (twoSphereHomogExt (g_diff r r_pt)) (P xyp)‖ * ‖P‖ ^ m' := h_clm
        _ ≤ (twoSphereHomogBoundConst d n m' r₀ * (η / (2 * C_H))) * 1 ^ m' := by
            gcongr
            exact mul_nonneg (twoSphereHomogBoundConst_nonneg d n m' hr₀_pos.le) (by positivity)
        _ < η := by
            rw [one_pow, mul_one, mul_div_assoc']
            have hle_lt : twoSphereHomogBoundConst d n m' r₀ < 2 * C_H := by
              have := twoSphereHomogBoundConst_nonneg d n m' hr₀_pos.le
              dsimp only [C_H]; linarith
            calc twoSphereHomogBoundConst d n m' r₀ * η / (2 * C_H)
                ≤ C_H * η / (2 * C_H) := by
                  gcongr; dsimp only [C_H]; linarith
              _ = η / 2 := by field_simp [hC_H.ne']
              _ < η := half_lt_self hη
    let F_r : Set.Ioi (0 : ℝ) → ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun r z ↦
      a_fn r * (e_fn r z * H_fn r z)
    have he_cd : ∀ r, ContDiffOn ℝ ∞ (e_fn r) W := fun r ↦
      (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn
    have hFr_cd : ∀ r, ContDiffOn ℝ ∞ (F_r r) W := fun r ↦
      contDiffOn_const.mul ((he_cd r).mul (hH_cd r))
    let E₀ : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (e_fn r_pt) xyp‖
    let H₀ : ℝ := 1 + ∑ m' ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m' (H_fn r_pt) xyp‖
    have hE₀_pos : 0 < E₀ := by positivity
    have hH₀_pos : 0 < H₀ := by positivity
    let A₀ : ℝ := max ‖a_fn r_pt‖ 1
    let S_sum : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)
    have hS_pos : 0 < S_sum := by
      have h0 : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ j)
      have hge : (1 : ℝ) ≤ S_sum := by
        simpa using Finset.single_le_sum (f := fun i ↦ (j.choose i : ℝ))
          (fun i _ ↦ Nat.cast_nonneg _) h0
      linarith
    let ε₁ : ℝ := δ / (4 * (S_sum * ((E₀ * H₀) + A₀ * H₀ + A₀ * E₀)))
    have hε₁_pos : 0 < ε₁ := by positivity
    have ha_ev : ∀ᶠ r in 𝓝 r_pt, ‖a_fn r - a_fn r_pt‖ < ε₁ := by
      have h := Metric.eventually_nhds_iff.mpr (Metric.continuousAt_iff.mp ha_cont ε₁ hε₁_pos)
      exact h.mono fun r hr ↦ by rw [dist_eq_norm] at hr; exact hr
    have he_ev : ∀ᶠ r in 𝓝 r_pt, ∀ i ∈ Finset.range (j + 1),
        ‖iteratedFDeriv ℝ i (e_fn r) xyp - iteratedFDeriv ℝ i (e_fn r_pt) xyp‖ < ε₁ ∧
        ‖iteratedFDeriv ℝ i (e_fn r) xyp‖ ≤ E₀ := by
      have h_i : ∀ i ∈ Finset.range (j + 1), ∀ᶠ r in 𝓝 r_pt,
          ‖iteratedFDeriv ℝ i (e_fn r) xyp - iteratedFDeriv ℝ i (e_fn r_pt) xyp‖ <
            min ε₁ 1 := fun i _ ↦ by
        have h := Metric.eventually_nhds_iff.mpr
          (Metric.continuousAt_iff.mp (he_cont_i i) (min ε₁ 1) (lt_min hε₁_pos one_pos))
        exact h.mono fun r' hr' ↦ by rw [dist_eq_norm] at hr'; exact hr'
      refine ((Filter.eventually_all_finset (Finset.range (j + 1))).mpr h_i).mono
        fun r hr i hi ↦ ?_
      have hlt := hr i hi
      refine ⟨hlt.trans_le (min_le_left _ _), ?_⟩
      have htri := norm_add_le
        (iteratedFDeriv ℝ i (e_fn r) xyp - iteratedFDeriv ℝ i (e_fn r_pt) xyp)
        (iteratedFDeriv ℝ i (e_fn r_pt) xyp)
      rw [sub_add_cancel] at htri
      have h1 : ‖iteratedFDeriv ℝ i (e_fn r) xyp - iteratedFDeriv ℝ i (e_fn r_pt) xyp‖ ≤ 1 :=
        hlt.le.trans (min_le_right _ _)
      have h2 := Finset.single_le_sum (f := fun i' ↦ ‖iteratedFDeriv ℝ i' (e_fn r_pt) xyp‖)
        (fun _ _ ↦ norm_nonneg _) hi
      dsimp only [E₀]; linarith
    have hH_ev : ∀ᶠ r in 𝓝 r_pt, ∀ m' ∈ Finset.range (j + 1),
        ‖iteratedFDeriv ℝ m' (H_fn r) xyp - iteratedFDeriv ℝ m' (H_fn r_pt) xyp‖ < ε₁ ∧
        ‖iteratedFDeriv ℝ m' (H_fn r) xyp‖ ≤ H₀ := by
      have h_m : ∀ m' ∈ Finset.range (j + 1), ∀ᶠ r in 𝓝 r_pt,
          ‖iteratedFDeriv ℝ m' (H_fn r) xyp - iteratedFDeriv ℝ m' (H_fn r_pt) xyp‖ <
            min ε₁ 1 := fun m' hm' ↦ by
        have h := Metric.eventually_nhds_iff.mpr
          (Metric.continuousAt_iff.mp (hH_cont_m m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')))
            (min ε₁ 1) (lt_min hε₁_pos one_pos))
        exact h.mono fun r' hr' ↦ by rw [dist_eq_norm] at hr'; exact hr'
      refine ((Filter.eventually_all_finset (Finset.range (j + 1))).mpr h_m).mono
        fun r hr m' hm' ↦ ?_
      have hlt := hr m' hm'
      refine ⟨hlt.trans_le (min_le_left _ _), ?_⟩
      have htri := norm_add_le
        (iteratedFDeriv ℝ m' (H_fn r) xyp - iteratedFDeriv ℝ m' (H_fn r_pt) xyp)
        (iteratedFDeriv ℝ m' (H_fn r_pt) xyp)
      rw [sub_add_cancel] at htri
      have h1 : ‖iteratedFDeriv ℝ m' (H_fn r) xyp - iteratedFDeriv ℝ m' (H_fn r_pt) xyp‖ ≤ 1 :=
        hlt.le.trans (min_le_right _ _)
      have h2 := Finset.single_le_sum (f := fun m'' ↦ ‖iteratedFDeriv ℝ m'' (H_fn r_pt) xyp‖)
        (fun _ _ ↦ norm_nonneg _) hm'
      dsimp only [H₀]; linarith
    refine Metric.eventually_nhds_iff.mp
      ((ha_ev.and (he_ev.and hH_ev)).mono fun r ⟨ha_r, he_r, hH_r⟩ ↦ ?_)
    have h_eq_fn : (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
        c_ph * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          Complex.exp ((s_sign : ℂ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
          twoSphereHomogExt (fun ζ σ ↦ A ζ σ r.1)
            (neg_sign • z.1.1, neg_sign • z.1.2)) = F_r r := by
      funext z; dsimp only [F_r, a_fn, e_fn, H_fn]; ring
    have h_eq_fn0 : (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
        c_ph * ((r_pt.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          Complex.exp ((s_sign : ℂ) * Complex.I * (r_pt.1 : ℂ) * (z.2 : ℂ)) *
          twoSphereHomogExt (fun ζ σ ↦ A ζ σ r_pt.1)
            (neg_sign • z.1.1, neg_sign • z.1.2)) = F_r r_pt := by
      funext z; dsimp only [F_r, a_fn, e_fn, H_fn]; ring
    let T₁ : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦ (a_fn r - a_fn r_pt) * (e_fn r z * H_fn r z)
    let T₂ : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦ a_fn r_pt * ((e_fn r z - e_fn r_pt z) * H_fn r z)
    let T₃ : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦ a_fn r_pt * (e_fn r_pt z * (H_fn r z - H_fn r_pt z))
    have hdecomp : F_r r - F_r r_pt = (T₁ + T₂) + T₃ := by
      funext z; dsimp only [Pi.sub_apply, Pi.add_apply, F_r, T₁, T₂, T₃]; ring
    have hT1_cd : ContDiffOn ℝ ∞ T₁ W := contDiffOn_const.mul ((he_cd r).mul (hH_cd r))
    have hT2_cd : ContDiffOn ℝ ∞ T₂ W :=
      contDiffOn_const.mul (((he_cd r).sub (he_cd r_pt)).mul (hH_cd r))
    have hT3_cd : ContDiffOn ℝ ∞ T₃ W :=
      contDiffOn_const.mul ((he_cd r_pt).mul ((hH_cd r).sub (hH_cd r_pt)))
    rw [h_eq_fn, h_eq_fn0, dist_eq_norm,
      ← iteratedFDerivWithin_of_isOpen j hW_open hxyp,
      ← iteratedFDerivWithin_of_isOpen j hW_open hxyp,
      ← iteratedFDerivWithin_sub_apply (((hFr_cd r).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
        (((hFr_cd r_pt).of_le (mod_cast le_top)).contDiffWithinAt hxyp) hW_open.uniqueDiffOn hxyp,
      hdecomp,
      iteratedFDerivWithin_add_apply (f := T₁ + T₂) (g := T₃)
        (((hT1_cd.add hT2_cd).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
        ((hT3_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp) hW_open.uniqueDiffOn hxyp,
      iteratedFDerivWithin_add_apply (f := T₁) (g := T₂)
        ((hT1_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp)
        ((hT2_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp) hW_open.uniqueDiffOn hxyp,
      iteratedFDerivWithin_of_isOpen j hW_open hxyp,
      iteratedFDerivWithin_of_isOpen j hW_open hxyp,
      iteratedFDerivWithin_of_isOpen j hW_open hxyp]
    have hb_T1 : ‖iteratedFDeriv ℝ j T₁ xyp‖ ≤ S_sum * (E₀ * H₀) * ε₁ := by
      calc ‖iteratedFDeriv ℝ j T₁ xyp‖
          ≤ ‖a_fn r - a_fn r_pt‖ * (S_sum * (E₀ * H₀)) :=
            norm_iteratedFDeriv_const_mul_mul_le hW_open hxyp j
              (a_fn r - a_fn r_pt) (e_fn r) (H_fn r) E₀ H₀ hE₀_pos.le
              (he_cd r) (hH_cd r) (fun i hi ↦ (he_r i hi).2) (fun m' hm' ↦ (hH_r m' hm').2)
        _ ≤ ε₁ * (S_sum * (E₀ * H₀)) := by gcongr
        _ = S_sum * (E₀ * H₀) * ε₁ := by ring
    have hb_T2 : ‖iteratedFDeriv ℝ j T₂ xyp‖ ≤ S_sum * (A₀ * H₀) * ε₁ := by
      have hbd1 : ∀ i ∈ Finset.range (j + 1),
          ‖iteratedFDeriv ℝ i (e_fn r - e_fn r_pt) xyp‖ ≤ ε₁ := fun i hi ↦ by
        rw [← iteratedFDerivWithin_of_isOpen i hW_open hxyp,
          iteratedFDerivWithin_sub_apply (((he_cd r).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
            (((he_cd r_pt).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
            hW_open.uniqueDiffOn hxyp,
          iteratedFDerivWithin_of_isOpen i hW_open hxyp,
          iteratedFDerivWithin_of_isOpen i hW_open hxyp]
        exact (he_r i hi).1.le
      calc ‖iteratedFDeriv ℝ j T₂ xyp‖
          ≤ ‖a_fn r_pt‖ * (S_sum * (ε₁ * H₀)) :=
            norm_iteratedFDeriv_const_mul_mul_le hW_open hxyp j
              (a_fn r_pt) (e_fn r - e_fn r_pt) (H_fn r) ε₁ H₀
              hε₁_pos.le ((he_cd r).sub (he_cd r_pt)) (hH_cd r)
              hbd1 (fun m' hm' ↦ (hH_r m' hm').2)
        _ ≤ A₀ * (S_sum * (ε₁ * H₀)) := by gcongr; exact le_max_left _ _
        _ = S_sum * (A₀ * H₀) * ε₁ := by ring
    have hb_T3 : ‖iteratedFDeriv ℝ j T₃ xyp‖ ≤ S_sum * (A₀ * E₀) * ε₁ := by
      have hbd1 : ∀ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (e_fn r_pt) xyp‖ ≤ E₀ :=
        fun i hi ↦ by
          have hle := Finset.single_le_sum
            (f := fun i' ↦ ‖iteratedFDeriv ℝ i' (e_fn r_pt) xyp‖) (fun _ _ ↦ norm_nonneg _) hi
          dsimp only [E₀]; linarith
      have hbd2 : ∀ m' ∈ Finset.range (j + 1),
          ‖iteratedFDeriv ℝ m' (H_fn r - H_fn r_pt) xyp‖ ≤ ε₁ := fun m' hm' ↦ by
        rw [← iteratedFDerivWithin_of_isOpen m' hW_open hxyp,
          iteratedFDerivWithin_sub_apply (((hH_cd r).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
            (((hH_cd r_pt).of_le (mod_cast le_top)).contDiffWithinAt hxyp)
            hW_open.uniqueDiffOn hxyp,
          iteratedFDerivWithin_of_isOpen m' hW_open hxyp,
          iteratedFDerivWithin_of_isOpen m' hW_open hxyp]
        exact (hH_r m' hm').1.le
      calc ‖iteratedFDeriv ℝ j T₃ xyp‖
          ≤ ‖a_fn r_pt‖ * (S_sum * (E₀ * ε₁)) :=
            norm_iteratedFDeriv_const_mul_mul_le hW_open hxyp j
              (a_fn r_pt) (e_fn r_pt) (H_fn r - H_fn r_pt) E₀ ε₁
              hE₀_pos.le (he_cd r_pt) ((hH_cd r).sub (hH_cd r_pt)) hbd1 hbd2
        _ ≤ A₀ * (S_sum * (E₀ * ε₁)) := by gcongr; exact le_max_left _ _
        _ = S_sum * (A₀ * E₀) * ε₁ := by ring
    have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_lt
      ((add_le_add (add_le_add hb_T1 hb_T2) hb_T3).trans_lt
        (three_term_eps_bound hS_pos hE₀_pos hH₀_pos hA₀_pos hδ))
  have hKpos_cont : ContinuousAt (fun r : Set.Ioi (0 : ℝ) ↦
      iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelPos d n A z r.1) xyp) r_pt := by
    have h_eq' : (fun r : Set.Ioi (0 : ℝ) ↦
        iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelPos d n A z r.1) xyp) = fun r ↦
        iteratedFDeriv ℝ j (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
          c_pos * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            Complex.exp ((-1 : ℝ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
            twoSphereHomogExt (fun ζ σ ↦ A ζ σ r.1) ((1 : ℝ) • z.1.1, (1 : ℝ) • z.1.2)) xyp := by
      funext r; congr 1; funext z; dsimp only [coneScatteringKernelPos, c_pos, c₀]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_smul]
    rw [h_eq']; exact h_term_cont c_pos (-1) 1 (Or.inl rfl)
  have hKneg_cont : ContinuousAt (fun r : Set.Ioi (0 : ℝ) ↦
      iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelNeg d n A z r.1) xyp) r_pt := by
    have h_eq' : (fun r : Set.Ioi (0 : ℝ) ↦
        iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelNeg d n A z r.1) xyp) = fun r ↦
        iteratedFDeriv ℝ j (fun z : (𝔼[d] × 𝔼[n]) × ℝ ↦
          c_neg * ((r.1 ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            Complex.exp ((1 : ℝ) * Complex.I * (r.1 : ℂ) * (z.2 : ℂ)) *
            twoSphereHomogExt (fun ζ σ ↦ A ζ σ r.1)
              ((-1 : ℝ) • z.1.1, (-1 : ℝ) • z.1.2)) xyp := by
      funext r; congr 1; funext z; dsimp only [coneScatteringKernelNeg, c_neg, c₀]
      simp only [Complex.ofReal_one, one_mul, neg_one_smul]
    rw [h_eq']; exact h_term_cont c_neg 1 (-1) (Or.inr rfl)
  have hp_eq' : (fun r : Set.Ioi (0 : ℝ) ↦
      iteratedFDeriv ℝ j (fun z ↦
        coneScatteringKernelPos d n A z r.1 + coneScatteringKernelNeg d n A z r.1) xyp) = fun r ↦
      iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelPos d n A z r.1) xyp +
        iteratedFDeriv ℝ j (fun z ↦ coneScatteringKernelNeg d n A z r.1) xyp := by
    funext r
    obtain ⟨hKpos_cd, hKneg_cd⟩ := contDiffOn_coneScatteringKernels hA_smooth hW_sub r.2
    have hadd_f :
        (fun z ↦ coneScatteringKernelPos d n A z r.1 + coneScatteringKernelNeg d n A z r.1) =
        (fun z ↦ coneScatteringKernelPos d n A z r.1) +
          (fun z ↦ coneScatteringKernelNeg d n A z r.1) := rfl
    rw [hadd_f, ← iteratedFDerivWithin_of_isOpen j hW_open hxyp,
      iteratedFDerivWithin_add_apply ((hKpos_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp)
        ((hKneg_cd.of_le (mod_cast le_top)).contDiffWithinAt hxyp) hW_open.uniqueDiffOn hxyp,
      iteratedFDerivWithin_of_isOpen j hW_open hxyp,
      iteratedFDerivWithin_of_isOpen j hW_open hxyp]
  rw [hp_eq']
  exact hKpos_cont.add hKneg_cont

private lemma contDiffOn_coneScattering_order {d n : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    (hA_joint_deriv : ∀ α : (Fin d → ℕ) × (Fin n → ℕ),
      ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ p.2) p.1.1 p.1.2)
        (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∀ α : (Fin d → ℕ) × (Fin n → ℕ), ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' r) ζ σ‖ ≤
        C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    (k : ℕ) :
    ContDiffOn ℝ k
      (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦
        ∫ r : Set.Ioi (0 : ℝ),
          (coneScatteringKernelPos d n A xyp r.1 + coneScatteringKernelNeg d n A xyp r.1)
          ∂(volume.comap Subtype.val))
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) := by
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) := (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ
  refine contDiffOn_of_locally_contDiffOn fun ⟨⟨x₀, y₀⟩, p₀⟩ ⟨⟨hx₀, hy₀⟩, _⟩ ↦ ?_
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let r₀ : ℝ := min (‖x₀‖ / 2) (‖y₀‖ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hx₀_pos) (half_pos hy₀_pos)
  let W : Set ((𝔼[d] × 𝔼[n]) × ℝ) :=
    (Metric.ball x₀ (‖x₀‖ / 2) ×ˢ Metric.ball y₀ (‖y₀‖ / 2)) ×ˢ Set.univ
  have hW_open : IsOpen W := (Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_univ
  have hW_mem : ((x₀, y₀), p₀) ∈ W := ⟨⟨Metric.mem_ball_self (half_pos hx₀_pos),
    Metric.mem_ball_self (half_pos hy₀_pos)⟩, mem_univ _⟩
  have hW_sub : W ⊆ U := by
    intro ⟨⟨x, y⟩, p⟩ ⟨⟨hx, hy⟩, _⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · intro h0; rw [Metric.mem_ball, h0, dist_zero_left] at hx; linarith
    · intro h0; rw [Metric.mem_ball, h0, dist_zero_left] at hy; linarith
  have hW_r₀ : ∀ xyp ∈ W, r₀ ≤ ‖xyp.1.1‖ ∧ r₀ ≤ ‖xyp.1.2‖ := by
    intro ⟨⟨x, y⟩, p⟩ ⟨⟨hx, hy⟩, _⟩
    have hx_ge : ‖x₀‖ / 2 ≤ ‖x‖ := by
      have h := norm_sub_norm_le x₀ x; rw [← dist_eq_norm, dist_comm] at h
      linarith [Metric.mem_ball.mp hx]
    have hy_ge : ‖y₀‖ / 2 ≤ ‖y‖ := by
      have h := norm_sub_norm_le y₀ y; rw [← dist_eq_norm, dist_comm] at h
      linarith [Metric.mem_ball.mp hy]
    exact ⟨(min_le_left _ _).trans hx_ge, (min_le_right _ _).trans hy_ge⟩
  refine ⟨W, hW_open, hW_mem, ?_⟩
  let μI : Measure (Set.Ioi (0 : ℝ)) := volume.comap Subtype.val
  let K_tot : ((𝔼[d] × 𝔼[n]) × ℝ) → Set.Ioi (0 : ℝ) → ℂ := fun xyp r ↦
    coneScatteringKernelPos d n A xyp r.1 + coneScatteringKernelNeg d n A xyp r.1
  have hK_smooth_on : ∀ r : Set.Ioi (0 : ℝ), ContDiffOn ℝ ∞ (fun xyp ↦ K_tot xyp r) W := fun r ↦
    let ⟨h1, h2⟩ := contDiffOn_coneScatteringKernels hA_smooth hW_sub r.2; h1.add h2
  let p_K : ((𝔼[d] × 𝔼[n]) × ℝ) → Set.Ioi (0 : ℝ) →
      FormalMultilinearSeries ℝ ((𝔼[d] × 𝔼[n]) × ℝ) ℂ := fun xyp r j ↦
    iteratedFDeriv ℝ j (fun z ↦ K_tot z r) xyp
  choose C_fn hC_fn_nn hC_fn_bd using fun j : {j : ℕ // j ≤ k} ↦
    norm_iteratedFDeriv_coneScatteringKernel_le hA_smooth hA_bound hW_open hW_sub hr₀_pos hW_r₀
      k j.1 j.2
  let bound_k : ℕ → Set.Ioi (0 : ℝ) → ℝ := fun j r ↦
    if hj : j ≤ k then C_fn ⟨j, hj⟩ * (r.1 ^ (-1 + ε) * (1 + r.1) ^ (-((2 : ℕ) : ℝ))) else 0
  have hbound_int : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ k → Integrable (bound_k j) μI := by
    intro j hj
    have hj' : j ≤ k := by exact_mod_cast hj
    have hint_rpow := integrableOn_rpow_mul_one_add_rpow_Ioi (a := -1 + ε) (ℓ := 2)
      (by linarith) (by push_cast; linarith)
    have hsub : Integrable (fun r : Set.Ioi (0 : ℝ) ↦
        C_fn ⟨j, hj'⟩ * (r.1 ^ (-1 + ε) * (1 + r.1) ^ (-((2 : ℕ) : ℝ)))) μI := by
      have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ioi
      change Integrable ((fun x : ℝ ↦ C_fn ⟨j, hj'⟩ * (x ^ (-1 + ε) * (1 + x) ^ (-((2 : ℕ) : ℝ)))) ∘
        Subtype.val) μI
      rw [← hemb.integrable_map_iff, hemb.map_comap, Subtype.range_coe_subtype]
      exact hint_rpow.const_mul _
    refine hsub.congr (.of_forall fun r ↦ ?_)
    simp [bound_k, hj']
  have hp_meas : ∀ xyp ∈ W, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ k →
      AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ p_K xyp r j) μI := fun xyp hxyp j hj ↦
    (continuous_iteratedFDeriv_coneScatteringKernel hA_smooth hA_joint_deriv hW_open hW_sub
      hr₀_pos hW_r₀ hxyp j).aestronglyMeasurable
  have hp_bound : ∀ᵐ r ∂μI, ∀ xyp ∈ W, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ k →
      ‖p_K xyp r j‖ ≤ bound_k j r := by
    refine .of_forall fun r xyp hxyp j hj ↦ ?_
    have hj' : j ≤ k := by exact_mod_cast hj
    simp only [bound_k, hj', ↓reduceDIte]
    refine (hC_fn_bd ⟨j, hj'⟩ xyp hxyp r).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg r.2.le _))
      (hC_fn_nn ⟨j, hj'⟩)
    refine Real.rpow_le_rpow_of_exponent_le
      (by have hr0 : 0 < r.1 := r.2; linarith : (1 : ℝ) ≤ 1 + r.1) ?_
    have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj'
    push_cast; linarith
  have htaylor_W := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (𝕜 := ℝ) (H := (𝔼[d] × 𝔼[n]) × ℝ) (E := ℂ) (α := Set.Ioi (0 : ℝ))
    (F := K_tot) (p := p_K)
    hW_open hp_meas hp_bound hbound_int (.of_forall fun r ↦ by
      have hft := ((hK_smooth_on r).of_le
        (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).ftaylorSeriesWithin hW_open.uniqueDiffOn
      exact hft.congr_series fun j hj z hz ↦ by
        simp [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen j hW_open hz, p_K])
  have hcd_W : ContDiffOn ℝ k (fun xyp ↦ ∫ r : Set.Ioi (0 : ℝ), K_tot xyp r ∂μI) W := by
    simpa using htaylor_W.contDiffOn
  exact hcd_W.mono Set.inter_subset_right

/-- Joint `C^∞` regularity of `twoSphereParamExt (coneScatteringAmplitude A)` on
`(ℝ^d \ {0}) × (ℝ^n \ {0}) × ℝ` under `(\ref{U-cond-pointwise})` and `(\ref{U-cond-deriv})`. -/
theorem contDiffOn_twoSphereParamExt_coneScatteringAmplitude {d n : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    (hA_joint_deriv : ∀ α : (Fin d → ℕ) × (Fin n → ℕ),
      ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ p.2) p.1.1 p.1.2)
        (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∀ α : (Fin d → ℕ) × (Fin n → ℕ), ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' r) ζ σ‖ ≤
        C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) :
    ContDiffOn ℝ ∞ (twoSphereParamExt (coneScatteringAmplitude A))
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) := by
  have hI_turn : Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
      Complex.I ^ ((d : ℤ) - (n : ℤ)) =
      Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) := by
    have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hz : Complex.I ^ ((d : ℤ) - (n : ℤ)) =
        Complex.exp ((((d : ℤ) - (n : ℤ) : ℤ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
      conv_lhs => rw [hI]; exact (Complex.exp_int_mul _ _).symm
    rw [hz, ← Complex.exp_add]; congr 1; push_cast; ring
  have h_eq : ∀ xyp ∈ ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ),
      twoSphereParamExt (coneScatteringAmplitude A) xyp =
        ∫ r : Set.Ioi (0 : ℝ),
          (coneScatteringKernelPos d n A xyp r.1 + coneScatteringKernelNeg d n A xyp r.1)
          ∂(volume.comap Subtype.val) := by
    rintro ⟨⟨x, y⟩, p⟩ ⟨⟨hx, hy⟩, _⟩
    have hx' : x ≠ 0 := hx
    have hy' : y ≠ 0 := hy
    let θ : 𝕊[d] := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')])⟩
    let ω : 𝕊[n] := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy')])⟩
    have hparam : twoSphereParamExt (coneScatteringAmplitude A) ((x, y), p) =
        coneScatteringAmplitude A θ ω p := by
      rw [twoSphereParamExt_def]
      exact twoSphereHomogExt_of_ne_zero _ hx' hy'
    have h_int_slice : ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]),
        IntegrableOn (fun r : ℝ ↦ ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A ζ σ r)
          (Set.Ioi 0) volume := by
      intro ζ σ
      obtain ⟨C, hC⟩ := hA_bound 2 (0, 0)
      have hcont_A : ContinuousOn (fun r : ℝ ↦ A ζ σ r) (Set.Ioi 0) := by
        have hc0 := (hA_joint_deriv (0, 0)).comp
          ((continuous_const (y := (ζ, σ))).prodMk continuous_id).continuousOn
          (fun r hr ↦ ⟨mem_univ _, hr⟩)
        refine hc0.congr fun r _ ↦ ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [twoSpherePartialDeriv_zero]
      have hcont_rpow : ContinuousOn (fun r : ℝ ↦ ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ))
          (Set.Ioi 0) := fun r (hr : 0 < r) ↦
        Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).continuousWithinAt
      have hdom := (integrableOn_rpow_mul_one_add_rpow_Ioi (a := -1 + ε) (ℓ := 2)
        (by linarith) (by norm_num; linarith)).const_mul (max C 0)
      refine hdom.mono' ((hcont_rpow.mul hcont_A).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have hA_le : ‖A ζ σ r‖ ≤
          max C 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-((2 : ℕ) : ℝ)) := by
        have h0 := hC ζ σ r hr
        rw [twoSpherePartialDeriv_zero] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg (by linarith) _))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      calc r ^ (-((d + n : ℝ) / 2) + 1) * ‖A ζ σ r‖
          ≤ r ^ (-((d + n : ℝ) / 2) + 1) *
              (max C 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-((2 : ℕ) : ℝ))) := by
            gcongr
        _ = max C 0 *
              ((r ^ (-((d + n : ℝ) / 2) + 1) * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε)) *
                (1 + r) ^ (-((2 : ℕ) : ℝ))) := by ring
        _ = max C 0 * (r ^ (-1 + ε) * (1 + r) ^ (-((2 : ℕ) : ℝ))) := by
            rw [← Real.rpow_add hr]; congr 3; push_cast; ring
    have h_spec_int : Integrable (coneScatteringSpectrum A θ ω) volume :=
      integrable_coneScatteringSpectrum_of_integrableOn (h_int_slice θ ω) (h_int_slice (-θ) (-ω))
    rw [hparam, coneScatteringAmplitude_eq_setIntegral_Ioi h_spec_int p,
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ ↦ coneScatteringKernelPos d n A ((x, y), p) r +
          coneScatteringKernelNeg d n A ((x, y), p) r),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    dsimp only [coneScatteringKernelPos, coneScatteringKernelNeg]
    have hpos_ext : twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) (x, y) = A θ ω r :=
      twoSphereHomogExt_of_ne_zero (fun ζ σ ↦ A ζ σ r) hx' hy'
    have hneg_ext : twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) (-x, -y) = A (-θ) (-ω) r := by
      rw [twoSphereHomogExt_of_ne_zero (fun ζ σ ↦ A ζ σ r)
        (neg_ne_zero.mpr hx') (neg_ne_zero.mpr hy')]
      have hθ : (⟨‖-x‖⁻¹ • (-x), by convert (-θ).2 using 1; simp [θ, norm_neg, smul_neg]⟩ :
          𝕊[d]) = -θ := by ext; simp [θ, norm_neg, smul_neg]
      have hω : (⟨‖-y‖⁻¹ • (-y), by convert (-ω).2 using 1; simp [ω, norm_neg, smul_neg]⟩ :
          𝕊[n]) = -ω := by ext; simp [ω, norm_neg, smul_neg]
      rw [hθ, hω]
    have hrpow_pi : (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)⁻¹ =
        (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Real.rpow_neg Real.two_pi_pos.le]; congr 2; ring
    rw [hpos_ext, hneg_ext, div_eq_mul_inv, hrpow_pi]
    calc (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
            (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)) *
          (((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
              Complex.I ^ ((d : ℤ) - (n : ℤ)) *
                Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r))
        = (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
            ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
          (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
              Complex.I ^ ((d : ℤ) - (n : ℤ))) *
            ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r := by ring
      _ = _ := by rw [hI_turn]
  rw [contDiffOn_infty]
  intro k
  exact (contDiffOn_coneScattering_order hε hε2 hA_smooth hA_joint_deriv hA_bound k).congr h_eq

private lemma aestronglyMeasurable_coneScatteringSpectrum {d n : ℕ} {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_cont : ∀ θ ω, ContinuousOn (A θ ω) (Set.Ioi 0)) (θ : 𝕊[d]) (ω : 𝕊[n]) :
    AEStronglyMeasurable (coneScatteringSpectrum A θ ω) volume := by
  let fpos : ℝ → ℂ := fun r ↦
    (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
      ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A θ ω r
  let fneg : ℝ → ℂ := fun r ↦
    (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
      (((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A (-θ) (-ω) (-r)
  have hfpos_meas : AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator fpos) volume := by
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr ?_
    have hc1 : ContinuousOn (fun r : ℝ ↦ ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)) (Set.Ioi 0) :=
      fun r (hr : 0 < r) ↦ Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).continuousWithinAt
    exact (((continuousOn_const.mul hc1).mul (hA_cont θ ω))).aestronglyMeasurable measurableSet_Ioi
  have hfneg_meas : AEStronglyMeasurable ((Set.Iio (0 : ℝ)).indicator fneg) volume := by
    refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr ?_
    have hc1 : ContinuousOn (fun r : ℝ ↦ (((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ))
        (Set.Iio 0) := fun r (hr : r < 0) ↦
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((Real.continuousAt_rpow_const _ _ (Or.inl (neg_pos.mpr hr).ne')).comp
          continuous_neg.continuousAt).continuousWithinAt
    have hc2 : ContinuousOn (fun r : ℝ ↦ A (-θ) (-ω) (-r)) (Set.Iio 0) :=
      (hA_cont (-θ) (-ω)).comp continuous_neg.continuousOn fun r hr ↦ neg_pos.mpr hr
    exact (((continuousOn_const.mul hc1).mul hc2)).aestronglyMeasurable measurableSet_Iio
  refine (hfpos_meas.add hfneg_meas).congr ?_
  filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · simp only [Pi.add_apply]
    rw [indicator_of_notMem (not_lt.mpr hrneg.le), indicator_of_mem hrneg, zero_add,
      coneScatteringSpectrum_of_neg A θ ω hrneg]
  · simp only [Pi.add_apply]
    rw [indicator_of_mem hrpos, indicator_of_notMem (not_lt.mpr hrpos.le), add_zero,
      coneScatteringSpectrum_of_pos A θ ω hrpos]

/-- Hausdorff--Young `L^q` integrability `coneScatteringAmplitude A θ ω ∈ L^q(ℝ)` for all
`1 / ε < q ≤ ∞`. -/
theorem memLp_coneScatteringAmplitude {d n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_cont : ∀ θ ω, ContinuousOn (A θ ω) (Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    (θ : 𝕊[d]) (ω : 𝕊[n]) {q : ℝ≥0∞} (hq : ENNReal.ofReal (1 / ε) < q) :
    MemLp (coneScatteringAmplitude A θ ω) q volume := by
  let W : ℝ → ℂ := coneScatteringSpectrum A θ ω
  have hW_meas : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_coneScatteringSpectrum hA_cont θ ω
  have hW_decay : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := fun ℓ ↦ by
    obtain ⟨C', _, hC'⟩ := norm_coneScatteringSpectrum_le hA_bound ℓ
    exact ⟨C', fun r hr ↦ hC' θ ω r hr⟩
  have heq : coneScatteringAmplitude A θ ω = fourierLine W :=
    funext (coneScatteringAmplitude_eq_fourierLine A θ ω)
  rw [heq]
  exact memLp_fourierLine_of_rpow_decay hε hε2 hW_meas hW_decay hq

/-- Fourier-side antipodal reflection identity
`f̌(-θ, -ω, r) = f̌(θ, ω, -r) (-i \mathrm{sgn}(r))^{d - n}` for `r ≠ 0`. -/
theorem coneScatteringSpectrum_neg_eq {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) {r : ℝ} (hr : r ≠ 0) :
    coneScatteringSpectrum A (-θ) (-ω) r =
      coneScatteringSpectrum A θ ω (-r) *
        (-Complex.I * (Real.sign r : ℂ)) ^ ((d : ℤ) - (n : ℤ)) := by
  have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hnegI : -Complex.I = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · rw [coneScatteringSpectrum_of_neg A (-θ) (-ω) hrneg,
      coneScatteringSpectrum_of_pos A θ ω (neg_pos.mpr hrneg),
      Real.sign_of_neg hrneg, neg_neg, neg_neg]
    have hcoeff : (-Complex.I * ((-1 : ℝ) : ℂ)) ^ ((d : ℤ) - (n : ℤ)) =
        Complex.I ^ ((d : ℤ) - (n : ℤ)) := by
      congr 1; push_cast; ring
    rw [hcoeff]
    have hphase : Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
          Complex.I ^ ((d : ℤ) - (n : ℤ)) := by
      have hz : Complex.I ^ ((d : ℤ) - (n : ℤ)) =
          Complex.exp ((((d : ℤ) - (n : ℤ) : ℤ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
        conv_lhs => rw [hI]; exact (Complex.exp_int_mul _ _).symm
      rw [hz, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hphase]; ring
  · rw [coneScatteringSpectrum_of_pos A (-θ) (-ω) hrpos,
      coneScatteringSpectrum_of_neg A θ ω (neg_lt_zero.mpr hrpos),
      Real.sign_of_pos hrpos, neg_neg]
    have hcoeff : (-Complex.I * ((1 : ℝ) : ℂ)) ^ ((d : ℤ) - (n : ℤ)) =
        (-Complex.I) ^ ((d : ℤ) - (n : ℤ)) := by
      congr 1; push_cast; ring
    rw [hcoeff]
    have hphase : Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
          (-Complex.I) ^ ((d : ℤ) - (n : ℤ)) := by
      have hz : (-Complex.I) ^ ((d : ℤ) - (n : ℤ)) =
          Complex.exp ((((d : ℤ) - (n : ℤ) : ℤ) : ℂ) *
            (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) := by
        conv_lhs => rw [hnegI]; exact (Complex.exp_int_mul _ _).symm
      rw [hz, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hphase]; ring

/-- Physical-space antipodal Hilbert symmetry `f(-θ, -ω, p) = (H^{d-n} f(θ, ω, ·))(-p)`. -/
theorem coneScatteringAmplitude_neg_eq {d n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_cont : ∀ θ ω, ContinuousOn (A θ ω) (Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) :
    coneScatteringAmplitude A (-θ) (-ω) p =
      hilbertTransformIter ((d : ℤ) - (n : ℤ)) (coneScatteringAmplitude A θ ω) (-p) := by
  let W : ℝ → ℂ := coneScatteringSpectrum A θ ω
  have hW_meas : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_coneScatteringSpectrum hA_cont θ ω
  have hW_decay : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := fun ℓ ↦
    let ⟨C', _, hC'⟩ := norm_coneScatteringSpectrum_le hA_bound ℓ; ⟨C', fun r hr ↦ hC' θ ω r hr⟩
  have hamp : coneScatteringAmplitude A θ ω = fourierLine W :=
    funext (coneScatteringAmplitude_eq_fourierLine A θ ω)
  rw [hamp, hilbertTransformIter_fourierLine hε hε2 hW_meas hW_decay ((d : ℤ) - (n : ℤ)) (-p),
    coneScatteringAmplitude_eq_fourierLine, fourierLine_def, fourierLine_def]
  have hswap := Measure.integral_comp_mul_left
    (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
      coneScatteringSpectrum A (-θ) (-ω) r) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hswap; rw [← hswap]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr,
    coneScatteringSpectrum_neg_eq A θ ω (neg_ne_zero.mpr hr), neg_neg, Real.sign_neg]
  have hmul_sign : (-Complex.I * ((-Real.sign r : ℝ) : ℂ)) ^ ((d : ℤ) - (n : ℤ)) =
      (Complex.I * (Real.sign r : ℂ)) ^ ((d : ℤ) - (n : ℤ)) := by congr 1; push_cast; ring
  have hexp : Complex.exp (-Complex.I * ((-r : ℝ) : ℂ) * (p : ℂ)) =
      Complex.exp (-Complex.I * (r : ℂ) * ((-p : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [hexp, mul_comm (coneScatteringSpectrum A θ ω r), hmul_sign]

end Papers.arxiv_2410_20093
