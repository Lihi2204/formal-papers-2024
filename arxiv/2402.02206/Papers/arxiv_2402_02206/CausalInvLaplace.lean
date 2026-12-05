module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v1, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel

/-!
# Causal Distributional Inverse Laplace Transforms and Bessel--Exponential Inversion

This module develops the causal distributional inverse Laplace transform `HasCausalInvLaplace` and
the totalized operator `causalInvLaplace`, establishes uniqueness via Lerch's theorem and causal
order lifting, and proves the shifted Bessel--exponential inversion formula across all spatial
dimensions $d \in \mathbb{N}$ and real shift parameters $\xi \in \mathbb{R}$ (including
$\nu = d/2 + \xi - 1 \le -1$) for `arXiv:2402.02206v1` under standard Lean axioms.

## Main declarations

* `HasCausalInvLaplace`, `hasCausalInvLaplace_iff`, `HasCausalInvLaplace.lift_order`,
  `HasCausalInvLaplace.unique`, `HasCausalInvLaplace.zero`, `HasCausalInvLaplace.const_mul`,
  `HasCausalInvLaplace.neg`, `HasCausalInvLaplace.add`, `HasCausalInvLaplace.sub`: causal
  iterated-derivative inverse Laplace relation, uniqueness, and linearity.
* `causalInvLaplace`, `HasCausalInvLaplace.causalInvLaplace_eq`,
  `HasCausalInvLaplace.causalInvLaplace_apply`, `causalInvLaplace_of_le`,
  `causalInvLaplace_const_mul`, `causalInvLaplace_add`, `causalInvLaplace_sub`: totalized causal
  inverse Laplace operator.
* `besselLaplaceKernel`, `besselLaplaceKernel_eq_rpow_mul_regularizedHGFun`,
  `contDiffOn_besselLaplaceKernel`, `hasDerivAt_besselLaplaceKernel`,
  `iteratedDeriv_besselLaplaceKernel`, `continuous_besselLaplaceKernel`,
  `integral_besselLaplaceKernel_mul_exp`, `integrableOn_besselLaplaceKernel_mul_exp`: smooth causal
  Bessel--Laplace kernel and classical forward Laplace transform for $\nu > -1$.
* `hasCausalInvLaplace_besselLaplaceKernel`, `causalInvLaplace_besselLaplaceKernel`,
  `hasCausalInvLaplace_bessel`, `causalInvLaplace_bessel`, `setIntegral_Icc_dirac_sub`:
  distributional Bessel--exponential inverse Laplace transform for arbitrary $\nu, \xi \in
  \mathbb{R}$ and Dirac-measure sifting on $[0, \mu]$.

## Source correspondence

* `section_AppendixA.tex`:
  - `\label{invLap1}` (`L68-85`): `HasCausalInvLaplace`, `causalInvLaplace`,
    `besselLaplaceKernel`, `integral_besselLaplaceKernel_mul_exp`, `hasCausalInvLaplace_bessel`,
    `causalInvLaplace_bessel`, `setIntegral_Icc_dirac_sub`.

## Formalization Notes

* Formalization note on `\label{invLap1}` (`section_AppendixA.tex:68-85`): when
  $\nu = d/2 + \xi - 1 \le -1$ (such as $d = 1, \xi \in \{0, -1, -2\}$ or
  $d = 3, \xi = -2$), $(\mu - V)^{\nu / 2} J_\nu(2\sqrt{a(\mu - V)})$ is not locally
  integrable at $\mu = V^+$, so the classical forward Laplace integral diverges at the lower
  endpoint; passing to the $k$-th causal primitive ($\nu + k > 0$) in `HasCausalInvLaplace` makes
  the identity unconditionally valid and uniquely determined for all $d \in \mathbb{N}$ and all
  $\xi \in \mathbb{R}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff InnerProductSpace

/-! ### Causal Distributional Inverse Laplace Transform -/

/-- `HasCausalInvLaplace V F f` states that $f : \mathbb{R} \to \mathbb{C}$ vanishes on
$(-\infty, V]$ and arises on $(V, \infty)$ as the $k$-th derivative of a continuous causal
primitive $G : \mathbb{R} \to \mathbb{C}$ ($C^k$ on $(V, \infty)$, vanishing on $(-\infty, V]$)
whose classical Laplace integral over $(V, \infty)$ equals $\beta^{-k} F(\beta)$ throughout the open
right half-plane $\mathrm{Re}\,\beta > 0$. -/
def HasCausalInvLaplace (V : ℝ) (F : ℂ → ℂ) (f : ℝ → ℂ) : Prop :=
  (∀ μ ≤ V, f μ = 0) ∧
    ∃ k : ℕ, ∃ G : ℝ → ℂ, Continuous G ∧ (∀ μ ≤ V, G μ = 0) ∧
      ContDiffOn ℝ k G (Set.Ioi V) ∧ (∀ μ > V, iteratedDeriv k G μ = f μ) ∧
      ∀ β : ℂ, 0 < β.re →
        IntegrableOn (fun μ ↦ G μ * Complex.exp (-β * μ)) (Set.Ioi V) ∧
          (∫ μ in Set.Ioi V, G μ * Complex.exp (-β * μ)) = β ^ (-(k : ℂ)) * F β

theorem hasCausalInvLaplace_iff {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} :
    HasCausalInvLaplace V F f ↔
      (∀ μ ≤ V, f μ = 0) ∧
        ∃ k : ℕ, ∃ G : ℝ → ℂ, Continuous G ∧ (∀ μ ≤ V, G μ = 0) ∧
          ContDiffOn ℝ k G (Set.Ioi V) ∧ (∀ μ > V, iteratedDeriv k G μ = f μ) ∧
          ∀ β : ℂ, 0 < β.re →
            IntegrableOn (fun μ ↦ G μ * Complex.exp (-β * μ)) (Set.Ioi V) ∧
              (∫ μ in Set.Ioi V, G μ * Complex.exp (-β * μ)) = β ^ (-(k : ℂ)) * F β := by rfl

/-- Order-lifting lemma for `HasCausalInvLaplace`: if `(k, G)` witnesses `HasCausalInvLaplace V F`
for `f`, then `(k + 1, fun μ ↦ if V < μ then ∫ u in V..μ, G u else 0)` also witnesses all causal
primitive and Laplace-transform conditions for `f`. -/
theorem HasCausalInvLaplace.lift_order {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} {k : ℕ} {G : ℝ → ℂ}
    (hG_cont : Continuous G) (hGV : ∀ μ ≤ V, G μ = 0) (hG_diff : ContDiffOn ℝ k G (Set.Ioi V))
    (hG_deriv : ∀ μ > V, iteratedDeriv k G μ = f μ)
    (hG_lap : ∀ β : ℂ, 0 < β.re →
      IntegrableOn (fun μ ↦ G μ * Complex.exp (-β * μ)) (Set.Ioi V) ∧
        (∫ μ in Set.Ioi V, G μ * Complex.exp (-β * μ)) = β ^ (-(k : ℂ)) * F β) :
    let G₁ : ℝ → ℂ := fun μ ↦ if V < μ then ∫ u in V..μ, G u else 0
    Continuous G₁ ∧ (∀ μ ≤ V, G₁ μ = 0) ∧ ContDiffOn ℝ (k + 1 : ℕ) G₁ (Set.Ioi V) ∧
      (∀ μ > V, iteratedDeriv (k + 1) G₁ μ = f μ) ∧
      ∀ β : ℂ, 0 < β.re →
        IntegrableOn (fun μ ↦ G₁ μ * Complex.exp (-β * μ)) (Set.Ioi V) ∧
          (∫ μ in Set.Ioi V, G₁ μ * Complex.exp (-β * μ)) = β ^ (-((k + 1 : ℕ) : ℂ)) * F β := by
  intro G₁
  let P : ℝ → ℂ := fun μ ↦ ∫ u in V..μ, G u
  have hP_eq : G₁ = P := by
    ext μ; dsimp only [G₁, P]; split_ifs with hVμ
    · rfl
    · symm; rw [intervalIntegral.integral_of_ge (not_lt.mp hVμ), neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u (hu : u ∈ Set.Ioc μ V) ↦ hGV u hu.2
  have hP_deriv : ∀ μ : ℝ, HasDerivAt P (G μ) μ := fun μ ↦
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable V μ)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 μ)) hG_cont.continuousAt
  have hderiv_P : deriv P = G := funext fun μ ↦ (hP_deriv μ).deriv
  have hG₁_cont : Continuous G₁ :=
    hP_eq ▸ Differentiable.continuous fun μ ↦ (hP_deriv μ).differentiableAt
  have hG₁_V : ∀ μ ≤ V, G₁ μ = 0 := fun μ hμ ↦ by simp [G₁, not_lt.mpr hμ]
  have hG₁_diff : ContDiffOn ℝ (k + 1 : ℕ) G₁ (Set.Ioi V) := by
    rw [hP_eq, Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun μ _ ↦ (hP_deriv μ).differentiableAt.differentiableWithinAt,
      fun hω ↦ by simp at hω, hderiv_P.symm ▸ hG_diff⟩
  have hG₁_it : ∀ μ > V, iteratedDeriv (k + 1) G₁ μ = f μ := fun μ hμ ↦ by
    rw [hP_eq, iteratedDeriv_succ', hderiv_P, hG_deriv μ hμ]
  refine ⟨hG₁_cont, hG₁_V, hG₁_diff, hG₁_it, fun β hβ ↦ ?_⟩
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  let σ : ℝ := β.re / 2
  have hσ : 0 < σ := half_pos hβ
  have hG_half : IntegrableOn (fun u ↦ G u * Complex.exp (-((σ : ℂ) * u))) (Set.Ioi V) := by
    simpa [mul_assoc] using (hG_lap (σ : ℂ) (by simpa using hσ)).1
  have hG_norm_int : IntegrableOn (fun u ↦ ‖G u‖ * Real.exp (-(σ * u))) (Set.Ioi V) := by
    refine IntegrableOn.congr_fun hG_half.norm (fun u _ ↦ ?_) measurableSet_Ioi
    rw [norm_mul, Complex.norm_exp]; congr 2; simp
  let M : ℝ := ∫ u in Set.Ioi V, ‖G u‖ * Real.exp (-(σ * u))
  have hG₁_int : IntegrableOn (fun μ ↦ G₁ μ * Complex.exp (-β * μ)) (Set.Ioi V) := by
    have hdom : IntegrableOn (fun μ ↦ M * Real.exp (-(σ * μ))) (Set.Ioi V) := by
      have hexp : IntegrableOn (fun μ ↦ Real.exp (-σ * μ)) (Set.Ioi V) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) V
      exact IntegrableOn.congr_fun (hexp.const_mul M) (fun _ _ ↦ by simp [neg_mul])
        measurableSet_Ioi
    refine hdom.mono' (hG₁_cont.continuousOn.mul (by fun_prop)
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ (hμ : V < μ)
    have hP_bound : ‖G₁ μ‖ ≤ Real.exp (σ * μ) * M := by
      rw [hP_eq]; dsimp only [P]; rw [intervalIntegral.integral_of_le hμ.le]
      have h1 : ‖∫ u in Set.Ioc V μ, G u‖ ≤ ∫ u in Set.Ioc V μ, ‖G u‖ :=
        norm_integral_le_integral_norm G
      have h2 : (∫ u in Set.Ioc V μ, ‖G u‖) ≤
          ∫ u in Set.Ioc V μ, Real.exp (σ * μ) * (‖G u‖ * Real.exp (-(σ * u))) := by
        refine setIntegral_mono_on hG_cont.norm.integrableOn_Ioc
          ((hG_norm_int.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun u hu ↦ ?_
        have hexp_le : 1 ≤ Real.exp (σ * μ) * Real.exp (-(σ * u)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hu.2, hσ]
        nlinarith [norm_nonneg (G u)]
      have h3 : (∫ u in Set.Ioc V μ, ‖G u‖ * Real.exp (-(σ * u))) ≤ M :=
        setIntegral_mono_set hG_norm_int (Eventually.of_forall fun _ ↦ by positivity)
          Ioc_subset_Ioi_self.eventuallySubset
      refine h1.trans (h2.trans ?_)
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have hre : (-β * (μ : ℂ)).re = -(2 * σ * μ) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, σ]; ring
    rw [norm_mul, Complex.norm_exp, hre]
    calc ‖G₁ μ‖ * Real.exp (-(2 * σ * μ))
        ≤ (Real.exp (σ * μ) * M) * Real.exp (-(2 * σ * μ)) :=
          mul_le_mul_of_nonneg_right hP_bound (Real.exp_pos _).le
      _ = M * (Real.exp (σ * μ) * Real.exp (-(2 * σ * μ))) := by ring
      _ = M * Real.exp (-(σ * μ)) := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨hG₁_int, ?_⟩
  let H : ℝ → ℂ := fun μ ↦ -(1 / β) * (P μ * Complex.exp (-β * μ))
  let H' : ℝ → ℂ := fun μ ↦ -(1 / β) * (G μ * Complex.exp (-β * μ)) + P μ * Complex.exp (-β * μ)
  have hH_deriv : ∀ μ : ℝ, HasDerivAt H (H' μ) μ := fun μ ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 μ := Complex.ofRealCLM.hasDerivAt
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Complex.exp (-β * (x : ℂ)))
        (-β * Complex.exp (-β * (μ : ℂ))) μ :=
      ((hid.const_mul (-β)).cexp).congr_deriv (by ring)
    refine (((hP_deriv μ).mul hexp_d).const_mul (-(1 / β))).congr_deriv ?_
    dsimp only [H']; field_simp [hβ0]; ring
  have hP_int : IntegrableOn (fun μ ↦ P μ * Complex.exp (-β * μ)) (Set.Ioi V) := hP_eq ▸ hG₁_int
  have hH'_int : IntegrableOn H' (Set.Ioi V) :=
    ((hG_lap β hβ).1.const_mul (-(1 / β))).add hP_int
  have hH_top : Tendsto H atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := V) (fun μ _ ↦ hH_deriv μ) hH'_int
      (hP_int.const_mul (-(1 / β)))
  have hH_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun μ _ ↦ hH_deriv μ) hH'_int hH_top
  have hHV : H V = 0 := by simp [H, P]
  rw [hHV, sub_zero] at hH_ftc
  dsimp only [H'] at hH_ftc
  rw [integral_add ((hG_lap β hβ).1.const_mul _) hP_int, integral_const_mul,
    (hG_lap β hβ).2, ← hP_eq] at hH_ftc
  have hpow : β⁻¹ * β ^ (-(k : ℂ)) = β ^ (-((k + 1 : ℕ) : ℂ)) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_natCast, pow_succ',
      mul_inv]
  have hsol : (∫ μ in Set.Ioi V, G₁ μ * Complex.exp (-β * μ)) =
      β⁻¹ * (β ^ (-(k : ℂ)) * F β) := by
    field_simp [hβ0] at hH_ftc ⊢; linear_combination hH_ftc
  rw [hsol, ← mul_assoc, hpow]

private lemma exists_lift_causal_primitive_add {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} {k : ℕ}
    {G : ℝ → ℂ} (hG_cont : Continuous G) (hGV : ∀ μ ≤ V, G μ = 0)
    (hG_diff : ContDiffOn ℝ k G (Set.Ioi V)) (hG_deriv : ∀ μ > V, iteratedDeriv k G μ = f μ)
    (hG_lap : ∀ β : ℂ, 0 < β.re →
      IntegrableOn (fun μ ↦ G μ * Complex.exp (-β * μ)) (Set.Ioi V) ∧
        (∫ μ in Set.Ioi V, G μ * Complex.exp (-β * μ)) = β ^ (-(k : ℂ)) * F β) (m : ℕ) :
    ∃ Gm : ℝ → ℂ, Continuous Gm ∧ (∀ μ ≤ V, Gm μ = 0) ∧
      ContDiffOn ℝ (k + m : ℕ) Gm (Set.Ioi V) ∧ (∀ μ > V, iteratedDeriv (k + m) Gm μ = f μ) ∧
      ∀ β : ℂ, 0 < β.re →
        IntegrableOn (fun μ ↦ Gm μ * Complex.exp (-β * μ)) (Set.Ioi V) ∧
          (∫ μ in Set.Ioi V, Gm μ * Complex.exp (-β * μ)) = β ^ (-((k + m : ℕ) : ℂ)) * F β := by
  induction m with
  | zero => exact ⟨G, hG_cont, hGV, hG_diff, hG_deriv, hG_lap⟩
  | succ m ih =>
    obtain ⟨Gm, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨fun μ ↦ if V < μ then ∫ u in V..μ, Gm u else 0, ?_⟩
    simpa only [Nat.add_assoc] using HasCausalInvLaplace.lift_order h1 h2 h3 h4 h5

private lemma shift_laplace_Ioi_eq {V s : ℝ} {G : ℝ → ℂ}
    (hint : IntegrableOn (fun μ ↦ G μ * Complex.exp (-(s : ℂ) * μ)) (Set.Ioi V)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) • G (V + t)) (Set.Ioi 0) ∧
      Complex.exp (-(s : ℂ) * V) * (∫ t : ℝ in Set.Ioi 0, Real.exp (-(s * t)) • G (V + t)) =
        ∫ μ in Set.Ioi V, G μ * Complex.exp (-(s : ℂ) * μ) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ V + t) (volume.restrict (Set.Ioi 0))
      (volume.restrict (Set.Ioi V)) := by
    have h := (measurePreserving_add_left volume V).restrict_preimage_emb
      (Homeomorph.addLeft V).measurableEmbedding (Set.Ioi V)
    rwa [show (fun t : ℝ ↦ V + t) ⁻¹' Set.Ioi V = Set.Ioi 0 by ext t; simp] at h
  have hcomp_int := (hmp.integrable_comp_emb (Homeomorph.addLeft V).measurableEmbedding).mpr hint
  have hcongr : ((fun μ ↦ G μ * Complex.exp (-(s : ℂ) * μ)) ∘ fun t : ℝ ↦ V + t) =
      fun t : ℝ ↦ Complex.exp (-(s : ℂ) * V) * (Real.exp (-(s * t)) • G (V + t)) := by
    ext t; dsimp only [Function.comp_apply]
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_add]
    rw [show -(s : ℂ) * ((V : ℂ) + (t : ℂ)) = -(s : ℂ) * V + -((s : ℂ) * t) by ring,
      Complex.exp_add]; ring
  rw [hcongr] at hcomp_int
  have hshift_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) • G (V + t)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hcomp_int.const_mul (Complex.exp ((s : ℂ) * V)))
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, ← Complex.exp_add, show (s : ℂ) * V + -(s : ℂ) * V = 0 by ring,
      Complex.exp_zero, one_mul]
  refine ⟨hshift_int, ?_⟩
  rw [← hmp.integral_comp (Homeomorph.addLeft V).measurableEmbedding]
  change Complex.exp (-(s : ℂ) * V) * (∫ t : ℝ in Set.Ioi 0, Real.exp (-(s * t)) • G (V + t)) =
    ∫ t : ℝ in Set.Ioi 0, ((fun μ ↦ G μ * Complex.exp (-(s : ℂ) * μ)) ∘ fun t : ℝ ↦ V + t) t
  rw [hcongr, integral_const_mul]

/-- **Uniqueness of the causal distributional inverse Laplace transform**: if both $f_1$ and $f_2$
satisfy `HasCausalInvLaplace V F`, then $f_1 = f_2$ everywhere on $\mathbb{R}$. -/
theorem HasCausalInvLaplace.unique {V : ℝ} {F : ℂ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : HasCausalInvLaplace V F f₁) (hf₂ : HasCausalInvLaplace V F f₂) :
    f₁ = f₂ := by
  obtain ⟨h1_le, k₁, G₁₀, hG₁₀_c, hG₁₀_V, hG₁₀_d, hG₁₀_it, hG₁₀_lap⟩ := hf₁
  obtain ⟨h2_le, k₂, G₂₀, hG₂₀_c, hG₂₀_V, hG₂₀_d, hG₂₀_it, hG₂₀_lap⟩ := hf₂
  obtain ⟨G₁, hG₁_c, _, _, hG₁_it, hG₁_lap⟩ :=
    exists_lift_causal_primitive_add hG₁₀_c hG₁₀_V hG₁₀_d hG₁₀_it hG₁₀_lap k₂
  obtain ⟨G₂, hG₂_c, _, _, hG₂_it, hG₂_lap⟩ :=
    exists_lift_causal_primitive_add hG₂₀_c hG₂₀_V hG₂₀_d hG₂₀_it hG₂₀_lap k₁
  rw [Nat.add_comm k₂ k₁] at hG₂_it hG₂_lap
  set k := k₁ + k₂
  have hshift_eq : ∀ s : ℝ, 1 ≤ s →
      (∫ t : ℝ in Set.Ioi 0, Real.exp (-(s * t)) • G₁ (V + t)) =
        ∫ t : ℝ in Set.Ioi 0, Real.exp (-(s * t)) • G₂ (V + t) := by
    intro s hs
    have hs_pos : 0 < ((s : ℂ)).re := by simpa using lt_of_lt_of_le zero_lt_one hs
    have h1 := shift_laplace_Ioi_eq (hG₁_lap (s : ℂ) hs_pos).1
    have h2 := shift_laplace_Ioi_eq (hG₂_lap (s : ℂ) hs_pos).1
    refine mul_left_cancel₀ (Complex.exp_ne_zero (-(s : ℂ) * V)) ?_
    rw [h1.2, h2.2, (hG₁_lap (s : ℂ) hs_pos).2, (hG₂_lap (s : ℂ) hs_pos).2]
  have h1_int1 := (shift_laplace_Ioi_eq (hG₁_lap 1 (by simp)).1).1
  have h2_int1 := (shift_laplace_Ioi_eq (hG₂_lap 1 (by simp)).1).1
  have hclm_eq : ∀ L : ℂ →L[ℝ] ℝ,
      EqOn (fun t ↦ L (G₁ (V + t))) (fun t ↦ L (G₂ (V + t))) (Set.Ioi 0) := fun L ↦ by
    refine eq_of_laplace_eq_of_continuousOn (s₀ := 1)
      ((L.continuous.comp (hG₁_c.comp (continuous_const.add continuous_id))).continuousOn)
      ((L.continuous.comp (hG₂_c.comp (continuous_const.add continuous_id))).continuousOn)
      ((L.integrable_comp h1_int1).congr (Eventually.of_forall fun t ↦ by
        simp only [map_smul, smul_eq_mul, one_mul]))
      ((L.integrable_comp h2_int1).congr (Eventually.of_forall fun t ↦ by
        simp only [map_smul, smul_eq_mul, one_mul]))
      fun s hs ↦ ?_
    have hs_pos : 0 < ((s : ℂ)).re := by simpa using zero_lt_one.trans_le hs
    have hl := congrArg L (hshift_eq s hs)
    rw [← L.integral_comp_comm (shift_laplace_Ioi_eq (hG₁_lap s hs_pos).1).1,
      ← L.integral_comp_comm (shift_laplace_Ioi_eq (hG₂_lap s hs_pos).1).1] at hl
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hl
  have hG_eq : EqOn G₁ G₂ (Set.Ioi V) := fun μ (hμ : V < μ) ↦ by
    have ht : μ - V ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hμ
    have hr := hclm_eq Complex.reCLM ht
    have hi := hclm_eq Complex.imCLM ht
    dsimp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
    rw [add_sub_cancel] at hr hi; exact Complex.ext hr hi
  ext μ; rcases le_or_gt μ V with hμ | hμ
  · rw [h1_le μ hμ, h2_le μ hμ]
  · have hev : G₁ =ᶠ[𝓝 μ] G₂ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hμ) fun y hy ↦ hG_eq hy
    rw [← hG₁_it μ hμ, ← hG₂_it μ hμ, hev.iteratedDeriv_eq k]

/-- The zero function has causal inverse Laplace transform `0` at any threshold $V \in
\mathbb{R}$. -/
@[simp]
theorem HasCausalInvLaplace.zero (V : ℝ) : HasCausalInvLaplace V 0 0 :=
  ⟨fun _ _ ↦ rfl, 0, 0, continuous_const, fun _ _ ↦ rfl, contDiffOn_const,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scalar multiplication under `HasCausalInvLaplace`. -/
theorem HasCausalInvLaplace.const_mul {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} (c : ℂ)
    (hf : HasCausalInvLaplace V F f) :
    HasCausalInvLaplace V (fun β ↦ c * F β) (fun μ ↦ c * f μ) := by
  obtain ⟨hf_le, k, G, hG_c, hG_V, hG_d, hG_it, hG_lap⟩ := hf
  refine ⟨fun μ hμ ↦ by simp [hf_le μ hμ], k, fun μ ↦ c * G μ,
    continuous_const.mul hG_c, fun μ hμ ↦ by simp [hG_V μ hμ], contDiffOn_const.mul hG_d,
    fun μ hμ ↦ by rw [iteratedDeriv_const_mul_field, hG_it μ hμ], fun β hβ ↦ ?_⟩
  have heq : (fun μ ↦ c * G μ * Complex.exp (-β * μ)) =
      fun μ ↦ c * (G μ * Complex.exp (-β * μ)) := funext fun _ ↦ by ring
  rw [heq]
  exact ⟨(hG_lap β hβ).1.const_mul c, by rw [integral_const_mul, (hG_lap β hβ).2]; ring⟩

/-- Negation under `HasCausalInvLaplace`. -/
theorem HasCausalInvLaplace.neg {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ}
    (hf : HasCausalInvLaplace V F f) :
    HasCausalInvLaplace V (fun β ↦ -F β) (fun μ ↦ -f μ) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

/-- Addition under `HasCausalInvLaplace`. -/
theorem HasCausalInvLaplace.add {V : ℝ} {F₁ F₂ : ℂ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : HasCausalInvLaplace V F₁ f₁) (hf₂ : HasCausalInvLaplace V F₂ f₂) :
    HasCausalInvLaplace V (fun β ↦ F₁ β + F₂ β) (fun μ ↦ f₁ μ + f₂ μ) := by
  obtain ⟨h1_le, k₁, G₁₀, hG₁₀_c, hG₁₀_V, hG₁₀_d, hG₁₀_it, hG₁₀_lap⟩ := hf₁
  obtain ⟨h2_le, k₂, G₂₀, hG₂₀_c, hG₂₀_V, hG₂₀_d, hG₂₀_it, hG₂₀_lap⟩ := hf₂
  obtain ⟨G₁, hG₁_c, hG₁_V, hG₁_d, hG₁_it, hG₁_lap⟩ :=
    exists_lift_causal_primitive_add hG₁₀_c hG₁₀_V hG₁₀_d hG₁₀_it hG₁₀_lap k₂
  obtain ⟨G₂, hG₂_c, hG₂_V, hG₂_d, hG₂_it, hG₂_lap⟩ :=
    exists_lift_causal_primitive_add hG₂₀_c hG₂₀_V hG₂₀_d hG₂₀_it hG₂₀_lap k₁
  rw [Nat.add_comm k₂ k₁] at hG₂_d hG₂_it hG₂_lap
  set k := k₁ + k₂
  refine ⟨fun μ hμ ↦ by simp [h1_le μ hμ, h2_le μ hμ], k, G₁ + G₂,
    hG₁_c.add hG₂_c, fun μ hμ ↦ by simp [hG₁_V μ hμ, hG₂_V μ hμ], hG₁_d.add hG₂_d,
    fun μ hμ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [iteratedDeriv_add (hG₁_d.contDiffAt (isOpen_Ioi.mem_nhds hμ))
      (hG₂_d.contDiffAt (isOpen_Ioi.mem_nhds hμ)), hG₁_it μ hμ, hG₂_it μ hμ]
  · have heq : (fun μ ↦ (G₁ + G₂) μ * Complex.exp (-β * μ)) =
        fun μ ↦ G₁ μ * Complex.exp (-β * μ) + G₂ μ * Complex.exp (-β * μ) :=
      funext fun _ ↦ add_mul _ _ _
    rw [heq]
    exact ⟨(hG₁_lap β hβ).1.add (hG₂_lap β hβ).1, by
      rw [integral_add (hG₁_lap β hβ).1 (hG₂_lap β hβ).1, (hG₁_lap β hβ).2, (hG₂_lap β hβ).2,
        mul_add]⟩

/-- Subtraction under `HasCausalInvLaplace`. -/
theorem HasCausalInvLaplace.sub {V : ℝ} {F₁ F₂ : ℂ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : HasCausalInvLaplace V F₁ f₁) (hf₂ : HasCausalInvLaplace V F₂ f₂) :
    HasCausalInvLaplace V (fun β ↦ F₁ β - F₂ β) (fun μ ↦ f₁ μ - f₂ μ) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Totalized causal inverse Laplace transform operator $\mathcal{L}_\mu^{-1}\{F\}$ with causal
threshold $V$, returning the unique function $f$ satisfying `HasCausalInvLaplace V F f` when one
exists and `0` otherwise. -/
def causalInvLaplace (V : ℝ) (F : ℂ → ℂ) (μ : ℝ) : ℂ := by
  classical
  exact if h : ∃ f, HasCausalInvLaplace V F f then Classical.choose h μ else 0

/-- Evaluation of `causalInvLaplace V F` when `HasCausalInvLaplace V F f` holds. -/
theorem HasCausalInvLaplace.causalInvLaplace_eq {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ}
    (hf : HasCausalInvLaplace V F f) :
    causalInvLaplace V F = f := by
  classical
  ext μ
  have hex : ∃ g, HasCausalInvLaplace V F g := ⟨f, hf⟩
  rw [causalInvLaplace]; split_ifs
  exact (Classical.choose_spec hex).unique hf ▸ rfl

/-- Pointwise evaluation of `causalInvLaplace V F μ` when `HasCausalInvLaplace V F f` holds. -/
theorem HasCausalInvLaplace.causalInvLaplace_apply {V : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ}
    (hf : HasCausalInvLaplace V F f) (μ : ℝ) :
    causalInvLaplace V F μ = f μ :=
  congrFun hf.causalInvLaplace_eq μ

/-- `causalInvLaplace V F μ` vanishes for all $\mu \le V$. -/
theorem causalInvLaplace_of_le {V : ℝ} (F : ℂ → ℂ) {μ : ℝ} (hμ : μ ≤ V) :
    causalInvLaplace V F μ = 0 := by
  classical
  rw [causalInvLaplace]; split_ifs with hex
  · exact (Classical.choose_spec hex).1 μ hμ
  · rfl

@[simp, grind =]
theorem causalInvLaplace_self (V : ℝ) (F : ℂ → ℂ) : causalInvLaplace V F V = 0 :=
  causalInvLaplace_of_le F le_rfl

@[simp, grind =]
theorem causalInvLaplace_zero (V μ : ℝ) : causalInvLaplace V 0 μ = 0 :=
  (HasCausalInvLaplace.zero V).causalInvLaplace_apply μ

/-- Unconditional complex-scalar homogeneity of `causalInvLaplace`. -/
@[simp]
theorem causalInvLaplace_const_mul (V : ℝ) (c : ℂ) (F : ℂ → ℂ) (μ : ℝ) :
    causalInvLaplace V (fun β ↦ c * F β) μ = c * causalInvLaplace V F μ := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]; exact (HasCausalInvLaplace.zero V).causalInvLaplace_apply μ
  · by_cases hex : ∃ f, HasCausalInvLaplace V F f
    · obtain ⟨f, hf⟩ := hex
      rw [hf.causalInvLaplace_apply, (hf.const_mul c).causalInvLaplace_apply]
    · have hex' : ¬ ∃ g, HasCausalInvLaplace V (fun β ↦ c * F β) g := by
        rintro ⟨g, hg⟩; refine hex ⟨fun x ↦ c⁻¹ * g x, ?_⟩
        simpa [inv_mul_cancel_left₀ hc] using hg.const_mul c⁻¹
      simp [causalInvLaplace, hex, hex']

/-- Additivity of `causalInvLaplace` on causal Laplace-invertible functions. -/
theorem causalInvLaplace_add {V : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : ∃ f₁, HasCausalInvLaplace V F₁ f₁) (h₂ : ∃ f₂, HasCausalInvLaplace V F₂ f₂) (μ : ℝ) :
    causalInvLaplace V (fun β ↦ F₁ β + F₂ β) μ =
      causalInvLaplace V F₁ μ + causalInvLaplace V F₂ μ := by
  obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
  rw [hf₁.causalInvLaplace_apply, hf₂.causalInvLaplace_apply, (hf₁.add hf₂).causalInvLaplace_apply]

/-- Subtractivity of `causalInvLaplace` on causal Laplace-invertible functions. -/
theorem causalInvLaplace_sub {V : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : ∃ f₁, HasCausalInvLaplace V F₁ f₁) (h₂ : ∃ f₂, HasCausalInvLaplace V F₂ f₂) (μ : ℝ) :
    causalInvLaplace V (fun β ↦ F₁ β - F₂ β) μ =
      causalInvLaplace V F₁ μ - causalInvLaplace V F₂ μ := by
  obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
  rw [hf₁.causalInvLaplace_apply, hf₂.causalInvLaplace_apply, (hf₁.sub hf₂).causalInvLaplace_apply]

/-! ### The Bessel--Laplace Kernel and Distributional Bessel--Exponential Inversion -/

/-- Causal Bessel--Laplace kernel $K_{a, \nu}(t) = (t / a)^{\nu / 2} J_\nu(2 \sqrt{a t})$ for
$t > 0$, vanishing for $t \le 0$. -/
def besselLaplaceKernel (a ν t : ℝ) : ℝ :=
  if 0 < t then (t / a) ^ (ν / 2) * Real.besselJ ν (2 * Real.sqrt (a * t)) else 0

theorem besselLaplaceKernel_def (a ν t : ℝ) :
    besselLaplaceKernel a ν t =
      if 0 < t then (t / a) ^ (ν / 2) * Real.besselJ ν (2 * Real.sqrt (a * t)) else 0 := by rfl

@[simp, grind =]
theorem besselLaplaceKernel_of_pos {a ν t : ℝ} (ht : 0 < t) :
    besselLaplaceKernel a ν t = (t / a) ^ (ν / 2) * Real.besselJ ν (2 * Real.sqrt (a * t)) := by
  simp [besselLaplaceKernel, ht]

@[simp, grind =]
theorem besselLaplaceKernel_of_nonpos {a ν t : ℝ} (ht : t ≤ 0) :
    besselLaplaceKernel a ν t = 0 := by
  simp [besselLaplaceKernel, not_lt.mpr ht]

/-- On $(0, \infty)$ with $a > 0$, `besselLaplaceKernel a ν t` factors as
$t^\nu \mathrm{Re}\,{}_0\tilde{F}_1(; \nu + 1; -a t)$. -/
theorem besselLaplaceKernel_eq_rpow_mul_regularizedHGFun {a ν t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    besselLaplaceKernel a ν t =
      t ^ ν * (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a * t : ℝ) : ℂ))).re := by
  rw [besselLaplaceKernel_of_pos ht, Real.besselJ_eq_rpow_mul,
    mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt (by positivity : 0 ≤ a * t), ← mul_assoc]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      ← Real.mul_rpow (by positivity) (by positivity),
      show t / a * (a * t) = t ^ 2 by field_simp [ha.ne'],
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    congr 1; push_cast; ring
  · congr 2
    · exact congrArg Singleton.singleton (by push_cast; ring)
    · push_cast; rfl

private lemma besselLaplaceKernel_eq_besselJOrderReduced {a ν t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    besselLaplaceKernel a ν t = t ^ ν * Real.besselJOrderReduced ν (4 * a * t) := by
  rw [besselLaplaceKernel_eq_rpow_mul_regularizedHGFun ha ht, Real.besselJOrderReduced_def]
  congr 3; push_cast; ring

/-- Smoothness (`C^∞`) of `besselLaplaceKernel a ν` on $(0, \infty)$ for $a > 0$ and all
$\nu \in \mathbb{R}$. -/
theorem contDiffOn_besselLaplaceKernel {a : ℝ} (ha : 0 < a) (ν : ℝ) :
    ContDiffOn ℝ ∞ (besselLaplaceKernel a ν) (Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ ν) (Set.Ioi 0) := fun t (ht : 0 < t) ↦
    (contDiffAt_id.rpow_const_of_ne ht.ne').contDiffWithinAt
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.besselJOrderReduced ν (4 * a * t)) (Set.Ioi 0) :=
    ((Real.contDiff_besselJOrderReduced ν).comp (contDiff_const.mul contDiff_id)).contDiffOn
  exact (h1.mul h2).congr fun t (ht : 0 < t) ↦ besselLaplaceKernel_eq_besselJOrderReduced ha ht

/-- Order-lowering derivative ladder $\frac{\mathrm{d}}{\mathrm{d}t} K_{a, \nu + 1}(t) =
K_{a, \nu}(t)$ for $a > 0$, $t > 0$, and arbitrary $\nu \in \mathbb{R}$. -/
theorem hasDerivAt_besselLaplaceKernel {a : ℝ} (ha : 0 < a) (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselLaplaceKernel a (ν + 1)) (besselLaplaceKernel a ν t) t := by
  let w : ℝ → ℝ := fun u ↦ 2 * Real.sqrt (a * u)
  have hw_eq : ∀ (μ' : ℝ) {u : ℝ}, 0 < u →
      (u / a) ^ (μ' / 2) = ((2 * a) ^ μ')⁻¹ * (w u) ^ μ' := fun μ' {u} hu ↦ by
    have hbase : w u = (2 * a) * (u / a) ^ ((1 : ℝ) / 2) := by
      dsimp only [w]; rw [← Real.sqrt_eq_rpow,
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (a * u)),
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * a * Real.sqrt (u / a))]
      congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [ha.ne']
    rw [hbase, Real.mul_rpow (x := 2 * a) (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div, inv_mul_cancel_left₀ (by positivity)]
  have hev : besselLaplaceKernel a (ν + 1) =ᶠ[𝓝 t]
      fun u : ℝ ↦ ((2 * a) ^ (ν + 1))⁻¹ * ((w u) ^ (ν + 1) * Real.besselJ (ν + 1) (w u)) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    rw [besselLaplaceKernel_of_pos hu, hw_eq (ν + 1) hu, mul_assoc]
  have hwt : 0 < w t := by dsimp only [w]; positivity
  have hd_w : HasDerivAt w (2 * a / w t) t := by
    refine ((((hasDerivAt_id' t).const_mul a).sqrt (by positivity)).const_mul 2).congr_deriv ?_
    dsimp only [w]; rw [mul_one]; field_simp [(Real.sqrt_pos.mpr (mul_pos ha ht)).ne']
  refine ((((Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one ν hwt).comp t hd_w).const_mul
    (((2 * a) ^ (ν + 1))⁻¹)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [besselLaplaceKernel_of_pos ht, hw_eq ν ht, Real.rpow_add_one (by positivity : 2 * a ≠ 0) ν,
    Real.rpow_add_one hwt.ne' ν]
  have h2a_ne : (2 * a) ^ ν ≠ 0 := by positivity
  dsimp only [w]; field_simp [ha.ne', hwt.ne', h2a_ne]

/-- Pointwise `deriv` form of `hasDerivAt_besselLaplaceKernel` on $(0, \infty)$. -/
theorem deriv_besselLaplaceKernel {a : ℝ} (ha : 0 < a) (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (besselLaplaceKernel a (ν + 1)) t = besselLaplaceKernel a ν t :=
  (hasDerivAt_besselLaplaceKernel ha ν ht).deriv

/-- Iterated-derivative ladder $(\mathrm{d}^k / \mathrm{d}t^k) K_{a, \nu + k}(t) = K_{a, \nu}(t)$
for all $k \in \mathbb{N}$, $a > 0$, $t > 0$, and $\nu \in \mathbb{R}$. -/
theorem iteratedDeriv_besselLaplaceKernel {a : ℝ} (ha : 0 < a) (ν : ℝ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    iteratedDeriv k (besselLaplaceKernel a (ν + k)) t = besselLaplaceKernel a ν t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : deriv (besselLaplaceKernel a (ν + ((k + 1 : ℕ) : ℝ))) =ᶠ[𝓝 t]
        besselLaplaceKernel a (ν + k) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      rw [show ν + ((k + 1 : ℕ) : ℝ) = (ν + k) + 1 by push_cast; ring]
      exact deriv_besselLaplaceKernel ha (ν + k) hu
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k, ih]

/-- Global continuity of `besselLaplaceKernel a ν` on $\mathbb{R}$ whenever $a > 0$ and
$\nu > 0$. -/
theorem continuous_besselLaplaceKernel {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    Continuous (besselLaplaceKernel a ν) := by
  have heq : besselLaplaceKernel a ν =
      fun t : ℝ ↦ (max t 0) ^ ν * Real.besselJOrderReduced ν (4 * a * t) := by
    ext t; rcases lt_or_ge 0 t with ht | ht
    · rw [max_eq_left ht.le, besselLaplaceKernel_eq_besselJOrderReduced ha ht]
    · rw [max_eq_right ht, besselLaplaceKernel_of_nonpos ht, Real.zero_rpow hν.ne', zero_mul]
  rw [heq]
  exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hν.le).mul
    ((Real.contDiff_besselJOrderReduced ν).continuous.comp (continuous_const.mul continuous_id))

/-- Classical forward Laplace transform of `besselLaplaceKernel a ν` on $(0, \infty)$ for $a > 0$,
$\nu > -1$, and $\mathrm{Re}\,\beta > 0$:
$\int_0^\infty K_{a, \nu}(t) \mathrm{e}^{-\beta t}\,\mathrm{d}t =
\beta^{-(\nu + 1)} \mathrm{e}^{-a / \beta}$. -/
theorem integral_besselLaplaceKernel_mul_exp {a ν : ℝ} {β : ℂ} (ha : 0 < a) (hν : -1 < ν)
    (hβ : 0 < β.re) :
    (∫ t : ℝ in Set.Ioi 0, (besselLaplaceKernel a ν t : ℂ) * Complex.exp (-β * t)) =
      β ^ (-((ν : ℂ) + 1)) * Complex.exp (-(a : ℂ) / β) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let c : ℕ → ℂ := fun n ↦
    (-(a : ℂ)) ^ n / ((n.factorial : ℂ) * Complex.Gamma ((ν : ℂ) + 1 + n))
  let F : ℕ → ℝ → ℂ := fun n t ↦
    c n * ((t : ℂ) ^ (((ν : ℂ) + 1 + n) - 1) * Complex.exp (-β * (t : ℂ)))
  have hF_norm_ae : ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      ‖F n t‖ = ‖c n‖ * (t ^ ((ν + 1 + (n : ℝ)) - 1) * Real.exp (-(β.re * t))) := fun n t ht ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    have hre1 : (((ν : ℂ) + 1 + n) - 1).re = (ν + 1 + (n : ℝ)) - 1 := by simp
    have hre2 : (-β * (t : ℂ)).re = -(β.re * t) := by simp [mul_comm]
    rw [hre1, hre2]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ ((ν + 1 + (n : ℝ)) - 1) *
        Real.exp (-(β.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (s := (ν + 1 + n) - 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos hβ)
        (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (F n) μ :=
      ContinuousOn.aestronglyMeasurable (continuousOn_const.mul
        ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
          fun t (ht : 0 < t) ↦ Or.inl (by simpa using ht)).mul (by fun_prop))) measurableSet_Ioi
    refine (hrpow.const_mul ‖c n‖).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [hF_norm_ae n t ht]
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ := by
    have hnorm_eq : ∀ n : ℕ, (∫ t, ‖F n t‖ ∂μ) =
        (1 / β.re) ^ (ν + 1) * ((a / β.re) ^ n / (n.factorial : ℝ)) := fun n ↦ by
      have hn_pos : 0 < ν + 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hΓ_pos : 0 < Real.Gamma (ν + 1 + (n : ℝ)) := Real.Gamma_pos_of_pos hn_pos
      have hc_norm : ‖c n‖ = a ^ n / ((n.factorial : ℝ) * Real.Gamma (ν + 1 + (n : ℝ))) := by
        dsimp only [c]
        rw [show (ν : ℂ) + 1 + n = ((ν + 1 + (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_ofReal, norm_div, norm_pow, norm_neg, Complex.norm_of_nonneg ha.le,
          norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg hΓ_pos.le]
      have hcongr : (∫ t, ‖F n t‖ ∂μ) =
          ‖c n‖ * ∫ t : ℝ in Set.Ioi 0, t ^ ((ν + 1 + (n : ℝ)) - 1) * Real.exp (-(β.re * t)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ hF_norm_ae n t ht
      rw [hcongr, hc_norm, Real.integral_rpow_mul_exp_neg_mul_Ioi hn_pos hβ,
        Real.rpow_add (one_div_pos.mpr hβ), Real.rpow_natCast]
      have hpow_div : a ^ n * (1 / β.re) ^ n = (a / β.re) ^ n := by rw [← mul_pow, mul_one_div]
      field_simp [hΓ_pos.ne', (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℝ) ≠ 0)]
      linear_combination (1 / β.re) ^ (ν + 1) * hpow_div
    simp_rw [hnorm_eq]
    exact (Real.summable_pow_div_factorial (a / β.re)).mul_left ((1 / β.re) ^ (ν + 1))
  have hhasSum_int := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have hpt : ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, F n t) = (besselLaplaceKernel a ν t : ℂ) * Complex.exp (-β * t) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hhg_eq : ((Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a * t : ℝ) : ℂ))).re : ℂ) =
        Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a * t : ℝ) : ℂ)) := by
      refine Complex.ext (Complex.ofReal_re _) ?_
      rw [Complex.ofReal_im,
        show -((a * t : ℝ) : ℂ) = ((-(a * t) : ℝ) : ℂ) by push_cast; ring,
        show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.regularizedHGFun_zero_singleton_ofReal_im]
    have hker : (besselLaplaceKernel a ν t : ℂ) =
        (t : ℂ) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a * t : ℝ) : ℂ)) := by
      rw [besselLaplaceKernel_eq_rpow_mul_regularizedHGFun ha ht, Complex.ofReal_mul,
        Complex.ofReal_cpow ht.le, hhg_eq]
    refine HasSum.tsum_eq ?_
    rw [hker]
    refine (((Complex.hasSum_regularizedHGFun (a := 0) (b := {(ν : ℂ) + 1}) (by simp)
      (-((a * t : ℝ) : ℂ))).mul_left ((t : ℂ) ^ (ν : ℂ))).mul_right
      (Complex.exp (-β * t))).congr_fun fun n ↦ ?_
    dsimp only [F, c]
    rw [Complex.regularizedHGFunCoeff_zero_singleton,
      show (((ν : ℂ) + 1 + n) - 1) = (ν : ℂ) + n by ring,
      Complex.cpow_add _ _ ht0, Complex.cpow_natCast,
      show (-((a * t : ℝ) : ℂ)) ^ n = (-(a : ℂ)) ^ n * (t : ℂ) ^ n by
        rw [show (-((a * t : ℝ) : ℂ)) = (-(a : ℂ)) * (t : ℂ) by push_cast; ring, mul_pow]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ hpt t ht] at hhasSum_int
  refine hhasSum_int.unique ?_
  have hterm_eq : ∀ n : ℕ, (∫ t, F n t ∂μ) =
      β ^ (-((ν : ℂ) + 1)) * ((-(a : ℂ) / β) ^ n / (n.factorial : ℂ)) := fun n ↦ by
    have hs_re : 0 < ((ν : ℂ) + 1 + n).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hΓ_ne : Complex.Gamma ((ν : ℂ) + 1 + n) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_re
    dsimp only [F, μ]
    rw [integral_const_mul, LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hs_re hβ]
    dsimp only [c]
    rw [show -((ν : ℂ) + 1 + n) = -((ν : ℂ) + 1) + -(n : ℂ) by ring,
      Complex.cpow_add _ _ hβ0, Complex.cpow_neg β (n : ℂ), Complex.cpow_natCast,
      div_pow]
    field_simp [hβ0, hΓ_ne, (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)]
  simp_rw [hterm_eq]
  have hexp_sum : HasSum (fun n : ℕ ↦ (-(a : ℂ) / β) ^ n / (n.factorial : ℂ))
      (Complex.exp (-(a : ℂ) / β)) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (-(a : ℂ) / β)
  exact hexp_sum.mul_left (β ^ (-((ν : ℂ) + 1)))

/-- Classical Laplace-transform integrability of `besselLaplaceKernel a ν` on $(0, \infty)$ for
$a > 0$, $\nu > -1$, and $\mathrm{Re}\,\beta > 0$. -/
theorem integrableOn_besselLaplaceKernel_mul_exp {a ν : ℝ} {β : ℂ} (ha : 0 < a) (hν : -1 < ν)
    (hβ : 0 < β.re) :
    IntegrableOn (fun t : ℝ ↦ (besselLaplaceKernel a ν t : ℂ) * Complex.exp (-β * t))
      (Set.Ioi 0) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_besselLaplaceKernel_mul_exp ha hν hβ]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hβ0]; exact Complex.exp_ne_zero _

/-- Causal distributional inverse Laplace transform of $\beta^{-(\nu + 1)}
\mathrm{e}^{-a / \beta - \beta V}$ for $a > 0$, $V \in \mathbb{R}$, and **arbitrary** real order
$\nu \in \mathbb{R}$ (including $\nu \le -1$). -/
theorem hasCausalInvLaplace_besselLaplaceKernel {a : ℝ} (ha : 0 < a) (ν V : ℝ) :
    HasCausalInvLaplace V
      (fun β : ℂ ↦ β ^ (-((ν : ℂ) + 1)) * Complex.exp (-(a : ℂ) / β - β * V))
      (fun μ : ℝ ↦ (besselLaplaceKernel a ν (μ - V) : ℂ)) := by
  let k : ℕ := ⌈max 0 (-ν)⌉₊ + 1
  have hνk_pos : 0 < ν + (k : ℝ) := by
    have hk_ge : -ν ≤ (⌈max 0 (-ν)⌉₊ : ℝ) := (le_max_right 0 (-ν)).trans (Nat.le_ceil _)
    dsimp only [k]; push_cast; linarith
  let G : ℝ → ℂ := fun μ ↦ (besselLaplaceKernel a (ν + k) (μ - V) : ℂ)
  refine ⟨fun μ hμ ↦ by simp [besselLaplaceKernel_of_nonpos (sub_nonpos.mpr hμ)],
    k, G, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp
      ((continuous_besselLaplaceKernel ha hνk_pos).comp (continuous_id.sub continuous_const))
  · intro μ hμ; dsimp only [G]
    rw [besselLaplaceKernel_of_nonpos (sub_nonpos.mpr hμ), Complex.ofReal_zero]
  · have hsub : MapsTo (fun μ : ℝ ↦ μ - V) (Set.Ioi V) (Set.Ioi 0) :=
      fun μ (hμ : V < μ) ↦ sub_pos.mpr hμ
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((contDiffOn_besselLaplaceKernel ha (ν + k)).comp
        (contDiff_id.sub contDiff_const).contDiffOn hsub).of_le (by simp))
  · have hit : ∀ (m : ℕ) (μ' : ℝ), ∀ x > V,
        iteratedDeriv m (fun y : ℝ ↦ (besselLaplaceKernel a (μ' + m) (y - V) : ℂ)) x =
          (besselLaplaceKernel a μ' (x - V) : ℂ) := by
      intro m
      induction m with
      | zero => intro μ' x _; simp
      | succ m ih =>
        intro μ' x hx
        have hev : deriv (fun y : ℝ ↦
            (besselLaplaceKernel a (μ' + ((m + 1 : ℕ) : ℝ)) (y - V) : ℂ)) =ᶠ[𝓝 x]
            fun y : ℝ ↦ (besselLaplaceKernel a (μ' + m) (y - V) : ℂ) := by
          filter_upwards [eventually_gt_nhds hx] with y hy
          have hd_sub : HasDerivAt (fun z : ℝ ↦ z - V) 1 y := (hasDerivAt_id' y).sub_const V
          have hd_real : HasDerivAt (besselLaplaceKernel a ((μ' + m) + 1) ∘ fun z : ℝ ↦ z - V)
              (besselLaplaceKernel a (μ' + m) (y - V)) y :=
            ((hasDerivAt_besselLaplaceKernel ha (μ' + m) (sub_pos.mpr hy)).comp y
              hd_sub).congr_deriv (mul_one _)
          rw [show μ' + ((m + 1 : ℕ) : ℝ) = (μ' + m) + 1 by push_cast; ring]
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd_real).deriv
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, ih μ' x hx]
    exact fun μ hμ ↦ hit k ν μ hμ
  · intro β hβ
    have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    have hmp : MeasurePreserving (fun t : ℝ ↦ t + V) (volume.restrict (Set.Ioi 0))
        (volume.restrict (Set.Ioi V)) := by
      have h := (measurePreserving_add_right volume V).restrict_preimage_emb
        (Homeomorph.addRight V).measurableEmbedding (Set.Ioi V)
      rwa [show (fun t : ℝ ↦ t + V) ⁻¹' Set.Ioi V = Set.Ioi 0 by ext t; simp] at h
    have hker_int := integrableOn_besselLaplaceKernel_mul_exp ha (by linarith : -1 < ν + k) hβ
    have hcomp : ((fun μ ↦ G μ * Complex.exp (-β * μ)) ∘ fun t : ℝ ↦ t + V) =
        fun t : ℝ ↦ Complex.exp (-β * V) *
          ((besselLaplaceKernel a (ν + k) t : ℂ) * Complex.exp (-β * t)) := by
      ext t; dsimp only [Function.comp_apply, G]
      rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    have hint : IntegrableOn (fun μ ↦ G μ * Complex.exp (-β * μ)) (Set.Ioi V) :=
      (hmp.integrable_comp_emb (Homeomorph.addRight V).measurableEmbedding).mp
        (hcomp ▸ hker_int.const_mul _)
    refine ⟨hint, ?_⟩
    rw [← hmp.integral_comp (Homeomorph.addRight V).measurableEmbedding]
    change (∫ t : ℝ in Set.Ioi 0,
        ((fun μ ↦ G μ * Complex.exp (-β * μ)) ∘ fun t : ℝ ↦ t + V) t) = _
    rw [hcomp, integral_const_mul,
      integral_besselLaplaceKernel_mul_exp ha (by linarith : -1 < ν + k) hβ,
      show -(((ν + (k : ℝ) : ℝ) : ℂ) + 1) = -(k : ℂ) + -((ν : ℂ) + 1) by push_cast; ring,
      Complex.cpow_add _ _ hβ0]
    calc Complex.exp (-β * V) * (β ^ (-(k : ℂ)) * β ^ (-((ν : ℂ) + 1)) *
            Complex.exp (-(a : ℂ) / β))
        = β ^ (-(k : ℂ)) * (β ^ (-((ν : ℂ) + 1)) *
            (Complex.exp (-β * V) * Complex.exp (-(a : ℂ) / β))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 3; ring

/-- Evaluation of `causalInvLaplace` on $\beta^{-(\nu + 1)} \mathrm{e}^{-a / \beta - \beta V}$ for
$a > 0$ and arbitrary $\nu, V \in \mathbb{R}$. -/
theorem causalInvLaplace_besselLaplaceKernel {a : ℝ} (ha : 0 < a) (ν V μ : ℝ) :
    causalInvLaplace V (fun β : ℂ ↦ β ^ (-((ν : ℂ) + 1)) * Complex.exp (-(a : ℂ) / β - β * V)) μ =
      (besselLaplaceKernel a ν (μ - V) : ℂ) :=
  (hasCausalInvLaplace_besselLaplaceKernel ha ν V).causalInvLaplace_apply μ

/-- **Causal Bessel--Exponential Inverse Laplace Identity**: for all dimensions
$d \in \mathbb{N}$, all real shift parameters $\xi \in \mathbb{R}$ (including $\xi \in \{1, 0, -1,
-2\}$), $m > 0$, $\hbar > 0$, $\mathbf{s} \ne 0$ in $\mathbb{R}^d$, and $V \in \mathbb{R}$, the
causal distributional inverse Laplace transform of
$\beta^{-(d / 2 + \xi)} \mathrm{e}^{-m \|\mathbf{s}\|^2 / (2 \hbar^2 \beta) - \beta V}$ is
$(2 \hbar^2 (\mu - V) / (m \|\mathbf{s}\|^2))^{(d / 2 + \xi - 1) / 2}
J_{d / 2 + \xi - 1}(\sqrt{2 m (\mu - V)} \|\mathbf{s}\| / \hbar)$ for $\mu > V$ and $0$ for
$\mu \le V$. -/
theorem hasCausalInvLaplace_bessel (d : ℕ) (ξ : ℝ) {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (V : ℝ) :
    HasCausalInvLaplace V
      (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 + ξ)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * V))
      (fun μ : ℝ ↦
        if V < μ then
          (((2 * ħ ^ 2 * (μ - V) / (m * ‖s‖ ^ 2)) ^ (((d : ℝ) / 2 + ξ - 1) / 2) *
            Real.besselJ ((d : ℝ) / 2 + ξ - 1)
              (Real.sqrt (2 * m * (μ - V)) * ‖s‖ / ħ) : ℝ) : ℂ)
        else 0) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  let a : ℝ := m * ‖s‖ ^ 2 / (2 * ħ ^ 2)
  have ha : 0 < a := by positivity
  let ν : ℝ := (d : ℝ) / 2 + ξ - 1
  have hmain := hasCausalInvLaplace_besselLaplaceKernel ha ν V
  have hF_eq : (fun β : ℂ ↦ β ^ (-((ν : ℂ) + 1)) * Complex.exp (-(a : ℂ) / β - β * V)) =
      fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 + ξ)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * V) := by
    ext β; dsimp only [a, ν]; congr 2; push_cast; ring
  have hf_eq : (fun μ : ℝ ↦ (besselLaplaceKernel a ν (μ - V) : ℂ)) =
      fun μ : ℝ ↦
        if V < μ then
          (((2 * ħ ^ 2 * (μ - V) / (m * ‖s‖ ^ 2)) ^ (((d : ℝ) / 2 + ξ - 1) / 2) *
            Real.besselJ ((d : ℝ) / 2 + ξ - 1)
              (Real.sqrt (2 * m * (μ - V)) * ‖s‖ / ħ) : ℝ) : ℂ)
        else 0 := by
    ext μ; split_ifs with hμ
    · have ht : 0 < μ - V := sub_pos.mpr hμ
      rw [besselLaplaceKernel_of_pos ht]; congr 1; dsimp only [a, ν]
      have hrat : (μ - V) / (m * ‖s‖ ^ 2 / (2 * ħ ^ 2)) =
          2 * ħ ^ 2 * (μ - V) / (m * ‖s‖ ^ 2) := by field_simp [hm.ne', hħ.ne', hs_pos.ne']
      have harg : 2 * Real.sqrt (m * ‖s‖ ^ 2 / (2 * ħ ^ 2) * (μ - V)) =
          Real.sqrt (2 * m * (μ - V)) * ‖s‖ / ħ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt _),
          ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt _ * ‖s‖ / ħ)]
        congr 1
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hħ.ne']
      rw [hrat, harg]
    · rw [besselLaplaceKernel_of_nonpos (sub_nonpos.mpr (not_lt.mp hμ)), Complex.ofReal_zero]
  rwa [hF_eq, hf_eq] at hmain

/-- Pointwise evaluation of `causalInvLaplace` on the shifted Bessel--exponential Laplace kernel
across all $d \in \mathbb{N}$
and $\xi \in \mathbb{R}$. -/
theorem causalInvLaplace_bessel (d : ℕ) (ξ : ℝ) {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (V μ : ℝ) :
    causalInvLaplace V
      (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 + ξ)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * V)) μ =
      if V < μ then
        (((2 * ħ ^ 2 * (μ - V) / (m * ‖s‖ ^ 2)) ^ (((d : ℝ) / 2 + ξ - 1) / 2) *
          Real.besselJ ((d : ℝ) / 2 + ξ - 1)
            (Real.sqrt (2 * m * (μ - V)) * ‖s‖ / ħ) : ℝ) : ℂ)
      else 0 :=
  (hasCausalInvLaplace_bessel d ξ hm hħ hs V).causalInvLaplace_apply μ

/-- Dirac-measure convolution sifting identity $\int_{[0, \mu]} g(\mu - x)\,\mathrm{d}\delta_V(x) =
g(\mu - V)$ for any $g : \mathbb{R} \to \mathbb{C}$ and $0 \le V \le \mu$. -/
theorem setIntegral_Icc_dirac_sub {V μ : ℝ} (g : ℝ → ℂ) (hV : 0 ≤ V) (hVμ : V ≤ μ) :
    (∫ x in Set.Icc 0 μ, g (μ - x) ∂Measure.dirac V) = g (μ - V) := by
  classical
  rw [setIntegral_dirac]
  simp [hV, hVμ]


end Papers.arxiv_2402_02206

end
