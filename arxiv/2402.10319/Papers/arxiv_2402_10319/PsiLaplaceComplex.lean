module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10319.PsiAbsCont
public import Papers.arxiv_2402_10319.PsiLaplace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex-Frequency and $AC_\psi^n$ Formulation of Lemma 7

Formalizes the full complex-frequency ($s \in \mathbb{C}$) and $AC_\psi^n[a, b]$
($f \in AC_\psi^n[a, b]$ for every $b > a$) $\psi$-exponential-order formulation of Lemma 7
from Wanassi and Torres (`arXiv:2402.10319v1`, Section 2, Eq. (6)):

- `PsiLaplaceIntegrableComplex`: complex Bochner integrability predicate for the generalized
  $\psi$-Laplace transform on $(a, \infty)$.
- `psiLaplaceIntegrableComplex_of_continuousOn_isPsiExpOrder` and
  `psiLaplaceIntegrableComplex_psiDeriv_of_isAbsContOn_isPsiExpOrder`: $\psi$-exponential order
  implies complex $\psi$-Laplace integrability in the half-plane $\mathrm{Re}(s) > c$.
- `psiLaplaceTransform_psiRiemannLiouvilleIntegral`: complex $\psi$-Laplace transform of
  $I_{a^+}^{\gamma, \psi} f$ for $\mathrm{Re}(s) > 0$.
- `psiLaplaceTransform_psiDeriv_of_isAbsContOn`: integration by parts (via Fubini) for
  $g \in AC[a, b]$ ($\forall b > a$) and $\mathrm{Re}(s) > 0$.
- `psiLaplaceTransform_psiCaputoDeriv` and
  `realPsiLaplaceTransform_psiCaputoDeriv_of_isPsiAbsContOn`:
  full Lemma 7 for complex $s$, $f \in AC_\psi^n[a, b]$ ($\forall b > a$), and $\psi$-exponential
  order.

## Main declarations

- `Papers.arxiv_2402_10319.PsiLaplaceIntegrableComplex`
- `Papers.arxiv_2402_10319.psiLaplaceIntegrableComplex_of_continuousOn_isPsiExpOrder`
- `Papers.arxiv_2402_10319.psiLaplaceIntegrableComplex_psiDeriv_of_isAbsContOn_isPsiExpOrder`
- `Papers.arxiv_2402_10319.psiLaplaceTransform_psiRiemannLiouvilleIntegral`
- `Papers.arxiv_2402_10319.psiLaplaceTransform_psiDeriv_of_isAbsContOn`
- `Papers.arxiv_2402_10319.psiLaplaceTransform_iteratedPsiDeriv_of_isPsiAbsContOn`
- `Papers.arxiv_2402_10319.psiLaplaceTransform_psiCaputoDeriv_of_integrable`
- `Papers.arxiv_2402_10319.psiLaplaceTransform_psiCaputoDeriv`
- `Papers.arxiv_2402_10319.realPsiLaplaceTransform_psiCaputoDeriv_of_isPsiAbsContOn`
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_10319

section ChangeOfVariablesHelpers

private lemma IsPsiScaleOnIci.image_sub_Ioi' {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) :
    (fun t ↦ ψ t - ψ a) '' Ioi a = Ioi 0 := by
  ext u; constructor
  · rintro ⟨t, ht, rfl⟩
    exact sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self ht) ht)
  · intro hu
    refine ⟨psiShiftInv a ψ u, hψ.mapsTo_psiShiftInv_Ioi hu, ?_⟩
    dsimp only
    rw [hψ.apply_psiShiftInv (mem_Ioi.mp hu).le, add_sub_cancel_right]

private lemma IsPsiScaleOnIci.hasDerivWithinAt_sub' {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) {s : Set ℝ} (hs : s ⊆ Ioi a) :
    ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ ψ τ - ψ a) (deriv ψ t) s t := fun _ ht ↦
  ((hψ.hasDerivAt (hs ht)).sub_const (ψ a)).hasDerivWithinAt

private lemma IsPsiScaleOnIci.injOn_sub' {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci a ψ) {s : Set ℝ} (hs : s ⊆ Ioi a) :
    InjOn (fun τ ↦ ψ τ - ψ a) s := fun _ ht₁ _ ht₂ h ↦
  hψ.strictMonoOn.injOn (Ioi_subset_Ici_self (hs ht₁)) (Ioi_subset_Ici_self (hs ht₂))
    (sub_left_inj.mp h)

private lemma IsPsiScaleOnIci.integral_Ioi_eq_psi_sub' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) (g : ℝ → E) :
    ∫ u in Ioi 0, g u = ∫ t in Ioi a, deriv ψ t • g (ψ t - ψ a) := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (hψ.hasDerivWithinAt_sub' Subset.rfl) (hψ.injOn_sub' Subset.rfl) g
  rw [hψ.image_sub_Ioi'] at hcov
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos (hψ.deriv_pos ht)]

private lemma integral_Ioo_zero_eq_psi_shift' {ψ : ℝ → ℝ} {a u : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hu : 0 < u) (G : ℝ → ℝ) :
    ∫ v in Ioo (0 : ℝ) u, G v =
      ∫ τ in Ioo a (psiShiftInv a ψ u), deriv ψ τ * G (ψ τ - ψ a) := by
  let t := psiShiftInv a ψ u
  let φ : ℝ → ℝ := fun τ ↦ ψ τ - ψ a
  have ht : a < t := hψ.mapsTo_psiShiftInv_Ioi hu
  have hφ_deriv : ∀ τ ∈ Ioo a t, HasDerivWithinAt φ (deriv ψ τ) (Ioo a t) τ := fun τ hτ ↦
    ((hψ.hasDerivAt hτ.1).sub_const (ψ a)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo a t) := fun τ₁ hτ₁ τ₂ hτ₂ h ↦
    hψ.strictMonoOn.injOn (Ioi_subset_Ici_self hτ₁.1) (Ioi_subset_Ici_self hτ₂.1)
      (sub_left_inj.mp h)
  have himg : φ '' Ioo a t = Ioo 0 u := by
    ext v; constructor
    · rintro ⟨τ, hτ, rfl⟩
      have h1 : ψ a < ψ τ := hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self hτ.1) hτ.1
      have h2 : ψ τ < ψ t :=
        hψ.strictMonoOn (Ioi_subset_Ici_self hτ.1) (Ioi_subset_Ici_self ht) hτ.2
      rw [hψ.apply_psiShiftInv hu.le] at h2
      exact ⟨by linarith, by linarith⟩
    · intro hv
      let τ := psiShiftInv a ψ v
      have hτa : a < τ := hψ.mapsTo_psiShiftInv_Ioi hv.1
      have hψτ : ψ τ = v + ψ a := hψ.apply_psiShiftInv hv.1.le
      have hτt : τ < t := by
        by_contra hle
        have hmono := hψ.strictMonoOn.monotoneOn
          (Ioi_subset_Ici_self ht) (Ioi_subset_Ici_self hτa) (not_lt.mp hle)
        rw [hψτ, hψ.apply_psiShiftInv hu.le] at hmono
        linarith [hv.2]
      exact ⟨τ, ⟨hτa, hτt⟩, by dsimp only [φ]; linarith⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj G
  rw [himg] at hcov
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
    rw [abs_of_pos (hψ.deriv_pos hτ.1), smul_eq_mul]

end ChangeOfVariablesHelpers

section ComplexPsiLaplace

/-- Complex $\psi$-Laplace transform integrability predicate on $(a, \infty)$. -/
def PsiLaplaceIntegrableComplex (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℂ) (s : ℂ) : Prop :=
  IntegrableOn
    (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * f t) (Ioi a)

lemma psiLaplaceIntegrableComplex_def (ψ : ℝ → ℝ) (a : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    PsiLaplaceIntegrableComplex ψ a f s =
      IntegrableOn
        (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * f t)
        (Ioi a) := by
  rw [PsiLaplaceIntegrableComplex]

@[simp, grind =] theorem psiLaplaceIntegrableComplex_iff {ψ : ℝ → ℝ} {a : ℝ} {f : ℝ → ℂ}
    {s : ℂ} :
    PsiLaplaceIntegrableComplex ψ a f s ↔
      IntegrableOn
        (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * f t)
        (Ioi a) := by
  rw [psiLaplaceIntegrableComplex_def]

/-- Change-of-variables integrability equivalence between `PsiLaplaceIntegrableComplex` and
classical one-sided Laplace integrability via $u = \psi(t) - \psi(a)$. -/
theorem psiLaplaceIntegrableComplex_iff_oneSidedLaplace {ψ : ℝ → ℝ} {a : ℝ} {f : ℝ → ℂ}
    {s : ℂ} (hψ : IsPsiScaleOnIci a ψ) :
    PsiLaplaceIntegrableComplex ψ a f s ↔
      IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f ∘ psiShiftInv a ψ) u) (Ioi 0) := by
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (hψ.hasDerivWithinAt_sub' Subset.rfl) (hψ.injOn_sub' Subset.rfl)
    (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f ∘ psiShiftInv a ψ) u)
  rw [hψ.image_sub_Ioi'] at hcov
  rw [psiLaplaceIntegrableComplex_iff, hcov]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply]
  rw [abs_of_pos (hψ.deriv_pos ht), Complex.real_smul, hψ.psiShiftInv_sub (mem_Ioi.mp ht).le]
  ring

/-- Coercion equivalence between `PsiLaplaceIntegrableComplex` and `PsiLaplaceIntegrable` at real
$s \in \mathbb{R}$. -/
theorem psiLaplaceIntegrableComplex_ofReal_iff {ψ : ℝ → ℝ} {a s : ℝ} {f : ℝ → ℝ} :
    PsiLaplaceIntegrableComplex ψ a (fun t ↦ (f t : ℂ)) (s : ℂ) ↔
      PsiLaplaceIntegrable ψ a f s := by
  rw [psiLaplaceIntegrableComplex_iff, psiLaplaceIntegrable_iff]
  have hfun : (fun t ↦ Complex.exp (-(s : ℂ) * ((ψ t - ψ a : ℝ) : ℂ)) *
        ((deriv ψ t : ℝ) : ℂ) * (f t : ℂ)) =
      fun t ↦ ((Real.exp (-s * (ψ t - ψ a)) * deriv ψ t * f t : ℝ) : ℂ) := by
    ext t
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub]
  rw [hfun]
  exact ⟨fun h ↦ (Complex.reCLM.integrable_comp h).congr
      (Eventually.of_forall fun t ↦ by simp only [Complex.reCLM_apply, Complex.ofReal_re]),
    fun h ↦ h.ofReal⟩

/-- At real frequency $s \in \mathbb{R}$, `psiLaplaceTransform` coincides with the coerced
`realPsiLaplaceTransform`. -/
theorem psiLaplaceTransform_ofReal_eq {ψ : ℝ → ℝ} {a s : ℝ} (f : ℝ → ℝ) :
    psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) (s : ℂ) =
      ((realPsiLaplaceTransform ψ a f s : ℝ) : ℂ) := by
  rw [psiLaplaceTransform_def, realPsiLaplaceTransform_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub]

/-- Congruence of `psiLaplaceTransform` for functions agreeing on $(a, \infty)$. -/
theorem psiLaplaceTransform_congr {ψ : ℝ → ℝ} {a : ℝ} {f g : ℝ → ℂ}
    (h : EqOn f g (Ioi a)) (s : ℂ) :
    psiLaplaceTransform ψ a f s = psiLaplaceTransform ψ a g s := by
  rw [psiLaplaceTransform_def, psiLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht]

/-- Linearity of `psiLaplaceTransform` under complex scalar multiplication. -/
theorem psiLaplaceTransform_const_mul (ψ : ℝ → ℝ) (a : ℝ) (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    psiLaplaceTransform ψ a (fun t ↦ c * f t) s = c * psiLaplaceTransform ψ a f s := by
  simp only [psiLaplaceTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- Additivity of `psiLaplaceTransform`. -/
theorem psiLaplaceTransform_add {ψ : ℝ → ℝ} {a : ℝ} {s : ℂ} {f g : ℝ → ℂ}
    (hf : PsiLaplaceIntegrableComplex ψ a f s) (hg : PsiLaplaceIntegrableComplex ψ a g s) :
    psiLaplaceTransform ψ a (fun t ↦ f t + g t) s =
      psiLaplaceTransform ψ a f s + psiLaplaceTransform ψ a g s := by
  simp only [psiLaplaceTransform_def, mul_add]
  exact integral_add (psiLaplaceIntegrableComplex_iff.mp hf) (psiLaplaceIntegrableComplex_iff.mp hg)

/-- Subtractivity of `psiLaplaceTransform`. -/
theorem psiLaplaceTransform_sub {ψ : ℝ → ℝ} {a : ℝ} {s : ℂ} {f g : ℝ → ℂ}
    (hf : PsiLaplaceIntegrableComplex ψ a f s) (hg : PsiLaplaceIntegrableComplex ψ a g s) :
    psiLaplaceTransform ψ a (fun t ↦ f t - g t) s =
      psiLaplaceTransform ψ a f s - psiLaplaceTransform ψ a g s := by
  simp only [psiLaplaceTransform_def, mul_sub]
  exact integral_sub (psiLaplaceIntegrableComplex_iff.mp hf) (psiLaplaceIntegrableComplex_iff.mp hg)

/-- A real function continuous on $[a, \infty)$ of $\psi$-exponential order $c$ is complex
$\psi$-Laplace integrable for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > c$. -/
theorem psiLaplaceIntegrableComplex_of_continuousOn_isPsiExpOrder {ψ : ℝ → ℝ} {a c : ℝ}
    {f : ℝ → ℝ} {s : ℂ} (hψ : IsPsiScaleOnIci a ψ) (hf_cont : ContinuousOn f (Ici a))
    (hf_exp : IsPsiExpOrder ψ c f) (hs : c < s.re) :
    PsiLaplaceIntegrableComplex ψ a (fun t ↦ (f t : ℂ)) s := by
  have hreal : PsiLaplaceIntegrable ψ a (fun t ↦ |f t|) s.re :=
    psiLaplaceIntegrable_of_isPsiExpOrder hψ hf_cont.abs
      (by simpa [isPsiExpOrder_iff] using hf_exp) hs
  have hmeas : AEStronglyMeasurable
      (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * (f t : ℂ))
      (volume.restrict (Ioi a)) := by
    have hψ_dcont : ContinuousOn (deriv ψ) (Ioi a) :=
      ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici a) le_rfl).mono
        Ioi_subset_Ici_self).congr fun t ht ↦ hψ.deriv_eq_derivWithin ht
    have hcont : ContinuousOn
        (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * (f t : ℂ))
        (Ioi a) := by
      refine ((ContinuousOn.cexp (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((hψ.continuousOn.mono Ioi_subset_Ici_self).sub continuousOn_const)))).mul
        (Complex.continuous_ofReal.comp_continuousOn hψ_dcont)).mul
        (Complex.continuous_ofReal.comp_continuousOn (hf_cont.mono Ioi_subset_Ici_self))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  rw [psiLaplaceIntegrableComplex_iff]
  refine (psiLaplaceIntegrable_iff.mp hreal).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hψ.deriv_pos ht).le, Real.norm_eq_abs]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact le_rfl

/-- If $g \in AC[a, b]$ for all $b > a$ and $\delta_\psi g$ has $\psi$-exponential order $c$, then
$\delta_\psi g$ is complex $\psi$-Laplace integrable for all $\mathrm{Re}(s) > c$. -/
theorem psiLaplaceIntegrableComplex_psiDeriv_of_isAbsContOn_isPsiExpOrder {ψ : ℝ → ℝ} {a c : ℝ}
    {g : ℝ → ℝ} {s : ℂ} (hψ : IsPsiScaleOnIci a ψ) (hg : ∀ b > a, IsAbsContOn g a b)
    (hexp : IsPsiExpOrder ψ c (psiDeriv ψ g)) (hs : c < s.re) :
    PsiLaplaceIntegrableComplex ψ a (fun t ↦ ((psiDeriv ψ g t : ℝ) : ℂ)) s := by
  obtain ⟨M, _, T, _, hT⟩ := isPsiExpOrder_iff.mp hexp
  let T' : ℝ := max a T + 1
  have hT'_gt : a < T' := by dsimp only [T']; linarith [le_max_left a T]
  have hT_lt : T < T' := by dsimp only [T']; linarith [le_max_right a T]
  let φ : ℝ → ℂ := fun t ↦
    Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
      ((psiDeriv ψ g t : ℝ) : ℂ)
  have hd_int : ∀ b > a, IntegrableOn (deriv g) (Ioo a b) := fun b hb ↦
    ((hg b hb).ae_differentiableAt_and_integrableOn_deriv hb.le).2
  have hmeas_deriv : AEStronglyMeasurable (deriv g) (volume.restrict (Ioi a)) := by
    have hcov : Ioi a = ⋃ n : ℕ, Ioo a (a + ((n : ℝ) + 1)) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - a); ⟨n, ht, by linarith⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcov, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hd_int _ (by linarith)).aestronglyMeasurable
  have hψ_dcont : ContinuousOn (deriv ψ) (Ioi a) :=
    ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici a) le_rfl).mono
      Ioi_subset_Ici_self).congr fun t ht ↦ hψ.deriv_eq_derivWithin ht
  have hmeas_φ_Ioi : AEStronglyMeasurable φ (volume.restrict (Ioi a)) := by
    have h1 : AEStronglyMeasurable (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) *
        ((deriv ψ t : ℝ) : ℂ)) (volume.restrict (Ioi a)) :=
      ((ContinuousOn.cexp (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hψ.continuousOn.mono Ioi_subset_Ici_self).sub continuousOn_const)))).mul
        (Complex.continuous_ofReal.comp_continuousOn hψ_dcont)).aestronglyMeasurable
        measurableSet_Ioi
    have h2 : AEStronglyMeasurable (fun t ↦ ((psiDeriv ψ g t : ℝ) : ℂ))
        (volume.restrict (Ioi a)) := by
      have hp : AEStronglyMeasurable (fun t ↦ (deriv ψ t)⁻¹ * deriv g t)
          (volume.restrict (Ioi a)) :=
        ((hψ_dcont.inv₀ fun t ht ↦ (hψ.deriv_pos ht).ne').aestronglyMeasurable
          measurableSet_Ioi).mul hmeas_deriv
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable hp
    exact h1.mul h2
  have hIoc : IntegrableOn φ (Ioc a T') := by
    have h_deriv_norm : IntegrableOn (fun t ↦ ‖deriv g t‖) (Ioc a T') :=
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hd_int T' hT'_gt)).norm
    have hcont_exp : ContinuousOn (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ))) (Icc a T') :=
      ContinuousOn.cexp (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hψ.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const)))
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_exp
    refine (h_deriv_norm.const_mul K).mono'
      (hmeas_φ_Ioi.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [φ]
    have hpos_d : 0 < deriv ψ t := hψ.deriv_pos ht.1
    rw [psiDeriv_def, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos_d, abs_mul, abs_inv,
      abs_of_pos hpos_d, mul_assoc, mul_inv_cancel_left₀ hpos_d.ne']
    exact mul_le_mul_of_nonneg_right (hK t (Ioc_subset_Icc_self ht)) (abs_nonneg _)
  have hIoi : IntegrableOn φ (Ioi T') := by
    have hmeas_φ : AEStronglyMeasurable φ (volume.restrict (Ioi T')) :=
      hmeas_φ_Ioi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hT'_gt.le) le_rfl)
    have hdom_int : IntegrableOn
        (fun t ↦ M * (Real.exp (-s.re * (ψ t - ψ a)) * deriv ψ t * Real.exp (c * ψ t)))
        (Ioi T') := by
      have h0 : PsiLaplaceIntegrable ψ a (fun t ↦ Real.exp (c * ψ t)) s.re :=
        psiLaplaceIntegrable_of_isPsiExpOrder hψ
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ.continuousOn))
          (isPsiExpOrder_iff.mpr ⟨1, zero_lt_one, 0, le_rfl, fun t _ ↦ by simp⟩) hs
      exact ((psiLaplaceIntegrable_iff.mp h0).mono_set (Ioi_subset_Ioi hT'_gt.le)).const_mul M
    refine hdom_int.mono' hmeas_φ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hta : a < t := hT'_gt.trans ht
    have htT : T < t := hT_lt.trans ht
    dsimp only [φ]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hψ.deriv_pos hta).le, Real.norm_eq_abs]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, neg_mul]
    have hbd := hT t htT
    rw [Real.norm_eq_abs] at hbd
    have hnonneg : 0 ≤ Real.exp (-(s.re * (ψ t - ψ a))) * deriv ψ t :=
      mul_nonneg (Real.exp_pos _).le (hψ.deriv_pos hta).le
    calc Real.exp (-(s.re * (ψ t - ψ a))) * deriv ψ t * |psiDeriv ψ g t|
        ≤ Real.exp (-(s.re * (ψ t - ψ a))) * deriv ψ t * (M * Real.exp (c * ψ t)) :=
          mul_le_mul_of_nonneg_left hbd hnonneg
      _ = M * (Real.exp (-(s.re * (ψ t - ψ a))) * deriv ψ t * Real.exp (c * ψ t)) := by
          ring
  have hunion : Ioc a T' ∪ Ioi T' = Ioi a := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hT'_gt.trans h2), fun hx ↦ ?_⟩
    by_cases hle : x ≤ T'
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr (lt_of_not_ge hle)
  rw [psiLaplaceIntegrableComplex_iff, ← hunion]
  exact hIoc.union hIoi

/-- **Complex Laplace transform of the $\psi$-Riemann–Liouville fractional integral**:
for $\gamma > 0$ and $\mathrm{Re}(s) > 0$,
$\mathcal{L}_{\psi, a}\{I_{a^+}^{\gamma, \psi} f\}(s) =
s^{-\gamma} \mathcal{L}_{\psi, a}\{f\}(s)$. -/
theorem psiLaplaceTransform_psiRiemannLiouvilleIntegral {ψ : ℝ → ℝ} {a γ : ℝ} {f : ℝ → ℝ}
    {s : ℂ} (hψ : IsPsiScaleOnIci a ψ) (hγ : 0 < γ) (hs : 0 < s.re)
    (hf : PsiLaplaceIntegrableComplex ψ a (fun t ↦ (f t : ℂ)) s) :
    PsiLaplaceIntegrableComplex ψ a
        (fun t ↦ ((psiRiemannLiouvilleIntegral ψ γ a f t : ℝ) : ℂ)) s ∧
      psiLaplaceTransform ψ a
          (fun t ↦ ((psiRiemannLiouvilleIntegral ψ γ a f t : ℝ) : ℂ)) s =
        s ^ (-(γ : ℂ)) * psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) s := by
  let fBar : ℝ → ℝ := f ∘ psiShiftInv a ψ
  have hf' : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (fBar u : ℂ)) (Ioi 0) :=
    (psiLaplaceIntegrableComplex_iff_oneSidedLaplace hψ).mp hf
  have hbridge : EqOn
      ((fun t ↦ ((psiRiemannLiouvilleIntegral ψ γ a f t : ℝ) : ℂ)) ∘ psiShiftInv a ψ)
      (complexPrabhakarIntegral 1 (γ : ℂ) 0 0 0 (fun u : ℝ ↦ (fBar u : ℂ))) (Ioi 0) :=
    fun u hu ↦ by
      have hu0 : 0 < u := mem_Ioi.mp hu
      let t := psiShiftInv a ψ u
      have hψt : ψ t = u + ψ a := hψ.apply_psiShiftInv hu0.le
      dsimp only [Function.comp_apply]
      have h_of := (Complex.ofReal_prabhakarIntegral 1 γ 0 0 0 fBar u).symm
      simp only [Complex.ofReal_one, Complex.ofReal_zero] at h_of
      rw [h_of]
      congr 1
      rw [prabhakarIntegral_zero_gamma, riemannLiouvilleIntegral_def,
        psiRiemannLiouvilleIntegral_def, integral_Ioo_zero_eq_psi_shift' hψ hu0]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      dsimp only [fBar, Function.comp_apply]
      rw [smul_eq_mul, smul_eq_mul, hψ.psiShiftInv_sub hτ.1.le,
        show u - (ψ τ - ψ a) = ψ t - ψ τ by linarith]
      ring
  have hint_prab : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) *
        complexPrabhakarIntegral 1 (γ : ℂ) 0 0 0 (fun v : ℝ ↦ (fBar v : ℂ)) u) (Ioi 0) :=
    integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero
      (by simp) (by simpa using hγ) hs (by simpa using hs) hf'
  have hint_res : PsiLaplaceIntegrableComplex ψ a
      (fun t ↦ ((psiRiemannLiouvilleIntegral ψ γ a f t : ℝ) : ℂ)) s := by
    rw [psiLaplaceIntegrableComplex_iff_oneSidedLaplace hψ]
    exact hint_prab.congr_fun (fun u hu ↦ by rw [hbridge hu]) measurableSet_Ioi
  refine ⟨hint_res, ?_⟩
  rw [psiLaplaceTransform_eq_oneSidedLaplace hψ, psiLaplaceTransform_eq_oneSidedLaplace hψ]
  have hcongr_lap : PaleyWiener.oneSidedLaplace
        ((fun t ↦ ((psiRiemannLiouvilleIntegral ψ γ a f t : ℝ) : ℂ)) ∘ psiShiftInv a ψ) s =
      PaleyWiener.oneSidedLaplace
        (complexPrabhakarIntegral 1 (γ : ℂ) 0 0 0 (fun u : ℝ ↦ (fBar u : ℂ))) s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hbridge hu]
  rw [hcongr_lap]
  have hprab := PaleyWiener.oneSidedLaplace_complexPrabhakarIntegral
    (ρ := 1) (μ := (γ : ℂ)) (ω := 0) (γ := 0) (s := s) (f := fun u : ℝ ↦ (fBar u : ℂ))
    (by simp) (by simpa using hγ) hs (by simpa using hs) hf'
  simp only [zero_mul, sub_zero, neg_zero, Complex.cpow_zero, mul_one] at hprab
  rwa [show ((fun t ↦ (f t : ℂ)) ∘ psiShiftInv a ψ) = fun u : ℝ ↦ (fBar u : ℂ) from rfl]

private lemma integral_cexp_neg_mul_psi_Ioi {ψ : ℝ → ℝ} {a τ : ℝ} {s : ℂ}
    (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s.re) (hτ : a ≤ τ) :
    ∫ t in Ioi τ, Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) =
      Complex.exp (-s * ((ψ τ - ψ a : ℝ) : ℂ)) / s := by
  have h0_le : 0 ≤ ψ τ - ψ a := sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hτ hτ)
  have h_cov := hψ.integral_Ioi_eq_psi_sub'
    ((Ioi (ψ τ - ψ a)).indicator fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)))
  have h_ind_eq : ∫ t in Ioi a, deriv ψ t •
        ((Ioi (ψ τ - ψ a)).indicator fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) (ψ t - ψ a) =
      ∫ t in Ioi τ, Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases hta : a < t
    · have ht_lt : ψ τ < ψ t ↔ τ < t :=
        ⟨fun hlt ↦ by
          by_contra hle
          have hmono := hψ.strictMonoOn.monotoneOn (Ioi_subset_Ici_self hta) hτ (not_lt.mp hle)
          linarith,
         fun hlt ↦ hψ.strictMonoOn hτ (Ioi_subset_Ici_self hta) hlt⟩
      by_cases hmem : τ < t
      · have hmem' : ψ t - ψ a ∈ Ioi (ψ τ - ψ a) := by
          simpa [sub_lt_sub_iff_right] using ht_lt.mpr hmem
        simp [mem_Ioi.mpr hta, mem_Ioi.mpr hmem, hmem', Complex.real_smul, mul_comm]
      · have hmem' : ψ t - ψ a ∉ Ioi (ψ τ - ψ a) := by
          simpa [sub_lt_sub_iff_right] using mt ht_lt.mp hmem
        simp [mem_Ioi.mpr hta, hmem, hmem']
    · have hτ_not : ¬ τ < t := fun hlt ↦ hta (lt_of_le_of_lt hτ hlt)
      simp [hta, hτ_not]
  rw [← h_ind_eq, ← h_cov, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_right (Ioi_subset_Ioi h0_le)]
  have h_exp := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) (ψ τ - ψ a)
  rw [h_exp, div_neg, neg_div, neg_neg, neg_mul, Complex.ofReal_sub]

private lemma integral_rexp_neg_mul_psi_Ioi {ψ : ℝ → ℝ} {a τ s : ℝ}
    (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s) (hτ : a ≤ τ) :
    ∫ t in Ioi τ, Real.exp (-s * (ψ t - ψ a)) * deriv ψ t =
      Real.exp (-s * (ψ τ - ψ a)) / s := by
  have h := congrArg Complex.re
    (integral_cexp_neg_mul_psi_Ioi hψ (s := (s : ℂ)) (by simpa using hs) hτ)
  have heq : (∫ t in Ioi τ, Complex.exp (-(s : ℂ) * ((ψ t - ψ a : ℝ) : ℂ)) *
        ((deriv ψ t : ℝ) : ℂ)) =
      ((∫ t in Ioi τ, Real.exp (-s * (ψ t - ψ a)) * deriv ψ t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub]
  rw [heq, Complex.ofReal_re] at h
  have hre : (Complex.exp (-(s : ℂ) * ((ψ τ - ψ a : ℝ) : ℂ)) / (s : ℂ)).re =
      Real.exp (-s * (ψ τ - ψ a)) / s := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_div,
      Complex.ofReal_re]
  linarith

/-- **Complex Laplace transform of $\delta_\psi g$ for $g \in AC[a, b]$**: if $g$ is locally
absolutely continuous on $[a, \infty)$, $\mathrm{Re}(s) > 0$, and $\delta_\psi g$ is complex
$\psi$-Laplace integrable at $s$, then $g$ is complex $\psi$-Laplace integrable at $s$ and
$\mathcal{L}_{\psi, a}\{\delta_\psi g\}(s) = s \mathcal{L}_{\psi, a}\{g\}(s) - g(a)$. -/
theorem psiLaplaceTransform_psiDeriv_of_isAbsContOn {ψ : ℝ → ℝ} {a : ℝ} {g : ℝ → ℝ} {s : ℂ}
    (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s.re) (hg : ∀ b > a, IsAbsContOn g a b)
    (hdg : PsiLaplaceIntegrableComplex ψ a (fun t ↦ ((psiDeriv ψ g t : ℝ) : ℂ)) s) :
    PsiLaplaceIntegrableComplex ψ a (fun t ↦ (g t : ℂ)) s ∧
      psiLaplaceTransform ψ a (fun t ↦ ((psiDeriv ψ g t : ℝ) : ℂ)) s =
        s * psiLaplaceTransform ψ a (fun t ↦ (g t : ℂ)) s - (g a : ℂ) := by
  let μa : Measure ℝ := volume.restrict (Ioi a)
  let F : ℝ × ℝ → ℂ := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
    Complex.exp (-s * ((ψ p.1 - ψ a : ℝ) : ℂ)) * ((deriv ψ p.1 : ℝ) : ℂ) *
      ((deriv g p.2 : ℝ) : ℂ)
  have hd_int : ∀ b > a, IntegrableOn (deriv g) (Ioo a b) := fun b hb ↦
    ((hg b hb).ae_differentiableAt_and_integrableOn_deriv hb.le).2
  have hmeas_deriv : AEStronglyMeasurable (deriv g) μa := by
    have hcov : Ioi a = ⋃ n : ℕ, Ioo a (a + ((n : ℝ) + 1)) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - a); ⟨n, ht, by linarith⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [show μa = volume.restrict (Ioi a) from rfl, hcov, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hd_int _ (by linarith)).aestronglyMeasurable
  have hmeas_F : AEStronglyMeasurable F (μa.prod μa) := by
    have hψ_dcont : ContinuousOn (deriv ψ) (Ioi a) :=
      ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici a) le_rfl).mono
        Ioi_subset_Ici_self).congr fun t ht ↦ hψ.deriv_eq_derivWithin ht
    have h1 : AEStronglyMeasurable
        (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) μa :=
      ((ContinuousOn.cexp (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hψ.continuousOn.mono Ioi_subset_Ici_self).sub continuousOn_const)))).mul
        (Complex.continuous_ofReal.comp_continuousOn hψ_dcont)).aestronglyMeasurable
        measurableSet_Ioi
    have h2 : AEStronglyMeasurable (fun τ ↦ ((deriv g τ : ℝ) : ℂ)) μa :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_deriv
    have hprod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Complex.exp (-s * ((ψ p.1 - ψ a : ℝ) : ℂ)) *
          ((deriv ψ p.1 : ℝ) : ℂ) * ((deriv g p.2 : ℝ) : ℂ)) (μa.prod μa) :=
      (h1.comp_fst).mul (h2.comp_snd)
    have hlt_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    exact hprod.indicator hlt_meas
  have h_one_int : PsiLaplaceIntegrableComplex ψ a (fun _ ↦ (1 : ℂ)) s := by
    simpa only [Complex.ofReal_one] using
      psiLaplaceIntegrableComplex_of_continuousOn_isPsiExpOrder hψ (f := fun _ ↦ (1 : ℝ))
        continuousOn_const (c := 0)
        (isPsiExpOrder_iff.mpr ⟨1, zero_lt_one, 0, le_rfl, fun _ _ ↦ by simp⟩) hs
  have h_slice_eq : ∀ τ : ℝ, (fun t ↦ F (t, τ)) = (Ioi τ).indicator
      (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
        ((deriv g τ : ℝ) : ℂ)) := fun τ ↦ by
    ext t
    by_cases hlt : τ < t
    · simp [F, hlt]
    · simp [F, hlt]
  have hF_int : Integrable F (μa.prod μa) := by
    rw [integrable_prod_iff' hmeas_F]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτa : a ≤ τ := (mem_Ioi.mp hτ).le
      have hint_t : Integrable
          (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
            ((deriv g τ : ℝ) : ℂ)) (volume.restrict (Ioi τ)) := by
        have h := ((psiLaplaceIntegrableComplex_iff.mp h_one_int).mono_set
          (Ioi_subset_Ioi hτa)).mul_const ((deriv g τ : ℝ) : ℂ)
        simpa only [mul_one] using h
      have h1 : Integrable ((Ioi τ).indicator (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) *
          ((deriv ψ t : ℝ) : ℂ) * ((deriv g τ : ℝ) : ℂ))) μa := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_eq_self_of_subset_left (Ioi_subset_Ioi hτa)]
        exact hint_t
      exact h1.congr (Eventually.of_forall fun t ↦ congrFun (h_slice_eq τ).symm t)
    · have hdom : Integrable (fun τ ↦ s.re⁻¹ *
          ‖Complex.exp (-s * ((ψ τ - ψ a : ℝ) : ℂ)) * ((deriv ψ τ : ℝ) : ℂ) *
            ((psiDeriv ψ g τ : ℝ) : ℂ)‖) μa :=
        (psiLaplaceIntegrableComplex_iff.mp hdg).norm.const_mul s.re⁻¹
      refine hdom.mono' (hmeas_F.norm.prod_swap.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτa : a ≤ τ := (mem_Ioi.mp hτ).le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_norm : ∫ t in Ioi a, ‖F (t, τ)‖ =
          Real.exp (-s.re * (ψ τ - ψ a)) / s.re * |deriv g τ| := by
        have hfn : (fun t ↦ ‖F (t, τ)‖) = (Ioi τ).indicator
            (fun t ↦ (Real.exp (-s.re * (ψ t - ψ a)) * deriv ψ t) * |deriv g τ|) := by
          ext t
          change ‖(fun x ↦ F (x, τ)) t‖ = _
          rw [h_slice_eq τ, norm_indicator_eq_indicator_norm]
          by_cases hx : t ∈ Ioi τ
          · have hxa : a < t := hτa.trans_lt hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_mul, norm_mul,
              Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos (hψ.deriv_pos hxa)]
            simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero, neg_mul]
          · simp [Set.indicator_of_notMem hx]
        have heq_in : ∫ t in Ioi a, ‖F (t, τ)‖ =
            ∫ t in Ioi τ, (Real.exp (-s.re * (ψ t - ψ a)) * deriv ψ t) * |deriv g τ| := by
          rw [hfn, setIntegral_indicator measurableSet_Ioi,
            Set.inter_eq_self_of_subset_right (Ioi_subset_Ioi hτa)]
        rw [heq_in, integral_mul_const, integral_rexp_neg_mul_psi_Ioi hψ hs hτa]
      rw [show ∫ x, ‖F (x, τ)‖ ∂μa = ∫ t in Ioi a, ‖F (t, τ)‖ from rfl, hint_norm]
      have hdg_eq : deriv g τ = deriv ψ τ * psiDeriv ψ g τ := by
        rw [psiDeriv_def, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (hψ.deriv_pos hτ).ne', one_mul]
      rw [hdg_eq, abs_mul, abs_of_pos (hψ.deriv_pos hτ), norm_mul, norm_mul, Complex.norm_exp,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hψ.deriv_pos hτ).le,
        Real.norm_eq_abs]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, neg_mul]
      rw [div_eq_mul_inv]
      exact le_of_eq (by ring)
  have hinner_eq : ∀ t ∈ Ioi a, ∫ τ in Ioi a, F (t, τ) =
      Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
        ((g t : ℂ) - (g a : ℂ)) := fun t ht ↦ by
    have hftc := (hg t ht).integral_deriv_eq_sub (mem_Ioi.mp ht).le
    have hint_g : ∫ τ in Ioo a t, deriv g τ = g t - g a := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
        ← hftc.2 t ⟨(mem_Ioi.mp ht).le, le_rfl⟩]
    have h_sub : Ioo a t ⊆ Ioi a := Ioo_subset_Ioi_self
    rw [← Complex.ofReal_sub, ← hint_g, ← integral_complex_ofReal, ← integral_const_mul,
      ← Set.inter_eq_self_of_subset_right h_sub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    by_cases hτt : τ < t
    · simp [F, hτt, show τ ∈ Ioo a t from ⟨hτ, hτt⟩]
    · have hτn : τ ∉ Ioo a t := fun h ↦ hτt h.2
      simp [F, hτt, hτn]
  have h_sub_int : IntegrableOn
      (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
        ((g t : ℂ) - (g a : ℂ))) (Ioi a) := by
    refine hF_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hinner_eq t ht
  have h_const_int : PsiLaplaceIntegrableComplex ψ a (fun _ ↦ (g a : ℂ)) s :=
    psiLaplaceIntegrableComplex_of_continuousOn_isPsiExpOrder hψ continuousOn_const (c := 0)
      (isPsiExpOrder_iff.mpr ⟨|g a| + 1, by positivity, 0, le_rfl, fun _ _ ↦ by simp⟩)
      hs
  have hg_int : PsiLaplaceIntegrableComplex ψ a (fun t ↦ (g t : ℂ)) s := by
    rw [psiLaplaceIntegrableComplex_iff]
    have heq : (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
          (g t : ℂ)) =
        fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
            ((g t : ℂ) - (g a : ℂ)) +
          Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * (g a : ℂ) := by
      ext t; ring
    rw [heq]
    exact h_sub_int.add (psiLaplaceIntegrableComplex_iff.mp h_const_int)
  refine ⟨hg_int, ?_⟩
  have h_lhs : ∫ p, F p ∂(μa.prod μa) =
      psiLaplaceTransform ψ a (fun t ↦ (g t : ℂ)) s - (g a : ℂ) / s := by
    rw [integral_prod _ hF_int]
    have hinner : ∫ t in Ioi a, ∫ τ in Ioi a, F (t, τ) =
        ∫ t in Ioi a, Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
          ((g t : ℂ) - (g a : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi hinner_eq
    rw [hinner]
    have hsplit : (fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) *
          ((g t : ℂ) - (g a : ℂ))) =
        fun t ↦ Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * (g t : ℂ) -
          Complex.exp (-s * ((ψ t - ψ a : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ) * (g a : ℂ) := by
      ext t; ring
    rw [hsplit, integral_sub (psiLaplaceIntegrableComplex_iff.mp hg_int)
        (psiLaplaceIntegrableComplex_iff.mp h_const_int), ← psiLaplaceTransform_def,
      integral_mul_const, integral_cexp_neg_mul_psi_Ioi hψ hs le_rfl]
    simp [div_eq_mul_inv, mul_comm]
  have h_rhs : ∫ p, F p ∂(μa.prod μa) =
      s⁻¹ * psiLaplaceTransform ψ a (fun t ↦ ((psiDeriv ψ g t : ℝ) : ℂ)) s := by
    rw [integral_prod_symm _ hF_int, psiLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτa : a ≤ τ := (mem_Ioi.mp hτ).le
    rw [h_slice_eq τ, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right (Ioi_subset_Ioi hτa), integral_mul_const,
      integral_cexp_neg_mul_psi_Ioi hψ hs hτa, psiDeriv_def, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv]
    have hne : ((deriv ψ τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hψ.deriv_pos hτ).ne'
    field_simp [hne]
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have heq := congrArg (s * ·) (h_lhs.symm.trans h_rhs)
  rw [mul_sub, mul_div_cancel₀ _ hs_ne, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at heq
  exact heq.symm

/-- **Complex Laplace transform of iterated $\psi$-derivatives**: for $n \in \mathbb{N}$ and
$\mathrm{Re}(s) > 0$, if $f_\psi^{[k]} \in AC[a, b]$ for all $b > a$ and $k < n$, and
$f_\psi^{[n]}$ is complex $\psi$-Laplace integrable at $s$, then $f$ is complex $\psi$-Laplace
integrable at $s$ and
$$\mathcal{L}_{\psi, a}\{f_\psi^{[n]}\}(s) =
s^n \mathcal{L}_{\psi, a}\{f\}(s) - \sum_{k=0}^{n-1} s^{n - 1 - k} f_\psi^{[k]}(a).$$ -/
theorem psiLaplaceTransform_iteratedPsiDeriv_of_isPsiAbsContOn {ψ : ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ}
    {s : ℂ} (hψ : IsPsiScaleOnIci a ψ) (hs : 0 < s.re) :
    ∀ n : ℕ,
      (∀ b > a, ∀ k < n, IsAbsContOn (iteratedPsiDeriv k ψ f) a b) →
      PsiLaplaceIntegrableComplex ψ a (fun t ↦ ((iteratedPsiDeriv n ψ f t : ℝ) : ℂ)) s →
      PsiLaplaceIntegrableComplex ψ a (fun t ↦ (f t : ℂ)) s ∧
        psiLaplaceTransform ψ a (fun t ↦ ((iteratedPsiDeriv n ψ f t : ℝ) : ℂ)) s =
          s ^ n * psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) s -
            ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * ((iteratedPsiDeriv k ψ f a : ℝ) : ℂ)
  | 0, _, h0 => ⟨by simpa only [iteratedPsiDeriv_zero] using h0, by simp⟩
  | n + 1, hac, hn1 => by
    have hstep := psiLaplaceTransform_psiDeriv_of_isAbsContOn hψ hs
      (fun b hb ↦ hac b hb n (Nat.lt_succ_self n))
      (by simpa only [iteratedPsiDeriv_succ] using hn1)
    have hih := psiLaplaceTransform_iteratedPsiDeriv_of_isPsiAbsContOn hψ hs n
      (fun b hb k hk ↦ hac b hb k (Nat.lt_succ_of_lt hk)) hstep.1
    refine ⟨hih.1, ?_⟩
    rw [iteratedPsiDeriv_succ, hstep.2, hih.2, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_sub, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum :
        ∑ x ∈ Finset.range n, s * (s ^ (n - 1 - x) * ((iteratedPsiDeriv x ψ f a : ℝ) : ℂ)) =
        ∑ x ∈ Finset.range n, s ^ (n - x) * ((iteratedPsiDeriv x ψ f a : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < n := Finset.mem_range.mp hx
      rw [← mul_assoc, ← pow_succ', show n - 1 - x + 1 = n - x by omega]
    rw [hsum]
    ring

/-- **Lemma 7 (integrability form, complex $s$ and $AC_\psi^n$)**: for $\alpha > 0$ with
$n = \lceil\alpha\rceil$, $\mathrm{Re}(s) > 0$, if $f \in AC_\psi^n[a, b]$ for all $b > a$ and
$f_\psi^{[n]}$ is complex $\psi$-Laplace integrable at $s$, then $f$ and
${}^C D_{a^+}^{\alpha, \psi} f$ are complex $\psi$-Laplace integrable at $s$ and
$$\mathcal{L}_{\psi, a}\{{}^C D_{a^+}^{\alpha, \psi} f\}(s) =
s^\alpha \left(\mathcal{L}_{\psi, a}\{f\}(s) -
\sum_{k=0}^{n-1} s^{-k - 1} f_\psi^{[k]}(a)\right).$$ -/
theorem psiLaplaceTransform_psiCaputoDeriv_of_integrable {ψ : ℝ → ℝ} {a α : ℝ} {f : ℝ → ℝ}
    {s : ℂ} (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hs : 0 < s.re)
    (hf : ∀ b > a, IsPsiAbsContOn (Nat.ceil α) ψ f a b)
    (hint : PsiLaplaceIntegrableComplex ψ a
      (fun t ↦ ((iteratedPsiDeriv (Nat.ceil α) ψ f t : ℝ) : ℂ)) s) :
    PsiLaplaceIntegrableComplex ψ a (fun t ↦ (f t : ℂ)) s ∧
      PsiLaplaceIntegrableComplex ψ a (fun t ↦ ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ)) s ∧
      psiLaplaceTransform ψ a (fun t ↦ ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ)) s =
        s ^ (α : ℂ) * (psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) s -
          ∑ k ∈ Finset.range (Nat.ceil α),
            s ^ (-(k : ℂ) - 1) * ((iteratedPsiDeriv k ψ f a : ℝ) : ℂ)) := by
  set n := Nat.ceil α
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hα
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hac : ∀ b > a, ∀ k < n, IsAbsContOn (iteratedPsiDeriv k ψ f) a b := fun b hb k hk ↦ by
    have hfb := hf b hb
    rw [hm] at hfb
    exact hfb.isAbsContOn (by omega)
  have hiter := psiLaplaceTransform_iteratedPsiDeriv_of_isPsiAbsContOn hψ hs n hac hint
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsum_eq :
      s ^ (α : ℂ) * (psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) s -
        ∑ k ∈ Finset.range n, s ^ (-(k : ℂ) - 1) * ((iteratedPsiDeriv k ψ f a : ℝ) : ℂ)) =
      s ^ ((α : ℂ) - (n : ℂ)) * (s ^ n * psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) s -
        ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * ((iteratedPsiDeriv k ψ f a : ℝ) : ℂ)) := by
    rw [mul_sub, mul_sub, ← mul_assoc, ← Complex.cpow_natCast s n, ← Complex.cpow_add _ _ hs_ne,
      show (α : ℂ) - (n : ℂ) + (n : ℂ) = (α : ℂ) by ring, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_natCast s (n - 1 - k),
      ← Complex.cpow_add _ _ hs_ne, ← Complex.cpow_add _ _ hs_ne]
    congr 2
    have hsub : n - 1 - k + k + 1 = n := by omega
    have hcast : ((n - 1 - k : ℕ) : ℂ) + (k : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
    calc (α : ℂ) + (-(k : ℂ) - 1)
        = (α : ℂ) - (n : ℂ) + ((n : ℂ) - (k : ℂ) - 1) := by ring
      _ = (α : ℂ) - (n : ℂ) + ((n - 1 - k : ℕ) : ℂ) := by rw [← hcast]; ring
  have hcongr : EqOn (fun t ↦ ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ))
      (if α = (n : ℝ) then fun t ↦ ((iteratedPsiDeriv n ψ f t : ℝ) : ℂ)
       else fun t ↦ ((psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a
         (iteratedPsiDeriv n ψ f) t : ℝ) : ℂ)) (Ioi a) := fun t _ ↦ by
    dsimp only
    rw [psiCaputoDeriv_def]
    split_ifs <;> rfl
  have hcongr_int :
      PsiLaplaceIntegrableComplex ψ a (fun t ↦ ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ)) s ↔
      PsiLaplaceIntegrableComplex ψ a
        (if α = (n : ℝ) then fun t ↦ ((iteratedPsiDeriv n ψ f t : ℝ) : ℂ)
         else fun t ↦ ((psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a
           (iteratedPsiDeriv n ψ f) t : ℝ) : ℂ)) s := by
    rw [psiLaplaceIntegrableComplex_iff, psiLaplaceIntegrableComplex_iff]
    refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have heq : ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ) =
        (if α = (n : ℝ) then fun t ↦ ((iteratedPsiDeriv n ψ f t : ℝ) : ℂ)
         else fun t ↦ ((psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a
           (iteratedPsiDeriv n ψ f) t : ℝ) : ℂ)) t := hcongr ht
    rw [heq]
  rw [hsum_eq, ← hiter.2, hcongr_int, psiLaplaceTransform_congr hcongr s]
  by_cases hnat : α = (n : ℝ)
  · simp only [hnat, ↓reduceIte]
    rw [Complex.ofReal_natCast, sub_self, Complex.cpow_zero, one_mul]
    exact ⟨hiter.1, hint, rfl⟩
  · simp only [hnat, ↓reduceIte]
    have hpos : 0 < (n : ℝ) - α := by
      have hle : α ≤ (n : ℝ) := Nat.le_ceil α
      exact sub_pos.mpr (lt_of_le_of_ne hle hnat)
    have hrl := psiLaplaceTransform_psiRiemannLiouvilleIntegral hψ hpos hs hint
    refine ⟨hiter.1, hrl.1, ?_⟩
    rw [hrl.2]
    congr 2
    push_cast
    ring

/-- **Lemma 7 (full statement, Eq. (6), `Wanassi_Torres-accepted.tex:284-293`)**: for $\alpha > 0$
with $n = \lceil\alpha\rceil$, if $f \in AC_\psi^n[a, b]$ for every $b > a$ and $f_\psi^{[k]}$
($k = 0, \ldots, n$) has $\psi$-exponential order $c$, then for every complex $s \in \mathbb{C}$
with $\mathrm{Re}(s) > \max(c, 0)$, $f$ and ${}^C D_{a^+}^{\alpha, \psi} f$ are complex
$\psi$-Laplace integrable at $s$ and
$$\mathcal{L}_{\psi, a}\{{}^C D_{a^+}^{\alpha, \psi} f\}(s) =
s^\alpha \left(\mathcal{L}_{\psi, a}\{f\}(s) -
\sum_{k=0}^{n-1} s^{-k - 1} f_\psi^{[k]}(a)\right).$$ -/
theorem psiLaplaceTransform_psiCaputoDeriv {ψ : ℝ → ℝ} {a α c : ℝ} {f : ℝ → ℝ} {s : ℂ}
    (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hs : max c 0 < s.re)
    (hf : ∀ b > a, IsPsiAbsContOn (Nat.ceil α) ψ f a b)
    (hexp : ∀ k ≤ Nat.ceil α, IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ f)) :
    PsiLaplaceIntegrableComplex ψ a (fun t ↦ (f t : ℂ)) s ∧
      PsiLaplaceIntegrableComplex ψ a (fun t ↦ ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ)) s ∧
      psiLaplaceTransform ψ a (fun t ↦ ((psiCaputoDeriv α a ψ f t : ℝ) : ℂ)) s =
        s ^ (α : ℂ) * (psiLaplaceTransform ψ a (fun t ↦ (f t : ℂ)) s -
          ∑ k ∈ Finset.range (Nat.ceil α),
            s ^ (-(k : ℂ) - 1) * ((iteratedPsiDeriv k ψ f a : ℝ) : ℂ)) := by
  set n := Nat.ceil α
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hα
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have htop_ac : ∀ b > a, IsAbsContOn (iteratedPsiDeriv m ψ f) a b := fun b hb ↦ by
    have hfb := hf b hb
    rw [hm] at hfb
    exact hfb.isAbsContOn le_rfl
  have hexp_top : IsPsiExpOrder ψ c (psiDeriv ψ (iteratedPsiDeriv m ψ f)) := by
    rw [← iteratedPsiDeriv_succ, ← Nat.succ_eq_add_one, ← hm]
    exact hexp n le_rfl
  have hint_top : PsiLaplaceIntegrableComplex ψ a
      (fun t ↦ ((iteratedPsiDeriv n ψ f t : ℝ) : ℂ)) s := by
    have h := psiLaplaceIntegrableComplex_psiDeriv_of_isAbsContOn_isPsiExpOrder hψ htop_ac hexp_top
      (lt_of_le_of_lt (le_max_left _ _) hs)
    simpa only [hm, Nat.succ_eq_add_one, iteratedPsiDeriv_succ] using h
  exact psiLaplaceTransform_psiCaputoDeriv_of_integrable hψ hα
    (lt_of_le_of_lt (le_max_right _ _) hs) hf hint_top

/-- Real-frequency specialization of Lemma 7 for $f \in AC_\psi^n[a, b]$ ($\forall b > a$):
if $s > 0$ and $f_\psi^{[n]}$ is $\psi$-Laplace integrable at $s$, then $f$ and
${}^C D_{a^+}^{\alpha, \psi} f$ are $\psi$-Laplace integrable at $s$ and Eq. (6) holds. -/
theorem realPsiLaplaceTransform_psiCaputoDeriv_of_isPsiAbsContOn {ψ : ℝ → ℝ} {a α s : ℝ}
    {f : ℝ → ℝ} (hψ : IsPsiScaleOnIci a ψ) (hα : 0 < α) (hs : 0 < s)
    (hf : ∀ b > a, IsPsiAbsContOn (Nat.ceil α) ψ f a b)
    (hint : PsiLaplaceIntegrable ψ a (iteratedPsiDeriv (Nat.ceil α) ψ f) s) :
    PsiLaplaceIntegrable ψ a f s ∧
      PsiLaplaceIntegrable ψ a (psiCaputoDeriv α a ψ f) s ∧
      realPsiLaplaceTransform ψ a (psiCaputoDeriv α a ψ f) s =
        s ^ α * (realPsiLaplaceTransform ψ a f s -
          ∑ k ∈ Finset.range (Nat.ceil α), s ^ (-(k : ℝ) - 1) * iteratedPsiDeriv k ψ f a) := by
  have hc := psiLaplaceTransform_psiCaputoDeriv_of_integrable hψ hα (s := (s : ℂ))
    (by simpa using hs) hf (psiLaplaceIntegrableComplex_ofReal_iff.mpr hint)
  refine ⟨psiLaplaceIntegrableComplex_ofReal_iff.mp hc.1,
    psiLaplaceIntegrableComplex_ofReal_iff.mp hc.2.1, ?_⟩
  apply Complex.ofReal_injective
  rw [← psiLaplaceTransform_ofReal_eq, hc.2.2, Complex.ofReal_mul, ← Complex.ofReal_cpow hs.le,
    Complex.ofReal_sub, ← psiLaplaceTransform_ofReal_eq, Complex.ofReal_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-(k : ℂ) - 1) = ((-(k : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul]

end ComplexPsiLaplace

end Papers.arxiv_2402_10319
