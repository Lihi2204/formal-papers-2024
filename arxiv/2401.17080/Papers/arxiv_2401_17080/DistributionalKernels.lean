module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import Papers.arxiv_2401_17080.ModalODE
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.SmulLeft

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Distributional Modal Green's Kernels and Radial Euler Derivatives

Formalizes the distributional calculus on the open half-line $(0, \infty)$, the distributional
outgoing modal Green's equation and integral solution formula for $\mathfrak{L}_\ell$, the
auxiliary kernels $\mathsf{G}_\ell^+$, $\mathsf{T}_\ell^+$, $\mathsf{Q}_\ell^+$, the radial
independence of $\mathfrak{p}(s)/s^2$, and the distributional radial Euler derivatives of
$\mathsf{G}_\ell^+$ and $G_\ell^{\mathrm{PP}}$ from Ha Pham, Florian Faucher, Damien Fournier,
Hélène Barucq, and Laurent Gizon, *Assembling algorithm for Green's tensors and absorbing
boundary conditions for Galbrun's equation in radial symmetry* (`arXiv:2401.17080v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_17080.Ioi0`, `diracIoi`, `gluedFun`, `gluedDist`,
  `lineDerivOp_one_gluedDist`, `eulerDerivDist`, `smulLeftCLM_id_diracIoi`,
  `eulerDerivDist_gluedDist`: Open half-line $(0, \infty)$, complex Dirac distribution,
  Heaviside-glued distributions, jump-derivative formula, and distributional Euler operator
  $r \partial_r$ on $\mathcal{D}'((0, \infty), \mathbb{C})$.
- `Papers.arxiv_2401_17080.SolarBackground.modalGreenPlusDist`,
  `lineDerivOp_one_modalGreenPlusDist`, `lineDerivOp_two_modalGreenPlusDist`,
  `LoriginFormalAdjoint`, `integral_modalGreenPlus_LoriginFormalAdjoint`,
  `Lorigin_integral_modalGreenPlus`: Distributional derivatives of $G_\ell^+(\cdot, s)$, weak
  Green's identity $\mathfrak{L}_\ell G_\ell^+(\cdot, s) = \delta(\cdot - s)$, and classical
  solution formula
  $a_\ell^m(r) = \int_0^\infty G_\ell^+(r, s) \mathfrak{f}_\ell^m(s)\,\mathrm{d}s$.
- `Papers.arxiv_2401_17080.auxG`, `auxT`, `auxQ`, `eulerDerivDist_auxG_left`,
  `eulerDerivDist_auxG_right`, `mixed_eulerDerivDist_auxG_right`,
  `mixed_eulerDerivDist_auxG_left`: Auxiliary glued kernels and their first and mixed radial Euler
  derivatives in $\mathcal{D}'((0, \infty), \mathbb{C})$.
- `Papers.arxiv_2401_17080.SolarBackground.frakP`, `greenPP`, `greenPP_eq_auxG_mul_frakP`,
  `deriv_frakP_div_sq_eq_zero`, `frakP_div_sq_eq`, `frakP_div_sq_eq_inv_wronskian`,
  `eulerDerivDist_greenPP_left`, `eulerDerivDist_greenPP_right`,
  `mixed_eulerDerivDist_greenPP`, `mixed_eulerDerivDist_greenPP_of_s`,
  `mixed_eulerDerivDist_greenPP_left`: Constancy of $\mathfrak{p}(s)/s^2$ and distributional
  radial Euler derivatives of $G_\ell^{\mathrm{PP}}$.

## Source correspondence

- `sections/3.forward.tex`: Equations `inta_green`, `eq:Gplus-main`, `G+_phitdphi:def`,
  `primker` (`sfGell::def`, `sfTell::def`, `sfQell::def`), `eq:mathfrakp`, `GPP`, `GPP_sfG`,
  Lemma `Green3dcoeff::lem`, Lemma `Green3dcoeff::lem2`, Remark `independ_s_p_s2::rmk`, and
  Corollary `derGPP::cor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17080

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

/-! ### Open half-line `Ioi0` and Heaviside-glued distributional calculus -/

/-- The open positive half-line $(0, \infty)$ as an open subset of $\mathbb{R}$. -/
def Ioi0 : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

@[simp] theorem coe_Ioi0 : (Ioi0 : Set ℝ) = Set.Ioi 0 := by rfl

@[simp] theorem mem_Ioi0 {r : ℝ} : r ∈ Ioi0 ↔ 0 < r := by rfl

/-- Complex-valued Dirac delta distribution
$\delta_s \in \mathcal{D}'((0, \infty), \mathbb{C})$. -/
def diracIoi (s : ℝ) : 𝓓'(Ioi0, ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.delta s)

theorem diracIoi_def (s : ℝ) :
    diracIoi s = Distribution.mapCLM Complex.ofRealCLM (Distribution.delta s) := by rfl

@[simp] theorem diracIoi_apply (s : ℝ) (φ : 𝓓(Ioi0, ℝ)) :
    diracIoi s φ = (φ s : ℂ) := by rfl

@[simp] theorem complexPairing_diracIoi (s : ℝ) (φ : 𝓓(Ioi0, ℂ)) :
    (diracIoi s).complexPairing φ = φ s := by
  rw [diracIoi_def]
  exact Distribution.complexPairing_mapCLM_ofRealCLM_delta s φ

private theorem exists_Ioo_subset_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    (hK_sub : K ⊆ Set.Ioi 0) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ a b : ℝ, 0 < a ∧ a < s₀ ∧ s₀ < b ∧ K ⊆ Set.Ioo a b := by
  let K' : Set ℝ := K ∪ {s₀}
  have hK'_comp : IsCompact K' := hK.union isCompact_singleton
  have hK'_ne : K'.Nonempty := ⟨s₀, Or.inr rfl⟩
  have hK'_sub : K' ⊆ Set.Ioi 0 := Set.union_subset hK_sub (Set.singleton_subset_iff.mpr hs₀)
  have hm_pos : 0 < sInf K' := hK'_sub (hK'_comp.sInf_mem hK'_ne)
  have hs₀_mem : s₀ ∈ K' := Or.inr rfl
  refine ⟨sInf K' / 2, sSup K' + 1, by linarith, ?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · linarith [csInf_le hK'_comp.bddBelow hs₀_mem]
  · linarith [le_csSup hK'_comp.bddAbove hs₀_mem]
  · linarith [csInf_le hK'_comp.bddBelow (Or.inl ht : t ∈ K')]
  · linarith [le_csSup hK'_comp.bddAbove (Or.inl ht : t ∈ K')]

private theorem integral_eq_add_intervalIntegral {f : ℝ → ℂ} {a s₀ b : ℝ}
    (has : a < s₀) (hsb : s₀ < b) (hsupp : ∀ t, t ∉ Set.Ioo a b → f t = 0)
    (hint₁ : IntervalIntegrable f volume a s₀) (hint₂ : IntervalIntegrable f volume s₀ b) :
    (∫ t, f t) = (∫ t in a..s₀, f t) + (∫ t in s₀..b, f t) := by
  have hcompl : ∀ t ∉ Set.Ioc a b, f t = 0 := fun t ht ↦
    hsupp t fun h ↦ ht ⟨h.1, le_of_lt h.2⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (le_of_lt (lt_trans has hsb)),
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]

private theorem intervalIntegral_congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hfg : ∀ t ∈ Set.Ioo a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc] at hg ⊢
  exact hg.congr_fun (fun t ht ↦ (hfg t ht).symm) measurableSet_Ioo

private theorem ofFun_Ioi0_const_mul (c : ℂ) (f : ℝ → ℂ) :
    Distribution.ofFun Ioi0 (fun t ↦ c * f t) volume ⊤ =
      c • Distribution.ofFun Ioi0 f volume ⊤ := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_smul]
    exact Distribution.ofFun_zero
  · by_cases hf : LocallyIntegrableOn f Ioi0 volume
    · ext φ
      have hcf : LocallyIntegrableOn (c • f) Ioi0 volume := hf.smul c
      change Distribution.ofFun Ioi0 (c • f) volume ⊤ φ = c * Distribution.ofFun Ioi0 f volume ⊤ φ
      rw [Distribution.ofFun_apply hcf, Distribution.ofFun_apply hf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [Pi.smul_apply, real_smul, smul_eq_mul]
      ring
    · have hcf : ¬ LocallyIntegrableOn (c • f) Ioi0 volume := by
        rw [locallyIntegrableOn_smul_iff]
        push Not
        exact ⟨hc, hf⟩
      change Distribution.ofFun Ioi0 (c • f) volume ⊤ = _
      rw [Distribution.ofFun_eq_zero hcf, Distribution.ofFun_eq_zero hf, smul_zero]

/-- Two-sided Heaviside-glued function
$\mathrm{H}(s_0 - t) u_1(t) + \mathrm{H}(t - s_0) u_2(t)$. -/
def gluedFun (u₁ u₂ : ℝ → ℂ) (s₀ t : ℝ) : ℂ :=
  heaviside (s₀ - t) * u₁ t + heaviside (t - s₀) * u₂ t

theorem gluedFun_def (u₁ u₂ : ℝ → ℂ) (s₀ t : ℝ) :
    gluedFun u₁ u₂ s₀ t = heaviside (s₀ - t) * u₁ t + heaviside (t - s₀) * u₂ t := by rfl

theorem gluedFun_of_lt (u₁ u₂ : ℝ → ℂ) {s₀ t : ℝ} (ht : t < s₀) :
    gluedFun u₁ u₂ s₀ t = u₁ t := by
  rw [gluedFun_def, heaviside_of_pos (sub_pos.mpr ht), heaviside_of_neg (sub_neg.mpr ht)]
  ring

theorem gluedFun_of_gt (u₁ u₂ : ℝ → ℂ) {s₀ t : ℝ} (ht : s₀ < t) :
    gluedFun u₁ u₂ s₀ t = u₂ t := by
  rw [gluedFun_def, heaviside_of_neg (sub_neg.mpr ht), heaviside_of_pos (sub_pos.mpr ht)]
  ring

@[simp] theorem gluedFun_diag (u₁ u₂ : ℝ → ℂ) (s₀ : ℝ) :
    gluedFun u₁ u₂ s₀ s₀ = (u₁ s₀ + u₂ s₀) / 2 := by
  rw [gluedFun_def, sub_self, heaviside_zero]; ring

private theorem gluedFun_eq_indicator_add (u₁ u₂ : ℝ → ℂ) (s₀ : ℝ) :
    gluedFun u₁ u₂ s₀ =
      Set.indicator (Set.Iio s₀) u₁ + Set.indicator (Set.Ioi s₀) u₂ +
        Set.indicator ({s₀} : Set ℝ) (fun t ↦ (u₁ t + u₂ t) / 2) := by
  ext t
  simp only [gluedFun_def, Pi.add_apply]
  rcases lt_trichotomy t s₀ with ht | rfl | ht
  · rw [heaviside_of_pos (sub_pos.mpr ht), heaviside_of_neg (sub_neg.mpr ht),
      Set.indicator_of_mem ht, Set.indicator_of_notMem (not_lt.mpr ht.le),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (ne_of_lt ht))]; ring
  · rw [sub_self, heaviside_zero, Set.indicator_of_notMem (lt_irrefl t),
      Set.indicator_of_notMem (lt_irrefl t), Set.indicator_of_mem (Set.mem_singleton t)]; ring
  · rw [heaviside_of_neg (sub_neg.mpr ht), heaviside_of_pos (sub_pos.mpr ht),
      Set.indicator_of_notMem (not_lt.mpr ht.le), Set.indicator_of_mem ht,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (ne_of_gt ht))]; ring

theorem heaviside_add_neg (x : ℝ) : heaviside x + heaviside (-x) = 1 := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [heaviside_of_pos hx, heaviside_of_neg (neg_lt_zero.mpr hx), add_zero]
  · rw [neg_zero, heaviside_zero]; ring
  · rw [heaviside_of_neg hx, heaviside_of_pos (neg_pos.mpr hx), zero_add]

/-- Local integrability on $(0, \infty)$ of a Heaviside-glued pair of continuous functions. -/
theorem locallyIntegrableOn_gluedFun {u₁ u₂ : ℝ → ℂ} (s₀ : ℝ)
    (hu₁ : ContinuousOn u₁ (Set.Ioi 0)) (hu₂ : ContinuousOn u₂ (Set.Ioi 0)) :
    LocallyIntegrableOn (gluedFun u₁ u₂ s₀) Ioi0 volume := by
  rw [coe_Ioi0, gluedFun_eq_indicator_add, locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK_sub hK_comp
  have hi₁ : IntegrableOn (Set.indicator (Set.Iio s₀) u₁) K volume :=
    ((hu₁.mono hK_sub).integrableOn_compact (μ := volume) hK_comp).indicator measurableSet_Iio
  have hi₂ : IntegrableOn (Set.indicator (Set.Ioi s₀) u₂) K volume :=
    ((hu₂.mono hK_sub).integrableOn_compact (μ := volume) hK_comp).indicator measurableSet_Ioi
  have hi₃ : IntegrableOn (Set.indicator ({s₀} : Set ℝ) (fun t ↦ (u₁ t + u₂ t) / 2)) K volume :=
    ((((hu₁.mono hK_sub).add (hu₂.mono hK_sub)).div_const 2).integrableOn_compact
      (μ := volume) hK_comp).indicator (measurableSet_singleton s₀)
  exact (hi₁.add hi₂).add hi₃

/-- Regular distribution on $(0, \infty)$ induced by `gluedFun u₁ u₂ s₀`. -/
def gluedDist (u₁ u₂ : ℝ → ℂ) (s₀ : ℝ) : 𝓓'(Ioi0, ℂ) :=
  Distribution.ofFun Ioi0 (gluedFun u₁ u₂ s₀) volume ⊤

theorem gluedDist_def (u₁ u₂ : ℝ → ℂ) (s₀ : ℝ) :
    gluedDist u₁ u₂ s₀ = Distribution.ofFun Ioi0 (gluedFun u₁ u₂ s₀) volume ⊤ := by rfl

theorem gluedDist_apply {u₁ u₂ : ℝ → ℂ} (s₀ : ℝ)
    (hu₁ : ContinuousOn u₁ (Set.Ioi 0)) (hu₂ : ContinuousOn u₂ (Set.Ioi 0))
    (φ : 𝓓(Ioi0, ℝ)) :
    gluedDist u₁ u₂ s₀ φ = ∫ t, (φ t : ℂ) * gluedFun u₁ u₂ s₀ t := by
  rw [gluedDist_def, Distribution.ofFun_apply (locallyIntegrableOn_gluedFun s₀ hu₁ hu₂)]
  simp only [real_smul]

theorem complexPairing_gluedDist {u₁ u₂ : ℝ → ℂ} (s₀ : ℝ)
    (hu₁ : ContinuousOn u₁ (Set.Ioi 0)) (hu₂ : ContinuousOn u₂ (Set.Ioi 0))
    (φ : 𝓓(Ioi0, ℂ)) :
    (gluedDist u₁ u₂ s₀).complexPairing φ = ∫ t, φ t * gluedFun u₁ u₂ s₀ t :=
  Distribution.complexPairing_ofFun (locallyIntegrableOn_gluedFun s₀ hu₁ hu₂) φ

/-- Distributional jump-derivative formula on $(0, \infty)$: differentiating
$\mathrm{H}(s_0 - t) u_1(t) + \mathrm{H}(t - s_0) u_2(t)$ yields the glued classical derivatives
plus $(u_2(s_0) - u_1(s_0)) \delta_{s_0}$. -/
theorem lineDerivOp_one_gluedDist {u₁ u₂ : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hu₁ : DifferentiableOn ℝ u₁ (Set.Ioi 0)) (hu₂ : DifferentiableOn ℝ u₂ (Set.Ioi 0))
    (hdu₁ : ContinuousOn (deriv u₁) (Set.Ioi 0)) (hdu₂ : ContinuousOn (deriv u₂) (Set.Ioi 0)) :
    ∂_{(1 : ℝ)} (gluedDist u₁ u₂ s₀) =
      gluedDist (deriv u₁) (deriv u₂) s₀ + (u₂ s₀ - u₁ s₀) • diracIoi s₀ := by
  ext φ
  obtain ⟨a, b, ha_pos, has, hsb, hsupp⟩ :=
    exists_Ioo_subset_of_isCompact φ.hasCompactSupport φ.tsupport_subset hs₀
  have hφ_zero : ∀ t, t ∉ Set.Ioo a b → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hsupp hm)
  have hdφ_zero : ∀ t, t ∉ Set.Ioo a b → deriv (φ : ℝ → ℝ) t = 0 := fun t ht ↦ by
    rw [← TestFunction.lineDerivOp_one_apply_eq_deriv φ t]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      ht (hsupp (TestFunction.tsupport_lineDerivOp_subset φ (1 : ℝ) hm))
  have hφ_diff : Differentiable ℝ (φ : ℝ → ℝ) := φ.contDiff.differentiable (by simp)
  have hdφ_cont : Continuous (deriv (φ : ℝ → ℝ)) := φ.contDiff.continuous_deriv (by simp)
  have hsub₁ : Set.uIcc a s₀ ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le has.le]; exact fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  have hsub₂ : Set.uIcc s₀ b ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hsb.le]; exact fun t ht ↦ lt_of_lt_of_le hs₀ ht.1
  have hi_u₁ : IntervalIntegrable (fun t ↦ ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * u₁ t) volume a s₀ :=
    (((Complex.ofRealCLM.continuous.comp hdφ_cont).continuousOn).fun_mul
      (hu₁.continuousOn.mono hsub₁)).intervalIntegrable
  have hi_du₁ : IntervalIntegrable (fun t ↦ (φ t : ℂ) * deriv u₁ t) volume a s₀ :=
    (((Complex.ofRealCLM.continuous.comp φ.continuous).continuousOn).fun_mul
      (hdu₁.mono hsub₁)).intervalIntegrable
  have hi_u₂ : IntervalIntegrable (fun t ↦ ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * u₂ t) volume s₀ b :=
    (((Complex.ofRealCLM.continuous.comp hdφ_cont).continuousOn).fun_mul
      (hu₂.continuousOn.mono hsub₂)).intervalIntegrable
  have hi_du₂ : IntervalIntegrable (fun t ↦ (φ t : ℂ) * deriv u₂ t) volume s₀ b :=
    (((Complex.ofRealCLM.continuous.comp φ.continuous).continuousOn).fun_mul
      (hdu₂.mono hsub₂)).intervalIntegrable
  have hftc₁ : (∫ t in a..s₀, (((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * u₁ t + (φ t : ℂ) * deriv u₁ t)) =
      (φ s₀ : ℂ) * u₁ s₀ := by
    have hd : ∀ t ∈ Set.uIcc a s₀, HasDerivAt (fun x ↦ (φ x : ℂ) * u₁ x)
        (((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * u₁ t + (φ t : ℂ) * deriv u₁ t) t := fun t ht ↦
      ((hφ_diff t).hasDerivAt.ofReal_comp).fun_mul
        (((hu₁ t (hsub₁ ht)).differentiableAt (Ioi_mem_nhds (hsub₁ ht))).hasDerivAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi_u₁.add hi_du₁),
      hφ_zero a (fun h ↦ lt_irrefl a h.1), Complex.ofReal_zero, zero_mul, sub_zero]
  have hftc₂ : (∫ t in s₀..b, (((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * u₂ t + (φ t : ℂ) * deriv u₂ t)) =
      -((φ s₀ : ℂ) * u₂ s₀) := by
    have hd : ∀ t ∈ Set.uIcc s₀ b, HasDerivAt (fun x ↦ (φ x : ℂ) * u₂ x)
        (((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * u₂ t + (φ t : ℂ) * deriv u₂ t) t := fun t ht ↦
      ((hφ_diff t).hasDerivAt.ofReal_comp).fun_mul
        (((hu₂ t (hsub₂ ht)).differentiableAt (Ioi_mem_nhds (hsub₂ ht))).hasDerivAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi_u₂.add hi_du₂),
      hφ_zero b (fun h ↦ lt_irrefl b h.2), Complex.ofReal_zero, zero_mul, zero_sub]
  rw [intervalIntegral.integral_add hi_u₁ hi_du₁] at hftc₁
  rw [intervalIntegral.integral_add hi_u₂ hi_du₂] at hftc₂
  rw [Distribution.lineDerivOp_apply_apply, map_neg,
    gluedDist_apply s₀ hu₁.continuousOn hu₂.continuousOn]
  have hderiv_eq : (∫ t, ((∂_{(1 : ℝ)} φ t : ℝ) : ℂ) * gluedFun u₁ u₂ s₀ t) =
      ∫ t, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * gluedFun u₁ u₂ s₀ t :=
    integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only
      rw [TestFunction.lineDerivOp_one_apply_eq_deriv])
  rw [hderiv_eq, integral_eq_add_intervalIntegral has hsb (fun t ht ↦ by simp [hdφ_zero t ht])
      (intervalIntegrable_congr_Ioo has hi_u₁ fun t ht ↦ by rw [gluedFun_of_lt _ _ ht.2])
      (intervalIntegrable_congr_Ioo hsb hi_u₂ fun t ht ↦ by rw [gluedFun_of_gt _ _ ht.1]),
    intervalIntegral_congr_Ioo has (fun t ht ↦ by rw [gluedFun_of_lt _ _ ht.2]),
    intervalIntegral_congr_Ioo hsb (fun t ht ↦ by rw [gluedFun_of_gt _ _ ht.1])]
  simp only [add_apply, smul_apply, smul_eq_mul, diracIoi_apply, gluedDist_apply s₀ hdu₁ hdu₂]
  rw [integral_eq_add_intervalIntegral has hsb (fun t ht ↦ by simp [hφ_zero t ht])
      (intervalIntegrable_congr_Ioo has hi_du₁ fun t ht ↦ by rw [gluedFun_of_lt _ _ ht.2])
      (intervalIntegrable_congr_Ioo hsb hi_du₂ fun t ht ↦ by rw [gluedFun_of_gt _ _ ht.1]),
    intervalIntegral_congr_Ioo
      (f := fun t ↦ (φ t : ℂ) * gluedFun (deriv u₁) (deriv u₂) s₀ t) has
      (fun t ht ↦ by rw [gluedFun_of_lt _ _ ht.2]),
    intervalIntegral_congr_Ioo
      (f := fun t ↦ (φ t : ℂ) * gluedFun (deriv u₁) (deriv u₂) s₀ t) hsb
      (fun t ht ↦ by rw [gluedFun_of_gt _ _ ht.1])]
  linear_combination -(hftc₁ + hftc₂)

/-- Distributional radial Euler derivative operator $r \partial_r$ on
$\mathcal{D}'((0, \infty), \mathbb{C})$. -/
def eulerDerivDist : 𝓓'(Ioi0, ℂ) →L[ℝ] 𝓓'(Ioi0, ℂ) :=
  (Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) contDiff_id).comp
    (Distribution.lineDerivCLM (1 : ℝ))

theorem eulerDerivDist_def :
    eulerDerivDist =
      (Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) contDiff_id).comp
        (Distribution.lineDerivCLM (1 : ℝ)) := by rfl

theorem eulerDerivDist_apply (T : 𝓓'(Ioi0, ℂ)) (φ : 𝓓(Ioi0, ℝ)) :
    eulerDerivDist T φ = -T (∂_{(1 : ℝ)} (TestFunction.smulLeftCLM contDiff_id φ)) := by
  rw [eulerDerivDist_def, ContinuousLinearMap.comp_apply, Distribution.smulLeftCLM_apply,
    ← Distribution.lineDerivOp_eq_lineDerivCLM, Distribution.lineDerivOp_apply_apply, map_neg]

theorem complexPairing_eulerDerivDist (T : 𝓓'(Ioi0, ℂ)) (φ : 𝓓(Ioi0, ℂ)) :
    (eulerDerivDist T).complexPairing φ =
      -T.complexPairing (∂_{(1 : ℝ)} (TestFunction.smulLeftCLM contDiff_id φ)) := by
  rw [eulerDerivDist_def, ContinuousLinearMap.comp_apply,
    Distribution.complexPairing_smulLeftCLM, ← Distribution.lineDerivOp_eq_lineDerivCLM,
    Distribution.complexPairing_lineDerivOp]

theorem eulerDerivDist_smul (c : ℂ) (T : 𝓓'(Ioi0, ℂ)) :
    eulerDerivDist (c • T) = c • eulerDerivDist T := by
  ext φ
  simp only [eulerDerivDist_apply, smul_apply, smul_eq_mul]
  ring

/-- Multiplying the Dirac distribution $\delta_{s_0}$ by the coordinate function $r \mapsto r$
yields $s_0 \delta_{s_0}$. -/
theorem smulLeftCLM_id_diracIoi (s₀ : ℝ) :
    Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) contDiff_id (diracIoi s₀) =
      (s₀ : ℂ) • diracIoi s₀ := by
  ext φ
  simp [Distribution.smulLeftCLM_apply, TestFunction.smulLeftCLM_apply]

private theorem smulLeftCLM_c_smul {g : ℝ → ℝ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (c : ℂ) (T : 𝓓'(Ioi0, ℂ)) :
    Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) hg (c • T) =
      c • Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) hg T := by
  ext φ
  simp [Distribution.smulLeftCLM_apply]

private theorem smulLeftCLM_id_gluedDist {v₁ v₂ : ℝ → ℂ} (s₀ : ℝ)
    (hv₁ : ContinuousOn v₁ (Set.Ioi 0)) (hv₂ : ContinuousOn v₂ (Set.Ioi 0)) :
    Distribution.smulLeftCLM (Ω := Ioi0) (F := ℂ) contDiff_id (gluedDist v₁ v₂ s₀) =
      gluedDist (fun t ↦ (t : ℂ) * v₁ t) (fun t ↦ (t : ℂ) * v₂ t) s₀ := by
  ext φ
  have hcid : ContinuousOn (fun t : ℝ ↦ (t : ℂ)) (Set.Ioi 0) :=
    Complex.ofRealCLM.continuous.continuousOn
  rw [Distribution.smulLeftCLM_apply, gluedDist_apply s₀ hv₁ hv₂,
    gluedDist_apply s₀ (hcid.fun_mul hv₁) (hcid.fun_mul hv₂)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [TestFunction.smulLeftCLM_apply, id_eq, smul_eq_mul, Complex.ofReal_mul, gluedFun_def]
  ring

/-- Distributional radial Euler derivative of a Heaviside-glued pair of $C^1$ functions on
$(0, \infty)$. -/
theorem eulerDerivDist_gluedDist {u₁ u₂ : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hu₁ : DifferentiableOn ℝ u₁ (Set.Ioi 0)) (hu₂ : DifferentiableOn ℝ u₂ (Set.Ioi 0))
    (hdu₁ : ContinuousOn (deriv u₁) (Set.Ioi 0)) (hdu₂ : ContinuousOn (deriv u₂) (Set.Ioi 0)) :
    eulerDerivDist (gluedDist u₁ u₂ s₀) =
      gluedDist (fun t ↦ (t : ℂ) * deriv u₁ t) (fun t ↦ (t : ℂ) * deriv u₂ t) s₀ +
        ((s₀ : ℂ) * (u₂ s₀ - u₁ s₀)) • diracIoi s₀ := by
  rw [eulerDerivDist_def, ContinuousLinearMap.comp_apply,
    ← Distribution.lineDerivOp_eq_lineDerivCLM,
    lineDerivOp_one_gluedDist hs₀ hu₁ hu₂ hdu₁ hdu₂, map_add,
    smulLeftCLM_id_gluedDist s₀ hdu₁ hdu₂, smulLeftCLM_c_smul, smulLeftCLM_id_diracIoi,
    smul_smul, mul_comm]

/-! ### Distributional outgoing modal Green's equation and integral solution -/

namespace SolarBackground

variable (B : SolarBackground)

/-- Outgoing modal Green's kernel $r \mapsto G_\ell^+(r, s)$ viewed as a distribution in
$\mathcal{D}'((0, \infty), \mathbb{C})$. -/
def modalGreenPlusDist (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (s : ℝ) : 𝓓'(Ioi0, ℂ) :=
  Distribution.ofFun Ioi0 (fun r ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus r s) volume ⊤

theorem modalGreenPlusDist_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (s : ℝ) :
    B.modalGreenPlusDist ω ℓ ϕ ϕPlus s =
      Distribution.ofFun Ioi0 (fun r ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus r s) volume ⊤ := by rfl

private theorem modalGreenPlusDist_eq_gluedDist (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (s : ℝ) :
    B.modalGreenPlusDist ω ℓ ϕ ϕPlus s =
      gluedDist (fun r ↦ ϕ r * ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s))
        (fun r ↦ ϕ s * ϕPlus r / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) s := by
  rw [modalGreenPlusDist_def, gluedDist_def]
  congr 1; ext r
  rw [B.modalGreenPlus_def, gluedFun_def]
  ring

/-- First distributional radial derivative of $G_\ell^+(\cdot, s)$: the diagonal value jump
cancels, leaving the glued classical first derivatives. -/
theorem lineDerivOp_one_modalGreenPlusDist (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ}
    (hs : 0 < s) (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    ∂_{(1 : ℝ)} (B.modalGreenPlusDist ω ℓ ϕ ϕPlus s) =
      gluedDist (fun r ↦ deriv ϕ r * ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s))
        (fun r ↦ ϕ s * deriv ϕPlus r / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) s := by
  rw [B.modalGreenPlusDist_eq_gluedDist]
  set D : ℂ := B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s
  have hdϕ := hϕ.differentiableOn one_ne_zero
  have hdϕP := hϕPlus.differentiableOn one_ne_zero
  have hcϕ := hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hcϕP := hϕPlus.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have h1 : deriv (fun r ↦ ϕ r * ϕPlus s / D) = fun r ↦ deriv ϕ r * ϕPlus s / D := by
    ext r; rw [show (fun t ↦ ϕ t * ϕPlus s / D) = fun t ↦ (ϕPlus s / D) * ϕ t by ext; ring,
      deriv_const_mul_field]; ring
  have h2 : deriv (fun r ↦ ϕ s * ϕPlus r / D) = fun r ↦ ϕ s * deriv ϕPlus r / D := by
    ext r; rw [show (fun t ↦ ϕ s * ϕPlus t / D) = fun t ↦ (ϕ s / D) * ϕPlus t by ext; ring,
      deriv_const_mul_field]; ring
  rw [lineDerivOp_one_gluedDist hs
      ((hdϕ.fun_mul (differentiableOn_const _)).div_const D)
      (((differentiableOn_const _).fun_mul hdϕP).div_const D)
      (by
        rw [h1]
        exact (hcϕ.fun_mul continuousOn_const).div_const D)
      (by
        rw [h2]
        exact (continuousOn_const.fun_mul hcϕP).div_const D),
    h1, h2, sub_self, zero_smul, add_zero]

/-- Second distributional radial derivative of $G_\ell^+(\cdot, s)$: produces the glued second
derivatives plus $(1 / \tilde{q}_1(s)) \delta_s$. -/
theorem lineDerivOp_two_modalGreenPlusDist (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ}
    (hs : 0 < s) (hϕ : ContDiffOn ℝ 2 ϕ (Set.Ioi 0))
    (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0)) (hW : wronskian ϕ ϕPlus s ≠ 0) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (B.modalGreenPlusDist ω ℓ ϕ ϕPlus s)) =
      gluedDist (fun r ↦ deriv (deriv ϕ) r * ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s))
        (fun r ↦ ϕ s * deriv (deriv ϕPlus) r / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) s +
        (1 / B.qTilde1 ω ℓ s) • diracIoi s := by
  rw [B.lineDerivOp_one_modalGreenPlusDist ω ℓ hs (hϕ.of_le (by norm_num))
      (hϕPlus.of_le (by norm_num))]
  set D : ℂ := B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s
  have hϕ1 : ContDiffOn ℝ 1 (deriv ϕ) (Set.Ioi 0) := hϕ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hϕP1 : ContDiffOn ℝ 1 (deriv ϕPlus) (Set.Ioi 0) :=
    hϕPlus.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h1 : deriv (fun r ↦ deriv ϕ r * ϕPlus s / D) =
      fun r ↦ deriv (deriv ϕ) r * ϕPlus s / D := by
    ext r; rw [show (fun t ↦ deriv ϕ t * ϕPlus s / D) =
      fun t ↦ (ϕPlus s / D) * deriv ϕ t by ext; ring, deriv_const_mul_field]; ring
  have h2 : deriv (fun r ↦ ϕ s * deriv ϕPlus r / D) =
      fun r ↦ ϕ s * deriv (deriv ϕPlus) r / D := by
    ext r; rw [show (fun t ↦ ϕ s * deriv ϕPlus t / D) =
      fun t ↦ (ϕ s / D) * deriv ϕPlus t by ext; ring, deriv_const_mul_field]; ring
  rw [lineDerivOp_one_gluedDist hs
      (((hϕ1.differentiableOn one_ne_zero).fun_mul (differentiableOn_const _)).div_const D)
      (((differentiableOn_const _).fun_mul (hϕP1.differentiableOn one_ne_zero)).div_const D)
      (by
        rw [h1]
        exact ((hϕ1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).fun_mul
          continuousOn_const).div_const D)
      (by
        rw [h2]
        exact (continuousOn_const.fun_mul
          (hϕP1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).div_const D),
    h1, h2]
  dsimp only [D]
  rw [B.modalGreenPlus_deriv_jump ω ℓ ϕ ϕPlus hW]

/-- Formal transpose $(\mathfrak{L}_\ell^* \varphi)(r) =
(\tilde{q}_1 \varphi)''(r) - (\tilde{q}_2 \varphi)'(r) + \tilde{q}_3(r) \varphi(r)$ of the
standard-form modal ODE operator. -/
def LoriginFormalAdjoint (ω : ℝ) (ℓ : ℕ) (φ : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv (fun t ↦ B.qTilde1 ω ℓ t * φ t)) r -
    deriv (fun t ↦ B.qTilde2 ω ℓ t * φ t) r + B.qTilde3 ω ℓ r * φ r

theorem LoriginFormalAdjoint_def (ω : ℝ) (ℓ : ℕ) (φ : ℝ → ℂ) (r : ℝ) :
    B.LoriginFormalAdjoint ω ℓ φ r =
      deriv (deriv (fun t ↦ B.qTilde1 ω ℓ t * φ t)) r -
        deriv (fun t ↦ B.qTilde2 ω ℓ t * φ t) r + B.qTilde3 ω ℓ r * φ r := by rfl

private theorem contDiffOn_invScaleHeight_gp :
    ContDiffOn ℝ 1 (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) (Set.Ioi 0) := by
  have hgp : ContDiffOn ℝ 2 (fun t ↦ B.gamma t * B.p0 t) (Set.Ioi 0) :=
    (B.contDiff_gamma.mono Set.Ioi_subset_Ici_self).mul
      ((B.contDiff_p0.of_le (by norm_num)).mono Set.Ioi_subset_Ici_self)
  have hfun : invScaleHeight (fun t ↦ B.gamma t * B.p0 t) =
      fun t ↦ -(deriv (fun s ↦ B.gamma s * B.p0 s) t) / (B.gamma t * B.p0 t) :=
    funext fun t ↦ invScaleHeight_def _ t
  rw [hfun]
  exact (hgp.deriv_of_isOpen isOpen_Ioi (by norm_num)).neg.div (hgp.of_le (by norm_num))
    fun r hr ↦ mul_ne_zero (ne_of_gt (B.gamma_pos (le_of_lt hr)))
      (ne_of_gt (B.p0_pos r (le_of_lt hr)))

private theorem contDiffOn_qTilde1 (ω : ℝ) (ℓ : ℕ) (hq1 : ∀ r > 0, B.qTilde1 ω ℓ r ≠ 0) :
    ContDiffOn ℝ 2 (B.qTilde1 ω ℓ) (Set.Ioi 0) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [show B.qTilde1 ω 0 = fun _ ↦ (-1 : ℂ) from funext fun r ↦ B.qTilde1_zero ω r]
    exact contDiffOn_const
  · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    rw [show B.qTilde1 ω ℓ = fun r ↦ -(B.F0 ω r / B.Fell ω ℓ r) from
      funext fun r ↦ B.qTilde1_of_pos ω hℓp r]
    intro r hr
    have hFell_ne : B.Fell ω ℓ r ≠ 0 := fun h0 ↦
      hq1 r hr (by rw [B.qTilde1_of_pos ω hℓp r, h0, div_zero, neg_zero])
    have hinv : ContDiffAt ℝ 2 (fun t ↦ (B.Fell ω ℓ t)⁻¹) r :=
      ((contDiffAt_inv (𝕜 := ℂ) hFell_ne).restrict_scalars ℝ).comp r (B.contDiffAt_Fell ω ℓ hr)
    simpa only [div_eq_mul_inv] using ((B.contDiffAt_F0 ω hr).mul hinv).neg.contDiffWithinAt

private theorem contDiffOn_qTilde2 (ω : ℝ) (ℓ : ℕ) (hq1 : ∀ r > 0, B.qTilde1 ω ℓ r ≠ 0) :
    ContDiffOn ℝ 1 (B.qTilde2 ω ℓ) (Set.Ioi 0) := by
  have hsh : ContDiffOn ℝ 1 (fun r ↦ (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ))
      (Set.Ioi 0) := Complex.ofRealCLM.contDiff.comp_contDiffOn B.contDiffOn_invScaleHeight_gp
  have h2r : ContDiffOn ℝ 1 (fun r : ℝ ↦ (2 : ℂ) / (r : ℂ)) (Set.Ioi 0) := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hinv : ContDiffAt ℝ 1 (fun t : ℝ ↦ ((t : ℂ))⁻¹) r :=
      ((contDiffAt_inv (𝕜 := ℂ) hr0).restrict_scalars ℝ).comp r
        Complex.ofRealCLM.contDiff.contDiffAt
    simpa only [div_eq_mul_inv] using (contDiffAt_const.mul hinv).contDiffWithinAt
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [show B.qTilde2 ω 0 = fun r ↦ (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) -
      2 / (r : ℂ) from funext fun r ↦ B.qTilde2_zero ω r]
    exact hsh.sub h2r
  · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    have hF0 : ContDiffOn ℝ 2 (B.F0 ω) (Set.Ioi 0) :=
      fun r hr ↦ (B.contDiffAt_F0 ω hr).contDiffWithinAt
    have hinv2 : ContDiffOn ℝ 1 (fun r ↦ ((B.Fell ω ℓ r) ^ 2)⁻¹) (Set.Ioi 0) := fun r hr ↦ by
      have hne : B.Fell ω ℓ r ≠ 0 := fun h0 ↦
        hq1 r hr (by rw [B.qTilde1_of_pos ω hℓp r, h0, div_zero, neg_zero])
      exact (((contDiffAt_inv (𝕜 := ℂ) (pow_ne_zero 2 hne)).restrict_scalars ℝ).comp r
        (((B.contDiffAt_Fell ω ℓ hr).of_le (by norm_num)).pow 2)).contDiffWithinAt
    have hfun : B.qTilde2 ω ℓ = fun r ↦
        ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)) * (-B.qTilde1 ω ℓ r) +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r * ((B.Fell ω ℓ r) ^ 2)⁻¹) := by
      ext r; rw [B.qTilde2_of_pos ω hℓp r, B.qTilde1_of_pos ω hℓp r]
      simp only [div_eq_mul_inv]; ring
    rw [hfun]
    exact ((hsh.sub h2r).mul ((B.contDiffOn_qTilde1 ω ℓ hq1).of_le (by norm_num)).neg).add
      (contDiffOn_const.mul ((hF0.deriv_of_isOpen isOpen_Ioi (by norm_num)).mul hinv2))

private theorem continuousOn_qTilde3 (ω : ℝ) (ℓ : ℕ) (hq1 : ∀ r > 0, B.qTilde1 ω ℓ r ≠ 0) :
    ContinuousOn (B.qTilde3 ω ℓ) (Set.Ioi 0) := by
  let ofR : (ℝ → ℝ) → (ℝ → ℂ) := fun g r ↦ (g r : ℂ)
  have hofR : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Ioi 0) → ContinuousOn (ofR g) (Set.Ioi 0) :=
    fun hg ↦ Complex.ofRealCLM.continuous.comp_continuousOn hg
  have hidc : ContinuousOn (ofR id) (Set.Ioi 0) := hofR continuousOn_id
  have hc0sq : ContinuousOn (fun r ↦ B.c0 r ^ 2) (Set.Ioi 0) :=
    B.contDiffOn_c0_sq.continuousOn.mono Set.Ioi_subset_Ici_self
  have hk0 : ContinuousOn (B.k0Sq ω) (Set.Ioi 0) := by
    rw [show B.k0Sq ω = fun r ↦ ((B.Rsun ^ 2 : ℝ) : ℂ) *
      ((((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * ofR (B.Gamma ω) r) /
        ofR (fun t ↦ B.c0 t ^ 2) r) from funext fun r ↦ by rw [B.k0Sq_def, B.sigmaSq_def]]
    exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul
      (hofR ((B.contDiff_Gamma ω).continuousOn.mono Set.Ioi_subset_Ici_self)))).div (hofR hc0sq)
      fun r hr ↦ Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr.le))))
  have hdphi : ContinuousOn (deriv B.phi0Deriv) (Set.Ioi 0) := by
    refine ContinuousOn.congr ?_ fun r hr ↦ B.deriv_phi0Deriv hr
    exact (continuousOn_const.mul (B.contDiff_rho0.continuousOn.mono Set.Ioi_subset_Ici_self)).sub
      ((continuousOn_const.div continuousOn_id fun _ hr ↦ ne_of_gt hr).mul
        fun _ hr ↦ (B.differentiableAt_phi0Deriv hr).continuousAt.continuousWithinAt)
  have hsh_p0 : ContDiffOn ℝ 2 (invScaleHeight B.p0) (Set.Ioi 0) := by
    have hp : ContDiffOn ℝ 3 B.p0 (Set.Ioi 0) := B.contDiff_p0.mono Set.Ioi_subset_Ici_self
    rw [show invScaleHeight B.p0 = fun t ↦ -(deriv B.p0 t) / B.p0 t from
      funext fun t ↦ invScaleHeight_def B.p0 t]
    exact (hp.deriv_of_isOpen isOpen_Ioi (by norm_num)).neg.div (hp.of_le (by norm_num))
      fun r hr ↦ ne_of_gt (B.p0_pos r hr.le)
  have hsh_gp := B.contDiffOn_invScaleHeight_gp.continuousOn
  have hgamma : ContDiffOn ℝ 2 B.gamma (Set.Ioi 0) :=
    B.contDiff_gamma.mono Set.Ioi_subset_Ici_self
  have hbase : ContinuousOn (B.qHat3Base ω) (Set.Ioi 0) := by
    rw [show B.qHat3Base ω = fun r ↦
      -B.k0Sq ω r + ofR (fun t ↦ deriv B.phi0Deriv t / B.c0 t ^ 2) r +
        2 / (ofR id r) ^ 2 + 2 * (ofR (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r / ofR id r -
          ofR (invScaleHeight B.p0) r / (ofR B.gamma r * ofR id r)) from
      funext fun r ↦ B.qHat3Base_def ω r]
    exact (((hk0.neg.add (hofR (hdphi.div hc0sq fun r hr ↦
      pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr.le))))).add
      (continuousOn_const.div (hidc.pow 2) fun _ hr ↦
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)))).add
      (continuousOn_const.mul (((hofR hsh_gp).div hidc fun _ hr ↦
        Complex.ofReal_ne_zero.mpr (ne_of_gt hr)).sub
        ((hofR hsh_p0.continuousOn).div ((hofR hgamma.continuousOn).mul hidc) fun _ hr ↦
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (B.gamma_pos hr.le)))
            (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))))))
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rwa [show B.qTilde3 ω 0 = B.qHat3Base ω from
      funext fun r ↦ by rw [B.qTilde3_def, B.qHat3_zero]]
  · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    have hFell_ne : ∀ r ∈ Set.Ioi 0, B.Fell ω ℓ r ≠ 0 := fun r hr h0 ↦
      hq1 r hr (by rw [B.qTilde1_of_pos ω hℓp r, h0, div_zero, neg_zero])
    have hrat : ContDiffOn ℝ 2 (fun t ↦ invScaleHeight B.p0 t / B.gamma t) (Set.Ioi 0) :=
      hsh_p0.div hgamma fun _ hr ↦ ne_of_gt (B.gamma_pos hr.le)
    have hkB : ContinuousOn B.kBuoyancySq (Set.Ioi 0) :=
      ContinuousOn.congr (((hdphi.div hc0sq fun r hr ↦
        pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr.le))).sub
        (hrat.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).add
        (hrat.continuousOn.mul (hsh_gp.sub hrat.continuousOn))) fun _ hr ↦ B.kBuoyancySq_eq hr
    have hF0 : ContDiffOn ℝ 2 (B.F0 ω) (Set.Ioi 0) :=
      fun r hr ↦ (B.contDiffAt_F0 ω hr).contDiffWithinAt
    have hFell : ContinuousOn (B.Fell ω ℓ) (Set.Ioi 0) :=
      fun r hr ↦ (B.contDiffAt_Fell ω ℓ hr).continuousAt.continuousWithinAt
    rw [show B.qTilde3 ω ℓ = fun r ↦ B.qHat3Base ω r * (B.F0 ω r / B.Fell ω ℓ r) +
      (2 / ofR id r - ofR (invScaleHeight B.p0) r / ofR B.gamma r) *
        (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - ofR B.kBuoyancySq r) / B.Fell ω ℓ r from
      funext fun r ↦ by
        rw [B.qTilde3_def, B.qHat3_of_pos ω hℓp r]
        dsimp only [ofR, id_eq]]
    exact ((hbase.mul (hF0.continuousOn.div hFell hFell_ne)).add
      (((continuousOn_const.div hidc fun _ hr ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hr)).sub
        ((hofR hsh_p0.continuousOn).div (hofR hgamma.continuousOn) fun _ hr ↦
          Complex.ofReal_ne_zero.mpr (ne_of_gt (B.gamma_pos hr.le)))).mul
        ((continuousOn_const.mul (hF0.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).div
          (hFell.pow 2) fun r hr ↦ pow_ne_zero 2 (hFell_ne r hr)))).add
      ((continuousOn_const.mul (hk0.sub (hofR hkB))).div hFell hFell_ne)

/-- Weak distributional Green's equation $\langle \mathfrak{L}_\ell G_\ell^+(\cdot, s), \varphi
\rangle = \varphi(s)$ for every smooth compactly supported test function
$\varphi \in \mathcal{D}((0, \infty), \mathbb{C})$. -/
theorem integral_modalGreenPlus_LoriginFormalAdjoint (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ}
    (hs : 0 < s) (hϕ : ContDiffOn ℝ 2 ϕ (Set.Ioi 0))
    (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0))
    (hodeϕ : ∀ r > 0, B.Lorigin ω ℓ ϕ r = 0)
    (hodeϕPlus : ∀ r > 0, B.Lorigin ω ℓ ϕPlus r = 0)
    (hq1 : ∀ r > 0, B.qTilde1 ω ℓ r ≠ 0) (hW : wronskian ϕ ϕPlus s ≠ 0)
    (φ : 𝓓(Ioi0, ℂ)) :
    (∫ r, B.modalGreenPlus ω ℓ ϕ ϕPlus r s * B.LoriginFormalAdjoint ω ℓ φ r) = φ s := by
  obtain ⟨a, b, ha_pos, has, hsb, hsupp⟩ :=
    exists_Ioo_subset_of_isCompact φ.hasCompactSupport φ.tsupport_subset hs
  have hφ_c2 : ContDiffOn ℝ 2 (φ : ℝ → ℂ) (Set.Ioi 0) := (φ.contDiff.of_le (by simp)).contDiffOn
  have hq1φ_c2 : ContDiffOn ℝ 2 (fun t ↦ B.qTilde1 ω ℓ t * φ t) (Set.Ioi 0) :=
    (B.contDiffOn_qTilde1 ω ℓ hq1).mul hφ_c2
  have hq2φ_c1 : ContDiffOn ℝ 1 (fun t ↦ B.qTilde2 ω ℓ t * φ t) (Set.Ioi 0) :=
    (B.contDiffOn_qTilde2 ω ℓ hq1).mul (hφ_c2.of_le (by norm_num))
  have hadj_cont : ContinuousOn (B.LoriginFormalAdjoint ω ℓ φ) (Set.Ioi 0) := by
    rw [show B.LoriginFormalAdjoint ω ℓ φ = fun r ↦
      deriv (deriv (fun t ↦ B.qTilde1 ω ℓ t * φ t)) r -
        deriv (fun t ↦ B.qTilde2 ω ℓ t * φ t) r + B.qTilde3 ω ℓ r * φ r from
      funext fun r ↦ B.LoriginFormalAdjoint_def ω ℓ φ r]
    exact (((hq1φ_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousOn_deriv_of_isOpen
      isOpen_Ioi le_rfl).sub (hq2φ_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).add
      ((B.continuousOn_qTilde3 ω ℓ hq1).mul hφ_c2.continuousOn)
  have hnhds_zero : ∀ r, r ∉ Set.Ioo a b → (φ : ℝ → ℂ) =ᶠ[nhds r] 0 := fun r hr ↦ by
    filter_upwards [(isClosed_tsupport (φ : ℝ → ℂ)).isOpen_compl.mem_nhds
      fun hm ↦ hr (hsupp hm)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have hzero_out : ∀ r, r ∉ Set.Ioo a b → B.LoriginFormalAdjoint ω ℓ φ r = 0 := fun r hr ↦ by
    have h0 := hnhds_zero r hr
    have h1 : (fun t ↦ B.qTilde1 ω ℓ t * φ t) =ᶠ[nhds r] 0 := h0.mono fun _ ht ↦ by simp [ht]
    have h2 : (fun t ↦ B.qTilde2 ω ℓ t * φ t) =ᶠ[nhds r] 0 := h0.mono fun _ ht ↦ by simp [ht]
    rw [B.LoriginFormalAdjoint_def, h1.deriv.deriv_eq, h2.deriv_eq, h0.eq_of_nhds]; simp
  let J (u : ℝ → ℂ) (r : ℝ) : ℂ :=
    u r * deriv (fun t ↦ B.qTilde1 ω ℓ t * φ t) r -
      deriv u r * (B.qTilde1 ω ℓ r * φ r) - u r * (B.qTilde2 ω ℓ r * φ r)
  have hJ_zero : ∀ (u : ℝ → ℂ) (r : ℝ), r ∉ Set.Ioo a b → J u r = 0 := fun u r hr ↦ by
    have h0 := hnhds_zero r hr
    have h1 : (fun t ↦ B.qTilde1 ω ℓ t * φ t) =ᶠ[nhds r] 0 := h0.mono fun _ ht ↦ by simp [ht]
    simp only [J, h1.deriv_eq, h0.eq_of_nhds, Pi.zero_apply, deriv_zero, mul_zero, sub_zero]
  have hJ_deriv : ∀ {u : ℝ → ℂ}, ContDiffOn ℝ 2 u (Set.Ioi 0) →
      (∀ r > 0, B.Lorigin ω ℓ u r = 0) →
      ∀ r ∈ Set.Ioi 0, HasDerivAt (J u) (u r * B.LoriginFormalAdjoint ω ℓ φ r) r := by
    intro u hu hode r hr
    have hu_d := (hu.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
    have hu'_d := ((hu.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
      (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
    have hq1φ_d := (hq1φ_c2.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
    have hq1φ'_d := ((hq1φ_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
      (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
    have hq2φ_d := (hq2φ_c1.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
    have hstd : B.LoriginStd ω ℓ u r = 0 := by
      rw [← B.Lorigin_eq_LoriginStd ω ℓ hr hu'_d]; exact hode r hr
    rw [B.LoriginStd_def] at hstd
    refine (((hu_d.hasDerivAt.mul hq1φ'_d.hasDerivAt).sub
      (hu'_d.hasDerivAt.mul hq1φ_d.hasDerivAt)).sub
      (hu_d.hasDerivAt.mul hq2φ_d.hasDerivAt)).congr_deriv ?_
    rw [B.LoriginFormalAdjoint_def]
    linear_combination -(φ r * hstd)
  have hsub₁ : Set.uIcc a s ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le has.le]; exact fun _ hr ↦ lt_of_lt_of_le ha_pos hr.1
  have hsub₂ : Set.uIcc s b ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hsb.le]; exact fun _ hr ↦ lt_of_lt_of_le hs hr.1
  set D : ℂ := B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s
  have hD_ne : D ≠ 0 := mul_ne_zero (hq1 s hs) hW
  have hi₁ : IntervalIntegrable (fun r ↦ (ϕPlus s / D) * (ϕ r * B.LoriginFormalAdjoint ω ℓ φ r))
      volume a s :=
    (continuousOn_const.fun_mul
      ((hϕ.continuousOn.mono hsub₁).fun_mul (hadj_cont.mono hsub₁))).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun r ↦ (ϕ s / D) * (ϕPlus r * B.LoriginFormalAdjoint ω ℓ φ r))
      volume s b :=
    (continuousOn_const.fun_mul
      ((hϕPlus.continuousOn.mono hsub₂).fun_mul (hadj_cont.mono hsub₂))).intervalIntegrable
  have hcongr₁ : ∀ r ∈ Set.Ioo a s,
      B.modalGreenPlus ω ℓ ϕ ϕPlus r s * B.LoriginFormalAdjoint ω ℓ φ r =
        (ϕPlus s / D) * (ϕ r * B.LoriginFormalAdjoint ω ℓ φ r) := fun r hr ↦ by
    rw [B.modalGreenPlus_of_lt ω ℓ ϕ ϕPlus hr.2]; dsimp only [D]; ring
  have hcongr₂ : ∀ r ∈ Set.Ioo s b,
      B.modalGreenPlus ω ℓ ϕ ϕPlus r s * B.LoriginFormalAdjoint ω ℓ φ r =
        (ϕ s / D) * (ϕPlus r * B.LoriginFormalAdjoint ω ℓ φ r) := fun r hr ↦ by
    rw [B.modalGreenPlus_of_gt ω ℓ ϕ ϕPlus hr.1]; dsimp only [D]; ring
  rw [integral_eq_add_intervalIntegral has hsb (fun r hr ↦ by simp [hzero_out r hr])
      (intervalIntegrable_congr_Ioo has hi₁ hcongr₁)
      (intervalIntegrable_congr_Ioo hsb hi₂ hcongr₂),
    intervalIntegral_congr_Ioo has hcongr₁, intervalIntegral_congr_Ioo hsb hcongr₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ hJ_deriv hϕ hodeϕ r (hsub₁ hr))
      ((hϕ.continuousOn.mono hsub₁).fun_mul (hadj_cont.mono hsub₁)).intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hJ_deriv hϕPlus hodeϕPlus r (hsub₂ hr))
      ((hϕPlus.continuousOn.mono hsub₂).fun_mul (hadj_cont.mono hsub₂)).intervalIntegrable,
    hJ_zero ϕ a (fun h ↦ lt_irrefl a h.1), hJ_zero ϕPlus b (fun h ↦ lt_irrefl b h.2),
    sub_zero, zero_sub]
  have hnum : (ϕPlus s / D) * J ϕ s + (ϕ s / D) * (-J ϕPlus s) = D * φ s / D := by
    dsimp only [J, D]; rw [wronskian_def]; ring
  rw [hnum]
  exact mul_div_cancel_left₀ (φ s) hD_ne

/-- Classical Green's integral representation: for any compactly supported smooth forcing
$f \in \mathcal{D}((0, \infty), \mathbb{C})$, $a(r) := \int_{\mathbb{R}} G_\ell^+(r, s) f(s)\,
\mathrm{d}s$ is $C^2$ on $(0, \infty)$ and solves $\mathfrak{L}_\ell a(r) = f(r)$ for all $r > 0$.
-/
theorem Lorigin_integral_modalGreenPlus (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ}
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0))
    (hodeϕ : ∀ r > 0, B.Lorigin ω ℓ ϕ r = 0)
    (hodeϕPlus : ∀ r > 0, B.Lorigin ω ℓ ϕPlus r = 0)
    (hq1 : ∀ s > 0, B.qTilde1 ω ℓ s ≠ 0) (hW : ∀ s > 0, wronskian ϕ ϕPlus s ≠ 0)
    (f : 𝓓(Ioi0, ℂ)) :
    ContDiffOn ℝ 2 (fun r ↦ ∫ s, B.modalGreenPlus ω ℓ ϕ ϕPlus r s * f s) (Set.Ioi 0) ∧
      ∀ r > 0, B.Lorigin ω ℓ (fun t ↦ ∫ s, B.modalGreenPlus ω ℓ ϕ ϕPlus t s * f s) r = f r := by
  let a : ℝ → ℂ := fun r ↦ ∫ s, B.modalGreenPlus ω ℓ ϕ ϕPlus r s * f s
  let w : ℝ → ℂ := fun s ↦ f s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)
  have hW_cont : ContinuousOn (wronskian ϕ ϕPlus) (Set.Ioi 0) := by
    rw [show wronskian ϕ ϕPlus = fun s ↦ ϕ s * deriv ϕPlus s - deriv ϕ s * ϕPlus s from
      funext fun s ↦ wronskian_def ϕ ϕPlus s]
    exact (hϕ.continuousOn.mul (hϕPlus.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).sub
      ((hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mul hϕPlus.continuousOn)
  have hw_cont : ContinuousOn w (Set.Ioi 0) :=
    f.continuous.continuousOn.div ((B.contDiffOn_qTilde1 ω ℓ hq1).continuousOn.mul hW_cont)
      fun s hs ↦ mul_ne_zero (hq1 s hs) (hW s hs)
  have hϕw_cont : ContinuousOn (fun s ↦ ϕ s * w s) (Set.Ioi 0) := hϕ.continuousOn.fun_mul hw_cont
  have hϕPw_cont : ContinuousOn (fun s ↦ ϕPlus s * w s) (Set.Ioi 0) :=
    hϕPlus.continuousOn.fun_mul hw_cont
  suffices hmain : ∀ r₀ > 0, ContDiffAt ℝ 2 a r₀ ∧ B.Lorigin ω ℓ a r₀ = f r₀ from
    ⟨fun r hr ↦ (hmain r hr).1.contDiffWithinAt, fun r hr ↦ (hmain r hr).2⟩
  intro r₀ hr₀
  obtain ⟨α, β, hα_pos, hαr₀, hr₀β, hsupp⟩ :=
    exists_Ioo_subset_of_isCompact f.hasCompactSupport f.tsupport_subset hr₀
  have hf_zero : ∀ s, s ∉ Set.Ioo α β → f s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp hm)
  let I₁ : ℝ → ℂ := fun r ↦ ∫ s in α..r, ϕ s * w s
  let I₂ : ℝ → ℂ := fun r ↦ ∫ s in r..β, ϕPlus s * w s
  let A : ℝ → ℂ := fun r ↦ ϕPlus r * I₁ r + ϕ r * I₂ r
  have ha_eq_Ioo : ∀ r ∈ Set.Ioo α β, a r = A r := fun r hr ↦ by
    have hsub₁ : Set.uIcc α r ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hr.1.le]; exact fun _ hs ↦ lt_of_lt_of_le hα_pos hs.1
    have hsub₂ : Set.uIcc r β ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hr.2.le]; exact fun _ hs ↦ lt_of_lt_of_le (lt_trans hα_pos hr.1) hs.1
    have hi₁ : IntervalIntegrable (fun s ↦ ϕPlus r * (ϕ s * w s)) volume α r :=
      (continuousOn_const.fun_mul (hϕw_cont.mono hsub₁)).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun s ↦ ϕ r * (ϕPlus s * w s)) volume r β :=
      (continuousOn_const.fun_mul (hϕPw_cont.mono hsub₂)).intervalIntegrable
    have hc₁ : ∀ s ∈ Set.Ioo α r,
        B.modalGreenPlus ω ℓ ϕ ϕPlus r s * f s = ϕPlus r * (ϕ s * w s) := fun s hs ↦ by
      rw [B.modalGreenPlus_of_gt ω ℓ ϕ ϕPlus hs.2]; dsimp only [w]; ring
    have hc₂ : ∀ s ∈ Set.Ioo r β,
        B.modalGreenPlus ω ℓ ϕ ϕPlus r s * f s = ϕ r * (ϕPlus s * w s) := fun s hs ↦ by
      rw [B.modalGreenPlus_of_lt ω ℓ ϕ ϕPlus hs.1]; dsimp only [w]; ring
    dsimp only [a, A, I₁, I₂]
    rw [integral_eq_add_intervalIntegral hr.1 hr.2 (fun s hs ↦ by simp [hf_zero s hs])
        (intervalIntegrable_congr_Ioo hr.1 hi₁ hc₁)
        (intervalIntegrable_congr_Ioo hr.2 hi₂ hc₂),
      intervalIntegral_congr_Ioo hr.1 hc₁, intervalIntegral_congr_Ioo hr.2 hc₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ha_ev : a =ᶠ[nhds r₀] A := by
    filter_upwards [Ioo_mem_nhds hαr₀ hr₀β] with r hr using ha_eq_Ioo r hr
  have hdI₁ : ∀ r ∈ Set.Ioo α β, HasDerivAt I₁ (ϕ r * w r) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans hα_pos hr.1
    have hsub : Set.uIcc α r ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hr.1.le]; exact fun _ hs ↦ lt_of_lt_of_le hα_pos hs.1
    exact intervalIntegral.integral_hasDerivAt_right (hϕw_cont.mono hsub).intervalIntegrable
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun _ hs ↦ hϕw_cont.continuousAt (Ioi_mem_nhds hs)) r hr_pos)
      (hϕw_cont.continuousAt (Ioi_mem_nhds hr_pos))
  have hdI₂ : ∀ r ∈ Set.Ioo α β, HasDerivAt I₂ (-(ϕPlus r * w r)) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans hα_pos hr.1
    have hsub : Set.uIcc r β ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hr.2.le]; exact fun _ hs ↦ lt_of_lt_of_le hr_pos hs.1
    exact intervalIntegral.integral_hasDerivAt_left (hϕPw_cont.mono hsub).intervalIntegrable
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun _ hs ↦ hϕPw_cont.continuousAt (Ioi_mem_nhds hs)) r hr_pos)
      (hϕPw_cont.continuousAt (Ioi_mem_nhds hr_pos))
  have hdA : ∀ r ∈ Set.Ioo α β, HasDerivAt A (deriv ϕPlus r * I₁ r + deriv ϕ r * I₂ r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hα_pos hr.1
    have h1 :=
      ((hϕPlus.contDiffAt (Ioi_mem_nhds hr_pos)).differentiableAt (by norm_num)).hasDerivAt
    have h2 := ((hϕ.contDiffAt (Ioi_mem_nhds hr_pos)).differentiableAt (by norm_num)).hasDerivAt
    exact ((h1.fun_mul (hdI₁ r hr)).add (h2.fun_mul (hdI₂ r hr))).congr_deriv (by ring)
  have hsub_Ioo : Set.Ioo α β ⊆ Set.Ioi 0 := fun _ hr ↦ lt_trans hα_pos hr.1
  have hI₁_c1 : ContDiffOn ℝ 1 I₁ (Set.Ioo α β) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hdI₁ r hr).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr (hϕw_cont.mono hsub_Ioo)).congr fun r hr ↦ (hdI₁ r hr).deriv⟩
  have hI₂_c1 : ContDiffOn ℝ 1 I₂ (Set.Ioo α β) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hdI₂ r hr).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr (hϕPw_cont.mono hsub_Ioo).neg).congr fun r hr ↦ (hdI₂ r hr).deriv⟩
  have hdA_c1 : ContDiffOn ℝ 1 (deriv A) (Set.Ioo α β) :=
    ((((hϕPlus.deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub_Ioo).mul hI₁_c1).add
      (((hϕ.deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub_Ioo).mul hI₂_c1)).congr
      fun r hr ↦ (hdA r hr).deriv
  have hA_c2 : ContDiffOn ℝ 2 A (Set.Ioo α β) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hdA r hr).differentiableAt.differentiableWithinAt, by simp, hdA_c1⟩
  refine ⟨(hA_c2.contDiffAt (Ioo_mem_nhds hαr₀ hr₀β)).congr_of_eventuallyEq ha_ev, ?_⟩
  have hr₀_mem : r₀ ∈ Set.Ioo α β := ⟨hαr₀, hr₀β⟩
  have hdA_ev : deriv A =ᶠ[nhds r₀] fun r ↦ deriv ϕPlus r * I₁ r + deriv ϕ r * I₂ r := by
    filter_upwards [Ioo_mem_nhds hαr₀ hr₀β] with r hr using (hdA r hr).deriv
  have hϕ'_d := (((hϕ.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
    (Ioi_mem_nhds hr₀)).differentiableAt one_ne_zero)
  have hϕP'_d := (((hϕPlus.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
    (Ioi_mem_nhds hr₀)).differentiableAt one_ne_zero)
  have hd2A : HasDerivAt (deriv A)
      (deriv (deriv ϕPlus) r₀ * I₁ r₀ + deriv (deriv ϕ) r₀ * I₂ r₀ +
        f r₀ / B.qTilde1 ω ℓ r₀) r₀ := by
    refine (((hϕP'_d.hasDerivAt.fun_mul (hdI₁ r₀ hr₀_mem)).add
      (hϕ'_d.hasDerivAt.fun_mul (hdI₂ r₀ hr₀_mem))).congr_of_eventuallyEq hdA_ev).congr_deriv ?_
    have hjump : deriv ϕPlus r₀ * (ϕ r₀ * w r₀) + deriv ϕ r₀ * -(ϕPlus r₀ * w r₀) =
        f r₀ / B.qTilde1 ω ℓ r₀ := by
      dsimp only [w]
      have hWr₀ := hW r₀ hr₀
      have hq1r₀ := hq1 r₀ hr₀
      have hw_eq : deriv ϕPlus r₀ * ϕ r₀ - deriv ϕ r₀ * ϕPlus r₀ = wronskian ϕ ϕPlus r₀ := by
        rw [wronskian_def]; ring
      calc deriv ϕPlus r₀ * (ϕ r₀ * (f r₀ / (B.qTilde1 ω ℓ r₀ * wronskian ϕ ϕPlus r₀))) +
            deriv ϕ r₀ * -(ϕPlus r₀ * (f r₀ / (B.qTilde1 ω ℓ r₀ * wronskian ϕ ϕPlus r₀)))
          = (deriv ϕPlus r₀ * ϕ r₀ - deriv ϕ r₀ * ϕPlus r₀) * f r₀ /
              (B.qTilde1 ω ℓ r₀ * wronskian ϕ ϕPlus r₀) := by ring
        _ = wronskian ϕ ϕPlus r₀ * f r₀ / (B.qTilde1 ω ℓ r₀ * wronskian ϕ ϕPlus r₀) := by
              rw [hw_eq]
        _ = f r₀ / B.qTilde1 ω ℓ r₀ := by field_simp [hq1r₀, hWr₀]
    linear_combination hjump
  have hstd₁ : B.LoriginStd ω ℓ ϕ r₀ = 0 := by
    rw [← B.Lorigin_eq_LoriginStd ω ℓ hr₀ hϕ'_d]; exact hodeϕ r₀ hr₀
  have hstd₂ : B.LoriginStd ω ℓ ϕPlus r₀ = 0 := by
    rw [← B.Lorigin_eq_LoriginStd ω ℓ hr₀ hϕP'_d]; exact hodeϕPlus r₀ hr₀
  rw [B.LoriginStd_def] at hstd₁ hstd₂
  rw [B.Lorigin_congr_nhds ω ℓ ha_ev, B.Lorigin_eq_LoriginStd ω ℓ hr₀ hd2A.differentiableAt,
    B.LoriginStd_def, hd2A.deriv, (hdA r₀ hr₀_mem).deriv]
  dsimp only [A]
  have hq1_mul : B.qTilde1 ω ℓ r₀ * (f r₀ / B.qTilde1 ω ℓ r₀) = f r₀ :=
    mul_div_cancel₀ (f r₀) (hq1 r₀ hr₀)
  linear_combination I₁ r₀ * hstd₂ + I₂ r₀ * hstd₁ + hq1_mul

end SolarBackground

/-! ### Auxiliary kernels, constancy of `frakP / s^2`, and distributional Euler derivatives -/

/-- Auxiliary glued kernel
$\mathsf{G}_\ell^+(r, s) = \mathrm{H}(s - r) \phi(r) \phi^+(s) +
\mathrm{H}(r - s) \phi(s) \phi^+(r)$. -/
def auxG (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  heaviside (s - r) * ϕ r * ϕPlus s + heaviside (r - s) * ϕ s * ϕPlus r

theorem auxG_def (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxG ϕ ϕPlus r s = heaviside (s - r) * ϕ r * ϕPlus s + heaviside (r - s) * ϕ s * ϕPlus r := by
  rfl

theorem auxG_of_lt (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hrs : r < s) :
    auxG ϕ ϕPlus r s = ϕ r * ϕPlus s := by
  rw [auxG_def, heaviside_of_pos (sub_pos.mpr hrs), heaviside_of_neg (sub_neg.mpr hrs)]
  ring

theorem auxG_of_gt (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hsr : s < r) :
    auxG ϕ ϕPlus r s = ϕ s * ϕPlus r := by
  rw [auxG_def, heaviside_of_neg (sub_neg.mpr hsr), heaviside_of_pos (sub_pos.mpr hsr)]
  ring

@[simp] theorem auxG_diag (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) :
    auxG ϕ ϕPlus r r = ϕ r * ϕPlus r := by
  rw [auxG_def, sub_self, heaviside_zero]; ring

theorem auxG_symm (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxG ϕ ϕPlus r s = auxG ϕ ϕPlus s r := by
  rw [auxG_def, auxG_def]; ring

theorem auxG_eq_min_max (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxG ϕ ϕPlus r s = ϕ (min r s) * ϕPlus (max r s) := by
  rcases lt_trichotomy r s with h | rfl | h
  · rw [auxG_of_lt ϕ ϕPlus h, min_eq_left h.le, max_eq_right h.le]
  · rw [auxG_diag, min_self, max_self]
  · rw [auxG_of_gt ϕ ϕPlus h, min_eq_right h.le, max_eq_left h.le]

/-- Joint continuity of $\mathsf{G}_\ell^+(r, s)$ across the diagonal on $(0, \infty) \times
(0, \infty)$. -/
theorem continuousOn_auxG {ϕ ϕPlus : ℝ → ℂ}
    (hϕ : ContinuousOn ϕ (Set.Ioi 0)) (hϕPlus : ContinuousOn ϕPlus (Set.Ioi 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ auxG ϕ ϕPlus p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have heq : (fun p : ℝ × ℝ ↦ auxG ϕ ϕPlus p.1 p.2) =
      fun p : ℝ × ℝ ↦ ϕ (min p.1 p.2) * ϕPlus (max p.1 p.2) :=
    funext fun p ↦ auxG_eq_min_max ϕ ϕPlus p.1 p.2
  rw [heq]
  have h₁ : ContinuousOn (fun p : ℝ × ℝ ↦ ϕ (min p.1 p.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hϕ.comp (continuous_fst.min continuous_snd).continuousOn fun _ hp ↦ lt_min hp.1 hp.2
  have h₂ : ContinuousOn (fun p : ℝ × ℝ ↦ ϕPlus (max p.1 p.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hϕPlus.comp (continuous_fst.max continuous_snd).continuousOn fun _ hp ↦ lt_max_of_lt_left hp.1
  exact h₁.mul h₂

/-- Auxiliary single-Euler-derivative glued kernel
$\mathsf{T}_\ell^+(r, s) = \mathrm{H}(s - r) (r \phi'(r)) \phi^+(s) +
\mathrm{H}(r - s) \phi(s) (r (\phi^+)'(r))$. -/
def auxT (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  heaviside (s - r) * ((r : ℂ) * deriv ϕ r) * ϕPlus s +
    heaviside (r - s) * ϕ s * ((r : ℂ) * deriv ϕPlus r)

theorem auxT_def (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxT ϕ ϕPlus r s =
      heaviside (s - r) * ((r : ℂ) * deriv ϕ r) * ϕPlus s +
        heaviside (r - s) * ϕ s * ((r : ℂ) * deriv ϕPlus r) := by rfl

theorem auxT_of_lt (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hrs : r < s) :
    auxT ϕ ϕPlus r s = ((r : ℂ) * deriv ϕ r) * ϕPlus s := by
  rw [auxT_def, heaviside_of_pos (sub_pos.mpr hrs), heaviside_of_neg (sub_neg.mpr hrs)]
  ring

theorem auxT_of_gt (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hsr : s < r) :
    auxT ϕ ϕPlus r s = ϕ s * ((r : ℂ) * deriv ϕPlus r) := by
  rw [auxT_def, heaviside_of_neg (sub_neg.mpr hsr), heaviside_of_pos (sub_pos.mpr hsr)]
  ring

theorem auxT_swap (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxT ϕ ϕPlus s r =
      heaviside (s - r) * ϕ r * ((s : ℂ) * deriv ϕPlus s) +
        heaviside (r - s) * ((s : ℂ) * deriv ϕ s) * ϕPlus r := by
  rw [auxT_def]; ring

/-- Auxiliary mixed-Euler-derivative glued kernel
$\mathsf{Q}_\ell^+(r, s) = \mathrm{H}(s - r) (r \phi'(r)) (s (\phi^+)'(s)) +
\mathrm{H}(r - s) (s \phi'(s)) (r (\phi^+)'(r))$. -/
def auxQ (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  heaviside (s - r) * ((r : ℂ) * deriv ϕ r) * ((s : ℂ) * deriv ϕPlus s) +
    heaviside (r - s) * ((s : ℂ) * deriv ϕ s) * ((r : ℂ) * deriv ϕPlus r)

theorem auxQ_def (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxQ ϕ ϕPlus r s =
      heaviside (s - r) * ((r : ℂ) * deriv ϕ r) * ((s : ℂ) * deriv ϕPlus s) +
        heaviside (r - s) * ((s : ℂ) * deriv ϕ s) * ((r : ℂ) * deriv ϕPlus r) := by rfl

theorem auxQ_of_lt (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hrs : r < s) :
    auxQ ϕ ϕPlus r s = ((r : ℂ) * deriv ϕ r) * ((s : ℂ) * deriv ϕPlus s) := by
  rw [auxQ_def, heaviside_of_pos (sub_pos.mpr hrs), heaviside_of_neg (sub_neg.mpr hrs)]
  ring

theorem auxQ_of_gt (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hsr : s < r) :
    auxQ ϕ ϕPlus r s = ((s : ℂ) * deriv ϕ s) * ((r : ℂ) * deriv ϕPlus r) := by
  rw [auxQ_def, heaviside_of_neg (sub_neg.mpr hsr), heaviside_of_pos (sub_pos.mpr hsr)]
  ring

theorem auxQ_symm (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    auxQ ϕ ϕPlus r s = auxQ ϕ ϕPlus s r := by
  rw [auxQ_def, auxQ_def]; ring

/-- Distributional radial Euler derivative $r \partial_r \mathsf{G}_\ell^+(r, s) =
\mathsf{T}_\ell^+(r, s)$ in variable $r$ for fixed $s > 0$. -/
theorem eulerDerivDist_auxG_left {ϕ ϕPlus : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    eulerDerivDist (Distribution.ofFun Ioi0 (fun r ↦ auxG ϕ ϕPlus r s) volume ⊤) =
      Distribution.ofFun Ioi0 (fun r ↦ auxT ϕ ϕPlus r s) volume ⊤ := by
  have hd1 : deriv (fun r ↦ ϕ r * ϕPlus s) = fun r ↦ deriv ϕ r * ϕPlus s := by
    ext r; rw [show (fun t ↦ ϕ t * ϕPlus s) = fun t ↦ ϕPlus s * ϕ t by ext; ring,
      deriv_const_mul_field]; ring
  have hd2 : deriv (fun r ↦ ϕ s * ϕPlus r) = fun r ↦ ϕ s * deriv ϕPlus r :=
    funext fun _ ↦ deriv_const_mul_field (ϕ s)
  have hG : Distribution.ofFun Ioi0 (fun r ↦ auxG ϕ ϕPlus r s) volume ⊤ =
      gluedDist (fun r ↦ ϕ r * ϕPlus s) (fun r ↦ ϕ s * ϕPlus r) s := by
    rw [gluedDist_def]; congr 1; ext r; rw [auxG_def, gluedFun_def]; ring
  rw [hG, eulerDerivDist_gluedDist hs
    ((hϕ.differentiableOn one_ne_zero).fun_mul (differentiableOn_const _))
    ((differentiableOn_const _).fun_mul (hϕPlus.differentiableOn one_ne_zero))
    (by
      rw [hd1]
      exact (hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).fun_mul continuousOn_const)
    (by
      rw [hd2]
      exact continuousOn_const.fun_mul (hϕPlus.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)),
    hd1, hd2, sub_self, mul_zero, zero_smul, add_zero, gluedDist_def]
  congr 1; ext r; rw [gluedFun_def, auxT_def]; ring

/-- Distributional radial Euler derivative $s \partial_s \mathsf{G}_\ell^+(r, s) =
\mathsf{T}_\ell^+(s, r)$ in variable $s$ for fixed $r > 0$. -/
theorem eulerDerivDist_auxG_right {ϕ ϕPlus : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    eulerDerivDist (Distribution.ofFun Ioi0 (fun s ↦ auxG ϕ ϕPlus r s) volume ⊤) =
      Distribution.ofFun Ioi0 (fun s ↦ auxT ϕ ϕPlus s r) volume ⊤ := by
  have hsym : (fun s ↦ auxG ϕ ϕPlus r s) = fun s ↦ auxG ϕ ϕPlus s r :=
    funext fun s ↦ auxG_symm ϕ ϕPlus r s
  rw [hsym]
  exact eulerDerivDist_auxG_left hr hϕ hϕPlus

/-- Mixed distributional radial Euler derivative
$s \partial_s (r \partial_r \mathsf{G}_\ell^+)(r, s) =
\mathsf{Q}_\ell^+(r, s) - r^2 \mathcal{W}\{\phi, \phi^+\}(r) \delta_r$ in variable $s$ for fixed
$r > 0$. -/
theorem mixed_eulerDerivDist_auxG_right {ϕ ϕPlus : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    eulerDerivDist (Distribution.ofFun Ioi0 (fun s ↦ auxT ϕ ϕPlus r s) volume ⊤) =
      Distribution.ofFun Ioi0 (fun s ↦ auxQ ϕ ϕPlus r s) volume ⊤ -
        ((r : ℂ) ^ 2 * wronskian ϕ ϕPlus r) • diracIoi r := by
  let v₁ : ℝ → ℂ := fun s ↦ ϕ s * ((r : ℂ) * deriv ϕPlus r)
  let v₂ : ℝ → ℂ := fun s ↦ ((r : ℂ) * deriv ϕ r) * ϕPlus s
  have hd1 : deriv v₁ = fun s ↦ deriv ϕ s * ((r : ℂ) * deriv ϕPlus r) := by
    ext s; rw [show v₁ = fun t ↦ ((r : ℂ) * deriv ϕPlus r) * ϕ t by ext; dsimp [v₁]; ring,
      deriv_const_mul_field]; ring
  have hd2 : deriv v₂ = fun s ↦ ((r : ℂ) * deriv ϕ r) * deriv ϕPlus s :=
    funext fun _ ↦ deriv_const_mul_field _
  have hT : Distribution.ofFun Ioi0 (fun s ↦ auxT ϕ ϕPlus r s) volume ⊤ = gluedDist v₁ v₂ r := by
    rw [gluedDist_def]; congr 1; ext s; rw [auxT_def, gluedFun_def]; dsimp only [v₁, v₂]; ring
  have hQ : gluedDist (fun s ↦ (s : ℂ) * deriv v₁ s) (fun s ↦ (s : ℂ) * deriv v₂ s) r =
      Distribution.ofFun Ioi0 (fun s ↦ auxQ ϕ ϕPlus r s) volume ⊤ := by
    rw [gluedDist_def]; congr 1; ext s; rw [gluedFun_def, hd1, hd2, auxQ_def]; ring
  have hjump : (r : ℂ) * (v₂ r - v₁ r) = -((r : ℂ) ^ 2 * wronskian ϕ ϕPlus r) := by
    dsimp only [v₁, v₂]; rw [wronskian_def]; ring
  rw [hT, eulerDerivDist_gluedDist hr
    ((hϕ.differentiableOn one_ne_zero).fun_mul (differentiableOn_const _))
    ((differentiableOn_const _).fun_mul (hϕPlus.differentiableOn one_ne_zero))
    (by
      rw [hd1]
      exact (hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).fun_mul continuousOn_const)
    (by
      rw [hd2]
      exact continuousOn_const.fun_mul (hϕPlus.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)),
    hQ, hjump, neg_smul, ← sub_eq_add_neg]

/-- Mixed distributional radial Euler derivative
$r \partial_r (s \partial_s \mathsf{G}_\ell^+)(r, s) =
\mathsf{Q}_\ell^+(r, s) - s^2 \mathcal{W}\{\phi, \phi^+\}(s) \delta_s$ in variable $r$ for fixed
$s > 0$. -/
theorem mixed_eulerDerivDist_auxG_left {ϕ ϕPlus : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    eulerDerivDist (Distribution.ofFun Ioi0 (fun r ↦ auxT ϕ ϕPlus s r) volume ⊤) =
      Distribution.ofFun Ioi0 (fun r ↦ auxQ ϕ ϕPlus r s) volume ⊤ -
        ((s : ℂ) ^ 2 * wronskian ϕ ϕPlus s) • diracIoi s := by
  have hsym : (fun r ↦ auxQ ϕ ϕPlus r s) = fun r ↦ auxQ ϕ ϕPlus s r :=
    funext fun r ↦ auxQ_symm ϕ ϕPlus r s
  rw [hsym]
  exact mixed_eulerDerivDist_auxG_right hs hϕ hϕPlus

namespace SolarBackground

variable (B : SolarBackground)

/-- Auxiliary Wronskian weight $\mathfrak{p}(s) =
\frac{\mathsf{F}_\ell(s)}{\mathcal{W}\{\phi, \phi^+\}(s) \mathfrak{F}(s)}$. -/
def frakP (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (s : ℝ) : ℂ :=
  B.Fell ω ℓ s / (wronskian ϕ ϕPlus s * B.frakF ω s)

theorem frakP_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (s : ℝ) :
    B.frakP ω ℓ ϕ ϕPlus s = B.Fell ω ℓ s / (wronskian ϕ ϕPlus s * B.frakF ω s) := by rfl

/-- Radial-radial directional modal Green's kernel
$G_\ell^{\mathrm{PP}}(r, s) = \frac{G_\ell^+(r, s)}{c_0^2(s) \rho_0(s) s^2}$. -/
def greenPP (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  B.modalGreenPlus ω ℓ ϕ ϕPlus r s / ((B.c0 s ^ 2 * B.rho0 s * s ^ 2 : ℝ) : ℂ)

theorem greenPP_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    B.greenPP ω ℓ ϕ ϕPlus r s =
      B.modalGreenPlus ω ℓ ϕ ϕPlus r s / ((B.c0 s ^ 2 * B.rho0 s * s ^ 2 : ℝ) : ℂ) := by rfl

/-- Factorization
$G_\ell^{\mathrm{PP}}(r, s) = -\mathsf{G}_\ell^+(r, s) \frac{\mathfrak{p}(s)}{s^2}$
away from zeros of $\mathsf{F}_0(s)$ and $\mathsf{F}_\ell(s)$. -/
theorem greenPP_eq_auxG_mul_frakP (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) {s : ℝ}
    (hF0 : B.F0 ω s ≠ 0) (hFell : B.Fell ω ℓ s ≠ 0) :
    B.greenPP ω ℓ ϕ ϕPlus r s = -auxG ϕ ϕPlus r s * (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) := by
  rw [greenPP_def, B.modalGreenPlus_def, B.qTilde1_eq ω ℓ hF0, frakP_def, B.frakF_def, auxG_def]
  push_cast
  by_cases hs : (s : ℂ) = 0
  · simp [hs]
  · by_cases hW : wronskian ϕ ϕPlus s = 0
    · simp [hW]
    · by_cases hc : ((B.c0 s : ℂ) ^ 2 * (B.rho0 s : ℂ)) = 0
      · simp [hc]
      · field_simp [hs, hW, hc, hF0, hFell]

private theorem hasDerivAt_frakP_div_sq_zero (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ}
    (hs : 0 < s) (hϕ : DifferentiableAt ℝ ϕ s) (hϕ' : DifferentiableAt ℝ (deriv ϕ) s)
    (hϕPlus : DifferentiableAt ℝ ϕPlus s) (hϕPlus' : DifferentiableAt ℝ (deriv ϕPlus) s)
    (hodeϕ : B.Lorigin ω ℓ ϕ s = 0) (hodeϕPlus : B.Lorigin ω ℓ ϕPlus s = 0)
    (hF0 : B.F0 ω s ≠ 0) (hFell : B.Fell ω ℓ s ≠ 0) (hW : wronskian ϕ ϕPlus s ≠ 0) :
    HasDerivAt (fun t ↦ B.frakP ω ℓ ϕ ϕPlus t / (t : ℂ) ^ 2) 0 s := by
  have hs0 : 0 ≤ s := hs.le
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hq1_ne : B.qTilde1 ω ℓ s ≠ 0 := by
    rw [B.qTilde1_eq ω ℓ hF0]; exact neg_ne_zero.mpr (div_ne_zero hF0 hFell)
  let gp : ℝ → ℝ := fun t ↦ B.gamma t * B.p0 t
  have hgp_pos : 0 < gp s := mul_pos (B.gamma_pos hs0) (B.p0_pos s hs0)
  have hgp_ne : (gp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hgp_pos)
  have hgp_d : HasDerivAt (fun t ↦ (gp t : ℂ))
      (-((invScaleHeight gp s : ℝ) : ℂ) * (gp s : ℂ)) s := by
    have hd := ((B.differentiableAt_gamma hs).fun_mul (B.differentiableAt_p0 hs)).hasDerivAt
    have hsh : deriv gp s = -invScaleHeight gp s * gp s := by
      rw [invScaleHeight_def]; field_simp [ne_of_gt hgp_pos]
    exact (hd.ofReal_comp).congr_deriv (by rw [hsh]; push_cast; ring)
  have hW_d : HasDerivAt (wronskian ϕ ϕPlus)
      (-(B.qTilde2 ω ℓ s / B.qTilde1 ω ℓ s) * wronskian ϕ ϕPlus s) s := by
    have hd : DifferentiableAt ℝ (wronskian ϕ ϕPlus) s := by
      rw [show wronskian ϕ ϕPlus = fun t ↦ ϕ t * deriv ϕPlus t - deriv ϕ t * ϕPlus t from
        funext fun t ↦ wronskian_def ϕ ϕPlus t]
      exact (hϕ.fun_mul hϕPlus').fun_sub (hϕ'.fun_mul hϕPlus)
    exact (B.deriv_wronskian_Lorigin ω ℓ hs hϕ hϕ' hϕPlus hϕPlus' hodeϕ hodeϕPlus hq1_ne) ▸
      hd.hasDerivAt
  have hF0_d : HasDerivAt (B.F0 ω) (deriv (B.F0 ω) s) s :=
    ((B.contDiffAt_F0 ω hs).differentiableAt (by norm_num)).hasDerivAt
  have hFell_d : HasDerivAt (B.Fell ω ℓ) (deriv (B.F0 ω) s) s := by
    rw [show B.Fell ω ℓ = fun t ↦ B.F0 ω t - ((ℓ * (ℓ + 1) : ℕ) : ℂ) from
      funext fun t ↦ B.Fell_eq_F0_sub ω ℓ t]
    exact hF0_d.sub_const _
  have hsq_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (s : ℂ)) s :=
    (((hasDerivAt_id s).ofReal_comp).pow 2).congr_deriv (by simp)
  have hden_d := (hW_d.fun_mul (hgp_d.fun_mul hF0_d)).fun_mul hsq_d
  have hden_ne : wronskian ϕ ϕPlus s * ((gp s : ℂ) * B.F0 ω s) * (s : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hW (mul_ne_zero hgp_ne hF0)) (pow_ne_zero 2 hs_ne)
  have hev : (fun t ↦ B.frakP ω ℓ ϕ ϕPlus t / (t : ℂ) ^ 2) =ᶠ[nhds s]
      fun t ↦ B.Fell ω ℓ t / (wronskian ϕ ϕPlus t * ((gp t : ℂ) * B.F0 ω t) * (t : ℂ) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [frakP_def, B.frakF_eq_gamma_p0_mul_F0 ω (le_of_lt ht), div_div]
  refine ((hFell_d.div hden_d hden_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [B.qTilde1_eq ω ℓ hF0, B.qTilde2_eq ω ℓ hF0]
  have hsub : B.F0 ω s - B.Fell ω ℓ s = ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
    rw [B.Fell_eq_F0_sub]; ring
  dsimp only [gp] at hgp_ne ⊢
  field_simp [hF0, hFell, hW, hgp_ne, hs_ne]
  rw [← hsub]
  ring

/-- Vanishing derivative $\partial_s (\mathfrak{p}(s) / s^2) = 0$ at any $s > 0$ where
$\phi, \phi^+$ solve $\mathfrak{L}_\ell u = 0$ with nonvanishing $\mathsf{F}_0(s)$,
$\mathsf{F}_\ell(s)$, and Wronskian. -/
theorem deriv_frakP_div_sq_eq_zero (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ}
    (hs : 0 < s) (hϕ : DifferentiableAt ℝ ϕ s) (hϕ' : DifferentiableAt ℝ (deriv ϕ) s)
    (hϕPlus : DifferentiableAt ℝ ϕPlus s) (hϕPlus' : DifferentiableAt ℝ (deriv ϕPlus) s)
    (hodeϕ : B.Lorigin ω ℓ ϕ s = 0) (hodeϕPlus : B.Lorigin ω ℓ ϕPlus s = 0)
    (hF0 : B.F0 ω s ≠ 0) (hFell : B.Fell ω ℓ s ≠ 0) (hW : wronskian ϕ ϕPlus s ≠ 0) :
    deriv (fun t ↦ B.frakP ω ℓ ϕ ϕPlus t / (t : ℂ) ^ 2) s = 0 :=
  (B.hasDerivAt_frakP_div_sq_zero ω ℓ hs hϕ hϕ' hϕPlus hϕPlus' hodeϕ hodeϕPlus hF0 hFell hW).deriv

/-- Radial constancy of $\mathfrak{p}(s) / s^2$ across $(0, \infty)$ for global homogeneous
solutions of $\mathfrak{L}_\ell u = 0$. -/
theorem frakP_div_sq_eq (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ}
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0))
    (hodeϕ : ∀ t > 0, B.Lorigin ω ℓ ϕ t = 0) (hodeϕPlus : ∀ t > 0, B.Lorigin ω ℓ ϕPlus t = 0)
    (hF0 : ∀ t > 0, B.F0 ω t ≠ 0) (hFell : ∀ t > 0, B.Fell ω ℓ t ≠ 0)
    (hW : ∀ t > 0, wronskian ϕ ϕPlus t ≠ 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2 = B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2 := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun τ ↦ B.frakP ω ℓ ϕ ϕPlus τ / (τ : ℂ) ^ 2) 0 t := fun t ht ↦
    B.hasDerivAt_frakP_div_sq_zero ω ℓ ht
      ((hϕ.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num))
      (((hϕ.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
        (Ioi_mem_nhds ht)).differentiableAt one_ne_zero)
      ((hϕPlus.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num))
      (((hϕPlus.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
        (Ioi_mem_nhds ht)).differentiableAt one_ne_zero)
      (hodeϕ t ht) (hodeϕPlus t ht) (hF0 t ht) (hFell t ht) (hW t ht)
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) hs hr

/-- Liouville-conjugated identity $\frac{\mathfrak{p}(s)}{s^2} =
\frac{1}{\mathcal{W}\{\varphi, \varphi^+\}(s)}$ when $\phi = \mathfrak{I}_\ell \varphi$ and
$\phi^+ = \mathfrak{I}_\ell \varphi^+$. -/
theorem frakP_div_sq_eq_inv_wronskian (ω : ℝ) (ℓ : ℕ) {varphi varphiPlus : ℝ → ℂ} {s : ℝ}
    (hs : 0 < s) (hF0 : B.F0 ω s ≠ 0) (hFell : B.Fell ω ℓ s ≠ 0)
    (hI : DifferentiableAt ℝ (B.liouvilleFactor ω ℓ) s)
    (h₁ : DifferentiableAt ℝ varphi s) (h₂ : DifferentiableAt ℝ varphiPlus s) :
    B.frakP ω ℓ (fun t ↦ B.liouvilleFactor ω ℓ t * varphi t)
        (fun t ↦ B.liouvilleFactor ω ℓ t * varphiPlus t) s / (s : ℂ) ^ 2 =
      1 / wronskian varphi varphiPlus s := by
  rw [frakP_def, wronskian_mul_scale hI h₁ h₂, B.liouvilleFactor_sq ω ℓ hs, B.frakF_def]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hc0_ne : (B.c0 s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.c0_pos s hs.le))
  have hρ_ne : (B.rho0 s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.rho0_pos s hs.le))
  push_cast
  by_cases hW : wronskian varphi varphiPlus s = 0
  · simp [hW]
  · field_simp [hs_ne, hc0_ne, hρ_ne, hF0, hFell, hW]

/-- Distributional radial Euler derivative
$r \partial_r G_\ell^{\mathrm{PP}}(r, s) = -\frac{\mathfrak{p}(s)}{s^2} \mathsf{T}_\ell^+(r, s)$
in variable $r$ for fixed $s > 0$. -/
theorem eulerDerivDist_greenPP_left (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0))
    (hF0 : B.F0 ω s ≠ 0) (hFell : B.Fell ω ℓ s ≠ 0) :
    eulerDerivDist (Distribution.ofFun Ioi0 (fun r ↦ B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) =
      -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) •
        Distribution.ofFun Ioi0 (fun r ↦ auxT ϕ ϕPlus r s) volume ⊤ := by
  have hfun : (fun r ↦ B.greenPP ω ℓ ϕ ϕPlus r s) =
      fun r ↦ -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxG ϕ ϕPlus r s := by
    ext r; rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r hF0 hFell]; ring
  rw [hfun, ofFun_Ioi0_const_mul, eulerDerivDist_smul, eulerDerivDist_auxG_left hs hϕ hϕPlus]

/-- Distributional radial Euler derivative
$s \partial_s G_\ell^{\mathrm{PP}}(r, s) = -\frac{\mathfrak{p}(r)}{r^2} \mathsf{T}_\ell^+(s, r)$
in variable $s$ for fixed $r > 0$. -/
theorem eulerDerivDist_greenPP_right (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0))
    (hodeϕ : ∀ t > 0, B.Lorigin ω ℓ ϕ t = 0) (hodeϕPlus : ∀ t > 0, B.Lorigin ω ℓ ϕPlus t = 0)
    (hF0 : ∀ t > 0, B.F0 ω t ≠ 0) (hFell : ∀ t > 0, B.Fell ω ℓ t ≠ 0)
    (hW : ∀ t > 0, wronskian ϕ ϕPlus t ≠ 0) :
    eulerDerivDist (Distribution.ofFun Ioi0 (fun s ↦ B.greenPP ω ℓ ϕ ϕPlus r s) volume ⊤) =
      -(B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) •
        Distribution.ofFun Ioi0 (fun s ↦ auxT ϕ ϕPlus s r) volume ⊤ := by
  have hae : (fun s ↦ B.greenPP ω ℓ ϕ ϕPlus r s) =ᵐ[volume.restrict Ioi0]
      fun s ↦ -(B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) * auxG ϕ ϕPlus r s := by
    refine ae_restrict_of_forall_mem isOpen_Ioi.measurableSet fun s hs ↦ ?_
    dsimp only
    rw [B.greenPP_eq_auxG_mul_frakP ω ℓ ϕ ϕPlus r (hF0 s hs) (hFell s hs),
      B.frakP_div_sq_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]
    ring
  rw [Distribution.ofFun_congr_ae hae, ofFun_Ioi0_const_mul, eulerDerivDist_smul,
    eulerDerivDist_auxG_right hr (hϕ.of_le (by norm_num)) (hϕPlus.of_le (by norm_num))]

/-- Mixed distributional radial Euler derivative
$s \partial_s (-\frac{\mathfrak{p}(r)}{r^2} \mathsf{T}_\ell^+(r, s)) =
\frac{\mathfrak{p}(r)}{r^2} (-\mathsf{Q}_\ell^+(r, s) + r^2 \mathcal{W}\{\phi, \phi^+\}(r)
\delta_r)$ in variable $s$ for fixed $r > 0$. -/
theorem mixed_eulerDerivDist_greenPP (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    eulerDerivDist (-(B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) •
        Distribution.ofFun Ioi0 (fun s ↦ auxT ϕ ϕPlus r s) volume ⊤) =
      (B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) •
        (-Distribution.ofFun Ioi0 (fun s ↦ auxQ ϕ ϕPlus r s) volume ⊤ +
          ((r : ℂ) ^ 2 * wronskian ϕ ϕPlus r) • diracIoi r) := by
  rw [eulerDerivDist_smul, mixed_eulerDerivDist_auxG_right hr hϕ hϕPlus, neg_smul,
    ← smul_neg, neg_sub, sub_eq_neg_add]

/-- Mixed distributional radial Euler derivative in variable $s$ of
$s \mapsto -\frac{\mathfrak{p}(s)}{s^2} \mathsf{T}_\ell^+(r, s)$ using constancy of
$\mathfrak{p}(s) / s^2$. -/
theorem mixed_eulerDerivDist_greenPP_of_s (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hϕ : ContDiffOn ℝ 2 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Set.Ioi 0))
    (hodeϕ : ∀ t > 0, B.Lorigin ω ℓ ϕ t = 0) (hodeϕPlus : ∀ t > 0, B.Lorigin ω ℓ ϕPlus t = 0)
    (hF0 : ∀ t > 0, B.F0 ω t ≠ 0) (hFell : ∀ t > 0, B.Fell ω ℓ t ≠ 0)
    (hW : ∀ t > 0, wronskian ϕ ϕPlus t ≠ 0) :
    eulerDerivDist (Distribution.ofFun Ioi0
        (fun s ↦ -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxT ϕ ϕPlus r s) volume ⊤) =
      (B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) •
        (-Distribution.ofFun Ioi0 (fun s ↦ auxQ ϕ ϕPlus r s) volume ⊤ +
          ((r : ℂ) ^ 2 * wronskian ϕ ϕPlus r) • diracIoi r) := by
  have hae :
      (fun s ↦ -(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) * auxT ϕ ϕPlus r s) =ᵐ[volume.restrict Ioi0]
        fun s ↦ -(B.frakP ω ℓ ϕ ϕPlus r / (r : ℂ) ^ 2) * auxT ϕ ϕPlus r s := by
    refine ae_restrict_of_forall_mem isOpen_Ioi.measurableSet fun s hs ↦ ?_
    dsimp only
    rw [B.frakP_div_sq_eq ω ℓ hϕ hϕPlus hodeϕ hodeϕPlus hF0 hFell hW hr hs]
  rw [Distribution.ofFun_congr_ae hae, ofFun_Ioi0_const_mul]
  exact B.mixed_eulerDerivDist_greenPP ω ℓ hr
    (hϕ.of_le (by norm_num)) (hϕPlus.of_le (by norm_num))

/-- Symmetric mixed distributional radial Euler derivative
$r \partial_r (-\frac{\mathfrak{p}(s)}{s^2} \mathsf{T}_\ell^+(s, r)) =
\frac{\mathfrak{p}(s)}{s^2} (-\mathsf{Q}_\ell^+(r, s) + s^2 \mathcal{W}\{\phi, \phi^+\}(s)
\delta_s)$ in variable $r$ for fixed $s > 0$. -/
theorem mixed_eulerDerivDist_greenPP_left (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hϕ : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) (hϕPlus : ContDiffOn ℝ 1 ϕPlus (Set.Ioi 0)) :
    eulerDerivDist (-(B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) •
        Distribution.ofFun Ioi0 (fun r ↦ auxT ϕ ϕPlus s r) volume ⊤) =
      (B.frakP ω ℓ ϕ ϕPlus s / (s : ℂ) ^ 2) •
        (-Distribution.ofFun Ioi0 (fun r ↦ auxQ ϕ ϕPlus r s) volume ⊤ +
          ((s : ℂ) ^ 2 * wronskian ϕ ϕPlus s) • diracIoi s) := by
  rw [eulerDerivDist_smul, mixed_eulerDerivDist_auxG_left hs hϕ hϕPlus, neg_smul,
    ← smul_neg, neg_sub, sub_eq_neg_add]

@[simp] theorem modalGreenPlus_diag (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) :
    B.modalGreenPlus ω ℓ ϕ ϕPlus r r =
      ϕ r * ϕPlus r / (B.qTilde1 ω ℓ r * wronskian ϕ ϕPlus r) := by
  rw [B.modalGreenPlus_def, sub_self, heaviside_zero]; ring

@[simp] theorem greenPP_diag (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) :
    B.greenPP ω ℓ ϕ ϕPlus r r =
      (ϕ r * ϕPlus r / (B.qTilde1 ω ℓ r * wronskian ϕ ϕPlus r)) /
        ((B.c0 r ^ 2 * B.rho0 r * r ^ 2 : ℝ) : ℂ) := by
  rw [greenPP_def, B.modalGreenPlus_diag]

/-- Poloidal-radial directional modal Green's kernel
$G_\ell^{\mathrm{BP}}(r, s) = \sqrt{\ell(\ell+1)} [\mathsf{T}_\ell^+(r, s) +
\mathsf{G}_\ell^+(r, s)(2 - r \alpha_{p_0}(r) / \gamma(r))] /
(\mathcal{W}_\ell^+(r) \mathfrak{F}(r) r^2)$. -/
def greenBP (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
    (auxT ϕ ϕPlus r s +
      auxG ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ)) /
    (wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2)

theorem greenBP_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    B.greenBP ω ℓ ϕ ϕPlus r s =
      ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        (auxT ϕ ϕPlus r s +
          auxG ϕ ϕPlus r s * ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ)) /
        (wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2) := by rfl

/-- Radial-poloidal directional modal Green's kernel
$G_\ell^{\mathrm{PB}}(r, s) = \sqrt{\ell(\ell+1)} [\mathsf{T}_\ell^+(s, r) +
\mathsf{G}_\ell^+(r, s)(2 - s \alpha_{p_0}(s) / \gamma(s))] /
(\mathcal{W}_\ell^+(s) \mathfrak{F}(s) s^2)$. -/
def greenPB (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
    (auxT ϕ ϕPlus s r +
      auxG ϕ ϕPlus r s * ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ)) /
    (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2)

theorem greenPB_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    B.greenPB ω ℓ ϕ ϕPlus r s =
      ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        (auxT ϕ ϕPlus s r +
          auxG ϕ ϕPlus r s * ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ)) /
        (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2) := by rfl

/-- Reciprocity identity $G_\ell^{\mathrm{PB}}(r, s) = G_\ell^{\mathrm{BP}}(s, r)$ between the
radial-poloidal and poloidal-radial directional Green's kernels. -/
theorem greenPB_eq_greenBP_swap (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    B.greenPB ω ℓ ϕ ϕPlus r s = B.greenBP ω ℓ ϕ ϕPlus s r := by
  rw [greenPB_def, greenBP_def, auxG_symm ϕ ϕPlus r s]

/-- Regular part $G_\ell^{\mathrm{BBreg}}(r, s)$ of the poloidal-poloidal directional modal
Green's kernel assembled from $\mathsf{Q}_\ell^+$, $\mathsf{T}_\ell^+$, and $\mathsf{G}_\ell^+$. -/
def greenBBreg (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  -(((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r) *
    (auxQ ϕ ϕPlus r s +
      ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) * auxT ϕ ϕPlus r s +
      ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) * auxT ϕ ϕPlus s r +
      ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
        ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) * auxG ϕ ϕPlus r s) /
    (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2)

theorem greenBBreg_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    B.greenBBreg ω ℓ ϕ ϕPlus r s =
      -(((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r) *
        (auxQ ϕ ϕPlus r s +
          ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) * auxT ϕ ϕPlus r s +
          ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) * auxT ϕ ϕPlus s r +
          ((2 - r * invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
            ((2 - s * invScaleHeight B.p0 s / B.gamma s : ℝ) : ℂ) * auxG ϕ ϕPlus r s) /
        (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2) := by rfl

/-- Poloidal-poloidal directional modal Green's kernel
$G_\ell^{\mathrm{BB}}(r, \cdot) = G_\ell^{\mathrm{BBreg}}(r, \cdot) -
\frac{1}{\mathfrak{F}(r)} \delta_r \in \mathcal{D}'((0, \infty), \mathbb{C})$ in variable
$s \in (0, \infty)$. -/
def greenBBDist (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) : 𝓓'(Ioi0, ℂ) :=
  Distribution.ofFun Ioi0 (fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s) volume ⊤ -
    (1 / B.frakF ω r) • diracIoi r

theorem greenBBDist_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r : ℝ) :
    B.greenBBDist ω ℓ ϕ ϕPlus r =
      Distribution.ofFun Ioi0 (fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s) volume ⊤ -
        (1 / B.frakF ω r) • diracIoi r := by rfl

end SolarBackground

end Papers.arxiv_2401_17080
