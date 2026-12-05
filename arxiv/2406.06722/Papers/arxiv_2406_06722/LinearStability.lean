module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.NonlocalModel
public import Papers.arxiv_2406_06722.ExistenceWaves
public import Papers.arxiv_2406_06722.SturmLiouvilleEvenInertia

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Inertia of the Linearized Operator (Lemma 5)

Formalizes Lemma 5 (`lem-stab-1`, lines 650–703) of Spencer Locke and Dmitry E. Pelinovsky,
*On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations
- `l2InnerPer`, `slCoeffP`, `slCoeffQ`, `linOp`, `ConstrainedSpace`, `h1PerNormSq`,
  `linOp_eq_slOp`, `l2Inner_linOp_eq_slBilinearForm`, `l2Inner_linOp_self_eq_slQuadForm`,
  `smoothWave_sl_coeff_props`, `deriv_smoothWave_props`: real $L^2(\mathbb{T})$ inner product,
  linearized Sturm–Liouville operator
  $\mathcal{L} = -\partial_u (c^2 - 2\eta) \partial_u - 1 + 2\eta''$ (`lin-operator`),
  constrained subspace
  $\mathcal{X}_c = \{v : \langle 1, v \rangle = \langle \eta'', v \rangle = 0\}$
  (`function-space`), and $H^1_{\mathrm{per}}(\mathbb{T})$ norm squared.
- `linOp_deriv_smoothWave_eq_zero`, `exists_even_zero_mode`, `lemma_5_spectral_inertia`:
  spectral inertia of $\mathcal{L}$ along `smoothWave c` (`lem-stab-1`): two simple negative
  eigenvalues $\mu_0 < \mu_1 < 0$, simple zero kernel $\ker \mathcal{L} = \mathrm{span}(\eta')$,
  and uniform coercive spectral gap on $\{e_0, e_1, \eta'\}^\perp$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lin-operator` (eq. 637), `function-space` (eq. 642): `linOp`, `ConstrainedSpace`.
  - `lem-stab-1` (lines 650–703): `linOp_deriv_smoothWave_eq_zero`, `exists_even_zero_mode`,
    `lemma_5_spectral_inertia`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti
open scoped Topology

private lemma cd_step {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := hf.deriv'

private lemma cd_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun n ↦ cd_step (hf.of_le (by simp))

private lemma diff_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Differentiable ℝ f := hf.differentiable (by simp)

private lemma periodic_deriv_self {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun u ↦ by
  have h1 : deriv (fun v ↦ f (v + 2 * Real.pi)) u = deriv f (u + 2 * Real.pi) := by
    simpa using deriv_comp_add_const f (2 * Real.pi) u
  rw [← h1, show (fun v ↦ f (v + 2 * Real.pi)) = f from funext hf]

private lemma periodic_even_bound {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) :
    ∃ M ≥ 0, ∀ u : ℝ, |f u| ≤ M := by
  have hne : (Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp hcont).continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun u ↦ ?_⟩
  obtain ⟨hmem, z, hz⟩ := toIocMod_symm_Ioc Real.pi_pos u
  rw [hz, hper.zsmul z]; exact hx₀ (Ioc_subset_Icc_self hmem)

/-! ### Linearized Operator, Constrained Subspace, and Smooth-Wave Coefficients -/

/-- Real $L^2(\mathbb{T})$ inner product $\int_{-\pi}^{\pi} f(u) g(u)\,du$. -/
@[expose] noncomputable def l2InnerPer (f g : ℝ → ℝ) : ℝ :=
  ∫ u in (-Real.pi)..Real.pi, f u * g u

/-- Definitional unfolding of `l2InnerPer`. -/
theorem l2InnerPer_def (f g : ℝ → ℝ) :
    l2InnerPer f g = ∫ u in (-Real.pi)..Real.pi, f u * g u := rfl

/-- Sturm–Liouville principal weight $p(u) = c^2 - 2\eta(u)$ of the linearized operator. -/
@[expose] noncomputable def slCoeffP (c : ℝ) (η : ℝ → ℝ) (u : ℝ) : ℝ := c ^ 2 - 2 * η u

/-- Definitional unfolding of `slCoeffP`. -/
theorem slCoeffP_def (c : ℝ) (η : ℝ → ℝ) (u : ℝ) : slCoeffP c η u = c ^ 2 - 2 * η u := rfl

/-- Sturm–Liouville potential $q(u) = 2\eta''(u) - 1$ of the linearized operator. -/
@[expose] noncomputable def slCoeffQ (η : ℝ → ℝ) (u : ℝ) : ℝ := 2 * deriv (deriv η) u - 1

/-- Definitional unfolding of `slCoeffQ`. -/
theorem slCoeffQ_def (η : ℝ → ℝ) (u : ℝ) : slCoeffQ η u = 2 * deriv (deriv η) u - 1 := rfl

/-- Linearized Sturm–Liouville operator
$\mathcal{L} v = -\partial_u((c^2 - 2\eta)\partial_u v) - v + 2\eta'' v$
(`lin-operator`, eq. 637). -/
@[expose] noncomputable def linOp (c : ℝ) (η v : ℝ → ℝ) (u : ℝ) : ℝ :=
  -deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv v t) u - v u + 2 * deriv (deriv η) u * v u

/-- Definitional unfolding of `linOp`. -/
theorem linOp_def (c : ℝ) (η v : ℝ → ℝ) (u : ℝ) :
    linOp c η v u =
      -deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv v t) u - v u + 2 * deriv (deriv η) u * v u := rfl

/-- Constrained perturbation subspace
$\mathcal{X}_c = \{v : \langle 1, v \rangle = 0 \wedge \langle \eta'', v \rangle = 0\}$
(`function-space`, eq. 642). -/
def ConstrainedSpace (η v : ℝ → ℝ) : Prop :=
  l2InnerPer (fun _ ↦ 1) v = 0 ∧ l2InnerPer (deriv (deriv η)) v = 0

/-- Definitional unfolding of `ConstrainedSpace`. -/
theorem constrainedSpace_iff (η v : ℝ → ℝ) :
    ConstrainedSpace η v ↔ l2InnerPer (fun _ ↦ 1) v = 0 ∧ l2InnerPer (deriv (deriv η)) v = 0 :=
  Iff.rfl

/-- Squared $H^1_{\mathrm{per}}(\mathbb{T})$ Sobolev norm
$\|v\|_{H^1_{\mathrm{per}}}^2 = \int_{-\pi}^{\pi} (v(u)^2 + (v'(u))^2)\,du$. -/
@[expose] noncomputable def h1PerNormSq (v : ℝ → ℝ) : ℝ :=
  ∫ u in (-Real.pi)..Real.pi, (v u ^ 2 + deriv v u ^ 2)

/-- Definitional unfolding of `h1PerNormSq`. -/
theorem h1PerNormSq_def (v : ℝ → ℝ) :
    h1PerNormSq v = ∫ u in (-Real.pi)..Real.pi, (v u ^ 2 + deriv v u ^ 2) := rfl

/-- Pointwise identity expressing `linOp` in Sturm–Liouville divergence form. -/
theorem linOp_eq_slOp (c : ℝ) (η v : ℝ → ℝ) (u : ℝ) :
    linOp c η v u = -deriv (fun t ↦ slCoeffP c η t * deriv v t) u + slCoeffQ η u * v u := by
  simp only [linOp_def, slCoeffP_def, slCoeffQ_def]; ring

/-- Pairing identity $\langle \mathcal{L} v, w \rangle = \mathcal{B}_{p,q}(v, w)$ on
$2\pi$-periodic functions. -/
theorem l2Inner_linOp_eq_slBilinearForm {c : ℝ} {η v w : ℝ → ℝ}
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hv_per : Function.Periodic v (2 * Real.pi))
    (hw_per : Function.Periodic w (2 * Real.pi))
    (hη : ContDiff ℝ 2 η) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 1 w) :
    l2InnerPer (linOp c η v) w = slBilinearForm (slCoeffP c η) (slCoeffQ η) v w := by
  have hp_per : Function.Periodic (slCoeffP c η) (2 * Real.pi) := fun u ↦ by
    simp [slCoeffP_def, hη_per u]
  have hp_c1 : ContDiff ℝ 1 (slCoeffP c η) :=
    contDiff_const.sub (contDiff_const.mul (hη.of_le (by norm_num)))
  have hq_cont : Continuous (slCoeffQ η) :=
    (continuous_const.mul (cd_step (cd_step hη)).continuous).sub continuous_const
  rw [slBilinearForm_eq_integral_op hp_per hv_per hw_per hp_c1 hq_cont hv hw, l2InnerPer_def]
  exact integral_congr fun u _ ↦ by rw [linOp_eq_slOp]

/-- Quadratic form identity $\langle \mathcal{L} v, v \rangle = \mathcal{Q}_{p,q}(v)$ on
$2\pi$-periodic $C^2$ functions. -/
theorem l2Inner_linOp_self_eq_slQuadForm {c : ℝ} {η v : ℝ → ℝ}
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hv_per : Function.Periodic v (2 * Real.pi))
    (hη : ContDiff ℝ 2 η) (hv : ContDiff ℝ 2 v) :
    l2InnerPer (linOp c η v) v = slQuadForm (slCoeffP c η) (slCoeffQ η) v :=
  l2Inner_linOp_eq_slBilinearForm hη_per hv_per hv_per hη hv (hv.of_le (by norm_num))

private lemma deriv_odd_of_even {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ u, f (-u) = f u) (u : ℝ) : deriv f (-u) = -deriv f u := by
  have hev : evenPart f = f := funext fun x ↦ by simp [evenPart_def, heven x]
  have h1 := deriv_evenPart (diff_of_top hf) u
  have h2 := deriv_evenPart (diff_of_top hf) (-u)
  rw [hev] at h1 h2; rw [h1, h2, oddPart_neg]

private lemma deriv_even_of_odd {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hodd : ∀ u, f (-u) = -f u) (u : ℝ) : deriv f (-u) = deriv f u := by
  have ho : oddPart f = f := funext fun x ↦ by simp [oddPart_def, hodd x]
  have h1 := deriv_oddPart (diff_of_top hf) u
  have h2 := deriv_oddPart (diff_of_top hf) (-u)
  rw [ho] at h1 h2; rw [h1, h2, evenPart_neg]

/-- Sturm–Liouville coefficient bounds and parity properties along `smoothWave c` for
$c \in (1, c_*)$. -/
theorem smoothWave_sl_coeff_props {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    Function.Periodic η (2 * Real.pi) ∧ (∀ u, η (-u) = η u) ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧
      Function.Periodic (slCoeffP c η) (2 * Real.pi) ∧
      (∀ u, slCoeffP c η (-u) = slCoeffP c η u) ∧ ContDiff ℝ (⊤ : ℕ∞) (slCoeffP c η) ∧
      (∃ p_min > 0, ∀ u, p_min ≤ slCoeffP c η u) ∧
      (∃ p_max > 0, ∀ u, slCoeffP c η u ≤ p_max) ∧
      Function.Periodic (slCoeffQ η) (2 * Real.pi) ∧
      (∀ u, slCoeffQ η (-u) = slCoeffQ η u) ∧ ContDiff ℝ (⊤ : ℕ∞) (slCoeffQ η) ∧
      (∃ q_max ≥ 0, ∀ u, |slCoeffQ η u| ≤ q_max) := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  obtain ⟨hwave, _, _, _⟩ := smoothWave_props hc
  obtain ⟨hprof, hsmooth, _⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨hper, heven, _, _⟩ := isSingleLobeProfile_iff.mp hprof
  have ha_lt := sqrt_two_mul_lt_half_sq hc0 (smoothWaveEnergy_spec hc).1.2
  have ha_nn : 0 ≤ Real.sqrt (2 * smoothWaveEnergy c) := Real.sqrt_nonneg _
  have hd1_odd := deriv_odd_of_even hsmooth heven
  have hd2_even := deriv_even_of_odd (cd_top_deriv hsmooth) hd1_odd
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) (slCoeffQ (smoothWave c)) :=
    (contDiff_const.mul (cd_top_deriv (cd_top_deriv hsmooth))).sub contDiff_const
  obtain ⟨q_max, hq_nn, hq_b⟩ := periodic_even_bound
    (fun u ↦ by simp [slCoeffQ_def, periodic_deriv_self (periodic_deriv_self hper) u])
    hq_smooth.continuous
  refine ⟨hper, heven, hsmooth, fun u ↦ by simp [slCoeffP_def, hper u],
    fun u ↦ by simp [slCoeffP_def, heven u],
    contDiff_const.sub (contDiff_const.mul hsmooth),
    ⟨c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c), by linarith, fun u ↦ by
      have hb := abs_le.mp (smoothWave_abs_le hc u); simp only [slCoeffP_def]; linarith⟩,
    ⟨c ^ 2 + 2 * Real.sqrt (2 * smoothWaveEnergy c), by positivity, fun u ↦ by
      have hb := abs_le.mp (smoothWave_abs_le hc u); simp only [slCoeffP_def]; linarith⟩,
    fun u ↦ by simp [slCoeffQ_def, periodic_deriv_self (periodic_deriv_self hper) u],
    fun u ↦ by simp [slCoeffQ_def, hd2_even u], hq_smooth, ⟨q_max, hq_nn, hq_b⟩⟩

/-- Parity, sign on $(0, \pi)$, positive $L^2$ norm, and membership in $\mathcal{X}_c$ of the
translation zero-mode $\eta'$ along `smoothWave c`. -/
theorem deriv_smoothWave_props {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    Function.Periodic (deriv η) (2 * Real.pi) ∧
      (∀ u, deriv η (-u) = -deriv η u) ∧
      ContDiff ℝ (⊤ : ℕ∞) (deriv η) ∧
      (∀ u ∈ Ioo 0 Real.pi, deriv η u < 0) ∧
      0 < l2InnerPer (deriv η) (deriv η) ∧
      ConstrainedSpace η (deriv η) := by
  dsimp only
  obtain ⟨hwave, h0, hpi, hen⟩ := smoothWave_props hc
  obtain ⟨hprof, hsmooth, _⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨hper, heven, _, hanti⟩ := isSingleLobeProfile_iff.mp hprof
  have hd1_odd := deriv_odd_of_even hsmooth heven
  have hd1_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (smoothWave c)) := cd_top_deriv hsmooth
  have hd1_neg : ∀ u ∈ Ioo 0 Real.pi, deriv (smoothWave c) u < 0 := fun u hu ↦ by
    refine lt_of_le_of_ne
      (antitoneOn_deriv_nonpos hanti.antitoneOn hu (diff_of_top hsmooth u)) fun h0_eq ↦ ?_
    have he := hen u; rw [firstIntegral_def, h0_eq] at he
    have hlt1 := hanti (Ioo_subset_Icc_self hu) ⟨Real.pi_pos.le, le_rfl⟩ hu.2
    have hlt2 := hanti ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1
    rw [h0] at hlt2; rw [hpi] at hlt1
    have ha_nn : 0 ≤ Real.sqrt (2 * smoothWaveEnergy c) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (2 * smoothWaveEnergy c) ^ 2 = 2 * smoothWaveEnergy c :=
      Real.sq_sqrt (by have := (smoothWaveEnergy_spec hc).1.1; positivity)
    nlinarith
  have hd1_norm_pos : 0 < l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c)) := by
    rw [l2InnerPer_def]
    exact intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (hd1_smooth.continuous.mul hd1_smooth.continuous).continuousOn
      (fun x _ ↦ mul_self_nonneg _)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        mul_self_pos.mpr (hd1_neg _ ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩).ne⟩
  have hcon : ConstrainedSpace (smoothWave c) (deriv (smoothWave c)) := by
    rw [constrainedSpace_iff, l2InnerPer_def, l2InnerPer_def]
    refine ⟨integral_neg_pi_pi_eq_zero_of_odd fun x ↦ by simp [hd1_odd x],
      integral_neg_pi_pi_eq_zero_of_odd fun x ↦ ?_⟩
    have hd2 := deriv_even_of_odd hd1_smooth hd1_odd x
    change deriv (deriv (smoothWave c)) (-x) * deriv (smoothWave c) (-x) =
      -(deriv (deriv (smoothWave c)) x * deriv (smoothWave c) x)
    rw [hd2, hd1_odd x]; ring
  exact ⟨periodic_deriv_self hper, hd1_odd, hd1_smooth, hd1_neg, hd1_norm_pos, hcon⟩

/-! ### Lemma 5: Spectral Inertia of the Linearized Operator (`lem-stab-1`) -/

/-- Translational zero mode: differentiating $(c^2 - 2\eta)\eta'' - (\eta')^2 + \eta = 0$ in $u$
yields $\mathcal{L}\eta' = 0$ (`lem-stab-1`, line 659). -/
theorem linOp_deriv_smoothWave_eq_zero {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : ℝ) :
    linOp c (smoothWave c) (deriv (smoothWave c)) u = 0 := by
  obtain ⟨hwave, _, _, _⟩ := smoothWave_props hc
  obtain ⟨_, hsmooth, hode⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨_, hode_eq⟩ := isTravelingWaveODEOn_iff.mp hode
  set η := smoothWave c
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv η) := cd_top_deriv hsmooth
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv η)) := cd_top_deriv h1
  have hd_ode : HasDerivAt
      (fun t ↦ (c ^ 2 - 2 * η t) * deriv (deriv η) t - (deriv η t) ^ 2 + η t) 0 u :=
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ hode_eq t (mem_univ t))
  have h_p : HasDerivAt (fun t ↦ c ^ 2 - 2 * η t) (-2 * deriv η u) u :=
    ((hasDerivAt_const u (c ^ 2)).sub ((diff_of_top hsmooth u).hasDerivAt.const_mul 2)).congr_deriv
      (by ring)
  have h_sq : HasDerivAt (fun t ↦ (deriv η t) ^ 2) (2 * deriv η u * deriv (deriv η) u) u :=
    ((diff_of_top h1 u).hasDerivAt.pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have h_ode' := (((h_p.mul (diff_of_top h2 u).hasDerivAt).sub h_sq).add
    (diff_of_top hsmooth u).hasDerivAt).unique hd_ode
  have hd_p_d2 : deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv (deriv η) t) u =
      (-2 * deriv η u) * deriv (deriv η) u + (c ^ 2 - 2 * η u) * deriv (deriv (deriv η)) u :=
    (h_p.mul (diff_of_top h2 u).hasDerivAt).deriv
  rw [linOp_def, hd_p_d2]; linarith

/-- Second-derivative values of `smoothWave c` at the crest $u = 0$ and trough $u = \pi$. -/
theorem smoothWave_d2_endpoints {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    let a := Real.sqrt (2 * smoothWaveEnergy c)
    (c ^ 2 - 2 * a) * deriv (deriv η) 0 = -a ∧
      (c ^ 2 + 2 * a) * deriv (deriv η) Real.pi = a := by
  dsimp only
  obtain ⟨hwave, h0, hpi, _⟩ := smoothWave_props hc
  obtain ⟨hprof, hsmooth, hode⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨hper, heven, _, _⟩ := isSingleLobeProfile_iff.mp hprof
  obtain ⟨_, hode_eq⟩ := isTravelingWaveODEOn_iff.mp hode
  obtain ⟨hd0, hdpi⟩ :=
    deriv_eq_zero_at_zero_and_pi_of_even_periodic hper heven (diff_of_top hsmooth)
  have he0 := hode_eq 0 (mem_univ 0); rw [h0, hd0] at he0
  have hepi := hode_eq Real.pi (mem_univ Real.pi); rw [hpi, hdpi] at hepi
  exact ⟨by linarith, by linarith⟩

private lemma halfPeriodIntegral_eq_pi {E c : ℝ} (hE : 0 < E)
    (hper : periodFunction E c = 2 * Real.pi) : halfPeriodIntegral E c = Real.pi := by
  rw [periodFunction_def, ite_eq_right_iff.mpr fun h ↦ absurd h hE.ne'] at hper; linarith

/-- Smooth angle diffeomorphism properties of `smoothAngleMap` and `smoothAngle` on
$(0, \mathcal{E}_c)$. -/
theorem smoothAngle_props {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    let f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.cos τ)
    (∀ τ, 0 < f τ) ∧
      (∀ θ, HasDerivAt (smoothAngleMap c ℰ) (f θ) θ) ∧
      StrictMono (smoothAngleMap c ℰ) ∧
      (∀ u, smoothAngleMap c ℰ (smoothAngle c ℰ u) = u) ∧
      (∀ θ, smoothAngle c ℰ (smoothAngleMap c ℰ θ) = θ) ∧
      smoothAngle c ℰ 0 = 0 ∧
      smoothAngle c ℰ (halfPeriodIntegral ℰ c) = Real.pi ∧
      (∀ u, smoothAngle c ℰ (-u) = -smoothAngle c ℰ u) ∧
      (∀ u, smoothAngle c ℰ (u + 2 * halfPeriodIntegral ℰ c) = smoothAngle c ℰ u + 2 * Real.pi) ∧
      (∀ u, HasDerivAt (smoothAngle c ℰ) (1 / f (smoothAngle c ℰ u)) u) := by
  dsimp only
  have hℰ_pos : 0 < ℰ := hℰ.1
  set a := Real.sqrt (2 * ℰ); have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hrad_min : 0 < c ^ 2 - 2 * a := by linarith
  let f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.cos τ)
  have hf_pos : ∀ τ, 0 < f τ := fun τ ↦ Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one τ])
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  set Φ := smoothAngleMap c ℰ
  have hΦ0 : Φ 0 = 0 := by simp [Φ, smoothAngleMap_def]
  have hΦ_deriv : ∀ θ, HasDerivAt Φ (f θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 θ)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun θ ↦ (hΦ_deriv θ).continuousAt
  have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun θ ↦ by
    rw [(hΦ_deriv θ).deriv]; exact hf_pos θ
  set m₀ := Real.sqrt (c ^ 2 - 2 * a); have hm₀ : 0 < m₀ := Real.sqrt_pos.mpr hrad_min
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · set R := (-y) / m₀ + 1
      have hR : 0 < R := add_pos (div_pos (neg_pos.mpr hy_neg) hm₀) zero_lt_one
      have hmul : m₀ * R = -y + m₀ := by dsimp [R]; field_simp [hm₀.ne']
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Φ f (by linarith : -R < 0)
        hΦ_cont.continuousOn (fun x _ ↦ hΦ_deriv x)
      rw [hΦ0, zero_sub, zero_sub, neg_neg, eq_div_iff hR.ne'] at hξ
      have hfξ : m₀ ≤ f ξ := Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one ξ])
      have hΦ_neg_R : Φ (-R) ≤ y := by nlinarith [mul_le_mul_of_nonneg_right hfξ hR.le]
      obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : -R ≤ 0)
        (hΦ_cont.continuousOn : ContinuousOn Φ (Icc (-R) 0)) ⟨hΦ_neg_R, by linarith [hΦ0]⟩
      exact ⟨θ, hθ⟩
    · exact ⟨0, hΦ0⟩
    · set R := y / m₀ + 1
      have hR : 0 < R := add_pos (div_pos hy_pos hm₀) zero_lt_one
      have hmul : m₀ * R = y + m₀ := by dsimp [R]; field_simp [hm₀.ne']
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Φ f hR
        hΦ_cont.continuousOn (fun x _ ↦ hΦ_deriv x)
      rw [hΦ0, sub_zero, sub_zero, eq_div_iff hR.ne'] at hξ
      have hfξ : m₀ ≤ f ξ := Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one ξ])
      have hΦ_R : y ≤ Φ R := by nlinarith [mul_le_mul_of_nonneg_right hfξ hR.le]
      obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hR.le
        (hΦ_cont.continuousOn : ContinuousOn Φ (Icc 0 R)) ⟨by linarith [hΦ0], hΦ_R⟩
      exact ⟨θ, hθ⟩
  have hΦΘ : ∀ u, Φ (smoothAngle c ℰ u) = u := Function.rightInverse_invFun hΦ_surj
  have hΘΦ : ∀ θ, smoothAngle c ℰ (Φ θ) = θ := fun θ ↦ hΦ_mono.injective (hΦΘ (Φ θ))
  have hΘ0 : smoothAngle c ℰ 0 = 0 := by have := hΘΦ 0; rwa [hΦ0] at this
  have hΦ_pi : Φ Real.pi = halfPeriodIntegral ℰ c := by
    have hmin_eq : min a (c ^ 2 / 2) = a := min_eq_left ha_lt.le
    obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ.1
    rw [hmin_eq] at hF_cont hF_deriv
    set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
    have heq := eq_of_hasDerivAt_zero_Icc Real.pi_pos.le
      ((hF_cont.comp (by fun_prop : ContinuousOn (fun θ ↦ a * Real.cos θ) (Icc 0 Real.pi))
        fun θ _ ↦ ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩).add
          hΦ_cont.continuousOn)
      fun θ hθ ↦ by
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hcos_gt : -1 < Real.cos θ := lt_of_le_of_ne (Real.neg_one_le_cos θ) fun h ↦ by
          have := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
          rw [Real.cos_pi] at this; linarith
        have hcos_lt : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) fun h ↦ by
          have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
          rw [Real.cos_zero] at this; linarith
        convert ((hF_deriv (a * Real.cos θ) ⟨by nlinarith, by nlinarith⟩).comp θ
          ((Real.hasDerivAt_cos θ).const_mul a)).add (hΦ_deriv θ) using 1
        simp only [halfPeriodIntegrand_def, f]
        have hsq_sin : 2 * ℰ - (a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 := by
          rw [← ha_sq]; nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [hsq_sin, Real.sqrt_sq (by positivity)]; field_simp [ha.ne', hsin_pos.ne']; ring
    change F (a * Real.cos Real.pi) + Φ Real.pi = F (a * Real.cos 0) + Φ 0 at heq
    rw [Real.cos_pi, mul_neg_one, Real.cos_zero, mul_one, hΦ0] at heq
    have hFneg : F (-a) = 0 := by simp [F]
    have hFa : F a = halfPeriodIntegral ℰ c := by simp only [F, halfPeriodIntegral_def, a, hmin_eq]
    linarith
  have hΦ_neg : ∀ θ, Φ (-θ) = -Φ θ := fun θ ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (fun x ↦ ((hΦ_deriv (-x)).comp x (hasDerivAt_neg x) |>.add (hΦ_deriv x)).differentiableAt)
      fun x ↦ by
        have hd := ((hΦ_deriv (-x)).comp x (hasDerivAt_neg x)).add (hΦ_deriv x)
        rw [hd.deriv]; dsimp [f]; rw [Real.cos_neg]; ring
    have := hconst θ 0; dsimp only [Function.comp_apply, Pi.add_apply] at this
    rw [neg_zero, hΦ0] at this; linarith
  have hΦ_shift : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * halfPeriodIntegral ℰ c := by
    have hconst := is_const_of_deriv_eq_zero
      (fun x ↦ (((hΦ_deriv (x + 2 * Real.pi)).comp x
        ((hasDerivAt_id x).add_const (2 * Real.pi))).sub (hΦ_deriv x)).differentiableAt)
      fun x ↦ by
        have hd := ((hΦ_deriv (x + 2 * Real.pi)).comp x ((hasDerivAt_id x).add_const _)).sub
          (hΦ_deriv x)
        rw [hd.deriv]; dsimp [f]; rw [Real.cos_add_two_pi]; ring
    intro θ; have h0' := hconst (-Real.pi) 0; have hθ := hconst θ 0
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at h0' hθ
    have hneg_pi : Φ (-Real.pi) = -halfPeriodIntegral ℰ c := by rw [hΦ_neg, hΦ_pi]
    have hpos_pi : Φ (-Real.pi + 2 * Real.pi) = halfPeriodIntegral ℰ c := by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, hΦ_pi]
    linarith
  have hΘ_cont : Continuous (smoothAngle c ℰ) := by
    let e := StrictMono.orderIsoOfSurjective Φ hΦ_mono hΦ_surj
    rw [show smoothAngle c ℰ = e.symm from
      funext fun u ↦ hΦ_mono.injective ((hΦΘ u).trans (e.apply_symm_apply u).symm)]
    exact e.symm.toHomeomorph.continuous
  refine ⟨hf_pos, hΦ_deriv, hΦ_mono, hΦΘ, hΘΦ, hΘ0,
    by rw [← hΦ_pi, hΘΦ Real.pi],
    fun u ↦ hΦ_mono.injective (by rw [hΦΘ (-u), hΦ_neg, hΦΘ u]),
    fun u ↦ hΦ_mono.injective (by rw [hΦΘ _, hΦ_shift, hΦΘ u]),
    fun u ↦ by
      simpa only [one_div] using HasDerivAt.of_local_left_inverse hΘ_cont.continuousAt
        (hΦ_deriv (smoothAngle c ℰ u)) (hf_pos _).ne' (Eventually.of_forall hΦΘ)⟩

private lemma smoothWave_halfPeriod_subst {c : ℝ} (hc : c ∈ Ioo 1 cStar) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-Real.sqrt (2 * smoothWaveEnergy c))
      (Real.sqrt (2 * smoothWaveEnergy c)))) :
    let a := Real.sqrt (2 * smoothWaveEnergy c)
    ∫ u in (0 : ℝ)..Real.pi, F (smoothWave c u) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        F (a * Real.sin θ) * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  set E := smoothWaveEnergy c; set a := Real.sqrt (2 * E)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hhalf := halfPeriodIntegral_eq_pi hspec.1.1 hspec.2
  obtain ⟨_, hΦ_deriv, _, hΦΘ, hΘΦ, hΘ0, hΘ_half, _, _, _⟩ := smoothAngle_props hc0 hspec.1
  rw [hhalf] at hΘ_half
  have hΘ0' : smoothAngle c E 0 = 0 := hΘ0
  have hΘ_half' : smoothAngle c E Real.pi = Real.pi := hΘ_half
  let uMap : ℝ → ℝ := fun θ ↦ smoothAngleMap c E (θ + Real.pi / 2)
  have hu_deriv : ∀ θ : ℝ, HasDerivAt uMap
      (Real.sqrt (c ^ 2 - 2 * a * Real.cos (θ + Real.pi / 2))) θ := fun θ ↦ by
    refine ((hΦ_deriv (θ + Real.pi / 2)).comp θ
      ((hasDerivAt_id θ).add_const (Real.pi / 2))).congr_deriv ?_
    dsimp [a]; ring
  have hu_lo : uMap (-Real.pi / 2) = 0 :=
    calc smoothAngleMap c E (-Real.pi / 2 + Real.pi / 2)
        = smoothAngleMap c E (smoothAngle c E 0) := by
          rw [show -Real.pi / 2 + Real.pi / 2 = 0 by ring, hΘ0']
      _ = 0 := hΦΘ 0
  have hu_hi : uMap (Real.pi / 2) = Real.pi :=
    calc smoothAngleMap c E (Real.pi / 2 + Real.pi / 2)
        = smoothAngleMap c E (smoothAngle c E Real.pi) := by
          rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, hΘ_half']
      _ = Real.pi := hΦΘ Real.pi
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, F (smoothWave c t)
  have hG_cont : Continuous (fun t ↦ F (smoothWave c t)) :=
    hF.comp_continuous (smoothWave_sl_coeff_props hc).2.2.1.continuous
      fun t ↦ abs_le.mp (smoothWave_abs_le hc t)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (F (smoothWave c x)) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 x)
      hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hG_cont.continuousAt
  have hchain : ∀ θ : ℝ,
      F (smoothWave c (uMap θ)) * Real.sqrt (c ^ 2 - 2 * a * Real.cos (θ + Real.pi / 2)) =
        F (-a * Real.sin θ) * Real.sqrt (c ^ 2 + 2 * a * Real.sin θ) := fun θ ↦ by
    have hη_u : smoothWave c (uMap θ) = -a * Real.sin θ := by
      rw [smoothWave_def, smoothOrbit_def, hΘΦ (θ + Real.pi / 2), Real.cos_add_pi_div_two]
      dsimp [a]; ring
    rw [hη_u, Real.cos_add_pi_div_two]; ring_nf
  have hlim_cont : Continuous (fun θ : ℝ ↦
      F (-a * Real.sin θ) * Real.sqrt (c ^ 2 + 2 * a * Real.sin θ)) :=
    (hF.comp_continuous (by fun_prop : Continuous fun θ : ℝ ↦ -a * Real.sin θ) fun θ ↦
      ⟨by nlinarith [Real.sin_le_one θ], by nlinarith [Real.neg_one_le_sin θ]⟩).mul (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)
    ((continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt).comp
      (continuous_iff_continuousAt.mpr fun θ ↦ (hu_deriv θ).continuousAt)).continuousOn
    (fun θ _ ↦ ((hG_deriv (uMap θ)).comp θ (hu_deriv θ)).congr_deriv (hchain θ))
    (hlim_cont.intervalIntegrable _ _)
  dsimp only [Function.comp_apply] at hftc
  rw [hu_lo, hu_hi, show G 0 = 0 by simp [G], sub_zero] at hftc
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun θ ↦ F (a * Real.sin θ) * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ))
    (a := -Real.pi / 2) (b := Real.pi / 2)
  rw [show -(-Real.pi / 2) = Real.pi / 2 by ring,
    show -(Real.pi / 2) = -Real.pi / 2 by ring] at hcomp
  change ∫ y in (-Real.pi / 2)..(Real.pi / 2),
      F (-a * Real.sin y) * Real.sqrt (c ^ 2 + 2 * a * Real.sin y) =
    ∫ t in (0 : ℝ)..Real.pi, F (smoothWave c t) at hftc
  rw [← hftc, ← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sin_neg]; ring_nf

private lemma energy_deriv_integral_identity {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    let E := smoothWaveEnergy c
    ∫ u in (0 : ℝ)..Real.pi, η u / (2 * E * (c ^ 2 - 2 * η u)) =
      -(1 / 2 : ℝ) * deriv (fun E' ↦ periodFunction E' c) E := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  set E := smoothWaveEnergy c; set a := Real.sqrt (2 * E)
  have hE_pos : 0 < E := hspec.1.1
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  have ha_lt := sqrt_two_mul_lt_half_sq hc0 hspec.1.2
  have hsub := smoothWave_halfPeriod_subst hc
    (F := fun y ↦ y / (2 * E * (c ^ 2 - 2 * y)))
    (continuousOn_id.div (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul continuousOn_id))) fun y hy ↦
        mul_ne_zero (by positivity) (by linarith [hy.2]))
  dsimp only at hsub; rw [hsub, (hasDerivAt_periodFunction_energy_smooth hc0 hspec.1).deriv,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hrad : 0 < c ^ 2 - 2 * a * Real.sin θ := by nlinarith [Real.sin_le_one θ]
  have hsq_rad := Real.sq_sqrt hrad.le
  have hsq_ne : Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  calc (a * Real.sin θ) / (2 * E * (c ^ 2 - 2 * (a * Real.sin θ))) *
        Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)
      = (a * Real.sin θ * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) /
          (a ^ 2 * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) ^ 2) := by
        rw [ha_sq, hsq_rad]; ring
    _ = -(1 / 2) * (-(2 / a) * (Real.sin θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ))) := by
        field_simp [ha_pos.ne', hsq_ne]

private lemma continuousWithinAt_zero_div_endpoint {g d : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : x₀ = 0 ∨ x₀ = Real.pi)
    (hg : ContDiff ℝ 2 g) (hd : ContDiff ℝ 2 d)
    (hgx : g x₀ = 0) (hdx : d x₀ = 0) (hddx : deriv d x₀ ≠ 0)
    {Q : ℝ → ℝ} (hQ0 : Q x₀ = deriv g x₀ / deriv d x₀)
    (hQ_ioo : ∀ u ∈ Ioo 0 Real.pi, Q u = g u / d u) :
    ContinuousWithinAt Q (Icc 0 Real.pi) x₀ := by
  have hdiff : Ioo (0 : ℝ) Real.pi \ {x₀} = Ioo 0 Real.pi := by
    ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_Ioo]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hz ↦ by
      rcases hx₀ with rfl | rfl <;> linarith [h.1, h.2]⟩⟩
  have hsg := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hg.differentiable (by norm_num) x₀).hasDerivAt.hasDerivWithinAt (s := Ioo 0 Real.pi))
  have hsd := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hd.differentiable (by norm_num) x₀).hasDerivAt.hasDerivWithinAt (s := Ioo 0 Real.pi))
  rw [hdiff] at hsg hsd
  have hlim : Tendsto Q (𝓝[Ioo 0 Real.pi] x₀) (𝓝 (Q x₀)) := by
    refine Tendsto.congr' (f₁ := fun t ↦ slope g x₀ t / slope d x₀ t)
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t - x₀ ≠ 0 := sub_ne_zero.mpr fun hz ↦ by
            rcases hx₀ with rfl | rfl <;> linarith [ht.1, ht.2]
          simp only [slope_def_field, hgx, hdx, sub_zero, div_eq_mul_inv, mul_inv, inv_inv]
          rw [hQ_ioo t ht, div_eq_mul_inv]
          calc g t * (t - x₀)⁻¹ * ((d t)⁻¹ * (t - x₀))
              = g t * (d t)⁻¹ * ((t - x₀)⁻¹ * (t - x₀)) := by ring
            _ = g t * (d t)⁻¹ := by rw [inv_mul_cancel₀ ht_ne, mul_one])
      (hQ0 ▸ hsg.div hsd hddx)
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := hlim ε hε
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun z hz hdist ↦ ?_⟩
  rcases eq_or_ne z x₀ with rfl | hne
  · simpa using hε
  · have hz_ioo : z ∈ Ioo 0 Real.pi := by
      rcases hx₀ with rfl | rfl
      · refine ⟨lt_of_le_of_ne hz.1 hne.symm, lt_of_le_of_ne hz.2 fun h ↦ ?_⟩
        rw [h, dist_zero_right, Real.norm_of_nonneg Real.pi_pos.le] at hdist
        linarith [min_le_right δ Real.pi]
      · refine ⟨lt_of_le_of_ne hz.1 fun h ↦ ?_, lt_of_le_of_ne hz.2 hne⟩
        rw [← h, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Real.pi_pos.le] at hdist
        linarith [min_le_right δ Real.pi]
    exact hδ_spec hz_ioo (hdist.trans_le (min_le_left _ _))

private lemma continuousOn_zero_div_on_Icc {g d : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hd : ContDiff ℝ 2 d)
    (hg0 : g 0 = 0) (hgpi : g Real.pi = 0)
    (hd0 : d 0 = 0) (hdpi : d Real.pi = 0)
    (hdd0 : deriv d 0 ≠ 0) (hddpi : deriv d Real.pi ≠ 0)
    (hd_ioo : ∀ x ∈ Ioo 0 Real.pi, d x ≠ 0) :
    ContinuousOn (fun u ↦ if u = 0 then deriv g 0 / deriv d 0
      else if u = Real.pi then deriv g Real.pi / deriv d Real.pi
      else g u / d u) (Icc 0 Real.pi) := by
  let Q : ℝ → ℝ := fun u ↦ if u = 0 then deriv g 0 / deriv d 0
    else if u = Real.pi then deriv g Real.pi / deriv d Real.pi else g u / d u
  have hQ_ioo : ∀ u ∈ Ioo 0 Real.pi, Q u = g u / d u := fun u hu ↦ by
    dsimp [Q]; simp [hu.1.ne', hu.2.ne]
  intro x hx
  change ContinuousWithinAt Q (Icc 0 Real.pi) x
  rcases eq_or_lt_of_le hx.1 with rfl | h0x
  · exact continuousWithinAt_zero_div_endpoint (Or.inl rfl) hg hd hg0 hd0 hdd0
      (by dsimp [Q]; simp) hQ_ioo
  · rcases eq_or_lt_of_le hx.2 with hxpi | hxpi
    · subst hxpi
      exact continuousWithinAt_zero_div_endpoint (Or.inr rfl) hg hd hgpi hdpi hddpi
        (by dsimp [Q]; simp [Real.pi_pos.ne']) hQ_ioo
    · refine (((hg.continuous.continuousAt.div hd.continuous.continuousAt
          (hd_ioo x ⟨h0x, hxpi⟩)).congr_of_eventuallyEq ?_).continuousWithinAt)
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0x, hxpi⟩] with t ht
      change Q t = g t / d t
      exact hQ_ioo t ht

/-- Construction of the even $C^2$ zero-energy mode $\psi_0$ solving $\mathcal{L}\psi_0 = 0$
(`lem-stab-1`, lines 670–690) with $\psi_0(0) = (2\mathcal{E}(c))^{-1/2} > 0$, $\psi_0'(0) = 0$,
$\psi_0(\pi) = -(2\mathcal{E}(c))^{-1/2} < 0$,
$\psi_0'(\pi) = -\frac{1}{2}\partial_{\mathcal{E}}T(\mathcal{E}(c), c)\eta''(\pi) > 0$, and a unique
interior root $z_1 \in (0, \pi)$. -/
theorem exists_even_zero_mode {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    let E := smoothWaveEnergy c
    ∃ (ψ₀ : ℝ → ℝ) (z₁ : ℝ),
      (∀ u, ψ₀ (-u) = ψ₀ u) ∧ ContDiff ℝ 2 ψ₀ ∧
      (∀ u, linOp c η ψ₀ u = 0) ∧
      ψ₀ 0 = 1 / Real.sqrt (2 * E) ∧ 0 < ψ₀ 0 ∧ deriv ψ₀ 0 = 0 ∧
      ψ₀ Real.pi = -(1 / Real.sqrt (2 * E)) ∧ ψ₀ Real.pi < 0 ∧
      deriv ψ₀ Real.pi =
        -(1 / 2 : ℝ) * deriv (fun E' ↦ periodFunction E' c) E * deriv (deriv η) Real.pi ∧
      0 < deriv ψ₀ Real.pi ∧
      z₁ ∈ Ioo 0 Real.pi ∧ ψ₀ z₁ = 0 ∧ ∀ x ∈ Ioo 0 Real.pi, ψ₀ x = 0 → x = z₁ := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  set η := smoothWave c; set p := slCoeffP c η; set q := slCoeffQ η
  set E := smoothWaveEnergy c; set a := Real.sqrt (2 * E)
  have hE_pos : 0 < E := hspec.1.1
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  obtain ⟨hper, heven, hsm, hp_per, hp_even, hp_sm, ⟨p_min, hp_min, hp_low⟩, _,
    hq_per, hq_even, hq_sm, _⟩ := smoothWave_sl_coeff_props hc
  obtain ⟨hd1_per, hd1_odd, hd1_sm, hd1_neg, _, _⟩ := deriv_smoothWave_props hc
  have hp_pos : ∀ u, 0 < p u := fun u ↦ lt_of_lt_of_le hp_min (hp_low u)
  obtain ⟨ψ₀, hψ_c2, hψ0, hpψ0, hψ_eq⟩ := ivp_inhom_sl_exists
    (hp_sm.of_le (by norm_num)) hq_sm.continuous continuous_const hp_pos (1 / a) 0
  have hdψ0 : deriv ψ₀ 0 = 0 := (mul_eq_zero.mp hpψ0).resolve_left (hp_pos 0).ne'
  have hψ_linop : ∀ u, linOp c η ψ₀ u = 0 := fun u ↦ by rw [linOp_eq_slOp]; exact hψ_eq u
  have hsol_ψ := isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ -q t) (S := univ)
    (fun x _ ↦ hp_pos x) (hp_sm.of_le (by norm_num)) hψ_c2 (fun x _ ↦ by linarith [hψ_eq x])
  have hψ_even : ∀ u, ψ₀ (-u) = ψ₀ u := fun u ↦ by
    have hsol_neg : ODE.IsSturmLiouvilleSolOn p (fun t ↦ -q t)
        (fun t ↦ ψ₀ (-t)) (fun t ↦ -(p t * deriv ψ₀ (-t))) univ :=
      ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦ by
        have hpu_c1 : ContDiff ℝ 1 (fun s ↦ p s * deriv ψ₀ s) :=
          (hp_sm.of_le (by norm_num)).mul (cd_step hψ_c2)
        refine ⟨hp_pos t, ?_, ?_⟩
        · have hd1 : HasDerivAt (fun s ↦ ψ₀ (-s)) (-deriv ψ₀ (-t)) t :=
            ((hψ_c2.differentiable (by norm_num) (-t)).hasDerivAt.comp t
              (hasDerivAt_neg t)).congr_deriv (by ring)
          convert hd1.hasDerivWithinAt using 1; field_simp [(hp_pos t).ne']
        · have hd2 : HasDerivAt (fun s ↦ -(p s * deriv ψ₀ (-s)))
              (deriv (fun s ↦ p s * deriv ψ₀ s) (-t)) t := by
            have heq_f : (fun s ↦ -(p s * deriv ψ₀ (-s))) =
                fun s ↦ -(p (-s) * deriv ψ₀ (-s)) := funext fun s ↦ by dsimp [p]; rw [hp_even s]
            rw [heq_f]
            exact (((hpu_c1.differentiable one_ne_zero (-t)).hasDerivAt.comp t
              (hasDerivAt_neg t)).neg).congr_deriv (by ring)
          refine hd2.hasDerivWithinAt.congr_deriv ?_
          have := hψ_eq (-t); dsimp [q] at this ⊢; rw [hq_even t] at this; linarith
    exact (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hp_sm.continuous.continuousOn
      hq_sm.continuous.neg.continuousOn (hsol_neg.mono (subset_univ _))
      (hsol_ψ.mono (subset_univ _)) ⟨by linarith [abs_nonneg u], abs_nonneg u⟩
      (by simp) (by simp [hdψ0]) u ⟨neg_abs_le u, le_abs_self u⟩).1
  let W : ℝ → ℝ := fun u ↦ p u * (deriv ψ₀ u * deriv η u - ψ₀ u * deriv (deriv η) u)
  have hW_deriv : ∀ u, HasDerivAt W 0 u := fun u ↦ by
    have hpu_ψ : ContDiff ℝ 1 (fun t ↦ p t * deriv ψ₀ t) :=
      (hp_sm.of_le (by norm_num)).mul (cd_step hψ_c2)
    have hpu_η : ContDiff ℝ 1 (fun t ↦ p t * deriv (deriv η) t) :=
      (hp_sm.of_le (by norm_num)).mul ((cd_top_deriv (cd_top_deriv hsm)).of_le (by norm_num))
    rw [show W = fun t ↦ (p t * deriv ψ₀ t) * deriv η t - ψ₀ t * (p t * deriv (deriv η) t) from
      funext fun t ↦ by dsimp [W]; ring]
    refine (((hpu_ψ.differentiable one_ne_zero u).hasDerivAt.mul
      (diff_of_top hd1_sm u).hasDerivAt).sub
      ((hψ_c2.differentiable (by norm_num) u).hasDerivAt.mul
        (hpu_η.differentiable one_ne_zero u).hasDerivAt)).congr_deriv ?_
    have h1 : deriv (fun t ↦ p t * deriv ψ₀ t) u = q u * ψ₀ u := by linarith [hψ_eq u]
    have h2 : deriv (fun t ↦ p t * deriv (deriv η) t) u = q u * deriv η u := by
      have h0 := linOp_deriv_smoothWave_eq_zero hc u
      rw [linOp_eq_slOp] at h0; dsimp [p, q] at h0 ⊢; linarith
    rw [h1, h2]; ring
  obtain ⟨hd2_0, hd2_pi⟩ := smoothWave_d2_endpoints hc
  obtain ⟨hdη0, hdηpi⟩ := deriv_eq_zero_at_zero_and_pi_of_even_periodic hper heven (diff_of_top hsm)
  have hη0_val : η 0 = a := (smoothWave_props hc).2.1
  have hηpi_val : η Real.pi = -a := (smoothWave_props hc).2.2.1
  have hW0 : W 0 = 1 := by
    dsimp [W, p, slCoeffP]; rw [hψ0, hdψ0, hdη0, hη0_val]
    have h1 : (c ^ 2 - 2 * a) * deriv (deriv η) 0 = -a := hd2_0
    calc (c ^ 2 - 2 * a) * (0 * 0 - 1 / a * deriv (deriv η) 0)
        = -(1 / a) * ((c ^ 2 - 2 * a) * deriv (deriv η) 0) := by ring
      _ = -(1 / a) * (-a) := by rw [h1]
      _ = 1 := by field_simp [ha_pos.ne']
  have hW_const : ∀ u, W u = 1 := fun u ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
      (fun x _ ↦ hW_deriv x) (continuous_const.intervalIntegrable 0 u)
    simp only [intervalIntegral.integral_zero] at h; linarith [hW0]
  have hψpi : ψ₀ Real.pi = -(1 / a) := by
    have h := hW_const Real.pi; dsimp [W, p, slCoeffP] at h; rw [hdηpi, hηpi_val] at h
    have hpi_d2 : (c ^ 2 - 2 * -a) * deriv (deriv η) Real.pi = a := by
      have : c ^ 2 - 2 * -a = c ^ 2 + 2 * a := by ring
      rw [this]; exact hd2_pi
    have h1 : ψ₀ Real.pi * ((c ^ 2 - 2 * -a) * deriv (deriv η) Real.pi) = -1 := by linarith
    rw [hpi_d2] at h1
    calc ψ₀ Real.pi = (ψ₀ Real.pi * a) * (1 / a) := by field_simp [ha_pos.ne']
      _ = -1 * (1 / a) := by rw [h1]
      _ = -(1 / a) := by ring
  have hd2_0_ne : deriv (deriv η) 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd2_0; linarith
  have hd2_pi_pos : 0 < deriv (deriv η) Real.pi := by
    have hden_pos : 0 < c ^ 2 + 2 * a := by positivity
    nlinarith
  let g : ℝ → ℝ := fun u ↦ 2 * E * ψ₀ u - η u
  have hg_c2 : ContDiff ℝ 2 g := (contDiff_const.mul hψ_c2).sub (hsm.of_le (by norm_num))
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [hψ0, hη0_val, ← ha_sq]; field_simp [ha_pos.ne']; ring
  have hgpi : g Real.pi = 0 := by
    dsimp [g]; rw [hψpi, hηpi_val, ← ha_sq]; field_simp [ha_pos.ne']; ring
  let Q : ℝ → ℝ := fun u ↦
    if u = 0 then deriv g 0 / deriv (deriv η) 0
    else if u = Real.pi then deriv g Real.pi / deriv (deriv η) Real.pi
    else g u / deriv η u
  have hQ_cont : ContinuousOn Q (Icc 0 Real.pi) :=
    continuousOn_zero_div_on_Icc hg_c2 (hd1_sm.of_le (by norm_num)) hg0 hgpi hdη0 hdηpi
      hd2_0_ne hd2_pi_pos.ne' fun x hx ↦ (hd1_neg x hx).ne
  have hQ_deriv : ∀ u ∈ Ioo 0 Real.pi, HasDerivAt Q (η u / p u) u := fun u hu ↦ by
    have hdη_ne : deriv η u ≠ 0 := (hd1_neg u hu).ne
    have hp_ne : p u ≠ 0 := (hp_pos u).ne'
    have hquot_d := ((hg_c2.differentiable (by norm_num) u).hasDerivAt.div
      (diff_of_top hd1_sm u).hasDerivAt hdη_ne)
    have hdg_u : deriv g u = 2 * E * deriv ψ₀ u - deriv η u :=
      (((hψ_c2.differentiable (by norm_num) u).hasDerivAt.const_mul (2 * E)).sub
        (diff_of_top hsm u).hasDerivAt).deriv
    have hW_u := hW_const u; dsimp [W, p, slCoeffP] at hW_u
    have hE_u : (c ^ 2 - 2 * η u) * deriv η u ^ 2 + η u ^ 2 = 2 * E := by
      have := (smoothWave_props hc).2.2.2 u; rw [firstIntegral_def] at this
      change 1 / 2 * (c ^ 2 - 2 * η u) * deriv η u ^ 2 + 1 / 2 * η u ^ 2 = E at this
      linarith
    have hode_full := (isSmoothSingleLobeWave_iff.mp (smoothWave_props hc).1).2.2
    rw [isTravelingWaveODEOn_iff] at hode_full
    have hode_u : (c ^ 2 - 2 * η u) * deriv (deriv η) u - deriv η u ^ 2 + η u = 0 :=
      hode_full.2 u (mem_univ u)
    refine (hquot_d.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      change Q t = g t / deriv η t
      dsimp [Q]; simp [ht.1.ne', ht.2.ne])).congr_deriv ?_
    have hp_ne' : c ^ 2 - 2 * η u ≠ 0 := hp_ne
    have hdη_ne' : deriv (smoothWave c) u ≠ 0 := hdη_ne
    rw [hdg_u]; dsimp [g, p, slCoeffP]; field_simp [hdη_ne', hp_ne']
    linear_combination (2 * E) * hW_u - hE_u + η u * hode_u
  have hftc_Q := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hQ_cont
    hQ_deriv ((hsm.continuous.div hp_sm.continuous fun t ↦ (hp_pos t).ne').intervalIntegrable _ _)
  have hQ0_val : Q 0 = 0 := by
    have hdg0 : deriv g 0 = 0 := by
      have hd := (((hψ_c2.differentiable (by norm_num) 0).hasDerivAt.const_mul (2 * E)).sub
        (diff_of_top hsm 0).hasDerivAt).deriv
      change deriv g 0 = _ at hd; rw [hd, hdψ0, hdη0]; ring
    dsimp [Q]; simp [hdg0]
  have hQpi_val : Q Real.pi = 2 * E * deriv ψ₀ Real.pi / deriv (deriv η) Real.pi := by
    have hdgpi : deriv g Real.pi = 2 * E * deriv ψ₀ Real.pi := by
      have hd := (((hψ_c2.differentiable (by norm_num) Real.pi).hasDerivAt.const_mul (2 * E)).sub
        (diff_of_top hsm Real.pi).hasDerivAt).deriv
      change deriv g Real.pi = _ at hd; rw [hd, hdηpi]; ring
    dsimp [Q]; simp [Real.pi_pos.ne', hdgpi]
  rw [hQ0_val, hQpi_val, sub_zero] at hftc_Q
  have hint_id : ∫ u in (0 : ℝ)..Real.pi, η u / (2 * E * p u) =
      -(1 / 2 : ℝ) * deriv (fun E' ↦ periodFunction E' c) E := by
    have := energy_deriv_integral_identity hc; dsimp only at this; exact this
  have hdψ_pi : deriv ψ₀ Real.pi =
      -(1 / 2 : ℝ) * deriv (fun E' ↦ periodFunction E' c) E * deriv (deriv η) Real.pi := by
    have h1 : ∫ u in (0 : ℝ)..Real.pi, η u / p u =
        (2 * E) * ∫ u in (0 : ℝ)..Real.pi, η u / (2 * E * p u) := by
      rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun u _ ↦ ?_
      field_simp [hE_pos.ne', (hp_pos u).ne']
    rw [h1, hint_id] at hftc_Q
    have hftc_mul := (div_eq_iff hd2_pi_pos.ne').mp hftc_Q.symm
    exact mul_left_cancel₀ (by positivity : (2 * E : ℝ) ≠ 0) (by linear_combination hftc_mul)
  have hdψ_pi_pos : 0 < deriv ψ₀ Real.pi := by
    rw [hdψ_pi]; have := periodFunction_deriv_energy_neg_smooth hc0 hspec.1; nlinarith
  have hψpi_neg : ψ₀ Real.pi < 0 := by rw [hψpi]; exact neg_lt_zero.mpr (by positivity)
  have hψ0_pos : 0 < ψ₀ 0 := by rw [hψ0]; positivity
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := intermediate_value_Icc' Real.pi_pos.le
    hψ_c2.continuous.continuousOn ⟨hψpi_neg.le, hψ0_pos.le⟩
  have hz₁_ioo : z₁ ∈ Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hz₁_mem.1 fun h ↦ by rw [← h] at hz₁_eq; linarith,
     lt_of_le_of_ne hz₁_mem.2 fun h ↦ by rw [h] at hz₁_eq; linarith⟩
  have hratio_mono : StrictMonoOn (fun u ↦ ψ₀ u / deriv η u) (Ioo 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
      (hψ_c2.continuous.continuousOn.div hd1_sm.continuous.continuousOn
        fun x hx ↦ (hd1_neg x hx).ne) fun x hx ↦ by
      have hx' : x ∈ Ioo 0 Real.pi := by rwa [isOpen_Ioo.interior_eq] at hx
      have hdiv_d : HasDerivAt (fun u ↦ ψ₀ u / deriv η u)
          ((deriv ψ₀ x * deriv η x - ψ₀ x * deriv (deriv η) x) / deriv η x ^ 2) x :=
        (hψ_c2.differentiable (by norm_num) x).hasDerivAt.div
          (diff_of_top hd1_sm x).hasDerivAt (hd1_neg x hx').ne
      rw [hdiv_d.deriv]
      have hW_x := hW_const x; dsimp [W] at hW_x
      have hnum : deriv ψ₀ x * deriv η x - ψ₀ x * deriv (deriv η) x = 1 / p x := by
        rw [eq_div_iff (hp_pos x).ne']; linarith
      rw [hnum]; exact div_pos (one_div_pos.mpr (hp_pos x)) (sq_pos_of_ne_zero (hd1_neg x hx').ne)
  refine ⟨ψ₀, z₁, hψ_even, hψ_c2, hψ_linop, hψ0, hψ0_pos, hdψ0,
    hψpi, hψpi_neg, hdψ_pi, hdψ_pi_pos,
    hz₁_ioo, hz₁_eq, fun x hx hψx ↦ hratio_mono.injOn hx hz₁_ioo (by simp [hψx, hz₁_eq])⟩

/-! ### Lemma 5: Full Spectral Inertia of $\mathcal{L}$ (`lem-stab-1`) -/

private lemma sl_evenPart_oddPart_eq_zero {p q v : ℝ → ℝ}
    (hp_even : ∀ x, p (-x) = p x) (hq_even : ∀ x, q (-x) = q x)
    (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 2 v)
    (hv_eq : ∀ x, -deriv (fun t ↦ p t * deriv v t) x + q x * v x = 0) :
    (∀ x, -deriv (fun t ↦ p t * deriv (evenPart v) t) x + q x * evenPart v x = 0) ∧
      (∀ x, -deriv (fun t ↦ p t * deriv (oddPart v) t) x + q x * oddPart v x = 0) := by
  have hpv : ContDiff ℝ 1 (fun t ↦ p t * deriv v t) := hp.mul (cd_step hv)
  have hv_neg_eq : ∀ x,
      -deriv (fun t ↦ p t * deriv (fun s ↦ v (-s)) t) x + q x * v (-x) = 0 := fun x ↦ by
    have hd1 : ∀ t, deriv (fun s ↦ v (-s)) t = -deriv v (-t) := fun t ↦
      (((hv.differentiable (by norm_num) (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t)).congr_deriv (by ring)).deriv
    have hfun : (fun t ↦ p t * deriv (fun s ↦ v (-s)) t) =
        fun t ↦ -(p (-t) * deriv v (-t)) := funext fun t ↦ by
      rw [hd1 t, hp_even t]; ring
    rw [hfun]
    have hd2 : HasDerivAt (fun t ↦ -(p (-t) * deriv v (-t)))
        (deriv (fun s ↦ p s * deriv v s) (-x)) x :=
      (((hpv.differentiable one_ne_zero (-x)).hasDerivAt.comp x
        (hasDerivAt_neg x)).neg).congr_deriv (by ring)
    rw [hd2.deriv, ← hq_even x]; exact hv_eq (-x)
  have hcomb : ∀ (s : ℝ) (x : ℝ),
      -deriv (fun t ↦ p t * deriv (fun r ↦ (v r + s * v (-r)) / 2) t) x +
        q x * ((v x + s * v (-x)) / 2) = 0 := fun s x ↦ by
    have hv_neg_c2 : ContDiff ℝ 2 (fun r ↦ v (-r)) := hv.comp contDiff_neg
    have hpv_neg : ContDiff ℝ 1 (fun t ↦ p t * deriv (fun r ↦ v (-r)) t) :=
      hp.mul (cd_step hv_neg_c2)
    have hfun : (fun t ↦ p t * deriv (fun r ↦ (v r + s * v (-r)) / 2) t) =
        fun t ↦ ((p t * deriv v t) + s * (p t * deriv (fun r ↦ v (-r)) t)) / 2 :=
      funext fun t ↦ by
        have hd : HasDerivAt (fun r ↦ (v r + s * v (-r)) / 2)
            ((deriv v t + s * deriv (fun r ↦ v (-r)) t) / 2) t :=
          ((hv.differentiable (by norm_num) t).hasDerivAt.add
            ((hv_neg_c2.differentiable (by norm_num) t).hasDerivAt.const_mul s)).div_const 2
        rw [hd.deriv]; ring
    rw [hfun]
    have hd : HasDerivAt (fun t ↦ ((p t * deriv v t) + s * (p t * deriv (fun r ↦ v (-r)) t)) / 2)
        ((deriv (fun t ↦ p t * deriv v t) x +
          s * deriv (fun t ↦ p t * deriv (fun r ↦ v (-r)) t) x) / 2) x :=
      ((hpv.differentiable one_ne_zero x).hasDerivAt.add
        ((hpv_neg.differentiable one_ne_zero x).hasDerivAt.const_mul s)).div_const 2
    rw [hd.deriv]; linear_combination (hv_eq x + s * hv_neg_eq x) / 2
  have hev_fn : evenPart v = fun r ↦ (v r + 1 * v (-r)) / 2 :=
    funext fun r ↦ by simp [evenPart_def]
  have hodd_fn : oddPart v = fun r ↦ (v r + (-1) * v (-r)) / 2 :=
    funext fun r ↦ by simp [oddPart_def, sub_eq_add_neg]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hev_fn]; exact hcomb 1 x
  · rw [hodd_fn]; exact hcomb (-1) x

private lemma h1PerNormSq_eq_evenPart_add_oddPart {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    h1PerNormSq w = h1PerNormSq (evenPart w) + h1PerNormSq (oddPart w) := by
  have hsplit : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      h1PerNormSq f = (∫ u in (-Real.pi)..Real.pi, f u ^ 2) +
        ∫ u in (-Real.pi)..Real.pi, deriv f u ^ 2 := fun f hf ↦
    intervalIntegral.integral_add ((hf.continuous.pow 2).intervalIntegrable _ _)
      (((cd_step hf).continuous.pow 2).intervalIntegrable _ _)
  rw [hsplit w hw, hsplit (evenPart w) (evenPart_contDiff hw),
    hsplit (oddPart w) (oddPart_contDiff hw), l2NormSq_eq_evenPart_add_oddPart hw.continuous,
    l2NormSq_eq_evenPart_add_oddPart (cd_step hw).continuous]
  have hde : deriv (evenPart w) = oddPart (deriv w) :=
    funext fun x ↦ deriv_evenPart (hw.differentiable one_ne_zero) x
  have hdo : deriv (oddPart w) = evenPart (deriv w) :=
    funext fun x ↦ deriv_oddPart (hw.differentiable one_ne_zero) x
  rw [hde, hdo]; ring

/-- Strict positivity of the $L^2([-\pi, \pi])$ norm squared for a continuous function nonzero at
a point. -/
theorem l2InnerPer_self_pos_of_ne_zero {f : ℝ → ℝ} (hcont : Continuous f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-Real.pi) Real.pi) (hne : f x₀ ≠ 0) :
    0 < l2InnerPer f f :=
  intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (hcont.mul hcont).continuousOn (fun _ _ ↦ mul_self_nonneg _)
    ⟨x₀, hx₀, mul_self_pos.mpr hne⟩

/-- **Lemma 5** (`lem-stab-1`, lines 650–703): along the smooth single-lobe wave family
$\eta = \mathrm{smoothWave}\,c$ for $c \in (1, c_*)$, the linearized Sturm–Liouville operator
$\mathcal{L}$ admits two simple negative eigenvalues $\mu_0 < \mu_1 < 0$ with orthogonal even
$2\pi$-periodic $C^2$ eigenfunctions $e_0, e_1$, a simple zero eigenvalue with
$\ker \mathcal{L} = \mathrm{span}(\eta')$, and a uniform coercive spectral gap on
$\{e_0, e_1, \eta'\}^\perp$. -/
theorem lemma_5_spectral_inertia {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    ∃ (μ₀ μ₁ : ℝ) (e₀ e₁ : ℝ → ℝ),
      μ₀ < μ₁ ∧ μ₁ < 0 ∧
      e₀ 0 = 1 ∧ e₁ 0 = 1 ∧
      0 < l2InnerPer e₀ e₀ ∧ 0 < l2InnerPer e₁ e₁ ∧
      Function.Periodic e₀ (2 * Real.pi) ∧ (∀ u, e₀ (-u) = e₀ u) ∧ ContDiff ℝ 2 e₀ ∧
      (∀ u, linOp c η e₀ u = μ₀ * e₀ u) ∧
      Function.Periodic e₁ (2 * Real.pi) ∧ (∀ u, e₁ (-u) = e₁ u) ∧ ContDiff ℝ 2 e₁ ∧
      (∀ u, linOp c η e₁ u = μ₁ * e₁ u) ∧
      l2InnerPer e₀ e₁ = 0 ∧
      (∀ v : ℝ → ℝ, Function.Periodic v (2 * Real.pi) → ContDiff ℝ 2 v →
        (∀ u, linOp c η v u = 0) → ∃ c₀ : ℝ, ∀ u, v u = c₀ * deriv η u) ∧
      ∃ α > 0, ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → ContDiff ℝ 1 w →
        l2InnerPer w e₀ = 0 → l2InnerPer w e₁ = 0 → l2InnerPer w (deriv η) = 0 →
        α * h1PerNormSq w ≤ slQuadForm (slCoeffP c η) (slCoeffQ η) w := by
  dsimp only
  set η := smoothWave c; set p := slCoeffP c η; set q := slCoeffQ η
  obtain ⟨hper, _, hsm, hp_per, hp_even, hp_sm, ⟨p_min, hp_min, hp_low⟩, _,
    hq_per, hq_even, hq_sm, ⟨q_max, _, hq_bound⟩⟩ := smoothWave_sl_coeff_props hc
  obtain ⟨hd1_per, hd1_odd, hd1_sm, hd1_neg, _, _⟩ := deriv_smoothWave_props hc
  obtain ⟨ψ₀, z₁, _, hψ_c2, hψ_linop, _, hψ0_pos, hdψ0, _, hψpi_neg, _, hdψpi_pos,
    hz₁_mem, hz₁_zero, hz₁_uniq⟩ := exists_even_zero_mode hc
  have hψ_sl : ∀ x, -deriv (fun t ↦ p t * deriv ψ₀ t) x + q x * ψ₀ x = 0 := fun x ↦ by
    rw [← linOp_eq_slOp]; exact hψ_linop x
  have hd1_sl : ∀ x, -deriv (fun t ↦ p t * deriv (deriv η) t) x + q x * deriv η x = 0 :=
    fun x ↦ by rw [← linOp_eq_slOp]; exact linOp_deriv_smoothWave_eq_zero hc x
  obtain ⟨μ₀, μ₁, e₀, e₁, hμ₀_lt, hμ₁_lt, he₀0, he₁0,
    he₀_per, he₀_even, he₀_c2, he₀_eig, he₁_per, he₁_even, he₁_c2, he₁_eig,
    he_orth, α_ev, hα_ev_pos, hgap_ev⟩ :=
    even_sector_two_negative_eigenvalues_and_gap hp_per hq_per hp_even hq_even
      (hp_sm.of_le (by norm_num)) hq_sm.continuous hp_min hp_low hq_bound
      hψ_c2 hψ_sl hψ0_pos hdψ0 hz₁_mem hz₁_zero hz₁_uniq hψpi_neg hdψpi_pos
  obtain ⟨_, hpicone_odd⟩ := picone_odd_sector hp_per hp_even hq_even
    (hp_sm.of_le (by norm_num)) hq_sm.continuous hp_min hp_low
    hd1_per hd1_odd (hd1_sm.of_le (by norm_num)) hd1_sl hd1_neg
  obtain ⟨α_od, hα_od_pos, hgap_od⟩ := odd_sector_spectral_gap hp_per hp_even hq_even
    (hp_sm.of_le (by norm_num)) hq_sm.continuous hp_min hp_low hq_bound
    hd1_per hd1_odd (hd1_sm.of_le (by norm_num)) hd1_sl hd1_neg
  have h0_mem : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  refine ⟨μ₀, μ₁, e₀, e₁, hμ₀_lt, hμ₁_lt, he₀0, he₁0,
    l2InnerPer_self_pos_of_ne_zero he₀_c2.continuous h0_mem (by rw [he₀0]; exact one_ne_zero),
    l2InnerPer_self_pos_of_ne_zero he₁_c2.continuous h0_mem (by rw [he₁0]; exact one_ne_zero),
    he₀_per, he₀_even, he₀_c2, fun u ↦ by rw [linOp_eq_slOp]; exact he₀_eig u,
    he₁_per, he₁_even, he₁_c2, fun u ↦ by rw [linOp_eq_slOp]; exact he₁_eig u,
    he_orth, fun v hv_per hv_c2 hv_ker ↦ ?_,
    min α_ev α_od, lt_min hα_ev_pos hα_od_pos, fun w hw_per hw_c1 ho0 ho1 hod ↦ ?_⟩
  · have hv_sl : ∀ x, -deriv (fun t ↦ p t * deriv v t) x + q x * v x = 0 := fun x ↦ by
      rw [← linOp_eq_slOp]; exact hv_ker x
    obtain ⟨hev_sl, hod_sl⟩ := sl_evenPart_oddPart_eq_zero hp_even hq_even
      (hp_sm.of_le (by norm_num)) hv_c2 hv_sl
    have hev_zero := even_sector_zero_not_eigenvalue (hp_sm.of_le (by norm_num)) hq_sm.continuous
      hp_min hp_low hψ_c2 hψ_sl hdψ0 hdψpi_pos
      (evenPart v) (evenPart_periodic hv_per) (evenPart_neg v) (evenPart_contDiff hv_c2) hev_sl
    have hod_quad0 : slQuadForm p q (oddPart v) = 0 := by
      rw [slQuadForm_def, slBilinearForm_eq_integral_op hp_per (oddPart_periodic hv_per)
        (oddPart_periodic hv_per) (hp_sm.of_le (by norm_num)) hq_sm.continuous
        (oddPart_contDiff hv_c2) ((oddPart_contDiff hv_c2).of_le (by norm_num))]
      simp_rw [hod_sl]; simp
    obtain ⟨c₀, hc₀⟩ := (hpicone_odd (oddPart v) (oddPart_periodic hv_per)
      (oddPart_neg v) ((oddPart_contDiff hv_c2).of_le (by norm_num))).2.2.mp hod_quad0
    refine ⟨c₀, fun u ↦ ?_⟩
    rw [← evenPart_add_oddPart v u, hev_zero u, zero_add, hc₀ u]
  · set hw_ev := evenPart w; set hw_od := oddPart w
    have h_orth_ev : ∀ e : ℝ → ℝ, Continuous e → (∀ x, e (-x) = e x) → l2InnerPer w e = 0 →
        ∫ x in (-Real.pi)..Real.pi, hw_ev x * e x = 0 := fun e he_cont he_ev hwe ↦ by
      have hodd_int : ∫ x in (-Real.pi)..Real.pi, hw_od x * e x = 0 :=
        integral_neg_pi_pi_eq_zero_of_odd fun x ↦ by
          dsimp [hw_od]; rw [oddPart_neg, he_ev x]; ring
      have hsum : ∫ x in (-Real.pi)..Real.pi, w x * e x =
          (∫ x in (-Real.pi)..Real.pi, hw_ev x * e x) +
            ∫ x in (-Real.pi)..Real.pi, hw_od x * e x := by
        rw [← intervalIntegral.integral_add
          (show IntervalIntegrable (fun x ↦ hw_ev x * e x) volume (-Real.pi) Real.pi from
            ((evenPart_contDiff hw_c1).continuous.mul he_cont).intervalIntegrable _ _)
          (show IntervalIntegrable (fun x ↦ hw_od x * e x) volume (-Real.pi) Real.pi from
            ((oddPart_contDiff hw_c1).continuous.mul he_cont).intervalIntegrable _ _)]
        refine integral_congr fun x _ ↦ ?_
        dsimp [hw_ev, hw_od]; rw [← evenPart_add_oddPart w x]; ring
      rw [l2InnerPer_def] at hwe; linarith
    have h_orth_od : ∫ x in (-Real.pi)..Real.pi, hw_od x * deriv η x = 0 := by
      have hodd_int : ∫ x in (-Real.pi)..Real.pi, hw_ev x * deriv η x = 0 :=
        integral_neg_pi_pi_eq_zero_of_odd fun x ↦ by
          dsimp [hw_ev]; rw [evenPart_neg, hd1_odd x]; ring
      have hsum : ∫ x in (-Real.pi)..Real.pi, w x * deriv η x =
          (∫ x in (-Real.pi)..Real.pi, hw_ev x * deriv η x) +
            ∫ x in (-Real.pi)..Real.pi, hw_od x * deriv η x := by
        rw [← intervalIntegral.integral_add
          (show IntervalIntegrable (fun x ↦ hw_ev x * deriv η x) volume (-Real.pi) Real.pi from
            ((evenPart_contDiff hw_c1).continuous.mul hd1_sm.continuous).intervalIntegrable _ _)
          (show IntervalIntegrable (fun x ↦ hw_od x * deriv η x) volume (-Real.pi) Real.pi from
            ((oddPart_contDiff hw_c1).continuous.mul hd1_sm.continuous).intervalIntegrable _ _)]
        refine integral_congr fun x _ ↦ ?_
        dsimp [hw_ev, hw_od]; rw [← evenPart_add_oddPart w x]; ring
      rw [l2InnerPer_def] at hod; linarith
    have hev_b := hgap_ev hw_ev (evenPart_periodic hw_per) (evenPart_neg w)
      (evenPart_contDiff hw_c1) (h_orth_ev e₀ he₀_c2.continuous he₀_even ho0)
      (h_orth_ev e₁ he₁_c2.continuous he₁_even ho1)
    have hod_b := hgap_od hw_od (oddPart_periodic hw_per) (oddPart_neg w)
      (oddPart_contDiff hw_c1) h_orth_od
    have hα_nn : 0 ≤ min α_ev α_od := (lt_min hα_ev_pos hα_od_pos).le
    have h1_nn : 0 ≤ h1PerNormSq hw_ev := intervalIntegral.integral_nonneg
      (by linarith [Real.pi_pos]) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2_nn : 0 ≤ h1PerNormSq hw_od := intervalIntegral.integral_nonneg
      (by linarith [Real.pi_pos]) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [slQuadForm_eq_evenPart_add_oddPart hp_even hq_even hp_sm.continuous hq_sm.continuous hw_c1,
      h1PerNormSq_eq_evenPart_add_oddPart hw_c1, mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) h1_nn).trans hev_b)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) h2_nn).trans hod_b)

end Papers.arxiv_2406_06722
