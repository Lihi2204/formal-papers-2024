module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.CylinderFunction.Hankel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.RandomMatrixUniversality.AiryContourDecay
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Differential Equations, Separation of Variables, and Bessel Asymptotics (`2407.00096v1`)

Formalization of `src/appx4_differential_eqn.tex` (lines 1--11, 40--99): repaired Klein--Gordon
and modified Helmholtz PDEs, polar separation of variables, $K_n(y)$ asymptotics
(`besselK_large_asymptotic`, `besselK_one_small_asymptotic`), negative-real Hankel continuation
(`hankelH1_one_neg_ofReal`), and verified source discrepancies (`erratum_appx4_*`). See
`Papers/arxiv_2407_00096/DistributionalLaplacian.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology Real

/-! ### Calculus Infrastructure for Second-Order Linear PDEs -/

private lemma hasDerivAt_deriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  obtain ⟨W, hW, hfW⟩ := hf.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hxV⟩
  have hev : deriv f =ᶠ[𝓝 x] fun s ↦ fderiv ℝ f s 1 := by
    filter_upwards [hVo.mem_nhds hxV] with s hs
    exact (((hfW.mono hVW s hs).contDiffAt (hVo.mem_nhds hs)).differentiableAt
      (by simp)).hasFDerivAt.hasDerivAt.deriv
  exact (((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq hev |>.differentiableAt
      (by simp)).hasDerivAt

private lemma deriv_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {q : ℝ} (hf : ContDiffAt ℝ 2 f (g q)) (hg : ContDiffAt ℝ 2 g q) :
    deriv (deriv (fun s ↦ f (g s))) q =
      (deriv g q) ^ 2 • deriv (deriv f) (g q) + deriv (deriv g) q • deriv f (g q) := by
  obtain ⟨Wf, hWf, hfW⟩ := hf.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hWf with ⟨Vf, hVfW, hVfO, hqVf⟩
  obtain ⟨Wg, hWg, hgW⟩ := hg.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hWg with ⟨Vg, hVgW, hVgO, hqVg⟩
  have hev : deriv (fun s ↦ f (g s)) =ᶠ[𝓝 q] fun s ↦ deriv g s • deriv f (g s) := by
    filter_upwards [hVgO.mem_nhds hqVg, hg.continuousAt.eventually_mem (hVfO.mem_nhds hqVf)]
      with s hsg hsf
    exact ((((hfW.mono hVfW _ hsf).contDiffAt (hVfO.mem_nhds hsf)).differentiableAt
      (by simp)).hasDerivAt.scomp s (((hgW.mono hVgW _ hsg).contDiffAt
      (hVgO.mem_nhds hsg)).differentiableAt (by simp)).hasDerivAt).deriv
  have hfd : HasDerivAt (fun s ↦ deriv f (g s)) (deriv g q • deriv (deriv f) (g q)) q :=
    (hasDerivAt_deriv_of_contDiffAt hf).scomp q (hg.differentiableAt (by simp)).hasDerivAt
  rw [hev.deriv_eq, show (fun s ↦ deriv g s • deriv f (g s)) =
      (fun s ↦ deriv g s) • fun s ↦ deriv f (g s) from rfl,
    ((hasDerivAt_deriv_of_contDiffAt hg).smul hfd).deriv, smul_smul, ← sq]

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t :=
  (((hasDerivAt_id (t : ℂ)).const_mul c).cexp.comp_ofReal).congr_deriv (by simp; ring)

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hfc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) x := fun h ↦
      hf ((Complex.reCLM.differentiableAt.comp x h).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hfc,
      Complex.ofReal_zero]

private lemma deriv_deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (f s : ℂ))) x = ((deriv (deriv f) x : ℝ) : ℂ) := by
  rw [show deriv (fun s : ℝ ↦ (f s : ℂ)) = fun s : ℝ ↦ ((deriv f s : ℝ) : ℂ) from
    funext (deriv_ofReal_comp f), deriv_ofReal_comp]

private lemma deriv_deriv_quad_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} {a Q₀ s₀ : ℝ} (hh : ContDiffAt ℝ 2 h (a * s₀ ^ 2 + Q₀)) :
    deriv (deriv (fun s ↦ h (a * s ^ 2 + Q₀))) s₀ =
      (2 * a) • deriv h (a * s₀ ^ 2 + Q₀) +
        (2 * a * s₀) ^ 2 • deriv (deriv h) (a * s₀ ^ 2 + Q₀) := by
  let g : ℝ → ℝ := fun s ↦ a * s ^ 2 + Q₀
  have hd1 : ∀ s, deriv g s = 2 * a * s := fun s ↦
    ((((hasDerivAt_pow 2 s).const_mul a).add_const Q₀).congr_deriv (by simp; ring)).deriv
  have hd2 : deriv (deriv g) s₀ = 2 * a := by
    rw [show deriv g = fun s ↦ 2 * a * s from funext hd1]
    exact (((hasDerivAt_id s₀).const_mul (2 * a)).congr_deriv (by ring)).deriv
  have hc := deriv_deriv_comp (f := h) (g := g) hh
    ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffAt
  rw [hd1 s₀, hd2, add_comm] at hc; exact hc

private lemma deriv_deriv_mul_quad_comp {h : ℝ → ℂ} {a Q₀ s₀ : ℝ}
    (hh : ContDiffAt ℝ 2 h (a * s₀ ^ 2 + Q₀)) :
    deriv (deriv (fun s : ℝ ↦ (s : ℂ) * h (a * s ^ 2 + Q₀))) s₀ =
      (6 * a * s₀) • deriv h (a * s₀ ^ 2 + Q₀) +
        (4 * a ^ 2 * s₀ ^ 3) • deriv (deriv h) (a * s₀ ^ 2 + Q₀) := by
  let g : ℝ → ℂ := fun s ↦ h (a * s ^ 2 + Q₀)
  have hgcd : ContDiffAt ℝ 2 g s₀ :=
    hh.comp s₀ ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffAt
  obtain ⟨W, hW, hgW⟩ := hgcd.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hsV⟩
  have hev : deriv (fun s : ℝ ↦ (s : ℂ) * g s) =ᶠ[𝓝 s₀] fun s ↦ g s + (s : ℂ) * deriv g s := by
    filter_upwards [hVo.mem_nhds hsV] with s hs
    have dg := (((hgW.mono hVW _ hs).contDiffAt (hVo.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
    exact ((((hasDerivAt_id (s : ℂ)).comp_ofReal).mul dg).congr_deriv (by simp)).deriv
  have hdd : HasDerivAt (fun s : ℝ ↦ g s + (s : ℂ) * deriv g s)
      (deriv g s₀ + (1 * deriv g s₀ + (s₀ : ℂ) * deriv (deriv g) s₀)) s₀ :=
    (hgcd.differentiableAt (by simp)).hasDerivAt.add
      (((hasDerivAt_id (s₀ : ℂ)).comp_ofReal).mul (hasDerivAt_deriv_of_contDiffAt hgcd))
  have hd1 : deriv g s₀ = (2 * a * s₀) • deriv h (a * s₀ ^ 2 + Q₀) :=
    ((hh.differentiableAt (by simp)).hasDerivAt.scomp s₀
      ((((hasDerivAt_pow 2 s₀).const_mul a).add_const Q₀).congr_deriv (by simp; ring))).deriv
  rw [hev.deriv_eq, hdd.deriv, hd1, deriv_deriv_quad_comp (a := a) (Q₀ := Q₀) (s₀ := s₀) hh]
  simp only [Complex.real_smul]; push_cast; ring

private lemma radial_div_ode_bridge {ψ : ℝ → ℂ} {m α q : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hψ : ContDiffAt ℝ 2 ψ (m * Real.sqrt q))
    (hode : (m * Real.sqrt q) ^ 2 • deriv (deriv ψ) (m * Real.sqrt q) +
      (m * Real.sqrt q) • deriv ψ (m * Real.sqrt q) - ψ (m * Real.sqrt q) =
      (α * (m * Real.sqrt q) ^ 2) • ψ (m * Real.sqrt q)) :
    let h : ℝ → ℂ := fun s ↦ ψ (m * Real.sqrt s) / ((m * Real.sqrt s : ℝ) : ℂ)
    ContDiffAt ℝ 2 h q ∧
      4 * (q • deriv (deriv h) q + (2 : ℝ) • deriv h q) = (α * m ^ 2) • h q := by
  intro h; have hw0 : m * Real.sqrt q ≠ 0 := (mul_pos hm (Real.sqrt_pos.mpr hq)).ne'
  let k : ℝ → ℂ := fun w ↦ ψ w / (w : ℂ)
  have hk_cd : ContDiffAt ℝ 2 k (m * Real.sqrt q) := by
    convert hψ.mul (Complex.ofRealCLM.contDiff.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hw0))
    exact div_eq_mul_inv _ _
  have hρ_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ m * Real.sqrt s) q :=
    contDiffAt_const.mul (Real.contDiffAt_sqrt hq.ne')
  have hkd1 : ∀ {w : ℝ}, w ≠ 0 → ContDiffAt ℝ 2 ψ w →
      deriv k w = ((w : ℂ) * deriv ψ w - ψ w) / (w : ℂ) ^ 2 := fun {w} hw hψw ↦ by
    have hde : deriv k w = (deriv ψ w * (w : ℂ) - ψ w * 1) / (w : ℂ) ^ 2 :=
      ((hψw.differentiableAt (by simp)).hasDerivAt.div
        ((hasDerivAt_id (w : ℂ)).comp_ofReal) (Complex.ofReal_ne_zero.mpr hw)).deriv
    rw [hde]; ring
  have hkd2 : deriv (deriv k) (m * Real.sqrt q) =
      ((m * Real.sqrt q : ℂ) ^ 2 * deriv (deriv ψ) (m * Real.sqrt q) -
        2 * (m * Real.sqrt q : ℂ) * deriv ψ (m * Real.sqrt q) + 2 * ψ (m * Real.sqrt q)) /
        (m * Real.sqrt q : ℂ) ^ 3 := by
    obtain ⟨U, hU, hψU⟩ := hψ.contDiffOn (m := 2) (by simp) (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hwV⟩
    have hev : deriv k =ᶠ[𝓝 (m * Real.sqrt q)]
        fun w : ℝ ↦ ((w : ℂ) * deriv ψ w - ψ w) / (w : ℂ) ^ 2 := by
      filter_upwards [hVo.mem_nhds hwV, continuousAt_id.eventually_ne hw0] with w hw hwn
      exact hkd1 hwn ((hψU.mono hVU w hw).contDiffAt (hVo.mem_nhds hw))
    have hd_num : HasDerivAt (fun w : ℝ ↦ (w : ℂ) * deriv ψ w - ψ w)
        ((m * Real.sqrt q : ℂ) * deriv (deriv ψ) (m * Real.sqrt q)) (m * Real.sqrt q) :=
      ((((hasDerivAt_id ((m * Real.sqrt q : ℝ) : ℂ)).comp_ofReal).mul
        (hasDerivAt_deriv_of_contDiffAt hψ)).sub
        (hψ.differentiableAt (by simp)).hasDerivAt).congr_deriv (by simp)
    have hd_den : HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ 2)
        (2 * (m * Real.sqrt q : ℂ)) (m * Real.sqrt q) :=
      (((hasDerivAt_id ((m * Real.sqrt q : ℝ) : ℂ)).pow 2).comp_ofReal).congr_deriv (by simp)
    have hwC : ((m * Real.sqrt q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
    have hde : deriv ((fun w : ℝ ↦ (w : ℂ) * deriv ψ w - ψ w) / fun w : ℝ ↦ (w : ℂ) ^ 2)
        (m * Real.sqrt q) = _ := (hd_num.div hd_den (pow_ne_zero 2 hwC)).deriv
    rw [hev.deriv_eq, show (fun w : ℝ ↦ ((w : ℂ) * deriv ψ w - ψ w) / (w : ℂ) ^ 2) =
        (fun w : ℝ ↦ (w : ℂ) * deriv ψ w - ψ w) / fun w : ℝ ↦ (w : ℂ) ^ 2 from rfl, hde]
    push_cast; field_simp [hwC]; ring
  have hρ_d : ∀ s, 0 < s → HasDerivAt (fun u : ℝ ↦ m * Real.sqrt u) (m / (2 * Real.sqrt s)) s :=
    fun s hs ↦ ((Real.hasDerivAt_sqrt hs.ne').const_mul m).congr_deriv (by ring)
  have hρ_d2 : deriv (deriv (fun u : ℝ ↦ m * Real.sqrt u)) q = -(m / (4 * q * Real.sqrt q)) := by
    have hev : deriv (fun u : ℝ ↦ m * Real.sqrt u) =ᶠ[𝓝 q] fun u ↦ m / (2 * Real.sqrt u) := by
      filter_upwards [Ioi_mem_nhds hq] with s hs; exact (hρ_d s hs).deriv
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (1 / Real.sqrt q) q :=
      ((Real.hasDerivAt_sqrt hq.ne').const_mul 2).congr_deriv (by ring)
    have hdiv : HasDerivAt (fun s : ℝ ↦ m / (2 * Real.sqrt s))
        ((0 * (2 * Real.sqrt q) - m * (1 / Real.sqrt q)) / (2 * Real.sqrt q) ^ 2) q :=
      (hasDerivAt_const q m).div hden (by positivity)
    rw [hev.deriv_eq, hdiv.deriv]
    have hrq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hrq0, hq.ne']; rw [Real.sq_sqrt hq.le]; ring
  have hhd1 : deriv h q = (m / (2 * Real.sqrt q)) • deriv k (m * Real.sqrt q) := by
    rw [show h = k ∘ fun u ↦ m * Real.sqrt u from rfl,
      ((hk_cd.differentiableAt (by simp)).hasDerivAt.scomp q (hρ_d q hq)).deriv]
  have hhd2 := deriv_deriv_comp (f := k) (g := fun s ↦ m * Real.sqrt s) hk_cd hρ_cd
  rw [(hρ_d q hq).deriv, hρ_d2] at hhd2
  refine ⟨by change ContDiffAt ℝ 2 (k ∘ fun s ↦ m * Real.sqrt s) q; exact hk_cd.comp q hρ_cd, ?_⟩
  rw [hhd1, hhd2, hkd1 hw0 hψ, hkd2]; simp only [Complex.real_smul, h] at hode ⊢
  have hsqC : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  have hrq0 : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  push_cast at hode ⊢; field_simp [hrq0, hm0, hq0]
  rw [show (Real.sqrt q : ℂ) ^ 4 = ((Real.sqrt q : ℂ) ^ 2) ^ 2 by ring]
  simp only [mul_pow, hsqC] at hode ⊢
  linear_combination 4 * (q : ℂ) * hode +
    4 * (q : ℂ) * (m : ℂ) ^ 2 * deriv (deriv ψ) (m * Real.sqrt q) * hsqC

private lemma complex_exp_shift_pde {u G : ℝ → ℝ → ℂ} {a b c κ : ℂ} {x t : ℝ}
    (hu_cd : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (hGeq : ∀ x' t', G x' t' = Complex.exp (κ * (t' : ℂ)) * u x' t')
    (hu_pde : a * deriv (deriv (fun s ↦ u s t)) x + b * deriv (deriv (fun s ↦ u x s)) t +
      c * u x t = 0) :
    a * deriv (deriv (fun s ↦ G s t)) x + b * deriv (deriv (fun s ↦ G x s)) t -
      2 * b * κ * deriv (fun s ↦ G x s) t + (b * κ ^ 2 + c) * G x t = 0 := by
  obtain ⟨W, hW, huW⟩ := hu_cd.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, htV⟩
  have hGx : deriv (deriv (fun s ↦ G s t)) x =
      Complex.exp (κ * (t : ℂ)) * deriv (deriv (fun s ↦ u s t)) x := by
    rw [show (fun s ↦ G s t) = fun s ↦ Complex.exp (κ * (t : ℂ)) * u s t from
        funext fun s ↦ hGeq s t,
      show deriv (fun s ↦ Complex.exp (κ * (t : ℂ)) * u s t) =
        fun s ↦ Complex.exp (κ * (t : ℂ)) * deriv (fun w ↦ u w t) s from
        funext fun s ↦ deriv_const_mul_field _, deriv_const_mul_field]
  have hev1 : deriv (fun s ↦ G x s) =ᶠ[𝓝 t]
      fun s ↦ Complex.exp (κ * (s : ℂ)) * (κ * u x s + deriv (fun w ↦ u x w) s) := by
    filter_upwards [hVo.mem_nhds htV] with r hr
    have hdu := (((huW.mono hVW r hr).contDiffAt (hVo.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt
    have hprod : HasDerivAt (fun w : ℝ ↦ Complex.exp (κ * (w : ℂ)) * u x w)
        (Complex.exp (κ * (r : ℂ)) * (κ * u x r + deriv (fun w ↦ u x w) r)) r :=
      ((hasDerivAt_cexp_mul κ r).mul hdu).congr_deriv (by ring)
    rw [show (fun w : ℝ ↦ Complex.exp (κ * (w : ℂ)) * u x w) = fun w ↦ G x w from
      funext fun w ↦ (hGeq x w).symm] at hprod; exact hprod.deriv
  have hlin : HasDerivAt (fun s ↦ κ * u x s + deriv (fun w ↦ u x w) s)
      (κ * deriv (fun w ↦ u x w) t + deriv (deriv (fun w ↦ u x w)) t) t :=
    ((hu_cd.differentiableAt (by simp)).hasDerivAt.const_mul κ).add
      (hasDerivAt_deriv_of_contDiffAt hu_cd)
  have hprod : HasDerivAt (fun s : ℝ ↦ Complex.exp (κ * (s : ℂ)) *
        (κ * u x s + deriv (fun w ↦ u x w) s))
      (Complex.exp (κ * (t : ℂ)) * (κ ^ 2 * u x t + 2 * κ * deriv (fun w ↦ u x w) t +
        deriv (deriv (fun w ↦ u x w)) t)) t :=
    ((hasDerivAt_cexp_mul κ t).mul hlin).congr_deriv (by ring)
  rw [hGx, hev1.deriv_eq, hprod.deriv, hev1.eq_of_nhds, hGeq x t]
  linear_combination Complex.exp (κ * (t : ℂ)) * hu_pde

private lemma radial_t_exp_pde {ψ : ℝ → ℂ} {U : Set (ℝ × ℝ)} {m α β σ x t : ℝ} {κ c : ℂ}
    {G : ℝ → ℝ → ℂ} (hU : IsOpen U) (h₀ : (x, t) ∈ U) (hm : 0 < m)
    (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1) (hQ : ∀ p ∈ U, 0 < α * p.1 ^ 2 + β * p.2 ^ 2)
    (hκ : (β : ℂ) * κ ^ 2 = (α : ℂ) * (m : ℂ) ^ 2)
    (hψ : ∀ w > 0, ContDiffAt ℝ 2 ψ w ∧
      w ^ 2 • deriv (deriv ψ) w + w • deriv ψ w - ψ w = (α * w ^ 2) • ψ w)
    (hGeq_rep : ∀ p ∈ U, G p.1 p.2 = Complex.exp (κ * (p.2 : ℂ)) * (c * (p.2 : ℂ) *
      ψ (m * Real.sqrt (α * p.1 ^ 2 + β * p.2 ^ 2)) /
      ((m * Real.sqrt (α * p.1 ^ 2 + β * p.2 ^ 2) : ℝ) : ℂ))) :
    let u : ℝ → ℝ → ℂ := fun x' t' ↦ Complex.exp (-κ * (t' : ℂ)) * G x' t'
    ((σ * α : ℂ) * deriv (deriv (fun s ↦ u s t)) x +
        (σ * β : ℂ) * deriv (deriv (fun s ↦ u x s)) t -
        (σ * α : ℂ) * (m : ℂ) ^ 2 * u x t = 0) ∧
      ((σ * α : ℂ) * deriv (deriv (fun s ↦ G s t)) x +
        (σ * β : ℂ) * deriv (deriv (fun s ↦ G x s)) t -
        2 * (σ * β : ℂ) * κ * deriv (fun s ↦ G x s) t = 0) := by
  intro u; let h : ℝ → ℂ := fun q ↦ ψ (m * Real.sqrt q) / ((m * Real.sqrt q : ℝ) : ℂ)
  have hQ0 := hQ (x, t) h₀
  obtain ⟨hh_cd, hode⟩ := radial_div_ode_bridge hm hQ0
    (hψ _ (mul_pos hm (Real.sqrt_pos.mpr hQ0))).1 (hψ _ (mul_pos hm (Real.sqrt_pos.mpr hQ0))).2
  have hueq : ∀ p ∈ U, u p.1 p.2 = c * (p.2 : ℂ) * h (α * p.1 ^ 2 + β * p.2 ^ 2) :=
    fun p hp ↦ by
      simp only [u, h, hGeq_rep p hp, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
        Complex.exp_zero, one_mul]; ring
  have hev_x : (fun s ↦ u s t) =ᶠ[𝓝 x] fun s ↦ (c * (t : ℂ)) * h (α * s ^ 2 + β * t ^ 2) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually_mem
      (hU.mem_nhds h₀)] with s hs; rw [hueq (s, t) hs]
  have hev_t : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ c * ((s : ℂ) * h (β * s ^ 2 + α * x ^ 2)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hU.mem_nhds h₀)] with s hs; rw [hueq (x, s) hs, add_comm (α * x ^ 2)]; ring
  have hdx1 : deriv (deriv (fun s ↦ u s t)) x =
      (c * (t : ℂ)) * deriv (deriv (fun s ↦ h (α * s ^ 2 + β * t ^ 2))) x := by
    have h1 : deriv (fun s ↦ u s t) =ᶠ[𝓝 x]
        fun s ↦ (c * (t : ℂ)) * deriv (fun v ↦ h (α * v ^ 2 + β * t ^ 2)) s := by
      filter_upwards [hev_x.eventuallyEq_nhds] with s hs; rw [hs.deriv_eq, deriv_const_mul_field]
    rw [h1.deriv_eq, deriv_const_mul_field]
  have hdt1 : deriv (deriv (fun s ↦ u x s)) t =
      c * deriv (deriv (fun s : ℝ ↦ (s : ℂ) * h (β * s ^ 2 + α * x ^ 2))) t := by
    have h1 : deriv (fun s ↦ u x s) =ᶠ[𝓝 t]
        fun s ↦ c * deriv (fun v : ℝ ↦ (v : ℂ) * h (β * v ^ 2 + α * x ^ 2)) s := by
      filter_upwards [hev_t.eventuallyEq_nhds] with s hs; rw [hs.deriv_eq, deriv_const_mul_field]
    rw [h1.deriv_eq, deriv_const_mul_field]
  have hh_cd' : ContDiffAt ℝ 2 h (β * t ^ 2 + α * x ^ 2) := by simpa only [add_comm] using hh_cd
  have hu_cd : ContDiffAt ℝ 2 (fun s ↦ u x s) t :=
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.mul (hh_cd'.comp t
      ((contDiff_const.mul (contDiff_id.pow 2)).add
        contDiff_const).contDiffAt))).congr_of_eventuallyEq hev_t
  have hu_pde : (σ * α : ℂ) * deriv (deriv (fun s ↦ u s t)) x +
      (σ * β : ℂ) * deriv (deriv (fun s ↦ u x s)) t -
      (σ * α : ℂ) * (m : ℂ) ^ 2 * u x t = 0 := by
    rw [hdx1, deriv_deriv_quad_comp (a := α) (Q₀ := β * t ^ 2) (s₀ := x) hh_cd,
      hdt1, deriv_deriv_mul_quad_comp (a := β) (Q₀ := α * x ^ 2) (s₀ := t) hh_cd',
      hev_x.eq_of_nhds]; dsimp only [h] at hode ⊢
    simp only [Complex.real_smul, Complex.ofReal_mul] at hode ⊢; push_cast at hode ⊢
    rw [show β * t ^ 2 + α * x ^ 2 = α * x ^ 2 + β * t ^ 2 by ring]
    have hαC : (α : ℂ) ^ 2 = 1 := by exact_mod_cast hα
    have hβC : (β : ℂ) ^ 2 = 1 := by exact_mod_cast hβ
    let k1 := deriv (fun s ↦ ψ (m * Real.sqrt s) / ((m : ℂ) * (Real.sqrt s : ℂ)))
      (α * x ^ 2 + β * t ^ 2)
    let k2 := deriv (deriv (fun s ↦ ψ (m * Real.sqrt s) / ((m : ℂ) * (Real.sqrt s : ℂ))))
      (α * x ^ 2 + β * t ^ 2)
    linear_combination (σ : ℂ) * c * (t : ℂ) * hode +
      (σ : ℂ) * c * (t : ℂ) * (2 * k1 + 4 * (α : ℂ) * (x : ℂ) ^ 2 * k2) * hαC +
      (σ : ℂ) * c * (t : ℂ) * (6 * k1 + 4 * (β : ℂ) * (t : ℂ) ^ 2 * k2) * hβC
  have hshift := complex_exp_shift_pde (u := u) (G := G) (κ := κ)
    (a := (σ * α : ℂ)) (b := (σ * β : ℂ)) (c := -((σ * α : ℂ) * (m : ℂ) ^ 2)) hu_cd
    (fun x' t' ↦ by simp [u, ← mul_assoc, ← Complex.exp_add]) (by linear_combination hu_pde)
  exact ⟨hu_pde, by linear_combination hshift - (σ : ℂ) * G x t * hκ⟩

/-! ### Repaired Modified Helmholtz and Klein--Gordon PDEs (`appx4:4, 8`) -/

/-- Wick-rotated Salpeter (Bäumer) propagator $G^{(\tau)}(x, \tau, m) = G_B(x, \tau)$. -/
def salpeterWick (m x tau : ℝ) : ℝ := baeumerPropagatorClosed m x tau

theorem salpeterWick_def :
    salpeterWick = fun m x tau : ℝ ↦ baeumerPropagatorClosed m x tau := by rfl

@[simp]
theorem salpeterWick_apply (m x tau : ℝ) :
    salpeterWick m x tau = baeumerPropagatorClosed m x tau := by rfl

private lemma sum_sq_pos_of_ne_zero {x y : ℝ} (h : (x, y) ≠ (0, 0)) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hle; push Not at hle
  exact h (Prod.ext (by nlinarith [sq_nonneg x, sq_nonneg y])
    (by nlinarith [sq_nonneg x, sq_nonneg y]))

private lemma besselK1_complex_contDiff_ode {w : ℝ} (hw : 0 < w) :
    ContDiffAt ℝ 2 (fun y : ℝ ↦ (Real.besselK 1 y : ℂ)) w ∧
      w ^ 2 • deriv (deriv (fun y : ℝ ↦ (Real.besselK 1 y : ℂ))) w +
        w • deriv (fun y : ℝ ↦ (Real.besselK 1 y : ℂ)) w - (Real.besselK 1 w : ℂ) =
        ((1 : ℝ) * w ^ 2) • (Real.besselK 1 w : ℂ) := by
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp w
    (((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds hw)).of_le (by simp)), ?_⟩
  simp_rw [deriv_ofReal_comp, deriv_deriv_ofReal_comp]
  have hK := congrArg (Complex.ofReal : ℝ → ℂ) (Real.sq_mul_deriv_deriv_besselK_sub 1 hw)
  simp only [Complex.real_smul]; push_cast at hK ⊢; linear_combination hK

private lemma hankelH2_one_contDiff_ode {w : ℝ} (hw : 0 < w) :
    ContDiffAt ℝ 2 (fun y : ℝ ↦ Complex.hankelH2 1 (y : ℂ)) w ∧
      w ^ 2 • deriv (deriv (fun y : ℝ ↦ Complex.hankelH2 1 (y : ℂ))) w +
        w • deriv (fun y : ℝ ↦ Complex.hankelH2 1 (y : ℂ)) w - Complex.hankelH2 1 (w : ℂ) =
        ((-1 : ℝ) * w ^ 2) • Complex.hankelH2 1 (w : ℂ) := by
  have hC := Complex.analyticOnNhd_hankelH2 1 (w : ℂ) (Complex.ofReal_mem_slitPlane.mpr hw)
  refine ⟨((hC.contDiffAt.restrict_scalars ℝ).of_le le_top).comp w
    Complex.ofRealCLM.contDiff.contDiffAt, ?_⟩
  have hd1 : deriv (fun y : ℝ ↦ Complex.hankelH2 1 (y : ℂ)) w =
      deriv (Complex.hankelH2 1) (w : ℂ) :=
    (hC.differentiableAt.hasDerivAt.comp_ofReal).deriv
  have hev : deriv (fun y : ℝ ↦ Complex.hankelH2 1 (y : ℂ)) =ᶠ[𝓝 w]
      fun y : ℝ ↦ deriv (Complex.hankelH2 1) (y : ℂ) :=
    Eventually.mono (isOpen_Ioi.mem_nhds hw) fun y hy ↦
      ((Complex.analyticOnNhd_hankelH2 1 (y : ℂ)
        (Complex.ofReal_mem_slitPlane.mpr hy)).differentiableAt.hasDerivAt.comp_ofReal).deriv
  have hH := Complex.sq_mul_deriv_deriv_hankelH2_add 1 (Complex.ofReal_mem_slitPlane.mpr hw)
  simp only [Complex.real_smul]
  rw [hd1, hev.deriv_eq, (hC.deriv.differentiableAt.hasDerivAt.comp_ofReal).deriv]
  push_cast; linear_combination hH

/-- Representation $e^{-m\tau} G^{(\tau)}(x, \tau, m) = -\frac{1}{\pi}\partial_\tau K_0(mr)$
for $m > 0$ and $(x, \tau) \neq (0, 0)$, where $r = \sqrt{x^2 + \tau^2}$. -/
theorem salpeterWick_exp_eq_deriv_besselK {m x tau : ℝ} (hm : 0 < m)
    (hxt : (x, tau) ≠ (0, 0)) :
    Real.exp (-m * tau) * salpeterWick m x tau =
      deriv (fun s ↦ -(1 / Real.pi) * Real.besselK 0 (m * Real.sqrt (x ^ 2 + s ^ 2))) tau := by
  have hQ := sum_sq_pos_of_ne_zero hxt
  have hr0 : Real.sqrt (x ^ 2 + tau ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hw : 0 < m * Real.sqrt (x ^ 2 + tau ^ 2) := mul_pos hm (Real.sqrt_pos.mpr hQ)
  have hK := ((Real.contDiffOn_besselK_Ioi 0).contDiffAt (isOpen_Ioi.mem_nhds hw)).differentiableAt
    (by simp)
  have harg : HasDerivAt (fun s : ℝ ↦ x ^ 2 + s ^ 2) (2 * tau) tau :=
    ((hasDerivAt_pow 2 tau).const_add (x ^ 2)).congr_deriv (by simp)
  have hρ : HasDerivAt (fun s : ℝ ↦ m * Real.sqrt (x ^ 2 + s ^ 2))
      (m * tau / Real.sqrt (x ^ 2 + tau ^ 2)) tau :=
    (((Real.hasDerivAt_sqrt hQ.ne').comp tau harg).const_mul m).congr_deriv (by field_simp [hr0])
  have hder : deriv (fun s ↦ -(1 / Real.pi) * Real.besselK 0 (m * Real.sqrt (x ^ 2 + s ^ 2))) tau =
      -(1 / Real.pi) * (deriv (Real.besselK 0) (m * Real.sqrt (x ^ 2 + tau ^ 2)) *
        (m * tau / Real.sqrt (x ^ 2 + tau ^ 2))) :=
    ((hK.hasDerivAt.comp tau hρ).const_mul (-(1 / Real.pi))).deriv
  rw [hder, Real.deriv_besselK 0 hw,
    salpeterWick_apply, baeumerPropagatorClosed_of_ne_zero hm.ne']
  norm_num; have hexp : Real.exp (-(m * tau)) * Real.exp (m * tau) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (m * tau / (Real.pi * Real.sqrt (x ^ 2 + tau ^ 2)) *
    Real.besselK 1 (m * Real.sqrt (x ^ 2 + tau ^ 2))) * hexp

private lemma salpeterWick_pdes_aux {m x tau : ℝ} (hm : 0 < m) (hxt : (x, tau) ≠ (0, 0)) :
    let v : ℝ → ℝ → ℝ := fun x' tau' ↦ Real.exp (-m * tau') * salpeterWick m x' tau'
    (deriv (deriv (fun s ↦ v s tau)) x + deriv (deriv (fun s ↦ v x s)) tau -
        m ^ 2 * v x tau = 0) ∧
      (deriv (deriv (fun s ↦ salpeterWick m s tau)) x +
        deriv (deriv (fun s ↦ salpeterWick m x s)) tau -
        2 * m * deriv (fun s ↦ salpeterWick m x s) tau = 0) := by
  intro v; let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2}
  have hres := radial_t_exp_pde (U := U) (m := m) (α := 1) (β := 1) (σ := 1) (x := x) (t := tau)
    (κ := (m : ℂ)) (c := ((m ^ 2 / Real.pi : ℝ) : ℂ))
    (G := fun x' t' ↦ (salpeterWick m x' t' : ℂ))
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
    (sum_sq_pos_of_ne_zero hxt) hm (by norm_num) (by norm_num) (fun p hp ↦ by simpa [U] using hp)
    (by simp) (fun _ hw ↦ besselK1_complex_contDiff_ode hw) (fun ⟨x', t'⟩ hp ↦ by
      simp only [one_mul, salpeterWick_apply, baeumerPropagatorClosed_of_ne_zero hm.ne']
      have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hr0 : (Real.sqrt (x' ^ 2 + t' ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
      push_cast; field_simp [hm0, hr0])
  refine ⟨Complex.ofReal_injective ?_, Complex.ofReal_injective ?_⟩
  · have h1 := hres.1
    simp only [one_mul, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zero] at h1 ⊢
    simp_rw [show (fun s : ℝ ↦ Complex.exp (-(m : ℂ) * (tau : ℂ)) * (salpeterWick m s tau : ℂ)) =
        fun s : ℝ ↦ (v s tau : ℂ) from funext fun s ↦ by simp [v, Complex.ofReal_exp],
      show (fun s : ℝ ↦ Complex.exp (-(m : ℂ) * (s : ℂ)) * (salpeterWick m x s : ℂ)) =
        fun s : ℝ ↦ (v x s : ℂ) from funext fun s ↦ by simp [v, Complex.ofReal_exp],
      deriv_deriv_ofReal_comp] at h1
    simpa [v, Complex.ofReal_exp] using h1
  · have h2 := hres.2
    simp only [one_mul, mul_one, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero] at h2 ⊢
    simp_rw [deriv_deriv_ofReal_comp, deriv_ofReal_comp] at h2; exact h2

/-- **Repaired modified Helmholtz PDE (`appx4:8`)**: for $m > 0$ and $(x, \tau) \neq (0, 0)$,
$v(x, \tau) = e^{-m\tau} G^{(\tau)}(x, \tau, m)$ satisfies
$(\partial_x^2 + \partial_\tau^2 - m^2) v = 0$. -/
theorem salpeterWick_helmholtz_repaired {m x tau : ℝ} (hm : 0 < m) (hxt : (x, tau) ≠ (0, 0)) :
    let v : ℝ → ℝ → ℝ := fun x' tau' ↦ Real.exp (-m * tau') * salpeterWick m x' tau'
    deriv (deriv (fun s ↦ v s tau)) x + deriv (deriv (fun s ↦ v x s)) tau -
      m ^ 2 * v x tau = 0 :=
  (salpeterWick_pdes_aux hm hxt).1

/-- Repaired PDE for the Wick-rotated propagator itself (`appx4:8`):
for $m > 0$ and $(x, \tau) \neq (0, 0)$,
$(\partial_x^2 + \partial_\tau^2 - 2 m \partial_\tau) G^{(\tau)} = 0$. -/
theorem salpeterWick_pde_repaired {m x tau : ℝ} (hm : 0 < m) (hxt : (x, tau) ≠ (0, 0)) :
    deriv (deriv (fun s ↦ salpeterWick m s tau)) x +
      deriv (deriv (fun s ↦ salpeterWick m x s)) tau -
      2 * m * deriv (fun s ↦ salpeterWick m x s) tau = 0 :=
  (salpeterWick_pdes_aux hm hxt).2

/-- **Refuted source claim (`appx4:8`)**: `salpeterWick` does NOT satisfy the homogeneous modified
Helmholtz PDE $(\nabla^2 - m^2) G^{(\tau)} = 0$, explicitly refuted at $m = 1, x = 1, \tau = 1/2$
(satisfying $x, \tau \neq 0$). -/
theorem erratum_appx4_helmholtz_ne :
    deriv (deriv (fun s ↦ salpeterWick 1 s (1 / 2))) 1 +
      deriv (deriv (fun s ↦ salpeterWick 1 1 s)) (1 / 2) -
      1 ^ 2 * salpeterWick 1 1 (1 / 2) ≠ 0 := by
  have hres : deriv (deriv (fun s ↦ salpeterWick 1 s (1 / 2))) 1 +
      deriv (deriv (fun s ↦ salpeterWick 1 1 s)) (1 / 2) -
      1 ^ 2 * salpeterWick 1 1 (1 / 2) =
      2 * deriv (fun s ↦ salpeterWick 1 1 s) (1 / 2) - salpeterWick 1 1 (1 / 2) := by
    linear_combination
      salpeterWick_pde_repaired (m := 1) (x := 1) (tau := 1 / 2) one_pos (by norm_num)
  let r : ℝ := Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)
  have hr2 : r ^ 2 = 5 / 4 := by
    dsimp [r]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr_gt_one : 1 < r := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hGeq : (fun s ↦ salpeterWick 1 1 s) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun s ↦ (s * Real.exp s / Real.pi) *
        ((Real.sqrt (1 + s ^ 2))⁻¹ * Real.besselK 1 (Real.sqrt (1 + s ^ 2))) :=
    Eventually.mono (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun s _ ↦ by
      dsimp only
      rw [salpeterWick_apply, baeumerPropagatorClosed_of_ne_zero one_ne_zero, one_pow, one_mul,
        one_mul]
      ring
  have hd_pref : HasDerivAt (fun s : ℝ ↦ s * Real.exp s / Real.pi)
      ((3 / 2) * Real.exp (1 / 2) / Real.pi) (1 / 2) := by
    refine (((hasDerivAt_id (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp (1 / 2))).div_const
      Real.pi).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hd_rad : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) ((1 / 2) / r) (1 / 2) := by
    refine ((Real.hasDerivAt_sqrt (by norm_num : (1 + (1 / 2 : ℝ) ^ 2) ≠ 0)).comp (1 / 2 : ℝ)
      ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_add 1)).congr_deriv ?_
    change 1 / (2 * r) * (2 * (1 / 2) ^ (2 - 1)) = (1 / 2) / r
    field_simp [hr_pos.ne']; ring
  have hdK1 : HasDerivAt (Real.besselK 1) (-Real.besselK 0 r - r⁻¹ * Real.besselK 1 r) r := by
    refine (Real.hasDerivAt_besselK 1 hr_pos).congr_deriv ?_
    have h := Real.besselK_add_one_sub_besselK_sub_one 1 hr_pos
    rw [show (1 : ℝ) - 1 = 0 by ring] at h ⊢; linear_combination -h / 2
  have hd_g : HasDerivAt (fun y : ℝ ↦ y⁻¹ * Real.besselK 1 y)
      (-r⁻¹ * Real.besselK 0 r - 2 * r⁻¹ ^ 2 * Real.besselK 1 r) r := by
    refine (((hasDerivAt_inv hr_pos.ne').mul hdK1)).congr_deriv ?_
    field_simp [hr_pos.ne']; ring
  have hd_comp := hd_g.comp (1 / 2 : ℝ) hd_rad
  have hd_prod : HasDerivAt (fun s : ℝ ↦ (s * Real.exp s / Real.pi) *
      ((Real.sqrt (1 + s ^ 2))⁻¹ * Real.besselK 1 (Real.sqrt (1 + s ^ 2))))
      (((3 / 2) * Real.exp (1 / 2) / Real.pi) * (r⁻¹ * Real.besselK 1 r) +
        ((1 / 2) * Real.exp (1 / 2) / Real.pi) *
          ((-r⁻¹ * Real.besselK 0 r - 2 * r⁻¹ ^ 2 * Real.besselK 1 r) * ((1 / 2) / r))) (1 / 2) :=
    (hd_pref.mul hd_comp).congr_deriv (by rfl)
  have hval : salpeterWick 1 1 (1 / 2) =
      ((1 / 2) * Real.exp (1 / 2) / Real.pi) * (r⁻¹ * Real.besselK 1 r) := hGeq.eq_of_nhds
  rw [hres, hGeq.deriv_eq, hd_prod.deriv, hval]
  have hK0_pos := Real.besselK_pos 0 hr_pos
  have hK_le : Real.besselK 0 r ≤ Real.besselK 1 r :=
    Real.besselK_mono_left hr_pos le_rfl zero_le_one
  have hr_inv_sq : r⁻¹ ^ 2 = 4 / 5 := by
    rw [inv_pow, hr2]; norm_num
  have hr_inv_lt : r⁻¹ < 1 := (inv_lt_one_of_one_lt₀ hr_gt_one)
  have hcomb : 0 < (5 / 2 - r⁻¹ ^ 2) * Real.besselK 1 r - (1 / 2 * r⁻¹) * Real.besselK 0 r := by
    nlinarith
  have hfac : 2 * (((3 / 2) * Real.exp (1 / 2) / Real.pi) * (r⁻¹ * Real.besselK 1 r) +
      ((1 / 2) * Real.exp (1 / 2) / Real.pi) *
        ((-r⁻¹ * Real.besselK 0 r - 2 * r⁻¹ ^ 2 * Real.besselK 1 r) * ((1 / 2) / r))) -
      ((1 / 2) * Real.exp (1 / 2) / Real.pi) * (r⁻¹ * Real.besselK 1 r) =
      (Real.exp (1 / 2) / (Real.pi * r)) *
        ((5 / 2 - r⁻¹ ^ 2) * Real.besselK 1 r - (1 / 2 * r⁻¹) * Real.besselK 0 r) := by
    field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
  rw [hfac]
  exact ne_of_gt (mul_pos (div_pos (Real.exp_pos _) (mul_pos Real.pi_pos hr_pos)) hcomb)

private lemma complex_log_neg_ofReal {r : ℝ} (hr : 0 < r) :
    Complex.log (-(r : ℂ)) = Complex.log (r : ℂ) + (Real.pi : ℂ) * I := by
  have h1 := Complex.log_ofReal_mul (x := (-1 : ℂ)) hr (by norm_num)
  have h2 := Complex.log_ofReal_mul (x := (1 : ℂ)) hr one_ne_zero
  rw [mul_neg_one] at h1; rw [mul_one, Complex.log_one, add_zero] at h2
  rw [h1, h2, Complex.log_neg_one]

/-- Analytic continuation of integer-order Hankel functions to negative real arguments ($y > 0$):
$H_k^{(1)}(-y) = -(-1)^k H_k^{(2)}(y)$. In particular, for $k = 1$, $H_1^{(1)}(-y) = H_1^{(2)}(y)$.
-/
theorem hankelH1_natCast_neg_ofReal (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Complex.hankelH1 (k : ℂ) (-(y : ℂ)) = -(-1 : ℂ) ^ k * Complex.hankelH2 (k : ℂ) (y : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hny0 : -(y : ℂ) ≠ 0 := neg_ne_zero.mpr hy0
  have hlog : Complex.log (-(y : ℂ) / 2) = Complex.log ((y : ℂ) / 2) + (Real.pi : ℂ) * I := by
    rw [show -(y : ℂ) / 2 = -(((y / 2 : ℝ) : ℂ)) by push_cast; ring,
      show (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact complex_log_neg_ofReal (half_pos hy)
  have hpow_eq : ∀ m : ℕ, (-(y : ℂ) / 2) ^ (2 * m + k) =
      (-1 : ℂ) ^ k * ((y : ℂ) / 2) ^ (2 * m + k) := fun m ↦ by
    rw [show -(y : ℂ) / 2 = (-1 : ℂ) * ((y : ℂ) / 2) by ring, mul_pow, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hs_nat := (Complex.hasSum_deriv_order_besselJ_natCast hny0 k).unique
    ((((Complex.hasSum_deriv_order_besselJ_natCast hy0 k).mul_left ((-1 : ℂ) ^ k)).add
      ((Complex.hasSum_besselJ_natCast k (y : ℂ)).mul_left
        ((-1 : ℂ) ^ k * (Real.pi : ℂ) * I))).congr_fun fun j ↦ by rw [hpow_eq j, hlog]; ring)
  have hs_neg : (-1 : ℂ) ^ k * deriv (fun κ : ℂ ↦ Complex.besselJ κ (-(y : ℂ))) (-(k : ℂ)) =
      (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * deriv (fun κ : ℂ ↦ Complex.besselJ κ (y : ℂ)) (-(k : ℂ))) +
        (-1 : ℂ) ^ k * (Real.pi : ℂ) * I * Complex.besselJ (k : ℂ) (y : ℂ) := by
    let F : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range k,
      ((k - 1 - j).factorial : ℂ) / (j.factorial : ℂ) * (z / 2) ^ (2 * (j : ℤ) - k)
    have hF : F (-(y : ℂ)) = (-1 : ℂ) ^ k * F (y : ℂ) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
      rw [show -(y : ℂ) / 2 = (-1 : ℂ) * ((y : ℂ) / 2) by ring, mul_zpow, zpow_sub₀ (by norm_num),
        zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_div, zpow_natCast]
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul, pow_mul, neg_one_sq, one_pow, inv_one]; ring
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, inv_neg_one]; ring
    have heq := (Complex.hasSum_deriv_order_besselJ_neg_natCast hny0 k).unique
      ((((Complex.hasSum_deriv_order_besselJ_neg_natCast hy0 k).mul_left ((-1 : ℂ) ^ k)).add
        ((Complex.hasSum_besselJ_natCast k (y : ℂ)).mul_left
          ((-1 : ℂ) ^ k * (Real.pi : ℂ) * I))).congr_fun fun m ↦ by rw [hpow_eq m, hlog]; ring)
    change _ + F (-(y : ℂ)) = (-1 : ℂ) ^ k * (_ + F (y : ℂ)) + _ at heq
    rw [hF] at heq; linear_combination heq
  have hY : Complex.besselY (k : ℂ) (-(y : ℂ)) = (-1 : ℂ) ^ k * Complex.besselY (k : ℂ) (y : ℂ) +
      2 * (-1 : ℂ) ^ k * I * Complex.besselJ (k : ℂ) (y : ℂ) := by
    rw [show (k : ℂ) = ((k : ℤ) : ℂ) by norm_cast, Complex.besselY_intCast (k : ℤ) hny0,
      Complex.besselY_intCast (k : ℤ) hy0]
    simp only [Int.cast_natCast, zpow_natCast]; rw [hs_nat, hs_neg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  have hJ_neg : Complex.besselJ (k : ℂ) (-(y : ℂ)) =
      (-1 : ℂ) ^ k * Complex.besselJ (k : ℂ) (y : ℂ) := by
    simpa using Complex.besselJ_int_neg (k : ℤ) (y : ℂ)
  rw [Complex.hankelH1_eq _ hny0, Complex.hankelH2_eq _ hy0, hJ_neg, hY]
  linear_combination 2 * (-1 : ℂ) ^ k * Complex.besselJ (k : ℂ) (y : ℂ) * Complex.I_sq

/-- Specialization at order $1$ ($y > 0$): $H_1^{(1)}(-y) = H_1^{(2)}(y)$. -/
theorem hankelH1_one_neg_ofReal {y : ℝ} (hy : 0 < y) :
    Complex.hankelH1 1 (-(y : ℂ)) = Complex.hankelH2 1 (y : ℂ) := by
  simpa using hankelH1_natCast_neg_ofReal 1 hy

/-- **Repaired Klein--Gordon PDE (outer region `appx4:4`)**: for $m > 0$ and $t^2 < x^2$,
$u(x, t) = e^{-\mathrm{i}mt} G(x, t)$ satisfies $(-\partial_x^2 + \partial_t^2 + m^2) u = 0$,
and $G$ itself satisfies $(-\partial_x^2 + \partial_t^2 - 2\mathrm{i}m\partial_t) G = 0$. -/
theorem salpeterPropagator_outer_kg_repaired {m x t : ℝ} (hm : 0 < m) (hxt : t ^ 2 < x ^ 2) :
    let u : ℝ → ℝ → ℂ := fun x' t' ↦
      Complex.exp (-I * (m : ℂ) * (t' : ℂ)) * salpeterPropagator m x' t'
    (-deriv (deriv (fun s ↦ u s t)) x + deriv (deriv (fun s ↦ u x s)) t +
        (m : ℂ) ^ 2 * u x t = 0) ∧
      (-deriv (deriv (fun s ↦ salpeterPropagator m s t)) x +
        deriv (deriv (fun s ↦ salpeterPropagator m x s)) t -
        2 * I * (m : ℂ) * deriv (fun s ↦ salpeterPropagator m x s) t = 0) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ^ 2 - p.2 ^ 2}
  have hres := radial_t_exp_pde (U := U) (m := m) (α := 1) (β := -1) (σ := -1) (x := x) (t := t)
    (κ := I * (m : ℂ)) (c := I * (m : ℂ) ^ 2 / (Real.pi : ℂ)) (G := salpeterPropagator m)
    (isOpen_lt continuous_const ((continuous_fst.pow 2).sub (continuous_snd.pow 2)))
    (sub_pos.mpr hxt) hm (by norm_num) (by norm_num)
    (fun p hp ↦ by change 0 < p.1 ^ 2 - p.2 ^ 2 at hp; linarith)
    (by push_cast; linear_combination -(m : ℂ) ^ 2 * Complex.I_sq)
    (fun _ hw ↦ besselK1_complex_contDiff_ode hw) (fun ⟨x', t'⟩ hp ↦ by
      rw [salpeterPropagator_outer hm.ne' (sub_pos.mp hp),
        show 1 * x' ^ 2 + -1 * t' ^ 2 = x' ^ 2 - t' ^ 2 by ring]
      have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hr0 : (Real.sqrt (x' ^ 2 - t' ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
      push_cast; field_simp [hm0, hr0])
  push_cast at hres; simp only [neg_mul] at hres ⊢
  exact ⟨by linear_combination hres.1, by linear_combination hres.2⟩

/-- **Repaired Klein--Gordon PDE (inner region `appx4:4`)**: for $m > 0$ and $x^2 < t^2$,
$u(x, t) = e^{-\mathrm{i}mt} G(x, t)$ satisfies $(-\partial_x^2 + \partial_t^2 + m^2) u = 0$,
and $G$ itself satisfies $(-\partial_x^2 + \partial_t^2 - 2\mathrm{i}m\partial_t) G = 0$. -/
theorem salpeterPropagator_inner_kg_repaired {m x t : ℝ} (hm : 0 < m) (hxt : x ^ 2 < t ^ 2) :
    let u : ℝ → ℝ → ℂ := fun x' t' ↦
      Complex.exp (-I * (m : ℂ) * (t' : ℂ)) * salpeterPropagator m x' t'
    (-deriv (deriv (fun s ↦ u s t)) x + deriv (deriv (fun s ↦ u x s)) t +
        (m : ℂ) ^ 2 * u x t = 0) ∧
      (-deriv (deriv (fun s ↦ salpeterPropagator m s t)) x +
        deriv (deriv (fun s ↦ salpeterPropagator m x s)) t -
        2 * I * (m : ℂ) * deriv (fun s ↦ salpeterPropagator m x s) t = 0) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ^ 2 - p.1 ^ 2}
  have hres := radial_t_exp_pde (U := U) (m := m) (α := -1) (β := 1) (σ := 1) (x := x) (t := t)
    (κ := I * (m : ℂ)) (c := -((m : ℂ) ^ 2 / 2)) (G := salpeterPropagator m)
    (isOpen_lt continuous_const ((continuous_snd.pow 2).sub (continuous_fst.pow 2)))
    (sub_pos.mpr hxt) hm (by norm_num) (by norm_num)
    (fun p hp ↦ by change 0 < p.2 ^ 2 - p.1 ^ 2 at hp; linarith)
    (by push_cast; simp [mul_pow, Complex.I_sq]) (fun _ hw ↦ hankelH2_one_contDiff_ode hw)
    (fun ⟨x', t'⟩ hp ↦ by
      have hw : 0 < m * Real.sqrt (t' ^ 2 - x' ^ 2) := mul_pos hm (Real.sqrt_pos.mpr hp)
      rw [salpeterPropagator_inner hm.ne' (sub_pos.mp hp), hankelH1_one_neg_ofReal hw,
        show -1 * x' ^ 2 + 1 * t' ^ 2 = t' ^ 2 - x' ^ 2 by ring]
      have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hr0 : (Real.sqrt (t' ^ 2 - x' ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
      dsimp only [Function.comp_def]; push_cast; field_simp [hm0, hr0])
  push_cast at hres; simp only [neg_mul] at hres ⊢
  exact ⟨by linear_combination hres.1, by linear_combination hres.2⟩

/-- **Refuted source claim (`appx4:4`)**: `salpeterPropagator` does NOT satisfy the homogeneous
Klein--Gordon PDE $(-\partial_x^2 + \partial_t^2 + m^2) G = 0$, explicitly refuted at
$m = 1, x = 2, t = 1$ (where $x, t \neq 0$ and $t^2 < x^2$). -/
theorem erratum_appx4_klein_gordon_ne :
    -deriv (deriv (fun s ↦ salpeterPropagator 1 s 1)) 2 +
      deriv (deriv (fun s ↦ salpeterPropagator 1 2 s)) 1 +
      (1 : ℂ) ^ 2 * salpeterPropagator 1 2 1 ≠ 0 := by
  have hkg := (salpeterPropagator_outer_kg_repaired (m := 1) (x := 2) (t := 1)
    one_pos (by norm_num)).2
  push_cast at hkg
  rw [show -deriv (deriv (fun s ↦ salpeterPropagator 1 s 1)) 2 +
      deriv (deriv (fun s ↦ salpeterPropagator 1 2 s)) 1 +
      (1 : ℂ) ^ 2 * salpeterPropagator 1 2 1 =
      2 * I * deriv (fun s ↦ salpeterPropagator 1 2 s) 1 + salpeterPropagator 1 2 1 by
    linear_combination hkg]
  let w : ℝ → ℝ :=
    fun s ↦ s / (Real.pi * Real.sqrt (4 - s ^ 2)) * Real.besselK 1 (Real.sqrt (4 - s ^ 2))
  have hGeq : (fun s ↦ salpeterPropagator 1 2 s) =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ Complex.exp (I * (s : ℂ)) * (I * (w s : ℂ)) := by
    filter_upwards [((continuous_pow 2).continuousAt.tendsto).eventually
      (Iio_mem_nhds (by norm_num : (1 : ℝ) ^ 2 < 2 ^ 2))] with s hs
    rw [salpeterPropagator_outer one_ne_zero hs]; simp only [w]; push_cast; ring
  have hQ : (0 : ℝ) < 4 - 1 ^ 2 := by norm_num
  have hsq : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sqrt (4 - s ^ 2)) 1 :=
    ((Real.hasDerivAt_sqrt hQ.ne').comp (1 : ℝ)
      ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 4)).differentiableAt
  have hw_cd : DifferentiableAt ℝ w 1 :=
    (differentiableAt_id.div (hsq.const_mul Real.pi)
      (mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr hQ).ne')).mul
      ((((Real.contDiffOn_besselK_Ioi 1).contDiffAt
        (isOpen_Ioi.mem_nhds (Real.sqrt_pos.mpr hQ))).differentiableAt (by simp)).comp 1 hsq)
  have hwc : HasDerivAt (fun s : ℝ ↦ I * (w s : ℂ)) (I * ((deriv w (1 : ℝ) : ℝ) : ℂ)) 1 :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hw_cd.hasDerivAt).const_mul
      I).congr_deriv (by simp)
  have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (s : ℂ))) (I * Complex.exp I) 1 :=
    (hasDerivAt_cexp_mul I 1).congr_deriv (by simp)
  have hprod : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (s : ℂ)) * (I * (w s : ℂ)))
      ((I * Complex.exp I) * (I * (w 1 : ℂ)) +
        Complex.exp I * (I * ((deriv w (1 : ℝ) : ℝ) : ℂ))) 1 :=
    (he.mul hwc).congr_deriv (by simp)
  have hdG : deriv (fun s ↦ salpeterPropagator 1 2 s) 1 =
      Complex.exp I * (I * ((deriv w (1 : ℝ) : ℝ) : ℂ) - (w 1 : ℂ)) := by
    rw [hGeq.deriv_eq, hprod.deriv]; linear_combination Complex.exp I * (w 1 : ℂ) * Complex.I_sq
  rw [hdG, show salpeterPropagator 1 2 1 = Complex.exp I * (I * (w 1 : ℂ)) by
    simpa using hGeq.eq_of_nhds,
    show 2 * I * (Complex.exp I * (I * ((deriv w (1 : ℝ) : ℝ) : ℂ) - (w 1 : ℂ))) +
      Complex.exp I * (I * (w 1 : ℂ)) =
      Complex.exp I * ((-2 * ((deriv w (1 : ℝ) : ℝ) : ℂ)) - I * (w 1 : ℂ)) by
    linear_combination 2 * Complex.exp I * ((deriv w (1 : ℝ) : ℝ) : ℂ) * Complex.I_sq]
  refine mul_ne_zero (Complex.exp_ne_zero _) fun hzero ↦ ?_
  have him := congrArg Complex.im hzero
  norm_num [Complex.sub_im, Complex.mul_im, Complex.neg_im] at him
  have hw1 : w 1 = 1 / (Real.pi * Real.sqrt 3) * Real.besselK 1 (Real.sqrt 3) := by
    simp only [w]; norm_num
  have hK1 := Real.besselK_pos 1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have hw1_pos : 0 < w 1 := by rw [hw1]; positivity
  linarith

/-! ### Polar Separation of Variables (`Eq:rad_master`, `appx4:42-62, 82`) -/

/-- Angular harmonic ODE (`appx4:48`): $\Theta'' + n^2 \Theta = 0$ for
$\Theta(\theta) = a \sin(n\theta) + b \cos(n\theta)$. -/
theorem angular_ode (n a b theta : ℝ) :
    let Θ : ℝ → ℝ := fun φ ↦ a * Real.sin (n * φ) + b * Real.cos (n * φ)
    deriv (deriv Θ) theta + n ^ 2 * Θ theta = 0 := by
  intro Θ; let Θ₁ : ℝ → ℝ := fun φ ↦ a * n * Real.cos (n * φ) - b * n * Real.sin (n * φ)
  have hd1 : ∀ φ, HasDerivAt Θ (Θ₁ φ) φ := fun φ ↦
    ((((Real.hasDerivAt_sin (n * φ)).comp φ ((hasDerivAt_id φ).const_mul n)).const_mul a).add
      (((Real.hasDerivAt_cos (n * φ)).comp φ ((hasDerivAt_id φ).const_mul n)).const_mul b)
      |>.congr_deriv (by simp [Θ₁]; ring))
  have hd2 : HasDerivAt Θ₁ (-n ^ 2 * Θ theta) theta :=
    ((((Real.hasDerivAt_cos (n * theta)).comp theta
      ((hasDerivAt_id theta).const_mul n)).const_mul (a * n)).sub
      (((Real.hasDerivAt_sin (n * theta)).comp theta
      ((hasDerivAt_id theta).const_mul n)).const_mul (b * n))).congr_deriv (by simp [Θ]; ring)
  rw [show deriv Θ = Θ₁ from funext fun φ ↦ (hd1 φ).deriv, hd2.deriv]; ring

/-- Radial modified Bessel ODE (`appx4:49`): for $m > 0$ and $r > 0$, $R(r) = K_n(mr)$ solves
$r^2 R''(r) + r R'(r) - ((mr)^2 + n^2) R(r) = 0$. -/
theorem radial_besselK_ode (n : ℝ) {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    let R : ℝ → ℝ := fun s ↦ Real.besselK n (m * s)
    r ^ 2 * deriv (deriv R) r + r * deriv R r - ((m * r) ^ 2 + n ^ 2) * R r = 0 := by
  intro R
  have hK : ContDiffAt ℝ 2 (Real.besselK n) (m * r) :=
    ((Real.contDiffOn_besselK_Ioi n).contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hm hr))).of_le
      (by simp)
  have hlin : ∀ s, HasDerivAt (fun t : ℝ ↦ m * t) m s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul m
  have hd1 : deriv R r = m * deriv (Real.besselK n) (m * r) := by
    rw [show R = Real.besselK n ∘ (fun t : ℝ ↦ m * t) from rfl,
      (hK.differentiableAt (by simp) |>.hasDerivAt.comp r (hlin r)).deriv, mul_comm]
  have hd2 : deriv (deriv R) r = m ^ 2 * deriv (deriv (Real.besselK n)) (m * r) := by
    have hc := deriv_deriv_comp (f := Real.besselK n) (g := fun s : ℝ ↦ m * s) hK
      (contDiff_const.mul contDiff_id).contDiffAt
    have hg2 : deriv (deriv (fun s : ℝ ↦ m * s)) r = 0 := by
      rw [show deriv (fun s : ℝ ↦ m * s) = fun _ ↦ m from funext fun s ↦ (hlin s).deriv]
      exact deriv_const r m
    rw [(hlin r).deriv, hg2, zero_smul, add_zero, smul_eq_mul] at hc; exact hc
  rw [hd1, hd2]; linear_combination Real.sq_mul_deriv_deriv_besselK_sub n (mul_pos hm hr)

/-- Polar modified Helmholtz equation (`Eq:rad_master`, `appx4:42`): for $m > 0$, $r > 0$,
$w(r, \theta) = (a\sin(n\theta) + b\cos(n\theta)) K_n(mr)$ solves
$w_{rr} + r^{-1} w_r + r^{-2} w_{\theta\theta} - m^2 w = 0$. -/
theorem polar_helmholtz_mode (n a b : ℝ) {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (theta : ℝ) :
    let w : ℝ → ℝ → ℝ := fun s φ ↦
      (a * Real.sin (n * φ) + b * Real.cos (n * φ)) * Real.besselK n (m * s)
    deriv (deriv (fun s ↦ w s theta)) r + r⁻¹ * deriv (fun s ↦ w s theta) r +
      r⁻¹ ^ 2 * deriv (deriv (fun φ ↦ w r φ)) theta - m ^ 2 * w r theta = 0 := by
  intro w; let Θ : ℝ → ℝ := fun φ ↦ a * Real.sin (n * φ) + b * Real.cos (n * φ)
  let R : ℝ → ℝ := fun s ↦ Real.besselK n (m * s)
  have hdr1 : deriv (fun s ↦ w s theta) r = Θ theta * deriv R r := deriv_const_mul_field _
  have hdr2 : deriv (deriv (fun s ↦ w s theta)) r = Θ theta * deriv (deriv R) r := by
    rw [show deriv (fun s ↦ w s theta) = fun s ↦ Θ theta * deriv R s from
      funext fun s ↦ deriv_const_mul_field _, deriv_const_mul_field]
  have hdt2 : deriv (deriv (fun φ ↦ w r φ)) theta = R r * deriv (deriv Θ) theta := by
    rw [show deriv (fun φ ↦ w r φ) = fun φ ↦ deriv Θ φ * R r from
        funext fun φ ↦ deriv_mul_const_field _, deriv_mul_const_field]; ring
  rw [hdr1, hdr2, hdt2]
  have hrad := radial_besselK_ode n hm hr; have hang := angular_ode n a b theta
  field_simp [hr.ne']; linear_combination Θ theta * hrad + R r * hang

/-- Exact polar matching (`appx4:62, 82`): for $m > 0$ and $\tau > 0$ with $r = \sqrt{x^2 + \tau^2}$
and $\theta = \arctan(x/\tau)$,
$e^{-m\tau} G^{(\tau)}(x, \tau, m) = \frac{1}{2\pi} K_1(mr)(0\cdot\sin\theta + 2m\cos\theta)$. -/
theorem salpeterWick_polar_matching {m x tau : ℝ} (hm : 0 < m) (htau : 0 < tau) :
    let r : ℝ := Real.sqrt (x ^ 2 + tau ^ 2)
    let theta : ℝ := Real.arctan (x / tau)
    Real.exp (-m * tau) * salpeterWick m x tau =
      (1 / (2 * Real.pi)) * Real.besselK 1 (m * r) *
        (0 * Real.sin theta + (2 * m) * Real.cos theta) := by
  intro r theta; have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos theta = tau / r := by
    rw [show theta = Real.arctan (x / tau) from rfl, Real.cos_arctan,
      show 1 + (x / tau) ^ 2 = (x ^ 2 + tau ^ 2) / tau ^ 2 by field_simp [htau.ne']; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq htau.le, one_div_div]
  rw [hcos, salpeterWick_apply, baeumerPropagatorClosed_of_ne_zero hm.ne',
    show Real.exp (-m * tau) * ((m * tau * Real.exp (m * tau)) / (Real.pi * r) *
      Real.besselK 1 (m * r)) =
      (Real.exp (-m * tau) * Real.exp (m * tau)) * ((m * tau) / (Real.pi * r) *
        Real.besselK 1 (m * r)) by ring,
    ← Real.exp_add, show -m * tau + m * tau = 0 by ring, Real.exp_zero, one_mul]
  field_simp [Real.pi_ne_zero, hrpos.ne']; ring

/-- Uniqueness of the $n = 1$ polar coefficients: $a_1 = 0$ and $b_1 = 2m$. -/
theorem salpeterWick_polar_coeffs_unique {m : ℝ} (hm : 0 < m) {a₁ b₁ : ℝ}
    (h : ∀ x tau : ℝ, 0 < tau →
      Real.exp (-m * tau) * salpeterWick m x tau =
        (1 / (2 * Real.pi)) * Real.besselK 1 (m * Real.sqrt (x ^ 2 + tau ^ 2)) *
          (a₁ * Real.sin (Real.arctan (x / tau)) + b₁ * Real.cos (Real.arctan (x / tau)))) :
    a₁ = 0 ∧ b₁ = 2 * m := by
  have hb : b₁ = 2 * m := by
    have h0 := (salpeterWick_polar_matching hm zero_lt_one (x := 0)).symm.trans (h 0 1 zero_lt_one)
    simp only [zero_div, Real.arctan_zero, Real.sin_zero, Real.cos_zero, mul_zero, zero_add,
      mul_one, zero_pow two_ne_zero, one_pow, Real.sqrt_one] at h0
    exact (mul_left_cancel₀ (mul_ne_zero (by positivity) (Real.besselK_pos 1 hm).ne') h0).symm
  refine ⟨?_, hb⟩
  have h1 := (salpeterWick_polar_matching hm zero_lt_one (x := 1)).symm.trans (h 1 1 zero_lt_one)
  have hpos : (1 / (2 * Real.pi)) * Real.besselK 1 (m * Real.sqrt (1 ^ 2 + 1 ^ 2)) ≠ 0 :=
    mul_ne_zero (by positivity)
      (Real.besselK_pos 1 (mul_pos hm (Real.sqrt_pos.mpr (by norm_num)))).ne'
  have hlin := mul_left_cancel₀ hpos h1
  rw [div_one, Real.arctan_one, Real.sin_pi_div_four, Real.cos_pi_div_four, hb] at hlin
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- **Refuted source claim (`appx4:82`)**: the source choice $a_1 = m, b_1 = 0$ fails the $n = 1$
polar matching (explicitly refuted at $x = 1, \tau = 1$, where $r = \sqrt{2} \neq 0$ and
$\theta = \pi / 4 \neq 0$). -/
theorem erratum_appx4_polar_coeffs_ne {m : ℝ} (hm : 0 < m) :
    Real.exp (-m * 1) * salpeterWick m 1 1 ≠
      (1 / (2 * Real.pi)) * Real.besselK 1 (m * Real.sqrt (1 ^ 2 + 1 ^ 2)) *
        (m * Real.sin (Real.arctan (1 / 1)) + 0 * Real.cos (Real.arctan (1 / 1))) := by
  rw [salpeterWick_polar_matching hm zero_lt_one (x := 1)]
  simp only [div_one, Real.arctan_one, Real.sin_pi_div_four, Real.cos_pi_div_four,
    zero_mul, zero_add, add_zero]
  have hK := Real.besselK_pos 1 (mul_pos hm
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 ^ 2 + 1 ^ 2)))
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  have hlin := mul_left_cancel₀ (mul_ne_zero (by positivity : (1 / (2 * Real.pi)) ≠ 0) hK.ne') heq
  nlinarith

/-! ### Asymptotics of $K_n(y)$ (`Eq:asymptotic`, `appx4:67-71`) -/

/-- Large-argument asymptotic of $K_\nu(y)$ (`appx4:67`):
$\sqrt{2y/\pi}\, e^y K_\nu(y) \to 1$ as $y \to +\infty$. -/
theorem besselK_large_asymptotic (nu : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.sqrt (2 * y / Real.pi) * Real.exp y * Real.besselK nu y)
      atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_besselK_asymptotic nu

/-- Small-argument asymptotic for $n \ge 1$ (`appx4:69-70`):
$y^n K_n(y) \to 2^{n-1} (n-1)!$ as $y \to 0^+$. -/
theorem besselK_nat_small_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun y : ℝ ↦ y ^ n * Real.besselK n y) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ))) := by
  have hK := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (Nat.cast_pos.mpr hn)
  rw [show (2 : ℝ) ^ ((n : ℝ) - 1) * Real.Gamma (n : ℝ) =
      (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hn).symm,
      add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]] at hK
  exact hK.congr' (eventually_mem_nhdsWithin.mono fun _ (hy : 0 < _) ↦ by rw [Real.rpow_natCast])

/-- Small-argument limit for $n = 1$ (`appx4:69`): $y K_1(y) \to 1$ as $y \to 0^+$. -/
theorem besselK_one_small_asymptotic :
    Tendsto (fun y : ℝ ↦ y * Real.besselK 1 y) (𝓝[>] 0) (𝓝 1) := by
  simpa using besselK_nat_small_asymptotic (n := 1) le_rfl

/-- Divergence of $K_n(y)$ as $y \to 0^+$ for all $n \ge 1$. -/
theorem tendsto_besselK_nat_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun y : ℝ ↦ Real.besselK n y) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun y : ℝ ↦ (y ^ n)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_pow n).tendsto' 0 0 (zero_pow (by omega))).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hy ↦ pow_pos hy n))
  exact ((besselK_nat_small_asymptotic hn).pos_mul_atTop (by positivity) hinv).congr'
    (eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦ by
      have hyn : y ^ n ≠ 0 := (pow_pos hy n).ne'; field_simp [hyn])

/-- The logarithmic expression claimed at `appx4:70` tends to $0$ as $y \to 0^+$ for $n \ge 2$. -/
theorem erratum_appx4_besselK_small_log_tendsto_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun y : ℝ ↦ (-1 : ℝ) ^ (n - 1) * (y / 2) ^ n * Real.log (y / 2) / (n.factorial : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ ↦ y / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_div] using
      ((continuousAt_id : ContinuousAt id (0 : ℝ)).div_const 2).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hhalf : Tendsto (fun y : ℝ ↦ y / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (eventually_mem_nhdsWithin.mono fun _ (hy : 0 < _) ↦ half_pos hy)
  have hmul := ((tendsto_log_mul_rpow_nhdsGT_zero (Nat.cast_pos.mpr (by omega : 0 < n))).comp
    hhalf).const_mul ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ))
  rw [mul_zero] at hmul
  exact hmul.congr' (eventually_mem_nhdsWithin.mono fun y (_ : 0 < y) ↦ by
    change ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * (Real.log (y / 2) * (y / 2) ^ (n : ℝ)) = _
    rw [Real.rpow_natCast]; ring)

/-- **Refuted source claim (`appx4:70`)**: for $n \ge 2$, $K_n(y)$ diverges to $+\infty$ as $y
\to 0^+$
while the claimed small-$y$ formula $(-1)^{n-1}(y/2)^n \ln(y/2)/n!$ tends to $0$, so their
difference diverges to $+\infty$ and the two are unequal on a punctured right neighborhood of $0$.
-/
theorem erratum_appx4_besselK_small_ne {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun y : ℝ ↦ Real.besselK n y -
        (-1 : ℝ) ^ (n - 1) * (y / 2) ^ n * Real.log (y / 2) / (n.factorial : ℝ))
      (𝓝[>] 0) atTop ∧
      ∀ᶠ y in 𝓝[>] 0, Real.besselK n y ≠
        (-1 : ℝ) ^ (n - 1) * (y / 2) ^ n * Real.log (y / 2) / (n.factorial : ℝ) := by
  have hlim : Tendsto (fun y : ℝ ↦ Real.besselK n y -
        (-1 : ℝ) ^ (n - 1) * (y / 2) ^ n * Real.log (y / 2) / (n.factorial : ℝ))
      (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_besselK_nat_atTop (by omega : 1 ≤ n)).atTop_add
        (erratum_appx4_besselK_small_log_tendsto_zero hn).neg
  exact ⟨hlim, (hlim.eventually_gt_atTop 0).mono fun _ hy ↦ sub_ne_zero.mp hy.ne'⟩

end Papers.arxiv_2407_00096

end
