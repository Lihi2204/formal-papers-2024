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

public import Papers.arxiv_2405_01441.PoincareKorn

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Approximate Euler--Lagrange Integration by Parts for the Poincaré--Korn Inequality

Near-extremizer and exact-extremizer integration-by-parts identities for the Poincaré--Korn
inequality, formalized from Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn
inequality* (`arXiv:2405.01441v1`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.approx_euler_lagrange`: approximate Euler--Lagrange integration by
  parts for $\varepsilon$-near extremizers of the Poincaré--Korn inequality.
- `Papers.arxiv_2405_01441.exact_euler_lagrange_of_extremizer`: exact integration-by-parts
  identity at $\varepsilon = 0$.

## Source correspondence

- Lemma 2 (`\label{lem:approxEL}`, `main.tex` lines 247--309): `approx_euler_lagrange`,
  `exact_euler_lagrange_of_extremizer`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_01441

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Quadratic Discriminant and Hilbert--Schmidt Integrability Helpers -/

private lemma sq_le_of_forall_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hq : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  rcases ha.eq_or_lt with rfl | hapos
  · by_contra hb
    have hne : b ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have h1 := hq (-(c + 1) / (2 * b))
    have h2 : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
      field_simp; ring
    linarith
  · have h1 := hq (-b / a)
    have h2 : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by field_simp; ring
    linarith [(div_le_iff₀ hapos).mp (by linarith : b ^ 2 / a ≤ c)]

private lemma integrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2])

/-! ### 2. Approximate Euler--Lagrange Integration by Parts -/

section ApproxEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_eucHsInner_symGrad {μ : Measure E} {u v : E → E}
    (hu : MemLp (symGrad u) 2 μ) (hv : MemLp (symGrad v) 2 μ) :
    Integrable (fun x ↦ eucHsInner (symGrad u x) (symGrad v x)) μ := by
  have hu_sq := (memLp_symGrad_two_iff_integrable_eucHsSq u).mp hu
  have hv_sq := (memLp_symGrad_two_iff_integrable_eucHsSq v).mp hv
  have hmeas : Measurable fun x ↦ eucHsInner (symGrad u x) (symGrad v x) :=
    continuous_eucHsInner.measurable.comp ((measurable_symGrad u).prodMk (measurable_symGrad v))
  refine ((hu_sq.add hv_sq).const_mul (1 / 2 : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  exact (abs_eucHsInner_le (symGrad u x) (symGrad v x)).trans (by
    nlinarith [sq_nonneg (Real.sqrt (TauCeti.PDE.eucHsSq (symGrad u x)) -
      Real.sqrt (TauCeti.PDE.eucHsSq (symGrad v x))),
      Real.sq_sqrt (TauCeti.PDE.eucHsSq_nonneg (symGrad u x)),
      Real.sq_sqrt (TauCeti.PDE.eucHsSq_nonneg (symGrad v x))])

/-- **Approximate Euler--Lagrange integration by parts** for near-extremizers of the
Poincaré--Korn inequality: if $\mu$ is a centered Borel probability measure with finite second
moment and finite $C_{PK}(\mu)$, and $u \in \mathcal{C}(\mu)$ satisfies
$(2 - (\varepsilon/2)^2) C_{PK}(\mu) \|\nabla_s u\|_{L^2(\mu)}^2 \le
\inf_{A \in \mathcal{A}} \|u - A\|_{L^2(\mu)}^2$ ($\varepsilon \ge 0$), then for all
$v \in \mathcal{C}(\mu)$, $|\int \langle u - a_u, v - a_v \rangle\,d\mu -
2 C_{PK}(\mu) \int \langle \nabla_s u, \nabla_s v \rangle_{\mathrm{HS}}\,d\mu| \le
\varepsilon C_{PK}(\mu) \|\nabla_s u\|_{L^2(\mu)} \|\nabla_s v\|_{L^2(\mu)}$. -/
theorem approx_euler_lagrange {μ : Measure E} (hμc : IsCenteredMeasure μ)
    (hμ2 : MemLp (id : E → E) 2 μ) (hfin : poincareKornConstant μ ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {u : E → E} (hu : IsAdmissiblePKField μ u)
    (hext : (2 - (ε / 2) ^ 2) * (poincareKornConstant μ).toReal *
        ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ ≤
      ⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ)
    {v : E → E} (hv : IsAdmissiblePKField μ v) :
    |∫ x, ⟪u x - antisymProj μ u x, v x - antisymProj μ v x⟫_ℝ ∂μ -
        2 * (poincareKornConstant μ).toReal * ∫ x, eucHsInner (symGrad u x) (symGrad v x) ∂μ| ≤
      ε * (poincareKornConstant μ).toReal *
        Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ) *
        Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad v x) ∂μ) := by
  have : IsProbabilityMeasure μ := hμc.isProbabilityMeasure
  let C : ℝ := (poincareKornConstant μ).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hpk := (poincareKornInequality_iff_of_memLp_id hμ2).mp
    (poincareKornInequality_toReal_poincareKornConstant hfin)
  let u_perp : E → E := fun x ↦ u x - antisymProj μ u x
  let v_perp : E → E := fun x ↦ v x - antisymProj μ v x
  have hu_perp_lp : MemLp u_perp 2 μ :=
    hu.memLp.sub (hμ2.continuousLinearMap_comp (antisymProj μ u))
  have hv_perp_lp : MemLp v_perp 2 μ :=
    hv.memLp.sub (hμ2.continuousLinearMap_comp (antisymProj μ v))
  have hu_perp_sq := (memLp_two_iff_integrable_sq_norm hu_perp_lp.aestronglyMeasurable).mp
    hu_perp_lp
  have hv_perp_sq := (memLp_two_iff_integrable_sq_norm hv_perp_lp.aestronglyMeasurable).mp
    hv_perp_lp
  have huv_int := integrable_inner_of_memLp_two hu_perp_lp hv_perp_lp
  have hu_hs_int := (memLp_symGrad_two_iff_integrable_eucHsSq u).mp hu.memLp_symGrad
  have hv_hs_int := (memLp_symGrad_two_iff_integrable_eucHsSq v).mp hv.memLp_symGrad
  have huv_hs_int := integrable_eucHsInner_symGrad hu.memLp_symGrad hv.memLp_symGrad
  let Iu : ℝ := ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ
  let Iv : ℝ := ∫ x, TauCeti.PDE.eucHsSq (symGrad v x) ∂μ
  let J : ℝ := ∫ x, ⟪u_perp x, v_perp x⟫_ℝ ∂μ
  let K : ℝ := ∫ x, eucHsInner (symGrad u x) (symGrad v x) ∂μ
  let Δ : ℝ := J - 2 * C * K
  have hIu_nonneg : 0 ≤ Iu := integral_nonneg fun x ↦ TauCeti.PDE.eucHsSq_nonneg (symGrad u x)
  have hIv_nonneg : 0 ≤ Iv := integral_nonneg fun x ↦ TauCeti.PDE.eucHsSq_nonneg (symGrad v x)
  have hu_ext : (2 - (ε / 2) ^ 2) * C * Iu ≤ ∫ x, ‖u_perp x‖ ^ 2 ∂μ := by
    rwa [integral_norm_sub_antisymProj_sq_eq_iInf hμ2 hu.memLp]
  have hquad (t : ℝ) : 0 ≤ (2 * C * Iv) * t ^ 2 + 2 * (-Δ) * t + (ε / 2) ^ 2 * C * Iu := by
    have hw_adm : IsAdmissiblePKField μ (u + t • v) := hu.add (hv.smul t)
    have hw_pk := hpk (u + t • v) hw_adm
    rw [← integral_norm_sub_antisymProj_sq_eq_iInf hμ2 hw_adm.memLp] at hw_pk
    have hproj : antisymProj μ (u + t • v) = antisymProj μ u + t • antisymProj μ v := by
      rw [antisymProj_add hμ2 hu.memLp (hv.memLp.const_smul t), antisymProj_smul]
    have hlhs12 : Integrable (fun x ↦ ‖u_perp x‖ ^ 2 + (2 * t) * ⟪u_perp x, v_perp x⟫_ℝ) μ :=
      hu_perp_sq.add (huv_int.const_mul (2 * t))
    have hlhs : ∫ x, ‖(u + t • v) x - antisymProj μ (u + t • v) x‖ ^ 2 ∂μ =
        (∫ x, ‖u_perp x‖ ^ 2 ∂μ) + 2 * t * J + t ^ 2 * ∫ x, ‖v_perp x‖ ^ 2 ∂μ := by
      have hpt : (fun x ↦ ‖(u + t • v) x - antisymProj μ (u + t • v) x‖ ^ 2) =
          fun x ↦ (‖u_perp x‖ ^ 2 + (2 * t) * ⟪u_perp x, v_perp x⟫_ℝ) +
            t ^ 2 * ‖v_perp x‖ ^ 2 := by
        ext x
        have hvec : (u + t • v) x - antisymProj μ (u + t • v) x = u_perp x + t • v_perp x := by
          simp only [hproj, Pi.add_apply, Pi.smul_apply, FunLike.coe_add, FunLike.coe_smul,
            u_perp, v_perp]; module
        rw [hvec, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
        nlinarith [sq_abs t]
      rw [hpt, integral_add hlhs12 (hv_perp_sq.const_mul (t ^ 2)),
        integral_add hu_perp_sq (huv_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    have hrhs12 : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad u x) +
        (2 * t) * eucHsInner (symGrad u x) (symGrad v x)) μ :=
      hu_hs_int.add (huv_hs_int.const_mul (2 * t))
    have hrhs : ∫ x, TauCeti.PDE.eucHsSq (symGrad (u + t • v) x) ∂μ =
        Iu + 2 * t * K + t ^ 2 * Iv := by
      have hpt : (fun x ↦ TauCeti.PDE.eucHsSq (symGrad (u + t • v) x)) =
          fun x ↦ (TauCeti.PDE.eucHsSq (symGrad u x) +
            (2 * t) * eucHsInner (symGrad u x) (symGrad v x)) +
            t ^ 2 * TauCeti.PDE.eucHsSq (symGrad v x) := by
        ext x
        rw [symGrad_add (hu.differentiable x) ((hv.differentiable.const_smul t) x),
          symGrad_smul, ← eucHsInner_self_eq_eucHsSq, eucHsInner_add_left, eucHsInner_add_right,
          eucHsInner_add_right, eucHsInner_smul_left, eucHsInner_smul_right, eucHsInner_smul_left,
          eucHsInner_smul_right, eucHsInner_comm (symGrad v x) (symGrad u x),
          eucHsInner_self_eq_eucHsSq, eucHsInner_self_eq_eucHsSq]; ring
      rw [hpt, integral_add hrhs12 (hv_hs_int.const_mul (t ^ 2)),
        integral_add hu_hs_int (huv_hs_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    have hv_sq_nonneg : 0 ≤ t ^ 2 * ∫ x, ‖v_perp x‖ ^ 2 ∂μ :=
      mul_nonneg (sq_nonneg t) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hlhs, hrhs] at hw_pk; dsimp only [Δ]; linarith
  have hdisc := sq_le_of_forall_quad_nonneg (by positivity) hquad
  have hΔ_sq : Δ ^ 2 ≤ (ε * C * Real.sqrt Iu * Real.sqrt Iv) ^ 2 := by
    have hrhs_sq : (ε * C * Real.sqrt Iu * Real.sqrt Iv) ^ 2 = ε ^ 2 * C ^ 2 * Iu * Iv := by
      calc (ε * C * Real.sqrt Iu * Real.sqrt Iv) ^ 2
          = ε ^ 2 * C ^ 2 * Real.sqrt Iu ^ 2 * Real.sqrt Iv ^ 2 := by ring
        _ = ε ^ 2 * C ^ 2 * Iu * Iv := by rw [Real.sq_sqrt hIu_nonneg, Real.sq_sqrt hIv_nonneg]
    rw [hrhs_sq]; nlinarith [hdisc, show 0 ≤ ε ^ 2 * C ^ 2 * Iu * Iv by positivity]
  have hgoal_nonneg : 0 ≤ ε * C * Real.sqrt Iu * Real.sqrt Iv := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hgoal_nonneg]; exact Real.sqrt_le_sqrt hΔ_sq

/-- Exact integration-by-parts identity for an extremizer $u \in \mathcal{C}(\mu)$ achieving
equality in the Poincaré--Korn inequality. -/
theorem exact_euler_lagrange_of_extremizer {μ : Measure E} (hμc : IsCenteredMeasure μ)
    (hμ2 : MemLp (id : E → E) 2 μ) (hfin : poincareKornConstant μ ≠ ⊤)
    {u : E → E} (hu : IsAdmissiblePKField μ u)
    (hext : (⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ) =
      2 * (poincareKornConstant μ).toReal * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ)
    {v : E → E} (hv : IsAdmissiblePKField μ v) :
    ∫ x, ⟪u x - antisymProj μ u x, v x - antisymProj μ v x⟫_ℝ ∂μ =
      2 * (poincareKornConstant μ).toReal * ∫ x, eucHsInner (symGrad u x) (symGrad v x) ∂μ := by
  have h := approx_euler_lagrange hμc hμ2 hfin le_rfl hu (by linarith [hext]) hv
  simp only [zero_mul] at h; exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end ApproxEulerLagrange

end Papers.arxiv_2405_01441
