module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.CoordDrift

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient

/-!
# Uniform Particle Moment Bounds and Erratum 5 Counterexample for `tIPLAc`

Appendix A.3 uniform-in-`N` per-particle moment bounds and Erratum 5 counterexample and repairs
for Algorithm 2 (`tIPLAc`) of Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the
Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`):

1. Erratum 5 `A4` counterexample (`erratum5_A4_insufficient_uniform_particle_l2`) and positive
   `A4`-only rescaled `L²` bounds (`a4_rescaled_cIter_sq_moment`,
   `a4_rescaled_cIter_coupledCoordDissip_sq_moment`).
2. Lemma 5 uniform `L²` particle moments (`lemma5_tIPLAc_coordDissip_sq_moment`,
   `lemma5_tIPLAc_coupledCoordDissip_sq_moment`).
3. Lemma 6 (`\label{lemma6}`, Errata 4–5) uniform `L^{2q}` (`1 ≤ q ≤ 2(ℓ+1)`), `4(ℓ+1)`, and
   `4ℓ` particle moments (`lemma6_tIPLAc_coordDissip_*`, `lemma6_tIPLAc_coupledCoordDissip_*`).

## Main declarations

* `Papers.arxiv_2403_19587.erratum5_A4_insufficient_uniform_particle_l2`,
  `Papers.arxiv_2403_19587.a4_rescaled_cIter_sq_moment`,
  `Papers.arxiv_2403_19587.a4_rescaled_cIter_coupledCoordDissip_sq_moment`.
* `Papers.arxiv_2403_19587.lemma5_tIPLAc_coordDissip_sq_moment`,
  `Papers.arxiv_2403_19587.lemma5_tIPLAc_coupledCoordDissip_sq_moment`.
* `Papers.arxiv_2403_19587.tIplaCMomentConst`,
  `Papers.arxiv_2403_19587.tIplaCFourellConst`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coordDissip_rpow_moment`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coupledCoordDissip_rpow_moment`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coordDissip_four_add_moment`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coupledCoordDissip_four_add_moment`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coordDissip_four_ell_moment`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coupledCoordDissip_four_ell_moment`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Appendix A.3 (`\label{lemma4}`, lines 1222–1379): `lemma5_tIPLAc_*` and
    `lemma6_tIPLAc_*`.

## Formalization Notes

* Appendix A.3 (`\label{lemma4}`, lines 1222–1279): `A4` alone bounds only the
  rescaled initial state `z₀^N` and fails to bound `∫ ‖V₀^{i,λ,c}‖²` uniformly in `N`
  (`erratum5_A4_insufficient_uniform_particle_l2`); repaired by assuming
  `HasUniformParticleInitialMoment ℓ M₀ P z₀`. Moreover, `Lemma 6` restricts `q ∈ [2, 2ℓ + 1) ∩ ℕ`,
  whereas `Proof 6` (line 1414) requires `2q = 4(ℓ + 1)`; `lemma6_tIPLAc_*_rpow_moment` proves
  all real `1 ≤ q ≤ 2(ℓ + 1)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Hilbert-Taylor, real-power, and integration helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integral_inner_indep_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {X G : Ω → E}
    (hind : IndepFun X G P) (hX : Integrable X P) (hG : Integrable G P) (hG0 : ∫ ω, G ω ∂P = 0) :
    Integrable (fun ω ↦ ⟪X ω, G ω⟫_ℝ) P ∧ ∫ ω, ⟪X ω, G ω⟫_ℝ ∂P = 0 :=
  ⟨hind.integrable_bilin hX hG (innerSL ℝ), by
    change ∫ ω, innerSL ℝ (X ω) (G ω) ∂P = 0
    rw [hind.integral_bilin hX hG (innerSL ℝ), hG0, map_zero]⟩

private lemma integral_add₃ {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) :
    ∫ ω, f ω + g ω + h ω ∂P = ∫ ω, f ω ∂P + ∫ ω, g ω ∂P + ∫ ω, h ω ∂P :=
  (integral_add (hf.add hg) hh).trans (congrArg (· + ∫ ω, h ω ∂P) (integral_add hf hg))

private lemma sq_rpow {x r : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num

private lemma deriv_le_on_Icc {f f' g G : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hG : ∀ t, HasDerivAt G (g t) t) (hbd : ∀ t ∈ Icc (0 : ℝ) 1, f' t ≤ g t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t - f 0 ≤ G t - G 0 := by
  have hh s : HasDerivAt (fun x ↦ f x - G x) (f' s - g s) s := (hf s).sub (hG s)
  have h0 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun s ↦ (hh s).continuousAt).continuousOn
    (fun s _ ↦ (hh s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hh s).deriv, sub_nonpos]; exact hbd s (interior_subset hs)) ⟨le_rfl, zero_le_one⟩ ht ht.1
  dsimp at h0; linarith

private lemma hilbert_add_rpow_eps_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) (Δ G : H) :
    (‖Δ + G‖ ^ 2 + ε) ^ q ≤ (‖Δ‖ ^ 2 + ε) ^ q + 2 * q * (‖Δ‖ ^ 2 + ε) ^ (q - 1) * ⟪Δ, G⟫_ℝ +
      q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) *
        ((‖Δ‖ ^ 2 + ε) ^ (q - 1) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q)) := by
  have hq1p : 0 < q - 1 := by linarith
  have h2q1 : 0 < 2 * q - 1 := by linarith
  let u t : ℝ := ‖Δ‖ ^ 2 + 2 * ⟪Δ, G⟫_ℝ * t + ‖G‖ ^ 2 * t ^ 2 + ε
  let u' t : ℝ := 2 * ⟪Δ, G⟫_ℝ + 2 * ‖G‖ ^ 2 * t
  let ψ t : ℝ := (u t) ^ q; let ψ' t : ℝ := q * (u t) ^ (q - 1) * u' t
  let ψ'' t : ℝ := q * (q - 1) * (u t) ^ (q - 2) * (u' t) ^ 2 + q * (u t) ^ (q - 1) * (2 * ‖G‖ ^ 2)
  let M := 2 * q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) *
    ((‖Δ‖ ^ 2 + ε) ^ (q - 1) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q))
  have hu_eq t : u t = ‖Δ + t • G‖ ^ 2 + ε := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [u]; ring
  have hu_pos t : 0 < u t := by rw [hu_eq t]; positivity
  have hu_d t : HasDerivAt u (u' t) t :=
    ((((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).add
      ((hasDerivAt_pow 2 t).const_mul _)).add (hasDerivAt_const t ε)).congr_deriv
      (by dsimp [u']; ring)
  have hu'_d t : HasDerivAt u' (2 * ‖G‖ ^ 2) t :=
    ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).congr_deriv (by simp)
  have hψ_d t : HasDerivAt ψ (ψ' t) t :=
    ((hu_d t).rpow_const (p := q) (Or.inl (hu_pos t).ne')).congr_deriv (by dsimp [ψ']; ring)
  have hψ'_d t : HasDerivAt ψ' (ψ'' t) t :=
    ((((hu_d t).rpow_const (p := q - 1) (Or.inl (hu_pos t).ne')).const_mul q).mul
      (hu'_d t)).congr_deriv (by dsimp [ψ'']; rw [show q - 1 - 1 = q - 2 by ring]; ring)
  have hψ''_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ'' t ≤ M := fun t ht ↦ by
    have hu'_sq : (u' t) ^ 2 ≤ 4 * u t * ‖G‖ ^ 2 := by
      have hu'e : u' t = 2 * ⟪Δ + t • G, G⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; dsimp [u']; ring
      have hsq : ⟪Δ + t • G, G⟫_ℝ ^ 2 ≤ ‖Δ + t • G‖ ^ 2 * ‖G‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      rw [hu'e, mul_pow, hu_eq t]; nlinarith [mul_nonneg hε.le (sq_nonneg ‖G‖)]
    have hexp : (u t) ^ (q - 2) * u t = (u t) ^ (q - 1) := by
      rw [← Real.rpow_add_one (hu_pos t).ne']; congr 1; ring
    have h1 : q * (q - 1) * u t ^ (q - 2) * u' t ^ 2 ≤
        4 * q * (q - 1) * u t ^ (q - 1) * ‖G‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hu'_sq (mul_nonneg (mul_nonneg (by linarith) hq1p.le)
        (Real.rpow_nonneg (hu_pos t).le _))).trans_eq (by rw [← hexp]; ring)
    have h2 : ψ'' t ≤ 2 * q * (2 * q - 1) * (u t) ^ (q - 1) * ‖G‖ ^ 2 :=
      (add_le_add h1 le_rfl).trans_eq (by ring)
    have hut_le : u t ≤ 4 * max (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2) := by
      have hnt : ‖t • G‖ ≤ ‖G‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le Δ (t • G)).trans (add_le_add le_rfl hnt)) 2
      rw [hu_eq t]; nlinarith [sq_nonneg (‖Δ‖ - ‖G‖), le_max_left (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2),
        le_max_right (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2), hε.le]
    have hur_le : (u t) ^ (q - 1) ≤
        (4 : ℝ) ^ (q - 1) * ((‖Δ‖ ^ 2 + ε) ^ (q - 1) + ‖G‖ ^ (2 * (q - 1))) := by
      have hm1 := Real.rpow_le_rpow (hu_pos t).le hut_le hq1p.le
      rw [Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inr (sq_nonneg _)))] at hm1
      refine hm1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2) with hle | hle
      · rw [max_eq_right hle, sq_rpow (norm_nonneg G)]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
    have hG_eq : ‖G‖ ^ (2 * (q - 1)) * ‖G‖ ^ 2 = ‖G‖ ^ (2 * q) := by
      by_cases hG0 : ‖G‖ = 0
      · simp [hG0, (by linarith : 2 * q ≠ 0), (by linarith : 2 * (q - 1) ≠ 0)]
      · rw [← Real.rpow_natCast ‖G‖ 2, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg G) (.symm hG0))]
        congr 1; push_cast; ring
    refine h2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hur_le (by positivity))
      (sq_nonneg _)).trans_eq ?_)
    dsimp [M]; linear_combination (2 * q * (2 * q - 1) * (4 : ℝ) ^ (q - 1)) * hG_eq
  have hψ'_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ ψ' 0 + M * t := fun t ht ↦ by
    have hd := deriv_le_on_Icc hψ'_d
      (fun s ↦ ((hasDerivAt_id s).const_mul M).congr_deriv (by simp)) hψ''_le ht
    simp only [id_eq, mul_zero, sub_zero] at hd; linarith
  have hstep := deriv_le_on_Icc hψ_d (fun s ↦ (((hasDerivAt_id s).const_mul (ψ' 0)).add
    ((hasDerivAt_pow 2 s).const_mul (M / 2))).congr_deriv (by push_cast; ring))
    hψ'_le ⟨zero_le_one, le_rfl⟩
  have hψ1 : ψ 1 = (‖Δ + G‖ ^ 2 + ε) ^ q := by dsimp [ψ]; rw [hu_eq 1, one_smul]
  have hψ0 : ψ 0 = (‖Δ‖ ^ 2 + ε) ^ q := by dsimp [ψ]; rw [hu_eq 0, zero_smul, add_zero]
  have hψ'0 : ψ' 0 = 2 * q * (‖Δ‖ ^ 2 + ε) ^ (q - 1) * ⟪Δ, G⟫_ℝ := by
    dsimp [ψ', u, u']; simp only [mul_zero, zero_pow two_ne_zero, add_zero]; ring
  simp only [id_eq, Pi.add_apply] at hstep; norm_num at hstep
  rw [hψ1, hψ0, hψ'0] at hstep; linarith

private lemma hilbert_add_rpow_two_mul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Δ G : H) {q : ℝ} (hq : 1 ≤ q) :
    ‖Δ + G‖ ^ (2 * q) ≤ ‖Δ‖ ^ (2 * q) + 2 * q * ‖Δ‖ ^ (2 * (q - 1)) * ⟪Δ, G⟫_ℝ +
      q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) * (‖Δ‖ ^ (2 * (q - 1)) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q)) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [mul_one, one_mul, sub_self, mul_zero, Real.rpow_zero, Real.rpow_two,
      norm_add_sq_real]; linarith [sq_nonneg ‖G‖]
  · have hlim (v : H) {r : ℝ} (hr : 0 < r) :
        Tendsto (fun k : ℕ ↦ (‖v‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ r) atTop (𝓝 (‖v‖ ^ (2 * r))) := by
      rw [← sq_rpow (norm_nonneg v)]
      simpa only [add_zero] using ((tendsto_const_nhds (x := ‖v‖ ^ 2)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).rpow_const (Or.inr hr.le)
    exact le_of_tendsto_of_tendsto' (hlim (Δ + G) (by linarith))
      (((hlim Δ (by linarith)).add (((hlim Δ (by linarith)).const_mul (2 * q)).mul_const _)).add
        ((((hlim Δ (by linarith)).mul_const _).add tendsto_const_nhds).const_mul _))
      fun k ↦ hilbert_add_rpow_eps_le hq1 (by positivity) Δ G

private lemma rpow_one_sub_add_le {α a β q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hq : 1 ≤ q) :
    ((1 - α) * a + β) ^ q ≤ (1 - α) * a ^ q + (2 / α) ^ (q - 1) * β ^ q := by
  let t : ℝ := 1 - α / 2; have ht : 0 < t := by dsimp [t]; linarith
  have hs : 0 < 1 - t := by dsimp [t]; linarith
  have hr0 : 0 ≤ (1 - α) / t := div_nonneg (sub_nonneg.mpr hα1) ht.le
  have hr1 : (1 - α) / t ≤ 1 := (div_le_one ht).mpr (by dsimp [t]; linarith)
  have hc := (convexOn_rpow hq).2 (mem_Ici.mpr (mul_nonneg hr0 ha))
    (mem_Ici.mpr (div_nonneg hβ hs.le)) ht.le hs.le (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul] at hc
  rw [show t * ((1 - α) / t * a) + (1 - t) * (β / (1 - t)) = (1 - α) * a + β by
    field_simp [ht.ne', hs.ne']] at hc
  have hp : ((1 - α) / t) ^ q ≤ (1 - α) / t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 zero_le_one hq
  have h1 : t * (((1 - α) / t) * a) ^ q ≤ (1 - α) * a ^ q := by
    rw [Real.mul_rpow hr0 ha, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hp ht.le).trans_eq (by field_simp [ht.ne'])) (by positivity)
  have h2 : (1 - t) * (β / (1 - t)) ^ q = (2 / α) ^ (q - 1) * β ^ q := by
    rw [Real.div_rpow hβ hs.le, show (1 - t) * (β ^ q / (1 - t) ^ q) =
        ((1 - t) ^ (1 : ℝ) / (1 - t) ^ q) * β ^ q by rw [Real.rpow_one]; ring,
      ← Real.rpow_sub hs, show (1 : ℝ) - q = -(q - 1) by ring, Real.rpow_neg hs.le,
      ← Real.inv_rpow hs.le, show (1 - t)⁻¹ = 2 / α by dsimp [t]; ring]
  exact hc.trans (by linarith)

private lemma rpow_sub_one_div_mul_le {q δ a b : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((q - 1) / q) * b ≤ (1 - 1 / q) * δ * a + (1 / q) * δ ^ (-(q - 1)) * b ^ q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have h1q : 1 - 1 / q = (q - 1) / q := by field_simp [hq0]
  have hgm := Real.geom_mean_le_arith_mean2_weighted (h1q ▸ by positivity : 0 ≤ 1 - 1 / q)
    (by positivity : 0 ≤ 1 / q) (mul_nonneg hδ.le ha)
    (mul_nonneg (Real.rpow_nonneg hδ.le (-(q - 1))) (Real.rpow_nonneg hb q))
    (by ring : (1 - 1 / q) + 1 / q = 1)
  rw [Real.mul_rpow hδ.le ha, Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hb q),
    ← Real.rpow_mul hδ.le, ← Real.rpow_mul hb, show q * (1 / q) = 1 by field_simp [hq0],
    Real.rpow_one, h1q] at hgm
  have hδp : δ ^ ((q - 1) / q) * δ ^ (-(q - 1) * (1 / q)) = 1 := by
    rw [← Real.rpow_add hδ, show (q - 1) / q + -(q - 1) * (1 / q) = 0 by field_simp [hq0]; ring,
      Real.rpow_zero]
  rw [show (δ ^ ((q - 1) / q) * a ^ ((q - 1) / q)) * (δ ^ (-(q - 1) * (1 / q)) * b) =
    a ^ ((q - 1) / q) * b by linear_combination (a ^ ((q - 1) / q) * b) * hδp] at hgm
  exact hgm.trans_eq (by rw [← h1q]; ring)

private lemma rpow_le_one_add_rpow {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hrs : r ≤ s) :
    x ^ r ≤ 1 + x ^ s := by
  rcases le_or_gt x 1 with h1 | h1
  · exact (Real.rpow_le_one hx h1 hr).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx s))
  · exact (Real.rpow_le_rpow_of_exponent_le h1.le hrs).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_norm_rpow_of_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    {g : Ω → ℝ} {r : ℝ} (hf : AEStronglyMeasurable f P) (hg : Integrable g P)
    (hpt : ∀ ω, ‖f ω‖ ^ r ≤ g ω) : Integrable (fun ω ↦ ‖f ω‖ ^ r) P :=
  hg.mono' (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt ω)

private lemma integral_le_mul_add_const [IsProbabilityMeasure P] {f g : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hpt : ∀ ω, f ω ≤ a * g ω + b) :
    ∫ ω, f ω ∂P ≤ a * ∫ ω, g ω ∂P + b := by
  have hm := integral_mono hf ((hg.const_mul a).add (integrable_const b)) hpt
  simp only [Pi.add_apply] at hm
  rwa [integral_add (hg.const_mul a) (integrable_const b), integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul] at hm

private lemma coord_drift_params {μ lam : ℝ} (hμ : 0 < μ) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (4 * μ)) :
    0 ≤ 1 - lam * μ / 2 ∧ (0 : ℝ) ≤ 0 ∧ 0 < (1 - lam * μ / 2) + 0 ∧
      (1 - lam * μ / 2) + 0 ≤ 1 - lam * μ / 4 ∧ lam * μ < 1 / 4 := by
  have h1 : lam * μ < 1 / 4 := by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam]
  have h2 : 0 ≤ lam * μ := mul_nonneg hlam0 hμ.le
  exact ⟨by linarith, le_rfl, by linarith, by linarith, h1⟩

private lemma coupled_drift_params {μ ρ lam : ℝ} (hμ : 0 < μ) (hρ0 : 0 ≤ ρ) (hρμ : 4 * ρ < μ)
    (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (8 * μ)) :
    0 ≤ 1 - lam * μ + 2 * lam ^ 2 * μ ^ 2 ∧ 0 ≤ 2 * lam * ρ ∧
      0 < (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) + 2 * lam * ρ ∧
      (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) + 2 * lam * ρ ≤ 1 - lam * μ / 4 ∧ lam * μ < 1 / 4 := by
  have h1 : lam * μ < 1 / 8 := by linarith [(lt_div_iff₀ (by positivity : 0 < 8 * μ)).mp hlam]
  have h2 : 0 ≤ lam * μ := mul_nonneg hlam0 hμ.le
  exact ⟨by linarith [show 0 ≤ 2 * lam ^ 2 * μ ^ 2 by positivity], by positivity,
    by nlinarith [mul_nonneg hlam0 hρ0], by nlinarith [sq_nonneg (lam * μ)], by linarith⟩

end Helpers

/-! ### Part 2: Erratum 5 — `A4` counterexample and positive `A4`-only rescaled `L²` bound -/

section ErratumFive

variable {dθ dx d N : ℕ}

/-- Erratum 5 counterexample: assumption `A4` (`HasFiniteInitialMoment`) alone bounds only the
*rescaled* initial vector `z₀^N`, which cannot bound individual particle moments `∫ ‖V_0^{i,λ,c}‖²`
uniformly in `N` (already at `n = 0`). -/
theorem erratum5_A4_insufficient_uniform_particle_l2 {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ U : tPair(1, 1) → ℝ, HasPolyLipGrad 1 ℓ U ∧ HasStrongConvexGrad 1 U ∧
      HasCoordDissipativity 1 U ∧ ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N),
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
          (B : ℝ → Ω → tState(1, 1, N)) (z₀ : Ω → tState(1, 1, N)),
          IsStandardBrownianVec (tIplaVecToFinBM B) P → HasFiniteInitialMoment ℓ P z₀ →
          ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P ≤ 1 → IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P →
          ∫ ω, ‖tIplaStatePair (tIplaCIter 1 (1 / 8) N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM (1 / 8) B) k ω)
            (tIplaUnrescale N (z₀ ω)) 0) ⟨0, hN⟩‖ ^ 2 ∂P ≤ C * (1 + (1 : ℝ) + 1) := by
  let U : tPair(1, 1) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  have hUc : ContDiff ℝ 1 U := (contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq ℝ)
  have hg (v : tPair(1, 1)) : gradient U v = v := by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h; simp [InnerProductSpace.toDual_apply_apply]
  have hLip : HasPolyLipGrad 1 ℓ U := ⟨hUc, one_pos, hℓ, fun v v' ↦ by
    rw [hg, hg, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (by linarith [Real.rpow_nonneg (norm_nonneg v) ℓ, Real.rpow_nonneg (norm_nonneg v') ℓ])⟩
  refine ⟨U, hLip, ⟨hUc, one_pos, fun v v' ↦ by rw [hg, hg, one_mul, real_inner_self_eq_norm_sq]⟩,
    ⟨one_pos, fun v i ↦ by rw [hg, hg, PiLp.zero_apply]; nlinarith [sq_nonneg (v i)]⟩,
    fun ⟨C, hC⟩ ↦ ?_⟩
  let N : ℕ := Nat.floor (max C 0 * 3) + 1; have hN : 0 < N := Nat.succ_pos _
  have hCN : C * (1 + (1 : ℝ) + 1) < (N : ℝ) := by
    have hfl := Nat.lt_floor_add_one (max C 0 * 3)
    have : C * 3 ≤ max C 0 * 3 := mul_le_mul_of_nonneg_right (le_max_left C 0) (by norm_num)
    dsimp only [N]; push_cast; linarith
  obtain ⟨Ω, _, P, W, hW⟩ := exists_isStandardBrownianVec (1 + N * 1)
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : ℝ → Ω → tState(1, 1, N) := fun t ω ↦ (tIplaStateEquivFin 1 1 N).symm (W t ω)
  have hB : IsStandardBrownianVec (tIplaVecToFinBM B) P := by
    have heq : tIplaVecToFinBM B = W := by ext t ω q; simp [tIplaVecToFinBM_apply, B]
    rwa [heq]
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let zN : tState(1, 1, N) := tIplaState 0 fun i ↦ if i = ⟨0, hN⟩ then e₁ else 0
  have he₁ : ‖e₁‖ ^ 2 = 1 := by simp [e₁, EuclideanSpace.real_norm_sq_eq]
  have hzN_norm : ‖zN‖ = 1 := by
    have hsq : ‖zN‖ ^ 2 = 1 := by
      rw [norm_sq_tIplaState_eq]
      simp only [zN, tIplaStateTheta_tIplaState, tIplaStateParticle_tIplaState, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [Finset.sum_eq_single ⟨0, hN⟩
        (fun j _ hj ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, norm_zero, zero_pow two_ne_zero])
        (by simp)]
      simpa only [↓reduceIte] using he₁
    have hnn := norm_nonneg zN
    nlinarith [sq_nonneg (‖zN‖ - 1)]
  let z₀ : Ω → tState(1, 1, N) := fun _ ↦ zN
  have hval : ∫ ω, ‖tIplaStatePair (tIplaCIter 1 (1 / 8) N U (fun k ↦ tIplaBMIncrement
      (tIplaScaledBM (1 / 8) B) k ω) (tIplaUnrescale N (z₀ ω)) 0) ⟨0, hN⟩‖ ^ 2 ∂P = (N : ℝ) := by
    have hpt (ω : Ω) : ‖tIplaStatePair (tIplaCIter 1 (1 / 8) N U (fun k ↦ tIplaBMIncrement
        (tIplaScaledBM (1 / 8) B) k ω) (tIplaUnrescale N (z₀ ω)) 0) ⟨0, hN⟩‖ ^ 2 = (N : ℝ) := by
      rw [tIplaCIter_zero, tIplaStatePair_def, norm_sq_tIplaPair, tIplaStateTheta_tIplaUnrescale,
        tIplaStateParticle_tIplaUnrescale]
      simp only [z₀, zN, tIplaStateTheta_tIplaState, tIplaStateParticle_tIplaState, ↓reduceIte,
        norm_zero, zero_pow two_ne_zero, zero_add, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), he₁,
        mul_one]
    simp_rw [hpt]; simp [probReal_univ]
  have hbd := hC N hN Ω P B z₀ hB ⟨aestronglyMeasurable_const, integrable_const (1 : ℝ) |>.congr
    (.of_forall fun ω ↦ by simp [z₀, hzN_norm])⟩ (by simp [z₀, hzN_norm, probReal_univ])
    (indepFun_const_left zN _)
  linarith

section ErratumFiveBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma a4_rescaled_cIter_sq_moment_core
    {μ lam ℓ c₁ c₂ : ℝ} {U : tPair(dθ, dx) → ℝ} (hN : 0 < N) (hμ : 0 < μ)
    (hlam0 : 0 ≤ lam) (hlam_μ : lam * μ < 1 / 4) (hc_sum : c₁ + c₂ ≤ 1 - lam * μ / 4)
    (hdrift : ∀ (s : tState(dθ, dx, N)) (i : Fin N), ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      c₁ * ‖tIplaStatePair s i‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 +
        2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasFiniteInitialMoment ℓ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z_c : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦ tIplaCRescaleIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    MemLp (Z_c n) 2 P ∧ ∫ ω, ‖Z_c n ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖z₀ ω‖ ^ 2 ∂P + (16 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (dθ : ℝ) + dx) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hz0_mem : MemLp z₀ 2 P := hz₀.memLp_two hℓ; intro Z_c
  rcases eq_or_lt_of_le hlam0 with rfl | hlam
  · have hzeq : Z_c n = z₀ := funext fun ω ↦ by
      dsimp only [Z_c]
      rw [← tIplaRescale_tIplaUnrescale hN (z₀ ω), ← tIplaRescale_tIplaCIter μ 0 hN,
        tIplaCIter_lam_zero, tIplaRescale_tIplaUnrescale hN]
    rw [hzeq]; refine ⟨hz0_mem, ?_⟩
    have : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity,
      show (0 : ℝ) ≤ (16 / μ) * (tIplaDissipConst μ U + 1) by positivity]
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let α : ℝ := lam * μ / 4; let R : ℝ := (16 / μ) * (tIplaDissipConst μ U + 1) * (1 + (dθ : ℝ) + dx)
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have h_ind : ∀ k, MemLp (Z_c k) 2 P ∧ ∫ ω, ‖Z_c k ω‖ ^ 2 ∂P ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P + R := by
    intro k; induction k with
    | zero =>
      rw [(funext fun ω ↦ tIplaCRescaleIter_zero μ lam hN U _ (z₀ ω) : Z_c 0 = z₀)]
      exact ⟨hz0_mem, le_add_of_nonneg_right (by dsimp only [R]; positivity)⟩
    | succ k ih =>
      obtain ⟨hZk_mem, hZk_le⟩ := ih
      let fΔ : tState(dθ, dx, N) → tState(dθ, dx, N) :=
        fun z ↦ z + lam • tIplaCRescaleDrift μ lam N U z
      let ΔZ : Ω → tState(dθ, dx, N) := fun ω ↦ fΔ (Z_c k ω)
      let cG : ℝ := √(2 * lam / (N : ℝ))
      let GZ : Ω → tState(dθ, dx, N) := fun ω ↦ cG • tIplaBMIncrement (tIplaScaledBM lam B) k ω
      have hfΔ_meas : Measurable fΔ :=
        measurable_id.add ((measurable_tIplaCRescaleDrift μ lam N U).const_smul lam)
      have hZ_eq : Z_c (k + 1) = fun ω ↦ ΔZ ω + GZ ω :=
        funext fun ω ↦ tIplaCRescaleIter_succ μ lam hN U _ (z₀ ω) k
      have hZk_asm : AEStronglyMeasurable (Z_c k) P :=
        (tIplaRescale N).continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_tIplaCIter (μ := μ) U hB hz₀.1 hlam k)
      have hΔ_asm : AEStronglyMeasurable ΔZ P :=
        (hfΔ_meas.comp_aemeasurable hZk_asm.aemeasurable).aestronglyMeasurable
      have hΔ_pt (ω : Ω) : ‖ΔZ ω‖ ^ 2 ≤
          (1 - α) * ‖Z_c k ω‖ ^ 2 + 2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx) := by
        let s := tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
          (tIplaUnrescale N (z₀ ω)) k
        have hZs : Z_c k ω = tIplaRescale N s := rfl
        have hΔs : ΔZ ω = tIplaRescale N (s + lam • tIplaCDrift μ lam N U s) := by
          dsimp only [ΔZ, fΔ]; rw [hZs, map_add, map_smul, tIplaCRescaleDrift_tIplaRescale μ lam hN]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdrift s i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum] at hsum
        have havg : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
            (c₁ + c₂) * ‖Z_c k ω‖ ^ 2 + 2 * lam * (tIplaDissipConst μ U + dθ + dx) := by
          refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans_eq ?_
          rw [hZs, norm_sq_tIplaRescale_eq_mean_pair hN]; field_simp [hN0]
        rw [hΔs, norm_sq_tIplaRescale_eq_mean_pair hN]
        have havg' : (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖tIplaStatePair (s + lam • tIplaCDrift μ lam N U s) i‖ ^ 2 ≤
            (c₁ + c₂) * ‖Z_c k ω‖ ^ 2 + 2 * lam * (tIplaDissipConst μ U + dθ + dx) := by
          simpa only [tIplaCDetPair_def] using havg
        dsimp only [α]; exact havg'.trans (by nlinarith [hc_sum, sq_nonneg ‖Z_c k ω‖])
      have hZk_sq := (memLp_two_iff_integrable_sq_norm hZk_asm).mp hZk_mem
      have hΔ_sq : Integrable (fun ω ↦ ‖ΔZ ω‖ ^ 2) P := by
        simpa only [Real.rpow_two] using integrable_norm_rpow_of_le (r := 2) hΔ_asm
          ((hZk_sq.const_mul (1 - α)).add (integrable_const _))
          fun ω ↦ by simpa only [Real.rpow_two, Pi.add_apply] using hΔ_pt ω
      have hΔ_mem : MemLp ΔZ 2 P := (memLp_two_iff_integrable_sq_norm hΔ_asm).mpr hΔ_sq
      have hG_mem : MemLp GZ 2 P := (memLp_tIplaBMIncrement hW k 2 (by simp)).const_smul cG
      refine ⟨hZ_eq ▸ hΔ_mem.add hG_mem, ?_⟩
      have hZ_ind : IndepFun (Z_c k) (tIplaBMIncrement (tIplaScaledBM lam B) k) P := by
        have hreq : (fun ω ↦ tIplaRescale N (tIplaCIter μ lam N U (fun j ↦
            tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) k)) = Z_c k :=
          rfl
        exact hreq ▸ (indepFun_tIplaCIter_tIplaBMIncrement (μ := μ) U hB hz₀.1 hzB hlam hN k).comp
          (tIplaRescale N).continuous.measurable measurable_id
      have hG0 : ∫ ω, GZ ω ∂P = 0 := by
        change ∫ ω, cG • tIplaBMIncrement (tIplaScaledBM lam B) k ω ∂P = 0
        rw [integral_smul, integral_tIplaBMIncrement_eq_zero hW k, smul_zero]
      have hΔG_ind : IndepFun ΔZ GZ P :=
        hZ_ind.comp hfΔ_meas (measurable_id.const_smul cG)
      obtain ⟨hcr_int, hcr0⟩ := integral_inner_indep_eq_zero hΔG_ind
        (hΔ_mem.integrable one_le_two) (hG_mem.integrable one_le_two) hG0
      have hG_sq : ∫ ω, ‖GZ ω‖ ^ 2 ∂P ≤ 2 * lam * ((dθ : ℝ) + dx) := by
        have hpull : (fun ω ↦ ‖GZ ω‖ ^ 2) = fun ω ↦ (2 * lam / (N : ℝ)) *
            ‖tIplaBMIncrement (tIplaScaledBM lam B) k ω‖ ^ 2 := funext fun ω ↦ by
          dsimp only [GZ, cG]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (by positivity)]
        rw [hpull, integral_const_mul, integral_norm_sq_tIplaBMIncrement hW k]
        have : (dθ : ℝ) / (N : ℝ) ≤ dθ := div_le_self (Nat.cast_nonneg dθ) (by exact_mod_cast hN)
        calc (2 * lam / (N : ℝ)) * ((dθ : ℝ) + (N : ℝ) * dx) =
              2 * lam * ((dθ : ℝ) / (N : ℝ) + dx) := by field_simp [hN0]
          _ ≤ _ := by gcongr
      have hG_sq_int := (memLp_two_iff_integrable_sq_norm hG_mem.aestronglyMeasurable).mp hG_mem
      have hΔ_int := integral_le_mul_add_const hΔ_sq hZk_sq hΔ_pt
      simp_rw [fun ω ↦ (by rw [hZ_eq, norm_add_sq_real] :
        ‖Z_c (k + 1) ω‖ ^ 2 = ‖ΔZ ω‖ ^ 2 + 2 * ⟪ΔZ ω, GZ ω⟫_ℝ + ‖GZ ω‖ ^ 2)]
      rw [integral_add₃ hΔ_sq (hcr_int.const_mul 2) hG_sq_int, integral_const_mul, hcr0, mul_zero,
        add_zero]
      have h_add : 2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx) + 2 * lam * ((dθ : ℝ) + dx) ≤
          α * R := by
        have : (0 : ℝ) ≤ (dθ : ℝ) + dx := by positivity
        dsimp only [α, R]; field_simp [hμ.ne']; nlinarith
      have h0_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hZk_le (sub_nonneg.mpr hα1)]
  refine ⟨(h_ind n).1, (h_ind n).2.trans ?_⟩
  have : (∫ ω, ‖z₀ ω‖ ^ 2 ∂P) ≤ (∫ ω, ‖z₀ ω‖ ^ 2 ∂P) * (1 + (dθ : ℝ) + dx) :=
    le_mul_of_one_le_right (integral_nonneg fun _ ↦ sq_nonneg _)
      (by linarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity])
  dsimp only [R]; linarith

/-- Positive `A4`-only `L²` bound for rescaled `tIPLAc` iterates `Z_c n` under `A3-i`. -/
theorem a4_rescaled_cIter_sq_moment {μ lam ℓ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasFiniteInitialMoment ℓ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z_c : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦ tIplaCRescaleIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    MemLp (Z_c n) 2 P ∧ ∫ ω, ‖Z_c n ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖z₀ ω‖ ^ 2 ∂P + (16 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (dθ : ℝ) + dx) := by
  obtain ⟨_, _, _, hcsum, hμlam⟩ := coord_drift_params hU.1 hlam0 hlam
  exact a4_rescaled_cIter_sq_moment_core hN hU.1 hlam0 hμlam hcsum
    (fun s i ↦ by simpa only [zero_div, zero_mul, add_zero] using
      norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity hN hlam0 hlam hU s i) hℓ hz₀ hB hzB n

/-- Positive `A4`-only `L²` bound for rescaled `tIPLAc` iterates `Z_c n` under `A3-ii`. -/
theorem a4_rescaled_cIter_coupledCoordDissip_sq_moment {μ ρ lam ℓ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasFiniteInitialMoment ℓ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z_c : ℕ → Ω → tState(d, d, N) := fun k ω ↦ tIplaCRescaleIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    MemLp (Z_c n) 2 P ∧ ∫ ω, ‖Z_c n ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖z₀ ω‖ ^ 2 ∂P + (16 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (d : ℝ) + d) := by
  obtain ⟨_, _, _, hcsum, hμlam⟩ := coupled_drift_params hU.1 hU.2.1 hU.2.2.1 hlam0 hlam
  exact a4_rescaled_cIter_sq_moment_core hN hU.1 hlam0 hμlam hcsum
    (fun s i ↦ norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity hN hlam0 hU s i)
    hℓ hz₀ hB hzB n

end ErratumFiveBounds
end ErratumFive

/-! ### Part 3: Lemma 5 uniform `L²` particle moments -/

section LemmaFive

variable {dθ dx d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma v0_rpow_moment_le [IsProbabilityMeasure P] {ℓ M₀ r : ℝ} {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hr0 : 0 ≤ r) (hr : r ≤ 4 * (ℓ + 1))
    (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ r) P ∧
      ∫ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ r ∂P ≤ 1 + M₀ := by
  have hasm := (tIplaStatePairCLM dθ dx N i).continuous.comp_aestronglyMeasurable
    ((tIplaUnrescale N).continuous.comp_aestronglyMeasurable hz₀.1)
  have hpt (ω : Ω) : ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ r ≤
      1 + ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) :=
    rpow_le_one_add_rpow (norm_nonneg _) hr0 hr
  have hint : Integrable (fun ω ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ r) P :=
    integrable_norm_rpow_of_le hasm ((integrable_const (1 : ℝ)).add (hz₀.2.2 i).1) hpt
  exact ⟨hint, (integral_le_mul_add_const (a := 1) (b := 1) hint (hz₀.2.2 i).1 fun ω ↦ by
    linarith [hpt ω]).trans (by linarith [(hz₀.2.2 i).2])⟩

private lemma lemma5_tIPLAc_sq_moment_core
    {μ lam ℓ M₀ c₁ c₂ : ℝ} {U : tPair(dθ, dx) → ℝ} (hN : 0 < N) (hμ : 0 < μ) (hlam0 : 0 ≤ lam)
    (hlam_μ : lam * μ < 1 / 4) (hc1_nn : 0 ≤ c₁) (hc2_nn : 0 ≤ c₂)
    (hc_sum : c₁ + c₂ ≤ 1 - lam * μ / 4)
    (hdrift : ∀ (s : tState(dθ, dx, N)) (i : Fin N), ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      c₁ * ‖tIplaStatePair s i‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 +
        2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx))
    (hℓ : -1 / 2 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k i ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) k) i
    ∀ i : Fin N, MemLp (V n i) 2 P ∧ ∫ ω, ‖V n i ω‖ ^ 2 ∂P ≤
      (1 + M₀ + (16 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (dθ : ℝ) + dx) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM0 : 0 ≤ M₀ := hz₀.2.1
  have hD1 : 1 ≤ 1 + (dθ : ℝ) + dx := by linarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity]
  let R := (16 / μ) * (tIplaDissipConst μ U + 1); let C₂ := 1 + M₀ + R; let D := 1 + (dθ : ℝ) + dx
  intro V
  have hv0 (i : Fin N) : MemLp (V 0 i) 2 P ∧ ∫ ω, ‖V 0 i ω‖ ^ 2 ∂P ≤ C₂ * D := by
    have hasm := (tIplaStatePairCLM dθ dx N i).continuous.comp_aestronglyMeasurable
      ((tIplaUnrescale N).continuous.comp_aestronglyMeasurable hz₀.1)
    obtain ⟨hi, hl⟩ := v0_rpow_moment_le hz₀ zero_le_two (by linarith) i
    simp only [Real.rpow_two] at hi hl
    have hV0 (ω : Ω) : V 0 i ω = tIplaStatePair (tIplaUnrescale N (z₀ ω)) i := rfl
    simp_rw [hV0]
    exact ⟨(memLp_two_iff_integrable_sq_norm hasm).mpr hi, hl.trans (le_trans
      (le_add_of_nonneg_right (by dsimp only [R]; positivity))
      (le_mul_of_one_le_right (by dsimp only [C₂, R]; positivity) hD1))⟩
  rcases eq_or_lt_of_le hlam0 with rfl | hlam
  · intro i
    have heq : V n i = V 0 i := funext fun ω ↦ by
      dsimp only [V]; rw [tIplaCIter_lam_zero]; rfl
    exact heq ▸ hv0 i
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let α : ℝ := lam * μ / 4; have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hind_k : ∀ k i, MemLp (V k i) 2 P ∧ ∫ ω, ‖V k i ω‖ ^ 2 ∂P ≤ C₂ * D := by
    intro k; induction k with
    | zero => exact hv0
    | succ k ih =>
      intro i
      let S_k := fun ω ↦ tIplaCIter μ lam N U
        (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) k
      let Δ := fun ω ↦ tIplaCDetPair μ lam N U (S_k ω) i
      let G := fun ω ↦ tIplaCNoisePair lam N i (tIplaBMIncrement (tIplaScaledBM lam B) k ω)
      have hV_eq : V (k + 1) i = fun ω ↦ Δ ω + G ω := funext fun ω ↦ tIplaCIter_succ_pair ..
      have hSk_asm := aestronglyMeasurable_tIplaCIter (μ := μ) U hB hz₀.1 hlam k
      have hΔ_asm : AEStronglyMeasurable Δ P :=
        ((measurable_tIplaCDetPair μ lam N U i).comp_aemeasurable
          hSk_asm.aemeasurable).aestronglyMeasurable
      have hV_sq (j : Fin N) :=
        (memLp_two_iff_integrable_sq_norm (ih j).1.aestronglyMeasurable).mp (ih j).1
      have hΔ_pt (ω : Ω) : ‖Δ ω‖ ^ 2 ≤ c₁ * ‖V k i ω‖ ^ 2 +
          (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖V k j ω‖ ^ 2 +
          2 * lam * (tIplaDissipConst μ U + dθ + dx) := hdrift (S_k ω) i
      have hrhs_int : Integrable (fun ω ↦ c₁ * ‖V k i ω‖ ^ 2 +
          (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖V k j ω‖ ^ 2 +
          2 * lam * (tIplaDissipConst μ U + dθ + dx)) P :=
        (((hV_sq i).const_mul c₁).add
          ((integrable_finsetSum _ fun j _ ↦ hV_sq j).const_mul _)).add (integrable_const _)
      have hΔ_sq : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) P := by
        simpa only [Real.rpow_two] using integrable_norm_rpow_of_le (r := 2) hΔ_asm hrhs_int
          (fun ω ↦ by simpa only [Real.rpow_two] using hΔ_pt ω)
      have hΔ_mem : MemLp Δ 2 P := (memLp_two_iff_integrable_sq_norm hΔ_asm).mpr hΔ_sq
      have hG_mem : MemLp G 2 P :=
        (memLp_tIplaBMIncrement hW k 2 (by simp)).continuousLinearMap_comp
          (tIplaCNoisePairCLM dθ dx N lam i)
      refine ⟨hV_eq ▸ hΔ_mem.add hG_mem, ?_⟩
      have hΔ_ind : IndepFun Δ G P :=
        (indepFun_tIplaCIter_tIplaBMIncrement (μ := μ) U hB hz₀.1 hzB hlam hN k).comp
          (measurable_tIplaCDetPair μ lam N U i)
          (tIplaCNoisePairCLM dθ dx N lam i).continuous.measurable
      obtain ⟨hcr_int, hcr0⟩ := integral_inner_indep_eq_zero hΔ_ind (hΔ_mem.integrable one_le_two)
        (hG_mem.integrable one_le_two) (integral_tIplaCNoisePair_eq_zero hlam hB k i)
      have hG_sq_int := (memLp_two_iff_integrable_sq_norm hG_mem.aestronglyMeasurable).mp hG_mem
      have hΔ_int : ∫ ω, ‖Δ ω‖ ^ 2 ∂P ≤
          (1 - α) * (C₂ * D) + 2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx) := by
        have hm := integral_mono hΔ_sq hrhs_int hΔ_pt
        have hi1 : Integrable (fun ω ↦ c₁ * ‖V k i ω‖ ^ 2) P := (hV_sq i).const_mul c₁
        have hi2 : Integrable (fun ω ↦ (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖V k j ω‖ ^ 2) P :=
          (integrable_finsetSum _ fun j _ ↦ hV_sq j).const_mul _
        have hi3 : Integrable (fun _ : Ω ↦ 2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx)) P :=
          integrable_const _
        rw [integral_add₃ hi1 hi2 hi3, integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hV_sq j, integral_const, smul_eq_mul, probReal_univ,
          one_mul] at hm
        have hsum_le : ∑ j : Fin N, ∫ ω, ‖V k j ω‖ ^ 2 ∂P ≤ (N : ℝ) * (C₂ * D) :=
          (Finset.sum_le_sum fun j _ ↦ (ih j).2).trans_eq (by simp)
        have hmul1 : c₁ * ∫ ω, ‖V k i ω‖ ^ 2 ∂P ≤ c₁ * (C₂ * D) :=
          mul_le_mul_of_nonneg_left (ih i).2 hc1_nn
        have hmul2 : (c₂ / (N : ℝ)) * ∑ j : Fin N, ∫ ω, ‖V k j ω‖ ^ 2 ∂P ≤ c₂ * (C₂ * D) :=
          (mul_le_mul_of_nonneg_left hsum_le (div_nonneg hc2_nn (Nat.cast_nonneg N))).trans_eq
            (by field_simp [hN0])
        have hmul3 : (c₁ + c₂) * (C₂ * D) ≤ (1 - α) * (C₂ * D) :=
          mul_le_mul_of_nonneg_right hc_sum (by dsimp only [C₂, R, D]; positivity)
        linarith
      simp_rw [fun ω ↦ (by rw [hV_eq, norm_add_sq_real] :
        ‖V (k + 1) i ω‖ ^ 2 = ‖Δ ω‖ ^ 2 + 2 * ⟪Δ ω, G ω⟫_ℝ + ‖G ω‖ ^ 2)]
      rw [integral_add₃ hΔ_sq (hcr_int.const_mul 2) hG_sq_int, integral_const_mul, hcr0, mul_zero,
        add_zero]
      have hG_sq := integral_norm_sq_tIplaCNoisePair_le (dθ := dθ) (dx := dx) hN hlam hB k i
      have h_add : 2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx) + 2 * lam * ((dθ : ℝ) + dx) ≤
          α * (R * D) := by
        have : (0 : ℝ) ≤ (dθ : ℝ) + dx := by positivity
        dsimp only [α, R, D]; field_simp [hμ.ne']; nlinarith
      have h1M0 : (1 - α) * (1 + M₀) * D ≤ (1 + M₀) * D :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by linarith))
          (by positivity)
      nlinarith [show (1 - α) * (C₂ * D) + α * (R * D) = (1 - α) * (1 + M₀) * D + R * D by
        dsimp only [C₂]; ring]
  exact hind_k n

/-- Lemma 5 (`\label{lemma4}`, Erratum 5 repair) under `HasCoordDissipativity`: uniform-in-`N` `L²`
particle bound for `tIPLAc` (`0 ≤ lam < 1 / (4 * μ)`). -/
theorem lemma5_tIPLAc_coordDissip_sq_moment {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k i ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) k) i
    MemLp (V n i) 2 P ∧ ∫ ω, ‖V n i ω‖ ^ 2 ∂P ≤
      (1 + M₀ + (16 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (dθ : ℝ) + dx) := by
  obtain ⟨hc1, hc2, _, hcsum, hμlam⟩ := coord_drift_params hU.1 hlam0 hlam
  exact lemma5_tIPLAc_sq_moment_core hN hU.1 hlam0 hμlam hc1 hc2 hcsum
    (fun s j ↦ by simpa only [zero_div, zero_mul, add_zero] using
      norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity hN hlam0 hlam hU s j)
    (by linarith) hz₀ hB hzB n i

/-- Lemma 5 (`\label{lemma4}`, Erratum 5 repair) under `HasCoupledCoordDissipativity`
(`0 ≤ lam < 1 / (8 * μ)`). -/
theorem lemma5_tIPLAc_coupledCoordDissip_sq_moment {μ ρ lam ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(d, d) := fun k i ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) k) i
    MemLp (V n i) 2 P ∧ ∫ ω, ‖V n i ω‖ ^ 2 ∂P ≤
      (1 + M₀ + (16 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (d : ℝ) + d) := by
  obtain ⟨hc1, hc2, _, hcsum, hμlam⟩ := coupled_drift_params hU.1 hU.2.1 hU.2.2.1 hlam0 hlam
  exact lemma5_tIPLAc_sq_moment_core hN hU.1 hlam0 hμlam hc1 hc2 hcsum
    (fun s j ↦ norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity hN hlam0 hU s j)
    (by linarith) hz₀ hB hzB n i

end LemmaFive

/-! ### Part 4: Lemma 6 for all real `1 ≤ q ≤ 2 * (ℓ + 1)` -/

section LemmaSix

variable {dθ dx d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Core Taylor-Young step constant for the `2 * q`-th `tIPLAc` moment (`q > 1`). -/
def tIplaCRpowCoreConst (q μ b : ℝ) : ℝ :=
  let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1); let γ := μ / (8 * Kq * (1 - 1 / q))
  let Cb := (8 / μ) ^ (q - 1) * (2 * (b + 1)) ^ q
  let CG := (Kq / q * γ ^ (-(q - 1)) + Kq * (1 / (4 * μ)) ^ (q - 1)) * (2 * (2 * q - 1)) ^ q
  (8 / μ) * (2 * Cb + CG)

/-- Monotonicity of `tIplaCRpowCoreConst` in `b`. -/
theorem tIplaCRpowCoreConst_mono_b {q μ b₁ b₂ : ℝ} (hq : 0 ≤ q) (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : tIplaCRpowCoreConst q μ b₁ ≤ tIplaCRpowCoreConst q μ b₂ := by
  dsimp only [tIplaCRpowCoreConst]; gcongr

/-- Explicit `(N, n, lam, dθ, dx)`-independent constant for the `2 * q`-th `tIPLAc` moment. -/
def tIplaCMomentConst (q μ b M₀ : ℝ) : ℝ :=
  1 + M₀ + max ((16 / μ) * (b + 1)) (tIplaCRpowCoreConst q μ b)

/-- `1 ≤ tIplaCMomentConst q μ b M₀` whenever `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem one_le_tIplaCMomentConst {q μ b M₀ : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    1 ≤ tIplaCMomentConst q μ b M₀ :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right hM₀) (le_max_of_le_left (by positivity))

/-- Nonnegativity of `tIplaCMomentConst` whenever `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem tIplaCMomentConst_nonneg {q μ b M₀ : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    0 ≤ tIplaCMomentConst q μ b M₀ := zero_le_one.trans (one_le_tIplaCMomentConst hμ hb hM₀)

/-- Monotonicity of `tIplaCMomentConst` in `b`. -/
theorem tIplaCMomentConst_mono_b {q μ b₁ b₂ M₀ : ℝ} (hq : 0 ≤ q) (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : tIplaCMomentConst q μ b₁ M₀ ≤ tIplaCMomentConst q μ b₂ M₀ := by
  dsimp only [tIplaCMomentConst]
  exact add_le_add le_rfl (max_le_max (by gcongr) (tIplaCRpowCoreConst_mono_b hq hμ hb1 hb))

/-- Explicit `(N, n, lam, dθ, dx)`-independent constant for the `4 * ℓ`-th `tIPLAc` moment. -/
def tIplaCFourellConst (ℓ μ b M₀ : ℝ) : ℝ :=
  max (1 + M₀ + (16 / μ) * (b + 1)) (tIplaCMomentConst (2 * ℓ) μ b M₀)

/-- `1 ≤ tIplaCFourellConst ℓ μ b M₀` whenever `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem one_le_tIplaCFourellConst {ℓ μ b M₀ : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    1 ≤ tIplaCFourellConst ℓ μ b M₀ :=
  le_max_of_le_left (by linarith [show 0 ≤ (16 / μ) * (b + 1) by positivity])

/-- Nonnegativity of `tIplaCFourellConst` whenever `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem tIplaCFourellConst_nonneg {ℓ μ b M₀ : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    0 ≤ tIplaCFourellConst ℓ μ b M₀ := zero_le_one.trans (one_le_tIplaCFourellConst hμ hb hM₀)

/-- Monotonicity of `tIplaCFourellConst` in `b`. -/
theorem tIplaCFourellConst_mono_b {ℓ μ b₁ b₂ M₀ : ℝ} (hℓ : 0 ≤ ℓ) (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : tIplaCFourellConst ℓ μ b₁ M₀ ≤ tIplaCFourellConst ℓ μ b₂ M₀ :=
  max_le_max (by gcongr) (tIplaCMomentConst_mono_b (by linarith) hμ hb1 hb)

private lemma rpow_mean_le_mean_rpow_coord {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q)
    (f : Fin N → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ((N : ℝ)⁻¹ * ∑ j : Fin N, f j) ^ q ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, f j ^ q := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simpa only [← Finset.mul_sum] using Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin N ↦ (N : ℝ)⁻¹) f (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, mul_inv_cancel₀ hN0]) (fun j _ ↦ hf j) hq

private lemma hilbert_rpow_young_step_coord_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {q α δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hKq_δ : q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) * (1 - 1 / q) * δ = α / 2) (Δ G : H) :
    ‖Δ + G‖ ^ (2 * q) ≤ (1 + α / 2) * ‖Δ‖ ^ (2 * q) + ⟪(2 * q * ‖Δ‖ ^ (2 * (q - 1))) • Δ, G⟫_ℝ +
      (q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) * (1 / q) * δ ^ (-(q - 1)) +
        q * (2 * q - 1) * (4 : ℝ) ^ (q - 1)) * ‖G‖ ^ (2 * q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1)
  have h2q1 : 0 < 2 * q - 1 := by linarith
  have htay := hilbert_add_rpow_two_mul_le Δ G hq.le
  have hyng := rpow_sub_one_div_mul_le hq hδ
    (Real.rpow_nonneg (norm_nonneg Δ) (2 * q)) (sq_nonneg ‖G‖)
  rw [← Real.rpow_mul (norm_nonneg Δ), show 2 * q * ((q - 1) / q) = 2 * (q - 1) by
    field_simp [hq0.ne'], sq_rpow (norm_nonneg G)] at hyng
  have hmy := mul_le_mul_of_nonneg_left hyng (by dsimp [Kq]; positivity : 0 ≤ Kq)
  have hV : ⟪(2 * q * ‖Δ‖ ^ (2 * (q - 1))) • Δ, G⟫_ℝ = 2 * q * ‖Δ‖ ^ (2 * (q - 1)) * ⟪Δ, G⟫_ℝ := by
    rw [inner_smul_left, conj_trivial]
  change _ ≤ _ + Kq * (‖Δ‖ ^ (2 * (q - 1)) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q)) at htay
  have htot : ‖Δ + G‖ ^ (2 * q) ≤ ‖Δ‖ ^ (2 * q) + ⟪(2 * q * ‖Δ‖ ^ (2 * (q - 1))) • Δ, G⟫_ℝ +
      (Kq * ((1 - 1 / q) * δ * ‖Δ‖ ^ (2 * q) + (1 / q) * δ ^ (-(q - 1)) * ‖G‖ ^ (2 * q)) +
        Kq * ‖G‖ ^ (2 * q)) := by rw [hV]; linarith
  refine htot.trans_eq ?_; change _ = _ + _ + (Kq * (1 / q) * δ ^ (-(q - 1)) + Kq) * ‖G‖ ^ (2 * q)
  rw [← show Kq * (1 - 1 / q) * δ = α / 2 from hKq_δ]; ring

private lemma lemma6_succ_step {μ lam M₀ q c₁ c₂ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hlam : 0 < lam) (hlam_μ : lam * μ < 1 / 4)
    (hc1_nn : 0 ≤ c₁) (hc2_nn : 0 ≤ c₂) (hc_pos : 0 < c₁ + c₂)
    (hc_sum : c₁ + c₂ ≤ 1 - lam * μ / 4)
    (hdrift : ∀ (s : tState(dθ, dx, N)) (i : Fin N), ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      c₁ * ‖tIplaStatePair s i‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 +
        2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx))
    (hq1_lt : 1 < q) {z₀ : Ω → tState(dθ, dx, N)} (hz₀_asm : AEStronglyMeasurable z₀ P)
    (hM0 : 0 ≤ M₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (k : ℕ) (j : Fin N)
    (ih : ∀ m : Fin N,
      Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ k m ω‖ ^ (2 * q)) P ∧
        ∫ ω, ‖tIplaCPair μ lam N U B z₀ k m ω‖ ^ (2 * q) ∂P ≤
          (1 + M₀ + tIplaCRpowCoreConst q μ (tIplaDissipConst μ U)) *
            (1 + (dθ : ℝ) + dx) ^ q) :
    Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ (k + 1) j ω‖ ^ (2 * q)) P ∧
      ∫ ω, ‖tIplaCPair μ lam N U B z₀ (k + 1) j ω‖ ^ (2 * q) ∂P ≤
        (1 + M₀ + tIplaCRpowCoreConst q μ (tIplaDissipConst μ U)) *
          (1 + (dθ : ℝ) + dx) ^ q := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hq0 : 0 < q := zero_lt_one.trans hq1_lt
  have h1q_pos : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq1_lt)
  have h2q1_pos : 0 < 2 * q - 1 := by linarith
  let b := tIplaDissipConst μ U; let D := 1 + (dθ : ℝ) + dx
  let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1); let γ := μ / (8 * Kq * (1 - 1 / q))
  let Cb := (8 / μ) ^ (q - 1) * (2 * (b + 1)) ^ q
  let CG := (Kq / q * γ ^ (-(q - 1)) + Kq * (1 / (4 * μ)) ^ (q - 1)) * (2 * (2 * q - 1)) ^ q
  let Rq := tIplaCRpowCoreConst q μ b; let M := 1 + M₀ + Rq
  have hKq_pos : 0 < Kq := by dsimp [Kq]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hRq_eq : Rq = (8 / μ) * (2 * Cb + CG) := rfl
  let α : ℝ := lam * μ / 4
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  let S_k := fun ω ↦ tIplaCIter μ lam N U
    (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k
  let V_k : Fin N → Ω → tPair(dθ, dx) := fun m ω ↦ tIplaCPair μ lam N U B z₀ k m ω
  let Δ := fun ω ↦ tIplaCDetPair μ lam N U (S_k ω) j
  let G := fun ω ↦ tIplaCNoisePair lam N j (tIplaBMIncrement (tIplaScaledBM lam B) k ω)
  have hV_eq : tIplaCPair μ lam N U B z₀ (k + 1) j = fun ω ↦ Δ ω + G ω :=
    funext fun ω ↦ tIplaCIter_succ_pair ..
  have hSk_asm := aestronglyMeasurable_tIplaCIter (μ := μ) U hB hz₀_asm hlam k
  have hΔ_asm : AEStronglyMeasurable Δ P :=
    ((measurable_tIplaCDetPair μ lam N U j).comp_aemeasurable
      hSk_asm.aemeasurable).aestronglyMeasurable
  let c := c₁ + c₂
  let A : Ω → ℝ := fun ω ↦ (c₁ / c) * ‖V_k j ω‖ ^ 2 +
    (c₂ / c) * ((N : ℝ)⁻¹ * ∑ m : Fin N, ‖V_k m ω‖ ^ 2)
  let B_r : Ω → ℝ := fun ω ↦ (c₁ / c) * ‖V_k j ω‖ ^ (2 * q) +
    (c₂ / c) * ((N : ℝ)⁻¹ * ∑ m : Fin N, ‖V_k m ω‖ ^ (2 * q))
  have hB_r_int : Integrable B_r P :=
    ((ih j).1.const_mul _).add (((integrable_finsetSum _ fun m _ ↦ (ih m).1).const_mul
      _).const_mul _)
  have hA_rpow (ω : Ω) : A ω ^ q ≤ B_r ω := by
    have hc_eq : c₁ / c + c₂ / c = 1 := by dsimp [c]; field_simp [hc_pos.ne']
    have hconv := (convexOn_rpow hq1_lt.le).2 (x := ‖V_k j ω‖ ^ 2)
      (y := (N : ℝ)⁻¹ * ∑ m : Fin N, ‖V_k m ω‖ ^ 2) (mem_Ici.mpr (sq_nonneg _))
      (mem_Ici.mpr (by positivity))
      (div_nonneg hc1_nn hc_pos.le) (div_nonneg hc2_nn hc_pos.le) hc_eq
    simp only [smul_eq_mul] at hconv
    have hmean := rpow_mean_le_mean_rpow_coord hN hq1_lt.le
      (fun m ↦ ‖V_k m ω‖ ^ 2) (fun _ ↦ sq_nonneg _)
    simp_rw [sq_rpow (norm_nonneg _)] at hconv hmean
    exact hconv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean
      (div_nonneg hc2_nn hc_pos.le)))
  have hΔ_pt (ω : Ω) : ‖Δ ω‖ ^ (2 * q) ≤ (1 - α) * B_r ω + lam * Cb * D ^ q := by
    have hA_nn : 0 ≤ A ω := by
      dsimp [A]; exact add_nonneg (mul_nonneg (div_nonneg hc1_nn hc_pos.le) (sq_nonneg _))
        (mul_nonneg (div_nonneg hc2_nn hc_pos.le) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hsq_le : ‖Δ ω‖ ^ 2 ≤ (1 - α) * A ω + 2 * lam * (b + 1) * D := by
      have hd0 := hdrift (S_k ω) j
      have hCA : c₁ * ‖V_k j ω‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ m : Fin N, ‖V_k m ω‖ ^ 2 = c * A ω := by
        dsimp [A, c]; field_simp [hc_pos.ne', hN0]
      have hcA : c * A ω ≤ (1 - α) * A ω := mul_le_mul_of_nonneg_right hc_sum hA_nn
      have hbd : b + (dθ : ℝ) + dx ≤ (b + 1) * D := by
        dsimp [b, D]; nlinarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity]
      have hd_le : 2 * lam * (b + (dθ : ℝ) + dx) ≤ 2 * lam * (b + 1) * D := by nlinarith [hlam.le]
      change ‖Δ ω‖ ^ 2 ≤ c₁ * ‖V_k j ω‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ m : Fin N, ‖V_k m ω‖ ^ 2 +
        2 * lam * (b + (dθ : ℝ) + dx) at hd0
      linarith
    have hr1 := Real.rpow_le_rpow (sq_nonneg _) hsq_le hq0.le
    rw [sq_rpow (norm_nonneg _)] at hr1
    have hr2 := rpow_one_sub_add_le hα0 hα1 hA_nn (by positivity : 0 ≤ 2 * lam * (b + 1) * D)
      hq1_lt.le
    have hcoef : (2 / α) ^ (q - 1) * (2 * lam * (b + 1) * D) ^ q = lam * Cb * D ^ q := by
      have h2a : 2 / α = (8 / μ) * lam⁻¹ := by
        dsimp [α]; field_simp [hμ.ne', hlam.ne']; norm_num
      rw [h2a, show 2 * lam * (b + 1) * D = lam * (2 * (b + 1)) * D by ring,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hlam.le),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hlam.le (by positivity), Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
      have hlq : lam ^ (-(q - 1)) * lam ^ q = lam := by
        rw [← Real.rpow_add hlam, show -(q - 1) + q = 1 by ring, Real.rpow_one]
      dsimp [Cb]; linear_combination ((8 / μ) ^ (q - 1) * (2 * (b + 1)) ^ q * D ^ q) * hlq
    rw [hcoef] at hr2
    have hbr := mul_le_mul_of_nonneg_left (hA_rpow ω) (sub_nonneg.mpr hα1)
    exact hr1.trans (hr2.trans (by linarith))
  have hΔ_int : Integrable (fun ω ↦ ‖Δ ω‖ ^ (2 * q)) P := integrable_norm_rpow_of_le hΔ_asm
    ((hB_r_int.const_mul (1 - α)).add (integrable_const _)) hΔ_pt
  let δ := lam * γ; let CG_lam := Kq * (1 / q) * δ ^ (-(q - 1)) + Kq
  have hKq_δ : Kq * (1 - 1 / q) * δ = α / 2 := by
    dsimp [δ, γ, α]; field_simp [hKq_pos.ne', h1q_pos.ne']; norm_num
  let fW : tPair(dθ, dx) → tPair(dθ, dx) := fun v ↦ (2 * q * ‖v‖ ^ (2 * (q - 1))) • v
  have hfW_meas : Measurable fW :=
    ((measurable_norm.pow_const (2 * (q - 1))).const_mul (2 * q)).smul measurable_id
  let Wn : Ω → tPair(dθ, dx) := fun ω ↦ fW (Δ ω)
  have hWn_asm : AEStronglyMeasurable Wn P :=
    (hfW_meas.comp_aemeasurable hΔ_asm.aemeasurable).aestronglyMeasurable
  have hWn_int : Integrable Wn P := by
    refine ((integrable_const (1 : ℝ)).add hΔ_int |>.const_mul (2 * q)).mono' hWn_asm
      (.of_forall fun ω ↦ ?_)
    have hn : ‖Wn ω‖ = 2 * q * ‖Δ ω‖ ^ (2 * q - 1) := by
      dsimp [Wn, fW]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]; congr 1
      by_cases h0 : ‖Δ ω‖ = 0
      · rw [h0, Real.zero_rpow (by linarith), mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one h0]; congr 1; ring
    rw [hn]; exact mul_le_mul_of_nonneg_left
      (rpow_le_one_add_rpow (norm_nonneg _) (by linarith) (by linarith)) (by positivity)
  have hG_mem : MemLp G 2 P :=
    (memLp_tIplaBMIncrement hW k 2 (by simp)).continuousLinearMap_comp
      (tIplaCNoisePairCLM dθ dx N lam j)
  have hWn_ind : IndepFun Wn G P :=
    (indepFun_tIplaCIter_tIplaBMIncrement (μ := μ) U hB hz₀_asm hzB hlam hN k).comp
      (hfW_meas.comp (measurable_tIplaCDetPair μ lam N U j))
      (tIplaCNoisePairCLM dθ dx N lam j).continuous.measurable
  obtain ⟨hcr_int, hcr0⟩ := integral_inner_indep_eq_zero hWn_ind hWn_int
    (hG_mem.integrable one_le_two) (integral_tIplaCNoisePair_eq_zero hlam hB k j)
  obtain ⟨hG_int, hG_bd⟩ := integral_norm_rpow_tIplaCNoisePair_le hN hlam hq0 hB k j
  have hpt (ω : Ω) : ‖tIplaCPair μ lam N U B z₀ (k + 1) j ω‖ ^ (2 * q) ≤
      (1 + α / 2) * ‖Δ ω‖ ^ (2 * q) + ⟪Wn ω, G ω⟫_ℝ + CG_lam * ‖G ω‖ ^ (2 * q) := by
    rw [hV_eq]; exact hilbert_rpow_young_step_coord_le hq1_lt (mul_pos hlam hγ_pos) hKq_δ (Δ ω)
      (G ω)
  have hrhs_int : Integrable (fun ω ↦
      (1 + α / 2) * ‖Δ ω‖ ^ (2 * q) + ⟪Wn ω, G ω⟫_ℝ + CG_lam * ‖G ω‖ ^ (2 * q)) P :=
    ((hΔ_int.const_mul (1 + α / 2)).add hcr_int).add (hG_int.const_mul CG_lam)
  have hV1_asm : AEStronglyMeasurable (tIplaCPair μ lam N U B z₀ (k + 1) j) P :=
    hV_eq ▸ hΔ_asm.add hG_mem.aestronglyMeasurable
  have hV1_int : Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ (k + 1) j ω‖ ^ (2 * q)) P :=
    integrable_norm_rpow_of_le hV1_asm hrhs_int hpt
  refine ⟨hV1_int, ?_⟩
  have hm := integral_mono hV1_int hrhs_int hpt
  rw [integral_add₃ (hΔ_int.const_mul _) hcr_int (hG_int.const_mul _),
    integral_const_mul, integral_const_mul, hcr0, add_zero] at hm
  have hB_r_le : ∫ ω, B_r ω ∂P ≤ M * D ^ q := by
    have hsum_le : ∑ m : Fin N, ∫ ω, ‖V_k m ω‖ ^ (2 * q) ∂P ≤ (N : ℝ) * (M * D ^ q) :=
      (Finset.sum_le_sum fun m _ ↦ (ih m).2).trans_eq (by dsimp [M, Rq, b, D]; simp)
    have hm1 : (c₁ / c) * ∫ ω, ‖V_k j ω‖ ^ (2 * q) ∂P ≤ (c₁ / c) * (M * D ^ q) :=
      mul_le_mul_of_nonneg_left (ih j).2 (div_nonneg hc1_nn hc_pos.le)
    have hm2 : (c₂ / c) * ((N : ℝ)⁻¹ * ∑ m : Fin N, ∫ ω, ‖V_k m ω‖ ^ (2 * q) ∂P) ≤
        (c₂ / c) * (M * D ^ q) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by field_simp [hN0])) (div_nonneg hc2_nn hc_pos.le)
    have heq : ∫ ω, B_r ω ∂P = (c₁ / c) * ∫ ω, ‖V_k j ω‖ ^ (2 * q) ∂P +
        (c₂ / c) * ((N : ℝ)⁻¹ * ∑ m : Fin N, ∫ ω, ‖V_k m ω‖ ^ (2 * q) ∂P) := by
      dsimp [B_r]; rw [integral_add ((ih j).1.const_mul _) (((integrable_finsetSum _ fun m _ ↦
        (ih m).1).const_mul _).const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun m _ ↦ (ih m).1]
    have hc_eq : (c₁ / c) * (M * D ^ q) + (c₂ / c) * (M * D ^ q) = M * D ^ q := by
      dsimp [c]; field_simp [hc_pos.ne']
    linarith
  have hΔ_int_le : ∫ ω, ‖Δ ω‖ ^ (2 * q) ∂P ≤ (1 - α) * (M * D ^ q) + lam * Cb * D ^ q :=
    (integral_le_mul_add_const hΔ_int hB_r_int hΔ_pt).trans
      (by linarith [mul_le_mul_of_nonneg_left hB_r_le (sub_nonneg.mpr hα1)])
  have hδ_neg : CG_lam = lam ^ (-(q - 1)) * (Kq / q * γ ^ (-(q - 1)) + Kq * lam ^ (q - 1)) := by
    dsimp [CG_lam, δ]; rw [Real.mul_rpow hlam.le hγ_pos.le]
    have hl : lam ^ (-(q - 1)) * lam ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
    linear_combination -Kq * hl
  have hlam_ub : lam ≤ 1 / (4 * μ) :=
    ((lt_div_iff₀ (by positivity : 0 < 4 * μ)).mpr (by linarith)).le
  have hlam_pow := Real.rpow_le_rpow hlam.le hlam_ub (by linarith : 0 ≤ q - 1)
  have hd_pow := Real.rpow_le_rpow (by positivity : 0 ≤ (dθ : ℝ) + dx)
    (by dsimp [D]; linarith : (dθ : ℝ) + dx ≤ D) hq0.le
  have hpow : lam ^ (-(q - 1)) * lam ^ q = lam := by
    rw [← Real.rpow_add hlam, show -(q - 1) + q = 1 by ring, Real.rpow_one]
  have hG_bd' : ∫ ω, ‖G ω‖ ^ (2 * q) ∂P ≤ (2 * (2 * q - 1)) ^ q * lam ^ q * D ^ q := by
    have hfac : (2 * q - 1) ^ q * (2 * lam * ((dθ : ℝ) + dx)) ^ q =
        (2 * (2 * q - 1)) ^ q * lam ^ q * ((dθ : ℝ) + dx) ^ q := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * lam) (by positivity),
        Real.mul_rpow zero_le_two hlam.le,
        Real.mul_rpow zero_le_two (by positivity)]; ring
    rw [max_eq_right (by linarith : 1 ≤ 2 * q - 1), hfac] at hG_bd
    exact hG_bd.trans (mul_le_mul_of_nonneg_left hd_pow (by positivity))
  have hCG_le : CG_lam * ∫ ω, ‖G ω‖ ^ (2 * q) ∂P ≤ lam * CG * D ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hG_bd' (by dsimp [CG_lam, δ]; positivity : 0 ≤ CG_lam)
    have h2 : CG_lam * ((2 * (2 * q - 1)) ^ q * lam ^ q * D ^ q) =
        lam * ((Kq / q * γ ^ (-(q - 1)) + Kq * lam ^ (q - 1)) * (2 * (2 * q - 1)) ^ q) * D ^ q := by
      rw [hδ_neg]; linear_combination
        ((Kq / q * γ ^ (-(q - 1)) + Kq * lam ^ (q - 1)) * (2 * (2 * q - 1)) ^ q * D ^ q) * hpow
    have h3 : (Kq / q * γ ^ (-(q - 1)) + Kq * lam ^ (q - 1)) * (2 * (2 * q - 1)) ^ q ≤ CG :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlam_pow hKq_pos.le))
        (by positivity)
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 hlam.le) (by dsimp [D]; positivity)))
  have hcontr : (1 + α / 2) * (1 - α) ≤ 1 - α / 2 := by
    have h_eq : (1 - α / 2) - (1 + α / 2) * (1 - α) = α ^ 2 / 2 := by ring
    have h_nn : 0 ≤ α ^ 2 / 2 := div_nonneg (sq_nonneg α) zero_le_two
    linarith
  have hM_eq : lam * (2 * Cb + CG) = (α / 2) * Rq := by
    rw [hRq_eq]; dsimp [α]; field_simp [hμ.ne']; ring
  have hΔ_tot : (1 + α / 2) * ∫ ω, ‖Δ ω‖ ^ (2 * q) ∂P ≤
      (1 - α / 2) * (M * D ^ q) + lam * (2 * Cb) * D ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_int_le (by linarith : 0 ≤ 1 + α / 2)
    have h2 : (1 + α / 2) * ((1 - α) * (M * D ^ q)) ≤ (1 - α / 2) * (M * D ^ q) := by
      have hCG_nn : 0 ≤ CG := mul_nonneg (add_nonneg (mul_nonneg (div_nonneg hKq_pos.le hq0.le)
          (Real.rpow_nonneg hγ_pos.le _))
          (mul_nonneg hKq_pos.le (Real.rpow_nonneg (by positivity) _)))
        (Real.rpow_nonneg (by linarith) _)
      have hCb_nn : 0 ≤ Cb := by dsimp [Cb]; positivity
      have hRq_nn : 0 ≤ Rq := by rw [hRq_eq]; positivity
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcontr
        (mul_nonneg (by dsimp [M]; positivity) (by dsimp [D]; positivity))
    have h3 : (1 + α / 2) * (lam * Cb * D ^ q) ≤ lam * (2 * Cb) * D ^ q :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 + α / 2 ≤ 2)
        (by dsimp [Cb, D]; positivity)).trans_eq (by ring)
    linarith
  have hrec : ∫ ω, ‖tIplaCPair μ lam N U B z₀ (k + 1) j ω‖ ^ (2 * q) ∂P ≤
      ((1 - α / 2) * M + (α / 2) * Rq) * D ^ q :=
    (hm.trans (add_le_add hΔ_tot hCG_le)).trans_eq (by
      calc (1 - α / 2) * (M * D ^ q) + lam * (2 * Cb) * D ^ q + lam * CG * D ^ q
          = ((1 - α / 2) * M + lam * (2 * Cb + CG)) * D ^ q := by ring
        _ = ((1 - α / 2) * M + (α / 2) * Rq) * D ^ q := by rw [hM_eq])
  have hM_comb : (1 - α / 2) * M + (α / 2) * Rq ≤ M := by
    have : 0 ≤ (α / 2) * (1 + M₀) := by positivity
    dsimp [M]; linarith
  exact hrec.trans (mul_le_mul_of_nonneg_right hM_comb (by dsimp [D]; positivity))

private lemma lemma6_tIPLAc_rpow_moment_core
    {μ lam ℓ M₀ q c₁ c₂ : ℝ} {U : tPair(dθ, dx) → ℝ} (hN : 0 < N) (hμ : 0 < μ) (hlam0 : 0 ≤ lam)
    (hlam_μ : lam * μ < 1 / 4) (hc1_nn : 0 ≤ c₁) (hc2_nn : 0 ≤ c₂) (hc_pos : 0 < c₁ + c₂)
    (hc_sum : c₁ + c₂ ≤ 1 - lam * μ / 4)
    (hdrift : ∀ (s : tState(dθ, dx, N)) (i : Fin N), ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      c₁ * ‖tIplaStatePair s i‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 +
        2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx))
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * (ℓ + 1)) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (2 * q)) P ∧
      ∫ ω, ‖V n i ω‖ ^ (2 * q) ∂P ≤
        tIplaCMomentConst q μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ q := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM0 : 0 ≤ M₀ := hz₀.2.1
  have hD1 : 1 ≤ 1 + (dθ : ℝ) + dx := by linarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity]
  let b := tIplaDissipConst μ U; let D := 1 + (dθ : ℝ) + dx
  intro V
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · obtain ⟨hmem, hle⟩ := lemma5_tIPLAc_sq_moment_core hN hμ hlam0 hlam_μ hc1_nn hc2_nn hc_sum
      hdrift (by linarith) hz₀ hB hzB n i
    dsimp only at hmem hle
    have hint : Integrable (fun ω ↦ ‖V n i ω‖ ^ (2 * (1 : ℝ))) P := by
      dsimp only [V]
      simpa using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hC_le : 1 + M₀ + (16 / μ) * (b + 1) ≤ tIplaCMomentConst 1 μ b M₀ := by
      dsimp [tIplaCMomentConst]; exact add_le_add le_rfl (le_max_left _ _)
    refine ⟨hint, ?_⟩
    dsimp only [V]
    simpa only [mul_one, Real.rpow_one, Real.rpow_two] using
      hle.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hq0 : 0 < q := zero_lt_one.trans hq1_lt
  have hDq_ge : 1 ≤ D ^ q := Real.one_le_rpow hD1 hq0.le
  let Rq := tIplaCRpowCoreConst q μ b; let M := 1 + M₀ + Rq
  have hRq_nn : 0 ≤ Rq := by
    have h1q : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq1_lt)
    have h2q1 : 0 < 2 * q - 1 := by linarith
    dsimp [Rq, tIplaCRpowCoreConst]; positivity
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hv0 (j : Fin N) : Integrable (fun ω ↦ ‖V 0 j ω‖ ^ (2 * q)) P ∧
      ∫ ω, ‖V 0 j ω‖ ^ (2 * q) ∂P ≤ M * D ^ q := by
    obtain ⟨hi, hl⟩ := v0_rpow_moment_le hz₀ (r := 2 * q) (by positivity) (by linarith) j
    have hV0 (ω : Ω) : V 0 j ω = tIplaStatePair (tIplaUnrescale N (z₀ ω)) j := by
      dsimp only [V]; rw [tIplaCIter_zero]
    simp_rw [hV0]
    exact ⟨hi, hl.trans
      ((le_add_of_nonneg_right hRq_nn).trans (le_mul_of_one_le_right hM_nn hDq_ge))⟩
  rcases eq_or_lt_of_le hlam0 with rfl | hlam
  · have hVn : V n i = V 0 i := funext fun ω ↦ by dsimp only [V]; rw [tIplaCIter_lam_zero]; rfl
    rw [hVn]; exact ⟨(hv0 i).1, (hv0 i).2.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le_max_right _ _)) (by positivity))⟩
  have hind : ∀ k j, Integrable (fun ω ↦ ‖V k j ω‖ ^ (2 * q)) P ∧
      ∫ ω, ‖V k j ω‖ ^ (2 * q) ∂P ≤ M * D ^ q := by
    intro k; induction k with
    | zero => exact hv0
    | succ k ih =>
      intro j
      exact lemma6_succ_step hN hμ hlam hlam_μ hc1_nn hc2_nn hc_pos hc_sum hdrift hq1_lt
        hz₀.1 hM0 hB hzB k j ih
  exact ⟨(hind n i).1, (hind n i).2.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (le_max_right _ _)) (by positivity))⟩

/-- Lemma 6 (`\label{lemma6}`, Errata 4–5) under `HasCoordDissipativity`: uniform-in-`(N, n, lam)`
`2 * q`-th particle moment bound for `tIPLAc` across **all real** `1 ≤ q ≤ 2 * (ℓ + 1)`
(`0 ≤ lam < 1 / (4 * μ)`). -/
theorem lemma6_tIPLAc_coordDissip_rpow_moment {μ lam ℓ M₀ q : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * (ℓ + 1)) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (2 * q)) P ∧ ∫ ω, ‖V n i ω‖ ^ (2 * q) ∂P ≤
      tIplaCMomentConst q μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ q := by
  obtain ⟨hc1, hc2, hcpos, hcsum, hμlam⟩ := coord_drift_params hU.1 hlam0 hlam
  exact lemma6_tIPLAc_rpow_moment_core hN hU.1 hlam0 hμlam hc1 hc2 hcpos hcsum
    (fun s j ↦ by simpa only [zero_div, zero_mul, add_zero] using
      norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity hN hlam0 hlam hU s j)
    hq1 hq2 hz₀ hB hzB n i

/-- Lemma 6 (`\label{lemma6}`, Errata 4–5) under `HasCoupledCoordDissipativity`:
uniform-in-`(N, n, lam)` `2 * q`-th particle moment bound across **all real**
`1 ≤ q ≤ 2 * (ℓ + 1)` (`0 ≤ lam < 1 / (8 * μ)`). -/
theorem lemma6_tIPLAc_coupledCoordDissip_rpow_moment {μ ρ lam ℓ M₀ q : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * (ℓ + 1))
    {z₀ : Ω → tState(d, d, N)} (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(d, d, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(d, d) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (2 * q)) P ∧ ∫ ω, ‖V n i ω‖ ^ (2 * q) ∂P ≤
      tIplaCMomentConst q μ (tIplaDissipConst μ U) M₀ * (1 + (d : ℝ) + d) ^ q := by
  obtain ⟨hc1, hc2, hcpos, hcsum, hμlam⟩ := coupled_drift_params hU.1 hU.2.1 hU.2.2.1 hlam0 hlam
  exact lemma6_tIPLAc_rpow_moment_core hN hU.1 hlam0 hμlam hc1 hc2 hcpos hcsum
    (fun s j ↦ norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity hN hlam0 hU s j)
    hq1 hq2 hz₀ hB hzB n i

/-- Lemma 6 specialization at `q = 2 * (ℓ + 1)` (`4 * (ℓ + 1)`-th moment) under `A3-i`. -/
theorem lemma6_tIPLAc_coordDissip_four_add_moment {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (4 * (ℓ + 1))) P ∧ ∫ ω, ‖V n i ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
      tIplaCMomentConst (2 * (ℓ + 1)) μ (tIplaDissipConst μ U) M₀ *
        (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)) := by
  simpa only [show 2 * (2 * (ℓ + 1)) = 4 * (ℓ + 1) by ring] using
    lemma6_tIPLAc_coordDissip_rpow_moment hU hN hlam0 hlam (q := 2 * (ℓ + 1))
      (by linarith) le_rfl hz₀ hB hzB n i

/-- Lemma 6 specialization at `q = 2 * (ℓ + 1)` (`4 * (ℓ + 1)`-th moment) under `A3-ii`. -/
theorem lemma6_tIPLAc_coupledCoordDissip_four_add_moment {μ ρ lam ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(d, d) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (4 * (ℓ + 1))) P ∧ ∫ ω, ‖V n i ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
      tIplaCMomentConst (2 * (ℓ + 1)) μ (tIplaDissipConst μ U) M₀ *
        (1 + (d : ℝ) + d) ^ (2 * (ℓ + 1)) := by
  simpa only [show 2 * (2 * (ℓ + 1)) = 4 * (ℓ + 1) by ring] using
    lemma6_tIPLAc_coupledCoordDissip_rpow_moment hU hN hlam0 hlam (q := 2 * (ℓ + 1))
      (by linarith) le_rfl hz₀ hB hzB n i

private lemma integral_rpow_le_of_memLp_two_coord [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    Integrable (fun ω ↦ ‖f ω‖ ^ r) P ∧ ∫ ω, ‖f ω‖ ^ r ∂P ≤ (∫ ω, ‖f ω‖ ^ 2 ∂P) ^ (r / 2) := by
  have hr_le2 : ENNReal.ofReal r ≤ (2 : ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal hr2
  have hint_r : Integrable (fun ω ↦ ‖f ω‖ ^ r) P := by
    have h1 := (hf.mono_exponent hr_le2).norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h1; exact memLp_one_iff_integrable.mp h1
  refine ⟨hint_r, ?_⟩
  have hto := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le hr_le2)
  have hnorm_eLp {q : ℝ} (hq : 0 < q) (hI : Integrable (fun ω ↦ ‖f ω‖ ^ q) P) :
      (eLpNorm f (ENNReal.ofReal q) P).toReal = (∫ ω, ‖f ω‖ ^ q ∂P) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    have hc : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ q) ∂P := lintegral_congr
      fun ω ↦ by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    rw [hc, ← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have h2_int : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) P := by
    simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [hnorm_eLp hr0 hint_r, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    hnorm_eLp two_pos h2_int] at hto
  have hpow := Real.rpow_le_rpow (by positivity) hto hr0.le
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr0.ne', Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show 1 / 2 * r = r / 2 by ring] at hpow
  simpa [Real.rpow_two] using hpow

private lemma lemma6_four_ell_core {μ lam ℓ M₀ c₁ c₂ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hlam0 : 0 ≤ lam) (hlam_μ : lam * μ < 1 / 4)
    (hc1_nn : 0 ≤ c₁) (hc2_nn : 0 ≤ c₂) (hc_pos : 0 < c₁ + c₂)
    (hc_sum : c₁ + c₂ ≤ 1 - lam * μ / 4)
    (hdrift : ∀ (s : tState(dθ, dx, N)) (i : Fin N), ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      c₁ * ‖tIplaStatePair s i‖ ^ 2 + (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 +
        2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx))
    (hℓ : 0 < ℓ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (4 * ℓ)) P ∧ ∫ ω, ‖V n i ω‖ ^ (4 * ℓ) ∂P ≤
      tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 * ℓ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  intro V
  by_cases hhalf : 1 / 2 ≤ ℓ
  · obtain ⟨hint, hle⟩ := lemma6_tIPLAc_rpow_moment_core hN hμ hlam0 hlam_μ hc1_nn hc2_nn hc_pos
      hc_sum hdrift (q := 2 * ℓ) (by linarith) (by linarith) hz₀ hB hzB n i
    dsimp only at hint hle
    rw [show 2 * (2 * ℓ) = 4 * ℓ by ring] at hint hle
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by positivity) _))⟩
  · have hlt : ℓ < 1 / 2 := lt_of_not_ge hhalf
    obtain ⟨hmem2, hle2⟩ := lemma5_tIPLAc_sq_moment_core hN hμ hlam0 hlam_μ hc1_nn hc2_nn hc_sum
      hdrift (by linarith) hz₀ hB hzB n i
    dsimp only at hmem2 hle2
    obtain ⟨hint4ℓ, hle4ℓ⟩ := integral_rpow_le_of_memLp_two_coord hmem2 (by linarith : 0 < 4 * ℓ)
      (by linarith)
    rw [show (4 * ℓ) / 2 = 2 * ℓ by ring] at hle4ℓ
    refine ⟨hint4ℓ, hle4ℓ.trans ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hle2
      (by linarith)).trans ?_)⟩
    have hb_nn' : 0 ≤ (16 / μ) * (tIplaDissipConst μ U + 1) := by positivity
    rw [Real.mul_rpow (by linarith [hz₀.2.1, hb_nn']) (by positivity)]
    have hge1 : 1 ≤ 1 + M₀ + (16 / μ) * (tIplaDissipConst μ U + 1) := by
      linarith [hz₀.2.1, hb_nn']
    have hr1 := (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : 2 * ℓ ≤ 1)).trans_eq
      (Real.rpow_one _)
    exact mul_le_mul_of_nonneg_right (hr1.trans (le_max_left _ _))
      (Real.rpow_nonneg (by positivity) _)

/-- Lemma 6 specialization at `4 * ℓ` (`ℓ > 0`) under `HasCoordDissipativity`. -/
theorem lemma6_tIPLAc_coordDissip_four_ell_moment {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 < ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(dθ, dx) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (4 * ℓ)) P ∧ ∫ ω, ‖V n i ω‖ ^ (4 * ℓ) ∂P ≤
      tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 * ℓ) := by
  obtain ⟨hc1, hc2, hcpos, hcsum, hμlam⟩ := coord_drift_params hU.1 hlam0 hlam
  exact lemma6_four_ell_core hN hU.1 hlam0 hμlam hc1 hc2 hcpos hcsum
    (fun s j ↦ by simpa only [zero_div, zero_mul, add_zero] using
      norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity hN hlam0 hlam hU s j)
    hℓ hz₀ hB hzB n i

/-- Lemma 6 specialization at `4 * ℓ` (`ℓ > 0`) under `HasCoupledCoordDissipativity`. -/
theorem lemma6_tIPLAc_coupledCoordDissip_four_ell_moment {μ ρ lam ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 < ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    let V : ℕ → Fin N → Ω → tPair(d, d) := fun k j ω ↦ tIplaStatePair (tIplaCIter μ lam N U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale N (z₀ ω)) k) j
    Integrable (fun ω ↦ ‖V n i ω‖ ^ (4 * ℓ)) P ∧ ∫ ω, ‖V n i ω‖ ^ (4 * ℓ) ∂P ≤
      tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (d : ℝ) + d) ^ (2 * ℓ) := by
  obtain ⟨hc1, hc2, hcpos, hcsum, hμlam⟩ := coupled_drift_params hU.1 hU.2.1 hU.2.2.1 hlam0 hlam
  exact lemma6_four_ell_core hN hU.1 hlam0 hμlam hc1 hc2 hcpos hcsum
    (fun s j ↦ norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity hN hlam0 hU s j)
    hℓ hz₀ hB hzB n i

end LemmaSix

end Papers.arxiv_2403_19587

end
end
