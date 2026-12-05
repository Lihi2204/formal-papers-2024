module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import Papers.arxiv_2409_01720.TaylorBall
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tail Jump Bounds and Repaired Lemma 1 Generator Estimate

Formalizes the intermediate big-jump and large-jump upper bounds and Lemma 1 (eq. (22)) from
Sections 3–4 of Victoria Knopova and Yana Mokanu, *On ergodic property of the solution to a
Lévy-driven SDE* (`arXiv:2409.01720`).

## Main declarations

- `Papers.arxiv_2409_01720.integrableOn_radialLyapunov_big_of_ann`,
  `Papers.arxiv_2409_01720.bigGeneratorPart_radialLyapunov_le`:
  Integrability and upper bound $\mathcal{L}^{big} V(x) \le \phi^{big}(x)$.
- `Papers.arxiv_2409_01720.integrableOn_radialLyapunov_large_of_rpow`,
  `Papers.arxiv_2409_01720.largeGeneratorPart_radialLyapunov_le`:
  Integrability and upper bound $\mathcal{L}^{large} V(x) \le \phi^{large}(x)$.
- `Papers.arxiv_2409_01720.lemma1_generator_upper_bound`,
  `Papers.arxiv_2409_01720.lemma1_generator_upper_bound_default`,
  `Papers.arxiv_2409_01720.lemma1_generator_upper_bound_asymptotic`:
  Repaired Lemma 1 generator upper bound with sharp $\frac{p}{2}$ ball coefficient and separate
  asymptotic error factors $C_1(x), C_2(x) \to 1$.

## Formalization Notes

- In Lemma 1 (eq. (22) and proof eq. (35)), the source paper inserts an extra $\frac{1}{2}$ before
  the Taylor remainder integral, producing $\frac{p}{4}$ instead of $\frac{p}{2}$, and merges
  $C_1(x), C_2(x) \to 1$ into a single $(1 + o(1))$ factor. Here we prove the repaired bound with
  $\frac{p}{2}$ and separate $C_1(x), C_2(x) \to 1$.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology

section BigAndLarge

private lemma radialLyapunovBase_nonneg' {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (y : State d) : 0 ≤ φ y :=
  ((isSmoothRadialLyapunovBase_def φ).mp hφ).2.1 y

private lemma radialLyapunovBase_le_norm' {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (y : State d) : φ y ≤ ‖y‖ := by
  have h := ((isSmoothRadialLyapunovBase_def φ).mp hφ).2.2
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact h.2 y hy
  · rw [h.1 y hy]

private lemma continuous_radialLyapunov_base' {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (radialLyapunov φ p) := by
  have hcd := ((isSmoothRadialLyapunovBase_def φ).mp hφ).1
  have heq : radialLyapunov φ p = fun x ↦ 1 + φ x ^ p := funext (radialLyapunov_def φ p)
  rw [heq]
  exact continuous_const.add (hcd.continuous.rpow_const fun _ ↦ Or.inr hp)

private lemma radialLyapunov_sub_le_norm_rpow_sub {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp : 0 ≤ p) {x y : State d} (hx : 1 < ‖x‖) :
    radialLyapunov φ p y - radialLyapunov φ p x ≤ ‖y‖ ^ p - ‖x‖ ^ p := by
  rw [radialLyapunov_def, radialLyapunov_eq_of_one_lt_norm hφ p hx]
  have hrpow : φ y ^ p ≤ ‖y‖ ^ p :=
    Real.rpow_le_rpow (radialLyapunovBase_nonneg' hφ y) (radialLyapunovBase_le_norm' hφ y) hp
  linarith

private lemma bernoulli_rpow_le {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ 1 + t) :
    (1 + t) ^ q ≤ 1 + q * t := by
  have h := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1) ht zero_le_one
    (add_sub_cancel q 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

private lemma radialLyapunov_big_integrand_le {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x h : State d} (hx : 1 < ‖x‖) (hh : ‖h‖ ≤ ‖x‖) :
    radialLyapunov φ p (x + h) - radialLyapunov φ p x - fderiv ℝ (radialLyapunov φ p) x h ≤
      (p / 2) * ‖x‖ ^ (p - 1) * ‖h‖ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hV_sub := radialLyapunov_sub_le_norm_rpow_sub hφ hp0.le (y := x + h) hx
  have hpow_xp : ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 1) := by
    calc ‖x‖ ^ (p - 2) * ‖x‖
        = ‖x‖ ^ (p - 2) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ ((p - 2) + 1) := (Real.rpow_add hnorm_pos _ _).symm
      _ = ‖x‖ ^ (p - 1) := by ring_nf
  have hfd : fderiv ℝ (radialLyapunov φ p) x h =
      p * ‖x‖ ^ (p - 1) * (‖h‖ * angleCos x h) := by
    rw [fderiv_radialLyapunov_of_one_lt_norm hφ p hx h]
    by_cases hh0 : h = 0
    · simp [hh0]
    · rw [angleCos_eq_inner_div hx0 hh0]
      have hh_pos : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh0
      calc p * ‖x‖ ^ (p - 2) * inner ℝ x h
          = p * (‖x‖ ^ (p - 2) * ‖x‖) * (‖h‖ * (inner ℝ x h / (‖x‖ * ‖h‖))) := by
            field_simp [hnorm_pos.ne', hh_pos]
        _ = p * ‖x‖ ^ (p - 1) * (‖h‖ * (inner ℝ x h / (‖x‖ * ‖h‖))) := by rw [hpow_xp]
  by_cases hh0 : h = 0
  · simp [hh0]
  · have hinner : inner ℝ x h = ‖x‖ * ‖h‖ * angleCos x h := by
      rw [angleCos_eq_inner_div hx0 hh0]
      field_simp [hnorm_pos.ne', norm_ne_zero_iff.mpr hh0]
    have hsq_eq : ‖x + h‖ ^ 2 =
        ‖x‖ ^ 2 * (1 + 2 * angleCos x h * (‖h‖ / ‖x‖) + (‖h‖ / ‖x‖) ^ 2) := by
      rw [norm_add_sq_real, hinner]
      field_simp [hnorm_pos.ne']
    have hratio_le : (‖h‖ / ‖x‖) ^ 2 ≤ ‖h‖ / ‖x‖ := by
      have hr0 : 0 ≤ ‖h‖ / ‖x‖ := div_nonneg (norm_nonneg h) hnorm_pos.le
      have hr1 : ‖h‖ / ‖x‖ ≤ 1 := (div_le_one hnorm_pos).mpr hh
      nlinarith
    let t := (1 + 2 * angleCos x h) * (‖h‖ / ‖x‖)
    have hpoly_le :
        1 + 2 * angleCos x h * (‖h‖ / ‖x‖) + (‖h‖ / ‖x‖) ^ 2 ≤ 1 + t := by
      dsimp [t]
      linarith
    have hquad_nonneg : 0 ≤ 1 + 2 * angleCos x h * (‖h‖ / ‖x‖) + (‖h‖ / ‖x‖) ^ 2 := by
      have hdiv : ‖x + h‖ ^ 2 / ‖x‖ ^ 2 =
          1 + 2 * angleCos x h * (‖h‖ / ‖x‖) + (‖h‖ / ‖x‖) ^ 2 := by
        rw [hsq_eq]
        field_simp [hnorm_pos.ne']
      rw [← hdiv]
      positivity
    have ht_nonneg : 0 ≤ 1 + t := le_trans hquad_nonneg hpoly_le
    have hnorm_p : ‖x + h‖ ^ p ≤ ‖x‖ ^ p * (1 + t) ^ (p / 2) := by
      have h2p_eq : (2 : ℝ) * (p / 2) = p := by ring
      have h2p : (‖x + h‖ ^ 2) ^ (p / 2) = ‖x + h‖ ^ p := by
        rw [← Real.rpow_natCast ‖x + h‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          h2p_eq]
      have hxp : (‖x‖ ^ 2) ^ (p / 2) = ‖x‖ ^ p := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat, h2p_eq]
      calc ‖x + h‖ ^ p
          = (‖x + h‖ ^ 2) ^ (p / 2) := h2p.symm
        _ = (‖x‖ ^ 2 * (1 + 2 * angleCos x h * (‖h‖ / ‖x‖) + (‖h‖ / ‖x‖) ^ 2)) ^ (p / 2) := by
            rw [hsq_eq]
        _ ≤ (‖x‖ ^ 2 * (1 + t)) ^ (p / 2) := by
            apply Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) hquad_nonneg)
              (mul_le_mul_of_nonneg_left hpoly_le (sq_nonneg _)) (by linarith)
        _ = (‖x‖ ^ 2) ^ (p / 2) * (1 + t) ^ (p / 2) :=
            Real.mul_rpow (sq_nonneg _) ht_nonneg
        _ = ‖x‖ ^ p * (1 + t) ^ (p / 2) := by rw [hxp]
    have hbern : (1 + t) ^ (p / 2) ≤ 1 + (p / 2) * t :=
      bernoulli_rpow_le (by linarith) (by linarith) ht_nonneg
    have hxp_sub : ‖x‖ ^ p * (‖h‖ / ‖x‖) = ‖x‖ ^ (p - 1) * ‖h‖ := by
      have h1 : ‖x‖ ^ p / ‖x‖ = ‖x‖ ^ (p - 1) := by
        calc ‖x‖ ^ p / ‖x‖
            = ‖x‖ ^ p * ‖x‖ ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
          _ = ‖x‖ ^ (p + -1) := (Real.rpow_add hnorm_pos _ _).symm
          _ = ‖x‖ ^ (p - 1) := by ring_nf
      calc ‖x‖ ^ p * (‖h‖ / ‖x‖)
          = (‖x‖ ^ p / ‖x‖) * ‖h‖ := by ring
        _ = ‖x‖ ^ (p - 1) * ‖h‖ := by rw [h1]
    have hmain : ‖x + h‖ ^ p - ‖x‖ ^ p ≤
        (p / 2) * ‖x‖ ^ (p - 1) * ‖h‖ + p * ‖x‖ ^ (p - 1) * (‖h‖ * angleCos x h) := by
      have h1 : ‖x‖ ^ p * ((1 + t) ^ (p / 2) - 1) ≤ ‖x‖ ^ p * ((p / 2) * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hnorm_pos.le _)
      have h2 : ‖x‖ ^ p * ((p / 2) * t) =
          (p / 2) * ‖x‖ ^ (p - 1) * ‖h‖ + p * ‖x‖ ^ (p - 1) * (‖h‖ * angleCos x h) := by
        dsimp [t]
        calc ‖x‖ ^ p * ((p / 2) * ((1 + 2 * angleCos x h) * (‖h‖ / ‖x‖)))
            = (p / 2) * (1 + 2 * angleCos x h) * (‖x‖ ^ p * (‖h‖ / ‖x‖)) := by ring
          _ = (p / 2) * (1 + 2 * angleCos x h) * (‖x‖ ^ (p - 1) * ‖h‖) := by rw [hxp_sub]
          _ = (p / 2) * ‖x‖ ^ (p - 1) * ‖h‖ + p * ‖x‖ ^ (p - 1) * (‖h‖ * angleCos x h) := by
              ring
      linarith
    linarith

/-- Integrability of `k x` on `puncturedState d ∩ jumpAnnulus k x 1 ‖x‖` implies integrability
of the intermediate big-jump integrand when `1 < ‖x‖` and `0 ≤ lam`. -/
theorem integrableOn_radialLyapunov_big_of_ann {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam : ℝ} (hp0 : 0 < p) (hlam0 : 0 ≤ lam) {x : State d} (hx : 1 < ‖x‖)
    (hk : Measurable (k x))
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν) :
    IntegrableOn
      (fun u ↦ radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
        fderiv ℝ (radialLyapunov φ p) x (k x u))
      (puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖) ν := by
  let S := puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖
  have hS : MeasurableSet S :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpAnnulus hk _ _)
  have hlam1 : 1 ≤ ‖x‖ ^ lam := Real.one_le_rpow hx.le hlam0
  have hsub : S ⊆ puncturedState d ∩ jumpAnnulus k x 1 ‖x‖ := fun u hu ↦ by
    rcases mem_jumpAnnulus_iff.mp hu.2 with ⟨h1, h2⟩
    exact ⟨hu.1, mem_jumpAnnulus_iff.mpr ⟨lt_of_le_of_lt hlam1 h1, h2⟩⟩
  have hint_norm : IntegrableOn (fun u ↦ ‖k x u‖) S ν :=
    IntegrableOn.mono_set (hint_ann.norm) hsub
  have hcont : Continuous (fun h : State d ↦
      radialLyapunov φ p (x + h) - radialLyapunov φ p x - fderiv ℝ (radialLyapunov φ p) x h) :=
    ((continuous_radialLyapunov_base' hφ hp0.le).comp (continuous_const.add continuous_id) |>.sub
      continuous_const).sub (fderiv ℝ (radialLyapunov φ p) x).continuous
  have hmeas : AEStronglyMeasurable (fun u ↦
      radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
        fderiv ℝ (radialLyapunov φ p) x (k x u)) (ν.restrict S) :=
    (hcont.measurable.comp hk).aestronglyMeasurable
  let C : ℝ := 2 + (2 * ‖x‖) ^ p + ‖x‖ ^ p + ‖fderiv ℝ (radialLyapunov φ p) x‖
  refine (hint_norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS] with u hu
  rcases mem_jumpAnnulus_iff.mp hu.2 with ⟨hk_gt, hk_le⟩
  have h1k : 1 ≤ ‖k x u‖ := le_trans hlam1 hk_gt.le
  have hV_nonneg : 0 ≤ radialLyapunov φ p (x + k x u) :=
    le_trans zero_le_one (one_le_radialLyapunov hφ p _)
  have hV_le : radialLyapunov φ p (x + k x u) ≤ 1 + (2 * ‖x‖) ^ p := by
    rw [radialLyapunov_def]
    have hφ_le : φ (x + k x u) ≤ 2 * ‖x‖ :=
      le_trans (radialLyapunovBase_le_norm' hφ _) (le_trans (norm_add_le x (k x u)) (by linarith))
    have hrp := Real.rpow_le_rpow (radialLyapunovBase_nonneg' hφ _) hφ_le hp0.le
    linarith
  have hVx_nonneg : 0 ≤ radialLyapunov φ p x :=
    le_trans zero_le_one (one_le_radialLyapunov hφ p x)
  have hVx_eq : radialLyapunov φ p x = 1 + ‖x‖ ^ p := radialLyapunov_eq_of_one_lt_norm hφ p hx
  have hVdiff :
      |radialLyapunov φ p (x + k x u) - radialLyapunov φ p x| ≤ 2 + (2 * ‖x‖) ^ p + ‖x‖ ^ p := by
    rw [abs_le]
    constructor <;> linarith
  have hdf : |fderiv ℝ (radialLyapunov φ p) x (k x u)| ≤
      ‖fderiv ℝ (radialLyapunov φ p) x‖ * ‖k x u‖ :=
    (fderiv ℝ (radialLyapunov φ p) x).le_opNorm (k x u)
  have hmul1 : (2 + (2 * ‖x‖) ^ p + ‖x‖ ^ p) * 1 ≤ (2 + (2 * ‖x‖) ^ p + ‖x‖ ^ p) * ‖k x u‖ :=
    mul_le_mul_of_nonneg_left h1k (by positivity)
  rw [Real.norm_eq_abs]
  calc |radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
          fderiv ℝ (radialLyapunov φ p) x (k x u)|
      ≤ |radialLyapunov φ p (x + k x u) - radialLyapunov φ p x| +
          |fderiv ℝ (radialLyapunov φ p) x (k x u)| := abs_sub _ _
    _ ≤ (2 + (2 * ‖x‖) ^ p + ‖x‖ ^ p) + ‖fderiv ℝ (radialLyapunov φ p) x‖ * ‖k x u‖ :=
        add_le_add hVdiff hdf
    _ ≤ (2 + (2 * ‖x‖) ^ p + ‖x‖ ^ p) * ‖k x u‖ +
          ‖fderiv ℝ (radialLyapunov φ p) x‖ * ‖k x u‖ := by linarith
    _ = C * ‖k x u‖ := by dsimp [C]; ring

/-- Intermediate big-jump upper bound: $\mathcal{L}^{big} V(x) \le \phi^{big}(x)$ (eq. (51)). -/
theorem bigGeneratorPart_radialLyapunov_le {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 ≤ lam) {x : State d} (hx : 1 < ‖x‖)
    (hk : Measurable (k x))
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν) :
    bigGeneratorPart k ν lam (radialLyapunov φ p) x ≤ phiBig k ν p lam x := by
  let S := puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖
  have hS : MeasurableSet S :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpAnnulus hk _ _)
  have hlam1 : 1 ≤ ‖x‖ ^ lam := Real.one_le_rpow hx.le hlam0
  have hsub : S ⊆ puncturedState d ∩ jumpAnnulus k x 1 ‖x‖ := fun u hu ↦ by
    rcases mem_jumpAnnulus_iff.mp hu.2 with ⟨h1, h2⟩
    exact ⟨hu.1, mem_jumpAnnulus_iff.mpr ⟨lt_of_le_of_lt hlam1 h1, h2⟩⟩
  have hint_norm : IntegrableOn (fun u ↦ ‖k x u‖) S ν :=
    IntegrableOn.mono_set (hint_ann.norm) hsub
  have hint_lhs := integrableOn_radialLyapunov_big_of_ann k ν hφ hp0 hlam0 hx hk hint_ann
  have hint_rhs : IntegrableOn (fun u ↦ ((p / 2) * ‖x‖ ^ (p - 1)) * ‖k x u‖) S ν :=
    hint_norm.const_mul _
  have hmono : ∫ u in S, (radialLyapunov φ p (x + k x u) - radialLyapunov φ p x -
      fderiv ℝ (radialLyapunov φ p) x (k x u)) ∂ν ≤
      ∫ u in S, ((p / 2) * ‖x‖ ^ (p - 1)) * ‖k x u‖ ∂ν := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem hS] with u hu
    exact (radialLyapunov_big_integrand_le hφ hp0 hp1 hx
      (mem_jumpAnnulus_iff.mp hu.2).2).trans_eq (by ring)
  rw [bigGeneratorPart_def, phiBig_def]
  exact hmono.trans_eq (integral_const_mul _ _)

/-- Integrability of `‖k x u‖ ^ p` on `puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ` implies
integrability of the large-jump integrand `V(x + k x u) - V(x)`. -/
theorem integrableOn_radialLyapunov_large_of_rpow {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p : ℝ} (hp0 : 0 < p) {x : State d} (hx : 1 < ‖x‖) (hk : Measurable (k x))
    (hint_largep : IntegrableOn (fun u ↦ ‖k x u‖ ^ p)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν) :
    IntegrableOn (fun u ↦ radialLyapunov φ p (x + k x u) - radialLyapunov φ p x)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν := by
  let S := puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ
  have hS : MeasurableSet S :=
    (measurableSet_puncturedState d).inter (measurableSet_jumpBall hk ‖x‖).compl
  have hcont : Continuous (fun h : State d ↦ radialLyapunov φ p (x + h) - radialLyapunov φ p x) :=
    ((continuous_radialLyapunov_base' hφ hp0.le).comp (continuous_const.add continuous_id)).sub
      continuous_const
  have hmeas : AEStronglyMeasurable
      (fun u ↦ radialLyapunov φ p (x + k x u) - radialLyapunov φ p x) (ν.restrict S) :=
    (hcont.measurable.comp hk).aestronglyMeasurable
  let C : ℝ := 3 + (2 : ℝ) ^ p
  refine (hint_largep.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS] with u hu
  have hlt : ‖x‖ < ‖k x u‖ := by simpa [Set.mem_compl_iff, mem_jumpBall_iff] using hu.2
  have hk_ge1 : 1 ≤ ‖k x u‖ := le_trans hx.le hlt.le
  have hk_rpow1 : 1 ≤ ‖k x u‖ ^ p := Real.one_le_rpow hk_ge1 hp0.le
  have hV_nonneg : 0 ≤ radialLyapunov φ p (x + k x u) :=
    le_trans zero_le_one (one_le_radialLyapunov hφ p _)
  have hV_le : radialLyapunov φ p (x + k x u) ≤ (1 + (2 : ℝ) ^ p) * ‖k x u‖ ^ p := by
    rw [radialLyapunov_def]
    have hφ_le : φ (x + k x u) ≤ 2 * ‖k x u‖ :=
      le_trans (radialLyapunovBase_le_norm' hφ _) (le_trans (norm_add_le x (k x u)) (by linarith))
    have hrp := Real.rpow_le_rpow (radialLyapunovBase_nonneg' hφ _) hφ_le hp0.le
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hrp
    linarith
  have hVx_nonneg : 0 ≤ radialLyapunov φ p x :=
    le_trans zero_le_one (one_le_radialLyapunov hφ p x)
  have hVx_le : radialLyapunov φ p x ≤ 2 * ‖k x u‖ ^ p := by
    rw [radialLyapunov_eq_of_one_lt_norm hφ p hx]
    have hx_le : ‖x‖ ^ p ≤ ‖k x u‖ ^ p := Real.rpow_le_rpow (norm_nonneg x) hlt.le hp0.le
    linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Large-jump upper bound: $\mathcal{L}^{large} V(x) \le \phi^{large}(x)$ (eq. (52)). -/
theorem largeGeneratorPart_radialLyapunov_le {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : State d} (hx : 1 < ‖x‖)
    (hk : Measurable (k x))
    (hint_largep : IntegrableOn (fun u ↦ ‖k x u‖ ^ p)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν) :
    largeGeneratorPart k ν (radialLyapunov φ p) x ≤ phiLarge k ν p x := by
  let S := puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ
  have hint_lhs := integrableOn_radialLyapunov_large_of_rpow k ν hφ hp0 hx hk hint_largep
  have hmono : ∫ u in S, (radialLyapunov φ p (x + k x u) - radialLyapunov φ p x) ∂ν ≤
      ∫ u in S, ‖k x u‖ ^ p ∂ν := by
    refine integral_mono hint_lhs hint_largep fun u ↦ ?_
    calc radialLyapunov φ p (x + k x u) - radialLyapunov φ p x
        ≤ ‖x + k x u‖ ^ p - ‖x‖ ^ p :=
          radialLyapunov_sub_le_norm_rpow_sub hφ hp0.le hx
      _ ≤ (‖x‖ + ‖k x u‖) ^ p - ‖x‖ ^ p := by
          gcongr
          exact norm_add_le x (k x u)
      _ ≤ (‖x‖ ^ p + ‖k x u‖ ^ p) - ‖x‖ ^ p := by
          have := Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg (k x u)) hp0.le hp1.le
          linarith
      _ = ‖k x u‖ ^ p := by ring
  rw [largeGeneratorPart_def, phiLarge_def]
  exact hmono

end BigAndLarge

section Lemma1

/-- **Repaired Lemma 1 (pointwise form, eq. (22))**: for $0 < p < 1$, $0 \le \lambda \le 1$, and
any $x$ with $1 + \|x\|^\lambda < \|x\|$, combining the drift hypothesis with the ball,
big-jump, and large-jump estimates yields
$$\mathcal{L}V(x) \le -p \zeta \phi^{drift}(x) + \frac{p}{2}\left(C_1(x)\phi^{ball}_+(x) +
  (p - 2)C_2(x)\phi^{ball}_-(x)\right) + \phi^{big}(x) + \phi^{large}(x).$$ -/
theorem lemma1_generator_upper_bound {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {x : State d} (hx : 1 + ‖x‖ ^ lam < ‖x‖) (hk : Measurable (k x))
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : IntegrableOn (fun u ↦ ‖k x u‖ ^ 2)
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : IntegrableOn (fun u ↦ ‖k x u‖ ^ p)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤
      -p * ζ * phiDrift ℓ k ν p x) :
    extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -p * ζ * phiDrift ℓ k ν p x +
        (p / 2) * (ballC1 x p lam * phiBallPlus k ν p lam x +
          (p - 2) * ballC2 x p lam * phiBallMinus k ν p lam x) +
        phiBig k ν p lam x + phiLarge k ν p x := by
  have hx1 : 1 < ‖x‖ := by
    have hnn : 0 ≤ ‖x‖ ^ lam := Real.rpow_nonneg (norm_nonneg x) _
    linarith
  have hlam_le : ‖x‖ ^ lam ≤ ‖x‖ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1.le hlam1
  have hint_ball := integrableOn_radialLyapunov_ball_of_sq k ν hφ hp0 hp1 hx hk hint_ball2
  have hint_big := integrableOn_radialLyapunov_big_of_ann k ν hφ hp0 hlam0 hx1 hk hint_ann
  have hint_large := integrableOn_radialLyapunov_large_of_rpow k ν hφ hp0 hx1 hk hint_largep
  have hdecomp := extendedGenerator_eq_four_parts ℓ k ν lam (radialLyapunov φ p)
    hx1.le hlam_le hk hint_ann hint_ball hint_big hint_large
  have hball := ballGeneratorPart_radialLyapunov_le k ν hφ hp0 hp1 hx hk hint_ball2
  have hbig := bigGeneratorPart_radialLyapunov_le k ν hφ hp0 hp1 hlam0 hx1 hk hint_ann
  have hlarge := largeGeneratorPart_radialLyapunov_le k ν hφ hp0 hp1 hx1 hk hint_largep
  linarith

/-- Default $\zeta = -2$ form of **Repaired Lemma 1**, where the drift bound
$\mathcal{L}^{drift}V(x) \le 2p \phi^{drift}(x)$ holds unconditionally. -/
theorem lemma1_generator_upper_bound_default {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {x : State d} (hx : 1 + ‖x‖ ^ lam < ‖x‖) (hk : Measurable (k x))
    (hint_ann : IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : IntegrableOn (fun u ↦ ‖k x u‖ ^ 2)
      (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : IntegrableOn (fun u ↦ ‖k x u‖ ^ p)
      (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν) :
    extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      2 * p * phiDrift ℓ k ν p x +
        (p / 2) * (ballC1 x p lam * phiBallPlus k ν p lam x +
          (p - 2) * ballC2 x p lam * phiBallMinus k ν p lam x) +
        phiBig k ν p lam x + phiLarge k ν p x := by
  have hx1 : 1 < ‖x‖ := by
    have hnn : 0 ≤ ‖x‖ ^ lam := Real.rpow_nonneg (norm_nonneg x) _
    linarith
  have hdrift := driftGeneratorPart_radialLyapunov_le_two ℓ k ν hφ hp0.le hx1 hint_ann
  have hmain := lemma1_generator_upper_bound ℓ k ν hφ (ζ := -2) hp0 hp1 hlam0 hlam1 hx hk
    hint_ann hint_ball2 hint_largep (by linarith)
  linarith

private lemma tendsto_norm_rpow_lam_sub_one' (d : ℕ) {lam : ℝ} (hlam : lam < 1) :
    Tendsto (fun x : State d ↦ ‖x‖ ^ (lam - 1)) (cobounded (State d)) (𝓝 0) := by
  have hneg : 0 < 1 - lam := sub_pos.mpr hlam
  have ht : Tendsto (fun r : ℝ ↦ r ^ (lam - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, neg_sub] using tendsto_rpow_neg_atTop hneg
  exact ht.comp tendsto_norm_cobounded_atTop

/-- **Repaired Lemma 1 (asymptotic envelope form, eq. (22))**: for every $\varepsilon > 0$ and
eventually as $\|x\| \to \infty$,
$$\mathcal{L} V(x) \le -p\zeta \phi^{drift}(x) +
  \frac{p}{2}\left((1 + \varepsilon)\phi^{ball}_+(x) +
  (1 - \varepsilon)(p - 2)\phi^{ball}_-(x)\right) + \phi^{big}(x) + \phi^{large}(x).$$ -/
theorem lemma1_generator_upper_bound_asymptotic {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hk : ∀ᶠ x in cobounded (State d), Measurable (k x))
    (hint_ann : ∀ᶠ x in cobounded (State d),
      IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : ∀ᶠ x in cobounded (State d),
      driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x) :
    ∀ ε > 0, ∀ᶠ x in cobounded (State d),
      extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
        -p * ζ * phiDrift ℓ k ν p x +
          (p / 2) * ((1 + ε) * phiBallPlus k ν p lam x +
            (1 - ε) * (p - 2) * phiBallMinus k ν p lam x) +
          phiBig k ν p lam x + phiLarge k ν p x := by
  intro ε hε
  have hev_norm : ∀ᶠ x : State d in cobounded (State d), 2 < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 2)
  have hev_rpow : ∀ᶠ x : State d in cobounded (State d), ‖x‖ ^ (lam - 1) < (1 / 2 : ℝ) :=
    (tendsto_norm_rpow_lam_sub_one' d hlam1).eventually (eventually_lt_nhds (by norm_num))
  have hev_c1 : ∀ᶠ x : State d in cobounded (State d), ballC1 x p lam < 1 + ε :=
    (tendsto_ballC1_cobounded p hlam1).eventually (eventually_lt_nhds (by linarith))
  have hev_c2 : ∀ᶠ x : State d in cobounded (State d), 1 - ε < ballC2 x p lam :=
    (tendsto_ballC2_cobounded p hlam1).eventually (eventually_gt_nhds (by linarith))
  filter_upwards [hev_norm, hev_rpow, hev_c1, hev_c2,
    hk, hint_ann, hint_ball2, hint_largep, h_drift]
    with x hx2 hxr hc1 hc2 hkx hann hball2 hlargep hdr
  have hnorm_pos : 0 < ‖x‖ := by linarith
  have hlam_eq : ‖x‖ * ‖x‖ ^ (lam - 1) = ‖x‖ ^ lam := by
    calc ‖x‖ * ‖x‖ ^ (lam - 1)
        = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (lam - 1) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ (1 + (lam - 1)) := (Real.rpow_add hnorm_pos _ _).symm
      _ = ‖x‖ ^ lam := by ring_nf
  have hx_seg : 1 + ‖x‖ ^ lam < ‖x‖ := by
    have hlt : ‖x‖ ^ lam < ‖x‖ * (1 / 2 : ℝ) := by
      rw [← hlam_eq]
      exact mul_lt_mul_of_pos_left hxr hnorm_pos
    linarith
  have hmain := lemma1_generator_upper_bound ℓ k ν hφ hp0 hp1 hlam0 hlam1.le hx_seg
    hkx hann hball2 hlargep hdr
  have hbp : 0 ≤ phiBallPlus k ν p lam x := by
    rw [phiBallPlus_def]
    exact mul_nonneg (Real.rpow_nonneg hnorm_pos.le _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hbm : 0 ≤ phiBallMinus k ν p lam x := by
    rw [phiBallMinus_def]
    exact mul_nonneg (Real.rpow_nonneg hnorm_pos.le _)
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hb1 : ballC1 x p lam * phiBallPlus k ν p lam x ≤ (1 + ε) * phiBallPlus k ν p lam x :=
    mul_le_mul_of_nonneg_right hc1.le hbp
  have hb2 : (p - 2) * ballC2 x p lam * phiBallMinus k ν p lam x ≤
      (1 - ε) * (p - 2) * phiBallMinus k ν p lam x := by
    have hpm2 : p - 2 ≤ 0 := by linarith
    have h2 : (p - 2) * ballC2 x p lam ≤ (1 - ε) * (p - 2) := by
      have := mul_le_mul_of_nonpos_left hc2.le hpm2
      linarith
    exact mul_le_mul_of_nonneg_right h2 hbm
  have hp2 : 0 ≤ p / 2 := by linarith
  nlinarith

end Lemma1

end Papers.arxiv_2409_01720
