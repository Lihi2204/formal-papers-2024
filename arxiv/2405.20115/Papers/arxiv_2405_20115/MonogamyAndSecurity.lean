module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20115.Defs
public import Papers.arxiv_2405_20115.MultipartiteIC
public import Papers.arxiv_2405_20115.Protocols

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Monogamy Relations and DIQKD Security from Multipartite Information Causality

Formalization of the per-sender multipartite information causality criterion on the three-parameter
and two-parameter symmetric slices, exact necessary and sufficient quadratic slice monogamy bounds,
tightness and full piecewise comparison of the no-signaling, multipartite $\mathcal{IC}$, and
quantum CHSH monogamy curves across $[1/2, \beta_Q]$, recovery of Tsirelson monogamy at
$\beta(\mathcal{A}, \mathcal{B}) = \beta_Q$, failure of the no-signaling monogamy bound to certify
DIQKD security across $[1/2, \beta_Q]$, and certification of DIQKD security against individual
attacks across $[0.8471, \beta_Q]$.

## Main declarations

- `perSenderProtocolIC_slice3D_of_poly`, `perSenderProtocolIC_isotropicBox3_of_quadratic`,
  `perSenderProtocolIC_isotropicBox3_iff`,
  `perSenderProtocolIC_isotropicBox3_of_gamma_zero`,
  `perSenderProtocolIC_isotropicBox3_of_tsirelson_product`,
  `perSenderProtocolIC_whiteNoise`.
- `perSenderProtocolIC_quadratic_ab`, `perSenderProtocolIC_quadratic_be`,
  `perSenderProtocolIC_chshBE_le_icSliceBound`, `exists_isotropicBox3_achieving_icSliceBound`.
- `icSliceBound_half`, `icSliceBound_lt_nsMonogamyBound_low`,
  `icSliceBound_eq_nsMonogamyBound_mid`,
  `icSliceBound_eq_nsMonogamyBound_at_five_sixths`,
  `icSliceBound_lt_nsMonogamyBound`, `quantumMonogamyBound_tsirelsonBound`,
  `icSliceBound_tsirelsonBound`, `quantumMonogamyBound_le_icSliceBound`.
- `repaired_result1_tsirelson_monogamy`.
- `not_diqkdSecurityCond_nsMonogamyBound`, `diqkdSecurityCond_icSliceBound`,
  `repaired_result2_diqkd_security`, `exists_slice_correlation_diqkd_secure`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`, L228–256) and Supplementary
Material `\label{ap1:two}`, `\label{ap1:six}`:
- `\label{eq:tripartite_IC}` (L229–232) and per-sender criterion (`\label{ap1:two}` +
  `\label{ap1:six}`): `PerSenderProtocolIC` (re-exported from `Protocols`),
  `perSenderProtocolIC_slice3D_of_poly`, `perSenderProtocolIC_isotropicBox3_iff`.
- `\label{fig:slice}` (L233–238, L240, L244), `\label{eq:monogamy_ns}`, `\label{eq:monogamy_q}`:
  `perSenderProtocolIC_quadratic_ab`, `perSenderProtocolIC_quadratic_be`,
  `perSenderProtocolIC_chshBE_le_icSliceBound`, `exists_isotropicBox3_achieving_icSliceBound`,
  `icSliceBound_half`, `icSliceBound_lt_nsMonogamyBound_low`,
  `icSliceBound_eq_nsMonogamyBound_mid`, `icSliceBound_eq_nsMonogamyBound_at_five_sixths`,
  `icSliceBound_lt_nsMonogamyBound`, `quantumMonogamyBound_le_icSliceBound`.
- Result 1 (L241–243): `repaired_result1_tsirelson_monogamy`,
  `perSenderProtocolIC_isotropicBox3_of_tsirelson_product`.
- Result 2 (L248–252) and `\label{eq:sec_mono}`: `not_diqkdSecurityCond_nsMonogamyBound`,
  `diqkdSecurityCond_icSliceBound`, `repaired_result2_diqkd_security`,
  `exists_slice_correlation_diqkd_secure`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators
open InformationTheory

/-! ### Private analytic and Taylor-remainder helpers on `fPhi` and `bitEntropy` -/

section AnalyticHelpers

private lemma log_two_pos_mono : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma two_log_two_pos : 0 < 2 * Real.log 2 := mul_pos (by norm_num) log_two_pos_mono

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hc0 : 0 ≤ f' c := hnonneg c hc
    rw [eq_div_iff hpos.ne'] at hslope
    linarith [mul_nonneg hc0 hpos.le]

private lemma continuous_fPhi : Continuous fPhi := by
  have hfun : fPhi = fun t : ℝ ↦
      -Real.negMulLog (1 + t) - Real.negMulLog (1 - t) := by
    funext t
    rw [fPhi_def, Real.negMulLog_def]
    ring
  rw [hfun]
  exact (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg.sub
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma hasDerivAt_fPhi {t : ℝ} (ht : |t| < 1) :
    HasDerivAt fPhi (Real.log (1 + t) - Real.log (1 - t)) t := by
  rw [abs_lt] at ht
  have h1 : 1 + t ≠ 0 := by linarith
  have h2 : 1 - t ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  have hterm1 : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
    convert hd1.mul (hd1.log h1) using 1
    field_simp [h1]
  have hterm2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s))
      (-Real.log (1 - t) - 1) t := by
    convert hd2.mul (hd2.log h2) using 1
    field_simp [h2]; ring
  have hfeq : fPhi = fun s : ℝ ↦ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) := by
    funext s; exact fPhi_def s
  rw [hfeq]
  convert hterm1.add hterm2 using 1
  ring

private lemma hasDerivAt_log_add_sub {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
  rw [abs_lt] at ht
  have h1 : 1 + t ≠ 0 := by linarith
  have h2 : 1 - t ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  convert (hd1.log h1).sub (hd2.log h2) using 1
  have hprod : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
  have hprod_ne : 1 - t ^ 2 ≠ 0 := by rw [← hprod]; exact mul_ne_zero h1 h2
  field_simp [h1, h2, hprod_ne]; ring

private lemma continuousOn_log_add_sub {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s)) (Set.Icc 0 b) := by
  refine ContinuousOn.sub ?_ ?_
  · exact (by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 + x) (Set.Icc 0 b)).log
      fun x hx ↦ by dsimp; linarith [hx.1]
  · exact (by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Icc 0 b)).log
      fun x hx ↦ by dsimp; linarith [hx.2]

private lemma fPhi_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    fPhi a ≤ fPhi b := by
  refine le_of_hasDerivAt_nonneg hab continuous_fPhi.continuousOn
    (fun x hx ↦ hasDerivAt_fPhi (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (fun x hx ↦ ?_)
  have hpos : 0 < 1 - x := by linarith [hx.2]
  have hle : 1 - x ≤ 1 + x := by linarith [hx.1]
  exact sub_nonneg.mpr (Real.log_le_log hpos hle)

private lemma bitEntropy_antiOn_half_one {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    bitEntropy b ≤ bitEntropy a := by
  have hb_eq : ∀ x : ℝ, bitEntropy x = 1 - fPhi (2 * x - 1) / (2 * Real.log 2) := fun x ↦ by
    have hphi := phiInfo_def (2 * x - 1)
    rw [show (1 + (2 * x - 1)) / 2 = x by ring, phiInfo_eq_fPhi_div] at hphi
    linarith
  rw [hb_eq b, hb_eq a]
  have hmono : fPhi (2 * a - 1) ≤ fPhi (2 * b - 1) :=
    fPhi_mono_nonneg (by linarith) (by linarith) (by linarith)
  have hdiv : fPhi (2 * a - 1) / (2 * Real.log 2) ≤ fPhi (2 * b - 1) / (2 * Real.log 2) :=
    div_le_div_of_nonneg_right hmono two_log_two_pos.le
  linarith

/-- Sextic lower bound $t^2 + t^4 / 6 + t^6 / 15 \le f_\phi(t)$ for $|t| \le 1$. -/
private lemma sextic_le_fPhi {t : ℝ} (ht : |t| ≤ 1) :
    t ^ 2 + t ^ 4 / 6 + t ^ 6 / 15 ≤ fPhi t := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ 2 + u ^ 4 / 6 + u ^ 6 / 15 ≤ fPhi u by
    rcases le_total 0 t with ht0 | ht0
    · exact hnonneg t ht0 (abs_le.mp ht).2
    · have h := hnonneg (-t) (by linarith) (by linarith [(abs_le.mp ht).1])
      rw [fPhi_neg, show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring,
        show (-t) ^ 6 = t ^ 6 by ring] at h
      exact h
  intro u hu0 hu1
  let g₁ : ℝ → ℝ := fun s ↦
    Real.log (1 + s) - Real.log (1 - s) - (2 * s + 2 / 3 * s ^ 3 + 2 / 5 * s ^ 5)
  have hg₁_nonneg : ∀ t₀ : ℝ, 0 < t₀ → t₀ < 1 → 0 ≤ g₁ t₀ := by
    intro t₀ ht₀0 ht₀1
    have h0 : g₁ 0 = 0 := by simp [g₁]
    rw [← h0]
    refine le_of_hasDerivAt_nonneg
      (f' := fun s ↦ 2 / (1 - s ^ 2) - (2 + 2 * s ^ 2 + 2 * s ^ 4)) ht₀0.le
      ((continuousOn_log_add_sub ht₀1).sub (by fun_prop))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hds : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hp1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul 2
      have hp3 : HasDerivAt (fun x : ℝ ↦ 2 / 3 * x ^ 3) (2 * s ^ 2) s := by
        convert ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ)) using 1; ring
      have hp5 : HasDerivAt (fun x : ℝ ↦ 2 / 5 * x ^ 5) (2 * s ^ 4) s := by
        convert ((hasDerivAt_pow 5 s).const_mul (2 / 5 : ℝ)) using 1; ring
      exact (hasDerivAt_log_add_sub hds).sub ((hp1.add hp3).add hp5)
    · have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hid : 2 / (1 - s ^ 2) - (2 + 2 * s ^ 2 + 2 * s ^ 4) = 2 * s ^ 6 / (1 - s ^ 2) := by
        field_simp [hs2.ne']; ring
      rw [hid]
      exact div_nonneg (by positivity) hs2.le
  let g₀ : ℝ → ℝ := fun s ↦ fPhi s - (s ^ 2 + s ^ 4 / 6 + s ^ 6 / 15)
  have hg₀0 : g₀ 0 = 0 := by simp [g₀]
  suffices 0 ≤ g₀ u by dsimp [g₀] at this; linarith
  rw [← hg₀0]
  refine le_of_hasDerivAt_nonneg (f' := g₁) hu0 (continuous_fPhi.continuousOn.sub (by fun_prop))
    (fun s hs ↦ ?_) (fun s hs ↦ hg₁_nonneg s hs.1 (lt_of_lt_of_le hs.2 hu1))
  have hds : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hq2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
    convert hasDerivAt_pow 2 s using 1; ring
  have hq4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 6) (2 / 3 * s ^ 3) s := by
    convert (hasDerivAt_pow 4 s).div_const (6 : ℝ) using 1; ring
  have hq6 : HasDerivAt (fun x : ℝ ↦ x ^ 6 / 15) (2 / 5 * s ^ 5) s := by
    convert (hasDerivAt_pow 6 s).div_const (15 : ℝ) using 1; ring
  exact (hasDerivAt_fPhi hds).sub ((hq2.add hq4).add hq6)

private lemma sq_le_fPhi {t : ℝ} (ht : |t| ≤ 1) : t ^ 2 ≤ fPhi t := by
  have h := sextic_le_fPhi ht
  have h4 : 0 ≤ t ^ 4 / 6 := by positivity
  have h6 : 0 ≤ t ^ 6 / 15 := by positivity
  linarith

/-- Quartic upper bound $f_\phi(t) \le t^2 + t^4 / (6(1 - t^2))$ for $|t| < 1$. -/
private lemma fPhi_le_sq_add {t : ℝ} (ht : |t| < 1) :
    fPhi t ≤ t ^ 2 + t ^ 4 / (6 * (1 - t ^ 2)) := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → u < 1 → fPhi u ≤ u ^ 2 + u ^ 4 / (6 * (1 - u ^ 2)) by
    rcases le_total 0 t with ht0 | ht0
    · exact hnonneg t ht0 (abs_lt.mp ht).2
    · have h := hnonneg (-t) (by linarith) (by linarith [(abs_lt.mp ht).1])
      rw [fPhi_neg, show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring] at h
      exact h
  intro u hu0 hu1
  have hu2_pos : 0 < 1 - u ^ 2 := by nlinarith
  let M : ℝ := 1 / (1 - u ^ 2)
  let q₁ : ℝ → ℝ := fun s ↦ 2 * s + 2 / 3 * M * s ^ 3 - (Real.log (1 + s) - Real.log (1 - s))
  have hq₁_nonneg : ∀ s ∈ Set.Ioo 0 u, 0 ≤ q₁ s := by
    intro s hs
    have h0 : q₁ 0 = 0 := by simp [q₁]
    rw [← h0]
    refine le_of_hasDerivAt_nonneg
      (f' := fun r ↦ 2 + 2 * M * r ^ 2 - 2 / (1 - r ^ 2)) hs.1.le
      ((by fun_prop : ContinuousOn (fun x : ℝ ↦ 2 * x + 2 / 3 * M * x ^ 3) (Set.Icc 0 s)).sub
        (continuousOn_log_add_sub (lt_trans hs.2 hu1)))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hdr : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
      have hp1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
        simpa using (hasDerivAt_id' r).const_mul 2
      have hp3 : HasDerivAt (fun x : ℝ ↦ 2 / 3 * M * x ^ 3) (2 * M * r ^ 2) r := by
        convert (hasDerivAt_pow 3 r).const_mul (2 / 3 * M) using 1; ring
      exact (hp1.add hp3).sub (hasDerivAt_log_add_sub hdr)
    · have hr_lt_u : r < u := lt_trans hr.2 hs.2
      have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr_lt_u]
      have hM_le : 1 / (1 - r ^ 2) ≤ M :=
        one_div_le_one_div_of_le hu2_pos (by nlinarith [hr.1, hr_lt_u])
      have hid : 2 / (1 - r ^ 2) = 2 + 2 * r ^ 2 * (1 / (1 - r ^ 2)) := by
        field_simp [hr2_pos.ne']; ring
      rw [hid]
      nlinarith [sq_nonneg r]
  let q₀ : ℝ → ℝ := fun s ↦ s ^ 2 + 1 / 6 * M * s ^ 4 - fPhi s
  have hq₀0 : q₀ 0 = 0 := by simp [q₀]
  have hq₀u : 0 ≤ q₀ u := by
    rw [← hq₀0]
    refine le_of_hasDerivAt_nonneg (f' := q₁) hu0
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 2 + 1 / 6 * M * s ^ 4) (Set.Icc 0 u)).sub
        continuous_fPhi.continuousOn)
      (fun s hs ↦ ?_) hq₁_nonneg
    have hds : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      convert hasDerivAt_pow 2 s using 1; ring
    have hp4 : HasDerivAt (fun x : ℝ ↦ 1 / 6 * M * x ^ 4) (2 / 3 * M * s ^ 3) s := by
      convert (hasDerivAt_pow 4 s).const_mul (1 / 6 * M) using 1; ring
    exact (hp2.add hp4).sub (hasDerivAt_fPhi hds)
  have hM_eq : 1 / 6 * M * u ^ 4 = u ^ 4 / (6 * (1 - u ^ 2)) := by
    dsimp [M]; field_simp [hu2_pos.ne']
  dsimp [q₀] at hq₀u
  linarith

/-- Quadratic sub-homogeneity $f_\phi(\alpha t) \le \alpha^2 f_\phi(t)$ for $\alpha \in [0, 1]$
and $|t| \le 1$. -/
private lemma fPhi_mul_le {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : |t| ≤ 1) :
    fPhi (α * t) ≤ α ^ 2 * fPhi t := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → fPhi (α * u) ≤ α ^ 2 * fPhi u by
    rcases le_total 0 t with ht0 | ht0
    · exact hnonneg t ht0 (abs_le.mp ht).2
    · have h := hnonneg (-t) (by linarith) (by linarith [(abs_le.mp ht).1])
      rw [mul_neg, fPhi_neg, fPhi_neg] at h
      exact h
  intro u hu0 hu1
  let g₁ : ℝ → ℝ := fun s ↦
    α ^ 2 * (Real.log (1 + s) - Real.log (1 - s)) -
      α * (Real.log (1 + α * s) - Real.log (1 - α * s))
  have hg₁_nonneg : ∀ t₀ : ℝ, 0 < t₀ → t₀ < 1 → 0 ≤ g₁ t₀ := by
    intro t₀ ht₀0 ht₀1
    have h0 : g₁ 0 = 0 := by simp [g₁]
    rw [← h0]
    have hcont_scaled : ContinuousOn (fun s : ℝ ↦ Real.log (1 + α * s) - Real.log (1 - α * s))
        (Set.Icc 0 t₀) := by
      refine ContinuousOn.sub ?_ ?_
      · exact (by fun_prop : ContinuousOn (fun s : ℝ ↦ 1 + α * s) (Set.Icc 0 t₀)).log
          fun s hs ↦ by dsimp; nlinarith [hs.1]
      · exact (by fun_prop : ContinuousOn (fun s : ℝ ↦ 1 - α * s) (Set.Icc 0 t₀)).log
          fun s hs ↦ by dsimp; nlinarith [hs.1, hs.2]
    refine le_of_hasDerivAt_nonneg
      (f' := fun s ↦ α ^ 2 * (2 / (1 - s ^ 2)) - α ^ 2 * (2 / (1 - (α * s) ^ 2))) ht₀0.le
      (((continuousOn_log_add_sub ht₀1).const_mul (α ^ 2)).sub (hcont_scaled.const_mul α))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hds : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdas : |α * s| < 1 := abs_lt.mpr ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
      have hd1 := (hasDerivAt_log_add_sub hds).const_mul (α ^ 2)
      have hd_inner : HasDerivAt (fun x : ℝ ↦ α * x) α s := by
        simpa using (hasDerivAt_id' s).const_mul α
      have hd2 : HasDerivAt (fun x : ℝ ↦ α * (Real.log (1 + α * x) - Real.log (1 - α * x)))
          (α ^ 2 * (2 / (1 - (α * s) ^ 2))) s := by
        convert ((hasDerivAt_log_add_sub hdas).comp s hd_inner).const_mul α using 1
        · rfl
        · ring
      exact hd1.sub hd2
    · have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have has_le : (α * s) ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hα0 hs.1.le) (mul_le_of_le_one_left hs.1.le hα1) 2
      have hfrac : 2 / (1 - (α * s) ^ 2) ≤ 2 / (1 - s ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) hs2]; linarith
      nlinarith [sq_nonneg α]
  let g₀ : ℝ → ℝ := fun s ↦ α ^ 2 * fPhi s - fPhi (α * s)
  have hg₀0 : g₀ 0 = 0 := by simp [g₀]
  suffices 0 ≤ g₀ u by dsimp [g₀] at this; linarith
  rw [← hg₀0]
  have hcont₀ : Continuous g₀ :=
    (continuous_const.mul continuous_fPhi).sub
      (continuous_fPhi.comp (continuous_const.mul continuous_id))
  refine le_of_hasDerivAt_nonneg (f' := g₁) hu0 hcont₀.continuousOn
    (fun s hs ↦ ?_) (fun s hs ↦ hg₁_nonneg s hs.1 (lt_of_lt_of_le hs.2 hu1))
  have hds : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdas : |α * s| < 1 := abs_lt.mpr ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
  have hd_inner : HasDerivAt (fun x : ℝ ↦ α * x) α s := by
    simpa using (hasDerivAt_id' s).const_mul α
  have hd2 : HasDerivAt (fun x : ℝ ↦ fPhi (α * x))
      (α * (Real.log (1 + α * s) - Real.log (1 - α * s))) s := by
    convert (hasDerivAt_fPhi hdas).comp s hd_inner using 1
    · rfl
    · ring
  exact ((hasDerivAt_fPhi hds).const_mul (α ^ 2)).sub hd2

/-- Rational upper bound $\ln 2 \le 1123 / 1620$ via the derivative representation
$\ln 2 = \ln(4/3) - \ln(2/3)$. -/
private lemma log_two_le_rational : Real.log 2 ≤ 1123 / 1620 := by
  let h : ℝ → ℝ := fun s ↦
    2 * s + 2 / 3 * s ^ 3 + 9 / 20 * s ^ 5 - (Real.log (1 + s) - Real.log (1 - s))
  have hh0 : h 0 = 0 := by simp [h]
  have hh_third : 0 ≤ h (1 / 3) := by
    rw [← hh0]
    refine le_of_hasDerivAt_nonneg
      (f' := fun s ↦ 2 + 2 * s ^ 2 + 9 / 4 * s ^ 4 - 2 / (1 - s ^ 2)) (by norm_num)
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ 2 * s + 2 / 3 * s ^ 3 + 9 / 20 * s ^ 5)
          (Set.Icc 0 (1 / 3))).sub (continuousOn_log_add_sub (by norm_num)))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hds : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hp1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul 2
      have hp3 : HasDerivAt (fun x : ℝ ↦ 2 / 3 * x ^ 3) (2 * s ^ 2) s := by
        convert (hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ) using 1; ring
      have hp5 : HasDerivAt (fun x : ℝ ↦ 9 / 20 * x ^ 5) (9 / 4 * s ^ 4) s := by
        convert (hasDerivAt_pow 5 s).const_mul (9 / 20 : ℝ) using 1; ring
      exact ((hp1.add hp3).add hp5).sub (hasDerivAt_log_add_sub hds)
    · have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hs_sq : s ^ 2 ≤ 1 / 9 := by nlinarith [hs.1, hs.2]
      have hid : 2 + 2 * s ^ 2 + 9 / 4 * s ^ 4 - 2 / (1 - s ^ 2) =
          (1 / 4 - 9 / 4 * s ^ 2) * s ^ 4 / (1 - s ^ 2) := by
        field_simp [hs2.ne']; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith) (by positivity)) hs2.le
  have hlog : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  dsimp [h] at hh_third
  rw [hlog] at hh_third
  norm_num at hh_third
  linarith

end AnalyticHelpers

/-! ### Sufficient polynomial conditions and quantum witnesses for `PerSenderProtocolIC` -/

private lemma fPhi_abs_eq (x : ℝ) : fPhi |x| = fPhi x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, fPhi_neg]

private lemma weightedPhi_slice3D_bound {u v lam c₁ c₂ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ lam) (hsum : u + v + lam ≤ 1)
    (hc₁ : |c₁| ≤ 1) (hc₂ : |c₂| ≤ 1)
    (hpoly0 : 2 * u ^ 2 ≤ 1)
    (hpoly1 : 2 * u ^ 2 + v ^ 2 - 2 * u * v * lam + lam ^ 2 / 2 ≤ 1) :
    weightedPhi (1 + c₂ * v) (c₁ * (u + c₂ * lam / 2)) +
      weightedPhi (1 - c₂ * v) (c₁ * (u - c₂ * lam / 2)) ≤ phiInfo c₁ := by
  have hv_le1 : v ≤ 1 := by linarith
  rcases eq_or_lt_of_le hv_le1 with rfl | hv1
  · have hu0 : u = 0 := by linarith
    have hl0 : lam = 0 := by linarith
    simp only [hu0, hl0, mul_zero, zero_div, add_zero, sub_zero, weightedPhi_zero_right]
    exact phiInfo_nonneg hc₁
  · obtain ⟨hc₂_lo, hc₂_hi⟩ := abs_le.mp hc₂
    have hcv_lo : -v ≤ c₂ * v := by nlinarith
    have hcv_hi : c₂ * v ≤ v := by nlinarith
    have hcl_lo : -lam / 2 ≤ c₂ * lam / 2 := by nlinarith
    have hcl_hi : c₂ * lam / 2 ≤ lam / 2 := by nlinarith
    have hw1 : 0 < 1 + c₂ * v := by linarith
    have hw2 : 0 < 1 - c₂ * v := by linarith
    let r₁ : ℝ := |u + c₂ * lam / 2| / (1 + c₂ * v)
    let r₂ : ℝ := |u - c₂ * lam / 2| / (1 - c₂ * v)
    have hr₁0 : 0 ≤ r₁ := div_nonneg (abs_nonneg _) hw1.le
    have hr₁1 : r₁ ≤ 1 :=
      div_le_one_of_le₀ (abs_le.mpr ⟨by linarith, by linarith⟩) hw1.le
    have hr₂0 : 0 ≤ r₂ := div_nonneg (abs_nonneg _) hw2.le
    have hr₂1 : r₂ ≤ 1 :=
      div_le_one_of_le₀ (abs_le.mpr ⟨by linarith, by linarith⟩) hw2.le
    have hf1 : fPhi (c₁ * (u + c₂ * lam / 2) / (1 + c₂ * v)) = fPhi (r₁ * c₁) := by
      rw [← fPhi_abs_eq (c₁ * _ / _), ← fPhi_abs_eq (r₁ * c₁), abs_div, abs_mul,
        abs_of_pos hw1, abs_mul, abs_of_nonneg hr₁0]
      congr 1; dsimp [r₁]; ring
    have hf2 : fPhi (c₁ * (u - c₂ * lam / 2) / (1 - c₂ * v)) = fPhi (r₂ * c₁) := by
      rw [← fPhi_abs_eq (c₁ * _ / _), ← fPhi_abs_eq (r₂ * c₁), abs_div, abs_mul,
        abs_of_pos hw2, abs_mul, abs_of_nonneg hr₂0]
      congr 1; dsimp [r₂]; ring
    have hmul1 := mul_le_mul_of_nonneg_left (fPhi_mul_le hr₁0 hr₁1 hc₁) hw1.le
    have hmul2 := mul_le_mul_of_nonneg_left (fPhi_mul_le hr₂0 hr₂1 hc₁) hw2.le
    have hc₂_sq0 : 0 ≤ c₂ ^ 2 := sq_nonneg c₂
    have hc₂_sq1 : c₂ ^ 2 ≤ 1 := by nlinarith
    have hw_prod : 0 < 1 - c₂ ^ 2 * v ^ 2 := by
      have : (1 + c₂ * v) * (1 - c₂ * v) = 1 - c₂ ^ 2 * v ^ 2 := by ring
      rw [← this]; exact mul_pos hw1 hw2
    have hrat_eq : (1 + c₂ * v) * r₁ ^ 2 + (1 - c₂ * v) * r₂ ^ 2 =
        (2 * u ^ 2 - 2 * u * v * lam * c₂ ^ 2 + lam ^ 2 / 2 * c₂ ^ 2) /
          (1 - c₂ ^ 2 * v ^ 2) := by
      dsimp [r₁, r₂]
      rw [div_pow, div_pow, sq_abs, sq_abs]
      field_simp [hw1.ne', hw2.ne', hw_prod.ne']
      ring
    have hrat_le : (1 + c₂ * v) * r₁ ^ 2 + (1 - c₂ * v) * r₂ ^ 2 ≤ 1 := by
      rw [hrat_eq, div_le_one hw_prod]
      have hlin : 2 * u ^ 2 + c₂ ^ 2 * (v ^ 2 - 2 * u * v * lam + lam ^ 2 / 2) =
          (1 - c₂ ^ 2) * (2 * u ^ 2) +
            c₂ ^ 2 * (2 * u ^ 2 + v ^ 2 - 2 * u * v * lam + lam ^ 2 / 2) := by ring
      linarith [mul_le_of_le_one_right (by linarith : 0 ≤ 1 - c₂ ^ 2) hpoly0,
        mul_le_of_le_one_right hc₂_sq0 hpoly1]
    have hf_nn : 0 ≤ fPhi c₁ := le_trans (sq_nonneg c₁) (sq_le_fPhi hc₁)
    have hsum_f : (1 + c₂ * v) * fPhi (c₁ * (u + c₂ * lam / 2) / (1 + c₂ * v)) +
        (1 - c₂ * v) * fPhi (c₁ * (u - c₂ * lam / 2) / (1 - c₂ * v)) ≤ fPhi c₁ := by
      rw [hf1, hf2]
      calc (1 + c₂ * v) * fPhi (r₁ * c₁) + (1 - c₂ * v) * fPhi (r₂ * c₁)
          ≤ ((1 + c₂ * v) * r₁ ^ 2 + (1 - c₂ * v) * r₂ ^ 2) * fPhi c₁ := by linarith
        _ ≤ 1 * fPhi c₁ := mul_le_mul_of_nonneg_right hrat_le hf_nn
        _ = fPhi c₁ := one_mul _
    rw [weightedPhi_of_ne_zero hw1.ne', weightedPhi_of_ne_zero hw2.ne',
      phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div]
    have h2ne : (2 * Real.log 2 : ℝ) ≠ 0 := two_log_two_pos.ne'
    have hlhs : (1 + c₂ * v) * (fPhi (c₁ * (u + c₂ * lam / 2) / (1 + c₂ * v)) /
          (2 * Real.log 2)) +
        (1 - c₂ * v) * (fPhi (c₁ * (u - c₂ * lam / 2) / (1 - c₂ * v)) /
          (2 * Real.log 2)) =
        ((1 + c₂ * v) * fPhi (c₁ * (u + c₂ * lam / 2) / (1 + c₂ * v)) +
          (1 - c₂ * v) * fPhi (c₁ * (u - c₂ * lam / 2) / (1 - c₂ * v))) /
          (2 * Real.log 2) := by field_simp [h2ne]
    rw [hlhs]
    exact div_le_div_of_nonneg_right hsum_f two_log_two_pos.le

/-- **Sufficient polynomial condition for `PerSenderProtocolIC` on `slice3D α γ lam`**: if
$\alpha, \gamma, \lambda \ge 0$, $\alpha + \gamma + \lambda \le 1$, and both sender polynomials
$2\alpha^2 + s(\gamma^2 - 2\alpha\gamma\lambda + \lambda^2 / 2) \le 1$ and
$2\gamma^2 + s(\alpha^2 - 2\alpha\gamma\lambda + \lambda^2 / 2) \le 1$ hold at the endpoints
$s \in \{0, 1\}$, then `slice3D α γ lam` satisfies `PerSenderProtocolIC` across all channel noise
parameters $\varepsilon_1, \varepsilon_2 \in [0, 1]$. -/
theorem perSenderProtocolIC_slice3D_of_poly {α γ lam : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hl : 0 ≤ lam) (hsum : α + γ + lam ≤ 1)
    (hp0_0 : 2 * α ^ 2 ≤ 1)
    (hp0_1 : 2 * α ^ 2 + γ ^ 2 - 2 * α * γ * lam + lam ^ 2 / 2 ≤ 1)
    (hp1_0 : 2 * γ ^ 2 ≤ 1)
    (hp1_1 : 2 * γ ^ 2 + α ^ 2 - 2 * α * γ * lam + lam ^ 2 / 2 ≤ 1)
    (hp : IsTripartiteCorr (slice3D α γ lam) := isTripartiteCorr_slice3D hα hγ hl hsum) :
    PerSenderProtocolIC (slice3D α γ lam) hp := by
  rw [perSenderProtocolIC_iff]
  intro k ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  set c₁ := 1 - 2 * ε₁
  set c₂ := 1 - 2 * ε₂
  have hc₁ : |c₁| ≤ 1 := abs_le.mpr ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
  have hc₂ : |c₂| ≤ 1 := abs_le.mpr ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  fin_cases k
  · simp only [Fin.zero_eta, sub_zero, ite_true, Fin.sum_univ_two]
    have hmi := fun j : Fin 2 ↦
      slice3D_protocol_mi_sender0 hα hγ hl hsum hε₁0 hε₁1 hε₂0 hε₂1 j
    dsimp only at hmi
    rw [hmi 0, hmi 1, ← phiInfo_eq_infoCapacity_bsc hε₁0 hε₁1]
    have hhalves : ∀ x : ℝ, x / 2 + x / 2 = x := fun x ↦ by ring
    rw [hhalves]
    exact weightedPhi_slice3D_bound hα hγ hl hsum hc₁ hc₂ hp0_0 hp0_1
  · have hk1 : (1 : Fin 2) ≠ 0 := by decide
    have hsub : (1 : Fin 2) - 1 = 0 := by decide
    simp only [Fin.mk_one, hsub, Fin.sum_univ_two]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
    have hmi := fun j : Fin 2 ↦
      slice3D_protocol_mi_sender1 hα hγ hl hsum hε₁0 hε₁1 hε₂0 hε₂1 j
    dsimp only at hmi
    rw [hmi 0, hmi 1, ← phiInfo_eq_infoCapacity_bsc hε₂0 hε₂1]
    have hhalves : ∀ x : ℝ, x / 2 + x / 2 = x := fun x ↦ by ring
    rw [hhalves]
    exact weightedPhi_slice3D_bound hγ hα hl (by linarith) hc₂ hc₁ hp1_0
      (by linarith [hp1_1])

/-- **Sufficiency of the quadratic slice bounds on `isotropicBox3 α γ`**: whenever
$2\alpha^2 + \gamma^2 \le 1$ and $\alpha^2 + 2\gamma^2 \le 1$, `isotropicBox3 α γ` satisfies
`PerSenderProtocolIC` across all channel noise rates $\varepsilon_1, \varepsilon_2 \in [0, 1]$. -/
theorem perSenderProtocolIC_isotropicBox3_of_quadratic {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (hq1 : 2 * α ^ 2 + γ ^ 2 ≤ 1) (hq2 : α ^ 2 + 2 * γ ^ 2 ≤ 1)
    (hp : IsTripartiteCorr (isotropicBox3 α γ) := isTripartiteCorr_isotropicBox3 hα hγ hsum) :
    PerSenderProtocolIC (isotropicBox3 α γ) hp := by
  have hsl : PerSenderProtocolIC (slice3D α γ 0)
      (isTripartiteCorr_slice3D hα hγ le_rfl (by linarith)) :=
    perSenderProtocolIC_slice3D_of_poly hα hγ le_rfl (by linarith)
      (by nlinarith [sq_nonneg γ]) (by linarith)
      (by nlinarith [sq_nonneg α]) (by linarith)
  rw [perSenderProtocolIC_iff] at hsl ⊢
  intro k ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  have hcongr : ∀ j : Fin 2,
      tripartiteRACPMF (isotropicBox3 α γ) hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 =
      tripartiteRACPMF (slice3D α γ 0) (isTripartiteCorr_slice3D hα hγ le_rfl (by linarith))
        (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 :=
    fun j ↦ tripartiteRACPMF_congr_corr (slice3D_zero α γ).symm _ _ _ _ _ _ _ _ _
  simp_rw [hcongr]
  exact hsl k ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1

private lemma two_mul_sq_le_one_of_le_inv_sqrt_two {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / Real.sqrt 2) : 2 * α ^ 2 ≤ 1 ∧ α ≤ 1 := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : α * Real.sqrt 2 ≤ 1 := by
    rwa [le_div_iff₀ hsq2] at hα
  have h2sq : 2 * α ^ 2 ≤ 1 := by
    have hsq : (α * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hα0 hsq2.le) hmul 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith
  exact ⟨h2sq, by nlinarith⟩

/-- Every product isotropic slice correlation `isotropicBox3 α 0` up to Tsirelson's visibility
$\alpha \in [0, 1 / \sqrt{2}]$ satisfies `PerSenderProtocolIC`. -/
theorem perSenderProtocolIC_isotropicBox3_of_gamma_zero {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / Real.sqrt 2)
    (hp : IsTripartiteCorr (isotropicBox3 α 0) :=
      isTripartiteCorr_isotropicBox3 hα0 le_rfl
        (by linarith [(two_mul_sq_le_one_of_le_inv_sqrt_two hα0 hα).2])) :
    PerSenderProtocolIC (isotropicBox3 α 0) hp := by
  obtain ⟨h2α, hα1⟩ := two_mul_sq_le_one_of_le_inv_sqrt_two hα0 hα
  exact perSenderProtocolIC_isotropicBox3_of_quadratic hα0 le_rfl (by linarith)
    (by linarith) (by nlinarith) hp

/-- Quantum-realizable Tsirelson-visibility product box `isotropicBox3 (1 / √2) 0` (attaining
$\beta(\mathcal{A}, \mathcal{B}) = \beta_Q$ and $\beta(\mathcal{B}, \mathcal{E}) = 1/2$) satisfies
`PerSenderProtocolIC`. -/
theorem perSenderProtocolIC_isotropicBox3_of_tsirelson_product :
    ∃ hp : IsTripartiteCorr (isotropicBox3 (1 / Real.sqrt 2) 0),
      PerSenderProtocolIC (isotropicBox3 (1 / Real.sqrt 2) 0) hp ∧
      chshAB (isotropicBox3 (1 / Real.sqrt 2) 0) = tsirelsonBound ∧
      chshBE (isotropicBox3 (1 / Real.sqrt 2) 0) = 1 / 2 := by
  have hα0 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  refine ⟨isTripartiteCorr_isotropicBox3 hα0 le_rfl
      (by linarith [(two_mul_sq_le_one_of_le_inv_sqrt_two hα0 le_rfl).2]),
    perSenderProtocolIC_isotropicBox3_of_gamma_zero hα0 le_rfl, ?_, ?_⟩
  · rw [chshAB_isotropicBox3, tsirelsonBound_def]
  · rw [chshBE_isotropicBox3]; ring

/-- Uniform tripartite white noise `isotropicBox3 0 0` satisfies `PerSenderProtocolIC`. -/
theorem perSenderProtocolIC_whiteNoise :
    PerSenderProtocolIC (isotropicBox3 0 0)
      (isTripartiteCorr_isotropicBox3 le_rfl le_rfl (by norm_num)) :=
  perSenderProtocolIC_isotropicBox3_of_gamma_zero le_rfl (by positivity)

/-! ### Exact quadratic slice bounds and tightness from `PerSenderProtocolIC` -/

private lemma weighted_fPhi_quadratic_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : u + v ≤ 1)
    (hbound : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      (1 + v) * fPhi (c * u / (1 + v)) + (1 - v) * fPhi (c * u / (1 - v)) ≤ fPhi c) :
    2 * u ^ 2 + v ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le (by linarith : v ≤ 1) with rfl | hv1
  · have hu0 : u = 0 := by linarith
    rw [hu0]; norm_num
  · by_contra hgt
    push Not at hgt
    have hv_sub : 0 < 1 - v := sub_pos.mpr hv1
    have hv_add : 0 < 1 + v := by linarith
    have hv2_pos : 0 < 1 - v ^ 2 := by nlinarith
    let δ : ℝ := 2 * u ^ 2 / (1 - v ^ 2) - 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      rw [sub_pos, lt_div_iff₀ hv2_pos]
      linarith
    let c : ℝ := min (1 / 2) (min ((1 - v) / 2) δ)
    have hc_pos : 0 < c := lt_min (by norm_num) (lt_min (by linarith) hδ_pos)
    have hc_half : c ≤ 1 / 2 := min_le_left _ _
    have hc_v : c ≤ (1 - v) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc_δ : c ≤ δ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hcu_le : c * u ≤ 1 - v := by
      have hc1 : c ≤ 1 := by linarith
      have hu_le : u ≤ 1 - v := by linarith
      nlinarith
    have harg1 : |c * u / (1 + v)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hc_pos.le hu) hv_add.le)]
      rw [div_le_one hv_add]
      linarith
    have harg2 : |c * u / (1 - v)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hc_pos.le hu) hv_sub.le)]
      rwa [div_le_one hv_sub]
    have hlo1 : (1 + v) * (c * u / (1 + v)) ^ 2 ≤ (1 + v) * fPhi (c * u / (1 + v)) :=
      mul_le_mul_of_nonneg_left (sq_le_fPhi harg1) hv_add.le
    have hlo2 : (1 - v) * (c * u / (1 - v)) ^ 2 ≤ (1 - v) * fPhi (c * u / (1 - v)) :=
      mul_le_mul_of_nonneg_left (sq_le_fPhi harg2) hv_sub.le
    have hsum_lo : c ^ 2 * (1 + δ) =
        (1 + v) * (c * u / (1 + v)) ^ 2 + (1 - v) * (c * u / (1 - v)) ^ 2 := by
      dsimp [δ]
      have hprod : (1 + v) * (1 - v) = 1 - v ^ 2 := by ring
      field_simp [hv_add.ne', hv_sub.ne', hv2_pos.ne']
      ring
    have hhi : fPhi c ≤ c ^ 2 + c ^ 4 / (6 * (1 - c ^ 2)) :=
      fPhi_le_sq_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hmid := hbound c hc_pos hc_half
    have hineq : c ^ 2 * δ ≤ c ^ 4 / (6 * (1 - c ^ 2)) := by linarith
    have hc2_pos : 0 < 6 * (1 - c ^ 2) := by nlinarith
    rw [le_div_iff₀ hc2_pos] at hineq
    have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hmul_cancel : δ * (6 * (1 - c ^ 2)) ≤ c ^ 2 := by
      nlinarith
    nlinarith

/-- Necessary quadratic condition $2\alpha^2 + \gamma^2 \le 1$ on the two-parameter slice
`isotropicBox3 α γ` from sender $0$ ($\mathcal{A}$) in `PerSenderProtocolIC`. -/
theorem perSenderProtocolIC_quadratic_ab {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    {hp : IsTripartiteCorr (isotropicBox3 α γ)}
    (hic : PerSenderProtocolIC (isotropicBox3 α γ) hp) :
    2 * α ^ 2 + γ ^ 2 ≤ 1 := by
  refine weighted_fPhi_quadratic_bound hα hγ hsum fun c hc0 hchalf ↦ ?_
  have hγ_lt_or : γ ≤ 1 := by linarith
  rcases eq_or_lt_of_le hγ_lt_or with rfl | hγ1
  · have hα0 : α = 0 := by linarith
    rw [hα0]
    simp only [mul_zero, zero_div, fPhi_zero, add_zero]
    exact le_trans (sq_nonneg c) (sq_le_fPhi (abs_le.mpr ⟨by linarith, by linarith⟩))
  · let ε₁ : ℝ := (1 - c) / 2
    have hε₁0 : 0 ≤ ε₁ := by dsimp [ε₁]; linarith
    have hε₁1 : ε₁ ≤ 1 := by dsimp [ε₁]; linarith
    have hc_eq : 1 - 2 * ε₁ = c := by dsimp [ε₁]; ring
    have h0 := (perSenderProtocolIC_iff _ _).mp hic 0 ε₁ 0 hε₁0 hε₁1 le_rfl zero_le_one
    have hsub0 : (1 : Fin 2) - 0 = 1 := rfl
    simp only [hsub0, ite_true, Fin.sum_univ_two] at h0
    have hmi := fun j : Fin 2 ↦
      isotropicBox3_protocol_mi_sender0 hα hγ hsum hε₁0 hε₁1 le_rfl zero_le_one j
    dsimp only at hmi
    rw [hmi 0, hmi 1, ← phiInfo_eq_infoCapacity_bsc hε₁0 hε₁1, hc_eq] at h0
    simp only [mul_zero, sub_zero, one_mul] at h0
    have h1p : 1 + γ ≠ 0 := by linarith
    have h1m : 1 - γ ≠ 0 := by linarith
    rw [weightedPhi_of_ne_zero h1p, weightedPhi_of_ne_zero h1m,
      phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 two_log_two_pos.le
    have h2ne : (2 * Real.log 2 : ℝ) ≠ 0 := two_log_two_pos.ne'
    have hsimp1 : (((1 + γ) * (fPhi (c * α / (1 + γ)) / (2 * Real.log 2)) +
        (1 - γ) * (fPhi (c * α / (1 - γ)) / (2 * Real.log 2))) / 2 +
        ((1 + γ) * (fPhi (c * α / (1 + γ)) / (2 * Real.log 2)) +
        (1 - γ) * (fPhi (c * α / (1 - γ)) / (2 * Real.log 2))) / 2) * (2 * Real.log 2) =
        (1 + γ) * fPhi (c * α / (1 + γ)) + (1 - γ) * fPhi (c * α / (1 - γ)) := by
      field_simp [h2ne]; ring
    have hsimp2 : fPhi c / (2 * Real.log 2) * (2 * Real.log 2) = fPhi c :=
      div_mul_cancel₀ _ h2ne
    linarith

/-- Symmetric necessary quadratic condition $\alpha^2 + 2\gamma^2 \le 1$ on `isotropicBox3 α γ`
from sender $1$ ($\mathcal{E}$) in `PerSenderProtocolIC`. -/
theorem perSenderProtocolIC_quadratic_be {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    {hp : IsTripartiteCorr (isotropicBox3 α γ)}
    (hic : PerSenderProtocolIC (isotropicBox3 α γ) hp) :
    α ^ 2 + 2 * γ ^ 2 ≤ 1 := by
  have hsymm : 2 * γ ^ 2 + α ^ 2 ≤ 1 := by
    refine weighted_fPhi_quadratic_bound hγ hα (by linarith) fun c hc0 hchalf ↦ ?_
    have hα_le : α ≤ 1 := by linarith
    rcases eq_or_lt_of_le hα_le with rfl | hα1
    · have hγ0 : γ = 0 := by linarith
      rw [hγ0]
      simp only [mul_zero, zero_div, fPhi_zero, add_zero]
      exact le_trans (sq_nonneg c) (sq_le_fPhi (abs_le.mpr ⟨by linarith, by linarith⟩))
    · let ε₂ : ℝ := (1 - c) / 2
      have hε₂0 : 0 ≤ ε₂ := by dsimp [ε₂]; linarith
      have hε₂1 : ε₂ ≤ 1 := by dsimp [ε₂]; linarith
      have hc_eq : 1 - 2 * ε₂ = c := by dsimp [ε₂]; ring
      have h1 := (perSenderProtocolIC_iff _ _).mp hic 1 0 ε₂ le_rfl zero_le_one hε₂0 hε₂1
      have hk1 : (1 : Fin 2) ≠ 0 := by decide
      have hsub : (1 : Fin 2) - 1 = 0 := by decide
      simp only [hsub, Fin.sum_univ_two] at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)] at h1
      have hmi := fun j : Fin 2 ↦
        isotropicBox3_protocol_mi_sender1 hα hγ hsum le_rfl zero_le_one hε₂0 hε₂1 j
      dsimp only at hmi
      rw [hmi 0, hmi 1, ← phiInfo_eq_infoCapacity_bsc hε₂0 hε₂1, hc_eq] at h1
      simp only [mul_zero, sub_zero, one_mul] at h1
      have h1p : 1 + α ≠ 0 := by linarith
      have h1m : 1 - α ≠ 0 := by linarith
      rw [weightedPhi_of_ne_zero h1p, weightedPhi_of_ne_zero h1m,
        phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 two_log_two_pos.le
      have h2ne : (2 * Real.log 2 : ℝ) ≠ 0 := two_log_two_pos.ne'
      have hsimp1 : (((1 + α) * (fPhi (c * γ / (1 + α)) / (2 * Real.log 2)) +
          (1 - α) * (fPhi (c * γ / (1 - α)) / (2 * Real.log 2))) / 2 +
          ((1 + α) * (fPhi (c * γ / (1 + α)) / (2 * Real.log 2)) +
          (1 - α) * (fPhi (c * γ / (1 - α)) / (2 * Real.log 2))) / 2) * (2 * Real.log 2) =
          (1 + α) * fPhi (c * γ / (1 + α)) + (1 - α) * fPhi (c * γ / (1 - α)) := by
        field_simp [h2ne]; ring
      have hsimp2 : fPhi c / (2 * Real.log 2) * (2 * Real.log 2) = fPhi c :=
        div_mul_cancel₀ _ h2ne
      linarith
  linarith

/-- **Exact quadratic characterization of `PerSenderProtocolIC` on the two-parameter slice**:
for $0 \le \alpha$, $0 \le \gamma$, and $\alpha + \gamma \le 1$, `isotropicBox3 α γ` satisfies
`PerSenderProtocolIC` if and only if $2\alpha^2 + \gamma^2 \le 1$ and $\alpha^2 + 2\gamma^2 \le
1$. -/
theorem perSenderProtocolIC_isotropicBox3_iff {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) {hp : IsTripartiteCorr (isotropicBox3 α γ)} :
    PerSenderProtocolIC (isotropicBox3 α γ) hp ↔
      2 * α ^ 2 + γ ^ 2 ≤ 1 ∧ α ^ 2 + 2 * γ ^ 2 ≤ 1 :=
  ⟨fun hic ↦ ⟨perSenderProtocolIC_quadratic_ab hα hγ hsum hic,
      perSenderProtocolIC_quadratic_be hα hγ hsum hic⟩,
    fun ⟨hq1, hq2⟩ ↦ perSenderProtocolIC_isotropicBox3_of_quadratic hα hγ hsum hq1 hq2 hp⟩

/-- Any slice correlation `isotropicBox3 α γ` obeying `PerSenderProtocolIC` satisfies the full
three-branch monogamy inequality
$\beta(\mathcal{B}, \mathcal{E}) \le f_{\mathcal{IC}}^M(\beta(\mathcal{A}, \mathcal{B}))$. -/
theorem perSenderProtocolIC_chshBE_le_icSliceBound {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) {hp : IsTripartiteCorr (isotropicBox3 α γ)}
    (hic : PerSenderProtocolIC (isotropicBox3 α γ) hp) :
    chshBE (isotropicBox3 α γ) ≤ icSliceBound (chshAB (isotropicBox3 α γ)) := by
  have hq1 := perSenderProtocolIC_quadratic_ab hα hγ hsum hic
  have hq2 := perSenderProtocolIC_quadratic_be hα hγ hsum hic
  rw [chshBE_isotropicBox3, chshAB_isotropicBox3, icSliceBound_def,
    show 2 * ((1 + α) / 2) - 1 = α by ring]
  have hmin : γ ≤ min (1 - α) (min (Real.sqrt (1 - 2 * α ^ 2)) (Real.sqrt ((1 - α ^ 2) / 2))) :=
    le_min (by linarith)
      (le_min (Real.le_sqrt_of_sq_le (by linarith)) (Real.le_sqrt_of_sq_le (by linarith)))
  linarith

/-- **Tightness of `icSliceBound` across $[1/2, \beta_Q]$**: for every $\beta \in [1/2, \beta_Q]$,
there exists a valid no-signaling slice correlation `isotropicBox3 α γ` satisfying
`PerSenderProtocolIC` with $\beta(\mathcal{A}, \mathcal{B}) = \beta$ and
$\beta(\mathcal{B}, \mathcal{E}) = f_{\mathcal{IC}}^M(\beta)$. -/
theorem exists_isotropicBox3_achieving_icSliceBound {b : ℝ} (hb0 : 1 / 2 ≤ b)
    (hb1 : b ≤ tsirelsonBound) :
    ∃ (α γ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1),
      PerSenderProtocolIC (isotropicBox3 α γ) (isTripartiteCorr_isotropicBox3 hα hγ hsum) ∧
      chshAB (isotropicBox3 α γ) = b ∧
      chshBE (isotropicBox3 α γ) = icSliceBound b := by
  let α : ℝ := 2 * b - 1
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα_hi : α ≤ 1 / Real.sqrt 2 := by
    dsimp [α]; rw [tsirelsonBound_def] at hb1; linarith
  obtain ⟨h2α, hα1⟩ := two_mul_sq_le_one_of_le_inv_sqrt_two hα0 hα_hi
  let γ : ℝ := min (1 - α) (min (Real.sqrt (1 - 2 * α ^ 2)) (Real.sqrt ((1 - α ^ 2) / 2)))
  have hγ0 : 0 ≤ γ := le_min (by linarith) (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hγ_le1 : γ ≤ 1 - α := min_le_left _ _
  have hγ_le2 : γ ≤ Real.sqrt (1 - 2 * α ^ 2) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ_le3 : γ ≤ Real.sqrt ((1 - α ^ 2) / 2) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hsum : α + γ ≤ 1 := by linarith
  have hq1 : 2 * α ^ 2 + γ ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ hγ0 hγ_le2 2
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith
  have hq2 : α ^ 2 + 2 * γ ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ hγ0 hγ_le3 2
    rw [Real.sq_sqrt (by nlinarith)] at hsq
    linarith
  refine ⟨α, γ, hα0, hγ0, hsum,
    perSenderProtocolIC_isotropicBox3_of_quadratic hα0 hγ0 hsum hq1 hq2,
    by rw [chshAB_isotropicBox3]; dsimp [α]; ring,
    by rw [chshBE_isotropicBox3, icSliceBound_def]⟩

/-! ### Comparison of no-signaling, multipartite $\mathcal{IC}$, and quantum monogamy curves -/

/-- At $\beta = 1/2$ ($\alpha = 0$), `icSliceBound` equals Tsirelson's bound $\beta_Q$ (matching
the left endpoint of the solid orange curve in `\label{fig:slice}`). -/
theorem icSliceBound_half : icSliceBound (1 / 2) = tsirelsonBound := by
  rw [icSliceBound_def, tsirelsonBound_def]
  have h0 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  rw [h0]
  have hsq1 : Real.sqrt (1 - 2 * (0 : ℝ) ^ 2) = 1 := by norm_num
  have hsq2 : Real.sqrt ((1 - (0 : ℝ) ^ 2) / 2) = 1 / Real.sqrt 2 := by
    rw [show (1 - (0 : ℝ) ^ 2) / 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [sub_zero, hsq1, hsq2]
  have hle : 1 / Real.sqrt 2 ≤ 1 := (two_mul_sq_le_one_of_le_inv_sqrt_two (by positivity) le_rfl).2
  rw [min_eq_right hle, min_eq_right hle]

/-- Strict tightening over no-signaling monogamy on the low-$\beta$ arc $[1/2, 2/3)$: for every
$\beta \in [1/2, 2/3)$, $f_{\mathcal{IC}}^M(\beta) < f_{NS}^M(\beta)$ via the sender-$1$ quadratic
branch $\alpha^2 + 2\gamma^2 \le 1$. -/
theorem icSliceBound_lt_nsMonogamyBound_low {b : ℝ} (hb0 : 1 / 2 ≤ b) (hb1 : b < 2 / 3) :
    icSliceBound b < nsMonogamyBound b := by
  rw [icSliceBound_def, nsMonogamyBound_def]
  set α := 2 * b - 1
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α < 1 / 3 := by linarith
  have h1mα : 0 < 1 - α := by linarith
  have hsq_lt : Real.sqrt ((1 - α ^ 2) / 2) < 1 - α := by
    refine (Real.sqrt_lt' h1mα).mpr ?_
    have hpos : 0 < (1 - α) * (1 - 3 * α) := mul_pos h1mα (by linarith)
    linarith [show (1 - α) ^ 2 - (1 - α ^ 2) / 2 = (1 - α) * (1 - 3 * α) / 2 by ring]
  have hmin_lt : min (1 - α)
      (min (Real.sqrt (1 - 2 * α ^ 2)) (Real.sqrt ((1 - α ^ 2) / 2))) < 1 - α :=
    min_lt_iff.mpr (Or.inr (lt_of_le_of_lt (min_le_right _ _) hsq_lt))
  linarith

/-- On the middle linear segment $[2/3, 5/6]$, the multipartite $\mathcal{IC}$ slice bound
coincides with the linear no-signaling monogamy bound $f_{NS}^M(\beta) = 3/2 - \beta$. -/
theorem icSliceBound_eq_nsMonogamyBound_mid {b : ℝ} (hb0 : 2 / 3 ≤ b) (hb1 : b ≤ 5 / 6) :
    icSliceBound b = nsMonogamyBound b := by
  rw [icSliceBound_def, nsMonogamyBound_def]
  set α := 2 * b - 1
  have hα0 : 1 / 3 ≤ α := by linarith
  have hα1 : α ≤ 2 / 3 := by linarith
  have hle1 : 1 - α ≤ Real.sqrt (1 - 2 * α ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hle2 : 1 - α ≤ Real.sqrt ((1 - α ^ 2) / 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [min_eq_left (le_min hle1 hle2)]
  ring

/-- At the transition value $\beta = 5/6$, both `icSliceBound` and `nsMonogamyBound` equal
$2/3$. -/
theorem icSliceBound_eq_nsMonogamyBound_at_five_sixths :
    icSliceBound (5 / 6) = nsMonogamyBound (5 / 6) :=
  icSliceBound_eq_nsMonogamyBound_mid (by norm_num) le_rfl

/-- Strict tightening over no-signaling monogamy across $(5/6, \beta_Q]$: for every
$\beta \in (5/6, \beta_Q]$, $f_{\mathcal{IC}}^M(\beta) < f_{NS}^M(\beta)$. -/
theorem icSliceBound_lt_nsMonogamyBound {b : ℝ} (hb0 : 5 / 6 < b) (hb1 : b ≤ tsirelsonBound) :
    icSliceBound b < nsMonogamyBound b := by
  rw [icSliceBound_def, nsMonogamyBound_def]
  set α := 2 * b - 1
  have hα_lo : 2 / 3 < α := by linarith
  have hα_hi : α ≤ 1 / Real.sqrt 2 := by
    rw [tsirelsonBound_def] at hb1; linarith
  obtain ⟨h2α, _⟩ := two_mul_sq_le_one_of_le_inv_sqrt_two (by linarith) hα_hi
  have h1mα : 0 < 1 - α := by
    have hlt := tsirelsonBound_bounds.2
    linarith
  have hsq_lt : Real.sqrt (1 - 2 * α ^ 2) < 1 - α :=
    (Real.sqrt_lt' h1mα).mpr (by nlinarith)
  have hmin_lt : min (1 - α)
      (min (Real.sqrt (1 - 2 * α ^ 2)) (Real.sqrt ((1 - α ^ 2) / 2))) < 1 - α :=
    min_lt_iff.mpr (Or.inr (lt_of_le_of_lt (min_le_left _ _) hsq_lt))
  linarith

/-- At Tsirelson's bound $\beta_Q$, the quantum monogamy upper bound equals $1/2$. -/
@[simp] theorem quantumMonogamyBound_tsirelsonBound :
    quantumMonogamyBound tsirelsonBound = 1 / 2 := by
  rw [quantumMonogamyBound_def, tsirelsonBound_def]
  have hsub : (1 + 1 / Real.sqrt 2) / 2 - 1 / 2 = 1 / (2 * Real.sqrt 2) := by ring
  rw [hsub]
  have hsq : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsq, sub_self, Real.sqrt_zero, add_zero]

/-- At Tsirelson's bound $\beta_Q$, the multipartite $\mathcal{IC}$ slice bound equals $1/2$. -/
@[simp] theorem icSliceBound_tsirelsonBound :
    icSliceBound tsirelsonBound = 1 / 2 := by
  rw [icSliceBound_def, tsirelsonBound_def,
    show 2 * ((1 + 1 / Real.sqrt 2) / 2) - 1 = 1 / Real.sqrt 2 by ring]
  have hsq : 1 - 2 * (1 / Real.sqrt 2) ^ 2 = 0 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsq, Real.sqrt_zero, min_eq_left (Real.sqrt_nonneg _)]
  have h1m : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have hlt := tsirelsonBound_bounds.2
    rw [tsirelsonBound_def] at hlt; linarith
  rw [min_eq_right h1m, add_zero]

/-- Across the entire quantum-realizable interval $[1/2, \beta_Q]$, the quantum monogamy curve lies
below or on the multipartite $\mathcal{IC}$ slice bound:
$f_Q^M(\beta) \le f_{\mathcal{IC}}^M(\beta)$. -/
theorem quantumMonogamyBound_le_icSliceBound {b : ℝ} (hb0 : 1 / 2 ≤ b)
    (hb1 : b ≤ tsirelsonBound) :
    quantumMonogamyBound b ≤ icSliceBound b := by
  rw [quantumMonogamyBound_def, icSliceBound_def]
  set α := 2 * b - 1
  have hα0 : 0 ≤ α := by linarith
  have hα_hi : α ≤ 1 / Real.sqrt 2 := by
    rw [tsirelsonBound_def] at hb1; linarith
  obtain ⟨h2α, hα1⟩ := two_mul_sq_le_one_of_le_inv_sqrt_two hα0 hα_hi
  have hrad : 1 / 8 - (b - 1 / 2) ^ 2 = (1 - 2 * α ^ 2) / 8 := by
    have hb_eq : b - 1 / 2 = α / 2 := by dsimp [α]; ring
    rw [hb_eq]; ring
  rw [hrad]
  have h2sqrt : 2 * Real.sqrt ((1 - 2 * α ^ 2) / 8) = Real.sqrt ((1 - 2 * α ^ 2) / 2) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * Real.sqrt ((1 - 2 * α ^ 2) / 8)
        = Real.sqrt 4 * Real.sqrt ((1 - 2 * α ^ 2) / 8) := by rw [← h4]
      _ = Real.sqrt (4 * ((1 - 2 * α ^ 2) / 8)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt ((1 - 2 * α ^ 2) / 2) := by congr 1; ring
  have hle1 : Real.sqrt ((1 - 2 * α ^ 2) / 2) ≤ 1 - α :=
    (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith [sq_nonneg (1 - 2 * α)]⟩
  have hle2 : Real.sqrt ((1 - 2 * α ^ 2) / 2) ≤ Real.sqrt (1 - 2 * α ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hle3 : Real.sqrt ((1 - 2 * α ^ 2) / 2) ≤ Real.sqrt ((1 - α ^ 2) / 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
  have hmin : 2 * Real.sqrt ((1 - 2 * α ^ 2) / 8) ≤
      min (1 - α) (min (Real.sqrt (1 - 2 * α ^ 2)) (Real.sqrt ((1 - α ^ 2) / 2))) := by
    rw [h2sqrt]
    exact le_min hle1 (le_min hle2 hle3)
  linarith

/-! ### Result 1: Tsirelson monogamy on the slice under per-sender $\mathcal{IC}$ -/

/-- **Tsirelson monogamy on the slice under per-sender multipartite $\mathcal{IC}$**: when
$\mathcal{A}$ and $\mathcal{B}$ attain the maximum quantum CHSH value
$\beta(\mathcal{A}, \mathcal{B}) = \beta_Q$ on `isotropicBox3 α γ`, `PerSenderProtocolIC` forces
$\gamma = 0$, $\beta(\mathcal{B}, \mathcal{E}) = 1/2 = f_Q^M(\beta_Q)$, and complete product
factorization with uniform white noise on $\mathcal{E}$. -/
theorem repaired_result1_tsirelson_monogamy {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) {hp : IsTripartiteCorr (isotropicBox3 α γ)}
    (hic : PerSenderProtocolIC (isotropicBox3 α γ) hp)
    (hAB : chshAB (isotropicBox3 α γ) = tsirelsonBound) :
    γ = 0 ∧
      chshBE (isotropicBox3 α γ) = 1 / 2 ∧
      isotropicBox3 α γ = fun x y _ a b _ ↦
        (1 / 2 : ℝ) * isotropicBox2 (1 / Real.sqrt 2) x y a b := by
  have hα_eq : α = 1 / Real.sqrt 2 := by
    rw [chshAB_isotropicBox3, tsirelsonBound_def] at hAB
    linarith
  have h2α : 2 * α ^ 2 = 1 := by
    rw [hα_eq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hquad := perSenderProtocolIC_quadratic_ab hα hγ hsum hic
  have hγ0 : γ = 0 := by nlinarith [sq_nonneg γ]
  refine ⟨hγ0, ?_, ?_⟩
  · rw [chshBE_isotropicBox3, hγ0]; ring
  · ext x y z a b e
    rw [isotropicBox3_apply, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply, hα_eq, hγ0]
    split_ifs <;> ring

/-! ### Result 2: DIQKD security against individual attacks on `[8471 / 10000, tsirelsonBound]` -/

/-- No-signaling monogamy never satisfies the individual-attack DIQKD security threshold in the
quantum-realizable range $[1/2, \beta_Q]$. -/
theorem not_diqkdSecurityCond_nsMonogamyBound {b : ℝ} (hb0 : 1 / 2 ≤ b)
    (hb1 : b ≤ tsirelsonBound) :
    ¬ diqkdSecurityCond nsMonogamyBound b := by
  rw [diqkdSecurityCond_iff, nsMonogamyBound_def, not_lt]
  have hb_lt : b < 6 / 7 := lt_of_le_of_lt hb1 tsirelsonBound_bounds.2
  have hent_mono : bitEntropy (6 / 7) ≤ bitEntropy b :=
    bitEntropy_antiOn_half_one hb0 hb_lt.le (by norm_num)
  have hent_eq : bitEntropy (6 / 7) = 1 - fPhi (5 / 7) / (2 * Real.log 2) := by
    have hphi := phiInfo_def (5 / 7)
    rw [show (1 + (5 / 7 : ℝ)) / 2 = 6 / 7 by norm_num, phiInfo_eq_fPhi_div] at hphi
    linarith
  have hf_hi : fPhi (5 / 7) ≤ 4225 / 7056 := by
    have h := fPhi_le_sq_add (t := 5 / 7) (by norm_num)
    norm_num at h
    exact h
  have h2log_lo : 37 / 30 ≤ 2 * Real.log 2 := by
    have h := sextic_le_fPhi (t := 1) (by norm_num)
    rw [fPhi_one] at h
    norm_num at h
    exact h
  have hdiv_hi : fPhi (5 / 7) / (2 * Real.log 2) ≤ 4 / 7 := by
    rw [div_le_iff₀ two_log_two_pos]
    linarith
  linarith

/-- The multipartite $\mathcal{IC}$ slice bound satisfies the DIQKD security criterion
$h_2(\beta) < 3 - 4 f_{\mathcal{IC}}^M(\beta)$ across the entire interval
$[8471 / 10000, \beta_Q]$. -/
theorem diqkdSecurityCond_icSliceBound {b : ℝ} (hb0 : 8471 / 10000 ≤ b)
    (hb1 : b ≤ tsirelsonBound) :
    diqkdSecurityCond icSliceBound b := by
  rw [diqkdSecurityCond_iff]
  let b₀ : ℝ := 8471 / 10000
  let α₀ : ℝ := 3471 / 5000
  have hb_lt_one : b ≤ 1 := le_trans hb1 (le_of_lt (lt_trans tsirelsonBound_bounds.2 (by norm_num)))
  have hent_le : bitEntropy b ≤ bitEntropy b₀ :=
    bitEntropy_antiOn_half_one (by dsimp [b₀]; norm_num) hb0 hb_lt_one
  have hic_b₀ : icSliceBound b₀ = (1 + Real.sqrt (1 - 2 * α₀ ^ 2)) / 2 := by
    rw [icSliceBound_def, show 2 * b₀ - 1 = α₀ by dsimp [b₀, α₀]; norm_num]
    have hle_inner : Real.sqrt (1 - 2 * α₀ ^ 2) ≤ Real.sqrt ((1 - α₀ ^ 2) / 2) :=
      Real.sqrt_le_sqrt (by dsimp [α₀]; norm_num)
    have hle_outer : Real.sqrt (1 - 2 * α₀ ^ 2) ≤ 1 - α₀ :=
      (Real.sqrt_le_iff).mpr ⟨by dsimp [α₀]; norm_num, by dsimp [α₀]; norm_num⟩
    rw [min_eq_left hle_inner, min_eq_right hle_outer]
  have hic_le : icSliceBound b ≤ icSliceBound b₀ := by
    rw [icSliceBound_def, hic_b₀]
    set α := 2 * b - 1
    have hα_ge : α₀ ≤ α := by dsimp [α, α₀, b₀] at *; linarith
    have hsub_le : 1 - 2 * α ^ 2 ≤ 1 - 2 * α₀ ^ 2 := by
      have hα₀_pos : 0 ≤ α₀ := by dsimp [α₀]; norm_num
      nlinarith
    have hmin_le : min (1 - α)
        (min (Real.sqrt (1 - 2 * α ^ 2)) (Real.sqrt ((1 - α ^ 2) / 2))) ≤
        Real.sqrt (1 - 2 * α₀ ^ 2) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Real.sqrt_le_sqrt hsub_le))
    exact div_le_div_of_nonneg_right (add_le_add le_rfl hmin_le) (by norm_num)
  suffices hsec₀ : bitEntropy b₀ < 3 - 4 * icSliceBound b₀ by linarith
  have hent₀ : bitEntropy b₀ = 1 - fPhi α₀ / (2 * Real.log 2) := by
    have hphi := phiInfo_def α₀
    rw [show (1 + α₀) / 2 = b₀ by dsimp [b₀, α₀]; norm_num, phiInfo_eq_fPhi_div] at hphi
    linarith
  rw [hent₀, hic_b₀]
  have hsqrt_lt : 2 * Real.sqrt (1 - 2 * α₀ ^ 2) < 1903 / 5000 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 2 * Real.sqrt (1 - 2 * α₀ ^ 2) = Real.sqrt (4 * (1 - 2 * α₀ ^ 2)) := by
      calc 2 * Real.sqrt (1 - 2 * α₀ ^ 2)
          = Real.sqrt 4 * Real.sqrt (1 - 2 * α₀ ^ 2) := by rw [← h4]
        _ = Real.sqrt (4 * (1 - 2 * α₀ ^ 2)) := (Real.sqrt_mul (by norm_num) _).symm
    rw [h2]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by dsimp [α₀]; norm_num)
  have hf_lo : α₀ ^ 2 + α₀ ^ 4 / 6 + α₀ ^ 6 / 15 ≤ fPhi α₀ :=
    sextic_le_fPhi (by dsimp [α₀]; norm_num)
  have hlog_hi : 2 * Real.log 2 ≤ 1123 / 810 := by linarith [log_two_le_rational]
  have hdiv_gt : 1903 / 5000 < fPhi α₀ / (2 * Real.log 2) := by
    rw [lt_div_iff₀ two_log_two_pos]
    have hnum : (1903 : ℝ) / 5000 * (1123 / 810) < α₀ ^ 2 + α₀ ^ 4 / 6 + α₀ ^ 6 / 15 := by
      dsimp [α₀]; norm_num
    linarith
  linarith

/-- **DIQKD security on the slice under per-sender multipartite $\mathcal{IC}$**: for any valid
slice correlation `isotropicBox3 α γ` obeying `PerSenderProtocolIC` whose $\mathcal{AB}$ CHSH
value lies in $[8471 / 10000, \beta_Q]$, the individual-attack security inequality
$h_2(\beta(\mathcal{A}, \mathcal{B})) < 3 - 4 \beta(\mathcal{B}, \mathcal{E})$ holds. -/
theorem repaired_result2_diqkd_security {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) {hp : IsTripartiteCorr (isotropicBox3 α γ)}
    (hic : PerSenderProtocolIC (isotropicBox3 α γ) hp)
    (hlo : 8471 / 10000 ≤ chshAB (isotropicBox3 α γ))
    (hhi : chshAB (isotropicBox3 α γ) ≤ tsirelsonBound) :
    bitEntropy (chshAB (isotropicBox3 α γ)) < 3 - 4 * chshBE (isotropicBox3 α γ) := by
  have hmono := perSenderProtocolIC_chshBE_le_icSliceBound hα hγ hsum hic
  have hsec := (diqkdSecurityCond_iff _ _).mp (diqkdSecurityCond_icSliceBound hlo hhi)
  linarith

/-- Joint non-vacuity across the entire secure quantum regime: every CHSH value
$\beta \in [8471 / 10000, \beta_Q]$ is attained by a valid no-signaling correlation on the slice
satisfying `PerSenderProtocolIC` and strict DIQKD security. -/
theorem exists_slice_correlation_diqkd_secure {b : ℝ} (hb0 : 8471 / 10000 ≤ b)
    (hb1 : b ≤ tsirelsonBound) :
    ∃ (α γ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1),
      PerSenderProtocolIC (isotropicBox3 α γ)
        (isTripartiteCorr_isotropicBox3 hα hγ hsum) ∧
      chshAB (isotropicBox3 α γ) = b ∧
      bitEntropy (chshAB (isotropicBox3 α γ)) < 3 - 4 * chshBE (isotropicBox3 α γ) := by
  let α : ℝ := 2 * b - 1
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα_hi : α ≤ 1 / Real.sqrt 2 := by
    dsimp [α]; rw [tsirelsonBound_def] at hb1; linarith
  have hsum : α + 0 ≤ 1 := by
    linarith [(two_mul_sq_le_one_of_le_inv_sqrt_two hα0 hα_hi).2]
  have hic := perSenderProtocolIC_isotropicBox3_of_gamma_zero hα0 hα_hi
    (isTripartiteCorr_isotropicBox3 hα0 le_rfl hsum)
  have hAB : chshAB (isotropicBox3 α 0) = b := by
    rw [chshAB_isotropicBox3]; dsimp [α]; ring
  refine ⟨α, 0, hα0, le_rfl, hsum, hic, hAB,
    repaired_result2_diqkd_security hα0 le_rfl hsum hic (hAB ▸ hb0) (hAB ▸ hb1)⟩

end Papers.arxiv_2405_20115

end
