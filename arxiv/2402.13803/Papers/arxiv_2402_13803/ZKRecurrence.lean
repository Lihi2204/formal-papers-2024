module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.CollisionBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Zhou–Kadanoff Fixed-Point Setup and Bootstrap Constants

Formalization of the Zhou–Kadanoff homography fixed-point setup, stability thresholds, and
explicit bootstrap constants (`zkAlpha`, `zkPhiMinus`, `zkDelta₁`–`zkDelta₅`, `zkCη`, `zkH₄`,
`zkH₅`, `zkV₀`, `zkV₁`, `zkDeltaX`, `zkX₀Bound`, `zkDeltaTheta`, `zkZetaBar`, `zkSepBar`,
`zkEtaBar`) from Section 4.3 of Théophile Dolmaire and
Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$*
(`arXiv:2402.13803`).

## Main declarations

- Fixed-point setup: `zkAlpha`, `zkPhiMinus`, `r_lt_one_of_lt_stabi`,
  `two_mul_rpow_one_third_div_lt_one`, `four_mul_sqrt_div_lt`, `zkAlpha_pos`, `zkAlpha_lt_one`,
  `four_mul_lt_zkAlpha_sq`, `zkPhiMinus_pos`, `zkPhiMinus_lt_half_zkAlpha`, `zkPhiMinus_mul_sub`,
  `zkAlpha_sub_zkPhiMinus_pos`, `zkAlpha_sub_zkPhiMinus_lt_one`,
  `div_zkAlpha_sub_zkPhiMinus_sq_lt_one`, `zkPhiMinus_div_sq_lt_one`.
- Bootstrap constants and `_def` lemmas: `zkDelta₁`, `zkDelta₂`, `zkDelta₃`, `zkCη`, `zkCη_def`,
  `zkH₄`, `zkDelta₄`, `zkH₅`, `zkDelta₅`, `zkV₀`, `zkV₀_def`, `zkV₁`, `zkV₁_def`, `zkDeltaX`,
  `zkX₀Bound`, `zkDeltaTheta`, `zkZetaBar`, `zkSepBar`, `zkEtaBar`.
- Positivity and threshold bounds: `zkDelta₁_pos`, `zkDelta₂_pos`, `zkDelta₃_pos`,
  `zkDelta₃_lt_half`, `zkCη_pos`, `zkCη_lt_one`, `zkH₄_pos`, `zkH₄_lt_half`, `zkDelta₄_pos`,
  `zkH₅_pos`, `zkH₅_lt_half`, `zkDelta₅_pos`, `zkV₀_pos`, `zkV₀_lt_zkV₁`, `zkV₁_lt_one`,
  `zkV₁_pos`, `zkV₁_div_zkV₀_mul_one_sub_zkH₅`, `zkDeltaX_pos`, `zkX₀Bound_pos`,
  `zkX₀Bound_lt_zkDeltaX`, `zkDeltaTheta_pos`, `zkZetaBar_pos`, `zkSepBar_pos`, `zkEtaBar_pos`,
  `zkZetaBar_lt_one`, `zkSepBar_lt_one`.

## Source correspondence

Corresponds to `main.tex`, Section 4.2–4.3 (lines 1105–1356,
proof setup for `\label{THEORSS4.1ExistenCollapse}`):
- Critical restitution thresholds $r_{\mathrm{exist}} = 7 - 4\sqrt{3}$ and
  $r_{\mathrm{stabi}} = 9 - 4\sqrt{5}$, and fixed-point stability inequalities
  (`\eqref{EQUATSS4.1DerivFonctF_1P-}`): `two_mul_rpow_one_third_div_lt_one`,
  `four_mul_sqrt_div_lt`, `div_zkAlpha_sub_zkPhiMinus_sq_lt_one`, `zkPhiMinus_div_sq_lt_one`.
- Explicit bootstrap constants (`\eqref{EQUATSS4.1Quantite_C_eta_}`,
  `\eqref{EQUATSS4.1DefinDeltxDelty}`–`\eqref{EQUATSS4.1DefinBorne_d_0_}`):
  `zkDelta₁`–`zkDelta₅`, `zkCη`, `zkH₄`, `zkH₅`, `zkV₀`, `zkV₁`, `zkDeltaX`, `zkX₀Bound`,
  `zkDeltaTheta`, `zkZetaBar`, `zkSepBar`, `zkEtaBar`.

## Formalization Notes

Several inequalities in the proof of `\label{THEORSS4.1ExistenCollapse}` in `main.tex` require
repaired formulations to close the induction:
- `main.tex:1185`: `\eqref{EQUATSS4.1ThExiCondiTheta}` reverses the inequality on $-\cos\theta_0$;
  stability of $\varphi_{1,\alpha_0}^-$ and $\varphi_{1,\alpha_0}^- / (\alpha_0 -
  \varphi_{1,\alpha_0}^-)^2 < 1$ require $2r^{1/3}(1+r^{1/3})/(1+r) < -\cos\theta_0 \le 1$.
- `main.tex:1317`: the third term of $|W_{c,n+1}|^2$ carries $(1+r)^2/2$ instead of $(1+r)^2/4$.
- `main.tex:1332`: $\delta_x$ omits $\frac{V_0}{V_1}\frac{\delta_2^2 h_5}{12}$, which is needed at
  `main.tex:1570` for all $n \ge 0$.
- `main.tex:1345`: $\overline{\eta}$ sums its final remainder coefficients instead of taking their
  `min`, and uses $1/33$ in place of $(1 - C_\eta)/56$ in the angle-drift bound.
- `main.tex:1349`: $\overline{\zeta}$ sums coefficients in its third entry instead of taking their
  `min`, and uses denominator factor $3$ instead of $6$ in the second entry.
- `main.tex:1410, 1415`: the velocity-drift bounds omit absolute value bars around
  $|W_{c,n}|^2 - |W_{s,0}|^2$, $|W_{s,n}|^2 - |W_{c,0}|^2$, etc., needed to preserve $V_0 \le
  |W_{\cdot,n}|^2$.
- `main.tex:1559`: the factor $(1 + d_n)$ in $\zeta_{n+1}$ is dropped in line 1567 and must be
  absorbed by smallness bounds on $d_n$ in $\overline{d}$ and $\overline{\eta}$.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Fixed-point setup and bootstrap constants -/

section BootstrapConstants

/-- Linear coefficient `\alpha_0 = (1 + r)/2 * cosNeg`. -/
noncomputable def zkAlpha (r cosNeg : ℝ) : ℝ := (1 + r) / 2 * cosNeg

theorem zkAlpha_def (r cosNeg : ℝ) : zkAlpha r cosNeg = (1 + r) / 2 * cosNeg := rfl

/-- Stable fixed point `\varphi^- = (\alpha_0 - \sqrt{\alpha_0^2 - 4r}) / 2`. -/
noncomputable def zkPhiMinus (r cosNeg : ℝ) : ℝ :=
  (zkAlpha r cosNeg - Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r)) / 2

theorem zkPhiMinus_def (r cosNeg : ℝ) :
    zkPhiMinus r cosNeg =
      (zkAlpha r cosNeg - Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r)) / 2 := rfl

/-- `r < 9 - 4 * √5` implies `r < 1`. -/
theorem r_lt_one_of_lt_stabi {r : ℝ} (hr1 : r < 9 - 4 * Real.sqrt 5) : r < 1 := by
  have hsq : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- For `0 < r < 9 - 4 * √5`, `2 * r^(1/3) * (1 + r^(1/3)) / (1 + r) < 1`. -/
theorem two_mul_rpow_one_third_div_lt_one {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 9 - 4 * Real.sqrt 5) :
    2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < 1 := by
  let t : ℝ := r ^ (1 / 3 : ℝ)
  let u : ℝ := (3 - Real.sqrt 5) / 2
  have ht0 : 0 < t := Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)
  have ht3 : t ^ 3 = r := by
    have h := (Real.rpow_mul_natCast hr0.le (1 / 3 : ℝ) 3).symm
    have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h
    exact h
  have hu0 : 0 < u := by
    have hsqrt : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    dsimp only [u]; linarith
  have hu3 : u ^ 3 = 9 - 4 * Real.sqrt 5 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc u ^ 3 = (27 - 27 * Real.sqrt 5 + 9 * Real.sqrt 5 ^ 2 -
          Real.sqrt 5 * Real.sqrt 5 ^ 2) / 8 := by dsimp only [u]; ring
      _ = 9 - 4 * Real.sqrt 5 := by rw [hs5]; ring
  have htu : t < u := by
    have ht3_lt : t ^ 3 < u ^ 3 := by linarith
    by_contra hle
    have hut : u ≤ t := not_lt.mp hle
    have hpow : u ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hu0.le hut 3
    linarith
  have hu_root : u ^ 2 - 3 * u + 1 = 0 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc u ^ 2 - 3 * u + 1 = (Real.sqrt 5 ^ 2 - 5) / 4 := by dsimp only [u]; ring
      _ = 0 := by rw [hs5]; ring
  have hquad : 0 < t ^ 2 - 3 * t + 1 := by
    have hdiff : t ^ 2 - 3 * t + 1 = (u - t) * (3 - (u + t)) := by
      have hid : (u - t) * (3 - (u + t)) = (t ^ 2 - 3 * t + 1) - (u ^ 2 - 3 * u + 1) := by ring
      rw [hid, hu_root, sub_zero]
    have h3ut : 0 < 3 - (u + t) := by
      have hs5 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      dsimp only [u] at htu ⊢
      linarith
    rw [hdiff]
    exact mul_pos (sub_pos.mpr htu) h3ut
  have hden : 0 < 1 + r := by linarith
  rw [div_lt_one hden]
  have hid : (1 + r) - 2 * t * (1 + t) = (1 + t) * (t ^ 2 - 3 * t + 1) := by
    rw [← ht3]; ring
  have hpos : 0 < (1 + t) * (t ^ 2 - 3 * t + 1) := mul_pos (by linarith) hquad
  linarith

/-- For `0 < r < 9 - 4 * √5`, `4 * √r / (1 + r) < 2 * r^(1/3) * (1 + r^(1/3)) / (1 + r)`. -/
theorem four_mul_sqrt_div_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5) :
    4 * Real.sqrt r / (1 + r) < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) := by
  have hr_lt1 : r < 1 := r_lt_one_of_lt_stabi hr1
  let s : ℝ := r ^ (1 / 6 : ℝ)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 (1 / 6 : ℝ)
  have hs6 : s ^ 6 = r := by
    have h := (Real.rpow_mul_natCast hr0.le (1 / 6 : ℝ) 6).symm
    have hexp : (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h
    exact h
  have hs_lt1 : s < 1 := by
    by_contra hle
    have h1s : 1 ≤ s := not_lt.mp hle
    have hpow : 1 ≤ s ^ 6 := one_le_pow₀ h1s
    linarith
  have hs2 : s ^ 2 = r ^ (1 / 3 : ℝ) := by
    have h := (Real.rpow_mul_natCast hr0.le (1 / 6 : ℝ) 2).symm
    have hexp : (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 := by norm_num
    rw [hexp] at h
    exact h
  have hs3 : s ^ 3 = Real.sqrt r := by
    have hsq : (s ^ 3) ^ 2 = r := by rw [← pow_mul]; exact hs6
    exact ((Real.sqrt_eq_iff_mul_self_eq_of_pos (pow_pos hs0 3)).mpr (by rw [← sq, hsq])).symm
  have hdiff : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) - 4 * Real.sqrt r =
      2 * s ^ 2 * (1 - s) ^ 2 := by
    rw [← hs2, ← hs3]; ring
  have hpos : 0 < 2 * s ^ 2 * (1 - s) ^ 2 :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos hs0)) (sq_pos_of_pos (sub_pos.mpr hs_lt1))
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Positivity of `zkAlpha r cosNeg` under the admissible parameter assumptions. -/
theorem zkAlpha_pos {r cosNeg : ℝ} (hr0 : 0 < r)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkAlpha r cosNeg := by
  have ht0 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)
  have hfrac_pos : 0 < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) := by positivity
  have hcos_pos : 0 < cosNeg := hfrac_pos.trans hcos0
  rw [zkAlpha_def]
  positivity

/-- Upper bound `zkAlpha r cosNeg < 1` under the admissible parameter assumptions. -/
theorem zkAlpha_lt_one {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : zkAlpha r cosNeg < 1 := by
  have hr_lt1 : r < 1 := r_lt_one_of_lt_stabi hr1
  have hcos_pos : 0 < cosNeg := by
    have ht0 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)
    have h : 0 < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) := by positivity
    exact h.trans hcos0
  rw [zkAlpha_def]
  nlinarith

/-- Lower bound `4 * r < zkAlpha r cosNeg ^ 2` ensuring real fixed points. -/
theorem four_mul_lt_zkAlpha_sq {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    4 * r < zkAlpha r cosNeg ^ 2 := by
  have hsqrt : 4 * Real.sqrt r / (1 + r) < cosNeg :=
    (four_mul_sqrt_div_lt hr0 hr1).trans hcos0
  have hden : 0 < (1 + r) / 2 := by linarith
  have h2r : 2 * Real.sqrt r < zkAlpha r cosNeg := by
    rw [zkAlpha_def]
    have hmul := mul_lt_mul_of_pos_left hsqrt hden
    have hid : (1 + r) / 2 * (4 * Real.sqrt r / (1 + r)) = 2 * Real.sqrt r := by
      have hne : 1 + r ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have hsq : (2 * Real.sqrt r) ^ 2 < zkAlpha r cosNeg ^ 2 := by nlinarith [Real.sqrt_nonneg r]
  have hs : (2 * Real.sqrt r) ^ 2 = 4 * r := by
    rw [mul_pow, Real.sq_sqrt hr0.le]; ring
  linarith

/-- Positivity `0 < zkPhiMinus r cosNeg`. -/
theorem zkPhiMinus_pos {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkPhiMinus r cosNeg := by
  have hα : 0 < zkAlpha r cosNeg := zkAlpha_pos hr0 hcos0
  have hdisc : 4 * r < zkAlpha r cosNeg ^ 2 := four_mul_lt_zkAlpha_sq hr0 hr1 hcos0
  have hlt : zkAlpha r cosNeg ^ 2 - 4 * r < zkAlpha r cosNeg ^ 2 := by linarith
  have hsqrt : Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r) < zkAlpha r cosNeg := by
    rw [Real.sqrt_lt' hα]; exact hlt
  rw [zkPhiMinus_def]; linarith

/-- Strict bound `zkPhiMinus r cosNeg < zkAlpha r cosNeg / 2`. -/
theorem zkPhiMinus_lt_half_zkAlpha {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkPhiMinus r cosNeg < zkAlpha r cosNeg / 2 := by
  have hdisc : 0 < zkAlpha r cosNeg ^ 2 - 4 * r :=
    sub_pos.mpr (four_mul_lt_zkAlpha_sq hr0 hr1 hcos0)
  have hsqrt : 0 < Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r) := Real.sqrt_pos.mpr hdisc
  rw [zkPhiMinus_def]; linarith

/-- Fixed-point identity `zkPhiMinus * (zkAlpha - zkPhiMinus) = r`. -/
theorem zkPhiMinus_mul_sub {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkPhiMinus r cosNeg * (zkAlpha r cosNeg - zkPhiMinus r cosNeg) = r := by
  have hdisc : 0 ≤ zkAlpha r cosNeg ^ 2 - 4 * r :=
    sub_nonneg.mpr (four_mul_lt_zkAlpha_sq hr0 hr1 hcos0).le
  rw [zkPhiMinus_def]
  have hid : ((zkAlpha r cosNeg - Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r)) / 2) *
      (zkAlpha r cosNeg - (zkAlpha r cosNeg - Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r)) / 2) =
      (zkAlpha r cosNeg ^ 2 - Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r) ^ 2) / 4 := by ring
  rw [hid, Real.sq_sqrt hdisc]; ring

/-- Positivity `0 < zkAlpha r cosNeg - zkPhiMinus r cosNeg`. -/
theorem zkAlpha_sub_zkPhiMinus_pos {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkAlpha r cosNeg - zkPhiMinus r cosNeg := by
  have hα := zkAlpha_pos hr0 hcos0
  have hφ := zkPhiMinus_lt_half_zkAlpha hr0 hr1 hcos0
  linarith

/-- Upper bound `zkAlpha r cosNeg - zkPhiMinus r cosNeg < 1`. -/
theorem zkAlpha_sub_zkPhiMinus_lt_one {r cosNeg : ℝ} (hr0 : 0 < r)
    (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : zkAlpha r cosNeg - zkPhiMinus r cosNeg < 1 := by
  have hφ := zkPhiMinus_pos hr0 hr1 hcos0
  have hα := zkAlpha_lt_one hr0 hr1 hcos0 hcos1
  linarith

/-- Fixed-point contraction bound `r / (zkAlpha - zkPhiMinus)^2 < 1`. -/
theorem div_zkAlpha_sub_zkPhiMinus_sq_lt_one {r cosNeg : ℝ} (hr0 : 0 < r)
    (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    r / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 < 1 := by
  have hpos : 0 < zkAlpha r cosNeg - zkPhiMinus r cosNeg :=
    zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0
  have hφ_lt : zkPhiMinus r cosNeg < zkAlpha r cosNeg - zkPhiMinus r cosNeg := by
    linarith [zkPhiMinus_lt_half_zkAlpha hr0 hr1 hcos0]
  have hr_eq := zkPhiMinus_mul_sub hr0 hr1 hcos0
  rw [div_lt_one (sq_pos_of_pos hpos)]
  nlinarith

/-- Stability bound `zkPhiMinus / (zkAlpha - zkPhiMinus)^2 < 1` for `\zeta` contraction. -/
theorem zkPhiMinus_div_sq_lt_one {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkPhiMinus r cosNeg / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 < 1 := by
  let t : ℝ := r ^ (1 / 3 : ℝ)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)
  have ht3 : t ^ 3 = r := by
    have h := (Real.rpow_mul_natCast hr0.le (1 / 3 : ℝ) 3).symm
    have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h
    exact h
  have ht_α : t * (1 + t) < zkAlpha r cosNeg := by
    have hden : 0 < (1 + r) / 2 := by linarith
    have hmul : (1 + r) / 2 * (2 * t * (1 + t) / (1 + r)) < (1 + r) / 2 * cosNeg :=
      mul_lt_mul_of_pos_left hcos0 hden
    have hid : (1 + r) / 2 * (2 * t * (1 + t) / (1 + r)) = t * (1 + t) := by
      have hne : 1 + r ≠ 0 := by linarith
      field_simp [hne]
    rw [zkAlpha_def]; linarith
  have hdisc : 0 ≤ zkAlpha r cosNeg ^ 2 - 4 * r :=
    sub_nonneg.mpr (four_mul_lt_zkAlpha_sq hr0 hr1 hcos0).le
  have ht_lt : t < zkAlpha r cosNeg - zkPhiMinus r cosNeg := by
    have hsub_eq : zkAlpha r cosNeg - zkPhiMinus r cosNeg =
        (zkAlpha r cosNeg + Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r)) / 2 := by
      rw [zkPhiMinus_def]; ring
    rw [hsub_eq]
    by_cases h2t : 2 * t ≤ zkAlpha r cosNeg
    · have hsq_pos : 0 < Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (four_mul_lt_zkAlpha_sq hr0 hr1 hcos0))
      linarith
    · have hdiff_pos : 0 < 2 * t - zkAlpha r cosNeg := by linarith
      have hsq_lt : (2 * t - zkAlpha r cosNeg) ^ 2 < zkAlpha r cosNeg ^ 2 - 4 * r := by
        have hid : (zkAlpha r cosNeg ^ 2 - 4 * r) - (2 * t - zkAlpha r cosNeg) ^ 2 =
            4 * t * (zkAlpha r cosNeg - t * (1 + t)) := by
          rw [← ht3]; ring
        have hpos : 0 < 4 * t * (zkAlpha r cosNeg - t * (1 + t)) :=
          mul_pos (mul_pos (by norm_num) ht0) (sub_pos.mpr ht_α)
        linarith
      have hrt : 2 * t - zkAlpha r cosNeg < Real.sqrt (zkAlpha r cosNeg ^ 2 - 4 * r) :=
        (Real.lt_sqrt_of_sq_lt hsq_lt).trans_le (le_refl _)
      linarith
  have hpos_sub : 0 < zkAlpha r cosNeg - zkPhiMinus r cosNeg :=
    zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0
  have hr_lt : r < (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 3 :=
    ht3 ▸ pow_lt_pow_left₀ ht_lt ht0.le (show (3 : ℕ) ≠ 0 by decide)
  have hmul_lt : zkPhiMinus r cosNeg * (zkAlpha r cosNeg - zkPhiMinus r cosNeg) <
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 3 := by
    rwa [zkPhiMinus_mul_sub hr0 hr1 hcos0]
  rw [div_lt_one (sq_pos_of_pos hpos_sub)]
  nlinarith

/-- Margin `\delta_1 = \alpha_0 / 2 - \varphi^-`. -/
noncomputable def zkDelta₁ (r cosNeg : ℝ) : ℝ := zkAlpha r cosNeg / 2 - zkPhiMinus r cosNeg

theorem zkDelta₁_def (r cosNeg : ℝ) :
    zkDelta₁ r cosNeg = zkAlpha r cosNeg / 2 - zkPhiMinus r cosNeg := rfl

/-- Margin `\delta_2 = (\alpha_0 - \varphi^-) / 2`. -/
noncomputable def zkDelta₂ (r cosNeg : ℝ) : ℝ :=
  (zkAlpha r cosNeg - zkPhiMinus r cosNeg) / 2

theorem zkDelta₂_def (r cosNeg : ℝ) :
    zkDelta₂ r cosNeg = (zkAlpha r cosNeg - zkPhiMinus r cosNeg) / 2 := rfl

/-- Margin `\delta_3 = (1 - (\alpha_0 - \varphi^-)) / 2`. -/
noncomputable def zkDelta₃ (r cosNeg : ℝ) : ℝ :=
  (1 - (zkAlpha r cosNeg - zkPhiMinus r cosNeg)) / 2

theorem zkDelta₃_def (r cosNeg : ℝ) :
    zkDelta₃ r cosNeg = (1 - (zkAlpha r cosNeg - zkPhiMinus r cosNeg)) / 2 := rfl

/-- Contraction factor `C_\eta = 1 - \delta_3`. -/
noncomputable def zkCη (r cosNeg : ℝ) : ℝ := 1 - zkDelta₃ r cosNeg

theorem zkCη_def (r cosNeg : ℝ) : zkCη r cosNeg = 1 - zkDelta₃ r cosNeg := rfl

/-- Contraction margin `h_4 = (1 - r / (\alpha_0 - \varphi^-)^2) / 2`. -/
noncomputable def zkH₄ (r cosNeg : ℝ) : ℝ :=
  (1 - r / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2) / 2

theorem zkH₄_def (r cosNeg : ℝ) :
    zkH₄ r cosNeg = (1 - r / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2) / 2 := rfl

/-- Radius `\delta_4 = (\alpha_0 - \varphi^-) - \sqrt{r / (1 - h_4)}`. -/
noncomputable def zkDelta₄ (r cosNeg : ℝ) : ℝ :=
  (zkAlpha r cosNeg - zkPhiMinus r cosNeg) - Real.sqrt (r / (1 - zkH₄ r cosNeg))

theorem zkDelta₄_def (r cosNeg : ℝ) :
    zkDelta₄ r cosNeg =
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg) - Real.sqrt (r / (1 - zkH₄ r cosNeg)) := rfl

/-- Contraction margin `h_5 = (1 - \varphi^- / (\alpha_0 - \varphi^-)^2) / 2`. -/
noncomputable def zkH₅ (r cosNeg : ℝ) : ℝ :=
  (1 - zkPhiMinus r cosNeg / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2) / 2

theorem zkH₅_def (r cosNeg : ℝ) :
    zkH₅ r cosNeg =
      (1 - zkPhiMinus r cosNeg / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2) / 2 := rfl

/-- Radius `\delta_5 = (\alpha_0 - \varphi^-) - \sqrt{\varphi^- / (1 - h_5)}`. -/
noncomputable def zkDelta₅ (r cosNeg : ℝ) : ℝ :=
  (zkAlpha r cosNeg - zkPhiMinus r cosNeg) -
    Real.sqrt (zkPhiMinus r cosNeg / (1 - zkH₅ r cosNeg))

theorem zkDelta₅_def (r cosNeg : ℝ) :
    zkDelta₅ r cosNeg =
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg) -
        Real.sqrt (zkPhiMinus r cosNeg / (1 - zkH₅ r cosNeg)) := rfl

/-- Lower velocity-squared threshold `V_0 = 1 - h_5`. -/
noncomputable def zkV₀ (r cosNeg : ℝ) : ℝ := 1 - zkH₅ r cosNeg

theorem zkV₀_def (r cosNeg : ℝ) : zkV₀ r cosNeg = 1 - zkH₅ r cosNeg := rfl

/-- Upper velocity-squared threshold `V_1 = 1 - h_5 / 2`. -/
noncomputable def zkV₁ (r cosNeg : ℝ) : ℝ := 1 - zkH₅ r cosNeg / 2

theorem zkV₁_def (r cosNeg : ℝ) : zkV₁ r cosNeg = 1 - zkH₅ r cosNeg / 2 := rfl

/-- Combined ratio radius `\delta_x = \delta_y`. -/
noncomputable def zkDeltaX (r cosNeg : ℝ) : ℝ :=
  min (zkDelta₁ r cosNeg)
    (min (zkDelta₂ r cosNeg)
      (min (zkDelta₃ r cosNeg)
        (min (zkDelta₄ r cosNeg)
          (min (zkDelta₅ r cosNeg)
            (min (zkV₀ r cosNeg / zkV₁ r cosNeg * (zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / 12))
              (zkDelta₂ r cosNeg * zkH₄ r cosNeg / (12 * zkAlpha r cosNeg)))))))

theorem zkDeltaX_def (r cosNeg : ℝ) :
    zkDeltaX r cosNeg =
      min (zkDelta₁ r cosNeg)
        (min (zkDelta₂ r cosNeg)
          (min (zkDelta₃ r cosNeg)
            (min (zkDelta₄ r cosNeg)
              (min (zkDelta₅ r cosNeg)
                (min (zkV₀ r cosNeg / zkV₁ r cosNeg *
                    (zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / 12))
                  (zkDelta₂ r cosNeg * zkH₄ r cosNeg / (12 * zkAlpha r cosNeg))))))) := rfl

/-- Initial ratio radius `(1 - h_4 / 2) * \delta_x`. -/
noncomputable def zkX₀Bound (r cosNeg : ℝ) : ℝ :=
  (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg

theorem zkX₀Bound_def (r cosNeg : ℝ) :
    zkX₀Bound r cosNeg = (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg := rfl

/-- Maximal cosine deviation `\Delta\theta`. -/
noncomputable def zkDeltaTheta (r cosNeg δθ : ℝ) : ℝ :=
  min (cosNeg / 2) (min (zkH₄ r cosNeg / 8 * zkDeltaX r cosNeg) δθ)

theorem zkDeltaTheta_def (r cosNeg δθ : ℝ) :
    zkDeltaTheta r cosNeg δθ =
      min (cosNeg / 2) (min (zkH₄ r cosNeg / 8 * zkDeltaX r cosNeg) δθ) := rfl

/-- Initial/inductive bound `\overline{\zeta}` on the Zhou–Kadanoff parameter. -/
noncomputable def zkZetaBar (r cosNeg : ℝ) : ℝ :=
  min (2 * (Real.sqrt 2 - 1))
    (min (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg /
        (6 * zkV₁ r cosNeg * (zkAlpha r cosNeg + 8 * zkV₁ r cosNeg / zkV₀ r cosNeg)))
      (min (zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2)
        (min (zkH₄ r cosNeg * zkDeltaX r cosNeg / 8)
          (zkV₀ r cosNeg * zkH₄ r cosNeg * zkDeltaX r cosNeg / (16 * zkV₁ r cosNeg)))))

theorem zkZetaBar_def (r cosNeg : ℝ) :
    zkZetaBar r cosNeg =
      min (2 * (Real.sqrt 2 - 1))
        (min (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg /
            (6 * zkV₁ r cosNeg * (zkAlpha r cosNeg + 8 * zkV₁ r cosNeg / zkV₀ r cosNeg)))
          (min (zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2)
            (min (zkH₄ r cosNeg * zkDeltaX r cosNeg / 8)
              (zkV₀ r cosNeg * zkH₄ r cosNeg * zkDeltaX r cosNeg /
                (16 * zkV₁ r cosNeg))))) := rfl

/-- Uniform excess-separation threshold `\overline{d}`. -/
noncomputable def zkSepBar (r cosNeg δθ : ℝ) : ℝ :=
  min ((Real.sqrt 2 - 1) / 4)
    (min (zkDeltaTheta r cosNeg δθ / 4)
      (min (zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2)
        (min (zkH₄ r cosNeg * zkDeltaX r cosNeg / 8)
          (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / (6 * zkV₁ r cosNeg)))))

theorem zkSepBar_def (r cosNeg δθ : ℝ) :
    zkSepBar r cosNeg δθ =
      min ((Real.sqrt 2 - 1) / 4)
        (min (zkDeltaTheta r cosNeg δθ / 4)
          (min (zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2)
            (min (zkH₄ r cosNeg * zkDeltaX r cosNeg / 8)
              (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg /
                (6 * zkV₁ r cosNeg))))) := rfl

/-- Initial/inductive bound `\overline{\eta}` on `-\eta_{c,n}`. -/
noncomputable def zkEtaBar (r cosNeg δθ : ℝ) : ℝ :=
  min 1
    (min (zkV₀ r cosNeg / (2 * Real.sqrt (zkV₁ r cosNeg)))
      (min ((Real.sqrt 2 - 1) / 16 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)))
        (min ((1 - zkCη r cosNeg) / 56 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)) *
            zkDeltaTheta r cosNeg δθ)
          (min ((1 - zkCη r cosNeg) * (zkV₁ r cosNeg - zkV₀ r cosNeg) /
              (12 * (Real.sqrt (zkV₁ r cosNeg) + 2)))
            (zkV₀ r cosNeg / (3 * Real.sqrt (zkV₁ r cosNeg)) *
              zkSepBar r cosNeg δθ)))))

theorem zkEtaBar_def (r cosNeg δθ : ℝ) :
    zkEtaBar r cosNeg δθ =
      min 1
        (min (zkV₀ r cosNeg / (2 * Real.sqrt (zkV₁ r cosNeg)))
          (min ((Real.sqrt 2 - 1) / 16 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)))
            (min ((1 - zkCη r cosNeg) / 56 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)) *
                zkDeltaTheta r cosNeg δθ)
              (min ((1 - zkCη r cosNeg) * (zkV₁ r cosNeg - zkV₀ r cosNeg) /
                  (12 * (Real.sqrt (zkV₁ r cosNeg) + 2)))
                (zkV₀ r cosNeg / (3 * Real.sqrt (zkV₁ r cosNeg)) *
                  zkSepBar r cosNeg δθ))))) := rfl

section ConstantBounds

variable {r cosNeg δθ : ℝ}

theorem zkDelta₁_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkDelta₁ r cosNeg :=
  sub_pos.mpr (zkPhiMinus_lt_half_zkAlpha hr0 hr1 hcos0)

theorem zkDelta₂_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkDelta₂ r cosNeg := by
  rw [zkDelta₂_def]; exact half_pos (zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0)

theorem zkDelta₃_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : 0 < zkDelta₃ r cosNeg := by
  rw [zkDelta₃_def]
  exact half_pos (sub_pos.mpr (zkAlpha_sub_zkPhiMinus_lt_one hr0 hr1 hcos0 hcos1))

theorem zkDelta₃_lt_half (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkDelta₃ r cosNeg < 1 / 2 := by
  rw [zkDelta₃_def]; linarith [zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0]

theorem zkCη_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkCη r cosNeg := by
  rw [zkCη_def]; linarith [zkDelta₃_lt_half hr0 hr1 hcos0]

theorem zkCη_lt_one (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : zkCη r cosNeg < 1 := by
  rw [zkCη_def]; linarith [zkDelta₃_pos hr0 hr1 hcos0 hcos1]

theorem zkH₄_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkH₄ r cosNeg := by
  rw [zkH₄_def]; exact half_pos (sub_pos.mpr (div_zkAlpha_sub_zkPhiMinus_sq_lt_one hr0 hr1 hcos0))

theorem zkH₄_lt_half (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkH₄ r cosNeg < 1 / 2 := by
  have hpos : 0 < r / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 :=
    div_pos hr0 (sq_pos_of_pos (zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0))
  rw [zkH₄_def]; linarith

theorem zkDelta₄_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkDelta₄ r cosNeg := by
  have hsub : 0 < zkAlpha r cosNeg - zkPhiMinus r cosNeg :=
    zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0
  have hh4 : zkH₄ r cosNeg < 1 / 2 := zkH₄_lt_half hr0 hr1 hcos0
  have h1mh4 : 0 < 1 - zkH₄ r cosNeg := by linarith
  have hlt : r / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 < 1 - zkH₄ r cosNeg := by
    rw [zkH₄_def]; linarith [div_zkAlpha_sub_zkPhiMinus_sq_lt_one hr0 hr1 hcos0]
  have hsq : r / (1 - zkH₄ r cosNeg) < (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 := by
    rw [div_lt_iff₀ h1mh4]
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hsub)).mp hlt
    nlinarith
  have hrt : Real.sqrt (r / (1 - zkH₄ r cosNeg)) < zkAlpha r cosNeg - zkPhiMinus r cosNeg :=
    (Real.sqrt_lt' hsub).mpr hsq
  rw [zkDelta₄_def]; exact sub_pos.mpr hrt

theorem zkH₅_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkH₅ r cosNeg := by
  rw [zkH₅_def]; exact half_pos (sub_pos.mpr (zkPhiMinus_div_sq_lt_one hr0 hr1 hcos0))

theorem zkH₅_lt_half (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkH₅ r cosNeg < 1 / 2 := by
  have hpos : 0 < zkPhiMinus r cosNeg / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 :=
    div_pos (zkPhiMinus_pos hr0 hr1 hcos0)
      (sq_pos_of_pos (zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0))
  rw [zkH₅_def]; linarith

theorem zkDelta₅_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkDelta₅ r cosNeg := by
  have hsub : 0 < zkAlpha r cosNeg - zkPhiMinus r cosNeg :=
    zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0
  have hh5 : zkH₅ r cosNeg < 1 / 2 := zkH₅_lt_half hr0 hr1 hcos0
  have h1mh5 : 0 < 1 - zkH₅ r cosNeg := by linarith
  have hlt : zkPhiMinus r cosNeg / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 <
      1 - zkH₅ r cosNeg := by
    rw [zkH₅_def]; linarith [zkPhiMinus_div_sq_lt_one hr0 hr1 hcos0]
  have hsq : zkPhiMinus r cosNeg / (1 - zkH₅ r cosNeg) <
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 := by
    rw [div_lt_iff₀ h1mh5]
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hsub)).mp hlt
    nlinarith
  have hrt : Real.sqrt (zkPhiMinus r cosNeg / (1 - zkH₅ r cosNeg)) <
      zkAlpha r cosNeg - zkPhiMinus r cosNeg := (Real.sqrt_lt' hsub).mpr hsq
  rw [zkDelta₅_def]; exact sub_pos.mpr hrt

theorem zkV₀_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkV₀ r cosNeg := by
  rw [zkV₀_def]; linarith [zkH₅_lt_half hr0 hr1 hcos0]

theorem zkV₀_lt_zkV₁ (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkV₀ r cosNeg < zkV₁ r cosNeg := by
  rw [zkV₀_def, zkV₁_def]; linarith [zkH₅_pos hr0 hr1 hcos0]

theorem zkV₁_lt_one (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    zkV₁ r cosNeg < 1 := by
  rw [zkV₁_def]; linarith [zkH₅_pos hr0 hr1 hcos0]

theorem zkV₁_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    0 < zkV₁ r cosNeg :=
  (zkV₀_pos hr0 hr1 hcos0).trans (zkV₀_lt_zkV₁ hr0 hr1 hcos0)

theorem zkV₁_div_zkV₀_mul_one_sub_zkH₅ (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg) :
    (zkV₁ r cosNeg / zkV₀ r cosNeg) * (1 - zkH₅ r cosNeg) = 1 - zkH₅ r cosNeg / 2 := by
  have hv0 : zkV₀ r cosNeg ≠ 0 := (zkV₀_pos hr0 hr1 hcos0).ne'
  rw [← zkV₀_def, div_mul_cancel₀ _ hv0, zkV₁_def]

theorem zkDeltaX_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : 0 < zkDeltaX r cosNeg := by
  have h1 := zkDelta₁_pos hr0 hr1 hcos0
  have h2 := zkDelta₂_pos hr0 hr1 hcos0
  have h3 := zkDelta₃_pos hr0 hr1 hcos0 hcos1
  have h4 := zkDelta₄_pos hr0 hr1 hcos0
  have h5 := zkDelta₅_pos hr0 hr1 hcos0
  have hh4 := zkH₄_pos hr0 hr1 hcos0
  have hh5 := zkH₅_pos hr0 hr1 hcos0
  have hv0 := zkV₀_pos hr0 hr1 hcos0
  have hv1 := zkV₁_pos hr0 hr1 hcos0
  have hα := zkAlpha_pos hr0 hcos0
  rw [zkDeltaX_def]
  positivity

theorem zkX₀Bound_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : 0 < zkX₀Bound r cosNeg := by
  have hh4 : zkH₄ r cosNeg < 1 / 2 := zkH₄_lt_half hr0 hr1 hcos0
  have hdx := zkDeltaX_pos hr0 hr1 hcos0 hcos1
  rw [zkX₀Bound_def]
  exact mul_pos (by linarith) hdx

theorem zkX₀Bound_lt_zkDeltaX (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : zkX₀Bound r cosNeg < zkDeltaX r cosNeg := by
  have hh4 := zkH₄_pos hr0 hr1 hcos0
  have hdx := zkDeltaX_pos hr0 hr1 hcos0 hcos1
  rw [zkX₀Bound_def]
  nlinarith

theorem zkDeltaTheta_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hδθ : 0 < δθ) : 0 < zkDeltaTheta r cosNeg δθ := by
  have hcos_pos : 0 < cosNeg := by
    have ht0 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)
    have h : 0 < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) := by positivity
    exact h.trans hcos0
  have hh4 := zkH₄_pos hr0 hr1 hcos0
  have hdx := zkDeltaX_pos hr0 hr1 hcos0 hcos1
  rw [zkDeltaTheta_def]
  positivity

theorem zkZetaBar_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) : 0 < zkZetaBar r cosNeg := by
  have hs2 : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hv0 := zkV₀_pos hr0 hr1 hcos0
  have hv1 := zkV₁_pos hr0 hr1 hcos0
  have h2 := zkDelta₂_pos hr0 hr1 hcos0
  have hh4 := zkH₄_pos hr0 hr1 hcos0
  have hh5 := zkH₅_pos hr0 hr1 hcos0
  have hdx := zkDeltaX_pos hr0 hr1 hcos0 hcos1
  have hα := zkAlpha_pos hr0 hcos0
  rw [zkZetaBar_def]
  positivity

theorem zkSepBar_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hδθ : 0 < δθ) : 0 < zkSepBar r cosNeg δθ := by
  have hs2 : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hdt := zkDeltaTheta_pos hr0 hr1 hcos0 hcos1 hδθ
  have hh4 := zkH₄_pos hr0 hr1 hcos0
  have h2 := zkDelta₂_pos hr0 hr1 hcos0
  have hdx := zkDeltaX_pos hr0 hr1 hcos0 hcos1
  have hv0 := zkV₀_pos hr0 hr1 hcos0
  have hv1 := zkV₁_pos hr0 hr1 hcos0
  have hh5 := zkH₅_pos hr0 hr1 hcos0
  rw [zkSepBar_def]
  positivity

theorem zkEtaBar_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hδθ : 0 < δθ) : 0 < zkEtaBar r cosNeg δθ := by
  have hs2 : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hv0 := zkV₀_pos hr0 hr1 hcos0
  have hv1 := zkV₁_pos hr0 hr1 hcos0
  have hcη1 : 0 < 1 - zkCη r cosNeg := sub_pos.mpr (zkCη_lt_one hr0 hr1 hcos0 hcos1)
  have hdt := zkDeltaTheta_pos hr0 hr1 hcos0 hcos1 hδθ
  have hvdiff : 0 < zkV₁ r cosNeg - zkV₀ r cosNeg :=
    sub_pos.mpr (zkV₀_lt_zkV₁ hr0 hr1 hcos0)
  have hsb := zkSepBar_pos hr0 hr1 hcos0 hcos1 hδθ
  rw [zkEtaBar_def]
  positivity

theorem zkZetaBar_lt_one {r cosNeg : ℝ} : zkZetaBar r cosNeg < 1 := by
  have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hle : zkZetaBar r cosNeg ≤ 2 * (Real.sqrt 2 - 1) := by
    rw [zkZetaBar_def]; exact min_le_left _ _
  linarith

theorem zkSepBar_lt_one {r cosNeg δθ : ℝ} : zkSepBar r cosNeg δθ < 1 := by
  have hs2 : Real.sqrt 2 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hle : zkSepBar r cosNeg δθ ≤ (Real.sqrt 2 - 1) / 4 := by
    rw [zkSepBar_def]; exact min_le_left _ _
  linarith

end ConstantBounds

end BootstrapConstants

end Papers.arxiv_2402_13803
