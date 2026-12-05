module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2405_04970.ThickWalledCylinder

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interface Fit Enclosures, Angular Segments, and Perforated Quarter Cylinder

Formalization of the numerical interface-fit enclosures, angular segment decomposition, and
irregular perforated quarter-cylinder geometry from Strniša, Jančič, and Kosec
(`arXiv:2405.04970v1`, Sections 4.2.2–4.3 and 5):

1. **Interface fit root enclosures**: four-parameter radial fit `interfaceFit` with certified
   log-series brackets proving `exists_perfectPlasticFit_root` ($c \in (186.6, 186.7) \subset
   (186, 187)$), `exists_linearHardeningFit_root` ($c \in (149.5, 149.6) \subset (149, 150)$), and
   `linearHardeningFit_residual_at_table3` ($< 10^{-3}$ at $r = 149.42\text{ mm}$).
2. **Angular segment decomposition**: $N_{\mathrm{seg}}$ equal angular sectors `angularSegment`
   partitioning `quarterAnnulusDomain a b` (`iUnion_angularSegment_eq_quarterAnnulusDomain`), each
   attaining every radius $r \in [a, b]$ (`exists_norm_eq_mem_angularSegment`), forcing any unique
   radial yield front to be constant across all segments (`radialYieldFront_constant_on_segments`).
3. **Irregular perforated quarter-cylinder domain**: four circular cavities `cutoutBall`
   ($B_0, B_1, B_2, B_3$) removed from `quarterAnnulusDomain 100 200` to form
   `perforatedQuarterCylinder`, proving $B_0, B_1$ lie in the interior, $B_2$ notches the inner
   wall, $B_3$ notches the outer wall, the cavity closures are pairwise disjoint, and the
   perforated domain has nonempty interior.

## Main declarations

- `interfaceFit`, `perfectPlasticPlasticFit`, `perfectPlasticElasticFit`,
  `linearHardeningPlasticFit`, `linearHardeningElasticFit`, `exists_perfectPlasticFit_root`,
  `exists_linearHardeningFit_root`, `linearHardeningFit_residual_at_table3`.
- `angularSegment`, `iUnion_angularSegment_eq_quarterAnnulusDomain`,
  `exists_norm_eq_mem_angularSegment`, `radialYieldFront_constant_on_segments`.
- `cutoutCenter`, `cutoutRadius`, `cutoutBall`, `perforatedQuarterCylinder`,
  `cutoutBall_zero_subset_interior`, `cutoutBall_one_subset_interior`,
  `cutoutBall_two_notches_innerWall`, `cutoutBall_three_notches_outerWall`,
  `pairwise_disjoint_closure_cutoutBall`, `interior_perforatedQuarterCylinder_nonempty`.

## Source correspondence

- `paper_plasticity_2d.tex`:
  - Section 4.2.2, `\label{tab:fit}` and `\label{tb: res perfect}` (lines 680–731):
    `interfaceFit`, `perfectPlasticPlasticFit`, `perfectPlasticElasticFit`,
    `exists_perfectPlasticFit_root`.
  - Section 4.2.3, `\label{sec:front_shape}` (lines 734–748): `angularSegment`,
    `iUnion_angularSegment_eq_quarterAnnulusDomain`, `exists_norm_eq_mem_angularSegment`,
    `radialYieldFront_constant_on_segments`.
  - Section 4.3, `\label{tb: res linear}` and `\label{tab:fit_linear}` (lines 776–814):
    `linearHardeningPlasticFit`, `linearHardeningElasticFit`,
    `exists_linearHardeningFit_root`, `linearHardeningFit_residual_at_table3`.
  - Section 5, cavity definitions and perforated quarter cylinder (lines 819–878):
    `cutoutCenter`, `cutoutRadius`, `cutoutBall`, `perforatedQuarterCylinder`,
    `cutoutBall_zero_subset_interior`, `cutoutBall_one_subset_interior`,
    `cutoutBall_two_notches_innerWall`, `cutoutBall_three_notches_outerWall`,
    `pairwise_disjoint_closure_cutoutBall`, `interior_perforatedQuarterCylinder_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2405_04970
open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]; simp only [star_trivial]; ring
private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_fin_two]; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq
private lemma log_ge_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3) ≤ Real.log y := by
  let u := (y - 1) / (y + 1)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have h := Real.sum_range_le_log_div hu0 hu1 2
  rw [show (1 + u) / (1 - u) = y by dsimp [u]; field_simp [show y + 1 ≠ 0 by linarith]; ring,
    Finset.sum_range_succ, Finset.sum_range_one] at h; norm_num at h; change _ ≤ _; linarith
private lemma log_le_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 +
      ((y - 1) / (y + 1)) ^ 5 / (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  let u := (y - 1) / (y + 1)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have h := Real.log_div_le_sum_range_add hu0 hu1 2
  rw [show (1 + u) / (1 - u) = y by dsimp [u]; field_simp [show y + 1 ≠ 0 by linarith]; ring,
    Finset.sum_range_succ, Finset.sum_range_one] at h; norm_num at h; change _ ≤ _; linarith

/-! ### 4. Interface Fit Root Enclosures and Angular Domain Decomposition -/

section InterfaceFitsAndSegments

/-- Four-parameter radial interface fit curve. -/
def interfaceFit (C1 C2 C3 C4 r : ℝ) : ℝ :=
  C1 * r⁻¹ + C2 * r ^ (-2 : ℤ) + C3 * Real.log r⁻¹ + C4
/-- Perfectly-plastic branch interface fit. -/
def perfectPlasticPlasticFit (r : ℝ) : ℝ :=
  interfaceFit (-9015 / 100) 2751 (8877 / 100000) (1123 / 1000) r
/-- Linear-elastic branch interface fit (perfectly-plastic case). -/
def perfectPlasticElasticFit (r : ℝ) : ℝ :=
  interfaceFit (3036 / 10) (-9989) (-7823 / 10000) (-5176 / 1000) r
/-- Linear-hardening plastic branch interface fit. -/
def linearHardeningPlasticFit (r : ℝ) : ℝ :=
  interfaceFit (-8120 / 100) 2426 (1016 / 10000) (1157 / 1000) r
/-- Linear-hardening elastic branch interface fit. -/
def linearHardeningElasticFit (r : ℝ) : ℝ :=
  interfaceFit (2993 / 10000) 3055 (-8508 / 10000000) (7102 / 100000) r
private lemma continuousOn_interfaceFit (C1 C2 C3 C4 : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (interfaceFit C1 C2 C3 C4) (Set.Icc a b) := by
  have hne : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx ↦ (ha.trans_le hx.1).ne'
  refine (((continuousOn_const.mul (continuousOn_id.inv₀ hne)).add
    (continuousOn_const.mul (continuousOn_id.zpow₀ _ fun x hx ↦ Or.inl (hne x hx)))).add
    (continuousOn_const.mul ((continuousOn_id.inv₀ hne).log fun x hx ↦
      inv_ne_zero (hne x hx)))).add continuousOn_const
private lemma log_192_div_bounds {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 192) :
    let u := (192 / r - 1) / (192 / r + 1)
    Real.log 3 + 6 * Real.log 2 - 2 * (u + u ^ 3 / 3 + u ^ 5 / (1 - u ^ 2)) ≤ Real.log r ∧
    Real.log r ≤ Real.log 3 + 6 * Real.log 2 - 2 * (u + u ^ 3 / 3) := by
  have hy : 1 ≤ 192 / r := (one_le_div hr0).mpr hr
  rw [show Real.log r = Real.log 3 + 6 * Real.log 2 - Real.log (192 / r) by
    rw [Real.log_div (by norm_num) hr0.ne', show (192 : ℝ) = 3 * 2 ^ 6 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring]
  exact ⟨by linarith [log_le_of_one_le hy], by linarith [log_ge_of_one_le hy]⟩
private lemma log_div_144_bounds {r : ℝ} (hr : 144 ≤ r) :
    let u := (r / 144 - 1) / (r / 144 + 1)
    2 * Real.log 3 + 4 * Real.log 2 + 2 * (u + u ^ 3 / 3) ≤ Real.log r ∧
    Real.log r ≤ 2 * Real.log 3 + 4 * Real.log 2 + 2 * (u + u ^ 3 / 3 + u ^ 5 / (1 - u ^ 2)) := by
  have hy : 1 ≤ r / 144 := (one_le_div (by norm_num)).mpr hr
  rw [show Real.log r = 2 * Real.log 3 + 4 * Real.log 2 + Real.log (r / 144) by
    rw [Real.log_div (by linarith) (by norm_num), show (144 : ℝ) = 3 ^ 2 * 2 ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring]
  exact ⟨by linarith [log_ge_of_one_le hy], by linarith [log_le_of_one_le hy]⟩
private lemma ivt_interfaceFit_root {A1 A2 A3 A4 B1 B2 B3 B4 a b A B : ℝ}
    (ha : 0 < a) (hab : a < b) (hAa : A ≤ a) (hbB : b ≤ B)
    (hfa : interfaceFit A1 A2 A3 A4 a - interfaceFit B1 B2 B3 B4 a < 0)
    (hfb : 0 < interfaceFit A1 A2 A3 A4 b - interfaceFit B1 B2 B3 B4 b) :
    ∃ c ∈ Set.Ioo a b,
      interfaceFit A1 A2 A3 A4 c - interfaceFit B1 B2 B3 B4 c = 0 ∧ c ∈ Set.Ioo A B := by
  have hcont := (continuousOn_interfaceFit A1 A2 A3 A4 (b := b) ha).sub
    (continuousOn_interfaceFit B1 B2 B3 B4 (b := b) ha)
  rcases intermediate_value_Icc hab.le hcont ⟨hfa.le, hfb.le⟩ with ⟨c, hc, hfc⟩
  have hc' : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hc.1 fun h ↦ hfa.ne (by rw [← h] at hfc; exact hfc),
    lt_of_le_of_ne hc.2 fun h ↦ hfb.ne' (by rw [h] at hfc; exact hfc)⟩
  exact ⟨c, hc', hfc, by linarith [hc'.1], by linarith [hc'.2]⟩

/-- IVT root enclosure for the perfectly-plastic interface fit: $c \in (186.6, 186.7)$. -/
theorem exists_perfectPlasticFit_root :
    ∃ c ∈ Set.Ioo (1866 / 10 : ℝ) (1867 / 10),
      perfectPlasticPlasticFit c - perfectPlasticElasticFit c = 0 ∧
      c ∈ Set.Ioo (186 : ℝ) 187 := by
  have hl2 := Real.log_two_gt_d9; have hl2' := Real.log_two_lt_d9
  have hl3 := Real.log_three_gt_d9; have hl3' := Real.log_three_lt_d9
  have hb1 := log_192_div_bounds (r := 1866 / 10) (by norm_num) (by norm_num)
  have hb2 := log_192_div_bounds (r := 1867 / 10) (by norm_num) (by norm_num)
  norm_num at hb1 hb2; refine ivt_interfaceFit_root (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> (dsimp [interfaceFit]; simp only [Real.log_inv]; norm_num; linarith)

/-- IVT root enclosure for the linear-hardening interface fit: $c \in (149.5, 149.6)$. -/
theorem exists_linearHardeningFit_root :
    ∃ c ∈ Set.Ioo (1495 / 10 : ℝ) (1496 / 10),
      linearHardeningPlasticFit c - linearHardeningElasticFit c = 0 ∧
      c ∈ Set.Ioo (149 : ℝ) 150 := by
  have hl2 := Real.log_two_gt_d9; have hl2' := Real.log_two_lt_d9
  have hl3 := Real.log_three_gt_d9; have hl3' := Real.log_three_lt_d9
  have hb1 := log_div_144_bounds (r := 1495 / 10) (by norm_num)
  have hb2 := log_div_144_bounds (r := 1496 / 10) (by norm_num)
  norm_num at hb1 hb2; refine ivt_interfaceFit_root (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> (dsimp [interfaceFit]; simp only [Real.log_inv]; norm_num; linarith)

/-- Residual bound for the linear-hardening fit at $r = 149.42\text{ mm}$ ($< 10^{-3}$). -/
theorem linearHardeningFit_residual_at_table3 :
    |linearHardeningPlasticFit (14942 / 100) - linearHardeningElasticFit (14942 / 100)| <
      1 / 1000 := by
  have hl2 := Real.log_two_gt_d9; have hl2' := Real.log_two_lt_d9
  have hl3 := Real.log_three_gt_d9; have hl3' := Real.log_three_lt_d9
  have hb := log_div_144_bounds (r := 14942 / 100) (by norm_num); norm_num at hb
  dsimp [linearHardeningPlasticFit, linearHardeningElasticFit, interfaceFit]
  simp only [Real.log_inv]; norm_num; rw [abs_lt]; constructor <;> linarith

/-- Angular sector $k \in \mathrm{Fin}\ N_{\mathrm{seg}}$ spanning
$[\frac{k}{N_{\mathrm{seg}}}\frac{\pi}{2}, \frac{k+1}{N_{\mathrm{seg}}}\frac{\pi}{2}]$. -/
def angularSegment (Nseg : ℕ) (k : Fin Nseg) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ quarterAnnulusDomain a b |
    Real.sin ((k : ℝ) / Nseg * (Real.pi / 2)) * x 0 ≤
      Real.cos ((k : ℝ) / Nseg * (Real.pi / 2)) * x 1 ∧
    Real.cos (((k : ℕ) + 1 : ℝ) / Nseg * (Real.pi / 2)) * x 1 ≤
      Real.sin (((k : ℕ) + 1 : ℝ) / Nseg * (Real.pi / 2)) * x 0}

/-- The $N_{\mathrm{seg}}$ angular sectors partition `quarterAnnulusDomain a b` when
$N_{\mathrm{seg}} > 0$. -/
theorem iUnion_angularSegment_eq_quarterAnnulusDomain {Nseg : ℕ} (hN : 0 < Nseg) (a b : ℝ) :
    (⋃ k : Fin Nseg, angularSegment Nseg k a b) = quarterAnnulusDomain a b := by
  ext x; refine ⟨fun hx ↦ (Set.mem_iUnion.mp hx).choose_spec.1, fun hx ↦ ?_⟩
  let P (j : ℕ) : Prop := Real.sin ((j : ℝ) / Nseg * (Real.pi / 2)) * x 0 ≤
    Real.cos ((j : ℝ) / Nseg * (Real.pi / 2)) * x 1
  classical
  let S : Finset ℕ := (Finset.range Nseg).filter P
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, by
    simp [P, Real.sin_zero, Real.cos_zero, hx.2.1]⟩
  let m := S.max' ⟨0, h0⟩; have hm := Finset.max'_mem S ⟨0, h0⟩
  refine Set.mem_iUnion.mpr ⟨⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩,
    hx, (Finset.mem_filter.mp hm).2, ?_⟩
  by_cases hlast : m + 1 < Nseg
  · simpa only [P, Nat.cast_add, Nat.cast_one] using (not_le.mp fun hP ↦ Nat.not_succ_le_self m
      (S.le_max' (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hP⟩))).le
  · have hm_lt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    rw [show ((m : ℝ) + 1) / Nseg * (Real.pi / 2) = Real.pi / 2 by
      rw [← Nat.cast_one, ← Nat.cast_add, show m + 1 = Nseg by omega,
        div_self (Nat.cast_ne_zero.mpr hN.ne'), one_mul],
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul]; exact hx.1

/-- Every radius $r \ge 0$ with $a^2 \le r^2 \le b^2$ is attained inside each angular segment. -/
theorem exists_norm_eq_mem_angularSegment {Nseg : ℕ} (hN : 0 < Nseg) (k : Fin Nseg)
    {a b r : ℝ} (hr0 : 0 ≤ r) (har : a ^ 2 ≤ r ^ 2) (hrb : r ^ 2 ≤ b ^ 2) :
    ∃ x ∈ angularSegment Nseg k a b, ‖x‖ = r := by
  let θ₁ := (k : ℝ) / Nseg * (Real.pi / 2); let θ₂ := ((k : ℕ) + 1 : ℝ) / Nseg * (Real.pi / 2)
  let θ := ((k : ℝ) + 1 / 2) / Nseg * (Real.pi / 2); let δ := (1 / 2 : ℝ) / Nseg * (Real.pi / 2)
  let x : EuclideanSpace ℝ (Fin 2) := r • !₂[Real.cos θ, Real.sin θ]
  have hNpos : (0 : ℝ) < Nseg := Nat.cast_pos.mpr hN; have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    have hk' : (k : ℝ) + 1 ≤ Nseg := by exact_mod_cast k.isLt
    dsimp [θ]; nlinarith [div_le_one_of_le₀ (by linarith : (k : ℝ) + 1 / 2 ≤ Nseg) hNpos.le,
      Real.pi_pos]
  have hnorm : ‖x‖ = r := by
    have hu : ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two]; simp [Real.cos_sq_add_sin_sq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, hu, mul_one]
  have hδ : 0 ≤ δ ∧ δ ≤ Real.pi := ⟨by dsimp [δ]; positivity, by
    have : (1 / 2 : ℝ) / Nseg ≤ 1 := (div_le_one hNpos).mpr
      (by linarith [show (1 : ℝ) ≤ Nseg by exact_mod_cast hN]); dsimp [δ]; nlinarith [Real.pi_pos]⟩
  have hs1 : 0 ≤ Real.sin (θ - θ₁) := by
    rw [show θ - θ₁ = δ by dsimp [θ, θ₁, δ]; ring]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 hδ.2
  have hs2 : 0 ≤ Real.sin (θ₂ - θ) := by
    rw [show θ₂ - θ = δ by dsimp [θ₂, θ, δ]; ring]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 hδ.2
  rw [Real.sin_sub] at hs1 hs2
  refine ⟨x, ⟨mem_quarterAnnulusDomain_iff.mpr (by rw [hnorm]; exact ⟨mul_nonneg hr0
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩), mul_nonneg hr0
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])), har, hrb⟩),
    ?_, ?_⟩, hnorm⟩
  · change Real.sin θ₁ * (r * Real.cos θ) ≤ Real.cos θ₁ * (r * Real.sin θ); nlinarith
  · change Real.cos θ₂ * (r * Real.sin θ) ≤ Real.sin θ₂ * (r * Real.cos θ); nlinarith

/-- Any radial yield-front condition $f(\|x\|) = 0$ with unique root $c \in [a, b]$ has constant
front radius $c$ across every angular segment. -/
theorem radialYieldFront_constant_on_segments {Nseg : ℕ} (hN : 0 < Nseg) {a b c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Icc a b, f r = 0 ↔ r = c) (k : Fin Nseg) :
    (∃ x ∈ angularSegment Nseg k a b, f ‖x‖ = 0 ∧ ‖x‖ = c) ∧
      ∀ x ∈ angularSegment Nseg k a b, f ‖x‖ = 0 → ‖x‖ = c := by
  have hc0 : 0 ≤ c := ha.trans hac
  rcases exists_norm_eq_mem_angularSegment hN k hc0
    (sq_le_sq' (by linarith) hac) (sq_le_sq' (by linarith) hcb) with ⟨x₀, hx₀, hnx₀⟩
  refine ⟨⟨x₀, hx₀, (hf ‖x₀‖ ⟨by linarith, by linarith⟩).mpr hnx₀, hnx₀⟩, fun x hx hfx ↦ ?_⟩
  have hn := (mem_quarterAnnulusDomain_iff_norm ha (hc0.trans hcb)).mp hx.1
  exact (hf ‖x‖ ⟨hn.2.2.1, hn.2.2.2⟩).mp hfx

end InterfaceFitsAndSegments

/-! ### 5. Irregular Perforated Quarter-Cylinder Domain -/

section PerforatedDomain

/-- Center of circular cavity $B_i$ ($i \in \mathrm{Fin}\ 4$). -/
def cutoutCenter : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => ((cylinderInnerRadius + cylinderOuterRadius) / 2) •
      !₂[Real.cos (Real.pi / 16), Real.sin (Real.pi / 16)]
  | 1 => ((cylinderInnerRadius + cylinderOuterRadius) / 2) •
      !₂[Real.cos (7 * Real.pi / 16), Real.sin (7 * Real.pi / 16)]
  | 2 => ((8 / 10 : ℝ) * cylinderInnerRadius) • !₂[Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
  | 3 => ((11 / 10 : ℝ) * cylinderOuterRadius) • !₂[Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
/-- Radius of circular cavity $B_i$ ($i \in \mathrm{Fin}\ 4$): $(20, 10, 30, 50)\text{ mm}$. -/
def cutoutRadius (i : Fin 4) : ℝ := ![20, 10, 30, 50] i
/-- Open circular cavity ball $B_i$ of center `cutoutCenter i` and radius `cutoutRadius i`. -/
def cutoutBall (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (cutoutCenter i) (cutoutRadius i)
/-- Perforated quarter-cylinder domain $\Omega_{\mathrm{perf}} = \Omega \setminus \bigcup_i B_i$. -/
def perforatedQuarterCylinder : Set (EuclideanSpace ℝ (Fin 2)) :=
  quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius \
    (cutoutBall 0 ∪ cutoutBall 1 ∪ cutoutBall 2 ∪ cutoutBall 3)
private abbrev diagUnitVec2D : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
private lemma norm_cos_sin_fin_two (θ : ℝ) :
    ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two]; simp [Real.cos_sq_add_sin_sq]
private lemma sqrt_two_add_sqrt_two_bounds :
    (184 / 100 : ℝ) < Real.sqrt (2 + Real.sqrt 2) ∧ Real.sqrt (2 + Real.sqrt 2) < 185 / 100 := by
  have h1 : (14 / 10 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  have h2 : Real.sqrt 2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by rw [Real.lt_sqrt] <;> linarith, by rw [Real.sqrt_lt' (by norm_num)]; linarith⟩
private lemma sin_pi_div_sixteen_bounds :
    (19 / 100 : ℝ) < Real.sin (Real.pi / 16) ∧ Real.sin (Real.pi / 16) < 25 / 100 := by
  rw [Real.sin_pi_div_sixteen]; have hA := sqrt_two_add_sqrt_two_bounds
  have h1 : (38 / 100 : ℝ) < Real.sqrt (2 - Real.sqrt (2 + Real.sqrt 2)) := by
    rw [Real.lt_sqrt] <;> linarith
  have h2 : Real.sqrt (2 - Real.sqrt (2 + Real.sqrt 2)) < (50 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩
private lemma cos_pi_div_sixteen_gt : (9 / 10 : ℝ) < Real.cos (Real.pi / 16) := by
  rw [Real.cos_pi_div_sixteen]; have hA := sqrt_two_add_sqrt_two_bounds.1
  have : (18 / 10 : ℝ) < Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 2)) := by
    rw [Real.lt_sqrt] <;> linarith
  linarith
private lemma norm_cutoutCenter (i : Fin 4) : ‖cutoutCenter i‖ = ![150, 150, 80, 220] i := by
  fin_cases i <;> simp only [cutoutCenter, cylinderInnerRadius_def, cylinderOuterRadius_def,
    norm_smul, norm_cos_sin_fin_two, mul_one, Real.norm_eq_abs] <;> norm_num
private lemma cutoutCenter_zero_eq :
    cutoutCenter 0 = (150 : ℝ) • !₂[Real.cos (Real.pi / 16), Real.sin (Real.pi / 16)] := by
  simp [cutoutCenter, cylinderInnerRadius_def, cylinderOuterRadius_def]; norm_num
private lemma cutoutCenter_one_eq :
    cutoutCenter 1 = (150 : ℝ) • !₂[Real.sin (Real.pi / 16), Real.cos (Real.pi / 16)] := by
  have hc : Real.cos (7 * Real.pi / 16) = Real.sin (Real.pi / 16) := by
    rw [show (7 * Real.pi / 16 : ℝ) = Real.pi / 2 - Real.pi / 16 by ring, Real.cos_pi_div_two_sub]
  have hs : Real.sin (7 * Real.pi / 16) = Real.cos (Real.pi / 16) := by
    rw [show (7 * Real.pi / 16 : ℝ) = Real.pi / 2 - Real.pi / 16 by ring, Real.sin_pi_div_two_sub]
  simp [cutoutCenter, cylinderInnerRadius_def, cylinderOuterRadius_def, hc, hs]; norm_num
private lemma cutoutCenter_three_eq : cutoutCenter 3 = (220 : ℝ) • diagUnitVec2D := by
  simp [cutoutCenter, cylinderOuterRadius_def, diagUnitVec2D]; norm_num
private lemma interior_ball_subset_openQuarterAnnulus (i : Fin 4) (r : ℝ)
    (hr : cutoutRadius i = r) (hc0 : r < cutoutCenter i 0) (hc1 : r < cutoutCenter i 1)
    (hlo : 100 + r ≤ ‖cutoutCenter i‖) (hhi : ‖cutoutCenter i‖ + r ≤ 200) :
    cutoutBall i ⊆ interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius) := by
  intro x hx; rw [cutoutBall, Metric.mem_ball, dist_eq_norm, hr] at hx
  have ha0 : |x 0 - cutoutCenter i 0| < r := (abs_coord_le_norm (x - cutoutCenter i) 0).trans_lt hx
  have ha1 : |x 1 - cutoutCenter i 1| < r := (abs_coord_le_norm (x - cutoutCenter i) 1).trans_lt hx
  have hlo' : 100 < ‖x‖ := by
    have ht := norm_add_le (cutoutCenter i - x) x; rw [sub_add_cancel, norm_sub_rev] at ht; linarith
  have hhi' : ‖x‖ < 200 := by
    have ht := norm_add_le (x - cutoutCenter i) (cutoutCenter i); rw [sub_add_cancel] at ht
    linarith
  refine openQuarterAnnulus_subset_interior ?_
  rw [Set.mem_ofPred_eq, cylinderInnerRadius_def, cylinderOuterRadius_def]
  exact ⟨by linarith [(abs_lt.mp ha0).1], by linarith [(abs_lt.mp ha1).1],
    by nlinarith, by nlinarith⟩

/-- Cavity $B_0$ lies strictly inside `interior (quarterAnnulusDomain 100 200)`. -/
theorem cutoutBall_zero_subset_interior :
    cutoutBall 0 ⊆ interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius) := by
  refine interior_ball_subset_openQuarterAnnulus 0 20 rfl ?_ ?_
    (by rw [norm_cutoutCenter 0]; norm_num) (by rw [norm_cutoutCenter 0]; norm_num)
  · rw [cutoutCenter_zero_eq]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    linarith [cos_pi_div_sixteen_gt]
  · rw [cutoutCenter_zero_eq]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; linarith [sin_pi_div_sixteen_bounds.1]

/-- Cavity $B_1$ lies strictly inside `interior (quarterAnnulusDomain 100 200)`. -/
theorem cutoutBall_one_subset_interior :
    cutoutBall 1 ⊆ interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius) := by
  refine interior_ball_subset_openQuarterAnnulus 1 10 rfl ?_ ?_
    (by rw [norm_cutoutCenter 1]; norm_num) (by rw [norm_cutoutCenter 1]; norm_num)
  · rw [cutoutCenter_one_eq]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    linarith [sin_pi_div_sixteen_bounds.1]
  · rw [cutoutCenter_one_eq]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; linarith [cos_pi_div_sixteen_gt]

private lemma radial_cutoutBall_notch (i : Fin 4) {c_r R s_wall s_int s_ext : ℝ}
    (hc : cutoutCenter i = c_r • diagUnitVec2D) (hr : cutoutRadius i = R)
    (hw : |s_wall - c_r| < R) (hi : |s_int - c_r| < R) (he : |s_ext - c_r| < R)
    (h_wall : s_wall = 100 ∨ s_wall = 200) (hi_lo : 100 < s_int) (hi_hi : s_int < 200)
    (he0 : 0 ≤ s_ext) (he_out : s_ext < 100 ∨ 200 < s_ext) :
    (s_wall • diagUnitVec2D ∈ cutoutBall i ∧
      s_wall • diagUnitVec2D ∈ quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius ∧
      ‖s_wall • diagUnitVec2D‖ = s_wall) ∧
    (s_int • diagUnitVec2D ∈ cutoutBall i ∧ s_int • diagUnitVec2D ∈
      interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius)) ∧
    (s_ext • diagUnitVec2D ∈ cutoutBall i ∧
      s_ext • diagUnitVec2D ∉ quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius) := by
  have hu : ‖diagUnitVec2D‖ = 1 := norm_cos_sin_fin_two (Real.pi / 4)
  have hu0 : 0 < diagUnitVec2D 0 := by dsimp [diagUnitVec2D]; rw [Real.cos_pi_div_four]; positivity
  have hu1 : 0 < diagUnitVec2D 1 := by dsimp [diagUnitVec2D]; rw [Real.sin_pi_div_four]; positivity
  have hmem s (hs : |s - c_r| < R) : s • diagUnitVec2D ∈ cutoutBall i := by
    rw [cutoutBall, Metric.mem_ball, dist_eq_norm, hc, hr, ← sub_smul, norm_smul, hu, mul_one,
      Real.norm_eq_abs]; exact hs
  have hnorm s (hs : 0 ≤ s) : ‖s • diagUnitVec2D‖ = s := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hs]
  have hw0 : 0 ≤ s_wall := by rcases h_wall with rfl | rfl <;> norm_num
  refine ⟨⟨hmem s_wall hw, ?_, hnorm s_wall hw0⟩,
    ⟨hmem s_int hi, openQuarterAnnulus_subset_interior ?_⟩, ⟨hmem s_ext he, ?_⟩⟩
  · rw [mem_quarterAnnulusDomain_iff, cylinderInnerRadius_def, cylinderOuterRadius_def,
      hnorm s_wall hw0]
    exact ⟨mul_nonneg hw0 hu0.le, mul_nonneg hw0 hu1.le, by rcases h_wall with rfl | rfl <;>
      norm_num, by rcases h_wall with rfl | rfl <;> norm_num⟩
  · rw [Set.mem_ofPred_eq, cylinderInnerRadius_def, cylinderOuterRadius_def, hnorm s_int (by
      linarith)]
    exact ⟨mul_pos (by linarith) hu0, mul_pos (by linarith) hu1, by nlinarith, by nlinarith⟩
  · intro h; rw [mem_quarterAnnulusDomain_iff, cylinderInnerRadius_def, cylinderOuterRadius_def,
      hnorm s_ext he0] at h; rcases he_out with hlt | hgt <;> nlinarith [h.2.2.1, h.2.2.2]

/-- Cavity $B_2$ notches the inner wall. -/
theorem cutoutBall_two_notches_innerWall :
    (cutoutBall 2 ∩ quarterAnnulusInnerWall cylinderInnerRadius cylinderOuterRadius).Nonempty ∧
    (cutoutBall 2 ∩
      interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius)).Nonempty ∧
    (cutoutBall 2 \ quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius).Nonempty := by
  have h := radial_cutoutBall_notch 2 (c_r := 80) (R := 30) (s_wall := 100) (s_int := 105)
    (s_ext := 80) (by simp [cutoutCenter, cylinderInnerRadius_def, diagUnitVec2D]; norm_num) rfl
    (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl (by norm_num))
  exact ⟨⟨_, h.1.1, h.1.2.1, by rw [h.1.2.2, cylinderInnerRadius_def]⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩⟩

/-- Cavity $B_3$ notches the outer wall. -/
theorem cutoutBall_three_notches_outerWall :
    (cutoutBall 3 ∩ quarterAnnulusOuterWall cylinderInnerRadius cylinderOuterRadius).Nonempty ∧
    (cutoutBall 3 ∩
      interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius)).Nonempty ∧
    (cutoutBall 3 \ quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius).Nonempty := by
  have h := radial_cutoutBall_notch 3 (c_r := 220) (R := 50) (s_wall := 200) (s_int := 195)
    (s_ext := 220) cutoutCenter_three_eq rfl (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))
  exact ⟨⟨_, h.1.1, h.1.2.1, by rw [h.1.2.2, cylinderOuterRadius_def]⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩⟩

private lemma inner_u_pi16_pi4_lt :
    ⟪(!₂[Real.cos (Real.pi / 16), Real.sin (Real.pi / 16)] : EuclideanSpace ℝ (Fin 2)),
      diagUnitVec2D⟫_ℝ < 9 / 10 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2_0 := Real.sqrt_nonneg 2; have hc := Real.cos_le_one (Real.pi / 16)
  have hc0 : 0 ≤ Real.cos (Real.pi / 16) := by linarith [cos_pi_div_sixteen_gt]
  have hs := sin_pi_div_sixteen_bounds.2
  have hs0 : 0 ≤ Real.sin (Real.pi / 16) := by linarith [sin_pi_div_sixteen_bounds.1]
  nlinarith
private lemma dist_sq_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
private lemma dist_cutoutCenter_gt (i j : Fin 4) (hij : i < j) :
    cutoutRadius i + cutoutRadius j < dist (cutoutCenter i) (cutoutCenter j) := by
  have htri (a b : Fin 4)
      (h : cutoutRadius a + cutoutRadius b < |‖cutoutCenter a‖ - ‖cutoutCenter b‖|) :
      cutoutRadius a + cutoutRadius b < dist (cutoutCenter a) (cutoutCenter b) :=
    h.trans_le (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _)
  fin_cases i <;> fin_cases j <;> dsimp <;> dsimp [cutoutRadius]
  all_goals (try exact absurd hij (by decide))
  · have hd2 : (30 : ℝ) ^ 2 < dist (cutoutCenter 0) (cutoutCenter 1) ^ 2 := by
      rw [dist_sq_eq, norm_cutoutCenter 0, norm_cutoutCenter 1, cutoutCenter_zero_eq,
        cutoutCenter_one_eq, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have hs := sin_pi_div_sixteen_bounds.2; have hc := Real.cos_le_one (Real.pi / 16)
      have hc0 : 0 ≤ Real.cos (Real.pi / 16) := by linarith [cos_pi_div_sixteen_gt]
      simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num only; nlinarith
    nlinarith [dist_nonneg (x := cutoutCenter 0) (y := cutoutCenter 1)]
  · exact htri 0 2 (by rw [norm_cutoutCenter 0, norm_cutoutCenter 2]; norm_num [cutoutRadius])
  · have hd2 : (70 : ℝ) ^ 2 < dist (cutoutCenter 0) (cutoutCenter 3) ^ 2 := by
      rw [dist_sq_eq, norm_cutoutCenter 0, norm_cutoutCenter 3, cutoutCenter_zero_eq,
        cutoutCenter_three_eq, real_inner_smul_left, real_inner_smul_right]
      dsimp; norm_num only; nlinarith [inner_u_pi16_pi4_lt]
    nlinarith [dist_nonneg (x := cutoutCenter 0) (y := cutoutCenter 3)]
  · exact htri 1 2 (by rw [norm_cutoutCenter 1, norm_cutoutCenter 2]; norm_num [cutoutRadius])
  · exact htri 1 3 (by rw [norm_cutoutCenter 1, norm_cutoutCenter 3]; norm_num [cutoutRadius])
  · exact htri 2 3 (by rw [norm_cutoutCenter 2, norm_cutoutCenter 3]; norm_num [cutoutRadius])

/-- The closures of the four circular cavities $B_0, B_1, B_2, B_3$ are pairwise disjoint. -/
theorem pairwise_disjoint_closure_cutoutBall :
    Pairwise fun i j : Fin 4 ↦ Disjoint (closure (cutoutBall i)) (closure (cutoutBall j)) := by
  have hcl (i : Fin 4) :
      closure (cutoutBall i) = Metric.closedBall (cutoutCenter i) (cutoutRadius i) := by
    rw [cutoutBall]; exact closure_ball _ (by fin_cases i <;> norm_num [cutoutRadius])
  intro i j hij; rw [hcl i, hcl j]; refine Metric.closedBall_disjoint_closedBall ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact dist_cutoutCenter_gt i j hlt
  · rw [dist_comm, add_comm]; exact dist_cutoutCenter_gt j i hgt

/-- The irregular perforated domain has nonempty interior. -/
theorem interior_perforatedQuarterCylinder_nonempty :
    (interior perforatedQuarterCylinder).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := (150 : ℝ) • diagUnitVec2D
  have hnx₀ : ‖x₀‖ = 150 := by
    rw [norm_smul, norm_cos_sin_fin_two, mul_one, Real.norm_eq_abs]; norm_num
  have hnotin (i : Fin 4) : x₀ ∉ closure (cutoutBall i) := by
    rw [cutoutBall, closure_ball _ (by fin_cases i <;> norm_num [cutoutRadius]),
      Metric.mem_closedBall, not_le]
    fin_cases i <;> dsimp [cutoutRadius]
    · have hd2 : (20 : ℝ) ^ 2 < dist x₀ (cutoutCenter 0) ^ 2 := by
        rw [dist_sq_eq, hnx₀, norm_cutoutCenter 0, cutoutCenter_zero_eq, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm]; dsimp; norm_num only
        nlinarith [inner_u_pi16_pi4_lt]
      nlinarith [dist_nonneg (x := x₀) (y := cutoutCenter 0)]
    · have hin : ⟪diagUnitVec2D, !₂[Real.sin (Real.pi / 16), Real.cos (Real.pi / 16)]⟫_ℝ =
          ⟪(!₂[Real.cos (Real.pi / 16), Real.sin (Real.pi / 16)] : EuclideanSpace ℝ (Fin 2)),
            diagUnitVec2D⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          star_trivial, diagUnitVec2D, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
      have hd2 : (10 : ℝ) ^ 2 < dist x₀ (cutoutCenter 1) ^ 2 := by
        rw [dist_sq_eq, hnx₀, norm_cutoutCenter 1, cutoutCenter_one_eq, real_inner_smul_left,
          real_inner_smul_right, hin]; dsimp; norm_num only; nlinarith [inner_u_pi16_pi4_lt]
      nlinarith [dist_nonneg (x := x₀) (y := cutoutCenter 1)]
    · exact (by rw [hnx₀, norm_cutoutCenter 2]; norm_num : (30 : ℝ) < |‖x₀‖ - ‖cutoutCenter 2‖|
        ).trans_le (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _)
    · exact (by rw [hnx₀, norm_cutoutCenter 3]; norm_num : (50 : ℝ) < |‖x₀‖ - ‖cutoutCenter 3‖|
        ).trans_le (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _)
  have hsub : interior (quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius) ∩
      (closure (cutoutBall 0) ∪ closure (cutoutBall 1) ∪ closure (cutoutBall 2) ∪
        closure (cutoutBall 3))ᶜ ⊆ interior perforatedQuarterCylinder :=
    interior_maximal (fun y hy ↦ ⟨interior_subset hy.1, fun hb ↦ hy.2 (by
      rcases hb with ((h | h) | h) | h <;> simp [subset_closure h])⟩)
      (isOpen_interior.inter (((((isClosed_closure.union isClosed_closure).union
        isClosed_closure).union isClosed_closure)).isOpen_compl))
  refine ⟨x₀, hsub ⟨openQuarterAnnulus_subset_interior ?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq, cylinderInnerRadius_def, cylinderOuterRadius_def, hnx₀]
    dsimp [x₀, diagUnitVec2D]; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨by positivity, by positivity, by norm_num, by norm_num⟩
  · simp only [mem_compl_iff, mem_union, not_or]; exact ⟨⟨⟨hnotin 0, hnotin 1⟩, hnotin 2⟩, hnotin 3⟩

end PerforatedDomain
end Papers.arxiv_2405_04970
end
