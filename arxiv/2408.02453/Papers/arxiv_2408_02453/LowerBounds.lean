module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02453.Defs
public import Papers.arxiv_2408_02453.TestFunctionProfile

import Papers.arxiv_2408_02453.HardyTestFamily

/-!
# Section 2 Lower Bounds on the Best Reverse Riesz Constant `B_{p,s}`

This module combines the boundary Cayley-power Hardy test-family ratio limit from
`HardyTestFamily` with the algebraic and radial-profile optimization from `TestFunctionProfile` to
establish, under standard Lean axioms, all Section 2 lower bounds on `bestReverseRieszConst T p s`
over `AddCircle T` (`[Fact (0 < T)]`):

1. **General two-parameter and radial-branch lower bounds**:
   `inv_rieszTestRatio_le_bestReverseRieszConst`, supremum-infimum duality
   `sSup_inv_rieszTestRatio_eq_inv_sInf` with positivity guard `sInf_rieszTestRatio_pos`,
   `inv_sInf_rieszTestRatio_le_bestReverseRieszConst`, the one-parameter radial lower bounds
   `sub_cos_ratio_le_bestReverseRieszConst` and `add_cos_ratio_le_bestReverseRieszConst` on
   `[0, 1]`, and the branch reductions `sInf_rieszTestRatio_eq_sub_cos_small` (`1 < p ≤ 2`) and
   `sInf_rieszTestRatio_eq_add_cos_large` (`2 < p`).
2. **Sharp `t = 1` lower bounds in Cases 1 and 2 (`1 < p ≤ 2`)**:
   global optimality of `2 ^ (1 - 1 / s) * sin (π / (2 * p))` across the test family
   (`inv_rieszTestRatio_le_two_rpow_mul_sin`, `sSup_sub_cos_ratio_eq_two_rpow_mul_sin`) and the
   resulting lower bounds `two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le`,
   `two_rpow_mul_sin_le_bestReverseRieszConst` (for `p ≤ s`), and
   `two_rpow_mul_sin_le_bestReverseRieszConst_of_pos`.
3. **Interior-root lower bound in Case 3 (`1 < p < 2`, `1 < s < sin⁻²(π / (2 * p))`) and Case 4
   (`0 < s ≤ 1`)**:
   `sSup_sub_cos_ratio_eq_of_root_small`, `existsUnique_root_and_le_bestReverseRieszConst_small`,
   and `sSup_inv_rieszTestRatio_eq_one`.
4. **Dual `p > 2` lower bounds**:
   `inv_rieszTestRatio_le_two_rpow_mul_cos`, `sSup_add_cos_ratio_eq_two_rpow_mul_cos`,
   `two_rpow_mul_cos_le_bestReverseRieszConst_of_inv_cos_sq_le`,
   `two_rpow_mul_cos_le_bestReverseRieszConst` (for `p / (p - 1) ≤ s`),
   `two_rpow_mul_cos_le_bestReverseRieszConst_of_pos`, `sSup_add_cos_ratio_eq_of_root_large`, and
   `existsUnique_root_and_le_bestReverseRieszConst_large`.

## Main declarations

* `inv_rieszTestRatio_le_bestReverseRieszConst`, `sInf_rieszTestRatio_pos`,
  `sSup_inv_rieszTestRatio_eq_inv_sInf`, `inv_sInf_rieszTestRatio_le_bestReverseRieszConst`,
  `sub_cos_ratio_le_bestReverseRieszConst`, `add_cos_ratio_le_bestReverseRieszConst`,
  `sInf_rieszTestRatio_eq_sub_cos_small`, `inv_sInf_sub_cos_le_bestReverseRieszConst`,
  `sInf_rieszTestRatio_eq_add_cos_large`, `inv_sInf_add_cos_le_bestReverseRieszConst`.
* `inv_rieszTestRatio_le_two_rpow_mul_sin`, `sSup_sub_cos_ratio_eq_two_rpow_mul_sin`,
  `two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le`,
  `two_rpow_mul_sin_le_bestReverseRieszConst`,
  `two_rpow_mul_sin_le_bestReverseRieszConst_of_pos`.
* `sSup_sub_cos_ratio_eq_of_root_small`, `existsUnique_root_and_le_bestReverseRieszConst_small`,
  `sSup_inv_rieszTestRatio_eq_one`.
* `inv_rieszTestRatio_le_two_rpow_mul_cos`, `sSup_add_cos_ratio_eq_two_rpow_mul_cos`,
  `two_rpow_mul_cos_le_bestReverseRieszConst_of_inv_cos_sq_le`,
  `two_rpow_mul_cos_le_bestReverseRieszConst`,
  `two_rpow_mul_cos_le_bestReverseRieszConst_of_pos`, `sSup_add_cos_ratio_eq_of_root_large`,
  `existsUnique_root_and_le_bestReverseRieszConst_large`.

## Source correspondence

In `main.tex` (`arXiv:2408.02453v1`, Section 2, lines 146–212):

* Lines 147–182: two-parameter variational lower bound on $B_{p,s}$ and one-parameter `[0, 1]`
  reduction — `inv_rieszTestRatio_le_bestReverseRieszConst`,
  `sSup_inv_rieszTestRatio_eq_inv_sInf`, `inv_sInf_rieszTestRatio_le_bestReverseRieszConst`,
  `sub_cos_ratio_le_bestReverseRieszConst`, `add_cos_ratio_le_bestReverseRieszConst`,
  `sInf_rieszTestRatio_eq_sub_cos_small`, `inv_sInf_sub_cos_le_bestReverseRieszConst`.
* Lines 191–198 (cases 1)–2)): `inv_rieszTestRatio_le_two_rpow_mul_sin`,
  `sSup_sub_cos_ratio_eq_two_rpow_mul_sin`,
  `two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le`,
  `two_rpow_mul_sin_le_bestReverseRieszConst`.
* Lines 199–202 (case 3)): `sSup_sub_cos_ratio_eq_of_root_small`,
  `existsUnique_root_and_le_bestReverseRieszConst_small`.
* Lines 204–205 (case 4)): `sSup_inv_rieszTestRatio_eq_one`.
* Lines 209–210 (dual $p > 2$ regime): `sInf_rieszTestRatio_eq_add_cos_large`,
  `inv_sInf_add_cos_le_bestReverseRieszConst`, `inv_rieszTestRatio_le_two_rpow_mul_cos`,
  `sSup_add_cos_ratio_eq_two_rpow_mul_cos`,
  `two_rpow_mul_cos_le_bestReverseRieszConst_of_inv_cos_sq_le`,
  `two_rpow_mul_cos_le_bestReverseRieszConst`, `sSup_add_cos_ratio_eq_of_root_large`,
  `existsUnique_root_and_le_bestReverseRieszConst_large`.

## Formalization Notes

As documented and formally disproved in `TestFunctionProfile.not_forall_section2_case3_literal`,
lines 191 and 199 of `main.tex` print the cases 1) and 3) threshold
for $1 < p < 2$ as $1 / \cos^2(\pi / (2 p))$ rather than $1 / \sin^2(\pi / (2 p))$; the lower-bound
deductions in `two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le` and
`existsUnique_root_and_le_bestReverseRieszConst_small` use the repaired threshold
$(\sin(\pi / (2 p))^2)^{-1}$.
-/

public section

namespace Papers.arxiv_2408_02453

open Real Set

/-! ### 1. Algebraic Bounds and Order Helpers -/

private lemma abs_cos_pi_div_lt_one {p : ℝ} (hp : 1 < p) :
    |Real.cos (Real.pi / p)| < 1 := by
  have hsin : 0 < Real.sin (Real.pi / p) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      (div_lt_self Real.pi_pos hp)
  have hsq : Real.cos (Real.pi / p) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p), sq_pos_of_pos hsin]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma sin_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.sin (Real.pi / (2 * p)) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))

private lemma cos_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.cos (Real.pi / (2 * p)) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * p)],
      (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith [Real.pi_pos])⟩

private lemma cos_pi_div_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.cos (Real.pi / p) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < p)],
      (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith [Real.pi_pos])⟩

private lemma half_le_radial_branch {c s t : ℝ} (hc : |c| < 1) (hs : 0 < s)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * c) := by
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  have hq_pos : 0 < 1 + t ^ 2 - 2 * t * c := by nlinarith [sq_nonneg (t - c)]
  have hq_le : 1 + t ^ 2 - 2 * t * c ≤ 4 := by nlinarith [ht.1, ht.2]
  have hnum : 1 ≤ (1 + t ^ s) ^ (1 / s) :=
    Real.one_le_rpow (by linarith [Real.rpow_nonneg ht.1 s]) (by positivity)
  have hden : Real.sqrt (1 + t ^ 2 - 2 * t * c) ≤ 2 := by
    calc Real.sqrt (1 + t ^ 2 - 2 * t * c)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hq_le
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact div_le_div₀ (zero_le_one.trans hnum) hnum (Real.sqrt_pos.mpr hq_pos) hden

private lemma half_le_rieszTestRatio {p s α β : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hαβ : α ≠ 0 ∨ β ≠ 0) : (1 / 2 : ℝ) ≤ rieszTestRatio p s α β := by
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp
  obtain ⟨t, ht, hEq | hEq⟩ := rieszTestRatio_mem_union_Icc hp hs hαβ
  · rw [hEq, show 1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) =
        1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) by ring]
    exact half_le_radial_branch (by simpa using hc) hs ht
  · rw [hEq]
    exact half_le_radial_branch hc hs ht

private lemma rieszTestRatio_pos {p s α β : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hαβ : α ≠ 0 ∨ β ≠ 0) : 0 < rieszTestRatio p s α β :=
  lt_of_lt_of_le (by norm_num) (half_le_rieszTestRatio hp hs hαβ)

private lemma sSup_inv_eq_inv_sInf {S : Set ℝ} (hS : S.Nonempty) {m : ℝ} (hm : 0 < m)
    (hlow : ∀ x ∈ S, m ≤ x) :
    sSup (Inv.inv '' S) = (sInf S)⁻¹ := by
  have hBddBelow : BddBelow S := ⟨m, hlow⟩
  have hsInf_pos : 0 < sInf S := lt_of_lt_of_le hm (le_csInf hS hlow)
  have hBddAbove : BddAbove (Inv.inv '' S) :=
    ⟨m⁻¹, by rintro _ ⟨x, hx, rfl⟩; exact inv_anti₀ hm (hlow x hx)⟩
  apply le_antisymm
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact inv_anti₀ hsInf_pos (csInf_le hBddBelow hx)
  · rcases hS with ⟨x₀, hx₀⟩
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hm (hlow x₀ hx₀)
    have hsSup_pos : 0 < sSup (Inv.inv '' S) :=
      lt_of_lt_of_le (inv_pos.mpr hx₀_pos) (le_csSup hBddAbove ⟨x₀, hx₀, rfl⟩)
    rw [inv_le_comm₀ hsInf_pos hsSup_pos]
    exact le_csInf ⟨x₀, hx₀⟩ fun x hx ↦
      (inv_le_comm₀ hsSup_pos (lt_of_lt_of_le hm (hlow x hx))).mpr
        (le_csSup hBddAbove ⟨x, hx, rfl⟩)

private lemma radial_inv_le_of_profile_le {c s t₀ t : ℝ} (hc : |c| < 1) (hs : 0 < s)
    (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t)
    (hle : rieszRadialProfile c s t₀ ≤ rieszRadialProfile c s t) :
    Real.sqrt (1 + t ^ 2 - 2 * t * c) / (1 + t ^ s) ^ (1 / s) ≤
      Real.sqrt (1 + t₀ ^ 2 - 2 * t₀ * c) / (1 + t₀ ^ s) ^ (1 / s) := by
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  have hq₀ : 0 < 1 + t₀ ^ 2 - 2 * t₀ * c := by nlinarith [sq_nonneg (t₀ - c)]
  have hG₀_nn : 0 ≤ rieszRadialProfile c s t₀ := by
    rw [rieszRadialProfile_def]
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hq₀.le s)
  have hrpow : rieszRadialProfile c s t₀ ^ (1 / (2 * s)) ≤
      rieszRadialProfile c s t ^ (1 / (2 * s)) :=
    Real.rpow_le_rpow hG₀_nn hle (by positivity)
  rw [rieszRadialProfile_rpow_inv_two_mul hc hs ht₀,
    rieszRadialProfile_rpow_inv_two_mul hc hs ht] at hrpow
  have hpos₀ : 0 < (1 + t₀ ^ s) ^ (1 / s) / Real.sqrt (1 + t₀ ^ 2 - 2 * t₀ * c) :=
    div_pos (Real.rpow_pos_of_pos (by linarith [Real.rpow_nonneg ht₀ s]) _)
      (Real.sqrt_pos.mpr hq₀)
  simpa only [inv_div] using inv_anti₀ hpos₀ hrpow

/-! ### 2. General Two-Parameter and Radial-Branch Lower Bounds -/

section GeneralBounds

variable {T : ℝ} [Fact (0 < T)]

/-- **Two-parameter lower bound on `bestReverseRieszConst`** (`1 < p`, `0 < s`,
`α ≠ 0 ∨ β ≠ 0`): `(rieszTestRatio p s α β)⁻¹ ≤ bestReverseRieszConst T p s`. -/
theorem inv_rieszTestRatio_le_bestReverseRieszConst {p s α β : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (rieszTestRatio p s α β)⁻¹ ≤ bestReverseRieszConst T p s := by
  rw [rieszTestRatio_def, inv_div, ← Real.sqrt_eq_rpow]
  exact div_rieszTestRatio_le_bestReverseRieszConst hp hs hαβ

/-- Strict positivity of `sInf` of `rieszTestRatio p s` over nonzero `(α, β) ∈ ℝ²`
(`1 < p`, `0 < s`), guarding `(sInf ...)⁻¹` against zero-inversion totalization. -/
theorem sInf_rieszTestRatio_pos {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    0 < sInf ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) := by
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_
  refine le_csInf ⟨_, ⟨(1, 0), Or.inl one_ne_zero, rfl⟩⟩ ?_
  rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩
  exact half_le_rieszTestRatio hp hs hαβ

/-- Supremum-infimum identity `sup_{(α, β) ≠ (0, 0)} T(α, β)⁻¹ = (inf_{(α, β) ≠ (0, 0)} T(α, β))⁻¹`
for `1 < p` and `0 < s`. -/
theorem sSup_inv_rieszTestRatio_eq_inv_sInf {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    sSup ((fun q : ℝ × ℝ ↦ (rieszTestRatio p s q.1 q.2)⁻¹) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) =
      (sInf ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}))⁻¹ := by
  have himg : ((fun q : ℝ × ℝ ↦ (rieszTestRatio p s q.1 q.2)⁻¹) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) =
      Inv.inv '' ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) := by
    rw [← Set.image_comp]; rfl
  rw [himg]
  exact sSup_inv_eq_inv_sInf ⟨_, ⟨(1, 0), Or.inl one_ne_zero, rfl⟩⟩ (by norm_num : (0 : ℝ) < 1 / 2)
    (by rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩; exact half_le_rieszTestRatio hp hs hαβ)

/-- **Variational two-parameter lower bound on `bestReverseRieszConst`** (`1 < p`, `0 < s`). -/
theorem inv_sInf_rieszTestRatio_le_bestReverseRieszConst {p s : ℝ}
    (hp : 1 < p) (hs : 0 < s) :
    (sInf ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}))⁻¹ ≤
      bestReverseRieszConst T p s := by
  rw [← sSup_inv_rieszTestRatio_eq_inv_sInf hp hs]
  refine csSup_le ⟨_, ⟨(1, 0), Or.inl one_ne_zero, rfl⟩⟩ ?_
  rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩
  exact inv_rieszTestRatio_le_bestReverseRieszConst hp hs hαβ

/-- **One-parameter `- 2 t cos (π / p)` radial lower bound on `bestReverseRieszConst`**
(`1 < p`, `0 < s`, `t ∈ [0, 1]`). -/
theorem sub_cos_ratio_le_bestReverseRieszConst {p s t : ℝ}
    (hp : 1 < p) (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s) ≤
      bestReverseRieszConst T p s := by
  obtain ⟨α, β, hαβ, -, hEq⟩ := exists_rieszTestRatio_eq_sub (s := s) hp ht
  have hle := inv_rieszTestRatio_le_bestReverseRieszConst (T := T) hp hs hαβ
  rwa [hEq, inv_div] at hle

/-- **One-parameter `+ 2 t cos (π / p)` radial lower bound on `bestReverseRieszConst`**
(`1 < p`, `0 < s`, `t ∈ [0, 1]`). -/
theorem add_cos_ratio_le_bestReverseRieszConst {p s t : ℝ}
    (hp : 1 < p) (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s) ≤
      bestReverseRieszConst T p s := by
  obtain ⟨α, β, hαβ, -, hEq⟩ := exists_rieszTestRatio_eq_add (s := s) hp ht
  have hle := inv_rieszTestRatio_le_bestReverseRieszConst (T := T) hp hs hαβ
  rwa [hEq, inv_div] at hle

/-- For `1 < p ≤ 2` and `0 < s`, the global infimum of `rieszTestRatio p s` over nonzero `(α, β)`
coincides with the infimum of `(1 + t ^ s) ^ (1 / s) / √(1 + t ^ 2 - 2 t cos (π / p))` on
`[0, 1]`. -/
theorem sInf_rieszTestRatio_eq_sub_cos_small {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : 0 < s) :
    sInf ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) =
      sInf ((fun t : ℝ ↦
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p))) ''
          Set.Icc (0 : ℝ) 1) := by
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp1
  have hBdd2 : BddBelow ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) ''
      {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) :=
    ⟨1 / 2, by rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩; exact half_le_rieszTestRatio hp1 hs hαβ⟩
  have hBdd1 : BddBelow ((fun t : ℝ ↦
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p))) ''
        Set.Icc (0 : ℝ) 1) :=
    ⟨1 / 2, by rintro _ ⟨t, ht, rfl⟩; exact half_le_radial_branch hc hs ht⟩
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    obtain ⟨α, β, hαβ, -, hEq⟩ := exists_rieszTestRatio_eq_sub (s := s) hp1 ht
    rw [← hEq]
    exact csInf_le hBdd2 ⟨(α, β), hαβ, rfl⟩
  · refine le_csInf ⟨_, ⟨(1, 0), Or.inl one_ne_zero, rfl⟩⟩ ?_
    rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩
    dsimp only at hαβ ⊢
    obtain ⟨t, ht, hEq | hEq⟩ := rieszTestRatio_mem_union_Icc hp1 hs hαβ
    · rw [hEq]
      refine (csInf_le hBdd1 ⟨t, ht, rfl⟩).trans ?_
      have hnum_nn : 0 ≤ (1 + t ^ s) ^ (1 / s) :=
        Real.rpow_nonneg (by linarith [Real.rpow_nonneg ht.1 s]) _
      obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
      have hq_pos : 0 < 1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) := by
        nlinarith [sq_nonneg (t + Real.cos (Real.pi / p))]
      exact div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr hq_pos)
        (sqrt_add_cos_le_sqrt_sub_cos hp1 hp2 ht.1)
    · rw [hEq]
      exact csInf_le hBdd1 ⟨t, ht, rfl⟩

/-- Variational `[0, 1]` lower bound `(inf_{t ∈ [0, 1]} (1 + t ^ s) ^ (1 / s) / √(1 + t ^ 2 -
2 t cos (π / p)))⁻¹ ≤ bestReverseRieszConst T p s` for `1 < p ≤ 2` and `0 < s`. -/
theorem inv_sInf_sub_cos_le_bestReverseRieszConst {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : 0 < s) :
    (sInf ((fun t : ℝ ↦
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p))) ''
          Set.Icc (0 : ℝ) 1))⁻¹ ≤ bestReverseRieszConst T p s := by
  rw [← sInf_rieszTestRatio_eq_sub_cos_small hp1 hp2 hs]
  exact inv_sInf_rieszTestRatio_le_bestReverseRieszConst hp1 hs

/-- Dual `p > 2` branch reduction: for `2 < p` and `0 < s`, the global infimum of
`rieszTestRatio p s` over nonzero `(α, β)` coincides with the infimum of
`(1 + t ^ s) ^ (1 / s) / √(1 + t ^ 2 + 2 t cos (π / p))` on `[0, 1]`. -/
theorem sInf_rieszTestRatio_eq_add_cos_large {p s : ℝ} (hp : 2 < p) (hs : 0 < s) :
    sInf ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) =
      sInf ((fun t : ℝ ↦
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p))) ''
          Set.Icc (0 : ℝ) 1) := by
  have hp1 : 1 < p := by linarith
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp1
  have hBdd2 : BddBelow ((fun q : ℝ × ℝ ↦ rieszTestRatio p s q.1 q.2) ''
      {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) :=
    ⟨1 / 2, by rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩; exact half_le_rieszTestRatio hp1 hs hαβ⟩
  have hBdd1 : BddBelow ((fun t : ℝ ↦
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p))) ''
        Set.Icc (0 : ℝ) 1) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [show 1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) =
      1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) by ring]
    exact half_le_radial_branch (by simpa using hc) hs ht
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    obtain ⟨α, β, hαβ, -, hEq⟩ := exists_rieszTestRatio_eq_add (s := s) hp1 ht
    rw [← hEq]
    exact csInf_le hBdd2 ⟨(α, β), hαβ, rfl⟩
  · refine le_csInf ⟨_, ⟨(1, 0), Or.inl one_ne_zero, rfl⟩⟩ ?_
    rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩
    dsimp only at hαβ ⊢
    obtain ⟨t, ht, hEq | hEq⟩ := rieszTestRatio_mem_union_Icc hp1 hs hαβ
    · rw [hEq]
      exact csInf_le hBdd1 ⟨t, ht, rfl⟩
    · rw [hEq]
      refine (csInf_le hBdd1 ⟨t, ht, rfl⟩).trans ?_
      have hnum_nn : 0 ≤ (1 + t ^ s) ^ (1 / s) :=
        Real.rpow_nonneg (by linarith [Real.rpow_nonneg ht.1 s]) _
      obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
      have hq_pos : 0 < 1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p) := by
        nlinarith [sq_nonneg (t - Real.cos (Real.pi / p))]
      refine div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr hq_pos) (Real.sqrt_le_sqrt ?_)
      nlinarith [cos_pi_div_pos hp, ht.1]

/-- Dual variational `[0, 1]` lower bound `(inf_{t ∈ [0, 1]} (1 + t ^ s) ^ (1 / s) / √(1 + t ^ 2 +
2 t cos (π / p)))⁻¹ ≤ bestReverseRieszConst T p s` for `2 < p` and `0 < s`. -/
theorem inv_sInf_add_cos_le_bestReverseRieszConst {p s : ℝ} (hp : 2 < p) (hs : 0 < s) :
    (sInf ((fun t : ℝ ↦
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p))) ''
          Set.Icc (0 : ℝ) 1))⁻¹ ≤ bestReverseRieszConst T p s := by
  rw [← sInf_rieszTestRatio_eq_add_cos_large hp hs]
  exact inv_sInf_rieszTestRatio_le_bestReverseRieszConst (by linarith) hs

end GeneralBounds

/-! ### 3. Sharp `t = 1` Lower Bounds in Cases 1 and 2 (`1 < p ≤ 2`) -/

section SmallExponentCasesOneTwo

variable {T : ℝ} [Fact (0 < T)]

/-- Global optimality of `(α, β) = (0, 1)` for `(rieszTestRatio p s α β)⁻¹` when `1 < p ≤ 2` and
`(sin (π / (2 * p)) ^ 2)⁻¹ ≤ s`. -/
theorem inv_rieszTestRatio_le_two_rpow_mul_sin {p s α β : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s)
    (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (rieszTestRatio p s α β)⁻¹ ≤ (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) := by
  have hs_pos : 0 < s :=
    lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos (sin_pi_div_two_mul_pos hp1))) hs
  rw [← rieszTestRatio_zero_one hp1]
  exact inv_anti₀ (rieszTestRatio_pos hp1 hs_pos (Or.inr one_ne_zero))
    (rieszTestRatio_zero_one_le hp1 hp2 hs hαβ)

/-- For `1 < p ≤ 2` and `(sin (π / (2 * p)) ^ 2)⁻¹ ≤ s`, the maximum of the radial lower-bound
profile `√(1 + t ^ 2 - 2 t cos (π / p)) / (1 + t ^ s) ^ (1 / s)` on `[0, 1]` is attained at `t = 1`
and equals `2 ^ (1 - 1 / s) * sin (π / (2 * p))`. -/
theorem sSup_sub_cos_ratio_eq_two_rpow_mul_sin {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) :
    sSup ((fun t : ℝ ↦
        Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s)) ''
          Set.Icc (0 : ℝ) 1) =
      (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) := by
  have hub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s) ≤
        (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) := by
    intro t ht
    obtain ⟨α, β, hαβ, -, hEq⟩ := exists_rieszTestRatio_eq_sub (s := s) hp1 ht
    have hle := inv_rieszTestRatio_le_two_rpow_mul_sin hp1 hp2 hs hαβ
    rwa [hEq, inv_div] at hle
  have heval1 :
      Real.sqrt (1 + (1 : ℝ) ^ 2 - 2 * 1 * Real.cos (Real.pi / p)) / (1 + (1 : ℝ) ^ s) ^ (1 / s) =
        (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) := by
    have hsub := congrArg Inv.inv (rieszTestRatio_sub_div_two (s := s) hp1 zero_le_one)
    rw [show ((1 - (1 : ℝ)) / 2 : ℝ) = 0 by norm_num,
      show ((1 + (1 : ℝ)) / 2 : ℝ) = 1 by norm_num, inv_div, rieszTestRatio_zero_one hp1] at hsub
    exact hsub.symm
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hub t ht)
  · rw [← heval1]
    exact le_csSup ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hub t ht⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **Sharp lower bound for `1 < p ≤ 2` and `(sin (π / (2 * p)) ^ 2)⁻¹ ≤ s`**:
`2 ^ (1 - 1 / s) * sin (π / (2 * p)) ≤ bestReverseRieszConst T p s`. -/
theorem two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) :
    (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) ≤ bestReverseRieszConst T p s := by
  have hs_pos : 0 < s :=
    lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos (sin_pi_div_two_mul_pos hp1))) hs
  rw [← sSup_sub_cos_ratio_eq_two_rpow_mul_sin hp1 hp2 hs]
  exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact sub_cos_ratio_le_bestReverseRieszConst hp1 hs_pos ht)

/-- **Sharp lower bound on `bestReverseRieszConst` for `1 < p ≤ 2` and `p ≤ s`**:
`2 ^ (1 - 1 / s) * sin (π / (2 * p)) ≤ bestReverseRieszConst T p s`. -/
theorem two_rpow_mul_sin_le_bestReverseRieszConst {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s) :
    (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) ≤ bestReverseRieszConst T p s :=
  two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le hp1 hp2
    ((inv_sin_sq_le_self hp1 hp2).trans hps)

/-- Direct `(α, β) = (0, 1)` test-function lower bound
`2 ^ (1 - 1 / s) * sin (π / (2 * p)) ≤ bestReverseRieszConst T p s` valid for all `1 < p` and
`0 < s`. -/
theorem two_rpow_mul_sin_le_bestReverseRieszConst_of_pos {p s : ℝ}
    (hp : 1 < p) (hs : 0 < s) :
    (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) ≤ bestReverseRieszConst T p s := by
  rw [← rieszTestRatio_zero_one hp]
  exact inv_rieszTestRatio_le_bestReverseRieszConst hp hs (Or.inr one_ne_zero)

end SmallExponentCasesOneTwo

/-! ### 4. Interior-Root Lower Bound in Case 3 and Boundary Bound in Case 4 -/

section SmallExponentCasesThreeFour

variable {T : ℝ} [Fact (0 < T)]

/-- For `1 < p < 2` and `1 < s < (sin (π / (2 * p)) ^ 2)⁻¹`, the radial lower-bound profile on
`[0, 1]` attains its global maximum at the unique interior root `t₀ ∈ (0, 1)` of
`rieszRadialAux (cos (π / p)) s`. -/
theorem sSup_sub_cos_ratio_eq_of_root_small {p s t₀ : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hs1 : 1 < s)
    (hs2 : s < (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹)
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : rieszRadialAux (Real.cos (Real.pi / p)) s t₀ = 0) :
    sSup ((fun t : ℝ ↦
        Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s)) ''
          Set.Icc (0 : ℝ) 1) =
      Real.sqrt (1 + t₀ ^ 2 - 2 * t₀ * Real.cos (Real.pi / p)) / (1 + t₀ ^ s) ^ (1 / s) := by
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp1
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s) ≤
        Real.sqrt (1 + t₀ ^ 2 - 2 * t₀ * Real.cos (Real.pi / p)) / (1 + t₀ ^ s) ^ (1 / s) :=
    fun t ht ↦ radial_inv_le_of_profile_le hc hs_pos ht₀.1.le ht.1
      (rieszRadialProfile_min_of_root_small hp1 hp2 hs1 hs2 ht₀ hroot ht)
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hub t ht)
  · exact le_csSup ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hub t ht⟩
      ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, rfl⟩

/-- **Interior-minimizer lower bound** (`1 < p < 2`, `1 < s < (sin (π / (2 * p)) ^ 2)⁻¹`): there
exists a unique root `t₀ ∈ (0, 1)` of `rieszRadialAux (cos (π / p)) s`, and at `t₀` the radial
ratio bounds `bestReverseRieszConst T p s` from below. -/
theorem existsUnique_root_and_le_bestReverseRieszConst_small {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hs1 : 1 < s)
    (hs2 : s < (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹) :
    ∃! t₀ : ℝ, t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      rieszRadialAux (Real.cos (Real.pi / p)) s t₀ = 0 ∧
      Real.sqrt (1 + t₀ ^ 2 - 2 * t₀ * Real.cos (Real.pi / p)) /
        (1 + t₀ ^ s) ^ (1 / s) ≤ bestReverseRieszConst T p s := by
  obtain ⟨t₀, ⟨ht₀, hroot⟩, huniq⟩ := existsUnique_rieszRadialAux_eq_zero_small hp1 hp2 hs1 hs2
  refine ⟨t₀, ⟨ht₀, hroot, sub_cos_ratio_le_bestReverseRieszConst hp1 (zero_lt_one.trans hs1)
    ⟨ht₀.1.le, ht₀.2.le⟩⟩, fun y ⟨hy, hy_root, _⟩ ↦ huniq y ⟨hy, hy_root⟩⟩

/-- **Subadditive-exponent test-family supremum** (`1 < p`, `s ∈ (0, 1]`): the global supremum of
`(rieszTestRatio p s α β)⁻¹` over nonzero `(α, β) ∈ ℝ²` equals `1`, attained at `(1, 1)` /
`t = 0`. -/
theorem sSup_inv_rieszTestRatio_eq_one {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    sSup ((fun q : ℝ × ℝ ↦ (rieszTestRatio p s q.1 q.2)⁻¹) '' {q | q.1 ≠ 0 ∨ q.2 ≠ 0}) = 1 := by
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp
  have hub : ∀ q : ℝ × ℝ, (q.1 ≠ 0 ∨ q.2 ≠ 0) → (rieszTestRatio p s q.1 q.2)⁻¹ ≤ 1 := by
    rintro ⟨α, β⟩ hαβ
    obtain ⟨t, ht, hEq | hEq⟩ := rieszTestRatio_mem_union_Icc hp hs.1 hαβ
    · have hp1 : 0 < p - 1 := by linarith
      set q := p / (p - 1)
      have hq : 1 < q := (one_lt_div hp1).mpr (by linarith)
      have hcos_q : Real.cos (Real.pi / q) = -Real.cos (Real.pi / p) := by
        have hangle : Real.pi / q = Real.pi - Real.pi / p := by
          dsimp [q]; field_simp [hp1.ne', (by linarith : p ≠ 0)]
        rw [hangle, Real.cos_pi_sub]
      have hle := rieszRadialProfile_one_le_of_mem_Ioc hq hs ht
      rw [hcos_q, ← rieszRadialProfile_zero (-Real.cos (Real.pi / p)) hs.1] at hle
      have hinv := radial_inv_le_of_profile_le (by simpa using hc) hs.1 le_rfl ht.1 hle
      rw [hEq, inv_div]
      simpa [show 1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) =
        1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) by ring, Real.zero_rpow hs.1.ne'] using hinv
    · have hle := rieszRadialProfile_one_le_of_mem_Ioc hp hs ht
      rw [← rieszRadialProfile_zero (Real.cos (Real.pi / p)) hs.1] at hle
      have hinv := radial_inv_le_of_profile_le hc hs.1 le_rfl ht.1 hle
      rw [hEq, inv_div]
      simpa [Real.zero_rpow hs.1.ne'] using hinv
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨(1, 1), Or.inl one_ne_zero, rfl⟩⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hub q hq)
  · have h11 : (rieszTestRatio p s 1 1)⁻¹ = 1 := by rw [rieszTestRatio_one_one hs.1, inv_one]
    rw [← h11]
    exact le_csSup ⟨1, by rintro _ ⟨q, hq, rfl⟩; exact hub q hq⟩
      ⟨(1, 1), Or.inl one_ne_zero, rfl⟩

end SmallExponentCasesThreeFour

/-! ### 5. Dual Large-Exponent (`p > 2`) Lower Bounds -/

section LargeExponentBounds

variable {T : ℝ} [Fact (0 < T)]

/-- Global optimality of `(α, β) = (1, 0)` for `(rieszTestRatio p s α β)⁻¹` when `2 < p` and
`(cos (π / (2 * p)) ^ 2)⁻¹ ≤ s`. -/
theorem inv_rieszTestRatio_le_two_rpow_mul_cos {p s α β : ℝ}
    (hp : 2 < p) (hs : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s)
    (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (rieszTestRatio p s α β)⁻¹ ≤ (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
  have hp1 : 1 < p := by linarith
  have hs_pos : 0 < s :=
    lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos (cos_pi_div_two_mul_pos hp1))) hs
  rw [← rieszTestRatio_one_zero hp1]
  exact inv_anti₀ (rieszTestRatio_pos hp1 hs_pos (Or.inl one_ne_zero))
    (rieszTestRatio_one_zero_le hp hs hαβ)

/-- For `2 < p` and `(cos (π / (2 * p)) ^ 2)⁻¹ ≤ s`, the maximum of the dual radial lower-bound
profile `√(1 + t ^ 2 + 2 t cos (π / p)) / (1 + t ^ s) ^ (1 / s)` on `[0, 1]` is attained at `t = 1`
and equals `2 ^ (1 - 1 / s) * cos (π / (2 * p))`. -/
theorem sSup_add_cos_ratio_eq_two_rpow_mul_cos {p s : ℝ}
    (hp : 2 < p) (hs : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) :
    sSup ((fun t : ℝ ↦
        Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s)) ''
          Set.Icc (0 : ℝ) 1) =
      (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
  have hp1 : 1 < p := by linarith
  have hub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s) ≤
        (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
    intro t ht
    obtain ⟨α, β, hαβ, -, hEq⟩ := exists_rieszTestRatio_eq_add (s := s) hp1 ht
    have hle := inv_rieszTestRatio_le_two_rpow_mul_cos hp hs hαβ
    rwa [hEq, inv_div] at hle
  have heval1 :
      Real.sqrt (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos (Real.pi / p)) / (1 + (1 : ℝ) ^ s) ^ (1 / s) =
        (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
    have hadd := congrArg Inv.inv (rieszTestRatio_add_div_two (s := s) hp1 zero_le_one)
    rw [show ((1 + (1 : ℝ)) / 2 : ℝ) = 1 by norm_num,
      show ((1 - (1 : ℝ)) / 2 : ℝ) = 0 by norm_num, inv_div, rieszTestRatio_one_zero hp1] at hadd
    exact hadd.symm
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hub t ht)
  · rw [← heval1]
    exact le_csSup ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hub t ht⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **Sharp dual lower bound for `2 < p` and `(cos (π / (2 * p)) ^ 2)⁻¹ ≤ s`**:
`2 ^ (1 - 1 / s) * cos (π / (2 * p)) ≤ bestReverseRieszConst T p s`. -/
theorem two_rpow_mul_cos_le_bestReverseRieszConst_of_inv_cos_sq_le {p s : ℝ}
    (hp : 2 < p) (hs : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) :
    (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) ≤ bestReverseRieszConst T p s := by
  have hp1 : 1 < p := by linarith
  have hs_pos : 0 < s :=
    lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos (cos_pi_div_two_mul_pos hp1))) hs
  rw [← sSup_add_cos_ratio_eq_two_rpow_mul_cos hp hs]
  exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact add_cos_ratio_le_bestReverseRieszConst hp1 hs_pos ht)

/-- **Sharp dual lower bound on `bestReverseRieszConst` for `2 < p` and `p / (p - 1) ≤ s`**:
`2 ^ (1 - 1 / s) * cos (π / (2 * p)) ≤ bestReverseRieszConst T p s`. -/
theorem two_rpow_mul_cos_le_bestReverseRieszConst {p s : ℝ}
    (hp : 2 < p) (hps : p / (p - 1) ≤ s) :
    (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) ≤ bestReverseRieszConst T p s :=
  two_rpow_mul_cos_le_bestReverseRieszConst_of_inv_cos_sq_le hp
    ((inv_cos_sq_le_div_sub_one hp.le).trans hps)

/-- Direct `(α, β) = (1, 0)` test-function lower bound
`2 ^ (1 - 1 / s) * cos (π / (2 * p)) ≤ bestReverseRieszConst T p s` valid for all `1 < p` and
`0 < s`. -/
theorem two_rpow_mul_cos_le_bestReverseRieszConst_of_pos {p s : ℝ}
    (hp : 1 < p) (hs : 0 < s) :
    (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) ≤ bestReverseRieszConst T p s := by
  rw [← rieszTestRatio_one_zero hp]
  exact inv_rieszTestRatio_le_bestReverseRieszConst hp hs (Or.inl one_ne_zero)

/-- For `2 < p` and `1 < s < (cos (π / (2 * p)) ^ 2)⁻¹`, the dual radial lower-bound profile on
`[0, 1]` attains its global maximum at the unique interior root `t₀ ∈ (0, 1)` of
`rieszRadialAux (-cos (π / p)) s`. -/
theorem sSup_add_cos_ratio_eq_of_root_large {p s t₀ : ℝ}
    (hp : 2 < p) (hs1 : 1 < s) (hs2 : s < (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹)
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : rieszRadialAux (-Real.cos (Real.pi / p)) s t₀ = 0) :
    sSup ((fun t : ℝ ↦
        Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s)) ''
          Set.Icc (0 : ℝ) 1) =
      Real.sqrt (1 + t₀ ^ 2 + 2 * t₀ * Real.cos (Real.pi / p)) / (1 + t₀ ^ s) ^ (1 / s) := by
  have hp1 : 1 < p := by linarith
  have hc : |-Real.cos (Real.pi / p)| < 1 := by simpa using abs_cos_pi_div_lt_one hp1
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) / (1 + t ^ s) ^ (1 / s) ≤
        Real.sqrt (1 + t₀ ^ 2 + 2 * t₀ * Real.cos (Real.pi / p)) / (1 + t₀ ^ s) ^ (1 / s) := by
    intro t ht
    have hinv := radial_inv_le_of_profile_le hc hs_pos ht₀.1.le ht.1
      (rieszRadialProfile_min_of_root_large hp hs1 hs2 ht₀ hroot ht)
    rw [show 1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) =
        1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) by ring,
      show 1 + t₀ ^ 2 - 2 * t₀ * (-Real.cos (Real.pi / p)) =
        1 + t₀ ^ 2 + 2 * t₀ * Real.cos (Real.pi / p) by ring] at hinv
    exact hinv
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hub t ht)
  · exact le_csSup ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hub t ht⟩
      ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, rfl⟩

/-- **Dual interior-minimizer lower bound** (`2 < p`, `1 < s < (cos (π / (2 * p)) ^ 2)⁻¹`): there
exists a unique root `t₀ ∈ (0, 1)` of `rieszRadialAux (-cos (π / p)) s`, and at `t₀` the dual
radial ratio bounds `bestReverseRieszConst T p s` from below. -/
theorem existsUnique_root_and_le_bestReverseRieszConst_large {p s : ℝ}
    (hp : 2 < p) (hs1 : 1 < s) (hs2 : s < (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹) :
    ∃! t₀ : ℝ, t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      rieszRadialAux (-Real.cos (Real.pi / p)) s t₀ = 0 ∧
      Real.sqrt (1 + t₀ ^ 2 + 2 * t₀ * Real.cos (Real.pi / p)) /
        (1 + t₀ ^ s) ^ (1 / s) ≤ bestReverseRieszConst T p s := by
  obtain ⟨t₀, ⟨ht₀, hroot⟩, huniq⟩ := existsUnique_rieszRadialAux_eq_zero_large hp hs1 hs2
  refine ⟨t₀, ⟨ht₀, hroot, add_cos_ratio_le_bestReverseRieszConst (by linarith)
    (zero_lt_one.trans hs1) ⟨ht₀.1.le, ht₀.2.le⟩⟩, fun y ⟨hy, hy_root, _⟩ ↦ huniq y ⟨hy, hy_root⟩⟩

end LargeExponentBounds

end Papers.arxiv_2408_02453
