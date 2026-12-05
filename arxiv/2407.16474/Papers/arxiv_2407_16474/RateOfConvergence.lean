module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa,
"Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators",
arXiv:2407.16474 (v1), https://arxiv.org/abs/2407.16474.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Approximation.Korovkin
public import Papers.arxiv_2407_16474.Defs

import Papers.arxiv_2407_16474.Localization
import Papers.arxiv_2407_16474.Moments

/-!
# Rate of Convergence and Pointwise Approximation for Szász–Mirakjan–Durrmeyer Operators

Formalization of Section 3 ("Rate of convergence of the operators $S_{n,j}$") together with the
Section 1 boundary approximation at $x = 0$ from Abel, Acu, Heilmann, and Raşa,
*Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*
(`arXiv:2407.16474v1`).

## Main declarations

* Altomare–Campiti quantitative modulus bound on `[0, ∞)`:
  `Papers.arxiv_2407_16474.abs_apply_sub_le_modulusOfContinuityOn_Ici`.
* Bundled linear operator on exponential growth spaces `E_A`:
  `Papers.arxiv_2407_16474.szaszOpLinearMap`,
  `Papers.arxiv_2407_16474.szaszOpLinearMap_def`,
  `Papers.arxiv_2407_16474.szaszOpLinearMap_apply`.
* Quantitative rate of convergence in terms of the modulus of continuity:
  `Papers.arxiv_2407_16474.szaszOp_sub_le_modulusOfContinuityOn_of_pos`,
  `Papers.arxiv_2407_16474.szaszOp_rate_of_convergence`,
  `Papers.arxiv_2407_16474.szaszOp_rate_of_convergence_bcf`.
* Pointwise convergence for functions of exponential growth on `(0, ∞)`, at `0`, and on `[0, ∞)`:
  `Papers.arxiv_2407_16474.tendsto_szaszOp_of_continuousOn`,
  `Papers.arxiv_2407_16474.tendsto_szaszOp_zero_of_nonpos`,
  `Papers.arxiv_2407_16474.tendsto_szaszOp_zero`,
  `Papers.arxiv_2407_16474.tendsto_szaszOp_Ici`.

## Source correspondence

* `main.tex` (`arXiv:2407.16474v1`):
  - Section 3:
    `abs_apply_sub_le_modulusOfContinuityOn_Ici`.
  - Section 3 (`\label{theorem-rate of convergence}`, and
    its proof): `szaszOpLinearMap`, `szaszOp_sub_le_modulusOfContinuityOn_of_pos`,
    `szaszOp_rate_of_convergence` (generalized to `0 ≤ x`), `szaszOp_rate_of_convergence_bcf`.
  - Section 3 (Corollary 13 following `\label{theorem-rate of convergence}`):
    `tendsto_szaszOp_of_continuousOn`.
  - Section 1 (boundary approximation at `x = 0` for `j ≤ 0` and unified `[0, ∞)` convergence):
    `tendsto_szaszOp_zero_of_nonpos`, `tendsto_szaszOp_zero`, `tendsto_szaszOp_Ici`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open Asymptotics Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

/-! ### 1. Altomare–Campiti Quantitative Estimate on `[0, ∞)` -/

section AltomareCampiti

/-- Quantitative Altomare–Campiti estimate on `[0, ∞)`: let `M` be a real submodule of `ℝ → ℝ`
containing all bounded functions continuous on `[0, ∞)` together with `t ↦ (t - x) ^ 2`
(`0 ≤ x`). If `L : M →ₗ[ℝ] (ℝ → ℝ)` is positive at `x` for functions nonnegative on `[0, ∞)` and
preserves the constant `1` at `x`, then for every bounded function `f` continuous on `[0, ∞)` and
every `δ > 0`,
`|(L f)(x) - f(x)| ≤ (1 + (1 / δ) * √((L ((· - x)^2))(x))) * ω_{[0, ∞)}(f, δ)`. -/
theorem abs_apply_sub_le_modulusOfContinuityOn_Ici {M : Submodule ℝ (ℝ → ℝ)}
    (L : M →ₗ[ℝ] (ℝ → ℝ)) {x : ℝ} (hx : 0 ≤ x)
    (hpos : ∀ g : M, (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (g : ℝ → ℝ) t) → 0 ≤ L g x)
    (hcb : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → Bornology.IsBounded (g '' Set.Ici 0) → g ∈ M)
    (hsq_mem : (fun t : ℝ ↦ (t - x) ^ 2) ∈ M)
    (hone : L ⟨fun _ ↦ 1, hcb _ continuousOn_const
      (Bornology.isBounded_singleton.subset (Set.image_subset_iff.mpr fun _ _ ↦ rfl))⟩ x = 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_bdd : Bornology.IsBounded (f '' Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ) :
    |L ⟨f, hcb f hf_cont hf_bdd⟩ x - f x| ≤
      (1 + 1 / δ * Real.sqrt (L ⟨fun t ↦ (t - x) ^ 2, hsq_mem⟩ x)) *
        Metric.modulusOfContinuityOn f (Set.Ici 0) δ := by
  let e₀ : M := ⟨fun _ ↦ 1, hcb _ continuousOn_const
    (Bornology.isBounded_singleton.subset (Set.image_subset_iff.mpr fun _ _ ↦ rfl))⟩
  have he₀ : L e₀ x = 1 := hone
  let g₂ : M := ⟨fun t ↦ (t - x) ^ 2, hsq_mem⟩
  let fM : M := ⟨f, hcb f hf_cont hf_bdd⟩
  have hg₂_nn : 0 ≤ L g₂ x := hpos g₂ fun t _ ↦ sq_nonneg (t - x)
  let ω : ℝ := Metric.modulusOfContinuityOn f (Set.Ici 0) δ
  have hω_nn : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg f (Set.Ici 0) δ
  have hpt : ∀ t ∈ Set.Ici (0 : ℝ), |f t - f x| ≤ ω + (ω / δ) * |t - x| := fun t ht ↦ by
    have hb := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
      (convex_Ici (0 : ℝ)) hf_bdd ht hx hδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
    exact hb.trans_eq (by dsimp only [ω]; ring)
  have hquad : ∀ α : ℝ, 0 < α →
      |L fM x - f x| ≤ (1 + α / 2 + L g₂ x / (2 * α * δ ^ 2)) * ω := fun α hα ↦ by
    have hpt_α : ∀ t ∈ Set.Ici (0 : ℝ),
        |f t - f x| ≤ ω * (1 + α / 2) + (ω / (2 * α * δ ^ 2)) * (t - x) ^ 2 := fun t ht ↦ by
      have hsq : |t - x| ^ 2 = (t - x) ^ 2 := sq_abs (t - x)
      have h_amgm : |t - x| / δ ≤ α / 2 + (t - x) ^ 2 / (2 * α * δ ^ 2) := by
        have hdiff_nn : 0 ≤ (α * δ - |t - x|) ^ 2 / (2 * α * δ ^ 2) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : α / 2 + (t - x) ^ 2 / (2 * α * δ ^ 2) - |t - x| / δ =
            (α * δ - |t - x|) ^ 2 / (2 * α * δ ^ 2) := by
          rw [← hsq]
          field_simp [hα.ne', hδ.ne']
          ring
        linarith
      calc
        |f t - f x| ≤ ω + ω * (|t - x| / δ) := (hpt t ht).trans_eq (by ring)
        _ ≤ ω + ω * (α / 2 + (t - x) ^ 2 / (2 * α * δ ^ 2)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h_amgm hω_nn)
        _ = ω * (1 + α / 2) + (ω / (2 * α * δ ^ 2)) * (t - x) ^ 2 := by ring
    have hupper : L fM x - f x ≤ ω * (1 + α / 2) + (ω / (2 * α * δ ^ 2)) * L g₂ x := by
      have hnn := hpos
          ((ω * (1 + α / 2)) • e₀ + (ω / (2 * α * δ ^ 2)) • g₂ - (fM - f x • e₀))
          fun t ht ↦ by
        change 0 ≤ ω * (1 + α / 2) * 1 + (ω / (2 * α * δ ^ 2)) * (t - x) ^ 2 - (f t - f x * 1)
        linarith [(abs_le.mp (hpt_α t ht)).2]
      rw [map_sub, map_add, map_sub, map_smul, map_smul, map_smul] at hnn
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀] at hnn
      linarith
    have hlower : -(ω * (1 + α / 2) + (ω / (2 * α * δ ^ 2)) * L g₂ x) ≤ L fM x - f x := by
      have hnn := hpos
          ((ω * (1 + α / 2)) • e₀ + (ω / (2 * α * δ ^ 2)) • g₂ + (fM - f x • e₀))
          fun t ht ↦ by
        change 0 ≤ ω * (1 + α / 2) * 1 + (ω / (2 * α * δ ^ 2)) * (t - x) ^ 2 + (f t - f x * 1)
        linarith [(abs_le.mp (hpt_α t ht)).1]
      rw [map_add, map_add, map_sub, map_smul, map_smul, map_smul] at hnn
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀] at hnn
      linarith
    exact (abs_le.mpr ⟨hlower, hupper⟩).trans_eq (by ring)
  rcases eq_or_lt_of_le hg₂_nn with hg₂_zero | hg₂_pos
  · have h_zero : |L fM x - f x| ≤ ω := by
      rw [← hg₂_zero] at hquad
      by_cases hω_zero : ω = 0
      · have h1 := hquad 1 zero_lt_one
        rw [hω_zero, mul_zero] at h1
        exact h1.trans_eq hω_zero.symm
      · have hω_pos : 0 < ω := lt_of_le_of_ne hω_nn (Ne.symm hω_zero)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let α : ℝ := 2 * ε / ω
        have hα : 0 < α := by positivity
        have h1 := hquad α hα
        simp only [zero_div, add_zero] at h1
        have heq : (1 + α / 2) * ω = ω + ε := by
          dsimp only [α]
          field_simp [hω_pos.ne']
        linarith
    refine h_zero.trans_eq ?_
    rw [← hg₂_zero, Real.sqrt_zero, mul_zero, add_zero, one_mul]
  · let α : ℝ := Real.sqrt (L g₂ x) / δ
    have hα : 0 < α := div_pos (Real.sqrt_pos.mpr hg₂_pos) hδ
    have hsqrt_sq : Real.sqrt (L g₂ x) ^ 2 = L g₂ x := Real.sq_sqrt hg₂_nn
    have hsqrt_ne : Real.sqrt (L g₂ x) ≠ 0 := (Real.sqrt_pos.mpr hg₂_pos).ne'
    have hcoef : 1 + α / 2 + L g₂ x / (2 * α * δ ^ 2) = 1 + 1 / δ * Real.sqrt (L g₂ x) := by
      calc
        1 + α / 2 + L g₂ x / (2 * α * δ ^ 2)
          = 1 + (Real.sqrt (L g₂ x) / δ) / 2 +
              Real.sqrt (L g₂ x) ^ 2 / (2 * (Real.sqrt (L g₂ x) / δ) * δ ^ 2) := by
            rw [hsqrt_sq]
        _ = 1 + 1 / δ * Real.sqrt (L g₂ x) := by
            field_simp [hδ.ne', hsqrt_ne]
            ring
    calc
      |L fM x - f x| ≤ (1 + α / 2 + L g₂ x / (2 * α * δ ^ 2)) * ω := hquad α hα
      _ = (1 + 1 / δ * Real.sqrt (L g₂ x)) * ω := by rw [hcoef]

end AltomareCampiti

/-! ### 2. Quantitative Rate of Convergence for `szaszOp` -/

section RateOfConvergence

/-- The generalized Szász–Mirakjan–Durrmeyer operator `S_{n,j}` bundled as a real-linear map on
the exponential growth submodule `E_A` whenever `0 ≤ A < n`. -/
noncomputable def szaszOpLinearMap {n A : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ) :
    expGrowthSubmodule A hA →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := szaszOp n j f.1
  map_add' f g := funext (szaszOp_add hAn j f.2 g.2)
  map_smul' c f := funext (szaszOp_smul n j c f.1)

/-- Unfolding identity for `szaszOpLinearMap`. -/
lemma szaszOpLinearMap_def {n A : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    (f : expGrowthSubmodule A hA) :
    szaszOpLinearMap hA hAn j f = szaszOp n j f.1 :=
  rfl

/-- Pointwise evaluation of `szaszOpLinearMap`. -/
@[simp, grind =]
lemma szaszOpLinearMap_apply {n A : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    (f : expGrowthSubmodule A hA) (x : ℝ) :
    szaszOpLinearMap hA hAn j f x = szaszOp n j f.1 x :=
  rfl

private lemma memExpGrowthClass_of_isBounded_Ici {A : ℝ} (hA : 0 ≤ A) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_bdd : Bornology.IsBounded (g '' Set.Ici 0)) :
    MemExpGrowthClass A g := by
  obtain ⟨C, hC⟩ := hg_bdd.subset_closedBall 0
  refine MemExpGrowthClass.bounded_continuousOn hA hg_cont ⟨C, fun t ht ↦ ?_⟩
  have hd : dist (g t) 0 ≤ C := Metric.mem_closedBall.mp (hC (Set.mem_image_of_mem g ht))
  simpa only [Real.dist_eq, sub_zero] using hd

/-- Quantitative modulus-of-continuity bound for `S_{n,j}` at arbitrary scale `δ > 0`: for every
`j : ℤ`, `0 ≤ x`, `n ≥ 1`, and bounded function `f` continuous on `[0, ∞)`,
`|(S_{n,j} f)(x) - f(x)| ≤ (1 + (1 / δ) * √(2x / n + (j - 1)(j - 2) / n^2)) * ω_{[0, ∞)}(f, δ)`. -/
theorem szaszOp_sub_le_modulusOfContinuityOn_of_pos (j : ℤ) {x : ℝ} (hx : 0 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_bdd : Bornology.IsBounded (f '' Set.Ici 0)) {δ : ℝ} (hδ : 0 < δ) :
    |szaszOp n j f x - f x| ≤
      (1 + 1 / δ * Real.sqrt (2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2)) *
        Metric.modulusOfContinuityOn f (Set.Ici 0) δ := by
  have hA0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hApos : (0 : ℝ) < 1 / 2 := by norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hAn : (1 / 2 : ℝ) < n := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hid_mem : MemExpGrowthClass (1 / 2) (fun t : ℝ ↦ t) := by
    simpa only [pow_one] using MemExpGrowthClass.pow hApos 1
  have hsq_mem : (fun t : ℝ ↦ (t - x) ^ 2) ∈ expGrowthSubmodule (1 / 2) hA0 := by
    rw [mem_expGrowthSubmodule_iff]
    have hcomb := ((MemExpGrowthClass.pow hApos 2).sub (hid_mem.smul (2 * x))).add
      (MemExpGrowthClass.const hA0 (x ^ 2))
    refine hcomb.congr fun t _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcb : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → Bornology.IsBounded (g '' Set.Ici 0) →
      g ∈ expGrowthSubmodule (1 / 2) hA0 := fun g hg_c hg_b ↦ by
    rw [mem_expGrowthSubmodule_iff]
    exact memExpGrowthClass_of_isBounded_Ici hA0 hg_c hg_b
  have hac := abs_apply_sub_le_modulusOfContinuityOn_Ici
    (szaszOpLinearMap hA0 hAn j) hx
    (fun g hg ↦ szaszOp_nonneg hn_pos.le j hg hx)
    hcb hsq_mem (szaszOp_one hn_pos j x) hf_cont hf_bdd hδ
  simp only [szaszOpLinearMap_apply] at hac
  have hmom := (szaszOp_centralMoment_two_bounds j hx hn).2
  have hsqrt : Real.sqrt (szaszOp n j (fun t ↦ (t - x) ^ 2) x) ≤
      Real.sqrt (2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt hmom
  have hω_nn : 0 ≤ Metric.modulusOfContinuityOn f (Set.Ici 0) δ :=
    Metric.modulusOfContinuityOn_nonneg f (Set.Ici 0) δ
  exact hac.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt (by positivity))) hω_nn)

/-- Quantitative rate of convergence of `S_{n,j}` in terms of the modulus of continuity on
`[0, ∞)` (generalized to `0 ≤ x`): for every `j : ℤ`, `0 ≤ x`, `n ≥ 1`, and bounded function `f`
continuous on `[0, ∞)`,
`|(S_{n,j} f)(x) - f(x)| ≤ (1 + √(2x + (j - 1)(j - 2) / n)) * ω_{[0, ∞)}(f, 1 / √n)`. -/
theorem szaszOp_rate_of_convergence (j : ℤ) {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_bdd : Bornology.IsBounded (f '' Set.Ici 0)) :
    |szaszOp n j f x - f x| ≤
      (1 + Real.sqrt (2 * x + ((j : ℝ) - 1) * ((j : ℝ) - 2) / n)) *
        Metric.modulusOfContinuityOn f (Set.Ici 0) (1 / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ : 0 < 1 / Real.sqrt n := div_pos zero_lt_one hsqrt_pos
  have hbase := szaszOp_sub_le_modulusOfContinuityOn_of_pos j hx hn hf_cont hf_bdd hδ
  refine hbase.trans_eq ?_
  congr 2
  rw [one_div_one_div, ← Real.sqrt_mul hn_pos.le]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne]

/-- Quantitative rate of convergence of `S_{n,j}` formulated directly on the Banach space
`Set.Ici (0 : ℝ) →ᵇ ℝ` (`C_b[0, +∞)`): for every `j : ℤ`, `x > 0`, `n ≥ 1`, and
`f : Set.Ici (0 : ℝ) →ᵇ ℝ`,
`|(S_{n,j} f)(x) - f(x)| ≤ (1 + √(2x + (j - 1)(j - 2) / n)) * ω(f, 1 / √n)`. -/
theorem szaszOp_rate_of_convergence_bcf (j : ℤ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (f : Set.Ici (0 : ℝ) →ᵇ ℝ) :
    |szaszOp n j (Set.IciExtend f) x - f ⟨x, hx.le⟩| ≤
      (1 + Real.sqrt (2 * x + ((j : ℝ) - 1) * ((j : ℝ) - 2) / n)) *
        Metric.modulusOfContinuity f (1 / Real.sqrt n) := by
  have hproj : Continuous (Set.projIci (0 : ℝ)) :=
    Continuous.subtype_mk (continuous_const.max continuous_id) _
  have hf_cont : ContinuousOn (Set.IciExtend f) (Set.Ici 0) :=
    (f.continuous.comp hproj).continuousOn
  have hf_bdd : Bornology.IsBounded (Set.IciExtend f '' Set.Ici 0) :=
    f.isBounded_range.subset (Set.range_IciExtend f ▸ Set.image_subset_range _ _)
  have hrate := szaszOp_rate_of_convergence j hx.le hn hf_cont hf_bdd
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := hx.le
  rw [Set.IciExtend_of_mem f hx_mem] at hrate
  have hmod : Metric.modulusOfContinuityOn (Set.IciExtend f) (Set.Ici 0) (1 / Real.sqrt n) =
      Metric.modulusOfContinuity f (1 / Real.sqrt n) := by
    rw [← Metric.modulusOfContinuity_comp_subtype (Set.Ici (0 : ℝ))]
    congr 1
    ext y
    exact Set.IciExtend_coe f y
  rwa [hmod] at hrate

end RateOfConvergence

/-! ### 3. Pointwise Convergence on `(0, ∞)` and Boundary Convergence at `0` -/

section PointwiseConvergence

private lemma tendsto_zero_of_isBigO_exp_neg {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : u =O[atTop] fun n : ℕ ↦ Real.exp (-c * n)) :
    Tendsto u atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot := by
      have hmul := tendsto_natCast_atTop_atTop.const_mul_atTop hc
      exact (Filter.tendsto_neg_atTop_atBot.comp hmul).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        ring
    exact Real.tendsto_exp_atBot.comp hlin
  exact hu.trans_tendsto hexp

private lemma uniformContinuous_clamp_Icc {R : ℝ} :
    UniformContinuous (fun t : ℝ ↦ max 0 (min R t)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun u v huv ↦ ?_⟩
  have hmin : dist (min R u) (min R v) ≤ dist u v := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total R u with hu | hu <;> rcases le_total R v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_right hv]
  have hmax : dist (max 0 (min R u)) (max 0 (min R v)) ≤ dist (min R u) (min R v) := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total (0 : ℝ) (min R u) with hu | hu <;>
      rcases le_total (0 : ℝ) (min R v) with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
  exact (hmax.trans hmin).trans_lt huv

/-- Pointwise approximation on `(0, ∞)` for continuous functions of exponential growth: for every
`j : ℤ`, `x > 0`, and `f ∈ E` continuous on `[0, ∞)`, `(S_{n,j} f)(x) → f(x)` as `n → ∞`. -/
theorem tendsto_szaszOp_of_continuousOn (j : ℤ) {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) (hcont : ContinuousOn f (Set.Ici 0)) :
    Tendsto (fun n : ℕ ↦ szaszOp n j f x) atTop (𝓝 (f x)) := by
  let R : ℝ := x + 1
  have h0R : 0 ≤ R := by linarith
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min R t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 R :=
    fun t ↦ ⟨le_max_left _ _, max_le h0R (min_le_left _ _)⟩
  let g : ℝ → ℝ := fun t ↦ f (clamp t)
  have hcont_Icc : ContinuousOn f (Set.Icc 0 R) := hcont.mono fun _ hu ↦ hu.1
  have huc_f : UniformContinuousOn f (Set.Icc 0 R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont_Icc
  have huc_g : UniformContinuousOn g (Set.Ici 0) :=
    huc_f.comp uniformContinuous_clamp_Icc.uniformContinuousOn fun t _ ↦ hclamp_mem t
  have hg_cont : ContinuousOn g (Set.Ici 0) := huc_g.continuousOn
  have hg_bdd : Bornology.IsBounded (g '' Set.Ici 0) :=
    (isCompact_Icc.image_of_continuousOn hcont_Icc).isBounded.subset <| by
      rintro _ ⟨t, _, rfl⟩
      exact Set.mem_image_of_mem f (hclamp_mem t)
  have hgx : g x = f x := by
    dsimp only [g, clamp, R]
    rw [min_eq_right (by linarith), max_eq_right hx.le]
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝[>] 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
      have hrpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
      exact hrpow.congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
    have hnhds : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hsqrt_top).congr fun n ↦ (one_div _).symm
    exact tendsto_nhdsWithin_iff.mpr ⟨hnhds, eventually_atTop.mpr ⟨1, fun n hn ↦
      Set.mem_Ioi.mpr (div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))⟩⟩
  have hmod_zero :
      Tendsto (fun n : ℕ ↦ Metric.modulusOfContinuityOn g (Set.Ici 0) (1 / Real.sqrt n))
        atTop (𝓝 0) :=
    ((Metric.uniformContinuousOn_iff_tendsto_modulusOfContinuityOn hg_bdd).mp huc_g).comp hinv_sqrt
  have hpref :
      Tendsto (fun n : ℕ ↦ 1 + Real.sqrt (2 * x + ((j : ℝ) - 1) * ((j : ℝ) - 2) / n))
        atTop (𝓝 (1 + Real.sqrt (2 * x))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrad : Tendsto (fun n : ℕ ↦ 2 * x + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ))
        atTop (𝓝 (2 * x)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    exact tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp hrad)
  have hprod_zero :
      Tendsto (fun n : ℕ ↦
        (1 + Real.sqrt (2 * x + ((j : ℝ) - 1) * ((j : ℝ) - 2) / n)) *
          Metric.modulusOfContinuityOn g (Set.Ici 0) (1 / Real.sqrt n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpref.mul hmod_zero
  have hg_tendsto : Tendsto (fun n : ℕ ↦ szaszOp n j g x) atTop (𝓝 (f x)) := by
    rw [← hgx, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hprod_zero
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact szaszOp_rate_of_convergence j hx.le hn hg_cont hg_bdd
  obtain ⟨A, hA, hfA⟩ := hf
  have hgA : MemExpGrowthClass A g := memExpGrowthClass_of_isBounded_Ici hA hg_cont hg_bdd
  have hsubA : MemExpGrowthClass A (f - g) := hfA.sub hgA
  have hvan : ∀ t ∈ Set.Ioo (x - 1) (x + 1) ∩ Set.Ici 0, (f - g) t = 0 := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.2
    have htR : t ≤ R := ht.1.2.le
    dsimp only [Pi.sub_apply, g, clamp]
    rw [min_eq_right htR, max_eq_right ht0, sub_self]
  obtain ⟨c, hc, hloc⟩ :=
    szaszOp_localization_isBigO_exp hsubA.memExpGrowthUnion j hx.le zero_lt_one hvan
  have hrem_zero : Tendsto (fun n : ℕ ↦ szaszOp n j (f - g) x) atTop (𝓝 0) :=
    tendsto_zero_of_isBigO_exp_neg hc hloc
  have hsum : Tendsto (fun n : ℕ ↦ szaszOp n j g x + szaszOp n j (f - g) x) atTop (𝓝 (f x)) := by
    simpa only [add_zero] using hg_tendsto.add hrem_zero
  refine hsum.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A] with n hAn
  have hadd := szaszOp_add hAn j hgA hsubA x
  rw [add_sub_cancel] at hadd
  exact hadd.symm

/-- Boundary approximation at `x = 0` for nonpositive index `j ≤ 0`: if `f ∈ E` is right-continuous
at `0`, then `(S_{n,j} f)(0) → f(0)` as `n → ∞`. -/
theorem tendsto_szaszOp_zero_of_nonpos {j : ℤ} (hj : j ≤ 0) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0) :
    Tendsto (fun n : ℕ ↦ szaszOp n j f 0) atTop (𝓝 (f 0)) := by
  obtain ⟨A, hA, hfA⟩ := hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont0 (ε / 2) (half_pos hε)
  let fTilde : ℝ → ℝ := (Set.Ici δ).indicator fun t ↦ |f t - f 0|
  have hf0A : MemExpGrowthClass A (fun _ ↦ f 0) := MemExpGrowthClass.const hA (f 0)
  have hdiffA : MemExpGrowthClass A (fun t ↦ f t - f 0) := hfA.sub hf0A
  have habsA : MemExpGrowthClass A (fun t ↦ |f t - f 0|) := hdiffA.abs
  have htildeA : MemExpGrowthClass A fTilde := habsA.indicator_Ici δ
  have hvan : ∀ t ∈ Set.Ioo (0 - δ) (0 + δ) ∩ Set.Ici 0, fTilde t = 0 := fun t ht ↦ by
    have hnot : t ∉ Set.Ici δ := by
      rw [Set.mem_Ici, not_le]
      linarith [ht.1.2]
    exact Set.indicator_of_notMem hnot _
  obtain ⟨c, hc, hloc⟩ :=
    szaszOp_localization_isBigO_exp htildeA.memExpGrowthUnion j le_rfl hδ_pos hvan
  have htilde_zero : Tendsto (fun n : ℕ ↦ szaszOp n j fTilde 0) atTop (𝓝 0) :=
    tendsto_zero_of_isBigO_exp_neg hc hloc
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htilde_zero) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt A
  refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := ((le_max_left N₀ N₁).trans (le_max_left _ 1)).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_right N₀ N₁).trans (le_max_left _ 1)).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hAn : A < (n : ℝ) := hN₁.trans_le (by exact_mod_cast hnN₁)
  have hsub_eq : szaszOp n j f 0 - f 0 =
      (n : ℝ) * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * (f t - f 0) := by
    calc
      szaszOp n j f 0 - f 0 = szaszOp n j f 0 - szaszOp n j (fun _ ↦ f 0) 0 := by
          rw [szaszOp_const hn_pos j (f 0) 0]
      _ = szaszOp n j (fun t ↦ f t - f 0) 0 := (szaszOp_sub hAn j hfA hf0A 0).symm
      _ = (n : ℝ) * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * (f t - f 0) :=
          szaszOp_zero_of_nonpos (n : ℝ) hj _
  have hint_le : |szaszOp n j f 0 - f 0| ≤ szaszOp n j (fun t ↦ |f t - f 0|) 0 := by
    rw [hsub_eq, abs_mul, abs_of_pos hn_pos, szaszOp_zero_of_nonpos (n : ℝ) hj]
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    calc
      |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * (f t - f 0)| =
          ‖∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * (f t - f 0)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖szaszBasis n (-j) t * (f t - f 0)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * |f t - f 0| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have hsb := szaszBasis_nonneg hn_pos.le (-j) (Set.Ioi_subset_Ici_self ht)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb]
  have hdom : ∀ t ∈ Set.Ici (0 : ℝ), |f t - f 0| ≤ ε / 2 + fTilde t := fun t ht ↦ by
    by_cases htδ : t < δ
    · have hnot : t ∉ Set.Ici δ := not_le.mpr htδ
      have hdist : dist t 0 < δ := by
        have ht0 : 0 ≤ t := ht
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      have hlt := hδ ht hdist
      rw [Real.dist_eq] at hlt
      dsimp only [fTilde]
      rw [Set.indicator_of_notMem hnot, add_zero]
      exact hlt.le
    · have hmem : t ∈ Set.Ici δ := not_lt.mp htδ
      dsimp only [fTilde]
      rw [Set.indicator_of_mem hmem]
      linarith
  have hop_le : szaszOp n j (fun t ↦ |f t - f 0|) 0 ≤ ε / 2 + szaszOp n j fTilde 0 := by
    have hconst_eps : MemExpGrowthClass A (fun _ ↦ ε / 2) := MemExpGrowthClass.const hA (ε / 2)
    have hmono := szaszOp_mono hAn j habsA (hconst_eps.add htildeA) hdom le_rfl
    rwa [szaszOp_add hAn j hconst_eps htildeA 0, szaszOp_const hn_pos j (ε / 2) 0] at hmono
  have htilde_lt : szaszOp n j fTilde 0 < ε / 2 := by
    have hd := hN₀ n hnN₀
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  rw [Real.dist_eq]
  linarith

/-- Unified boundary approximation at `x = 0` for every integer parameter `j : ℤ`: if `f ∈ E` is
right-continuous at `0`, then `(S_{n,j} f)(0) → f(0)` as `n → ∞`. -/
theorem tendsto_szaszOp_zero (j : ℤ) {f : ℝ → ℝ} (hf : MemExpGrowthUnion f)
    (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0) :
    Tendsto (fun n : ℕ ↦ szaszOp n j f 0) atTop (𝓝 (f 0)) := by
  by_cases hj : 1 ≤ j
  · simpa only [szaszOp_zero_of_one_le _ hj f] using tendsto_const_nhds
  · exact tendsto_szaszOp_zero_of_nonpos (by omega) hf hcont0

/-- Unified pointwise approximation across the entire half-axis `[0, ∞)`: for every `j : ℤ`,
`0 ≤ x`, and `f ∈ E` continuous on `[0, ∞)`, `(S_{n,j} f)(x) → f(x)` as `n → ∞`. -/
theorem tendsto_szaszOp_Ici (j : ℤ) {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) (hcont : ContinuousOn f (Set.Ici 0)) :
    Tendsto (fun n : ℕ ↦ szaszOp n j f x) atTop (𝓝 (f x)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact tendsto_szaszOp_zero j hf (hcont 0 Set.self_mem_Ici)
  · exact tendsto_szaszOp_of_continuousOn j hx_pos hf hcont

end PointwiseConvergence

end Papers.arxiv_2407_16474
