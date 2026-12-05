module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Market
public import Papers.arxiv_2402_09994.GaleDemand
public import Papers.arxiv_2402_09994.GaleDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Equilibrium Gaps, Gale Non-Monotonicity, and Tightness Benchmarks (`arxiv-2402.09994`)

Section 4 and Appendix E counterexamples and tightness constructions for `arXiv:2402.09994` (`v3`),
proved under standard Lean axioms: non-monotonicity of Gale demand utility (`eg:mono`),
$\Omega(n)$ utility gap between different competitive equilibria (`eg:2`), tightness of
2-demand-approximate CE (`exA6_*`), and $n$ vs $O(1)$ unique-CE versus MNW gap (`exA7_*`).

## Main declarations

- **Gale utility non-monotonicity (`eg:mono`)**: `nonMonoGaleUtility`,
  `isUtilityFun_nonMonoGaleUtility`, `nonMonoGaleUtility_eq_of_mem_galeDemandSet_low`,
  `nonMonoGaleUtility_eq_of_mem_galeDemandSet_high`, `nonMonoGaleBenchmark`,
  `nonMonoGaleBenchmark_forall_lt`, `galeDualTerm_anti`,
  `nonMonoGale_not_singleton_and_dualTerm_decreases`.
- **Equilibrium utility multiplicity (`eg:2`)**: `exA5Market`,
  `exA5_isCompetitiveEquilibrium_one`, `exA5_isMaxNashWelfare_one`,
  `exA5_isCompetitiveEquilibrium_two`, `exA5_equilibrium_utility_gap`.
- **Tight 2-approximate CE (Section 4)**: `exA6MarketWithBeta`, `exA6Market`,
  `exA6_tight_demand_approx_ce`, `exA6_approx_ratio_tendsto_two`,
  `exA6_source_beta_counterexample`.
- **Unique CE vs MNW gap (Example E.4)**: `exA7Market`, `exA7_isCompetitiveEquilibrium`,
  `exA7_ce_unique`, `exA7_exists_isMaxNashWelfare`, `exA7_mnw_utility_eq_one`,
  `exA7_mnw_utility_bounds`, `exA7_mnw_utility_tendsto_one`,
  `exA7_no_constant_ce_approx_of_mnw`.

## Source correspondence

- `setting.tex`, Section 2.1 (line 58) and Section 4: tight 2-demand-approximate CE example
  (lines 316--343: `exA6_*`) and Example `\label{eg:2}` (lines 347--363: `exA5_*`).
- `examples.tex`, Appendix E:
  Example E.3 `\label{eg:mono}` (lines 66--80: `nonMonoGale*`) and Example E.4
  `\label{example::E4}` (lines 92--121: `exA7_*`).

## Formalization notes

- `setting.tex` (`arXiv:2402.09994v3`, line 58): states that increasing prices `p` in `eg:mono`
  may increase the Gale utility value `max_y (b * log (u y) - ⟨p, y⟩)` (`galeDualTerm u p b`).
  In fact, `galeDualTerm` is antitone in `p` (`galeDualTerm_anti`) and strictly decreases from
  `nonMonoGalePriceLow` to `nonMonoGalePriceHigh`
  (`nonMonoGale_not_singleton_and_dualTerm_decreases`); it is the utility `u(y)` at Gale demand
  bundles that increases (`nonMonoGaleBenchmark_forall_lt`).
- `examples.tex` (`arXiv:2402.09994v3`, lines 73, 77): asserts singleton Gale
  demand sets `GD(q, 1) = {(2/0.9, 0.01)}` and `GD(q', 1) = {(0.01, 2/0.85)}`. Both sets contain
  additional optimal bundles, e.g. `(1009/450, 0)` and `(0, 4017/1700)`
  (`nonMonoGale_not_singleton_and_dualTerm_decreases`), while `nonMonoGaleUtility` is constant on
  each demand set (`nonMonoGaleUtility_eq_of_mem_galeDemandSet_low`,
  `nonMonoGaleUtility_eq_of_mem_galeDemandSet_high`).
- `setting.tex` (`arXiv:2402.09994v3`, line 331): `β_src = (1 - 1 / α) / (1 - 2 / α)` fails MNW
  optimality at `(1 - 1 / α, 1 / α)` (`exA6_source_beta_counterexample`); `β = 1 / (1 - 1 / α)`
  repairs MNW optimality and achieves `2 - 1 / (α - 1) → 2` (`exA6_tight_demand_approx_ce`).
-/

@[expose] public section

open Filter
open scoped Topology
namespace Papers.arxiv_2402_09994

private lemma concaveOn_min_affine {M : Type*} (a₁ a₂ : (M → ℝ) → ℝ) (c₁ c₂ : ℝ)
    (ha₁ : ∀ x y : M → ℝ, ∀ a b : ℝ, a₁ (a • x + b • y) = a * a₁ x + b * a₁ y)
    (ha₂ : ∀ x y : M → ℝ, ∀ a b : ℝ, a₂ (a • x + b • y) = a * a₂ x + b * a₂ y) :
    ConcaveOn ℝ (nonnegOrthant M) (fun x ↦ min (a₁ x + c₁) (a₂ x + c₂)) := by
  refine ⟨convex_nonnegOrthant M, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, ha₁, ha₂]
  have hc (c : ℝ) : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have h1 := min_le_left (a₁ x + c₁) (a₂ x + c₂); have h2 := min_le_left (a₁ y + c₁) (a₂ y + c₂)
  have h3 := min_le_right (a₁ x + c₁) (a₂ x + c₂); have h4 := min_le_right (a₁ y + c₁) (a₂ y + c₂)
  exact le_min (by nlinarith [hc c₁]) (by nlinarith [hc c₂])
private lemma isUtilityFun_min_const_add_mul {M : Type*} [Fintype M] (j l : M) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) : IsUtilityFun (fun x : M → ℝ ↦ min (x j) c + ε * x l) where
  map_zero := by simp [min_eq_left hc.le]
  concaveOn := (concaveOn_min_affine (fun x ↦ x j + ε * x l) (fun x ↦ ε * x l) 0 c
    (fun _ _ _ _ ↦ by simp [smul_eq_mul]; ring) (fun _ _ _ _ ↦ by simp [smul_eq_mul]; ring)).congr
    fun x _ ↦ by
      simp only [add_zero]; rcases le_total (x j) c with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  continuousOn :=
    (((continuous_apply j).min continuous_const).add
      (continuous_const.mul (continuous_apply l))).continuousOn
  monotoneOn := fun x _ _ _ hxy ↦ by
    nlinarith [le_min ((min_le_left (x j) c).trans (hxy j)) (min_le_right (x j) c), hxy l]
  exists_pos := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp only [mul_one]; positivity⟩
private lemma single_mem_nonnegOrthant {M : Type*} [DecidableEq M] (j : M) {c : ℝ} (hc : 0 ≤ c) :
    Pi.single j c ∈ nonnegOrthant M := fun m ↦ by by_cases hm : m = j <;> simp [hc, hm]
private lemma mem_galeDemandSet_of_supergrad {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [IsUtilityFun u] {q x g : M → ℝ} {b : ℝ} (hb : 0 < b) (hq : ∀ j, 0 < q j)
    (hx : x ∈ nonnegOrthant M) (hu : 0 < u x)
    (hg : ∀ y ∈ nonnegOrthant M, u y ≤ u x + g ⬝ᵥ (y - x)) (hgq : ∀ j, g j = q j * (u x / b)) :
    x ∈ galeDemandSet u q b :=
  (mem_galeDemandSet_iff_exists_orthantSupergrad hb
    (pos_prices_mem_galePriceDomain (fun j ↦ (hq j).le) hq) hx).mpr
    ⟨hu, g, ⟨hx, hg⟩, fun j ↦ (hgq j).le, fun j _ ↦ hgq j⟩
private lemma supergrad_of_mem_galeDemandSet {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [IsUtilityFun u] {q x : M → ℝ} (hq : q ∈ galePriceDomain u) (hx : x ∈ nonnegOrthant M)
    (hmem : x ∈ galeDemandSet u q 1) : ∃ g : M → ℝ,
      (∀ y ∈ nonnegOrthant M, u y ≤ u x + g ⬝ᵥ (y - x)) ∧ ∀ j, 0 < x j → g j = q j * u x := by
  rcases (mem_galeDemandSet_iff_exists_orthantSupergrad zero_lt_one hq hx).mp hmem with
    ⟨_, g, ⟨_, hg⟩, _, hg_eq⟩; exact ⟨g, hg, fun j hj ↦ by simpa using hg_eq j hj⟩
private lemma log_le_of_le {u x a : ℝ} (hu : 0 < u) (hux : u ≤ x) (ha : 0 < a) :
    Real.log u ≤ Real.log a + (x - a) / a := by
  have hx := hu.trans_le hux; have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  linarith [Real.log_le_log hu hux, show x / a - 1 = (x - a) / a by field_simp [ha.ne']]
private lemma eq_zero_of_sum_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i ≤ 0) {i : ι} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((Finset.single_le_sum hf hi).trans hs) (hf i hi)

/-! ### Non-monotonicity of Gale demand utility -/
/-- Piecewise-linear concave utility on two goods exhibiting non-monotone Gale utility. -/
noncomputable def nonMonoGaleUtility (x : Fin 2 → ℝ) : ℝ :=
  min (x 0 + x 1) (2 + (1 / 10) * x 0 + (2 / 10) * x 1)
/-- `nonMonoGaleUtility` is a valid concave monotone utility function. -/
theorem isUtilityFun_nonMonoGaleUtility : IsUtilityFun nonMonoGaleUtility where
  map_zero := by norm_num [nonMonoGaleUtility]
  concaveOn := (concaveOn_min_affine (fun x ↦ x 0 + x 1) (fun x ↦ (1 / 10) * x 0 + (2 / 10) * x 1)
    0 2 (fun _ _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ _ ↦ by simp [smul_eq_mul]; ring)).congr fun _ _ ↦ by
      simp only [nonMonoGaleUtility, add_zero]; congr 1; ring
  continuousOn :=
    (((continuous_apply 0).add (continuous_apply 1)).min
      ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
        (continuous_const.mul (continuous_apply 1)))).continuousOn
  monotoneOn := fun _ _ _ _ hxy ↦ le_min ((min_le_left _ _).trans (by linarith [hxy 0, hxy 1]))
    ((min_le_right _ _).trans (by linarith [hxy 0, hxy 1]))
  exists_pos := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by norm_num [nonMonoGaleUtility]⟩
local instance instUtilA3 : IsUtilityFun nonMonoGaleUtility := isUtilityFun_nonMonoGaleUtility
/-- Baseline Gale price vector on two goods. -/
noncomputable def nonMonoGalePriceLow (j : Fin 2) : ℝ :=
  if j = 0 then (1 / 10) / (2 / (9 / 10) + (2 / 10) * (1 / 100))
  else (2 / 10) / (2 / (9 / 10) + (2 / 10) * (1 / 100))
/-- Coordinatewise strictly higher Gale price vector on two goods. -/
noncomputable def nonMonoGalePriceHigh : Fin 2 → ℝ := fun _ ↦ 1 / (1 / 100 + 2 / (85 / 100))
/-- Optimal Gale demand bundle at `nonMonoGalePriceLow` for unit budget. -/
noncomputable def nonMonoGaleBundleLow (j : Fin 2) : ℝ := if j = 0 then 2 / (9 / 10) else 1 / 100
/-- Optimal Gale demand bundle at `nonMonoGalePriceHigh` for unit budget. -/
noncomputable def nonMonoGaleBundleHigh : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then 1 / 100 else 2 / (85 / 100)
private lemma nonMonoH : nonMonoGaleUtility nonMonoGaleBundleHigh = 1 / 100 + 2 / (85 / 100) := by
  norm_num [nonMonoGaleUtility, nonMonoGaleBundleHigh]
/-- Strictly higher Gale prices can strictly increase utility at the Gale demand bundle. -/
theorem nonMonoGaleBenchmark :
    (∀ j, nonMonoGalePriceLow j < nonMonoGalePriceHigh j) ∧
      nonMonoGaleBundleLow ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceLow 1 ∧
      nonMonoGaleBundleHigh ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceHigh 1 ∧
      nonMonoGaleUtility nonMonoGaleBundleLow < nonMonoGaleUtility nonMonoGaleBundleHigh := by
  have huL : nonMonoGaleUtility nonMonoGaleBundleLow = 2 / (9 / 10) + (2 / 10) * (1 / 100) := by
    norm_num [nonMonoGaleUtility, nonMonoGaleBundleLow]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [nonMonoGalePriceLow, nonMonoGalePriceHigh],
    mem_galeDemandSet_of_supergrad (g := fun j ↦ if j = 0 then 1 / 10 else 2 / 10) zero_lt_one
      (fun j ↦ by fin_cases j <;> norm_num [nonMonoGalePriceLow])
      (fun j ↦ by fin_cases j <;> norm_num [nonMonoGaleBundleLow]) (by rw [huL]; norm_num)
      (fun y _ ↦ ?_) (fun j ↦ by rw [huL]; fin_cases j <;> norm_num [nonMonoGalePriceLow]),
    mem_galeDemandSet_of_supergrad (g := fun _ ↦ 1) zero_lt_one
      (fun _ ↦ by norm_num [nonMonoGalePriceHigh])
      (fun j ↦ by fin_cases j <;> norm_num [nonMonoGaleBundleHigh]) (by rw [nonMonoH]; norm_num)
      (fun y _ ↦ ?_) (fun j ↦ by rw [nonMonoH]; fin_cases j <;> norm_num [nonMonoGalePriceHigh]),
    by rw [huL, nonMonoH]; norm_num⟩
  · have hy2 : nonMonoGaleUtility y ≤ 2 + (1 / 10) * y 0 + (2 / 10) * y 1 := min_le_right _ _
    rw [huL]; simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
      nonMonoGaleBundleLow]; norm_num at hy2 ⊢; linarith
  · have hy1 : nonMonoGaleUtility y ≤ y 0 + y 1 := min_le_left _ _; rw [nonMonoH]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, nonMonoGaleBundleHigh]
    norm_num at hy1 ⊢; linarith

/-- Every bundle in `galeDemandSet nonMonoGaleUtility nonMonoGalePriceLow 1` attains the exact
utility `2 / (9 / 10) + (2 / 10) * (1 / 100)`. -/
theorem nonMonoGaleUtility_eq_of_mem_galeDemandSet_low {y : Fin 2 → ℝ}
    (hy : y ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceLow 1) :
    nonMonoGaleUtility y = 2 / (9 / 10) + (2 / 10) * (1 / 100) := by
  set U_L : ℝ := 2 / (9 / 10) + (2 / 10) * (1 / 100)
  have hUL_pos : 0 < U_L := by dsimp [U_L]; norm_num
  have hUL_bundle : nonMonoGaleUtility nonMonoGaleBundleLow = U_L := by
    dsimp [U_L]; norm_num [nonMonoGaleUtility, nonMonoGaleBundleLow]
  have hyL_nn : nonMonoGaleBundleLow ∈ nonnegOrthant (Fin 2) := fun j ↦ by
    fin_cases j <;> norm_num [nonMonoGaleBundleLow]
  have hyL_pos : 0 < nonMonoGaleUtility nonMonoGaleBundleLow := hUL_bundle ▸ hUL_pos
  have hobj_ge : galeObj nonMonoGaleUtility nonMonoGalePriceLow 1 nonMonoGaleBundleLow ≤
      galeObj nonMonoGaleUtility nonMonoGalePriceLow 1 y :=
    (mem_galeDemandSet_iff.mp hy).2.2 nonMonoGaleBundleLow hyL_nn hyL_pos
  have hqL_dot (z : Fin 2 → ℝ) :
      U_L * (nonMonoGalePriceLow ⬝ᵥ z) = (1 / 10) * z 0 + (2 / 10) * z 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, nonMonoGalePriceLow]
    dsimp [U_L]; field_simp [show (2 : ℝ) / (9 / 10) + (2 / 10) * (1 / 100) ≠ 0 by norm_num]
  have hdot_y : (nonMonoGaleUtility y - 2) / U_L ≤ nonMonoGalePriceLow ⬝ᵥ y := by
    rw [div_le_iff₀' hUL_pos, hqL_dot y]
    have hy2 : nonMonoGaleUtility y ≤ 2 + (1 / 10) * y 0 + (2 / 10) * y 1 := min_le_right _ _
    linarith
  have hobj_yL : galeObj nonMonoGaleUtility nonMonoGalePriceLow 1 nonMonoGaleBundleLow =
      Real.log U_L - (U_L - 2) / U_L := by
    rw [galeObj_def, one_mul, hUL_bundle]
    have hdotL : nonMonoGalePriceLow ⬝ᵥ nonMonoGaleBundleLow = (U_L - 2) / U_L := by
      refine (eq_div_iff hUL_pos.ne').mpr ?_
      rw [mul_comm, hqL_dot]
      dsimp [U_L]; norm_num [nonMonoGaleBundleLow]
    rw [hdotL]
  have hy_pos : 0 < nonMonoGaleUtility y := (mem_galeDemandSet_iff.mp hy).2.1
  by_contra hne
  have hdiv_ne : nonMonoGaleUtility y / U_L ≠ 1 :=
    fun h ↦ hne ((div_eq_one_iff_eq hUL_pos.ne').mp h)
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hy_pos hUL_pos) hdiv_ne
  rw [Real.log_div hy_pos.ne' hUL_pos.ne'] at hlt
  have hdiv_sub : nonMonoGaleUtility y / U_L - 1 =
      (nonMonoGaleUtility y - 2) / U_L - (U_L - 2) / U_L := by
    field_simp [hUL_pos.ne']; ring
  rw [hobj_yL] at hobj_ge; rw [galeObj_def, one_mul] at hobj_ge
  linarith

/-- Every bundle in `galeDemandSet nonMonoGaleUtility nonMonoGalePriceHigh 1` attains the exact
utility `1 / 100 + 2 / (85 / 100)`. -/
theorem nonMonoGaleUtility_eq_of_mem_galeDemandSet_high {y' : Fin 2 → ℝ}
    (hy' : y' ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceHigh 1) :
    nonMonoGaleUtility y' = 1 / 100 + 2 / (85 / 100) := by
  set U_H : ℝ := 1 / 100 + 2 / (85 / 100)
  have hUH_pos : 0 < U_H := by dsimp [U_H]; norm_num
  have hyH_nn : nonMonoGaleBundleHigh ∈ nonnegOrthant (Fin 2) := fun j ↦ by
    fin_cases j <;> norm_num [nonMonoGaleBundleHigh]
  have hyH_pos : 0 < nonMonoGaleUtility nonMonoGaleBundleHigh := by rw [nonMonoH]; exact hUH_pos
  have hobj_ge : galeObj nonMonoGaleUtility nonMonoGalePriceHigh 1 nonMonoGaleBundleHigh ≤
      galeObj nonMonoGaleUtility nonMonoGalePriceHigh 1 y' :=
    (mem_galeDemandSet_iff.mp hy').2.2 nonMonoGaleBundleHigh hyH_nn hyH_pos
  have hqH_dot (z : Fin 2 → ℝ) : U_H * (nonMonoGalePriceHigh ⬝ᵥ z) = z 0 + z 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, nonMonoGalePriceHigh]
    dsimp [U_H]; field_simp [show (1 : ℝ) / 100 + 2 / (85 / 100) ≠ 0 by norm_num]
  have hdot_y' : nonMonoGaleUtility y' / U_H ≤ nonMonoGalePriceHigh ⬝ᵥ y' := by
    rw [div_le_iff₀' hUH_pos, hqH_dot y']
    exact min_le_left _ _
  have hobj_yH : galeObj nonMonoGaleUtility nonMonoGalePriceHigh 1 nonMonoGaleBundleHigh =
      Real.log U_H - 1 := by
    rw [galeObj_def, one_mul, nonMonoH]
    have hdotH : nonMonoGalePriceHigh ⬝ᵥ nonMonoGaleBundleHigh = 1 := by
      apply mul_left_cancel₀ hUH_pos.ne'
      rw [hqH_dot, mul_one]; dsimp [U_H]; norm_num [nonMonoGaleBundleHigh]
    rw [hdotH]
  have hy'_pos : 0 < nonMonoGaleUtility y' := (mem_galeDemandSet_iff.mp hy').2.1
  by_contra hne
  have hdiv_ne : nonMonoGaleUtility y' / U_H ≠ 1 :=
    fun h ↦ hne ((div_eq_one_iff_eq hUH_pos.ne').mp h)
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hy'_pos hUH_pos) hdiv_ne
  rw [Real.log_div hy'_pos.ne' hUH_pos.ne'] at hlt
  rw [hobj_yH] at hobj_ge; rw [galeObj_def, one_mul] at hobj_ge
  have hcontra := add_lt_add_of_le_of_lt (hobj_ge.trans (sub_le_sub_left hdot_y' _)) hlt
  ring_nf at hcontra
  exact lt_irrefl _ hcontra

/-- Every Gale demand bundle at `nonMonoGalePriceHigh` gives strictly higher utility than every
Gale demand bundle at `nonMonoGalePriceLow`. -/
theorem nonMonoGaleBenchmark_forall_lt :
    ∀ y ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceLow 1,
      ∀ y' ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceHigh 1,
        nonMonoGaleUtility y < nonMonoGaleUtility y' := by
  intro y hy y' hy'
  rw [nonMonoGaleUtility_eq_of_mem_galeDemandSet_low hy,
    nonMonoGaleUtility_eq_of_mem_galeDemandSet_high hy']
  norm_num

/-- For any utility function `u` and positive budget `b`, `galeDualTerm u q b` is antitone in `q`
on `galePriceDomain u`. -/
theorem galeDualTerm_anti {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u]
    {b : ℝ} (hb : 0 < b) {q q' : M → ℝ} (hqq' : q ≤ q')
    (hq : q ∈ galePriceDomain u) (_hq' : q' ∈ galePriceDomain u) :
    galeDualTerm u q' b ≤ galeDualTerm u q b := by
  rw [galeDualTerm_def]
  obtain ⟨x₀, hx₀_nn, hx₀_pos⟩ := hu.exists_pos
  refine csSup_le ⟨galeObj u q' b x₀, x₀, ⟨hx₀_nn, hx₀_pos⟩, rfl⟩ ?_
  rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have hdot : q ⬝ᵥ y ≤ q' ⬝ᵥ y :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hqq' j) (hy_nn j)
  have hle_obj : galeObj u q' b y ≤ galeObj u q b y := by simp only [galeObj_def]; linarith
  have hle_sup : galeObj u q b y ≤ galeDualTerm u q b := by
    rw [galeDualTerm_def]
    exact le_csSup (bddAbove_galeObj_of_mem_galePriceDomain hq hb) ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  exact hle_obj.trans hle_sup

/-- Disproof of the singleton demand assertions (`examples.tex:73,77`) and the claim that
`galeDualTerm` can increase with price (`setting.tex:58`) in `eg:mono`. -/
theorem nonMonoGale_not_singleton_and_dualTerm_decreases :
    galeDemandSet nonMonoGaleUtility nonMonoGalePriceLow 1 ≠ {nonMonoGaleBundleLow} ∧
      galeDemandSet nonMonoGaleUtility nonMonoGalePriceHigh 1 ≠ {nonMonoGaleBundleHigh} ∧
      galeDualTerm nonMonoGaleUtility nonMonoGalePriceHigh 1 <
        galeDualTerm nonMonoGaleUtility nonMonoGalePriceLow 1 := by
  have huL : nonMonoGaleUtility ![1009 / 450, 0] = 2 / (9 / 10) + (2 / 10) * (1 / 100) := by
    norm_num [nonMonoGaleUtility]
  have hwL_mem : ![1009 / 450, 0] ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceLow 1 :=
    mem_galeDemandSet_of_supergrad (g := fun j ↦ if j = 0 then 1 / 10 else 2 / 10) zero_lt_one
      (fun j ↦ by fin_cases j <;> norm_num [nonMonoGalePriceLow])
      (fun j ↦ by fin_cases j <;> norm_num) (by rw [huL]; norm_num)
      (fun y _ ↦ by
        have hy2 : nonMonoGaleUtility y ≤ 2 + (1 / 10) * y 0 + (2 / 10) * y 1 := min_le_right _ _
        rw [huL]; simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num at hy2 ⊢; linarith)
      (fun j ↦ by rw [huL]; fin_cases j <;> norm_num [nonMonoGalePriceLow])
  have hwL_ne : (![1009 / 450, 0] : Fin 2 → ℝ) ≠ nonMonoGaleBundleLow := fun h ↦ by
    have h1 := congrFun h 1; norm_num [nonMonoGaleBundleLow] at h1
  have huH : nonMonoGaleUtility ![0, 4017 / 1700] = 1 / 100 + 2 / (85 / 100) := by
    norm_num [nonMonoGaleUtility]
  have hwH_mem : ![0, 4017 / 1700] ∈ galeDemandSet nonMonoGaleUtility nonMonoGalePriceHigh 1 :=
    mem_galeDemandSet_of_supergrad (g := fun _ ↦ 1) zero_lt_one
      (fun _ ↦ by norm_num [nonMonoGalePriceHigh])
      (fun j ↦ by fin_cases j <;> norm_num) (by rw [huH]; norm_num)
      (fun y _ ↦ by
        have hy1 : nonMonoGaleUtility y ≤ y 0 + y 1 := min_le_left _ _
        rw [huH]; simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num at hy1 ⊢; linarith)
      (fun j ↦ by rw [huH]; fin_cases j <;> norm_num [nonMonoGalePriceHigh])
  have hwH_ne : (![0, 4017 / 1700] : Fin 2 → ℝ) ≠ nonMonoGaleBundleHigh := fun h ↦ by
    have h0 := congrFun h 0; norm_num [nonMonoGaleBundleHigh] at h0
  rcases nonMonoGaleBenchmark with ⟨hq_lt, hyL_dem, hyH_dem, _⟩
  refine ⟨fun heq ↦ hwL_ne (by simpa [heq] using hwL_mem),
    fun heq ↦ hwH_ne (by simpa [heq] using hwH_mem), ?_⟩
  rw [← galeObj_eq_of_mem_galeDemandSet hyH_dem, ← galeObj_eq_of_mem_galeDemandSet hyL_dem]
  have hdot_lt : nonMonoGalePriceLow ⬝ᵥ nonMonoGaleBundleHigh <
      nonMonoGalePriceHigh ⬝ᵥ nonMonoGaleBundleHigh := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]
    have hy0 : 0 < nonMonoGaleBundleHigh 0 := by norm_num [nonMonoGaleBundleHigh]
    have hy1 : 0 < nonMonoGaleBundleHigh 1 := by norm_num [nonMonoGaleBundleHigh]
    nlinarith [hq_lt 0, hq_lt 1]
  have hobj_lt : galeObj nonMonoGaleUtility nonMonoGalePriceHigh 1 nonMonoGaleBundleHigh <
      galeObj nonMonoGaleUtility nonMonoGalePriceLow 1 nonMonoGaleBundleHigh := by
    simp only [galeObj_def]; linarith
  exact hobj_lt.trans_le ((mem_galeDemandSet_iff.mp hyL_dem).2.2 _ hyH_dem.1 hyH_dem.2.1)

/-! ### Agent utility multiplicity across competitive equilibria -/
private abbrev lastFin (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩
/-- Per-agent utility functions on `n` goods yielding a factor-`n` equilibrium utility gap. -/
def exA5Utility (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  if i.1 < n - 1 then min (x i) 1 + ε * x ⟨n - 1, by omega⟩ else x ⟨n - 1, by omega⟩
/-- Every agent's utility in `exA5Utility` satisfies `IsUtilityFun` for `0 < ε`. -/
theorem isUtilityFun_exA5Utility (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (i : Fin n) :
    IsUtilityFun (exA5Utility n hn ε i) := by
  by_cases hi : i.1 < n - 1
  · exact (show exA5Utility n hn ε i = fun x ↦ min (x i) 1 + ε * x (lastFin n hn) by
      ext x; simp [exA5Utility, hi]) ▸ isUtilityFun_min_const_add_mul i _ zero_lt_one hε0
  · rw [show exA5Utility n hn ε i = linearUtility (fun j ↦ if j = lastFin n hn then 1 else 0) by
      ext x; simp [exA5Utility, hi, dotProduct]]
    exact isUtilityFun_linearUtility (fun _ ↦ by split_ifs <;> norm_num) ⟨lastFin n hn, by simp⟩
/-- `n`-agent, `n`-good Fisher market with unit budgets and factor-`n` equilibrium utility gap. -/
def exA5Market (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) : FisherMarket (Fin n) (Fin n) :=
  { u := exA5Utility n hn ε, b := fun _ ↦ 1, u_util := isUtilityFun_exA5Utility n hn hε0,
    b_pos := fun _ ↦ zero_lt_one }
/-- Diagonal allocation giving each agent `i` the entire supply of good `i`. -/
def exA5Alloc1 (n : ℕ) : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 1 else 0
/-- Uniform unit price vector on `n` goods. -/
def exA5Price1 (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
/-- Second equilibrium allocation sharing the last good equally among all `n` agents. -/
noncomputable def exA5Alloc2 (n : ℕ) (i j : Fin n) : ℝ :=
  if j.1 < n - 1 then (if i = j then 1 else 0) else 1 / (n : ℝ)
/-- Second equilibrium price vector: zero on the first `n - 1` goods and `n` on the last good. -/
def exA5Price2 (n : ℕ) : Fin n → ℝ := fun j ↦ if j.1 < n - 1 then 0 else (n : ℝ)
/-- `(exA5Alloc1 n, exA5Price1 n)` is a competitive equilibrium when `0 < ε ≤ 1`. -/
theorem exA5_isCompetitiveEquilibrium_one {n} (hn : 2 ≤ n) {ε} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (exA5Market n hn ε hε0).IsCompetitiveEquilibrium (exA5Alloc1 n) (exA5Price1 n) := by
  refine isCompetitiveEquilibrium_iff.mpr ⟨fun _ ↦ zero_le_one, fun i ↦ mem_demandSet_iff.mpr
    ⟨fun _ ↦ by dsimp [exA5Alloc1]; split_ifs <;> norm_num,
      by simp [exA5Market, exA5Price1, exA5Alloc1, dotProduct], fun y hy_nn hy_b ↦ ?_⟩,
    fun _ ↦ by simp [exA5Alloc1], fun _ _ ↦ by simp [exA5Alloc1]⟩
  have hsum_y : ∑ j : Fin n, y j ≤ 1 := by simpa [exA5Market, exA5Price1, dotProduct] using hy_b
  by_cases hi : i.1 < n - 1
  · have hne : i ≠ lastFin n hn := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    have hpair : y i + y (lastFin n hn) ≤ ∑ j : Fin n, y j := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hy_nn j
    simp only [exA5Market, exA5Utility, hi, ↓reduceIte, exA5Alloc1,
      show ⟨n - 1, _⟩ = lastFin n hn from rfl, hne, min_self, mul_zero, add_zero]
    nlinarith [min_le_left (y i) 1, hy_nn (lastFin n hn)]
  · rw [show i = lastFin n hn from Fin.ext (by simp; omega)]; simpa [exA5Market, exA5Utility,
      exA5Alloc1] using (Finset.single_le_sum (fun _ _ ↦ hy_nn _) (by simp)).trans hsum_y
/-- `(exA5Alloc1 n)` maximizes Nash welfare in `exA5Market` when `0 < ε ≤ 1`. -/
theorem exA5_isMaxNashWelfare_one {n} (hn : 2 ≤ n) {ε} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (exA5Market n hn ε hε0).IsMaxNashWelfare (exA5Alloc1 n) := by
  set FM := exA5Market n hn ε hε0; set y := exA5Alloc1 n; set q : Fin n → ℝ := fun _ ↦ 1
  have hy_feas : IsFeasibleAllocation y :=
    ⟨fun i j ↦ by dsimp [y, exA5Alloc1]; split_ifs <;> norm_num, fun j ↦ by simp [y, exA5Alloc1]⟩
  have huy (i : Fin n) : FM.u i (y i) = 1 := by
    by_cases hi : i.1 < n - 1
    · have hne : i ≠ lastFin n hn := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
      simp [FM, exA5Market, exA5Utility, hi, y, exA5Alloc1,
        show ⟨n - 1, _⟩ = lastFin n hn from rfl, hne]
    · rw [show i = lastFin n hn from Fin.ext (by simp; omega)]
      simp [FM, exA5Market, exA5Utility, y, exA5Alloc1]
  have hy_pos (i : Fin n) : 0 < FM.u i (y i) := by rw [huy i]; exact zero_lt_one
  have hq_dom : q ∈ FM.galeDualDomain := mem_galeDualDomain_iff.mpr ⟨fun _ ↦ zero_le_one,
    fun _ ↦ pos_prices_mem_galePriceDomain (fun _ ↦ zero_le_one) fun _ ↦ zero_lt_one⟩
  have heg_y : FM.egLogObj y = 0 := by simp [egLogObj_def, huy]
  have hterm_le (i : Fin n) : galeDualTerm (FM.u i) q (FM.b i) ≤ -1 := by
    obtain ⟨x₀, hx₀_nn, hx₀_pos⟩ := (FM.u_util i).exists_pos
    rw [galeDualTerm_def]
    refine csSup_le ⟨galeObj (FM.u i) q (FM.b i) x₀, x₀, ⟨hx₀_nn, hx₀_pos⟩, rfl⟩ ?_
    rintro r ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩
    have hu_le : FM.u i z ≤ q ⬝ᵥ z := by
      have hq_dot : q ⬝ᵥ z = ∑ j : Fin n, z j := by simp [q, dotProduct]
      rw [hq_dot]
      by_cases hi : i.1 < n - 1
      · have hne : i ≠ lastFin n hn := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
        have hpair : z i + z (lastFin n hn) ≤ ∑ j : Fin n, z j := by
          rw [← Finset.sum_pair hne]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hz_nn j
        simp only [FM, exA5Market, exA5Utility, hi, ↓reduceIte,
          show ⟨n - 1, _⟩ = lastFin n hn from rfl]
        nlinarith [min_le_left (z i) 1, hz_nn (lastFin n hn)]
      · rw [show i = lastFin n hn from Fin.ext (by simp; omega)]
        simpa [FM, exA5Market, exA5Utility] using
          Finset.single_le_sum (fun j _ ↦ hz_nn j) (Finset.mem_univ (lastFin n hn))
    have hlog := Real.log_le_sub_one_of_pos hz_pos
    have hbi : FM.b i = 1 := rfl
    rw [galeObj_def, hbi, one_mul]
    linarith
  have hdual_le : FM.galeDualFun q ≤ 0 := by
    rw [galeDualFun_def]
    have hsum1 : ∑ i : Fin n, galeDualTerm (FM.u i) q (FM.b i) ≤ -(n : ℝ) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
    have hsum2 : ∑ j : Fin n, q j = (n : ℝ) := by simp [q]
    linarith
  exact (isMaxNashWelfare_iff_isEGOptimal FM).mpr ⟨hy_feas, hy_pos, fun z hz_feas hz_pos ↦
    (egLogObj_le_galeDualFun hz_feas hz_pos hq_dom).trans (hdual_le.trans heg_y.symm.le)⟩
/-- `(exA5Alloc2 n, exA5Price2 n)` is a competitive equilibrium for every `0 < ε`. -/
theorem exA5_isCompetitiveEquilibrium_two {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) :
    (exA5Market n hn ε hε0).IsCompetitiveEquilibrium (exA5Alloc2 n) (exA5Price2 n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp_dot (z : Fin n → ℝ) : exA5Price2 n ⬝ᵥ z = (n : ℝ) * z (lastFin n hn) := by
    rw [dotProduct, Finset.sum_eq_single (lastFin n hn) (fun j _ hj ↦ ?_)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]; · simp [exA5Price2]
    · simp [exA5Price2, show j.1 < n - 1 by by_contra hge; exact hj (Fin.ext (by simp; omega))]
  have hclear (j : Fin n) : ∑ i : Fin n, exA5Alloc2 n i j = 1 := by
    by_cases hj : j.1 < n - 1 <;> simp [exA5Alloc2, hj, hn_pos.ne']
  refine isCompetitiveEquilibrium_iff.mpr
    ⟨fun _ ↦ by dsimp [exA5Price2]; split_ifs <;> positivity, fun i ↦ ?_,
      fun j ↦ (hclear j).le, fun j _ ↦ hclear j⟩
  have hx_last : exA5Alloc2 n i (lastFin n hn) = 1 / (n : ℝ) := by simp [exA5Alloc2]
  refine mem_demandSet_iff.mpr ⟨fun _ ↦ by dsimp [exA5Alloc2]; split_ifs <;> positivity,
    by simp [exA5Market, hp_dot, hx_last, hn_pos.ne'], fun y _ hy_b ↦ ?_⟩
  have hyl_le : y (lastFin n hn) ≤ 1 / (n : ℝ) :=
    (le_div_iff₀' hn_pos).mpr (by simpa [exA5Market, hp_dot] using hy_b)
  by_cases hi : i.1 < n - 1
  · simp only [exA5Market, exA5Utility, hi, ↓reduceIte, show ⟨n - 1, _⟩ = lastFin n hn from rfl,
      show exA5Alloc2 n i i = 1 by simp [exA5Alloc2, hi], hx_last, min_self]
    nlinarith [min_le_right (y i) 1]
  · simpa [exA5Market, exA5Utility, hi, hx_last] using hyl_le
/-- Exact factor-`n` equilibrium utility multiplicity for the last agent in `exA5Market`. -/
theorem exA5_equilibrium_utility_gap {n} (hn : 2 ≤ n) {ε} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let last : Fin n := ⟨n - 1, by omega⟩; (exA5Market n hn ε hε0).IsCompetitiveEquilibrium
      (exA5Alloc1 n) (exA5Price1 n) ∧
      (exA5Market n hn ε hε0).IsMaxNashWelfare (exA5Alloc1 n) ∧
      (exA5Market n hn ε hε0).IsCompetitiveEquilibrium (exA5Alloc2 n) (exA5Price2 n) ∧
      (exA5Market n hn ε hε0).u last (exA5Alloc1 n last) = 1 ∧
      (exA5Market n hn ε hε0).u last (exA5Alloc2 n last) = 1 / (n : ℝ) :=
  ⟨exA5_isCompetitiveEquilibrium_one hn hε0 hε1, exA5_isMaxNashWelfare_one hn hε0 hε1,
    exA5_isCompetitiveEquilibrium_two hn hε0,
    by simp [exA5Market, exA5Utility, exA5Alloc1], by simp [exA5Market, exA5Utility, exA5Alloc2]⟩

/-! ### Tightness of 2-demand-approximate competitive equilibrium -/
/-- Linear single-good utility of the first agent. -/
def exA6Util0 (x : Fin 1 → ℝ) : ℝ := x 0
/-- Two-slope piecewise-linear concave single-good utility of the second agent. -/
noncomputable def exA6Util1 (α β : ℝ) (x : Fin 1 → ℝ) : ℝ := min (α * x 0) (1 + β * (x 0 - 1 / α))
private lemma isUtilityFun_exA6Util1 {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    IsUtilityFun (exA6Util1 α β) where
  map_zero := by
    simp only [exA6Util1, Pi.zero_apply, mul_zero, zero_sub]
    exact min_eq_left
      (by linarith [(div_le_one hα).mpr hβα, show β * -(1 / α) = -(β / α) by ring])
  concaveOn := (concaveOn_min_affine (fun x ↦ α * x 0) (fun x ↦ β * x 0) 0 (1 - β * (1 / α))
    (fun _ _ _ _ ↦ by simp [smul_eq_mul]; ring) (fun _ _ _ _ ↦ by simp [smul_eq_mul]; ring)).congr
    fun _ _ ↦ by simp only [exA6Util1, add_zero]; congr 1; ring
  continuousOn :=
    ((continuous_const.mul (continuous_apply 0)).min
      (continuous_const.add
        (continuous_const.mul ((continuous_apply 0).sub continuous_const)))).continuousOn
  monotoneOn := fun _ _ _ _ hxy ↦ le_min ((min_le_left _ _).trans (by nlinarith [hxy 0]))
    ((min_le_right _ _).trans (by nlinarith [hxy 0]))
  exists_pos := ⟨fun _ ↦ 1 / α, fun _ ↦ (one_div_pos.mpr hα).le,
    by simp [exA6Util1, mul_inv_cancel₀ hα.ne']⟩
/-- Two-agent, one-good Fisher market parameterized by slopes `0 ≤ β ≤ α` (`0 < α`). -/
noncomputable def exA6MarketWithBeta (α β : ℝ) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    FisherMarket (Fin 2) (Fin 1) where
  u i := if i = 0 then exA6Util0 else exA6Util1 α β; b _ := 1; b_pos _ := zero_lt_one
  u_util i := by
    fin_cases i
    · simpa [show exA6Util0 = linearUtility (fun _ ↦ 1) by ext x; simp [exA6Util0, dotProduct]]
        using isUtilityFun_linearUtility (fun _ : Fin 1 ↦ zero_le_one) ⟨0, zero_lt_one⟩
    · simpa using isUtilityFun_exA6Util1 hα hβ0 hβα
private lemma exA6_pos {α : ℝ} (hα : 2 < α) :
    0 < α ∧ 0 < α - 1 ∧ 0 < 1 - 1 / α ∧ 0 < 1 - α⁻¹ := by
  have h0 : 0 < α := by linarith
  have h2 : 0 < 1 - 1 / α := by linarith [(div_lt_one h0).mpr (by linarith : 1 < α)]
  exact ⟨h0, by linarith, h2, by simpa [one_div] using h2⟩
/-- Two-agent, one-good Fisher market witnessing asymptotic tightness of `2`-approximate CE. -/
noncomputable def exA6Market (α : ℝ) (hα : 2 < α) : FisherMarket (Fin 2) (Fin 1) :=
  let h0 : 0 < α := by linarith
  let h1 : 0 < 1 - 1 / α := by linarith [(div_lt_one h0).mpr (by linarith : 1 < α)]
  exA6MarketWithBeta α (1 / (1 - 1 / α)) h0 (one_div_pos.mpr h1).le
    ((div_le_iff₀ h1).mpr (by linarith [show α * (1 - 1 / α) = α - 1 by field_simp [h0.ne']]))
/-- Maximum Nash welfare allocation `(1 - 1 / α, 1 / α)` for `exA6Market α hα`. -/
noncomputable def exA6MNWAlloc (α : ℝ) : Fin 2 → Fin 1 → ℝ :=
  fun i _ ↦ if i = 0 then 1 - 1 / α else 1 / α
/-- Supporting Gale price `q = 1 / (1 - 1 / α)` for `exA6Market α hα`. -/
noncomputable def exA6GalePrice (α : ℝ) : Fin 1 → ℝ := fun _ ↦ 1 / (1 - 1 / α)
/-- Asymptotic tightness of `2`-demand-approximate competitive equilibrium (`2 - 1 / (α - 1)`). -/
theorem exA6_tight_demand_approx_ce {α : ℝ} (hα : 2 < α) :
    let FM := exA6Market α hα; let y := exA6MNWAlloc α; let q := exA6GalePrice α
    FM.IsMaxNashWelfare y ∧ FM.IsGalePrice q ∧ FM.IsApproxCompetitiveEquilibrium 2 y q ∧
      FM.u 1 (y 1) = 1 ∧ (∃ x' ∈ nonnegOrthant (Fin 1), q ⬝ᵥ x' ≤ FM.b 1 ∧
        FM.u 1 x' = 2 - 1 / (α - 1)) ∧
      (∀ γ : ℝ, FM.IsApproxCompetitiveEquilibrium γ y q → 2 - 1 / (α - 1) ≤ γ) := by
  intro FM y q; rcases exA6_pos hα with ⟨hα0, hα1, h1_pos, h1i⟩
  have hFM : FM.u 0 = exA6Util0 ∧ FM.u 1 = exA6Util1 α (1 / (1 - 1 / α)) ∧ ∀ i, FM.b i = 1 :=
    ⟨rfl, rfl, fun _ ↦ rfl⟩; rcases hFM with ⟨hu0_eq, hu1_eq, hb_eq⟩
  have hq0_pos : 0 < q 0 := one_div_pos.mpr h1_pos
  have hq_dom : q ∈ FM.galeDualDomain := mem_galeDualDomain_iff.mpr ⟨fun _ ↦ hq0_pos.le,
    fun _ ↦ pos_prices_mem_galePriceDomain (fun _ ↦ hq0_pos.le) fun _ ↦ hq0_pos⟩
  have hy_feas : IsFeasibleAllocation y := ⟨fun i _ ↦ by
    fin_cases i <;> [exact h1_pos.le; exact (one_div_pos.mpr hα0).le],
    fun _ ↦ by simp [y, exA6MNWAlloc]⟩
  have hu0 : FM.u 0 (y 0) = 1 - 1 / α := by simp [hu0_eq, exA6Util0, y, exA6MNWAlloc]
  have hu1 : FM.u 1 (y 1) = 1 := by
    simp [hu1_eq, exA6Util1, y, exA6MNWAlloc, mul_inv_cancel₀ hα0.ne']
  have hy_pos (i : Fin 2) : 0 < FM.u i (y i) := by
    fin_cases i <;> [exact hu0 ▸ h1_pos; exact hu1 ▸ zero_lt_one]
  have hy0_dem : y 0 ∈ galeDemandSet (FM.u 0) q (FM.b 0) := mem_galeDemandSet_of_supergrad
    (g := fun _ ↦ 1) (FM.b_pos 0) (fun _ ↦ hq0_pos) (hy_feas.1 0) (hy_pos 0)
    (fun _ _ ↦ by simp [hu0_eq, exA6Util0, dotProduct]) fun j ↦ by
      rw [Subsingleton.elim j 0, hu0, hb_eq]; simp [q, exA6GalePrice, h1i.ne']
  have hy1_dem : y 1 ∈ galeDemandSet (FM.u 1) q (FM.b 1) := mem_galeDemandSet_of_supergrad
    (g := q) (FM.b_pos 1) (fun _ ↦ hq0_pos) (hy_feas.1 1) (hy_pos 1) (fun _ _ ↦ by
      rw [hu1]; simp [hu1_eq, exA6Util1, y, exA6MNWAlloc, q, exA6GalePrice, dotProduct])
    fun _ ↦ by rw [hu1, hb_eq]; simp
  have hdual_eq : FM.galeDualFun q = FM.egLogObj y := by
    rw [galeDualFun_def, egLogObj_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one,
      ← galeObj_eq_of_mem_galeDemandSet hy0_dem, ← galeObj_eq_of_mem_galeDemandSet hy1_dem]
    simp only [hb_eq, galeObj_def, dotProduct, Fin.sum_univ_one, y, exA6MNWAlloc, Fin.isValue,
      ↓reduceIte, one_ne_zero]; ring
  have hy_mnw : FM.IsMaxNashWelfare y := (isMaxNashWelfare_iff_isEGOptimal FM).mpr ⟨hy_feas,
    hy_pos, fun _ hz_feas hz_pos ↦ hdual_eq ▸ egLogObj_le_galeDualFun hz_feas hz_pos hq_dom⟩
  have hq_gale : FM.IsGalePrice q := ⟨hq_dom, fun _ hq' ↦
    hdual_eq.le.trans (egLogObj_le_galeDualFun hy_feas hy_pos hq')⟩
  let x' : Fin 1 → ℝ := fun _ ↦ 1 - 1 / α
  have hx'b : q ⬝ᵥ x' ≤ FM.b 1 := by simp [q, exA6GalePrice, x', hb_eq, dotProduct, h1i.ne']
  have hx'_u : FM.u 1 x' = 2 - 1 / (α - 1) := by
    simp only [hu1_eq, exA6Util1, x']
    rw [show α * (1 - 1 / α) = α - 1 by field_simp [hα0.ne'],
      show 1 + 1 / (1 - 1 / α) * (1 - 1 / α - 1 / α) = 2 - 1 / (α - 1) by
        field_simp [hα0.ne', hα1.ne', h1_pos.ne']; ring]
    exact min_eq_right (sub_nonneg.mp ((show α - 1 - (2 - 1 / (α - 1)) = (α - 2) ^ 2 / (α - 1) by
      field_simp [hα1.ne']; ring) ▸ by positivity))
  exact ⟨hy_mnw, hq_gale, isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare hy_mnw hq_gale,
    hu1, ⟨x', fun _ ↦ h1_pos.le, hx'b, hx'_u⟩,
    fun γ hγ ↦ by simpa [hx'_u, hu1] using (hγ.2.2.1 1).2.2 x' (fun _ ↦ h1_pos.le) hx'b⟩
/-- The lower bound `2 - 1 / (α - 1)` converges to `2` as `α → ∞`. -/
theorem exA6_approx_ratio_tendsto_two : Tendsto (fun α : ℝ ↦ 2 - 1 / (α - 1)) atTop (𝓝 2) := by
  have h : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  simpa [one_div] using tendsto_const_nhds.sub h
/-- Counterexample for the literal parameter `β = (1 - 1 / α) / (1 - 2 / α)` (`3 ≤ α`). -/
theorem exA6_source_beta_counterexample {α : ℝ} (hα : 3 ≤ α) :
    let β_src : ℝ := (1 - 1 / α) / (1 - 2 / α)
    ∃ (hα0 : 0 < α) (hβ0 : 0 ≤ β_src) (hβα : β_src ≤ α),
      let FM_src := exA6MarketWithBeta α β_src hα0 hβ0 hβα
      ¬ FM_src.IsMaxNashWelfare (exA6MNWAlloc α) ∧
        exA6MNWAlloc α 1 ∉ galeDemandSet (FM_src.u 1) (exA6GalePrice α) 1 := by
  intro β_src; rcases exA6_pos (by linarith : 2 < α) with ⟨hα0, _, h1_pos, _⟩
  have h2_pos : 0 < 1 - 2 / α := by linarith [(div_lt_one hα0).mpr (by linarith : 2 < α)]
  have hβα : β_src ≤ α := (div_le_iff₀ h2_pos).mpr (by
    linarith [one_div_pos.mpr hα0, show α * (1 - 2 / α) = α - 2 by field_simp [hα0.ne']])
  refine ⟨hα0, (div_pos h1_pos h2_pos).le, hβα, ?_⟩; intro FM_src
  have hu0_eq : FM_src.u 0 = exA6Util0 := rfl; have hu1_eq : FM_src.u 1 = exA6Util1 α β_src := rfl
  have hu1y : FM_src.u 1 (fun _ ↦ 1 / α) = 1 := by
    simp [hu1_eq, exA6Util1, mul_inv_cancel₀ hα0.ne']
  have hnd : exA6MNWAlloc α 1 ∉ galeDemandSet (FM_src.u 1) (exA6GalePrice α) 1 := fun hdem ↦ by
    have hq_pos : ∀ j, 0 < exA6GalePrice α j := fun _ ↦ one_div_pos.mpr h1_pos
    obtain ⟨g, hgs, hge⟩ := supergrad_of_mem_galeDemandSet (pos_prices_mem_galePriceDomain
      (fun j ↦ (hq_pos j).le) hq_pos) (fun _ ↦ (one_div_pos.mpr hα0).le) hdem
    have hg0 : g 0 = 1 / (1 - 1 / α) := by
      have h := hge 0 (by simp [hα0]); rw [hu1y] at h; simpa [exA6GalePrice] using h
    have hsup := hgs (fun _ ↦ 1 / α + 1) fun _ ↦ by positivity
    rw [show FM_src.u 1 (fun _ ↦ 1 / α + 1) = 1 + β_src by
      simp only [hu1_eq, exA6Util1, add_sub_cancel_left, mul_one]; exact min_eq_right
        (by linarith [show α * (1 / α + 1) = 1 + α by field_simp [hα0.ne']]), hu1y] at hsup
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, add_sub_cancel_left, mul_one, hg0]
      at hsup
    linarith [(div_lt_div_iff₀ h1_pos h2_pos).mpr (by
      linarith [sq_pos_of_pos (one_div_pos.mpr hα0), show (1 - 1 / α) * (1 - 1 / α) =
        1 - 2 / α + (1 / α) ^ 2 by ring] : 1 * (1 - 2 / α) < (1 - 1 / α) * (1 - 1 / α))]
  refine ⟨fun hmnw ↦ hnd ?_, hnd⟩
  obtain ⟨q, hq_dom, _, _, hy_dem, _⟩ := exists_isGalePrice_and_egLogObj_eq hmnw
  obtain ⟨g, g1, g2⟩ := supergrad_of_mem_galeDemandSet (hq_dom.2 0) (fun _ ↦ h1_pos.le) (hy_dem 0)
  have hle1 := g1 0 (fun _ ↦ le_rfl)
  have hle2 := g1 (fun _ ↦ 2 * (1 - 1 / α)) fun _ ↦ by positivity
  simp only [hu0_eq, exA6Util0, Pi.zero_apply, dotProduct, Fin.sum_univ_one, Pi.sub_apply]
    at hle1 hle2
  have h := g2 0 (by simpa using h1_pos); rw [show g 0 = 1 by nlinarith, hu0_eq] at h
  exact (show q = exA6GalePrice α by
    ext j; rw [Subsingleton.elim j 0]
    simpa [exA6GalePrice, exA6Util0] using eq_inv_of_mul_eq_one_left h.symm) ▸ hy_dem 1

/-! ### Unique competitive equilibrium versus maximum Nash welfare -/
private abbrev aEarly (n : ℕ) (k : Fin n) : Fin (n + 2) := k.castSucc.castSucc
private abbrev aMid (n : ℕ) : Fin (n + 2) := (Fin.last n).castSucc
private abbrev aLast (n : ℕ) : Fin (n + 2) := Fin.last (n + 1)
private lemma nat_ge2_pos {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ≤ n ∧ (0 : ℝ) < n :=
  ⟨by exact_mod_cast hn, by exact_mod_cast (by omega : 0 < n)⟩
@[elab_as_elim] private lemma fin_succ_succ_cases {n : ℕ} {P : Fin (n + 2) → Prop}
    (h1 : ∀ k : Fin n, P (aEarly n k)) (h2 : P (aMid n)) (h3 : P (aLast n)) (i) : P i := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₁, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last i₁ with ⟨k, rfl⟩ | rfl; exacts [h1 k, h2]
  · exact h3
private lemma sum_fin_succ_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∑ i : Fin (n + 2), f i = (∑ k : Fin n, f (aEarly n k)) + f (aMid n) + f (aLast n) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
private lemma sum_castSucc_single {n : ℕ} (k : Fin n) (c : ℝ) :
    ∑ j : Fin n, (Pi.single k.castSucc c : Fin (n + 1) → ℝ) j.castSucc = c := by
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Fin.castSucc_inj.not.mpr hj])
    (fun hm ↦ absurd (Finset.mem_univ k) hm), Pi.single_eq_same]
private lemma demand_castSucc_le {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} {p z : Fin (n + 1) → ℝ}
    (hd : z ∈ demandSet u p 1) (hp : ∀ j, 0 < p j) (r : Fin n) {c : ℝ} (hc : 0 ≤ c)
    (hgt : ∀ z' : Fin (n + 1) → ℝ, z' r.castSucc = c →
      (∀ j ≠ r, z' j.castSucc = z j.castSucc) → z (Fin.last n) < z' (Fin.last n) → u z < u z') :
    z r.castSucc ≤ c := by
  by_contra hlt; push Not at hlt; set δ := z r.castSucc - c
  have hδ : 0 < δ := sub_pos.mpr hlt; have hne := (Fin.castSucc_lt_last r).ne
  let z' : Fin (n + 1) → ℝ := z + Pi.single r.castSucc (-δ) +
    Pi.single (Fin.last n) (p r.castSucc * δ / p (Fin.last n))
  refine (not_le_of_gt (hgt z' (by simp [z', hne, δ]) (fun j hj ↦ by
      simp [z', Fin.castSucc_inj.not.mpr hj, (Fin.castSucc_lt_last j).ne])
    (by simp [z', hne.symm, div_pos (mul_pos (hp _) hδ) (hp _)]))) (hd.2.2 z'
    (add_mem_nonnegOrthant (fun m ↦ by by_cases hm : m = r.castSucc <;> simp [hm, δ, hc, hd.1 m])
      (single_mem_nonnegOrthant _ (div_nonneg (mul_nonneg (hp _).le hδ.le) (hp _).le))) ?_)
  rw [dotProduct_add, dotProduct_add, dotProduct_single, dotProduct_single,
    mul_div_cancel₀ _ (hp _).ne']; linarith [hd.2.1]
/-- Per-agent utility functions on `n + 1` goods separating unique CE utility from MNW utility. -/
noncomputable def exA7Utility (n : ℕ) (ε : ℝ) : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ :=
  Fin.lastCases (fun x ↦ ∑ j : Fin n, x j.castSucc) (Fin.lastCases (fun x ↦ x (Fin.last n))
    fun k x ↦ min (x k.castSucc) (1 / 2) + ε * x (Fin.last n))
@[simp] private lemma u7_e {n} (ε) (k : Fin n) (x) :
    exA7Utility n ε (aEarly n k) x = min (x k.castSucc) (1 / 2) + ε * x (Fin.last n) := by
  simp [exA7Utility]
@[simp] private lemma u7_m {n ε x} : exA7Utility n ε (aMid n) x = x (Fin.last n) := by
  simp [exA7Utility]
@[simp] private lemma u7_l {n ε x} : exA7Utility n ε (aLast n) x = ∑ j : Fin n, x j.castSucc := by
  simp [exA7Utility]
/-- Every agent's utility in `exA7Utility` satisfies `IsUtilityFun` when `2 ≤ n` and `0 < ε`. -/
theorem isUtilityFun_exA7Utility {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (i : Fin (n + 2)) :
    IsUtilityFun (exA7Utility n ε i) := by
  refine fin_succ_succ_cases (fun k ↦ ?_) ?_ ?_ i
  · simpa [exA7Utility] using
      isUtilityFun_min_const_add_mul k.castSucc (.last n) (by norm_num : (0 : ℝ) < 1 / 2) hε0
  · exact (show exA7Utility n ε (aMid n) = linearUtility (Pi.single (.last n) 1) by ext x; simp)
      ▸ isUtilityFun_linearUtility (single_mem_nonnegOrthant _ zero_le_one) ⟨Fin.last n, by simp⟩
  · exact (show exA7Utility n ε (aLast n) = linearUtility (Fin.lastCases 0 fun _ ↦ 1) by
      ext x; simp [dotProduct, Fin.sum_univ_castSucc]) ▸ isUtilityFun_linearUtility
      (fun j ↦ by rcases Fin.eq_castSucc_or_eq_last j with ⟨_, rfl⟩ | rfl <;> simp)
      ⟨(⟨0, by omega⟩ : Fin n).castSucc, by rw [Fin.lastCases_castSucc]; exact zero_lt_one⟩
/-- `(n + 2)`-agent, `(n + 1)`-good Fisher market with unit budgets. -/
noncomputable def exA7Market (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) :
    FisherMarket (Fin (n + 2)) (Fin (n + 1)) :=
  { u := exA7Utility n ε, b := fun _ ↦ 1, u_util := isUtilityFun_exA7Utility hn hε0,
    b_pos := fun _ ↦ zero_lt_one }
@[simp] private lemma m7_u {n d ε h i x} : (exA7Market n d ε h).u i x = exA7Utility n ε i x := rfl
@[simp] private lemma m7_b {n hn ε hε0} (i) : (exA7Market n hn ε hε0).b i = 1 := rfl
/-- Unique competitive equilibrium price vector: `2 / n` on goods `< n` and `n` on good `n`. -/
noncomputable def exA7CEPrice (n : ℕ) : Fin (n + 1) → ℝ := Fin.lastCases n fun _ ↦ 2 / n
@[simp] private lemma p7_c (n) (j : Fin n) : exA7CEPrice n j.castSucc = 2 / n :=
  Fin.lastCases_castSucc ..
@[simp] private lemma p7_l (n) : exA7CEPrice n (Fin.last n) = n := Fin.lastCases_last ..
/-- Unique competitive equilibrium allocation for `exA7Market`. -/
noncomputable def exA7CEAlloc (n : ℕ) : Fin (n + 2) → Fin (n + 1) → ℝ :=
  Fin.lastCases (Fin.lastCases 0 fun _ ↦ 1 / 2)
    (Fin.lastCases (Fin.lastCases (1 / (n : ℝ)) fun _ ↦ 0)
      fun k ↦ Fin.lastCases (((n : ℝ) - 1) / (n : ℝ) ^ 2) fun j ↦ if j = k then 1 / 2 else 0)
@[simp] private lemma x7_ec {n} (k j : Fin n) :
    exA7CEAlloc n (aEarly n k) j.castSucc = if j = k then 1 / 2 else 0 := by simp [exA7CEAlloc]
@[simp] private lemma x7_el {n} (k : Fin n) :
    exA7CEAlloc n (aEarly n k) (Fin.last n) = ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by simp [exA7CEAlloc]
@[simp] private lemma x7_mc {n} (j : Fin n) :
    exA7CEAlloc n (aMid n) j.castSucc = 0 := by simp [exA7CEAlloc]
@[simp] private lemma x7ml {n} : exA7CEAlloc n (aMid n) (.last n) = 1 / n := by simp [exA7CEAlloc]
@[simp] private lemma x7_lc {n} (j : Fin n) :
    exA7CEAlloc n (aLast n) j.castSucc = 1 / 2 := by simp [exA7CEAlloc]
@[simp] private lemma x7_ll {n} : exA7CEAlloc n (aLast n) (.last n) = 0 := by simp [exA7CEAlloc]
private lemma exA7CEAlloc_feas {n : ℕ} (hn : 2 ≤ n) :
    (∀ i, exA7CEAlloc n i ∈ nonnegOrthant (Fin (n + 1))) ∧
      ∀ j, ∑ i : Fin (n + 2), exA7CEAlloc n i j = 1 := by
  rcases nat_ge2_pos hn with ⟨hn_ge2, hn_pos⟩; refine ⟨fin_succ_succ_cases
    (fun k ↦ Fin.lastCases (by simp only [x7_el]; exact div_nonneg (by linarith) (by positivity))
      fun _ ↦ by simp only [x7_ec]; split_ifs <;> norm_num)
    (Fin.lastCases (by simp only [x7ml]; positivity) fun _ ↦ by simp)
    (Fin.lastCases (by simp) fun _ ↦ by simp),
    Fin.lastCases (by simp only [sum_fin_succ_succ, x7_el, x7ml, x7_ll, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]; field_simp [hn_pos.ne']; ring)
      fun _ ↦ by rw [sum_fin_succ_succ]; simp; norm_num⟩
/-- `(exA7CEAlloc n, exA7CEPrice n)` is a competitive equilibrium for `2 ≤ n` and `0 < ε < 1`. -/
theorem exA7_isCompetitiveEquilibrium {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (exA7Market n hn ε hε0).IsCompetitiveEquilibrium (exA7CEAlloc n) (exA7CEPrice n) := by
  rcases nat_ge2_pos hn with ⟨hn_ge2, hn_pos⟩; rcases exA7CEAlloc_feas hn with ⟨hx_nn, hx_cl⟩
  have hp : ∀ j, 0 < exA7CEPrice n j := Fin.lastCases (by simp [hn_pos]) fun _ ↦ by
    simp only [p7_c]; positivity
  refine isCompetitiveEquilibrium_iff.mpr ⟨fun j ↦ (hp j).le,
    fin_succ_succ_cases (fun k ↦ ?_) ?_ ?_, fun j ↦ (hx_cl j).le, fun j _ ↦ hx_cl j⟩
  · refine mem_demandSet_iff.mpr ⟨hx_nn _, by
      simp only [m7_b, dotProduct, Fin.sum_univ_castSucc, p7_c, x7_ec, p7_l, x7_el, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; field_simp [hn_pos.ne']
      linarith, fun y hy_nn hy_b ↦ ?_⟩
    rw [dotProduct, Fin.sum_univ_castSucc] at hy_b; set N : ℝ := (n : ℝ) ^ 2
    simp only [m7_b, m7_u, u7_e, x7_ec, x7_el, p7_c, p7_l, ↓reduceIte, min_self] at hy_b ⊢
    set t : ℝ := min (y k.castSucc) (1 / 2)
    have hb1 : (2 / (n : ℝ)) * t + (n : ℝ) * y (Fin.last n) ≤ 1 := by
      have hk := Finset.single_le_sum (f := fun j : Fin n ↦ (2 / (n : ℝ)) * y j.castSucc)
        (fun j _ ↦ mul_nonneg (by positivity) (hy_nn j.castSucc)) (Finset.mem_univ k)
      linarith [mul_le_mul_of_nonneg_left (min_le_left (y k.castSucc) (1 / 2))
        (by positivity : 0 ≤ 2 / (n : ℝ))]
    have hbn : 2 * t + N * y (Fin.last n) ≤ n := by
      linarith [mul_le_mul_of_nonneg_left hb1 hn_pos.le, show (n : ℝ) * ((2 / (n : ℝ)) * t +
        (n : ℝ) * y (.last n)) = 2 * t + N * y (.last n) by dsimp [N]; field_simp [hn_pos.ne']]
    refine (mul_le_mul_iff_of_pos_left (pow_pos hn_pos 2)).mp ?_
    rw [show N * (1 / 2 + ε * (((n : ℝ) - 1) / N)) = N / 2 + ε * ((n : ℝ) - 1) by
      dsimp [N]; field_simp [hn_pos.ne']]
    nlinarith [min_le_right (y k.castSucc) (1 / 2), show 4 ≤ N by dsimp [N]; nlinarith]
  · refine mem_demandSet_iff.mpr ⟨hx_nn _,
      by simp [dotProduct, Fin.sum_univ_castSucc, hn_pos.ne'], fun y hy_nn hy_b ↦ ?_⟩
    simp only [m7_b, m7_u, u7_m, x7ml] at hy_b ⊢
    exact (le_div_iff₀' hn_pos).mpr (le_trans (by
      rw [dotProduct]; simpa using Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hp j).le (hy_nn j)) (Finset.mem_univ (.last n))) hy_b)
  · refine mem_demandSet_iff.mpr ⟨hx_nn _, by
      simp only [m7_b, dotProduct, Fin.sum_univ_castSucc, p7_c, x7_lc, p7_l, x7_ll, mul_zero,
        add_zero]; field_simp [hn_pos.ne']; simp [hn_pos.ne'], fun y hy_nn hy_b ↦ ?_⟩
    simp only [m7_b, m7_u, u7_l, x7_lc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hy_b ⊢
    have hcost : (2 / (n : ℝ)) * ∑ j : Fin n, y j.castSucc ≤ exA7CEPrice n ⬝ᵥ y := by
      rw [dotProduct, Fin.sum_univ_castSucc]; simp only [p7_c, p7_l, ← Finset.mul_sum]
      linarith [mul_nonneg hn_pos.le (hy_nn (Fin.last n))]
    linarith [mul_le_mul_of_nonneg_left (hcost.trans hy_b) (div_pos hn_pos zero_lt_two).le,
      show ((n : ℝ) / 2) * ((2 / (n : ℝ)) * ∑ j : Fin n, y j.castSucc) =
        ∑ j : Fin n, y j.castSucc by field_simp [hn_pos.ne']]
private lemma isNonSatiable_exA7Market {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (i : Fin (n + 2)) : IsNonSatiable ((exA7Market n hn ε hε0).u i) := by
  refine fin_succ_succ_cases (fun k x hx_nn ↦ ?_) (fun x hx_nn ↦ ?_) (fun x hx_nn ↦ ?_) i
  · exact ⟨x + Pi.single (Fin.last n) 1, add_mem_nonnegOrthant hx_nn
      (single_mem_nonnegOrthant _ zero_le_one), by simp [(Fin.castSucc_lt_last k).ne, hε0]⟩
  · exact ⟨x + Pi.single (Fin.last n) 1, add_mem_nonnegOrthant hx_nn
      (single_mem_nonnegOrthant _ zero_le_one), by simp⟩
  · refine ⟨x + Pi.single (⟨0, by omega⟩ : Fin n).castSucc 1, add_mem_nonnegOrthant hx_nn
      (single_mem_nonnegOrthant _ zero_le_one), ?_⟩
    simp only [m7_u, u7_l, Pi.add_apply, Finset.sum_add_distrib, sum_castSucc_single]; linarith
/-- Every CE in `exA7Market` has price `exA7CEPrice n` and allocation `exA7CEAlloc n`, giving
agent `n` utility `1 / n`. -/
theorem exA7_ce_unique {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {x' : Fin (n + 2) → Fin (n + 1) → ℝ} {p' : Fin (n + 1) → ℝ}
    (hce : (exA7Market n hn ε hε0).IsCompetitiveEquilibrium x' p') :
    p' = exA7CEPrice n ∧ x' = exA7CEAlloc n ∧
      x' (Fin.last n).castSucc (Fin.last n) = 1 / (n : ℝ) ∧
      (exA7Market n hn ε hε0).u (Fin.last n).castSucc (x' (Fin.last n).castSucc) = 1 / n := by
  let e := aEarly n; let m := aMid n; let l := aLast n; rcases nat_ge2_pos hn with ⟨hn2, hn0⟩
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨hp_nn, hx_dem, _, hp_clear⟩
  have hbud_eq (i : Fin (n + 2)) : p' ⬝ᵥ x' i = 1 :=
    (isNonSatiable_exA7Market hn hε0 i).dotProduct_eq_of_mem_demandSet (hx_dem i)
  have hp (j : Fin (n + 1)) : 0 < p' j := lt_of_le_of_ne (hp_nn j) fun h0 ↦ by
    have hnf (i : Fin (n + 2)) := (hx_dem i).2.2 (x' i + Pi.single j (1 : ℝ))
      (add_mem_nonnegOrthant (hx_dem i).1 (single_mem_nonnegOrthant j zero_le_one))
      (by simpa [dotProduct_add, dotProduct_single, h0.symm] using (hx_dem i).2.1)
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · have hle := hnf l; simp only [m7_u, l, u7_l, Pi.add_apply, Finset.sum_add_distrib,
        sum_castSucc_single] at hle; linarith
    · exact absurd (hnf m) (by simp [m])
  have hsum_p : ∑ j : Fin (n + 1), p' j = (n : ℝ) + 2 := by
    have h1 : ∑ j : Fin (n + 1), p' j = ∑ i : Fin (n + 2), p' ⬝ᵥ x' i := by
      conv_lhs => enter [2, j]; rw [← mul_one (p' j), ← hp_clear j (hp j), Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl fun i _ ↦ hbud_eq i]; simp
  have hm0 (j : Fin n) : x' m j.castSucc = 0 := le_antisymm (demand_castSucc_le (hx_dem m) hp j
    le_rfl fun _ _ _ hlt ↦ by simpa [m] using hlt) ((hx_dem m).1 _)
  have hearly_off (k j : Fin n) (hjk : j ≠ k) : x' (e k) j.castSucc = 0 := le_antisymm
    (demand_castSucc_le (hx_dem (e k)) hp j le_rfl fun _ _ ho hlt ↦ by
      simp only [m7_u, e, u7_e, ho k hjk.symm]; nlinarith) ((hx_dem _).1 _)
  have he_le (k : Fin n) : x' (e k) k.castSucc ≤ 1 / 2 :=
    demand_castSucc_le (hx_dem (e k)) hp k (by norm_num) fun _ hr _ hlt ↦ by
      simp only [m7_u, e, u7_e, hr, min_self]
      nlinarith [min_le_right (x' (e k) k.castSucc) (1 / 2)]
  have hbud_e (k : Fin n) :
      p' k.castSucc * x' (e k) k.castSucc + p' (Fin.last n) * x' (e k) (Fin.last n) = 1 := by
    have hb := hbud_eq (e k); rw [dotProduct, Fin.sum_univ_castSucc] at hb
    rwa [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hearly_off k j hjk])
      (fun hm ↦ absurd (Finset.mem_univ k) hm)] at hb
  have hcl_e (j : Fin n) : x' (e j) j.castSucc + x' l j.castSucc = 1 := by
    have hc := hp_clear j.castSucc (hp _); rw [sum_fin_succ_succ, hm0 j, add_zero] at hc
    rwa [Finset.sum_eq_single j (fun k _ hkj ↦ hearly_off k j hkj.symm)
      (fun hm ↦ absurd (Finset.mem_univ j) hm)] at hc
  have hx_l_ge (j : Fin n) : 1 / 2 ≤ x' l j.castSucc := by linarith [hcl_e j, he_le j]
  set S := ∑ r : Fin n, x' l r.castSucc; set p0 := 1 / S; have hS_ge : (n : ℝ) / 2 ≤ S := by
    simpa [S, div_eq_mul_inv] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hx_l_ge j
  have hS_pos : 0 < S := by linarith
  have hp0_le : p0 ≤ 2 / (n : ℝ) := (div_le_div_iff₀ hS_pos hn0).mpr (by linarith)
  have hp0_le_p (j : Fin n) : p0 ≤ p' j.castSucc := (div_le_iff₀ hS_pos).mpr
    ((div_le_iff₀' (hp _)).mp (by
      simpa [l, sum_castSucc_single] using (hx_dem l).2.2
        (Pi.single j.castSucc (1 / p' j.castSucc))
        (single_mem_nonnegOrthant _ (one_div_pos.mpr (hp _)).le)
        (by rw [dotProduct_single, mul_one_div_cancel (hp _).ne']; exact le_rfl)))
  have hp_eq_p0 (j : Fin n) : p' j.castSucc = p0 := by
    have hbl := hbud_eq l; rw [dotProduct, Fin.sum_univ_castSucc] at hbl
    have hsplit : ∑ r : Fin n, (p' r.castSucc - p0) * x' l r.castSucc =
        (∑ r : Fin n, p' r.castSucc * x' l r.castSucc) - 1 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show p0 * S = 1 from one_div_mul_cancel hS_pos.ne']
    have h0 := eq_zero_of_sum_le
      (fun r (_ : r ∈ Finset.univ) ↦ mul_nonneg (sub_nonneg.mpr (hp0_le_p r)) ((hx_dem l).1 _))
      (by linarith [mul_nonneg (hp (.last n)).le ((hx_dem l).1 (.last n))]) (Finset.mem_univ j)
    nlinarith [hx_l_ge j]
  have hp_last_ge_n : (n : ℝ) ≤ p' (Fin.last n) := by
    have hsp := hsum_p; rw [Fin.sum_univ_castSucc] at hsp
    linarith [show ∑ j : Fin n, p' j.castSucc = (n : ℝ) * p0 by simp [hp_eq_p0],
      (le_div_iff₀' hn0).mp hp0_le]
  have hp0_le1 : p0 ≤ 1 := hp0_le.trans ((div_le_one hn0).mpr hn2)
  have he_half (k : Fin n) : x' (e k) k.castSucc = 1 / 2 := by
    refine le_antisymm (he_le k) ?_; by_contra hlt; push Not at hlt
    have hne := (Fin.castSucc_lt_last k).ne; let zH : Fin (n + 1) → ℝ :=
      Pi.single k.castSucc (1 / 2) + Pi.single (.last n) ((1 - p0 / 2) / p' (.last n))
    have hopt := (hx_dem (e k)).2.2 zH
      (add_mem_nonnegOrthant (single_mem_nonnegOrthant _ (by norm_num))
        (single_mem_nonnegOrthant _ (div_nonneg (by linarith) (hp _).le)))
      (by rw [dotProduct_add, dotProduct_single, dotProduct_single, hp_eq_p0 k,
            mul_div_cancel₀ _ (hp _).ne', m7_b]; linarith)
    simp only [m7_u, e, u7_e, zH, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm, add_zero, zero_add, min_self, min_eq_left (he_le k)] at hopt
    have hbk := hbud_e k; rw [hp_eq_p0 k] at hbk
    have hmul := mul_le_mul_of_nonneg_left hopt (hp (Fin.last n)).le
    rw [show p' (Fin.last n) * (1 / 2 + ε * ((1 - p0 / 2) / p' (Fin.last n))) =
        p' (Fin.last n) / 2 + ε * (1 - p0 / 2) by field_simp [(hp _).ne'],
      show p' (Fin.last n) * (x' (e k) k.castSucc + ε * x' (e k) (Fin.last n)) =
        p' (Fin.last n) * x' (e k) k.castSucc + ε * (1 - p0 * x' (e k) k.castSucc) by
        linear_combination ε * hbk] at hmul
    nlinarith [mul_lt_mul_of_pos_right (by nlinarith : ε * p0 < p' (.last n)) (sub_pos.mpr hlt)]
  have hl_half (j : Fin n) : x' l j.castSucc = 1 / 2 := by linarith [hcl_e j, he_half j]
  have hp0_eq : p0 = 2 / (n : ℝ) := by
    rw [show p0 = 1 / S by rfl, show S = n / 2 by simp [S, hl_half, div_eq_mul_inv], one_div_div]
  have hp_last_eq : p' (Fin.last n) = (n : ℝ) := by
    have hsp := hsum_p; rw [Fin.sum_univ_castSucc] at hsp
    linarith [show ∑ j : Fin n, p' j.castSucc = 2 by
      simp [hp_eq_p0, hp0_eq, mul_div_cancel₀ _ hn0.ne']]
  have hx_mid_last : x' m (Fin.last n) = 1 / (n : ℝ) := (eq_div_iff hn0.ne').mpr (by
    simpa [dotProduct, Fin.sum_univ_castSucc, hm0, hp_last_eq, mul_comm] using hbud_eq m)
  have hx_early_last (k : Fin n) : x' (e k) (Fin.last n) = ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    have hbk := hbud_e k; rw [hp_eq_p0 k, hp0_eq, he_half k, hp_last_eq] at hbk
    have h1 : (2 / (n : ℝ)) * (1 / 2) = 1 / (n : ℝ) := by ring
    have hmul : (n : ℝ) * x' (e k) (Fin.last n) = ((n : ℝ) - 1) / (n : ℝ) := by
      linarith [show 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) by field_simp [hn0.ne']]
    rw [eq_div_iff (pow_ne_zero 2 hn0.ne')]
    calc x' (e k) (Fin.last n) * (n : ℝ) ^ 2
        = (n : ℝ) * ((n : ℝ) * x' (e k) (Fin.last n)) := by ring
      _ = (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by rw [hmul]
      _ = (n : ℝ) - 1 := mul_div_cancel₀ _ hn0.ne'
  have hx_last_last : x' l (Fin.last n) = 0 := by
    have hbl := hbud_eq l; rw [dotProduct, Fin.sum_univ_castSucc, hp_last_eq] at hbl
    have hsum_l : ∑ r : Fin n, p' r.castSucc * x' l r.castSucc = 1 := by
      simp [hp_eq_p0, hp0_eq, hl_half]; field_simp [hn0.ne']
    rw [hsum_l] at hbl
    exact (mul_eq_zero.mp (by linarith : (n : ℝ) * x' l (Fin.last n) = 0)).resolve_left hn0.ne'
  have hx_eq : x' = exA7CEAlloc n := by
    ext i j; revert j
    refine fin_succ_succ_cases (fun k ↦ Fin.lastCases ?_ fun r ↦ ?_)
      (Fin.lastCases ?_ fun r ↦ ?_) (Fin.lastCases ?_ fun r ↦ ?_) i
    · rw [x7_el]; exact hx_early_last k
    · rcases eq_or_ne r k with rfl | hr
      · simpa using he_half r
      · rw [x7_ec, ite_eq_right_iff.mpr fun h ↦ absurd h hr]; exact hearly_off k r hr
    · simpa using hx_mid_last
    · rw [x7_mc]; exact hm0 r
    · rw [x7_ll]; exact hx_last_last
    · simpa using hl_half r
  exact ⟨by ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨_, rfl⟩ | rfl <;>
    simp [hp_eq_p0, hp0_eq, hp_last_eq], hx_eq, hx_mid_last, by simpa [m] using hx_mid_last⟩
/-- Existence of a maximum Nash welfare allocation in `exA7Market`. -/
theorem exA7_exists_isMaxNashWelfare {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ y, (exA7Market n hn ε hε0).IsMaxNashWelfare y :=
  exists_isMaxNashWelfare (exA7Market n hn ε hε0)
/-- For `2 ≤ n` and `0 < ε ≤ 1 / 2`, agent `n` attains exact maximum Nash welfare utility `1` in
`exA7Market` (`examples.tex:120`). -/
theorem exA7_mnw_utility_eq_one {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {y : Fin (n + 2) → Fin (n + 1) → ℝ} (hy : (exA7Market n hn ε hε0).IsMaxNashWelfare y) :
    (exA7Market n hn ε hε0).u (Fin.last n).castSucc (y (Fin.last n).castSucc) = 1 := by
  set FM := exA7Market n hn ε hε0; let e := aEarly n; let m := aMid n; let l := aLast n
  rcases nat_ge2_pos hn with ⟨hn_ge2, hn_pos⟩; rcases exA7CEAlloc_feas hn with ⟨hce_nn, hce_cl⟩
  rcases (isMaxNashWelfare_iff_isEGOptimal FM).mp hy with ⟨hy_feas, hy_pos, hy_opt⟩
  let yCand (i : Fin (n + 2)) : Fin (n + 1) → ℝ :=
    Fin.lastCases (if i = m then 1 else 0) fun r ↦ exA7CEAlloc n i r.castSucc
  have he_ne (k : Fin n) : aEarly n k ≠ m := Fin.castSucc_inj.not.mpr (Fin.castSucc_lt_last k).ne
  have hcand_le := hy_opt yCand
    ⟨fun i ↦ Fin.lastCases (by simp only [yCand, Fin.lastCases_last]; split_ifs <;> norm_num)
      fun r ↦ by simpa [yCand] using hce_nn i r.castSucc,
     Fin.lastCases (by simp [yCand]) fun r ↦ by simpa [yCand] using (hce_cl r.castSucc).le⟩
    (fin_succ_succ_cases (fun k ↦ by simp [FM, yCand, he_ne k]) (by simp [FM, yCand, m])
      (by simp only [FM, m7_u, u7_l, yCand, Fin.lastCases_castSucc, x7_lc,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity))
  have heg_cand : FM.egLogObj yCand = (n : ℝ) * Real.log (1 / 2) + Real.log ((n : ℝ) / 2) := by
    rw [egLogObj_def, sum_fin_succ_succ]; simp [FM, yCand, m, he_ne, div_eq_mul_inv]
  let t (k : Fin n) : ℝ := min (y (e k) k.castSucc) (1 / 2)
  have hlog_early (k : Fin n) : Real.log (FM.u (e k) (y (e k))) ≤
      Real.log (1 / 2) + 2 * (t k - 1 / 2) + 2 * ε * y (e k) (Fin.last n) := by
    have hle := log_le_of_le (hy_pos (e k))
      (le_of_eq (by simp only [FM, m7_u, e, u7_e, t] :
        FM.u (e k) (y (e k)) = t k + ε * y (e k) (Fin.last n)))
      (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [show (t k + ε * y (e k) (Fin.last n) - 1 / 2) / (1 / 2) =
      2 * (t k - 1 / 2) + 2 * ε * y (e k) (Fin.last n) by ring]
  have hlog_last : Real.log (FM.u l (y l)) ≤
      Real.log ((n : ℝ) / 2) - (2 / (n : ℝ)) * ∑ k : Fin n, (t k - 1 / 2) := by
    have hpair (k : Fin n) : t k + y l k.castSucc ≤ 1 := by
      have hc := hy_feas.2 k.castSucc; rw [sum_fin_succ_succ] at hc
      have hk := Finset.single_le_sum (fun j _ ↦ hy_feas.1 (e j) k.castSucc) (Finset.mem_univ k)
      linarith [min_le_left (y (e k) k.castSucc) (1 / 2), hy_feas.1 m k.castSucc]
    have hle := log_le_of_le (hy_pos l) (by
      simp only [FM, m7_u, l, u7_l]
      have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpair k
      rw [Finset.sum_add_distrib] at hs; simp at hs; linarith :
        FM.u l (y l) ≤ (n : ℝ) - ∑ k : Fin n, t k) (by positivity : 0 < (n : ℝ) / 2)
    rwa [show ((n : ℝ) - ∑ k : Fin n, t k - (n : ℝ) / 2) / ((n : ℝ) / 2) =
      -((2 / (n : ℝ)) * ∑ k : Fin n, (t k - 1 / 2)) by
      rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hn_pos.ne']; ring] at hle
  have hsum_early := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hlog_early k
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_early
  have ht_nonpos : ∑ k : Fin n, (t k - 1 / 2) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr (min_le_right _ _)
  have hterm_t : (2 - 2 / (n : ℝ)) * ∑ k : Fin n, (t k - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [(div_le_one hn_pos).mpr hn_ge2]) ht_nonpos
  have hsum_last_nonneg : 0 ≤ ∑ k : Fin n, y (e k) (Fin.last n) :=
    Finset.sum_nonneg fun k _ ↦ hy_feas.1 (e k) (Fin.last n)
  have hfeas_last : (∑ k : Fin n, y (e k) (Fin.last n)) + y m (Fin.last n) ≤ 1 := by
    have hc := hy_feas.2 (Fin.last n); rw [sum_fin_succ_succ] at hc
    linarith [hy_feas.1 l (Fin.last n)]
  have h2eps_le : 2 * ε * (∑ k : Fin n, y (e k) (Fin.last n)) ≤ ∑ k : Fin n, y (e k) (Fin.last n) :=
    mul_le_of_le_one_left hsum_last_nonneg (by linarith)
  by_contra hne
  have hlog_mid : Real.log (FM.u m (y m)) < y m (Fin.last n) - 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (hy_pos m) hne
    simpa [FM, m] using hlt
  have heg_lt : FM.egLogObj y < FM.egLogObj yCand := by
    rw [egLogObj_def, sum_fin_succ_succ, heg_cand]
    simp only [FM, m7_b, one_mul]
    have hlin : (2 : ℝ) * ∑ k : Fin n, (t k - 1 / 2) -
        (2 / (n : ℝ)) * ∑ k : Fin n, (t k - 1 / 2) =
        (2 - 2 / (n : ℝ)) * ∑ k : Fin n, (t k - 1 / 2) := by ring
    linarith [hsum_early, hlog_last, hterm_t, hfeas_last, h2eps_le, hlog_mid, hlin]
  exact not_lt_of_ge hcand_le heg_lt
/-- Maximum Nash welfare bounds `[(1 + 2 * ε) ^ (-n), 1]` for agent `n` in `exA7Market`. -/
theorem exA7_mnw_utility_bounds {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {y : Fin (n + 2) → Fin (n + 1) → ℝ} (hy : (exA7Market n hn ε hε0).IsMaxNashWelfare y) :
    (1 + 2 * ε) ^ (-(n : ℝ)) ≤
        (exA7Market n hn ε hε0).u (Fin.last n).castSucc (y (Fin.last n).castSucc) ∧
      (exA7Market n hn ε hε0).u (Fin.last n).castSucc (y (Fin.last n).castSucc) ≤ 1 := by
  rw [exA7_mnw_utility_eq_one hn hε0 hε_half hy]
  exact ⟨Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg n)),
    le_rfl⟩
/-- As `ε → 0⁺`, agent `n`'s maximum Nash welfare utility in `exA7Market` converges to `1`. -/
theorem exA7_mnw_utility_tendsto_one {n : ℕ} (hn : 2 ≤ n) {y : ℝ → Fin (n + 2) → Fin (n + 1) → ℝ}
    (hy : ∀ ε (hε0 : 0 < ε), (exA7Market n hn ε hε0).IsMaxNashWelfare (y ε)) :
    Tendsto (fun ε ↦ exA7Utility n ε (Fin.last n).castSucc (y ε (Fin.last n).castSucc))
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with ε h1 h2
  exact (exA7_mnw_utility_eq_one hn h2 h1.le (hy ε h2)).symm
/-- Converse inapproximability (`examples.tex:90`, `setting.tex:425-427`): for any constant
`C > 0`, there exists a Fisher market `exA7Market n hn ε hε0` with a unique CE `(x, p)` and a
maximum Nash welfare allocation `y` where some agent satisfies `u_i(x_i) < C * u_i(y_i)`. -/
theorem exA7_no_constant_ce_approx_of_mnw {C : ℝ} (hC : 0 < C) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε), ε < 1 ∧
      let FM := exA7Market n hn ε hε0
      FM.IsCompetitiveEquilibrium (exA7CEAlloc n) (exA7CEPrice n) ∧
        (∀ x' p', FM.IsCompetitiveEquilibrium x' p' → x' = exA7CEAlloc n ∧ p' = exA7CEPrice n) ∧
        ∃ y, FM.IsMaxNashWelfare y ∧
          ∃ i, FM.u i (exA7CEAlloc n i) < C * FM.u i (y i) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / C)
  let n : ℕ := max 2 k
  have hn : 2 ≤ n := le_max_left 2 k
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1C_lt_n : 1 / C < (n : ℝ) := hk.trans_le (by exact_mod_cast le_max_right 2 k)
  refine ⟨n, hn, 1 / 4, by norm_num, by norm_num, ?_⟩
  dsimp only
  obtain ⟨y, hy⟩ := exA7_exists_isMaxNashWelfare hn (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨exA7_isCompetitiveEquilibrium hn (by norm_num) (by norm_num),
    fun x' p' hce ↦ let h := exA7_ce_unique hn (by norm_num) (by norm_num) hce; ⟨h.2.1, h.1⟩,
    y, hy, (Fin.last n).castSucc, ?_⟩
  rw [exA7_mnw_utility_eq_one hn (by norm_num) (by norm_num) hy, mul_one]
  have hce_u : (exA7Market n hn (1 / 4) (by norm_num)).u (Fin.last n).castSucc
      (exA7CEAlloc n (Fin.last n).castSucc) = 1 / (n : ℝ) := by
    simp [exA7Market, exA7Utility, exA7CEAlloc]
  rw [hce_u, div_lt_iff₀ hn_pos]
  rwa [div_lt_iff₀ hC, mul_comm] at h1C_lt_n

end Papers.arxiv_2402_09994
