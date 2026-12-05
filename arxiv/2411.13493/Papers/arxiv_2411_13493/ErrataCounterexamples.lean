module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13493.MainTheorems

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples to Compiled-Source Discrepancies in `arXiv:2411.13493v1`

Genuine-carrier counterexamples for the four false claims in
`main-2.tex` (`arXiv:2411.13493v1`):
1. `erratum_thm31_part1_counterexample` (Thm. 3.1(1), `main-2.tex:323`): $(2, 1, 3/8)$.
2. `erratum_rStar_missing_eps_bound_counterexample` (Cor. `r_star`, `main-2.tex:1057`):
   $(\delta, \varepsilon) = (1/4, 1/2)$, $m = 1$.
3. `erratum_rmdef_sign_typo`, `erratum_rmdef_missing_reg_counterexample`,
   `erratum_rmdef_missing_slow_counterexample` (Thm. `\label{rmdef}`, `main-2.tex:1142-1144`).
4. `erratum_thm628_same_delta_counterexample` (Thm. 6.28, `main-2.tex:1377-1386`): Reed–Muller codes
   at $\delta = 1/4$ via a GEXIT derivative and mean-value argument.

See `README.md#formalization-notes` for bibliographic citations and repairs.
-/

public section
noncomputable section

open scoped BigOperators ENNReal Topology
open Filter ProbabilityTheory

namespace Papers.arxiv_2411_13493

private lemma zmod2_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

private lemma binEntBase2_quarter_bounds :
    (3 / 4 : ℝ) < binEntBase2 (1 / 4) ∧ binEntBase2 (1 / 4) < 7 / 8 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log 2 < 3 * Real.log (4 / 3) := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < (4 / 3) ^ 3)
  have h2 : 2 * Real.log (4 / 3) < Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (4 / 3 : ℝ) ^ 2 < 2)
  have h14 : Real.log (1 / 4) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h34 : Real.log (3 / 4) = -Real.log (4 / 3) := by
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [binEntBase2_eq_binEntropy_div_log_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, h14, h34, lt_div_iff₀ hlog2, div_lt_iff₀ hlog2]
  constructor <;> linarith

/-! ### 1. Counterexample to printed layer polarization inequality -/

private lemma rmLayerEntropy_top_le_one (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerEntropy m m δ h0 h1 ≤ 1 := by
  rw [rmLayerEntropy_def]
  refine (pmfCondEnt_le_logb_card _).trans_eq ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_layerSet, Nat.choose_self, pow_one,
    Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]

private lemma rmLayerEntropy_two_two_eq (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerEntropy 2 2 δ h0 h1 =
      InformationTheory.pmfEntropyBase 2
        ((bscNoisePMF (Fin 2 → ZMod 2) δ h0 h1).map fun z ↦ ∑ x : Fin 2 → ZMod 2, z x) := by
  rw [rmLayerEntropy_def, Additive.pmfCondEnt_def]; simp only [Nat.cast_ofNat]
  have hempty : layerSetGT 2 (2 : ℤ) = ∅ := by
    ext S; have : S.card ≤ 2 := by simpa using Finset.card_le_univ S
    simp only [mem_layerSetGT_iff, Finset.notMem_empty, iff_false]; omega
  have hsub : Subsingleton (↥(layerSetGT 2 (2 : ℤ)) → ZMod 2) :=
    ⟨fun _ _ ↦ funext fun s ↦ absurd (hempty ▸ s.2) (Finset.notMem_empty s.1)⟩
  set μ := (rmNoisePMF 2 δ h0 h1).map fun w ↦
    (projFull (layerSet 2 2) w, projFull (layerSetGT 2 (2 : ℤ)) w)
  have hsnd_pure : μ.map Prod.snd = PMF.pure 0 := by
    ext x; obtain rfl : x = 0 := Subsingleton.elim x 0
    have htsum := (μ.map Prod.snd).tsum_coe
    rw [tsum_eq_single (0 : ↥(layerSetGT 2 (2 : ℤ)) → ZMod 2)
      (fun y hy ↦ absurd (Subsingleton.elim y 0) hy)] at htsum; rw [htsum, PMF.pure_apply_self]
  rw [hsnd_pure, InformationTheory.pmfEntropyBase_pure, sub_zero]
  let e : (↥(layerSet 2 2) → ZMod 2) × (↥(layerSetGT 2 (2 : ℤ)) → ZMod 2) ≃ ZMod 2 :=
    { toFun := fun p ↦ p.1 ⟨Finset.univ, by simp⟩, invFun := fun b ↦ (fun _ ↦ b, 0)
      left_inv := fun p ↦ Prod.ext (funext fun s ↦ congrArg p.1 (Subtype.ext
        (Finset.eq_univ_of_card s.1 (by simpa using mem_layerSet_iff.mp s.2)).symm))
        (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }
  rw [← Additive.pmfEntropyBase_two_map_of_injective _ e.injective]
  dsimp only [μ]; rw [rmNoisePMF_def, PMF.map_comp, PMF.map_comp]
  congr 2; funext z; dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]; rw [projFull_apply]
  have hmon : ∀ S : Finset (Fin 2),
      (∑ x : Fin 2 → ZMod 2, ∏ i ∈ S, x i) = if S = Finset.univ then 1 else 0 := by decide
  have hsum : ∑ x : Fin 2 → ZMod 2, rmEncoder 2 ((rmEncoder 2).symm z) x =
      (rmEncoder 2).symm z Finset.univ := by
    simp_rw [rmEncoder_apply, monomialEval_def]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.mul_sum, hmon S],
      Finset.sum_eq_single Finset.univ (fun S _ hS ↦ by simp [hS]) (by simp)]; simp
  rw [LinearEquiv.apply_symm_apply] at hsum; exact hsum.symm

private lemma bscNoisePMF_fin2_sum_three_eighths :
    ((bscNoisePMF (Fin 2 → ZMod 2) (3 / 8) (by norm_num) (by norm_num)).map
      fun z ↦ ∑ x : Fin 2 → ZMod 2, z x) =
      bernoulliZMod2 (255 / 512) (by norm_num) (by norm_num) := by
  let x₀ : Fin 2 → ZMod 2 := ![0, 0]; let x₁ : Fin 2 → ZMod 2 := ![0, 1]
  let x₂ : Fin 2 → ZMod 2 := ![1, 0]; let x₃ : Fin 2 → ZMod 2 := ![1, 1]
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {x₀, x₁, x₂, x₃} := by decide
  have hnd : x₀ ∉ ({x₁, x₂, x₃} : Finset _) ∧ x₁ ∉ ({x₂, x₃} : Finset _) ∧
      x₂ ∉ ({x₃} : Finset _) := by decide
  have hsum4 : ∀ f : (Fin 2 → ZMod 2) → ZMod 2, ∑ x, f x = f x₀ + f x₁ + f x₂ + f x₃ := fun f ↦ by
    rw [huniv, Finset.sum_insert hnd.1, Finset.sum_insert hnd.2.1, Finset.sum_insert hnd.2.2,
      Finset.sum_singleton]; ring
  have hprod4 : ∀ f : (Fin 2 → ZMod 2) → ℝ, ∏ x, f x = f x₀ * f x₁ * f x₂ * f x₃ := fun f ↦ by
    rw [huniv, Finset.prod_insert hnd.1, Finset.prod_insert hnd.2.1, Finset.prod_insert hnd.2.2,
      Finset.prod_singleton]; ring
  let e4 : ((Fin 2 → ZMod 2) → ZMod 2) ≃ ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :=
    { toFun := fun z ↦ ((z x₀, z x₁), (z x₂, z x₃))
      invFun := fun p x ↦ if x 0 = 0 then (if x 1 = 0 then p.1.1 else p.1.2)
        else (if x 1 = 0 then p.2.1 else p.2.2)
      left_inv := fun z ↦ funext fun x ↦ by
        rcases (by simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({x₀, x₁, x₂, x₃} : Finset _)) :
          x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) with rfl | rfl | rfl | rfl <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ a : ZMod 2, f a = f 0 + f 1 := Fin.sum_univ_two
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext b; refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, bscNoisePMF_apply, ENNReal.toReal_prod,
    hsum4, hprod4]
  rw [← e4.symm.sum_comp, Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  have he4 : ∀ a c d g : ZMod 2, e4.symm ((a, c), (d, g)) x₀ = a ∧ e4.symm ((a, c), (d, g)) x₁ = c ∧
      e4.symm ((a, c), (d, g)) x₂ = d ∧ e4.symm ((a, c), (d, g)) x₃ = g :=
    fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  simp_rw [(he4 _ _ _ _).1, (he4 _ _ _ _).2.1, (he4 _ _ _ _).2.2.1, (he4 _ _ _ _).2.2.2, hsum2]
  rcases zmod2_cases b with rfl | rfl <;>
    simp only [add_zero, zero_add, h11, one_ne_zero, zero_ne_one, ↓reduceIte,
      bernoulliZMod2_toReal_zero, bernoulliZMod2_toReal_one] <;> norm_num

/-- Counterexample refuting the printed layer polarization inequality with
$\binom{m}{r} - f_{m, r+1}$ in place of $\binom{m}{r+1} - f_{m, r+1}$ at the interior BSC
parameter $(m, r, \delta) = (2, 1, 3/8)$ with $\delta \in [0, 1/2)$. -/
theorem erratum_thm31_part1_counterexample :
    let δ : ℝ := 3 / 8
    let h0 : 0 ≤ δ := by norm_num
    let h1 : δ ≤ 1 := by norm_num
    (0 ≤ δ ∧ δ < 1 / 2) ∧
    ¬ (rmLayerCumEntropy 3 ((1 + 1 : ℕ) : ℤ) δ h0 h1 ≤
        rmLayerCumEntropy 2 ((1 + 1 : ℕ) : ℤ) δ h0 h1 +
          rmLayerCumEntropy 2 (1 : ℤ) δ h0 h1 -
          (1 / 140 : ℝ) *
            min (rmLayerEntropy 2 (1 + 1) δ h0 h1)
              ((Nat.choose 2 1 : ℝ) - rmLayerEntropy 2 (1 + 1) δ h0 h1)) := by
  dsimp only; refine ⟨by norm_num, ?_⟩
  have h0 : 0 ≤ (3 / 8 : ℝ) := by norm_num
  have h1 : (3 / 8 : ℝ) ≤ 1 := by norm_num
  have ha22 := rmLayerCumEntropy_ge (m := 2) (r := 2) (δ := 3 / 8) (h0 := h0) (h1 := h1) le_rfl
  have ha21 := rmLayerCumEntropy_sub 2 2 (3 / 8) h0 h1
  have ha33 := rmLayerCumEntropy_ge (m := 3) (r := 3) (δ := 3 / 8) (h0 := h0) (h1 := h1) le_rfl
  have ha32 := rmLayerCumEntropy_sub 3 3 (3 / 8) h0 h1
  norm_num at ha22 ha21 ha33 ha32
  have hf22_ge : (32767 / 32768 : ℝ) ≤ rmLayerEntropy 2 2 (3 / 8) h0 h1 := by
    rw [rmLayerEntropy_two_two_eq, bscNoisePMF_fin2_sum_three_eighths,
      pmfEntropyBase_bernoulliZMod2]
    set p : ℝ := 255 / 512
    have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at hlog2
    have hnum : p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ≤ 1 / 65536 :=
      (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num [p]))
          (by norm_num [p])) (mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (by norm_num [p])) (by norm_num [p]))).trans_eq
        (by norm_num [p])
    have hid : 1 - binEntBase2 p =
        (p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))) / Real.log 2 := by
      rw [binEntBase2_eq_binEntropy_div_log_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        Real.log_mul (by norm_num) (by norm_num [p]), Real.log_mul (by norm_num) (by norm_num [p])]
      simp only [Real.negMulLog_def]; field_simp; ring
    linarith [(div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith :
      p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ≤ 1 / 32768 * Real.log 2)]
  intro hbad; norm_num [Nat.choose] at hbad
  rw [min_eq_left (by linarith [rmLayerEntropy_top_le_one 2 (3 / 8) h0 h1])] at hbad
  linarith [rmLayerEntropy_top_le_one 3 (3 / 8) h0 h1]

/-! ### 2. Counterexample to layer threshold corollary without $\varepsilon < 1 - H(\delta)$ -/

/-- Counterexample showing that omitting $\varepsilon < 1 - H(\delta)$ in the layer-threshold
corollary fails at $\delta = 1/4$ and $\varepsilon = 1/2$: both the Gaussian quantile argument
$1 - H(1/4)/(1 - \varepsilon)$ is negative and at $m = 1$ every layer $r \in \{0, 1\}$ satisfies
$f^{\mathrm{avg}}_{1, r} > 1/2 = 1 - \varepsilon$, leaving the threshold set empty. -/
theorem erratum_rStar_missing_eps_bound_counterexample :
    let δ : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let h0 : 0 ≤ δ := by norm_num
    let h1 : δ ≤ 1 := by norm_num
    let a : ℕ → ℤ → ℝ := fun m r ↦ rmLayerCumEntropy m r δ h0 h1
    1 - binEntBase2 δ / (1 - ε) < 0 ∧
      ∀ r ≤ 1, ¬ (layerAvg a 1 r < 1 - ε) := by
  dsimp only; have hH := binEntBase2_quarter_bounds.1; refine ⟨by norm_num; linarith, ?_⟩
  have h0 : 0 ≤ (1 / 4 : ℝ) := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have ha11 := rmLayerCumEntropy_ge (m := 1) (r := 1) (δ := 1 / 4) (h0 := h0) (h1 := h1) le_rfl
  have hsub := rmLayerCumEntropy_sub 1 1 (1 / 4) h0 h1; norm_num at ha11 hsub
  have h0_gt : (1 / 2 : ℝ) < rmLayerAvgEntropy 1 0 (1 / 4) h0 h1 := by
    rw [rmLayerAvgEntropy_def, rmLayerCumEntropy_sub, Nat.cast_zero,
      rmLayerCumEntropy_neg (m := 1) (r := (0 : ℤ) - 1) (by norm_num), sub_zero,
      Nat.choose_zero_right, Nat.cast_one, div_one]
    linarith [rmLayerEntropy_top_le_one 1 (1 / 4) h0 h1]
  have h1_gt := h0_gt.trans_le (layer_monotonicity 1 0 (by norm_num) (1 / 4) h0 h1).2
  intro r hr; rw [layerAvg_def, ← rmLayerCumEntropy_sub, ← rmLayerAvgEntropy_def]
  interval_cases r <;> linarith

/-! ### 3. Counterexamples to literal martingale polarization theorem -/

private lemma binomSumLE_succ_eq (m : ℕ) (r : ℤ) :
    binomSumLE (m + 1) r = binomSumLE m r + binomSumLE m (r - 1) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [binomSumLE_of_neg (m + 1) hr, binomSumLE_of_neg m hr, binomSumLE_of_neg m (by omega)]
  · lift r to ℕ using hr
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_sub, binomSumLE_of_neg m (by norm_num : (-1 : ℤ) < 0), add_zero,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, binomSumLE_natCast, binomSumLE_natCast]; simp
    | succ k =>
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, binomSumLE_natCast,
        binomSumLE_natCast, binomSumLE_natCast, Finset.sum_range_succ' (Nat.choose (m + 1)),
        Finset.sum_range_succ' (Nat.choose m)]
      simp_rw [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right,
        Nat.succ_eq_add_one]; omega

private lemma prod_binomSumLE_props {Δ : ℕ → ℝ} (hΔ : ∀ m, 0 < Δ m ∧ Δ m < 1) :
    let a : ℕ → ℤ → ℝ := fun m r ↦ (∏ k ∈ Finset.range m, (1 - Δ k)) * (binomSumLE m r : ℝ)
    (∀ m (r : ℤ), 0 ≤ a m r ∧ a m r ≤ binomSumLE m r) ∧ (∀ m (r : ℤ), a m (r - 1) ≤ a m r) ∧
    (∀ m (r : ℤ), a (m + 1) r ≤ a m r + a m (r - 1)) ∧
    (∀ m (r : ℤ), a (m + 1) r ≤ (1 - Δ m) * a m r + (1 + Δ m) * a m (r - 1)) := by
  intro a
  have hP : ∀ m, 0 < ∏ k ∈ Finset.range m, (1 - Δ k) := fun m ↦
    Finset.prod_pos fun k _ ↦ by linarith [(hΔ k).2]
  have hP1 : ∀ m, ∏ k ∈ Finset.range m, (1 - Δ k) ≤ 1 := fun m ↦
    Finset.prod_le_one₀ (fun k _ ↦ by linarith [(hΔ k).2]) (fun k _ ↦ by linarith [(hΔ k).1])
  refine ⟨fun m r ↦ ⟨mul_nonneg (hP m).le (Nat.cast_nonneg _),
      mul_le_of_le_one_left (Nat.cast_nonneg _) (hP1 m)⟩,
    fun m r ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (binomSumLE_mono m (by omega))) (hP m).le,
    fun m r ↦ ?_, fun m r ↦ ?_⟩ <;>
  · dsimp only [a]; rw [Finset.prod_range_succ, binomSumLE_succ_eq, Nat.cast_add]
    nlinarith [(hΔ m).1, mul_nonneg (hP m).le (Nat.cast_nonneg (α := ℝ) (binomSumLE m r)),
      mul_nonneg (hP m).le (Nat.cast_nonneg (α := ℝ) (binomSumLE m (r - 1)))]

private lemma not_ev_rmdef_of_freq {Δ : ℕ → ℝ} (hΔ : ∀ m, 0 < Δ m ∧ Δ m < 1)
    (hfreq : ∀ (p₀ c : ℝ), 0 < p₀ → 0 < c → ∀ N : ℕ, ∃ m ≥ N,
      (2 : ℝ) ^ (-c * (-Real.log (1 - Δ m)) * Real.sqrt m) <
        (∏ k ∈ Finset.range m, (1 - Δ k)) * (p₀ / 2)) :
    ∀ Hδ ε ω : ℝ, 0 < Hδ → ε < 1 - Hδ → 0 < ω → ∀ c > 0,
      ¬ ∀ᶠ m : ℕ in atTop,
        (∏ k ∈ Finset.range m, (1 - Δ k)) *
            (binomSumLE m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * Real.sqrt m⌋ : ℝ) ≤
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-c * (-Real.log (1 - Δ m)) * Real.sqrt m) := by
  intro Hδ ε ω _ _ _ c hc hev
  set C : ℝ := cStar Hδ ε - ω; set p₀ : ℝ := cdf (gaussianReal 0 1) (2 * C)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and ((tendsto_binomFracLE_floor C).eventually
    (Ici_mem_nhds (by linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (2 * C)] :
      p₀ / 2 < p₀))))
  obtain ⟨m, hmN, hlt⟩ := hfreq p₀ c (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _) hc N
  obtain ⟨hbound, hbf⟩ := hN m hmN
  have hdiv : (∏ k ∈ Finset.range m, (1 - Δ k)) * binomFracLE m ⌊(m : ℝ) / 2 + C * Real.sqrt m⌋ ≤
      (2 : ℝ) ^ (-c * (-Real.log (1 - Δ m)) * Real.sqrt m) := by
    rw [binomFracLE_def, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
      mul_comm _ ((2 : ℝ) ^ m)]; exact hbound
  linarith [mul_le_mul_of_nonneg_left hbf
    (Finset.prod_nonneg fun k _ ↦ by linarith [(hΔ k).2] : 0 ≤ ∏ k ∈ Finset.range m, (1 - Δ k))]

private lemma prod_one_sub_inv_sq (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 - 1 / ((k : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]; push_cast
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]; ring

/-- Sign error in the literal martingale polarization exponent: whenever $0 < \Delta < 1$,
$c > 0$, and $m \ge 1$, we have $\log(1 - \Delta) < 0$ and consequently
$2^m < 2^m \cdot 2^{-c \log(1 - \Delta)\sqrt{m}}$. -/
theorem erratum_rmdef_sign_typo {Δ c : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m) :
    Real.log (1 - Δ) < 0 ∧
      (2 : ℝ) ^ m < (2 : ℝ) ^ m * (2 : ℝ) ^ (-c * Real.log (1 - Δ) * Real.sqrt m) := by
  have hlog : Real.log (1 - Δ) < 0 := Real.log_neg (by linarith) (by linarith)
  have hexp : 0 < -c * Real.log (1 - Δ) * Real.sqrt m :=
    mul_pos (by nlinarith) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  refine ⟨hlog, ?_⟩
  nlinarith [Real.one_lt_rpow one_lt_two hexp, show (0 : ℝ) < (2 : ℝ) ^ m by positivity]

/-- Counterexample showing that without local regularity on $\Delta_m$, the repaired martingale
polarization bound fails even when $\Delta_m \in (0, 1)$, $(-\log(1 - \Delta_m)) / \sqrt{m} \to 0$,
and all four sequence hypotheses hold globally. -/
theorem erratum_rmdef_missing_reg_counterexample :
    ∃ (Δ : ℕ → ℝ) (a : ℕ → ℤ → ℝ),
      (∀ m, 0 < Δ m ∧ Δ m < 1) ∧
      Tendsto (fun m : ℕ ↦ (-Real.log (1 - Δ m)) / Real.sqrt m) atTop (𝓝 0) ∧
      (∀ m (r : ℤ), 0 ≤ a m r ∧ a m r ≤ binomSumLE m r) ∧
      (∀ m (r : ℤ), a m (r - 1) ≤ a m r) ∧
      (∀ m (r : ℤ), a (m + 1) r ≤ a m r + a m (r - 1)) ∧
      (∀ m (r : ℤ), a (m + 1) r ≤ (1 - Δ m) * a m r + (1 + Δ m) * a m (r - 1)) ∧
      (∀ Hδ ε ω : ℝ, 0 < Hδ → ε < 1 - Hδ → 0 < ω → ∀ c > 0,
        ¬ ∀ᶠ m : ℕ in atTop,
          a m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * Real.sqrt m⌋ ≤
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-c * (-Real.log (1 - Δ m)) * Real.sqrt m)) := by
  classical
  let isPow2 : ℕ → Prop := fun m ↦ ∃ k ≥ 1, m = 2 ^ k
  let Δ : ℕ → ℝ := fun m ↦ if isPow2 m then (1 / 2 : ℝ) else 1 / ((m : ℝ) + 2) ^ 2
  let a : ℕ → ℤ → ℝ := fun m r ↦ (∏ k ∈ Finset.range m, (1 - Δ k)) * (binomSumLE m r : ℝ)
  have hΔ_half : ∀ m, Δ m ≤ 1 / 2 := fun m ↦ by
    dsimp only [Δ]; split_ifs
    · exact le_rfl
    · rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hΔ : ∀ m, 0 < Δ m ∧ Δ m < 1 := fun m ↦ ⟨by dsimp only [Δ]; split_ifs <;> positivity,
    (hΔ_half m).trans_lt (by norm_num)⟩
  have hprops := prod_binomSumLE_props hΔ
  have hslow : Tendsto (fun m : ℕ ↦ (-Real.log (1 - Δ m)) / Real.sqrt m) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ div_nonneg (neg_nonneg.mpr (Real.log_neg (by linarith [(hΔ m).2])
        (by linarith [(hΔ m).1])).le) (Real.sqrt_nonneg m))
      (fun m ↦ div_le_div_of_nonneg_right (by
        have h := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - Δ m by linarith [hΔ_half m])
        rw [one_div, Real.log_inv] at h; linarith) (Real.sqrt_nonneg m))
      (tendsto_const_div_sqrt (Real.log 2))
  refine ⟨Δ, a, hΔ, hslow, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2,
    not_ev_rmdef_of_freq hΔ fun p₀ c hp₀ hc N ↦ ?_⟩
  have hprod_lb : ∀ K : ℕ, 1 / (2 * (2 : ℝ) ^ K) ≤ ∏ k ∈ Finset.range (2 ^ K), (1 - Δ k) := by
    intro K
    have hcard : ((Finset.range (2 ^ K)).filter isPow2).card ≤ K :=
      (Finset.card_le_card (t := (Finset.range K).image (fun j ↦ 2 ^ j)) fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkr, j, _, rfl⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        by_contra hge; push Not at hge
        exact absurd (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge)
          (not_le.mpr (Finset.mem_range.mp hkr))).trans (Finset.card_image_le.trans (by simp))
    have h1 : (1 / 2 : ℝ) ^ K ≤
        ∏ k ∈ Finset.range (2 ^ K), if isPow2 k then (1 / 2 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    have h2 : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range (2 ^ K), (1 - 1 / ((k : ℝ) + 2) ^ 2) := by
      rw [prod_one_sub_inv_sq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    refine (le_of_eq (by rw [one_div_pow]; ring)).trans ((mul_le_mul h1 h2 (by norm_num)
      (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)).trans ?_)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (by split_ifs <;> norm_num) (by
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]))
      fun k _ ↦ by
        dsimp only [Δ]; split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) ^ 2 by positivity]
  set α : ℝ := c * Real.log 2; have hα : 0 < α := mul_pos hc (Real.log_pos one_lt_two)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (N : ℝ) 2) (max (1 + 6 / α) (4 / p₀)))
  rcases max_lt_iff.mp hn with ⟨h1l, h1r⟩; rcases max_lt_iff.mp h1r with ⟨hn_α, hn_p⟩
  have hn_2 : 2 ≤ n := by exact_mod_cast ((le_max_right _ _).trans_lt h1l).le
  set m : ℕ := 2 ^ (2 * n)
  refine ⟨m, (by exact_mod_cast ((le_max_left _ _).trans_lt h1l).le : N ≤ n).trans
    ((Nat.le_mul_of_pos_left n (by norm_num)).trans Nat.lt_two_pow_self.le), ?_⟩
  have hchoose : ((n : ℝ) * ((n : ℝ) - 1)) / 2 ≤ (2 : ℝ) ^ n := by
    have hcast : (Nat.choose n 2 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : 2 < n + 1))).trans_eq (Nat.sum_range_choose n)
    rwa [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat] at hcast
  have hexp_le : (2 * (n : ℝ)) + (-α * (2 : ℝ) ^ n) ≤ -(n : ℝ) := by
    have := (div_lt_iff₀ hα).mp (show 6 / α < (n : ℝ) - 1 by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt1 : (2 : ℝ) ^ (-(n : ℝ)) < p₀ / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      inv_lt_comm₀ (by positivity) (by positivity), show (p₀ / 4)⁻¹ = 4 / p₀ by field_simp]
    exact hn_p.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n))
  have hlt2 : (2 : ℝ) ^ (-α * (2 : ℝ) ^ n) < p₀ / (4 * (2 : ℝ) ^ (2 * n)) := by
    rw [lt_div_iff₀ (by positivity),
      show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * (n : ℝ)) by rw [← Real.rpow_natCast]; push_cast; rfl,
      show (2 : ℝ) ^ (-α * (2 : ℝ) ^ n) * (4 * (2 : ℝ) ^ (2 * (n : ℝ))) =
        4 * ((2 : ℝ) ^ (2 * (n : ℝ)) * (2 : ℝ) ^ (-α * (2 : ℝ) ^ n)) by ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le]
  rw [show -Real.log (1 - Δ m) = Real.log 2 by
      rw [show Δ m = 1 / 2 from ite_eq_left ⟨2 * n, by omega, rfl⟩,
        show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg],
    show Real.sqrt (m : ℝ) = (2 : ℝ) ^ n by
      rw [show (m : ℝ) = ((2 : ℝ) ^ n) ^ 2 by dsimp only [m]; push_cast; rw [← pow_mul, mul_comm],
        Real.sqrt_sq (by positivity)],
    show -c * Real.log 2 * (2 : ℝ) ^ n = -α * (2 : ℝ) ^ n by dsimp only [α]; ring]
  exact hlt2.trans_le ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (hprod_lb (2 * n))
    (by positivity)))

/-- Counterexample showing that without the slow-growth hypothesis
$(-\log(1 - \Delta_m)) / \sqrt{m} \to 0$, the repaired martingale polarization bound fails even
when $\Delta_m \in [1/2, 1)$ and all four sequence hypotheses hold globally. -/
theorem erratum_rmdef_missing_slow_counterexample :
    ∃ (Δ : ℕ → ℝ) (a : ℕ → ℤ → ℝ),
      (∀ m, 1 / 2 ≤ Δ m ∧ Δ m < 1) ∧
      (∀ m (r : ℤ), 0 ≤ a m r ∧ a m r ≤ binomSumLE m r) ∧
      (∀ m (r : ℤ), a m (r - 1) ≤ a m r) ∧
      (∀ m (r : ℤ), a (m + 1) r ≤ a m r + a m (r - 1)) ∧
      (∀ m (r : ℤ), a (m + 1) r ≤ (1 - Δ m) * a m r + (1 + Δ m) * a m (r - 1)) ∧
      (∀ Hδ ε ω : ℝ, 0 < Hδ → ε < 1 - Hδ → 0 < ω → ∀ c > 0,
        ¬ ∀ᶠ m : ℕ in atTop,
          a m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * Real.sqrt m⌋ ≤
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-c * (-Real.log (1 - Δ m)) * Real.sqrt m)) := by
  let Δ : ℕ → ℝ := fun m ↦ 1 - (2 : ℝ) ^ (-(2 ^ m : ℤ))
  let a : ℕ → ℤ → ℝ := fun m r ↦ (∏ k ∈ Finset.range m, (1 - Δ k)) * (binomSumLE m r : ℝ)
  have hΔ_half : ∀ m, 1 / 2 ≤ Δ m ∧ Δ m < 1 := fun m ↦ by
    have hle : (2 : ℝ) ^ (-(2 ^ m : ℤ)) ≤ 1 / 2 := by
      rw [zpow_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
      rw [show (2 ^ m : ℤ) = ((2 ^ m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.one_le_two_pow (n := m))
    exact ⟨by dsimp only [Δ]; linarith,
      by dsimp only [Δ]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(2 ^ m : ℤ))]⟩
  have hΔ : ∀ m, 0 < Δ m ∧ Δ m < 1 := fun m ↦ ⟨by linarith [(hΔ_half m).1], (hΔ_half m).2⟩
  have hprops := prod_binomSumLE_props hΔ
  have hprod : ∀ m, ∏ k ∈ Finset.range m, (1 - Δ k) = (2 : ℝ) ^ (-((2 ^ m : ℤ) - 1)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, show 1 - Δ m = (2 : ℝ) ^ (-(2 ^ m : ℤ)) by simp [Δ],
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  refine ⟨Δ, a, hΔ_half, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2,
    not_ev_rmdef_of_freq hΔ fun p₀ c hp₀ hc N ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (N : ℝ) (2 / p₀)) ((2 / (c * Real.log 2)) ^ 2))
  refine ⟨m, by exact_mod_cast ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hm)).le, ?_⟩
  have hm_p : 2 / p₀ < (m : ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hm)
  have hcsq : 2 ≤ c * Real.log 2 * Real.sqrt m := by
    linarith [(div_le_iff₀ (mul_pos hc (Real.log_pos one_lt_two))).mp
      ((Real.le_sqrt (by positivity) (Nat.cast_nonneg m)).mpr ((le_max_right _ _).trans_lt hm).le)]
  have hrhs : (2 : ℝ) ^ (-c * (-Real.log (1 - Δ m)) * Real.sqrt m) ≤
      (2 : ℝ) ^ (-(2 : ℝ) ^ m) * (2 : ℝ) ^ (-(2 : ℝ) ^ m) := by
    rw [show -Real.log (1 - Δ m) = (2 : ℝ) ^ m * Real.log 2 by
        rw [show 1 - Δ m = (2 : ℝ) ^ (-(2 ^ m : ℤ)) by simp [Δ], Real.log_zpow]; push_cast; ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [show -c * ((2 : ℝ) ^ m * Real.log 2) * Real.sqrt m =
      -(c * Real.log 2 * Real.sqrt m) * (2 : ℝ) ^ m by ring]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hlt : (2 : ℝ) ^ (-(2 : ℝ) ^ m) < p₀ / 2 := by
    rw [show -(2 : ℝ) ^ m = -((2 ^ m : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      inv_lt_comm₀ (by positivity) (by positivity), show (p₀ / 2)⁻¹ = 2 / p₀ by field_simp]
    exact hm_p.trans (by exact_mod_cast
      (Nat.lt_two_pow_self (n := m)).trans (Nat.lt_two_pow_self (n := 2 ^ m)))
  exact hrhs.trans_lt ((mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos (by norm_num) _)).trans_le
    (mul_le_mul_of_nonneg_right (by
      rw [hprod m, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)) (by positivity)))

/-! ### 4. Genuine-carrier counterexample to same-$\delta$ bit-error bound -/

section Gexit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def bscWt (t : ℝ) (z : ι → ZMod 2) : ℝ := ∏ i : ι, if z i = 1 then t else 1 - t

private def outProb (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : ℝ) (y : ι → ZMod 2) : ℝ :=
  ∑ x : ι → ZMod 2, (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * bscWt t (x + y)

private def outEntReal (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : ℝ) : ℝ :=
  ∑ y : ι → ZMod 2, Real.negMulLog (outProb C t y)

private def coordPart (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : ℝ) (j : ι) (b : ZMod 2)
    (y : ι → ZMod 2) : ℝ :=
  ∑ x : ι → ZMod 2, if x j = b then (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal *
    ∏ i ∈ Finset.univ.erase j, if x i + y i = 1 then t else 1 - t else 0

private def gexitTerm (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : ℝ) (j : ι)
    (y : ι → ZMod 2) : ℝ :=
  (coordPart C t j 0 y - coordPart C t j 1 y) *
    Real.log (((1 - t) * coordPart C t j 0 y + t * coordPart C t j 1 y) /
      (t * coordPart C t j 0 y + (1 - t) * coordPart C t j 1 y))

private def outEntRealDeriv (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : ℝ) : ℝ :=
  ∑ j : ι, ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0), gexitTerm C t j y

private lemma sum_zmod2_coord_split (j : ι) (f : (ι → ZMod 2) → ℝ) :
    ∑ y : ι → ZMod 2, f y =
      ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0),
        (f y + f (Function.update y j 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ι → ZMod 2 ↦ y j = 0) f,
    Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_bij (fun y _ ↦ Function.update y j 0) (fun _ _ ↦ by simp)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; rw [(zmod2_cases (y₁ i)).resolve_left (Finset.mem_filter.mp hy₁).2,
          (zmod2_cases (y₂ i)).resolve_left (Finset.mem_filter.mp hy₂).2]
      · simpa [Function.update_of_ne hi] using congrFun heq i)
    (fun y hy ↦ ⟨Function.update y j 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      funext fun i ↦ by by_cases hi : i = j <;> simp [hi, (Finset.mem_filter.mp hy).2]⟩)
    (fun y hy ↦ congrArg f (funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp [(zmod2_cases (y i)).resolve_left (Finset.mem_filter.mp hy).2]
      · simp [Function.update_of_ne hi])))

private lemma log_ratio_ge_two_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2 * (u - v) ^ 2 / (u + v) ≤ (u - v) * Real.log (u / v) := by
  have haux : ∀ a b : ℝ, 0 < b → b ≤ a →
      2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := fun a b hb hba ↦ by
    set s : ℝ := (a - b) / (a + b)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlog_ge : 2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
      let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
      have hg_ge : 0 ≤ g s := by
        rcases eq_or_lt_of_le hs0 with h0 | hs_pos
        · rw [← h0]; simp [g]
        · have hd : ∀ x ∈ Set.Icc 0 s, HasDerivAt g (1 / (1 + x) + 1 / (1 - x) - 2) x :=
            fun x hx ↦ ((((((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).log
              (by linarith [hx.1])).fun_sub (((hasDerivAt_const x (1 : ℝ)).fun_sub
              (hasDerivAt_id' x)).log (by linarith [hx.2]))).fun_sub
              ((hasDerivAt_id' x).const_mul (2 : ℝ))).congr_deriv (by ring))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hs_pos
            (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
            (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
          have hnn : 0 ≤ 1 / (1 + c) + 1 / (1 - c) - 2 := by
            rw [show 1 / (1 + c) + 1 / (1 - c) - 2 = 2 * c ^ 2 / ((1 + c) * (1 - c)) by
              field_simp [show 1 + c ≠ 0 by linarith [hc.1],
                show 1 - c ≠ 0 by linarith [hc.2]]; ring]
            exact div_nonneg (by positivity) (mul_pos (by linarith [hc.1]) (by linarith [hc.2])).le
          rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at hslope
          linarith [(le_div_iff₀ hs_pos).mp (hslope ▸ hnn)]
      rw [Real.log_div (by linarith) (by linarith)]; dsimp only [g] at hg_ge; linarith
    rw [show (1 + s) / (1 - s) = a / b by
      dsimp only [s]; field_simp [show a + b ≠ 0 by linarith, hb.ne']; ring] at hlog_ge
    exact (le_of_eq (by dsimp only [s]; ring)).trans
      (mul_le_mul_of_nonneg_left hlog_ge (by linarith))
  rcases le_total v u with h | h
  · exact haux u v hv h
  · have := haux v u hu h
    rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring, add_comm v u,
      show v / u = (u / v)⁻¹ by field_simp, Real.log_inv] at this; linarith

private lemma pointwise_gexit_bitError {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    0 ≤ (a - b) * Real.log (((1 - t) * a + t * b) / (t * a + (1 - t) * b)) ∧
    t * (a + b) - (t / (2 * (1 - 2 * t) ^ 3)) *
        ((a - b) * Real.log (((1 - t) * a + t * b) / (t * a + (1 - t) * b))) ≤
      min ((1 - t) * a) (t * b) + min (t * a) ((1 - t) * b) := by
  set u : ℝ := (1 - t) * a + t * b; set v : ℝ := t * a + (1 - t) * b
  have h12 : 0 < 1 - 2 * t := by linarith
  have hlog := log_ratio_ge_two_mul (u := u) (v := v)
    (by dsimp only [u]; nlinarith) (by dsimp only [v]; nlinarith)
  rw [show u - v = (1 - 2 * t) * (a - b) by dsimp only [u, v]; ring,
    show u + v = a + b by dsimp only [u, v]; ring] at hlog
  have h1 : 2 * (1 - 2 * t) * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (u / v) :=
    le_of_mul_le_mul_left ((le_of_eq (by ring)).trans (hlog.trans (le_of_eq (by ring)))) h12
  refine ⟨le_trans (by positivity) h1, ?_⟩
  have hmin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y → y ≤ x →
      t * (x + y) - (t / (1 - 2 * t) ^ 2) * ((x - y) ^ 2 / (x + y)) ≤
        min ((1 - t) * x) (t * y) + min (t * x) ((1 - t) * y) := fun x y hx hy hxy hyx ↦ by
    rw [min_eq_right (show t * y ≤ (1 - t) * x by nlinarith)]
    rcases le_or_gt (t * x) ((1 - t) * y) with hle | hgt
    · rw [min_eq_left hle]
      have : 0 ≤ (t / (1 - 2 * t) ^ 2) * ((x - y) ^ 2 / (x + y)) := by positivity
      linarith
    · rw [min_eq_right hgt.le, show (t / (1 - 2 * t) ^ 2) * ((x - y) ^ 2 / (x + y)) =
        t * ((x - y) ^ 2 / ((1 - 2 * t) ^ 2 * (x + y))) by field_simp]
      have hsq : (1 - 2 * t) ^ 2 * (x + y) ^ 2 ≤ (x - y) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity)
          (show (1 - 2 * t) * (x + y) ≤ x - y by linarith) 2
      have : x + y ≤ (x - y) ^ 2 / ((1 - 2 * t) ^ 2 * (x + y)) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      nlinarith
  have hquad : t * (a + b) - (t / (1 - 2 * t) ^ 2) * ((a - b) ^ 2 / (a + b)) ≤
      min ((1 - t) * a) (t * b) + min (t * a) ((1 - t) * b) := by
    rcases le_total b a with hba | hab'
    · exact hmin a b ha hb hab hba
    · have := hmin b a hb ha (by linarith) hab'
      rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring, add_comm b a] at this
      linarith [min_comm ((1 - t) * b) (t * a), min_comm (t * b) ((1 - t) * a)]
  have hstep := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / (2 * (1 - 2 * t) ^ 3) by positivity)
  rw [show (t / (2 * (1 - 2 * t) ^ 3)) * (2 * (1 - 2 * t) * (a - b) ^ 2 / (a + b)) =
    (t / (1 - 2 * t) ^ 2) * ((a - b) ^ 2 / (a + b)) by field_simp [h12.ne']] at hstep
  linarith

section Code

variable (C : Submodule (ZMod 2) (ι → ZMod 2))

private lemma codeChannelJointPMF_toReal_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : ι → ZMod 2) :
    (codeChannelJointPMF C t ht0 ht1 (x, y)).toReal =
      (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * bscWt t (x + y) := by
  have hwt : bscWt t (x + y) = (bscNoisePMF ι t ht0 ht1 (x + y)).toReal := by
    rw [bscWt, bscNoisePMF_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (bernoulliZMod2_toReal t ht0 ht1 _).symm
  rw [codeChannelJointPMF_apply, ENNReal.toReal_mul, ← hwt]

private lemma outProb_eq_map_snd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : ι → ZMod 2) :
    outProb C t y = ((codeChannelJointPMF C t ht0 ht1).map Prod.snd y).toReal := by
  have hsnd : (codeChannelJointPMF C t ht0 ht1).map Prod.snd y =
      ∑ x : ι → ZMod 2, codeChannelJointPMF C t ht0 ht1 (x, y) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_eq_single y (fun _ _ hy' ↦ by simp [Ne.symm hy']) (by simp)]; simp
  rw [hsnd, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, outProb]
  exact Finset.sum_congr rfl fun x _ ↦ (codeChannelJointPMF_toReal_eq C ht0 ht1 x y).symm

private lemma outEntReal_eq_pmfEntropyBase {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    outEntReal C t =
      InformationTheory.pmfEntropyBase 2 ((codeChannelJointPMF C t ht0 ht1).map Prod.snd) *
        Real.log 2 := by
  rw [Additive.pmfEntropyBase_two_eq_div_log, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  exact Finset.sum_congr rfl fun y _ ↦ by rw [outProb_eq_map_snd C ht0 ht1 y]

omit [Fintype ι] [DecidableEq ι] in
private lemma natCard_submodule_zmod2 [Finite ι] :
    Nat.card C.toAddSubgroup = 2 ^ Module.finrank (ZMod 2) C := by
  have : Fintype C := Fintype.ofFinite C; change Nat.card C = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := C), ZMod.card]

private lemma outEntReal_chain_rule [Nonempty ι] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    outEntReal C t =
      ((Fintype.card ι : ℝ) * (codeRate C + binEntBase2 t - normCodeCondEnt C t ht0 ht1)) *
        Real.log 2 := by
  rw [outEntReal_eq_pmfEntropyBase C ht0 ht1]; congr 1
  have hjoint : codeChannelJointPMF C t ht0 ht1 =
      ((Additive.uniformSubgroupPMF C.toAddSubgroup).prod (bscNoisePMF ι t ht0 ht1)).map
        fun p ↦ (p.1, p.1 + p.2) := by
    ext ⟨x, y⟩; rw [codeChannelJointPMF_apply, PMF.map_apply, tsum_eq_single (x, x + y)]
    · have h2 : x + (x + y) = y := funext fun _ ↦ by simp [← add_assoc, CharTwo.add_self_eq_zero]
      simp [PMF.prod_apply, h2]
    · rintro ⟨x', z'⟩ hne; rw [ite_eq_right]; intro h; rcases Prod.mk.inj h with ⟨rfl, hy⟩
      exact hne (Prod.ext rfl (funext fun i ↦ by
        have := congrFun hy i; simp only [Pi.add_apply] at this ⊢
        rw [this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]))
  have hHjoint : InformationTheory.pmfEntropyBase 2 (codeChannelJointPMF C t ht0 ht1) =
      (Module.finrank (ZMod 2) C : ℝ) + (Fintype.card ι : ℝ) * binEntBase2 t := by
    have hinj : Function.Injective (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ (p.1, p.1 + p.2)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ let ⟨h1, h2⟩ := Prod.mk.inj h; Prod.ext h1 (add_left_cancel (h1 ▸ h2))
    rw [hjoint, Additive.pmfEntropyBase_two_map_of_injective _ hinj,
      Additive.pmfEntropyBase_two_prod, Additive.pmfEntropyBase_two_uniformSubgroupPMF,
      natCard_submodule_zmod2, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, pmfEntropyBase_bscNoisePMF]
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [codeRate_def, normCodeCondEnt_def, codeCondEntropy_def, Additive.pmfCondEnt_def]
  field_simp; linarith

private lemma outEntReal_le_card_mul_log_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    outEntReal C t ≤ (Fintype.card ι : ℝ) * Real.log 2 := by
  rw [outEntReal_eq_pmfEntropyBase C ht0 ht1, Additive.pmfEntropyBase_two_eq_div_log,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  exact (InformationTheory.pmfShannonEntropyReal_le_log_card _).trans_eq
    (by rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow])

private lemma sum_ite_prod_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (p : (ι → ZMod 2) → Prop)
    [DecidablePred p] (hp0 : p 0) (s : Finset ι) (y : ι → ZMod 2) :
    0 < ∑ x : ι → ZMod 2, if p x then
      (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal *
        ∏ i ∈ s, if x i + y i = 1 then t else 1 - t else 0 := by
  have hcard : 0 < Nat.card C.toAddSubgroup := by rw [natCard_submodule_zmod2]; positivity
  have hu0 : 0 < (Additive.uniformSubgroupPMF C.toAddSubgroup 0).toReal := by
    rw [Additive.uniformSubgroupPMF_apply_of_mem C.toAddSubgroup C.zero_mem, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    exact inv_pos.mpr (Nat.cast_pos.mpr hcard)
  refine Finset.sum_pos' (fun _ _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith); exact le_rfl])
    ⟨0, Finset.mem_univ 0, (ite_eq_left hp0).symm ▸ mul_pos hu0
      (Finset.prod_pos fun _ _ ↦ by split_ifs <;> linarith)⟩

private lemma outProb_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (y : ι → ZMod 2) :
    0 < outProb C t y := by
  simpa [outProb, bscWt] using sum_ite_prod_pos C ht0 ht1 (fun _ ↦ True) trivial Finset.univ y

private lemma pointwise_coordPart {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (j : ι)
    (y : ι → ZMod 2) :
    0 ≤ gexitTerm C t j y ∧
    t * (coordPart C t j 0 y + coordPart C t j 1 y) -
        (t / (2 * (1 - 2 * t) ^ 3)) * gexitTerm C t j y ≤
      min ((1 - t) * coordPart C t j 0 y) (t * coordPart C t j 1 y) +
        min (t * coordPart C t j 0 y) ((1 - t) * coordPart C t j 1 y) := by
  have ha : 0 < coordPart C t j 0 y :=
    sum_ite_prod_pos C ht0 (by linarith) (fun x ↦ x j = 0) rfl (Finset.univ.erase j) y
  have hb : 0 ≤ coordPart C t j 1 y := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith); exact le_rfl]
  exact pointwise_gexit_bitError ha.le hb (add_pos_of_pos_of_nonneg ha hb) ht0 ht1

private lemma coordPart_update (t : ℝ) (j : ι) (b c : ZMod 2) (y : ι → ZMod 2) :
    coordPart C t j b (Function.update y j c) = coordPart C t j b y :=
  Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs <;> [exact congrArg _ (Finset.prod_congr rfl fun _ hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]); rfl]

private lemma outProb_eq_coordPart (t : ℝ) (j : ι) (y : ι → ZMod 2) :
    outProb C t y = if y j = 0 then (1 - t) * coordPart C t j 0 y + t * coordPart C t j 1 y
      else t * coordPart C t j 0 y + (1 - t) * coordPart C t j 1 y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (y j) with hy | hy <;>
  · simp only [hy, one_ne_zero, ↓reduceIte, outProb, coordPart, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [bscWt, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    rcases zmod2_cases (x j) with hxj | hxj <;> simp [hxj, hy, h11] <;> ring

private lemma hasDerivAt_outProb (t : ℝ) (y : ι → ZMod 2) :
    HasDerivAt (fun s ↦ outProb C s y)
      (∑ j : ι, if y j = 0 then coordPart C t j 1 y - coordPart C t j 0 y
        else coordPart C t j 0 y - coordPart C t j 1 y) t := by
  let d : (ι → ZMod 2) → ι → ℝ := fun x j ↦
    (∏ i ∈ Finset.univ.erase j, if x i + y i = 1 then t else 1 - t) *
      (if x j + y j = 1 then (1 : ℝ) else -1)
  refine (HasDerivAt.fun_sum fun x _ ↦ show HasDerivAt
      (fun s ↦ (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * bscWt s (x + y))
      ((Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * ∑ j, d x j) t by
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
          (f := fun i s ↦ if (x + y) i = 1 then s else 1 - s)
          (f' := fun i ↦ if (x + y) i = 1 then (1 : ℝ) else -1) fun i _ ↦ by
            split_ifs <;> [exact hasDerivAt_id t;
              simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)]).const_mul _
          |>.congr_deriv (by simp [d, smul_eq_mul])).congr_deriv ?_
  rw [show (∑ x : ι → ZMod 2, (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * ∑ j, d x j) =
      ∑ x : ι → ZMod 2, ∑ j : ι, (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * d x j from
      Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (y j) with hy | hy <;>
  · simp only [hy, one_ne_zero, ↓reduceIte, coordPart, ← Finset.sum_sub_distrib, d]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases zmod2_cases (x j) with hxj | hxj <;> simp [hxj, h11]

private lemma hasDerivAt_outEntReal {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (outEntReal C) (outEntRealDeriv C t) t := by
  refine (HasDerivAt.fun_sum fun y _ ↦ show HasDerivAt (fun s ↦ Real.negMulLog (outProb C s y))
      (-(Real.log (outProb C t y) + 1) * (∑ j : ι, if y j = 0 then
        coordPart C t j 1 y - coordPart C t j 0 y else coordPart C t j 0 y - coordPart C t j 1 y))
      t by
    have hp := hasDerivAt_outProb C t y; have hpos := outProb_pos C ht0 ht1 y
    rw [show (fun s ↦ Real.negMulLog (outProb C s y)) =
        fun s ↦ -outProb C s y * Real.log (outProb C s y) from
      funext fun s ↦ by simp [Real.negMulLog_def]]
    refine (hp.fun_neg.mul (hp.log hpos.ne')).congr_deriv ?_
    field_simp [hpos.ne']; ring).congr_deriv ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_zmod2_coord_split j]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy0 : y j = 0 := (Finset.mem_filter.mp hy).2
  have hp0 := outProb_eq_coordPart C t j y; simp only [hy0, ↓reduceIte] at hp0
  have hp1 := outProb_eq_coordPart C t j (Function.update y j 1)
  simp only [Function.update_self, one_ne_zero, ↓reduceIte, coordPart_update] at hp1
  simp only [hy0, Function.update_self, one_ne_zero, ↓reduceIte, coordPart_update, gexitTerm]
  rw [hp0, hp1, Real.log_div (hp0 ▸ outProb_pos C ht0 ht1 y).ne'
    (hp1 ▸ outProb_pos C ht0 ht1 (Function.update y j 1)).ne']; ring

private lemma exists_outEntReal_slope {t₁ t₂ : ℝ} (ht1 : 0 < t₁) (hlt : t₁ < t₂) (ht2 : t₂ < 1) :
    ∃ c ∈ Set.Ioo t₁ t₂, outEntRealDeriv C c = (outEntReal C t₂ - outEntReal C t₁) / (t₂ - t₁) :=
  exists_hasDerivAt_eq_slope (outEntReal C) _ hlt
    (fun _ hs ↦ (hasDerivAt_outEntReal C (by linarith [hs.1]) (by linarith [hs.2])).continuousAt
      |>.continuousWithinAt)
    (fun _ hs ↦ hasDerivAt_outEntReal C (by linarith [hs.1]) (by linarith [hs.2]))

private lemma normCodeCondEnt_mono_delta [Nonempty ι] {t₁ t₂ : ℝ} (ht1 : 0 < t₁) (h12 : t₁ ≤ t₂)
    (ht2 : t₂ < 1 / 2) :
    normCodeCondEnt C t₂ (by linarith) (by linarith) ≤
      normCodeCondEnt C t₁ ht1.le (by linarith) + (binEntBase2 t₂ - binEntBase2 t₁) := by
  have hmono : outEntReal C t₁ ≤ outEntReal C t₂ := by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_outEntReal_slope C ht1 hlt (by linarith)
      have hnn : 0 ≤ outEntRealDeriv C c := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun y _ ↦
        (pointwise_coordPart C (by linarith [hc.1]) (by linarith [hc.2]) j y).1
      linarith [(le_div_iff₀ (show 0 < t₂ - t₁ by linarith)).mp (hslope ▸ hnn)]
  rw [outEntReal_chain_rule C ht1.le (by linarith),
    outEntReal_chain_rule C (by linarith) (by linarith)] at hmono
  nlinarith [mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := ι))) (Real.log_pos one_lt_two)]

private lemma gexit_bitError_lower_bound [Nonempty ι] {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    t - (t / (2 * (1 - 2 * t) ^ 3 * (Fintype.card ι : ℝ))) * outEntRealDeriv C t ≤
      (∑ j : ι, bitErrorProbAt C t ht0.le (by linarith) j) / (Fintype.card ι : ℝ) := by
  have h1 : ∀ j : ι,
      t - (t / (2 * (1 - 2 * t) ^ 3)) *
        ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0), gexitTerm C t j y ≤
      bitErrorProbAt C t ht0.le (by linarith) j := fun j ↦ by
    have hsum_ab : ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0),
        (coordPart C t j 0 y + coordPart C t j 1 y) = 1 := by
      have htot : ∑ y : ι → ZMod 2, outProb C t y = 1 := by
        simp_rw [outProb_eq_map_snd C ht0.le (by linarith)]
        exact ((codeChannelJointPMF C t ht0.le (by linarith)).map Prod.snd).sum_toReal_eq_one
      rw [sum_zmod2_coord_split j] at htot; rw [← htot]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [outProb_eq_coordPart C t j y, outProb_eq_coordPart C t j (Function.update y j 1)]
      simp [(Finset.mem_filter.mp hy).2, coordPart_update]; ring
    have hbit_eq : bitErrorProbAt C t ht0.le (by linarith) j =
        ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0),
          (min ((1 - t) * coordPart C t j 0 y) (t * coordPart C t j 1 y) +
            min (t * coordPart C t j 0 y) ((1 - t) * coordPart C t j 1 y)) := by
      rw [bitErrorProbAt_eq_sum_min, sum_zmod2_coord_split j]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hpart : ∀ (z : ι → ZMod 2) (b : ZMod 2),
          (∑ x : ι → ZMod 2, if x j = b then
              (codeChannelJointPMF C t ht0.le (by linarith) (x, z)).toReal else 0) =
          (if b + z j = 1 then t else 1 - t) * coordPart C t j b z := fun z b ↦ by
        rw [coordPart, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [codeChannelJointPMF_toReal_eq C ht0.le (by linarith)]
        by_cases h : x j = b
        · simp only [h, ↓reduceIte, bscWt]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [Pi.add_apply, h]; ring
        · simp [h]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hpart y 0, hpart y 1, hpart (Function.update y j 1) 0, hpart (Function.update y j 1) 1,
        coordPart_update, coordPart_update]; simp [(Finset.mem_filter.mp hy).2, h11]
    rw [show t - (t / (2 * (1 - 2 * t) ^ 3)) *
        ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0), gexitTerm C t j y =
      ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ y j = 0),
        (t * (coordPart C t j 0 y + coordPart C t j 1 y) -
          (t / (2 * (1 - 2 * t) ^ 3)) * gexitTerm C t j y) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_ab, mul_one], hbit_eq]
    exact Finset.sum_le_sum fun y _ ↦ (pointwise_coordPart C ht0 ht1 j y).2
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hsum hn.le)
  rw [sub_div, mul_div_cancel_left₀ _ hn.ne']; congr 1
  change (t / (2 * (1 - 2 * t) ^ 3 * (Fintype.card ι : ℝ))) * outEntRealDeriv C t =
    (t / (2 * (1 - 2 * t) ^ 3) * outEntRealDeriv C t) / (Fintype.card ι : ℝ)
  field_simp [hn.ne', show (1 - 2 * t : ℝ) ≠ 0 by linarith]

end Code
end Gexit

private lemma card_fin_zmod2 (m : ℕ) : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
  simp [Fintype.card_pi, ZMod.card]

private lemma codeRate_reedMullerCode_eq_binomFracLE (m : ℕ) (r : ℤ) :
    codeRate (TauCeti.reedMullerCode (ZMod 2) r m) = binomFracLE m r := by
  let encLE : (↥(layerSetLE m r) → ZMod 2) ≃ₗ[ZMod 2] TauCeti.reedMullerCode (ZMod 2) r m :=
    (LinearEquiv.ofInjective ((rmEncoder m).toLinearMap.comp (inclFull (layerSetLE m r)))
      ((rmEncoder m).injective.comp (inclFull_injective (layerSetLE m r)))).trans
      (LinearEquiv.ofEq _ _ (range_rmEncoder_comp_inclFull m r))
  rw [codeRate_def, ← encLE.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    card_layerSetLE, ← binomSumLE_def, binomFracLE_def, card_fin_zmod2]

private lemma tendsto_binomFracLE_degSeq {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    Tendsto (fun m : ℕ ↦
      binomFracLE m ((min m ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋.toNat : ℕ) : ℤ))
      atTop (𝓝 R) := by
  have hbinom := tendsto_binomFracLE_floor (stdNormalQuantile R / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cdf_gaussianReal_stdNormalQuantile hR0 hR1]
    at hbinom
  refine hbinom.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    |>.eventually (eventually_ge_atTop (2 * |stdNormalQuantile R / 2| + 2)))] with m hm1 hsq
  have hprod : |stdNormalQuantile R / 2| * Real.sqrt m ≤ (m : ℝ) / 2 := by
    dsimp only [Function.comp_apply] at hsq
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m), Real.sqrt_nonneg m]
  have hnn : (0 : ℤ) ≤ ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋ := Int.le_floor.mpr
    (by push_cast; nlinarith [neg_abs_le (stdNormalQuantile R / 2), Real.sqrt_nonneg m])
  have hle : ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋ ≤ (m : ℤ) := Int.floor_le_iff.mpr
    (by push_cast; nlinarith [le_abs_self (stdNormalQuantile R / 2), Real.sqrt_nonneg m])
  rw [Nat.min_eq_right (Int.ofNat_le.mp ((Int.toNat_of_nonneg hnn).symm ▸ hle)),
    Int.toNat_of_nonneg hnn]

/-- Genuine Reed–Muller counterexample at $\delta = 1/4 \in [0, 1/2)$ refuting a same-$\delta$
bit-error bound $P_{\mathrm{bit}}(C, \delta) \le K \cdot d(C, \delta)^{1/3}$: there exists a
sequence of Reed–Muller codes with uniform coordinate bit-error probability,
$d(C_k, 1/4) \to 0$, and $P_{\mathrm{bit}}(C_k, 1/4) \ge 1/16$ for every $k$. -/
theorem erratum_thm628_same_delta_counterexample :
    let δ : ℝ := 1 / 4
    let h0 : 0 ≤ δ := by norm_num
    let h1 : δ ≤ 1 := by norm_num
    (0 ≤ δ ∧ δ < 1 / 2) ∧
    ∃ (m : ℕ → ℕ) (r : ℕ → ℤ),
      let C := fun k ↦ TauCeti.reedMullerCode (ZMod 2) (r k) (m k)
      (∀ k j, bitErrorProbAt (C k) δ h0 h1 j = bitErrorProb (C k) δ h0 h1) ∧
      Tendsto (fun k ↦ normCodeCondEnt (C k) δ h0 h1) atTop (𝓝 0) ∧
      (∀ k, (1 / 16 : ℝ) ≤ bitErrorProb (C k) δ h0 h1) ∧
      ¬ (∃ K : ℝ, ∀ᶠ k in atTop,
          bitErrorProb (C k) δ h0 h1 ≤ K * (normCodeCondEnt (C k) δ h0 h1) ^ ((1 : ℝ) / 3)) := by
  dsimp only; refine ⟨by norm_num, ?_⟩
  set δ : ℝ := 1 / 4; have h0 : 0 ≤ δ := by norm_num [δ]
  have h1 : δ ≤ 1 := by norm_num [δ]
  let δSeq : ℕ → ℝ := fun k ↦ 1 / 4 - 1 / (8 * ((k : ℝ) + 1))
  let ηSeq : ℕ → ℝ := fun k ↦ (1 / 4 - δSeq k) / 32
  let RSeq : ℕ → ℝ := fun k ↦ 1 - binEntBase2 (δSeq k) - ηSeq k
  let rSeq : ℕ → ℕ → ℕ := fun k m ↦
    min m ⌊(m : ℝ) / 2 + stdNormalQuantile (RSeq k) / 2 * Real.sqrt m⌋.toNat
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hexists_m : ∀ k : ℕ, ∃ m : ℕ,
      let C := TauCeti.reedMullerCode (ZMod 2) (rSeq k m : ℤ) m
      (1 / 16 : ℝ) ≤ bitErrorProb C δ h0 h1 ∧
      normCodeCondEnt C δ h0 h1 ≤
        1 / ((k : ℝ) + 1) + (binEntBase2 δ - binEntBase2 (δSeq k)) := fun k ↦ by
    have hδk : (1 / 8 : ℝ) ≤ δSeq k ∧ δSeq k < 1 / 4 := by
      have hpos : (0 : ℝ) < 1 / (8 * ((k : ℝ) + 1)) := by positivity
      have : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [δSeq]; exact ⟨by linarith, by linarith⟩
    have hδk0 : 0 ≤ δSeq k := by linarith
    have hδk1 : δSeq k ≤ 1 := by linarith
    have hH_lt : binEntBase2 (δSeq k) < 7 / 8 :=
      (show binEntBase2 (δSeq k) ≤ binEntBase2 (1 / 4) by
        simp_rw [binEntBase2_eq_binEntropy_div_log_two]
        exact div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn
          ⟨hδk0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hδk.2.le)
          (Real.log_pos one_lt_two).le).trans_lt binEntBase2_quarter_bounds.2
    have hH_pos : 0 < binEntBase2 (δSeq k) :=
      binEntBase2_eq_binEntropy_div_log_two _ ▸
        div_pos (Real.binEntropy_pos (by linarith) (by linarith)) (Real.log_pos one_lt_two)
    have hbinom_lim : Tendsto (fun m : ℕ ↦ binomFracLE m (rSeq k m)) atTop (𝓝 (RSeq k)) :=
      tendsto_binomFracLE_degSeq (by dsimp only [RSeq, ηSeq]; linarith)
        (by dsimp only [RSeq, ηSeq]; linarith)
    obtain ⟨c, hc, hev_ent⟩ := theorem_main_part2_of_limsup_lt hδk0 (by linarith)
      (fun m ↦ min_le_left m _) (by rw [hbinom_lim.limsup_eq]; dsimp only [RSeq, ηSeq]; linarith)
    have hcond_lim : Tendsto (fun m : ℕ ↦ normCodeCondEnt
        (TauCeti.reedMullerCode (ZMod 2) (rSeq k m : ℤ) m) (δSeq k) hδk0 hδk1) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ normCodeCondEnt_nonneg _ _ _ _) ?_
        ((show Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atBot (𝓝 0) by
          simpa [Function.comp_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
            using Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const
              (Real.log_pos one_lt_two))).comp
          (show Tendsto (fun m : ℕ ↦ -2 * c * Real.sqrt m) atTop atBot by
            simpa [Function.comp_def, neg_mul, mul_assoc] using tendsto_neg_atTop_atBot.comp
              ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
                (show 0 < 2 * c by positivity))))
      filter_upwards [hev_ent] with m hm
      rw [normCodeCondEnt_def, codeCondEntropy_reedMullerCode, card_fin_zmod2,
        div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      dsimp only [Function.comp_apply, rSeq]; linarith
    obtain ⟨m, hrate_m, hcond_m⟩ := (((hbinom_lim.congr fun m ↦
        (codeRate_reedMullerCode_eq_binomFracLE m _).symm).eventually (Ici_mem_nhds
        (by dsimp only [ηSeq]; linarith : RSeq k - ηSeq k / 2 < RSeq k))).and
      (hcond_lim.eventually (Iic_mem_nhds (lt_min (by dsimp only [ηSeq]; linarith : 0 < ηSeq k / 2)
        (by positivity : 0 < 1 / ((k : ℝ) + 1)))))).exists
    refine ⟨m, ?_, ?_⟩
    · let C := TauCeti.reedMullerCode (ZMod 2) (rSeq k m : ℤ) m
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hout_top : outEntReal C (1 / 4) ≤ (2 : ℝ) ^ m * Real.log 2 := by
        simpa [card_fin_zmod2] using outEntReal_le_card_mul_log_two C (by norm_num) (by norm_num)
      have hout_bot : (2 : ℝ) ^ m * (1 - 2 * ηSeq k) * Real.log 2 ≤ outEntReal C (δSeq k) := by
        rw [outEntReal_chain_rule C hδk0 hδk1, card_fin_zmod2]
        dsimp only [RSeq] at hrate_m
        have := hcond_m.trans (min_le_left _ _)
        nlinarith [mul_pos h2m_pos (Real.log_pos one_lt_two)]
      obtain ⟨t, ht, hslope⟩ := exists_outEntReal_slope C (by linarith) hδk.2 (by norm_num)
      have ht0 : 0 < t := by linarith [ht.1]
      have hder_ub : outEntRealDeriv C t ≤ (2 : ℝ) ^ m * (Real.log 2 / 16) := by
        rw [hslope, div_le_iff₀ (show 0 < 1 / 4 - δSeq k by linarith)]
        dsimp only [ηSeq] at hout_bot; linarith
      have hmaster := gexit_bitError_lower_bound C ht0 (by linarith [ht.2])
      dsimp only [C] at hmaster
      simp_rw [reedMullerCode_bitErrorProbAt_eq_bitErrorProb] at hmaster
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        card_fin_zmod2] at hmaster
      have hterm_ub :
          (t / (2 * (1 - 2 * t) ^ 3 * (2 : ℝ) ^ m)) * outEntRealDeriv C t ≤ t * (1 / 4) := by
        have h12t : (1 / 2 : ℝ) < 1 - 2 * t := by linarith [ht.2]
        have hcube : (1 / 4 : ℝ) < 2 * (1 - 2 * t) ^ 3 := by nlinarith [sq_nonneg (1 - 2 * t)]
        have hmul := mul_le_mul_of_nonneg_left hder_ub
          (by positivity : 0 ≤ t / (2 * (1 - 2 * t) ^ 3 * (2 : ℝ) ^ m))
        rw [show (t / (2 * (1 - 2 * t) ^ 3 * (2 : ℝ) ^ m)) * ((2 : ℝ) ^ m * (Real.log 2 / 16)) =
          t * (Real.log 2 / (32 * (1 - 2 * t) ^ 3)) by field_simp [h2m_pos.ne']; ring] at hmul
        refine hmul.trans (mul_le_mul_of_nonneg_left ?_ ht0.le)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hmono_bit : bitErrorProb C t ht0.le (by linarith [ht.2]) ≤ bitErrorProb C δ h0 h1 := by
        rw [← reedMullerCode_bitErrorProbAt_eq_bitErrorProb m _ t ht0.le (by linarith [ht.2]) 0,
          ← reedMullerCode_bitErrorProbAt_eq_bitErrorProb m _ δ h0 h1 0]
        exact bitErrorProbAt_mono_delta C ht0.le ht.2.le (by norm_num [δ]) 0
      linarith [ht.1]
    · have := normCodeCondEnt_mono_delta
        (TauCeti.reedMullerCode (ZMod 2) (rSeq k m : ℤ) m) (by linarith) hδk.2.le (by norm_num [δ])
      linarith [hcond_m.trans (min_le_right _ _)]
  choose m hm_bit hm_cond using hexists_m
  let Cseq := fun k ↦ TauCeti.reedMullerCode (ZMod 2) (rSeq k (m k) : ℤ) (m k)
  have hδSeq_lim : Tendsto δSeq atTop (𝓝 δ) := by
    simpa [δSeq, δ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 8 : ℝ))
  have hlim0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) +
      (binEntBase2 δ - binEntBase2 (δSeq k))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
      ((tendsto_const_nhds (x := binEntBase2 δ)).sub
        ((continuous_binEntBase2.tendsto δ).comp hδSeq_lim))
  have hd_lim := squeeze_zero (fun k ↦ normCodeCondEnt_nonneg (Cseq k) δ h0 h1) hm_cond hlim0
  refine ⟨m, fun k ↦ (rSeq k (m k) : ℤ),
    fun k j ↦ reedMullerCode_bitErrorProbAt_eq_bitErrorProb (m k) _ δ h0 h1 j, hd_lim, hm_bit, ?_⟩
  rintro ⟨K, hK⟩
  have hrhs : Tendsto (fun k ↦ K * (normCodeCondEnt (Cseq k) δ h0 h1) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
      (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0).comp hd_lim
        |>.const_mul K)
  obtain ⟨k, hle, hlt⟩ :=
    (hK.and (hrhs.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))).exists
  linarith [hm_bit k]

end Papers.arxiv_2411_13493
end
