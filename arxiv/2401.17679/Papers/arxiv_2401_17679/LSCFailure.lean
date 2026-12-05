module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic
import PaperLib.Algebra.ContinuedFractions.Comparison
import Papers.arxiv_2401_17679.CaseAlphaOne
import Papers.arxiv_2401_17679.ContinuedFractionBridge
import Papers.arxiv_2401_17679.MMYComparison

/-!
# Failure of Lower Semicontinuity at Irrational Parameters (Example 3.4)

Formalization of Section 3.2, Example 3.4 (`\label{due}`, `BCM.tex:554-592`) of
Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`), showing under standard Lean axioms that for
every $a \ge 2$, $\hat\alpha_a = (1 + (a + g)^{-1})^{-1} \in (g, 1)$ satisfies:
- (i) `brjunoFun_counterexampleAlpha_self`: exact evaluation of $B_{\hat\alpha_a}(\hat\alpha_a)$;
- (ii) `liminf_brjunoFun_counterexampleAlpha_nhdsGT`: right lower semicontinuity;
- (iii) `liminf_brjunoFun_counterexampleAlpha_nhdsLT` &
  `not_lowerSemicontinuous*_brjunoFun_counterexampleAlpha*`: strict left drop and LSC failure.
- Formalization note: `BCM.tex:577-580` (within `BCM.tex:554-592`) writes
  `\log B_{\hat\alpha}(g + \epsilon)` for $B_{\hat\alpha}(g + \epsilon)$.
-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

private lemma irrational_goldenInv : Irrational goldenInv := by
  rw [goldenInv_eq_goldenRatio_sub_one]
  simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)

/-- Counterexample parameter $\hat\alpha_a = (1 + (a + g)^{-1})^{-1}$ from Example 3.4. -/
noncomputable def counterexampleAlpha (a : ℕ) : ℝ := (1 + ((a : ℝ) + goldenInv)⁻¹)⁻¹

theorem counterexampleAlpha_def (a : ℕ) :
    counterexampleAlpha a = (1 + ((a : ℝ) + goldenInv)⁻¹)⁻¹ := by rfl

theorem one_sub_counterexampleAlpha (a : ℕ) :
    1 - counterexampleAlpha a = ((a : ℝ) + 1 + goldenInv)⁻¹ := by
  have hg := goldenInv_pos; rw [counterexampleAlpha_def]
  have h1 : (a : ℝ) + goldenInv ≠ 0 := by positivity
  have h2 : (a : ℝ) + 1 + goldenInv ≠ 0 := by positivity
  have h3 : 1 + ((a : ℝ) + goldenInv)⁻¹ ≠ 0 := by positivity
  field_simp [h1, h2, h3]; ring

theorem goldenInv_lt_counterexampleAlpha {a : ℕ} (ha : 2 ≤ a) :
    goldenInv < counterexampleAlpha a := by
  rw [counterexampleAlpha_def]; have hg := goldenInv_pos
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hinv : goldenInv⁻¹ = 1 + goldenInv :=
    goldenVal_eq_inv_goldenInv ▸ goldenVal_eq_one_add_goldenInv
  have hrec : ((a : ℝ) + goldenInv)⁻¹ < goldenInv := by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hg)
      (by rw [hinv]; linarith [goldenInv_lt_one])
  simpa [inv_inv] using inv_strictAnti₀ (by positivity : 0 < 1 + ((a : ℝ) + goldenInv)⁻¹)
    (by rw [hinv]; linarith : 1 + ((a : ℝ) + goldenInv)⁻¹ < goldenInv⁻¹)

theorem one_half_lt_counterexampleAlpha {a : ℕ} (ha : 2 ≤ a) :
    (1 : ℝ) / 2 < counterexampleAlpha a :=
  one_half_lt_goldenInv.trans (goldenInv_lt_counterexampleAlpha ha)

theorem counterexampleAlpha_lt_one (a : ℕ) : counterexampleAlpha a < 1 := by
  have hg := goldenInv_pos; rw [counterexampleAlpha_def, inv_lt_one_iff₀]; right
  linarith [inv_pos.mpr (by positivity : 0 < (a : ℝ) + goldenInv)]

theorem irrational_counterexampleAlpha (a : ℕ) : Irrational (counterexampleAlpha a) := by
  rw [counterexampleAlpha_def]
  have h1 : Irrational ((a : ℝ) + goldenInv) := by
    simpa [add_comm] using irrational_goldenInv.add_intCast a
  exact (by simpa [add_comm] using h1.inv.add_intCast 1 :
    Irrational (1 + ((a : ℝ) + goldenInv)⁻¹)).inv

private lemma alphaGaussMap_nat_add_inv {α t : ℝ} (n : ℕ) (ht0 : 0 < t) (htα : t < α)
    (hα1 : α ≤ 1) : alphaGaussMap α (((n : ℝ) + t)⁻¹) = t := by
  rw [alphaGaussMap_of_ne_zero (inv_pos.mpr (by positivity : 0 < (n : ℝ) + t)).ne', inv_inv,
    show (n : ℝ) + t - α + 1 = (t - α + 1) + ((n : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, zero_add,
    Int.cast_natCast, add_sub_cancel_left, abs_of_pos ht0]

private lemma brjunoFun_goldenInv_ne_top {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    brjunoFun α goldenInv ≠ ⊤ := brjunoFun_goldenInv hα0 hα1 ▸ ENNReal.ofReal_ne_top

/-- **Example 3.4(i)**: evaluation of $B_{\hat\alpha_a}(\hat\alpha_a)$. -/
theorem brjunoFun_counterexampleAlpha_self {a : ℕ} (ha : 2 ≤ a) :
    brjunoFun (counterexampleAlpha a) (counterexampleAlpha a) =
        brjunoFun (counterexampleAlpha a) (1 - counterexampleAlpha a) ∧
      brjunoFun (counterexampleAlpha a) (1 - counterexampleAlpha a) =
        ENNReal.ofReal (Real.log ((a : ℝ) + 1 + goldenInv)) +
          ENNReal.ofReal (((a : ℝ) + 1 + goldenInv)⁻¹) *
            brjunoFun (counterexampleAlpha a) goldenInv ∧
      brjunoFun (counterexampleAlpha a) (counterexampleAlpha a) ≠ ⊤ := by
  set α := counterexampleAlpha a
  have hα_half : 1 / 2 < α := one_half_lt_counterexampleAlpha ha
  have hα_lt : α < 1 := counterexampleAlpha_lt_one a
  have hg_lt : goldenInv < α := goldenInv_lt_counterexampleAlpha ha
  have hself : brjunoFun α α = brjunoFun α (1 - α) := brjunoFun_self_eq_one_sub hα_half.le hα_lt
  have heval : brjunoFun α (1 - α) = ENNReal.ofReal (Real.log ((a : ℝ) + 1 + goldenInv)) +
      ENNReal.ofReal (((a : ℝ) + 1 + goldenInv)⁻¹) * brjunoFun α goldenInv := by
    rw [brjunoFun_eq_add_mul hα_half hα_lt.le (sub_pos.mpr hα_lt) (by linarith),
      one_sub_counterexampleAlpha, show alphaGaussMap α ((a : ℝ) + 1 + goldenInv)⁻¹ = goldenInv
      by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        alphaGaussMap_nat_add_inv (a + 1) goldenInv_pos hg_lt hα_lt.le, Real.log_inv, neg_neg]
  exact ⟨hself, heval, hself ▸ heval ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (brjunoFun_goldenInv_ne_top hg_lt hα_lt.le)⟩⟩

/-! ### Continued-Fraction Approximations Near $g$ -/

private def gDigits (m j : ℕ) : ℕ := if j = 0 then 0 else if j = m then 2 else 1
private noncomputable def gPerturb (m : ℕ) : ℝ := GenContFract.infEvalInt 0 (gDigits m)

/-- Sequence $g_n = [0; 1, \dots, 1, 2, 1, \dots]$ approaching $g$ from below (digit $2$ at
index $2n + 1$). -/
noncomputable def gApprox (n : ℕ) : ℝ :=
  GenContFract.infEvalInt 0 (fun j ↦ if j = 0 then 0 else if j = 2 * n + 1 then 2 else 1)

theorem gApprox_def (n : ℕ) : gApprox n = GenContFract.infEvalInt 0
    (fun j ↦ if j = 0 then 0 else if j = 2 * n + 1 then 2 else 1) := by rfl

private lemma one_le_gDigits (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ gDigits m i := by
  dsimp [gDigits]; split_ifs <;> omega

private lemma goldenInv_eq_infEvalInt : goldenInv = GenContFract.infEvalInt 0 (fun _ ↦ 1) := by
  rw [goldenInv_def, GenContFract.golden_ratio_infEval_witness.1]

private lemma gPerturb_mem_Ioo (m : ℕ) : gPerturb m ∈ Ioo (0 : ℝ) 1 :=
  ⟨GenContFract.infEvalInt_zero_pos fun _ hi ↦ one_le_gDigits m hi,
   GenContFract.infEvalInt_zero_lt_one fun _ hi ↦ one_le_gDigits m hi⟩

private lemma goldenInv_lt_gPerturb_even (n : ℕ) : goldenInv < gPerturb (2 * n + 2) := by
  rw [gPerturb, goldenInv_eq_infEvalInt]
  exact (GenContFract.infEvalInt_lt_iff_of_prefix_eq_even 0 (n := 2 * n + 2) (by omega)
    (fun _ _ ↦ le_rfl) (fun _ hi ↦ one_le_gDigits _ hi)
    (fun k hk1 hk2 ↦ by dsimp [gDigits]; split_ifs <;> omega) ⟨n + 1, by omega⟩
    (by simp [gDigits])).mpr (by simp [gDigits])

theorem gApprox_lt_goldenInv (n : ℕ) : gApprox n < goldenInv := by
  change gPerturb (2 * n + 1) < goldenInv; rw [gPerturb, goldenInv_eq_infEvalInt]
  exact (GenContFract.infEvalInt_lt_iff_of_prefix_eq_odd 0 (n := 2 * n + 1) (by omega)
    (fun _ hi ↦ one_le_gDigits _ hi) (fun _ _ ↦ le_rfl)
    (fun k hk1 hk2 ↦ by dsimp [gDigits]; split_ifs <;> omega) ⟨n, rfl⟩
    (by simp [gDigits])).mpr (by simp [gDigits])

private lemma eventually_gaussMap_gPerturb_dist_lt (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j ≤ K, |GenContFract.gaussMap^[j] (gPerturb m) - goldenInv| < δ := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ; refine ⟨K + M + 2, fun m hm j hj ↦ ?_⟩
  have h1 : ∀ i, 1 ≤ i → 1 ≤ gDigits m (j + i) := fun i hi ↦ one_le_gDigits m (by omega)
  rw [gPerturb, GenContFract.iterate_gaussMap_infEvalInt_zero (fun _ hi ↦ one_le_gDigits m hi) j,
    goldenInv_eq_infEvalInt]
  have hsub := GenContFract.abs_infEvalInt_sub_lt_of_prefix_eq_same_digit 0 (n := M + 1)
    (by omega) h1 (fun _ _ ↦ le_rfl) fun k hk1 hk2 ↦ by dsimp [gDigits]; split_ifs <;> omega
  have hqM : (M : ℝ) + 1 ≤ GenContFract.cfDenSeq (fun i ↦ gDigits m (j + i)) (M + 1) := by
    exact_mod_cast GenContFract.le_cfDenSeq fun i hi _ ↦ h1 i hi
  have hq1 : (1 : ℝ) ≤ GenContFract.cfDenSeq (fun i ↦ gDigits m (j + i)) (M + 1) := by
    exact_mod_cast GenContFract.one_le_cfDenSeq fun i hi _ ↦ h1 i hi
  exact hsub.trans_le ((one_div_le_one_div_of_le (by positivity) (by nlinarith [hqM, hq1,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ GenContFract.cfDenSeq (fun i ↦ gDigits m (j + i)) M)])).trans
    hM.le)

private lemma tendsto_gaussMap_gPerturb (j : ℕ) :
    Tendsto (fun m ↦ GenContFract.gaussMap^[j] (gPerturb m)) atTop (𝓝 goldenInv) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m₀, hm₀⟩ := eventually_gaussMap_gPerturb_dist_lt j hε
  exact ⟨m₀, fun m hm ↦ by simpa [Real.dist_eq] using hm₀ m hm j le_rfl⟩

private lemma tendsto_gPerturb : Tendsto gPerturb atTop (𝓝 goldenInv) := by
  simpa using tendsto_gaussMap_gPerturb 0

theorem tendsto_gApprox : Tendsto gApprox atTop (𝓝 goldenInv) :=
  tendsto_gPerturb.comp (tendsto_atTop_mono (fun n : ℕ ↦ by dsimp; omega) tendsto_id)

private lemma alphaGaussMap_eq_gaussMap_of_mem_Ioo {α x : ℝ} (hα0 : goldenInv < α) (hα1 : α < 1)
    (hx_lo : (1 + α)⁻¹ < x) (hx_hi : x < α) : alphaGaussMap α x = GenContFract.gaussMap x := by
  have hx_pos : 0 < x := lt_trans (inv_pos.mpr (by linarith [goldenInv_pos])) hx_lo
  have hinv1 : 1 < x⁻¹ := (one_lt_inv₀ hx_pos).mpr (hx_hi.trans hα1)
  have hinv2 : x⁻¹ < 1 + α := by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (by linarith [goldenInv_pos])) hx_lo
  rw [alphaGaussMap_of_ne_zero hx_pos.ne', GenContFract.gaussMap_eq_fract_inv, Int.fract,
    (Int.floor_eq_iff (z := 1)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩,
    (Int.floor_eq_iff (z := 1)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩, Int.cast_one,
    abs_of_pos (by linarith [hα0.trans' goldenInv_pos, hinv1, hx_hi])]

private lemma classicalBrjunoSeries_gaussMap_gPerturb_le (m K : ℕ) :
    classicalBrjunoSeries (GenContFract.gaussMap^[K] (gPerturb m)) ≤
      ENNReal.ofReal (Real.log 2) := by
  have hdig : ∀ i, 1 ≤ i → 1 ≤ gDigits m (K + i) := fun i hi ↦ one_le_gDigits m (by omega)
  have hy_fract : Int.fract (GenContFract.infEvalInt 0 (fun i ↦ gDigits m (K + i))) =
      GenContFract.infEvalInt 0 (fun i ↦ gDigits m (K + i)) := Int.fract_eq_self.mpr
    ⟨(GenContFract.infEvalInt_zero_pos hdig).le, GenContFract.infEvalInt_zero_lt_one hdig⟩
  rw [gPerturb, GenContFract.iterate_gaussMap_infEvalInt_zero (fun _ hi ↦ one_le_gDigits m hi) K,
    classicalBrjunoSeries_of_irrational (GenContFract.irrational_infEvalInt 0 hdig)]
  refine (tsum_le_tsum fun k ↦ ?_).trans_eq
    (tsum_ite_eq (m - (K + 1)) (fun _ ↦ ENNReal.ofReal (Real.log 2)))
  rw [hy_fract, GenContFract.cfDigit_infEvalInt_zero hdig (by omega)]
  have hdig_cf : ∀ i, 1 ≤ i → 1 ≤ GenContFract.cfDigit
      (GenContFract.infEvalInt 0 (fun j ↦ gDigits m (K + j))) i := fun i hi ↦ by
    rw [GenContFract.cfDigit_infEvalInt_zero hdig hi]; exact hdig i hi
  have hden : (1 : ℝ) ≤ GenContFract.cfDenSeq
      (GenContFract.cfDigit (GenContFract.infEvalInt 0 (fun j ↦ gDigits m (K + j)))) k := by
    exact_mod_cast GenContFract.one_le_cfDenSeq (fun i hi _ ↦ hdig_cf i hi)
  by_cases hm : K + (k + 1) = m
  · have hdg : gDigits m (K + (k + 1)) = 2 := by dsimp [gDigits]; split_ifs; omega
    have hk : k = m - (K + 1) := by omega
    rw [hdg, ← hk]; simp only [↓reduceIte, Nat.cast_ofNat]
    exact ENNReal.ofReal_le_ofReal (div_le_self (Real.log_nonneg (by norm_num)) hden)
  · have hdg : gDigits m (K + (k + 1)) = 1 := by dsimp [gDigits]; split_ifs; omega
    rw [hdg]; simp

private lemma alphaOrbit_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) (j : ℕ) :
    alphaOrbit α goldenInv j = goldenInv := by
  induction j with
  | zero => rw [alphaOrbit_zero]; exact alphaMod_eq_self hα1 goldenInv_pos.le hα0
  | succ j ih => rw [alphaOrbit_succ, ih, alphaGaussMap_goldenInv hα0 hα1]

private lemma alphaBeta_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) (j : ℕ) :
    alphaBeta α goldenInv j = goldenInv ^ j := by
  induction j with | zero => simp | succ j ih =>
    rw [alphaBeta_succ, ih, alphaOrbit_goldenInv hα0 hα1, pow_succ]

private lemma limsup_brjunoFun_gPerturb_comp_le {α : ℝ} (hα0 : goldenInv < α) (hα1 : α < 1)
    {φ : ℕ → ℕ} (hφ : ∀ n, n ≤ φ n) :
    Filter.limsup (fun n ↦ brjunoFun α (gPerturb (φ n))) atTop ≤ brjunoFun α goldenInv := by
  have hα_half : (1 : ℝ) / 2 ≤ α := (one_half_lt_goldenInv.trans hα0).le
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.log 2) + 8
  have hC_ne : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, by norm_num⟩
  have hinv_lt : (1 + α)⁻¹ < goldenInv := by
    rw [← inv_inv goldenInv, ← goldenVal_eq_inv_goldenInv, goldenVal_eq_one_add_goldenInv]
    exact inv_strictAnti₀ (by linarith [goldenInv_pos]) (by linarith)
  have ht_φ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hK_bound : ∀ K : ℕ, Filter.limsup (fun n ↦ brjunoFun α (gPerturb (φ n))) atTop ≤
      brjunoFun α goldenInv + ENNReal.ofReal (goldenInv ^ (K + 1)) * C := by
    intro K; obtain ⟨m₀, hm₀⟩ := eventually_gaussMap_gPerturb_dist_lt (K + 1)
      (lt_min (sub_pos.mpr hinv_lt) (sub_pos.mpr hα0))
    have hmem : ∀ n ≥ m₀, ∀ j ≤ K + 1,
        (1 + α)⁻¹ < GenContFract.gaussMap^[j] (gPerturb (φ n)) ∧
          GenContFract.gaussMap^[j] (gPerturb (φ n)) < α := fun n hn j hj ↦ by
      have hdist := abs_lt.mp (hm₀ (φ n) (hn.trans (hφ n)) j hj)
      exact ⟨by linarith [min_le_left (goldenInv - (1 + α)⁻¹) (α - goldenInv)],
        by linarith [min_le_right (goldenInv - (1 + α)⁻¹) (α - goldenInv)]⟩
    have horb_eq : ∀ n ≥ m₀, ∀ j ≤ K + 1,
        (alphaGaussMap α)^[j] (gPerturb (φ n)) = GenContFract.gaussMap^[j] (gPerturb (φ n)) := by
      intro n hn j hj; induction j with | zero => rfl | succ j ih =>
        have hjmem := hmem n hn j (Nat.le_of_succ_le hj)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj),
          alphaGaussMap_eq_gaussMap_of_mem_Ioo hα0 hα1 hjmem.1 hjmem.2]
    have hbound : ∀ᶠ n in atTop, brjunoFun α (gPerturb (φ n)) ≤
        ENNReal.ofReal (brjunoPartialSum α (gPerturb (φ n)) K) +
          ENNReal.ofReal (alphaBeta α (gPerturb (φ n)) (K + 1)) * C :=
      eventually_atTop.mpr ⟨m₀, fun n hn ↦ by
        rw [brjunoFun_eq_partialSum_add hα_half hα1.le (x := gPerturb (φ n))
          (GenContFract.irrational_infEvalInt 0 fun _ hi ↦ one_le_gDigits (φ n) hi)
          (gPerturb_mem_Ioo (φ n)).1 (hmem n hn 0 (Nat.zero_le _)).2 K,
          horb_eq n hn (K + 1) le_rfl]
        exact add_le_add le_rfl (mul_le_mul' le_rfl
          ((brjunoFun_le_classicalBrjunoSeries_add hα_half hα1.le _).trans
            (add_le_add (classicalBrjunoSeries_gaussMap_gPerturb_le (φ n) (K + 1)) le_rfl)))⟩
    have ht_orb (j : ℕ) (hj : j ≤ K + 1) :
        Tendsto (fun n ↦ alphaOrbit α (gPerturb (φ n)) j) atTop (𝓝 goldenInv) :=
      ((tendsto_gaussMap_gPerturb j).comp ht_φ).congr' (eventually_atTop.mpr ⟨m₀, fun n hn ↦ by
        dsimp only [Function.comp_def]
        rw [alphaOrbit_eq_iterate hα1.le (gPerturb_mem_Ioo (φ n)).1.le
          (hmem n hn 0 (Nat.zero_le _)).2, horb_eq n hn j hj]⟩)
    have ht_beta (j : ℕ) (hj : j ≤ K + 1) :
        Tendsto (fun n ↦ alphaBeta α (gPerturb (φ n)) j) atTop (𝓝 (goldenInv ^ j)) := by
      induction j with | zero => simp | succ j ih =>
        simpa [alphaBeta_succ, pow_succ] using
          (ih (Nat.le_of_succ_le hj)).mul (ht_orb j (Nat.le_of_succ_le hj))
    have hlog (j : ℕ) (hj : j ≤ K + 1) :
        Tendsto (fun n ↦ Real.log (1 / alphaOrbit α (gPerturb (φ n)) j)) atTop
          (𝓝 (Real.log (1 / goldenInv))) :=
      (Real.continuousAt_log (div_pos one_pos goldenInv_pos).ne').tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div (ht_orb j hj) goldenInv_pos.ne')
    have ht_ps : ∀ k ≤ K, Tendsto (fun n ↦ brjunoPartialSum α (gPerturb (φ n)) k) atTop
        (𝓝 (brjunoPartialSum α goldenInv k)) := by
      intro k hk; induction k with
      | zero =>
        simpa [brjunoPartialSum_zero, alphaOrbit_goldenInv hα0 hα1.le 0] using hlog 0 (by omega)
      | succ k ih =>
        simp_rw [brjunoPartialSum_succ, alphaBeta_goldenInv hα0 hα1.le (k + 1),
          alphaOrbit_goldenInv hα0 hα1.le (k + 1)]
        exact (ih (by omega)).add ((ht_beta (k + 1) (by omega)).mul (hlog (k + 1) (by omega)))
    have ht_rhs := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht_ps K le_rfl)).add
      (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (ht_beta (K + 1) le_rfl)) (Or.inr hC_ne))
    have hps_le : ENNReal.ofReal (brjunoPartialSum α goldenInv K) ≤ brjunoFun α goldenInv := by
      rw [brjunoPartialSum_def, brjunoFun_of_irrational irrational_goldenInv,
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
          rw [alphaBeta_goldenInv hα0 hα1.le j, alphaOrbit_goldenInv hα0 hα1.le j]
          exact mul_nonneg (pow_nonneg goldenInv_pos.le j)
            (Real.log_nonneg (one_le_one_div goldenInv_pos goldenInv_lt_one.le))]
      exact sum_le_tsum (Finset.range (K + 1))
    exact ((Filter.limsup_le_limsup hbound).trans_eq ht_rhs.limsup_eq).trans
      (add_le_add hps_le le_rfl)
  exact ge_of_tendsto (show Tendsto _ atTop (𝓝 (brjunoFun α goldenInv)) by
    simpa [Function.comp_def] using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one goldenInv_pos.le goldenInv_lt_one).comp
          (tendsto_add_atTop_nat 1))) (Or.inr hC_ne))) (Eventually.of_forall hK_bound)

/-- Upper-liminf bound for $B_\alpha(g_n)$ at any $\alpha \in (g, 1)$. -/
theorem limsup_brjunoFun_gApprox_le {α : ℝ} (hα0 : goldenInv < α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ brjunoFun α (gApprox n)) atTop ≤ brjunoFun α goldenInv :=
  limsup_brjunoFun_gPerturb_comp_le hα0 hα1 fun n ↦ by omega

/-! ### Items (ii)–(iii) and Failure of Lower Semicontinuity -/

private lemma liminf_le_limsup_comp {f : ℝ → ℝ≥0∞} {l : Filter ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop l) : Filter.liminf f l ≤ Filter.limsup (fun n ↦ f (u n)) atTop :=
  (Filter.liminf_le_of_le (u := f) (by isBoundedDefault) fun _ hb ↦
    Filter.le_liminf_of_le (u := fun n ↦ f (u n)) (by isBoundedDefault) (hu.eventually hb)).trans
    Filter.liminf_le_limsup

private lemma limsup_add_mul_le {u v w : ℕ → ℝ≥0∞} {u₀ v₀ w₀ : ℝ≥0∞}
    (hu₀ : u₀ ≠ ⊤) (hv₀ : v₀ ≠ ⊤) (hw₀ : w₀ ≠ ⊤) (hu : Tendsto u atTop (𝓝 u₀))
    (hv : Tendsto v atTop (𝓝 v₀)) (hw : Filter.limsup w atTop ≤ w₀) :
    Filter.limsup (fun n ↦ u n + v n * w n) atTop ≤ u₀ + v₀ * w₀ := by
  have hε (ε : ℝ) (hε_pos : 0 < ε) : Filter.limsup (fun n ↦ u n + v n * w n) atTop ≤
      (u₀ + ENNReal.ofReal ε) + (v₀ + ENNReal.ofReal ε) * (w₀ + ENNReal.ofReal ε) := by
    have hε0 := (ENNReal.ofReal_pos.mpr hε_pos).ne'
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hu.eventually (Iio_mem_nhds (ENNReal.lt_add_right hu₀ hε0)),
      hv.eventually (Iio_mem_nhds (ENNReal.lt_add_right hv₀ hε0)),
      Filter.eventually_lt_of_limsup_lt (hw.trans_lt (ENNReal.lt_add_right hw₀ hε0))]
      with n hnu hnv hnw
    exact add_le_add hnu.le (mul_le_mul' hnv.le hnw.le)
  have h_add (c : ℝ≥0∞) : Tendsto (fun ε : ℝ ↦ c + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c)).add
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
    rw [ENNReal.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ((h_add u₀).add (ENNReal.Tendsto.mul (h_add v₀) (Or.inr hw₀) (h_add w₀)
    (Or.inr hv₀))) (eventually_nhdsWithin_of_forall hε)

/-- **Example 3.4(ii)**: right lower semicontinuity holds at $\hat\alpha_a$:
$\liminf_{x \to \hat\alpha_a^+} B_{\hat\alpha_a}(x) = B_{\hat\alpha_a}(\hat\alpha_a)$. -/
theorem liminf_brjunoFun_counterexampleAlpha_nhdsGT {a : ℕ} (ha : 2 ≤ a) :
    Filter.liminf (brjunoFun (counterexampleAlpha a))
      (nhdsWithin (counterexampleAlpha a) (Ioi (counterexampleAlpha a))) =
      brjunoFun (counterexampleAlpha a) (counterexampleAlpha a) := by
  set α := counterexampleAlpha a; have hg := goldenInv_pos
  have hα_sub : 1 - α = ((a : ℝ) + 1 + goldenInv)⁻¹ := one_sub_counterexampleAlpha a
  have hα_half : 1 / 2 < α := one_half_lt_counterexampleAlpha ha
  have hα_lt : α < 1 := counterexampleAlpha_lt_one a
  have hg_lt : goldenInv < α := goldenInv_lt_counterexampleAlpha ha
  obtain ⟨hself, heval, _⟩ := brjunoFun_counterexampleAlpha_self ha
  have hBg_ne : brjunoFun α goldenInv ≠ ⊤ := brjunoFun_goldenInv_ne_top hg_lt hα_lt.le
  have h1x {y : ℝ} (hy0 : α < y) (hy1 : y < 1) : brjunoFun α y = brjunoFun α (1 - y) := by
    simpa [sub_sub_cancel] using
      brjunoFun_one_sub_of_mem_Ioo hα_half.le hα_lt.le (sub_pos.mpr hy1) (by linarith)
  refine le_antisymm ?_ ?_
  · let gAbove : ℕ → ℝ := fun n ↦ gPerturb (2 * n + 2)
    let x : ℕ → ℝ := fun n ↦ 1 - ((a : ℝ) + 1 + gAbove n)⁻¹
    have ht_gA : Tendsto gAbove atTop (𝓝 goldenInv) :=
      tendsto_gPerturb.comp (tendsto_atTop_mono (fun n : ℕ ↦ by dsimp; omega) tendsto_id)
    have hx_gt (n : ℕ) : α < x n := by
      have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1 + goldenInv)
        (add_lt_add_right (goldenInv_lt_gPerturb_even n) ((a : ℝ) + 1))
      dsimp [x]; linarith [hα_sub, hinv]
    have ht_ag : Tendsto (fun n ↦ (a : ℝ) + 1 + gAbove n) atTop (𝓝 ((a : ℝ) + 1 + goldenInv)) :=
      tendsto_const_nhds.add ht_gA
    have ht_x : Tendsto x atTop (𝓝[>] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x
        (by simpa [show 1 - ((a : ℝ) + 1 + goldenInv)⁻¹ = α by linarith [hα_sub]] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (ht_ag.inv₀ (by positivity)))
        (Eventually.of_forall hx_gt)
    have hBx : ∀ᶠ n in atTop, brjunoFun α (x n) =
        ENNReal.ofReal (Real.log ((a : ℝ) + 1 + gAbove n)) +
          ENNReal.ofReal (((a : ℝ) + 1 + gAbove n)⁻¹) * brjunoFun α (gAbove n) := by
      refine (ht_gA.eventually (Iio_mem_nhds hg_lt)).mono fun n hn ↦ ?_
      have h1sub : 1 - x n = ((a : ℝ) + 1 + gAbove n)⁻¹ := by dsimp [x]; ring
      have hy_pos : 0 < 1 - x n :=
        h1sub ▸ inv_pos.mpr (by have := (gPerturb_mem_Ioo (2 * n + 2)).1; positivity)
      rw [h1x (hx_gt n) (sub_pos.mp hy_pos), brjunoFun_eq_add_mul hα_half hα_lt.le hy_pos
        (by linarith [hx_gt n]), h1sub, show alphaGaussMap α (((a : ℝ) + 1 + gAbove n)⁻¹) =
        gAbove n by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
          alphaGaussMap_nat_add_inv (a + 1) (gPerturb_mem_Ioo _).1 hn hα_lt.le,
        Real.log_inv, neg_neg]
    refine (liminf_le_limsup_comp ht_x).trans
      ((Filter.limsup_le_limsup (hBx.mono fun _ hn ↦ hn.le)).trans ?_)
    rw [hself, heval]
    exact limsup_add_mul_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hBg_ne
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_log (by positivity)).tendsto.comp ht_ag))
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht_ag.inv₀ (by positivity)))
      (limsup_brjunoFun_gPerturb_comp_le hg_lt hα_lt fun n ↦ by omega)
  · have hle : ∀ᶠ x in 𝓝[>] α, ENNReal.ofReal (-Real.log (1 - x)) +
        ENNReal.ofReal (1 - x) * brjunoFun α goldenInv ≤ brjunoFun α x := by
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hα_lt))]
        with x hx
      rw [h1x hx.1 hx.2, brjunoFun_eq_add_mul hα_half hα_lt.le
        (sub_pos.mpr hx.2) (by linarith [Set.mem_Ioi.mp hx.1])]
      refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
      rw [brjunoFun_goldenInv hg_lt hα_lt.le, ← brjunoFun_goldenInv goldenInv_lt_one le_rfl]
      exact (brjunoFun_one_ge_goldenInv _).trans
        (brjunoFun_one_le_brjunoFun hα_half.le hα_lt.le _)
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] α) (𝓝 (1 - α)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have ht_low : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (-Real.log (1 - x)) +
        ENNReal.ofReal (1 - x) * brjunoFun α goldenInv) (𝓝[>] α) (𝓝 (brjunoFun α α)) := by
      simpa [Function.comp_def, show ENNReal.ofReal (-Real.log (1 - α)) +
          ENNReal.ofReal (1 - α) * brjunoFun α goldenInv = brjunoFun α α by
        rw [hself, heval, hα_sub, Real.log_inv, neg_neg]] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((Real.continuousAt_log (sub_pos.mpr hα_lt).ne').neg).tendsto.comp h1)).add
          (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1)
            (Or.inr hBg_ne))
    exact ht_low.liminf_eq ▸ Filter.liminf_le_liminf hle

/-- **Example 3.4(iii)**: strict drop on the left at $\hat\alpha_a$:
$\liminf_{x \to \hat\alpha_a^-} B_{\hat\alpha_a}(x) < B_{\hat\alpha_a}(\hat\alpha_a)$. -/
theorem liminf_brjunoFun_counterexampleAlpha_nhdsLT {a : ℕ} (ha : 2 ≤ a) :
    Filter.liminf (brjunoFun (counterexampleAlpha a))
      (nhdsWithin (counterexampleAlpha a) (Iio (counterexampleAlpha a))) <
      brjunoFun (counterexampleAlpha a) (counterexampleAlpha a) := by
  set α := counterexampleAlpha a
  have hg := goldenInv_pos; have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hα_def : α = (1 + ((a : ℝ) + goldenInv)⁻¹)⁻¹ := counterexampleAlpha_def a
  have hα_half : 1 / 2 < α := one_half_lt_counterexampleAlpha ha
  have hα_lt : α < 1 := counterexampleAlpha_lt_one a
  have hg_lt : goldenInv < α := goldenInv_lt_counterexampleAlpha ha
  obtain ⟨hself, heval, _⟩ := brjunoFun_counterexampleAlpha_self ha
  let u : ℕ → ℝ := fun n ↦ (1 + ((a : ℝ) + gApprox n)⁻¹)⁻¹
  let v : ℕ → ℝ := fun n ↦ ((a : ℝ) + gApprox n)⁻¹
  have hg_pos (n : ℕ) : 0 < gApprox n := (gPerturb_mem_Ioo (2 * n + 1)).1
  have hu_pos (n : ℕ) : 0 < u n := by have := hg_pos n; dsimp [u]; positivity
  have hv_pos (n : ℕ) : 0 < v n := by have := hg_pos n; dsimp [v]; positivity
  have hu_lt (n : ℕ) : u n < α := by
    have := hg_pos n; rw [hα_def]
    exact inv_strictAnti₀ (by positivity) (add_lt_add_right (inv_strictAnti₀ (by positivity)
      (by linarith [gApprox_lt_goldenInv n] : (a : ℝ) + gApprox n < (a : ℝ) + goldenInv)) (1 : ℝ))
  have hv_lt (n : ℕ) : v n < α :=
    (by have := hg_pos n; dsimp [v]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        linarith : v n < 1 / 2).trans hα_half
  have hBu (n : ℕ) : brjunoFun α (u n) =
      ENNReal.ofReal (-Real.log (u n) + u n * (-Real.log (v n))) +
        ENNReal.ofReal (u n * v n) * brjunoFun α (gApprox n) := by
    have h1 := brjunoFun_eq_add_mul hα_half hα_lt.le (hu_pos n) (hu_lt n)
    have h2 := brjunoFun_eq_add_mul hα_half hα_lt.le (hv_pos n) (hv_lt n)
    rw [show alphaGaussMap α (u n) = v n by
      simpa [u, v] using alphaGaussMap_nat_add_inv 1 (hv_pos n) (hv_lt n) hα_lt.le] at h1
    rw [alphaGaussMap_nat_add_inv a (hg_pos n) ((gApprox_lt_goldenInv n).trans hg_lt) hα_lt.le]
      at h2
    rw [h1, h2, mul_add, ← add_assoc, ← ENNReal.ofReal_mul (hu_pos n).le, ← ENNReal.ofReal_add
      (neg_nonneg.mpr (Real.log_nonpos (hu_pos n).le ((hu_lt n).trans hα_lt).le))
      (mul_nonneg (hu_pos n).le
        (neg_nonneg.mpr (Real.log_nonpos (hv_pos n).le ((hv_lt n).trans hα_lt).le))),
      ← mul_assoc, ← ENNReal.ofReal_mul (hu_pos n).le]
  have ht_v : Tendsto v atTop (𝓝 (((a : ℝ) + goldenInv)⁻¹)) :=
    (tendsto_const_nhds.add tendsto_gApprox).inv₀ (by positivity)
  have ht_u : Tendsto u atTop (𝓝 α) := by
    simpa [u, v, hα_def] using (tendsto_const_nhds.add ht_v).inv₀ (by positivity)
  have ht_uv : Tendsto (fun n ↦ ENNReal.ofReal (u n * v n)) atTop
      (𝓝 (ENNReal.ofReal (((a : ℝ) + 1 + goldenInv)⁻¹))) := by
    simpa [Function.comp_def, show α * ((a : ℝ) + goldenInv)⁻¹ = ((a : ℝ) + 1 + goldenInv)⁻¹ by
      rw [hα_def]; field_simp; ring] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht_u.mul ht_v)
  have ht_log : Tendsto (fun n ↦ ENNReal.ofReal (-Real.log (u n) + u n * (-Real.log (v n)))) atTop
      (𝓝 (ENNReal.ofReal (Real.log ((a : ℝ) + 1 + goldenInv) +
        (α - 1) * Real.log ((a : ℝ) + goldenInv)))) := by
    have h1 : (0 : ℝ) < (a : ℝ) + goldenInv := by positivity
    have hL0 : -Real.log α + α * Real.log ((a : ℝ) + goldenInv) =
        Real.log ((a : ℝ) + 1 + goldenInv) + (α - 1) * Real.log ((a : ℝ) + goldenInv) := by
      rw [hα_def, Real.log_inv, neg_neg, show 1 + ((a : ℝ) + goldenInv)⁻¹ =
        ((a : ℝ) + 1 + goldenInv) / ((a : ℝ) + goldenInv) by field_simp [h1.ne']; ring,
        Real.log_div (by positivity) h1.ne']; ring
    simpa [Function.comp_def, hL0] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((Real.continuousAt_log (hg.trans hg_lt).ne').neg).tendsto.comp ht_u).add
        (ht_u.mul (((Real.continuousAt_log (inv_pos.mpr h1).ne').neg).tendsto.comp ht_v)))
  have hBg_ne : brjunoFun α goldenInv ≠ ⊤ := brjunoFun_goldenInv_ne_top hg_lt hα_lt.le
  refine ((liminf_le_limsup_comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ht_u
    (Eventually.of_forall hu_lt))).trans (by
      simp_rw [hBu]; exact limsup_add_mul_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hBg_ne
        ht_log ht_uv (limsup_brjunoFun_gApprox_le hg_lt hα_lt))).trans_lt ?_
  rw [hself, heval]
  have hlog_neg : (α - 1) * Real.log ((a : ℝ) + goldenInv) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hα_lt) (Real.log_pos (by linarith))
  exact ENNReal.add_lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg_ne)
    ((ENNReal.ofReal_lt_ofReal_iff
      (Real.log_pos (by linarith : (1 : ℝ) < (a : ℝ) + 1 + goldenInv))).mpr (by linarith))

/-- Failure of lower semicontinuity of $B_{\hat\alpha_a}$ on $(0, 1)$. -/
theorem not_lowerSemicontinuousOn_brjunoFun_counterexampleAlpha_Ioo {a : ℕ} (ha : 2 ≤ a) :
    ¬ LowerSemicontinuousOn (brjunoFun (counterexampleAlpha a)) (Ioo 0 1) := by
  intro hLSC; set α := counterexampleAlpha a
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨goldenInv_pos.trans (goldenInv_lt_counterexampleAlpha ha), counterexampleAlpha_lt_one a⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between (liminf_brjunoFun_counterexampleAlpha_nhdsLT ha)
  exact not_le_of_gt hy1 (Filter.le_liminf_of_le (by isBoundedDefault)
    (((hLSC α hα_mem y hy2).filter_mono
      (isOpen_Ioo.nhdsWithin_eq hα_mem ▸ nhdsWithin_le_nhds)).mono fun _ h ↦ h.le))

/-- Failure of global lower semicontinuity of $B_{\hat\alpha_a}$ on $\mathbb{R}$. -/
theorem not_lowerSemicontinuous_brjunoFun_counterexampleAlpha {a : ℕ} (ha : 2 ≤ a) :
    ¬ LowerSemicontinuous (brjunoFun (counterexampleAlpha a)) :=
  fun h ↦ not_lowerSemicontinuousOn_brjunoFun_counterexampleAlpha_Ioo ha
    (h.lowerSemicontinuousOn _)

end Papers.arxiv_2401_17679
