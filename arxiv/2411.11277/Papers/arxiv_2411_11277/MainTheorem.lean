module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.MWU
public import Papers.arxiv_2411_11277.MWUSolver
public import Papers.arxiv_2411_11277.Rounding
public import Papers.arxiv_2411_11277.RoundingMPC
public import Papers.arxiv_2411_11277.Subsampling
public import Papers.arxiv_2411_11277.MPCGreedy
public import Papers.arxiv_2411_11277.MPCCombinators
public import Papers.arxiv_2411_11277.MainPipeline
import Cslib.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Main Theorems for Massively Parallel Maximum Coverage (`arxiv-2411.11277`)

This module combines the universe subsampling stage (`Subsampling.lean`) with the fixed-universe
solver (`MainPipeline.lean`) to prove Theorem 1 (`main.tex:123-125`) and the space-round tradeoff
(`main.tex:129`).

## Main definitions

* `mainEffectiveN`: effective subsampled universe cap `max m (min n N_sub)`, achieving both
  `n`-independent round complexity (`≤ N_sub`) and `ε`-independent `Õ(n)` bandwidth (`≤ max m n`).
* `mainCoreProtocol`, `mainProtocol`, `mainWideProtocol`: constructive end-to-end randomized MPC
  protocols for Theorem 1 (`main.tex:123-125`) and the wide-memory tradeoff (`main.tex:129`).

## Main results

* `thm_main`: Theorem 1 (`main.tex:123-125`), achieving a `(1 - e⁻¹ - ε)`-approximation with
  probability `≥ 1 - m^(-d)` in `O((1/(c_k³ ε³)) · log m · (log(1/(c_k ε)) + log m + log d) +
  (d / ε) · log m)` rounds (independent of `n`) and `Õ(n)` strict symmetric bandwidth.
* `thm_main_space_tradeoff`: Space-round tradeoff (`main.tex:129`), reducing the LP factor by
  `1 / (c_k ε)` at `Õ(n / (c_k ε))` strict symmetric bandwidth.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Auxiliary Probability and Monotonicity Lemmas -/

/-- Two-stage union bound for `PMF.bind`: if `p` lands outside `good` with probability at most
`δ₁` and every `a ∈ good` fails event `E` under `f a` with probability at most `δ₂`, then
`p.bind f` fails `E` with probability at most `δ₁ + δ₂`. -/
private theorem pmf_bind_toOuterMeasure_toReal_le {α β : Type*} (p : PMF α) (f : α → PMF β)
    (good : Set α) (E : Set β) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hp : (p.toOuterMeasure goodᶜ).toReal ≤ δ₁)
    (hf : ∀ a ∈ good, ((f a).toOuterMeasure E).toReal ≤ δ₂) :
    ((p.bind f).toOuterMeasure E).toReal ≤ δ₁ + δ₂ := by
  classical
  have hle1_fa : ∀ a, (f a).toOuterMeasure E ≤ 1 := fun a ↦ by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun b ↦ Set.indicator_le_self E (f a) b).trans_eq (f a).tsum_coe
  have hle1_p : ∀ s : Set α, p.toOuterMeasure s ≤ 1 := fun s ↦ by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun a ↦ Set.indicator_le_self s p a).trans_eq p.tsum_coe
  have hbind_eq : (p.bind f).toOuterMeasure E = ∑' a, p a * (f a).toOuterMeasure E := by
    rw [PMF.toOuterMeasure_apply]
    have h1 : ∀ b, E.indicator (p.bind f) b = ∑' a, p a * E.indicator (f a) b := fun b ↦ by
      by_cases hb : b ∈ E
      · simp [Set.indicator_of_mem hb, PMF.bind_apply]
      · simp [Set.indicator_of_notMem hb]
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]
  have hterm : ∀ a, p a * (f a).toOuterMeasure E ≤
      goodᶜ.indicator p a + p a * ENNReal.ofReal δ₂ := fun a ↦ by
    by_cases ha : a ∈ good
    · have hfa_le : (f a).toOuterMeasure E ≤ ENNReal.ofReal δ₂ := by
        have hne : (f a).toOuterMeasure E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle1_fa a)
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal (hf a ha)
      exact (mul_le_mul_of_nonneg_left hfa_le zero_le).trans (le_add_left le_rfl)
    · have ha' : a ∈ goodᶜ := ha
      rw [Set.indicator_of_mem ha']
      exact (mul_le_mul_of_nonneg_left (hle1_fa a) zero_le).trans
        (by rw [mul_one]; exact le_add_right le_rfl)
  have hsum_le : (p.bind f).toOuterMeasure E ≤ p.toOuterMeasure goodᶜ + ENNReal.ofReal δ₂ := by
    rw [hbind_eq]
    calc
      ∑' a, p a * (f a).toOuterMeasure E
          ≤ ∑' a, (goodᶜ.indicator p a + p a * ENNReal.ofReal δ₂) := tsum_le_tsum hterm
      _ = (∑' a, goodᶜ.indicator p a) + ∑' a, p a * ENNReal.ofReal δ₂ := tsum_add
      _ = p.toOuterMeasure goodᶜ + (∑' a, p a) * ENNReal.ofReal δ₂ := by
            rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
      _ = p.toOuterMeasure goodᶜ + ENNReal.ofReal δ₂ := by rw [p.tsum_coe, one_mul]
  have hrhs_ne : p.toOuterMeasure goodᶜ + ENNReal.ofReal δ₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (hle1_p goodᶜ),
      ENNReal.ofReal_ne_top⟩
  calc
    ((p.bind f).toOuterMeasure E).toReal
        ≤ (p.toOuterMeasure goodᶜ + ENNReal.ofReal δ₂).toReal :=
          ENNReal.toReal_mono hrhs_ne hsum_le
    _ = (p.toOuterMeasure goodᶜ).toReal + (ENNReal.ofReal δ₂).toReal :=
          ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hle1_p goodᶜ))
            ENNReal.ofReal_ne_top
    _ = (p.toOuterMeasure goodᶜ).toReal + δ₂ := by rw [ENNReal.toReal_ofReal hδ₂]
    _ ≤ δ₁ + δ₂ := by linarith

/-- Support-restricted monotonicity of `PMF.toOuterMeasure`. -/
private theorem pmf_toOuterMeasure_mono_support {α : Type*} (p : PMF α) {s t : Set α}
    (h : ∀ a ∈ p.support, a ∈ s → a ∈ t) :
    p.toOuterMeasure s ≤ p.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases has : a ∈ s
    · simp [Set.indicator_of_mem has, Set.indicator_of_mem (h a ha has)]
    · simp [Set.indicator_of_notMem has]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [Set.indicator, ha]

/-- For `2 ≤ m`, `((m : ℝ) ^ (d + 1))⁻¹ + ((m : ℝ) ^ (d + 1))⁻¹ ≤ ((m : ℝ) ^ d)⁻¹`. -/
private theorem two_mul_inv_pow_succ_le {m d : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ (d + 1))⁻¹ + ((m : ℝ) ^ (d + 1))⁻¹ ≤ ((m : ℝ) ^ d)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  rw [pow_succ, mul_inv, show ((m : ℝ) ^ d)⁻¹ * (m : ℝ)⁻¹ + ((m : ℝ) ^ d)⁻¹ * (m : ℝ)⁻¹ =
    ((m : ℝ) ^ d)⁻¹ * (2 * (m : ℝ)⁻¹) by ring]
  have h2inv : 2 * (m : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hm_pos]; exact hm_ge2
  nlinarith [inv_pos.mpr hpow_pos]

/-- Threshold analysis for `subsampleThresh`: when `optCoverage S k > 0`, either `t = D` (so
`pHat = 1` and `(activeUniverse S).card ≤ subsampleTargetBound`) or `t < D` (so `pHat` meets
the lower bound of `subsample_preserves_approx` and `2 * pHat * |activeUniverse S| ≤ N_sub`). -/
private theorem subsample_thresh_analysis {n m k d : ℕ} (hm : 2 ≤ m) (hk_le : k ≤ m)
    {c_k ε_s : ℝ} (hc_pos : 0 < c_k) (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε_s)
    (S : Fin m → Finset (Fin n)) (hopt_pos : 0 < optCoverage S k) :
    let n' := (activeUniverse S).card
    let D := max 1 (2 * n)
    let t := subsampleThresh n m d n' c_k ε_s
    let pHat : ℝ := (t : ℝ) / (D : ℝ)
    let N_sub := subsampleTargetBound m d c_k ε_s
    (t = D ∧ pHat = 1 ∧ n' ≤ N_sub) ∨
    (t < D ∧
      6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (ε_s ^ 2 * (optCoverage S k : ℝ)) ≤ pHat ∧
      2 * pHat * (n' : ℝ) ≤ (N_sub : ℝ)) := by
  intro n' D t pHat N_sub
  have hn'_pos : 0 < n' := by
    have hle : optCoverage S k ≤ n' := by
      obtain ⟨I, _, hIeq⟩ := exists_optCoverage S k
      rw [← hIeq]
      exact Finset.card_le_card
        (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ I))
    omega
  have hn'_le_n : n' ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hn_pos : 0 < n := lt_of_lt_of_le hn'_pos hn'_le_n
  have hD_eq : D = 2 * n := max_eq_right (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by rw [hD_eq]; positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hck_n'_le_opt : c_k * (n' : ℝ) ≤ (optCoverage S k : ℝ) := by
    have hnat : k * n' ≤ m * optCoverage S k := optCoverage_ge_div_mul_active S hk_le
    have hR : (k : ℝ) * (n' : ℝ) ≤ (m : ℝ) * (optCoverage S k : ℝ) := by exact_mod_cast hnat
    have h1 : (m : ℝ) * (c_k * (n' : ℝ)) ≤ (m : ℝ) * (optCoverage S k : ℝ) := by
      have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hk_omega hn'_nn
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  let Q : ℝ := 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (ε_s ^ 2 * c_k * (n' : ℝ))
  let pReq : ℝ := min 1 Q
  have hQ_nn : 0 ≤ Q := by positivity
  have hpReq_nn : 0 ≤ pReq := le_min (by norm_num) hQ_nn
  have ht_eq : t = min D (Nat.ceil (pReq * (D : ℝ))) := by
    dsimp only [t, D, pReq, Q]
    exact subsampleThresh_eq_of_pos hn'_pos.ne' c_k ε_s
  have hNsub_ge : 12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2) + 2 ≤
      (N_sub : ℝ) := by
    have h1 : Nat.ceil (12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2)) + 2 ≤
        N_sub := le_max_right _ _
    have h2 := Nat.le_ceil (12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2))
    have h3 : (Nat.ceil (12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2)) : ℝ) + 2 ≤
        (N_sub : ℝ) := by exact_mod_cast h1
    linarith
  by_cases htD : t = D
  · left
    refine ⟨htD, ?_, ?_⟩
    · simp only [pHat, htD, div_self hD_pos.ne']
    · have hD_le_ceil : D ≤ Nat.ceil (pReq * (D : ℝ)) := by
        rw [ht_eq] at htD
        exact min_eq_left_iff.mp htD
      have hceil_lt : (Nat.ceil (pReq * (D : ℝ)) : ℝ) < pReq * (D : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hD_lt : (D : ℝ) < pReq * (D : ℝ) + 1 :=
        lt_of_le_of_lt (by exact_mod_cast hD_le_ceil) hceil_lt
      have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by rw [hD_eq]; exact_mod_cast (by omega : 2 ≤ 2 * n)
      have hpReq_gt_half : (1 / 2 : ℝ) < pReq := by nlinarith
      have hQ_gt_half : (1 / 2 : ℝ) < Q := lt_of_lt_of_le hpReq_gt_half (min_le_right _ _)
      have hn'_lt : (n' : ℝ) < 12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2) := by
        have hden_pos : 0 < ε_s ^ 2 * c_k * (n' : ℝ) := by positivity
        have hmul := (lt_div_iff₀ hden_pos).mp hQ_gt_half
        rw [lt_div_iff₀ (by positivity : 0 < c_k * ε_s ^ 2)]
        linarith
      exact_mod_cast (show (n' : ℝ) ≤ (N_sub : ℝ) by linarith)
  · right
    have ht_lt : t < D := lt_of_le_of_ne (by rw [ht_eq]; exact Nat.min_le_left _ _) htD
    have ht_ceil : t = Nat.ceil (pReq * (D : ℝ)) := by
      rw [ht_eq] at ht_lt ⊢
      exact Nat.min_eq_right (by omega)
    have hpReq_lt1 : pReq < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (D : ℝ) ≤ pReq * (D : ℝ) := by nlinarith
      have h2 : D ≤ Nat.ceil (pReq * (D : ℝ)) := by
        have := h1.trans (Nat.le_ceil _)
        exact_mod_cast this
      omega
    have hpReq_eq_Q : pReq = Q := by
      have hQ_lt1 : Q < 1 := by
        dsimp only [pReq] at hpReq_lt1
        rcases min_lt_iff.mp hpReq_lt1 with h1 | hQ
        · exact absurd h1 (lt_irrefl 1)
        · exact hQ
      exact min_eq_right hQ_lt1.le
    have hpHat_ge_Q : Q ≤ pHat := by
      rw [← hpReq_eq_Q]
      dsimp only [pHat]
      rw [le_div_iff₀ hD_pos, ht_ceil]
      exact Nat.le_ceil _
    have hlo : 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) /
        (ε_s ^ 2 * (optCoverage S k : ℝ)) ≤ pHat := by
      have h1 : 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (ε_s ^ 2 * (optCoverage S k : ℝ)) ≤
          Q := by
        dsimp only [Q]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hmul := mul_le_mul_of_nonneg_left hck_n'_le_opt (sq_nonneg ε_s)
        linarith
      exact h1.trans hpHat_ge_Q
    have hhi : 2 * pHat * (n' : ℝ) ≤ (N_sub : ℝ) := by
      have hceil_lt : (t : ℝ) < Q * (D : ℝ) + 1 := by
        rw [ht_ceil, hpReq_eq_Q]
        exact Nat.ceil_lt_add_one (by positivity)
      have hpHat_lt : pHat < Q + 1 / (D : ℝ) := by
        dsimp only [pHat]
        rw [div_lt_iff₀ hD_pos]
        have : (Q + 1 / (D : ℝ)) * (D : ℝ) = Q * (D : ℝ) + 1 := by field_simp [hD_pos.ne']
        linarith
      have h2Qn' : 2 * Q * (n' : ℝ) =
          12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2) := by
        dsimp only [Q]
        have hn'_R : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'_pos.ne'
        field_simp [hε_pos.ne', hc_pos.ne', hn'_R]
        ring
      have h2n'D : 2 * (1 / (D : ℝ)) * (n' : ℝ) ≤ 1 := by
        rw [hD_eq]
        have h1 : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le_n
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hsimp : 2 * (1 / ((2 * n : ℕ) : ℝ)) * (n' : ℝ) = (n' : ℝ) / (n : ℝ) := by
          push_cast; field_simp [hnR.ne']
        rw [hsimp, div_le_one hnR]
        exact h1
      have hprod : 2 * pHat * (n' : ℝ) ≤ 2 * Q * (n' : ℝ) + 2 * (1 / (D : ℝ)) * (n' : ℝ) := by
        have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    exact ⟨ht_lt, hlo, hhi⟩

/-! ### Unified End-to-End Randomized MPC Protocol (`mainCoreProtocol`) -/

/-- Effective subsampled universe cap `N_eff = max m (min n N_sub)`:
- `N_eff ≤ N_sub`, making the round complexity completely independent of `n`;
- `N_eff ≤ max m n`, ensuring `Õ(n)` strict bandwidth when `m ≤ n` (zero `ε`-dependence for
  `wide = false`). -/
@[expose] noncomputable def mainEffectiveN (n m d : ℕ) (c_k ε : ℝ) : ℕ :=
  max m (min n (subsampleTargetBound m (d + 1) c_k (ε / 8)))

/-- Exact round count of `mainCoreProtocol`. -/
@[expose] noncomputable def mainCoreRounds (n m d : ℕ) (c_k ε : ℝ) (wide : Bool) : ℕ :=
  (3 * Nat.clog 2 m + 2) + 1 +
    fixedUniverseRounds m (mainEffectiveN n m d c_k ε) (d + 1) c_k (ε / 2) wide

/-- Uniform `n`-independent round-count upper bound for `mainCoreProtocol` (`main.tex:123-129`). -/
@[expose] noncomputable def mainRoundsBound (m d : ℕ) (c_k ε : ℝ) (wide : Bool) : ℕ :=
  (3 * Nat.clog 2 m + 2) + 1 +
    fixedUniverseRounds m (subsampleTargetBound m (d + 1) c_k (ε / 8)) (d + 1) c_k (ε / 2) wide

/-- Strict symmetric bandwidth bound for `mainCoreProtocol`: `Õ(max n m)` when `wide = false`
(zero `ε`-dependence), and `Õ(max n m / (c_k ε))` when `wide = true`. -/
@[expose] noncomputable def mainCoreBandwidth (n m d : ℕ) (c_k ε : ℝ) (wide : Bool) : ℕ :=
  let N_eff := mainEffectiveN n m d c_k ε
  let wTag := Nat.clog 2 (N_eff + 1) + 1
  max (max (subsampleBandwidth n m) (2 * n))
    (max (wTag + N_eff) (wTag + fixedUniverseBandwidth m N_eff c_k (ε / 2) wide))

/-- `mainCoreRounds` is always bounded above by the `n`-independent `mainRoundsBound`. -/
theorem mainCoreRounds_le_bound {n m d : ℕ} (hm : 2 ≤ m) {c_k ε : ℝ} (wide : Bool) :
    mainCoreRounds n m d c_k ε wide ≤ mainRoundsBound m d c_k ε wide := by
  unfold mainCoreRounds mainRoundsBound
  have h1 : 1 ≤ mainEffectiveN n m d c_k ε := by
    unfold mainEffectiveN; exact le_trans (by omega) (le_max_left _ _)
  have h2 : mainEffectiveN n m d c_k ε ≤ subsampleTargetBound m (d + 1) c_k (ε / 8) := by
    unfold mainEffectiveN
    refine max_le ?_ (Nat.min_le_right _ _)
    rw [subsampleTargetBound_eq]
    exact le_trans (le_max_left m 2) (le_max_left _ _)
  exact Nat.add_le_add_left (fixedUniverseRounds_mono_N h1 h2 wide) _

/-- Constructive end-to-end randomized MPC protocol for maximum `k`-coverage (`main.tex:123-129`):
1. Runs `subsampleSteps` (`3 * Nat.clog 2 m + 2` rounds) to obtain `H = activeUniverse S ∩ H_raw`.
2. Locally reindexes `S u` onto `Fin H.card` (`rReindex`, 1 round), falling back to `t = 0` if
   `H.card > N_eff`.
3. Dispatches (`dispatchSteps`) to the padded `fixedUniverseSteps t.val m k N_eff (d + 1) c_k
   (ε / 2) wide` solver. -/
noncomputable def mainCoreProtocol (n m k d : ℕ) (c_k ε : ℝ) (wide : Bool) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  let N_eff := mainEffectiveN n m d c_k ε
  let wTag := Nat.clog 2 (N_eff + 1) + 1
  let R_fix := fixedUniverseRounds m N_eff (d + 1) c_k (ε / 2) wide
  let rSub := subsampleSteps n m (d + 1) c_k (ε / 8)
  let rReindex := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n (mem.take n)
    let H := decodeFinset n (mem.drop n)
    if H.card ≤ N_eff then
      let e := H.orderEmbOfFin rfl
      let setU' : Finset (Fin H.card) := Finset.univ.filter (fun idx ↦ e idx ∈ setU)
      encodeNat wTag H.card ++ encodeFinset setU'
    else
      encodeNat wTag 0
  let rDisp := dispatchSteps (N_eff + 1) wTag R_fix (fun t : Fin (N_eff + 1) ↦
    padSteps R_fix (fixedUniverseSteps t.val m k N_eff (d + 1) c_k (ε / 2) wide))
  { init := fun _ setJ ↦ encodeFinset setJ
    steps := rSub ++ [rReindex] ++ rDisp
    output := fun _ mem ↦ decodeFinset m (mem.drop wTag) }

/-- Initial memory encoding of `mainCoreProtocol` is `encodeFinset`. -/
@[simp] theorem mainCoreProtocol_init (n m k d : ℕ) (c_k ε : ℝ) (wide : Bool)
    (u : Fin m) (setJ : Finset (Fin n)) :
    (mainCoreProtocol n m k d c_k ε wide).init u setJ = encodeFinset setJ := by
  unfold mainCoreProtocol; rfl

/-- Output decoding of `mainCoreProtocol` is `decodeFinset m (mem.drop wTag)`. -/
@[simp] theorem mainCoreProtocol_output (n m k d : ℕ) (c_k ε : ℝ) (wide : Bool)
    (u : Fin m) (mem : List Bool) :
    (mainCoreProtocol n m k d c_k ε wide).output u mem =
      decodeFinset m (mem.drop (Nat.clog 2 (mainEffectiveN n m d c_k ε + 1) + 1)) := by
  unfold mainCoreProtocol; rfl

/-- Pointwise stage-2 failure transfer on a good subsampling draw `h`. -/
private theorem mainCore_good_stage_fail {n m k d : ℕ} (hm0 : 0 < m)
    {ε pHat : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hp_pos : 0 < pHat)
    (S : Fin m → Finset (Fin n)) (h : Fin n → Bool)
    (hopt_sub : (1 - ε / 8) * pHat * (optCoverage S k : ℝ) ≤
      (optCoverage (subsampleFamily S h) k : ℝ))
    (hupper : ∀ I : Finset (Fin m), I.card ≤ k →
      (coverage (subsampleFamily S h) I : ℝ) ≤
        pHat * (coverage S I : ℝ) + (ε / 8) * pHat * (optCoverage S k : ℝ))
    (μ2 : PMF (Fin m → List Bool))
    (hcard : ∀ mem' ∈ μ2.support, (decodeFinset m (mem' ⟨0, hm0⟩)).card ≤ k)
    (hprob : 1 - ((m : ℝ) ^ (d + 1))⁻¹ ≤
      (μ2.toOuterMeasure
        {mem' | (1 - Real.exp (-1) - ε / 2) *
          (optCoverage (reindexedSubsample S (activeUniverse S ∩ subsampledSet h)) k : ℝ) ≤
          (coverage (reindexedSubsample S (activeUniverse S ∩ subsampledSet h))
            (decodeFinset m (mem' ⟨0, hm0⟩)) : ℝ)}).toReal) :
    ((μ2.map (fun mem' u ↦ decodeFinset m (mem' u))).toOuterMeasure
      {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
        (coverage S (out ⟨0, hm0⟩) : ℝ)}ᶜ).toReal ≤ ((m : ℝ) ^ (d + 1))⁻¹ := by
  let H := activeUniverse S ∩ subsampledSet h
  have hcov_re_eq : ∀ I : Finset (Fin m),
      coverage (reindexedSubsample S H) I = coverage (subsampleFamily S h) I := by
    intro I
    rw [coverage_reindexedSubsample, coverage_eq_card_covered, covered_eq_biUnion,
      covered_eq_biUnion]
    congr 1; ext i
    simp only [H, Finset.mem_inter, Finset.mem_biUnion, subsampleFamily_apply,
      activeUniverse_eq_covered_univ, covered_eq_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj, hij⟩, _, hih⟩; exact ⟨j, hj, hij, hih⟩
    · rintro ⟨j, hj, hij, hih⟩; exact ⟨⟨j, hj, hij⟩, ⟨j, hij⟩, hih⟩
  have hopt_re_eq : optCoverage (reindexedSubsample S H) k =
      optCoverage (subsampleFamily S h) k := by
    rw [optCoverage_reindexedSubsample]
    have hfn : (fun j ↦ S j ∩ H) = subsampleFamily S h := by
      funext j; ext i
      simp only [H, subsampleFamily_apply, Finset.mem_inter, activeUniverse_eq_covered_univ,
        covered_eq_biUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ⟨j, h1⟩, h3⟩⟩
    rw [hfn]
  let succOut : Set (Fin m → Finset (Fin m)) :=
    {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤ (coverage S (out ⟨0, hm0⟩) : ℝ)}
  let stageGood : Set (Fin m → List Bool) :=
    {mem' | (1 - Real.exp (-1) - ε / 2) * (optCoverage (reindexedSubsample S H) k : ℝ) ≤
      (coverage (reindexedSubsample S H) (decodeFinset m (mem' ⟨0, hm0⟩)) : ℝ)}
  have hsg_fail : (μ2.toOuterMeasure stageGoodᶜ).toReal ≤ ((m : ℝ) ^ (d + 1))⁻¹ := by
    have hadd := pmf_toOuterMeasure_toReal_add_compl μ2 stageGood
    linarith
  change ((μ2.map (fun mem' u ↦ decodeFinset m (mem' u))).toOuterMeasure succOutᶜ).toReal ≤ _
  rw [pmf_toOuterMeasure_map]
  have hle_sg : μ2.toOuterMeasure ((fun mem' u ↦ decodeFinset m (mem' u)) ⁻¹' succOutᶜ) ≤
      μ2.toOuterMeasure stageGoodᶜ := by
    refine pmf_toOuterMeasure_mono_support μ2 fun mem' hsupp hmem' hsg ↦ ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, succOut, Set.mem_ofPred_eq] at hmem'
    simp only [stageGood, Set.mem_ofPred_eq] at hsg
    rw [hcov_re_eq, hopt_re_eq] at hsg
    have hcardI := hcard mem' hsupp
    have hexp_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
    have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    have happrox := approx_of_subsample_good hp_pos (by linarith) (by linarith)
      (by positivity) hopt_sub hupper hcardI hsg
    have hopt_nn : 0 ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
    exact hmem' (by nlinarith)
  have hne_top : μ2.toOuterMeasure stageGoodᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun a ↦ Set.indicator_le_self _ _ a).trans_eq μ2.tsum_coe)
  exact (ENNReal.toReal_mono hne_top hle_sg).trans hsg_fail

/-- Unified end-to-end specification for `mainCoreProtocol` (covering both Theorem 1 when
`wide = false` and the space-round tradeoff when `wide = true`). -/
theorem mainCoreProtocol_spec {n m k d : ℕ} (hm : 2 ≤ m) (hk_pos : 0 < k) (hk_le : k ≤ m)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (wide : Bool)
    (S : Fin m → Finset (Fin n)) :
    let proto := mainCoreProtocol n m k d c_k ε wide
    proto.rounds = mainCoreRounds n m d c_k ε wide ∧
    proto.rounds ≤ mainRoundsBound m d c_k ε wide ∧
    proto.WithinStrictBandwidth (mainCoreBandwidth n m d c_k ε wide) S ∧
    (∀ out ∈ (proto.run S).support, (out ⟨0, by omega⟩).card ≤ k) ∧
    1 - ((m : ℝ) ^ d)⁻¹ ≤ ((proto.run S).toOuterMeasure
      {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
        (coverage S (out ⟨0, by omega⟩) : ℝ)}).toReal := by
  intro proto
  have hm0 : 0 < m := by omega
  let N_sub := subsampleTargetBound m (d + 1) c_k (ε / 8)
  let N_eff := mainEffectiveN n m d c_k ε
  let wTag := Nat.clog 2 (N_eff + 1) + 1
  let R_fix := fixedUniverseRounds m N_eff (d + 1) c_k (ε / 2) wide
  let B := mainCoreBandwidth n m d c_k ε wide
  have hN_eff_ge_m : m ≤ N_eff := le_max_left _ _
  have hN_eff_ge2 : 2 ≤ N_eff := hm.trans hN_eff_ge_m
  have hN_eff_lt_wTag : N_eff < 2 ^ wTag := by
    have h1 : N_eff + 1 ≤ 2 ^ Nat.clog 2 (N_eff + 1) := Nat.le_pow_clog (by decide) (N_eff + 1)
    have h2 : 2 ^ Nat.clog 2 (N_eff + 1) ≤ 2 ^ wTag :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hB_sub : subsampleBandwidth n m ≤ B :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_2n : 2 * n ≤ B :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_tagN : wTag + N_eff ≤ B :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_fix : wTag + fixedUniverseBandwidth m N_eff c_k (ε / 2) wide ≤ B :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  let rSub := subsampleSteps n m (d + 1) c_k (ε / 8)
  let rReindex := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n (mem.take n)
    let H := decodeFinset n (mem.drop n)
    if H.card ≤ N_eff then
      let e := H.orderEmbOfFin rfl
      let setU' : Finset (Fin H.card) := Finset.univ.filter (fun idx ↦ e idx ∈ setU)
      encodeNat wTag H.card ++ encodeFinset setU'
    else
      encodeNat wTag 0
  let fam : Fin (N_eff + 1) → List (MPCRound m) := fun t ↦
    padSteps R_fix (fixedUniverseSteps t.val m k N_eff (d + 1) c_k (ε / 2) wide)
  let rDisp := dispatchSteps (N_eff + 1) wTag R_fix fam
  have hfam_len : ∀ t : Fin (N_eff + 1), (fam t).length = R_fix := fun t ↦
    length_padSteps (length_fixedUniverseSteps_le hm0 wide hc_pos (by positivity))
  have hrounds_eq : proto.rounds = mainCoreRounds n m d c_k ε wide := by
    rw [MPCProtocol.rounds_eq_length]
    simp only [proto, mainCoreProtocol, mainCoreRounds, List.length_append,
      List.length_singleton, length_subsampleSteps, length_dispatchSteps]
  -- Stage 1: subsampleSteps
  let D := max 1 (2 * n)
  let tTh := subsampleThresh n m (d + 1) (activeUniverse S).card c_k (ε / 8)
  let pHat : ℝ := (tTh : ℝ) / (D : ℝ)
  have hD : 0 < D := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have ht_le : tTh ≤ D := subsampleThresh_le_denom n m (d + 1) (activeUniverse S).card c_k (ε / 8)
  have hp0 : 0 ≤ pHat := by positivity
  have hp1 : pHat ≤ 1 := (div_le_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast ht_le)
  let μSub := subsamplePMF n pHat hp0 hp1
  obtain ⟨hrun_sub, hbw_sub_raw⟩ := subsampleSteps_spec (d := d + 1) hm0 S c_k (ε / 8)
  have hbw_sub : WithinStrictBandwidth B rSub (fun u ↦ encodeFinset (S u)) :=
    withinStrictBandwidth_mono hB_sub hbw_sub_raw
  -- Stage 2 + 3 for any subsample mask h : Fin n → Bool
  let Hof : (Fin n → Bool) → Finset (Fin n) := fun h ↦ activeUniverse S ∩ subsampledSet h
  let mem1Of : (Fin n → Bool) → Fin m → List Bool := fun h u ↦
    encodeFinset (S u) ++ encodeFinset (Hof h)
  let tagOf : (Fin n → Bool) → Fin (N_eff + 1) := fun h ↦
    if hh : (Hof h).card ≤ N_eff then ⟨(Hof h).card, Nat.lt_succ_of_le hh⟩
    else ⟨0, Nat.zero_lt_succ _⟩
  let payOf : (Fin n → Bool) → Fin m → List Bool := fun h u ↦
    if (Hof h).card ≤ N_eff then encodeFinset (reindexedSubsample S (Hof h) u)
    else []
  let mem2Of : (Fin n → Bool) → Fin m → List Bool := fun h u ↦
    encodeNat wTag (tagOf h).val ++ payOf h u
  let stage2Dist : (Fin n → Bool) → PMF (Fin m → List Bool) := fun h ↦
    runSteps (fixedUniverseSteps (tagOf h).val m k N_eff (d + 1) c_k (ε / 2) wide) (payOf h)
  have hstage23 : ∀ h : Fin n → Bool,
      runSteps ([rReindex] ++ rDisp) (mem1Of h) =
        (stage2Dist h).map (fun mem' u ↦ encodeNat wTag (tagOf h).val ++ mem' u) ∧
      WithinStrictBandwidth B ([rReindex] ++ rDisp) (mem1Of h) ∧
      (∀ mem' ∈ (stage2Dist h).support, (decodeFinset m (mem' ⟨0, hm0⟩)).card ≤ k) ∧
      (∀ (hh : (Hof h).card ≤ N_eff),
        1 - ((m : ℝ) ^ (d + 1))⁻¹ ≤
          ((stage2Dist h).toOuterMeasure
            {mem' | (1 - Real.exp (-1) - ε / 2) * (optCoverage (reindexedSubsample S (Hof h)) k : ℝ)
              ≤ (coverage (reindexedSubsample S (Hof h)) (decodeFinset m (mem' ⟨0,
                hm0⟩)) : ℝ)}).toReal) := by
    intro h
    have hrun_re : runSteps [rReindex] (mem1Of h) = PMF.pure (mem2Of h) := by
      rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      congr 1; funext u
      dsimp only [mem1Of, mem2Of, tagOf, payOf]
      rw [List.take_left' (length_encodeFinset (S u)), List.drop_left' (length_encodeFinset (S u)),
        decodeFinset_encodeFinset, decodeFinset_encodeFinset]
      split_ifs with hh
      · rfl
      · simp
    have hbw_re : WithinStrictBandwidth B [rReindex] (mem1Of h) :=
      withinStrictBandwidth_localComputeRound _ (mem1Of h)
        (fun u ↦ by
          simp only [mem1Of, List.length_append, length_encodeFinset]; omega)
        (fun u ↦ by
          dsimp only [mem1Of]
          rw [List.take_left' (length_encodeFinset (S u)),
            List.drop_left' (length_encodeFinset (S u)),
            decodeFinset_encodeFinset, decodeFinset_encodeFinset]
          split_ifs with hh
          · simp only [List.length_append, length_encodeNat, length_encodeFinset]; omega
          · simp only [length_encodeNat]; omega)
    have ht_lt_wTag : (tagOf h).val < 2 ^ wTag :=
      lt_of_le_of_lt (Nat.le_of_lt_succ (tagOf h).isLt) hN_eff_lt_wTag
    -- Obtain fixedUniverseSteps_spec on the chosen tag (either reindexedSubsample or Fin 0)
    have hfix_bw_card :
        WithinStrictBandwidth (fixedUniverseBandwidth m N_eff c_k (ε / 2) wide)
          (fixedUniverseSteps (tagOf h).val m k N_eff (d + 1) c_k (ε / 2) wide) (payOf h) ∧
        (∀ mem' ∈ (stage2Dist h).support, (decodeFinset m (mem' ⟨0, hm0⟩)).card ≤ k) := by
      by_cases hh : (Hof h).card ≤ N_eff
      · have htag_eq : (tagOf h).val = (Hof h).card := by simp [tagOf, hh]
        have hpay_eq : payOf h = fun u ↦ encodeFinset (reindexedSubsample S (Hof h) u) := by
          funext u; simp [payOf, hh]
        have hcovH : AllCovered (reindexedSubsample S (Hof h)) :=
          allCovered_reindexedSubsample S Finset.inter_subset_left
        obtain ⟨hbw_f, hcard_f, _⟩ := fixedUniverseSteps_spec (n := (Hof h).card) (d := d + 1)
          hm hN_eff_ge2 hh hN_eff_ge_m hk_pos hk_le hc_pos hc_le hk_omega
          (by positivity : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 4) wide
          (reindexedSubsample S (Hof h)) hcovH
        simpa only [stage2Dist, htag_eq, hpay_eq] using And.intro hbw_f hcard_f
      · have htag_eq : (tagOf h).val = 0 := by simp [tagOf, hh]
        have hpay_eq : payOf h = fun _ : Fin m ↦ encodeFinset (∅ : Finset (Fin 0)) := by
          funext u
          simp only [payOf, hh, ↓reduceIte]
          exact (List.eq_nil_of_length_eq_zero (length_encodeFinset (∅ : Finset (Fin 0)))).symm
        have hcov0 : AllCovered (fun _ : Fin m ↦ (∅ : Finset (Fin 0))) := fun i ↦ Fin.elim0 i
        obtain ⟨hbw_f, hcard_f, _⟩ := fixedUniverseSteps_spec (n := 0) (d := d + 1)
          hm hN_eff_ge2 (Nat.zero_le _) hN_eff_ge_m hk_pos hk_le hc_pos hc_le hk_omega
          (by positivity : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 4) wide
          (fun _ : Fin m ↦ (∅ : Finset (Fin 0))) hcov0
        simpa only [stage2Dist, htag_eq, hpay_eq] using And.intro hbw_f hcard_f
    obtain ⟨hpad_run, hpad_bw⟩ := padSteps_spec _ (payOf h) hfix_bw_card.1
    obtain ⟨hdisp_run, hdisp_bw_raw⟩ := dispatchSteps_spec fam hfam_len (tagOf h) ht_lt_wTag
      (payOf h) hpad_bw
    have hdisp_bw : WithinStrictBandwidth B rDisp (mem2Of h) :=
      withinStrictBandwidth_mono hB_fix hdisp_bw_raw
    have hrun23 : runSteps ([rReindex] ++ rDisp) (mem1Of h) =
        (stage2Dist h).map (fun mem' u ↦ encodeNat wTag (tagOf h).val ++ mem' u) := by
      rw [runSteps_append, hrun_re, PMF.pure_bind, hdisp_run, hpad_run]
    have hbw23 : WithinStrictBandwidth B ([rReindex] ++ rDisp) (mem1Of h) := by
      refine withinStrictBandwidth_append hbw_re fun m1 hm1 ↦ ?_
      rw [hrun_re, PMF.support_pure, Set.mem_singleton_iff] at hm1
      subst hm1
      exact hdisp_bw
    refine ⟨hrun23, hbw23, hfix_bw_card.2, fun hh ↦ ?_⟩
    have htag_eq : (tagOf h).val = (Hof h).card := by simp [tagOf, hh]
    have hpay_eq : payOf h = fun u ↦ encodeFinset (reindexedSubsample S (Hof h) u) := by
      funext u; simp [payOf, hh]
    have hcovH : AllCovered (reindexedSubsample S (Hof h)) :=
      allCovered_reindexedSubsample S Finset.inter_subset_left
    obtain ⟨_, _, hprob_f⟩ := fixedUniverseSteps_spec (n := (Hof h).card) (d := d + 1)
      hm hN_eff_ge2 hh hN_eff_ge_m hk_pos hk_le hc_pos hc_le hk_omega
      (by positivity : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 4) wide
      (reindexedSubsample S (Hof h)) hcovH
    simpa only [stage2Dist, htag_eq, hpay_eq] using hprob_f
  -- Assemble full run distribution and strict bandwidth
  have hrun_full : proto.run S =
      μSub.bind (fun h ↦ (stage2Dist h).map (fun mem' u ↦ decodeFinset m (mem' u))) := by
    rw [MPCProtocol.run_eq_map]
    dsimp only [proto, mainCoreProtocol]
    have hassoc : rSub ++ [rReindex] ++ rDisp = rSub ++ ([rReindex] ++ rDisp) := by
      simp only [List.append_assoc]
    rw [hassoc, runSteps_append, hrun_sub, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind μSub) (funext fun h ↦ ?_)
    dsimp only [Function.comp_apply]
    change (runSteps ([rReindex] ++ rDisp) (mem1Of h)).map
      (fun mem u ↦ decodeFinset m (mem u |>.drop wTag)) = _
    rw [(hstage23 h).1, PMF.map_comp]
    congr 1; funext mem' u
    simp only [Function.comp_apply, List.drop_left' (length_encodeNat wTag _)]
  have hbw_full : proto.WithinStrictBandwidth B S := by
    rw [MPCProtocol.withinStrictBandwidth_iff]
    dsimp only [proto, mainCoreProtocol]
    have hassoc : rSub ++ [rReindex] ++ rDisp = rSub ++ ([rReindex] ++ rDisp) := by
      simp only [List.append_assoc]
    rw [hassoc]
    refine withinStrictBandwidth_append hbw_sub fun m1 hm1 ↦ ?_
    rw [hrun_sub, PMF.mem_support_map_iff] at hm1
    obtain ⟨h, _, rfl⟩ := hm1
    exact (hstage23 h).2.1
  have hcard_full : ∀ out ∈ (proto.run S).support, (out ⟨0, hm0⟩).card ≤ k := by
    intro out hout
    rw [hrun_full, PMF.mem_support_bind_iff] at hout
    obtain ⟨h, _, hout'⟩ := hout
    rw [PMF.mem_support_map_iff] at hout'
    obtain ⟨mem', hmem', rfl⟩ := hout'
    exact (hstage23 h).2.2.1 mem' hmem'
  -- Probability analysis
  refine ⟨hrounds_eq, hrounds_eq ▸ mainCoreRounds_le_bound hm wide, hbw_full, hcard_full, ?_⟩
  let succOut : Set (Fin m → Finset (Fin m)) :=
    {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤ (coverage S (out ⟨0, hm0⟩) : ℝ)}
  change 1 - ((m : ℝ) ^ d)⁻¹ ≤ ((proto.run S).toOuterMeasure succOut).toReal
  by_cases hopt0 : optCoverage S k = 0
  · have hsub_univ : succOut = Set.univ := by
      ext out; simp [succOut, hopt0]
    rw [hsub_univ]
    have huniv : (proto.run S).toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ]
      exact (proto.run S).tsum_coe
    rw [huniv, ENNReal.toReal_one]
    have : 0 ≤ ((m : ℝ) ^ d)⁻¹ := by positivity
    linarith
  · have hopt_pos : 0 < optCoverage S k := Nat.pos_of_ne_zero hopt0
    rcases subsample_thresh_analysis (d := d + 1) hm hk_le hc_pos hk_omega
      (by positivity : 0 < ε / 8) S hopt_pos with
      ⟨htD, hpHat1, hn'_le_Nsub⟩ | ⟨_, hp_lo, h2pn'_le⟩
    · -- Case 1: pHat = 1 (deterministic full active universe, H = activeUniverse S)
      have hμ_pure : μSub = PMF.pure (fun _ : Fin n ↦ true) := by
        have h1 : μSub = subsamplePMF n 1 (by norm_num) (le_refl 1) := by
          dsimp only [μSub]; congr 1
        exact h1.trans (subsamplePMF_one n)
      let hAll : Fin n → Bool := fun _ ↦ true
      have hHof_eq : Hof hAll = activeUniverse S := by
        ext i; simp [Hof, mem_subsampledSet, hAll]
      have hcard_le_Neff : (Hof hAll).card ≤ N_eff := by
        rw [hHof_eq]
        have h1 : (activeUniverse S).card ≤ n := (Finset.card_le_univ _).trans (by simp)
        exact le_trans (le_min h1 hn'_le_Nsub) (le_max_right _ _)
      have hcov_eq : ∀ I : Finset (Fin m),
          coverage (reindexedSubsample S (Hof hAll)) I = coverage S I := fun I ↦ by
        rw [coverage_reindexedSubsample, hHof_eq]
        have hsub : covered S I ⊆ activeUniverse S :=
          Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ I)
        rw [Finset.inter_eq_left.mpr hsub]; rfl
      have hopt_eq : optCoverage (reindexedSubsample S (Hof hAll)) k = optCoverage S k := by
        rw [optCoverage_reindexedSubsample, hHof_eq]
        have hfn : (fun j ↦ S j ∩ activeUniverse S) = S := by
          funext j; apply Finset.inter_eq_left.mpr
          intro i hi; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
        rw [hfn]
      have hprob_stage := (hstage23 hAll).2.2.2 hcard_le_Neff
      have hrun_det : proto.run S =
          (stage2Dist hAll).map (fun mem' u ↦ decodeFinset m (mem' u)) := by
        rw [hrun_full, hμ_pure, PMF.pure_bind]
      rw [hrun_det, pmf_toOuterMeasure_map]
      have hsub :
          {mem' : Fin m → List Bool |
            (1 - Real.exp (-1) - ε / 2) * (optCoverage (reindexedSubsample S (Hof hAll)) k : ℝ)
            ≤ (coverage (reindexedSubsample S (Hof hAll)) (decodeFinset m (mem' ⟨0, hm0⟩)) : ℝ)} ⊆
          (fun (mem' : Fin m → List Bool) u ↦ decodeFinset m (mem' u)) ⁻¹' succOut := by
        intro mem' hmem'
        simp only [Set.mem_preimage, succOut, Set.mem_ofPred_eq] at hmem' ⊢
        rw [hcov_eq, hopt_eq] at hmem'
        have hopt_nn : 0 ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmono := pmf_toOuterMeasure_toReal_mono (stage2Dist hAll) hsub
      have hm_pow_le : ((m : ℝ) ^ (d + 1))⁻¹ ≤ ((m : ℝ) ^ d)⁻¹ := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        exact inv_anti₀ (pow_pos hm_pos d) (by rw [pow_succ]; nlinarith [pow_pos hm_pos d])
      linarith
    · -- Case 2: pHat < 1, full two-stage union bound (subsample + fixedUniverseSteps)
      have hp_pos : 0 < pHat := lt_of_lt_of_le (by
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
        positivity) hp_lo
      let good : Set (Fin n → Bool) :=
        {h | ((Hof h).card : ℝ) ≤ 2 * pHat * ((activeUniverse S).card : ℝ) ∧
          (1 - ε / 8) * pHat * (optCoverage S k : ℝ) ≤ (optCoverage (subsampleFamily S h) k : ℝ) ∧
          ∀ I : Finset (Fin m), I.card ≤ k →
            (coverage (subsampleFamily S h) I : ℝ) ≤
              pHat * (coverage S I : ℝ) + (ε / 8) * pHat * (optCoverage S k : ℝ)}
      have hsub_prob := subsample_preserves_approx S hm hopt_pos (d + 1)
        (by positivity : 0 < ε / 8) (by linarith : ε / 8 ≤ 1 / 2) hp_lo hp1
      have hgood_fail : (μSub.toOuterMeasure goodᶜ).toReal ≤ ((m : ℝ) ^ (d + 1))⁻¹ := by
        have hadd := pmf_toOuterMeasure_toReal_add_compl μSub good
        linarith
      have hstage_fail : ∀ h ∈ good,
          (((stage2Dist h).map (fun mem' u ↦ decodeFinset m (mem' u))).toOuterMeasure
            succOutᶜ).toReal ≤ ((m : ℝ) ^ (d + 1))⁻¹ := by
        intro h ⟨hcardR, hopt_sub, hupper⟩
        have hcard_le_Nsub : (Hof h).card ≤ N_sub := by exact_mod_cast hcardR.trans h2pn'_le
        have hcard_le_n : (Hof h).card ≤ n := (Finset.card_le_univ _).trans (by simp)
        have hcard_le_Neff : (Hof h).card ≤ N_eff :=
          le_trans (le_min hcard_le_n hcard_le_Nsub) (le_max_right _ _)
        exact mainCore_good_stage_fail hm0 hε_pos hε_le hp_pos S h hopt_sub hupper
          (stage2Dist h) (hstage23 h).2.2.1 ((hstage23 h).2.2.2 hcard_le_Neff)
      have htot_fail : ((proto.run S).toOuterMeasure succOutᶜ).toReal ≤
          ((m : ℝ) ^ (d + 1))⁻¹ + ((m : ℝ) ^ (d + 1))⁻¹ := by
        rw [hrun_full]
        generalize hμ0 : μSub = μ0 at hgood_fail ⊢
        generalize hst2 :
          (fun h ↦ (stage2Dist h).map (fun mem' u ↦ decodeFinset m (mem' u))) = step2
        exact pmf_bind_toOuterMeasure_toReal_le μ0 step2 good succOutᶜ
          (by positivity) hgood_fail (fun a ha ↦ by rw [← hst2]; exact hstage_fail a ha)
      have h2m_le := two_mul_inv_pow_succ_le (d := d) hm
      have hadd := pmf_toOuterMeasure_toReal_add_compl (proto.run S) succOut
      linarith

/-! ### Theorem 1 (`thm:main`, `main.tex:123-125`) and Space-Round Tradeoff (`main.tex:129`) -/

/-- Constructive randomized MPC protocol for Theorem 1 (`thm:main`, `main.tex:123-125`). -/
@[expose] noncomputable def mainProtocol (n m k d : ℕ) (c_k ε : ℝ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  mainCoreProtocol n m k d c_k ε false

/-- `n`-independent round upper bound for Theorem 1 (`main.tex:123-125`):
`O((1 / (c_k³ ε³)) · log m · (log(1 / (c_k ε)) + log m + log d) + (d / ε) · log m)`. -/
@[expose] noncomputable def mainRounds (m d : ℕ) (c_k ε : ℝ) : ℕ :=
  mainRoundsBound m d c_k ε false

/-- Strict symmetric bandwidth bound for Theorem 1 (`main.tex:118, 123-125`): `Õ(n)` when `m ≤ n`,
with zero dependence on `ε`. -/
@[expose] noncomputable def mainBandwidth (n m d : ℕ) (c_k ε : ℝ) : ℕ :=
  mainCoreBandwidth n m d c_k ε false

/-- Theorem 1 (`thm:main`, `main.tex:123-125`):
Assuming `k ≥ c_k * m` (`c_k ∈ (0, 1]`), `2 ≤ m`, `0 < k ≤ m`, and `0 < ε ≤ 1 / 4`,
`mainProtocol n m k d c_k ε` runs in at most `mainRounds m d c_k ε` rounds (independent of `n`,
asymptotically `O((1/(c_k³ ε³)) · log m · (log(1/(c_k ε)) + log m + log d) + (d/ε) · log m)`),
satisfies `WithinStrictBandwidth (mainBandwidth n m d c_k ε)` (`Õ(n)` when `m ≤ n`, independent
of `ε`), always outputs a subset of size `≤ k`, and achieves `(1 - e⁻¹ - ε) * optCoverage S k`
with probability at least `1 - ((m : ℝ) ^ d)⁻¹`. -/
theorem thm_main {n m k d : ℕ} (hm : 2 ≤ m) (hk_pos : 0 < k) (hk_le : k ≤ m)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Fin m → Finset (Fin n)) :
    let proto := mainProtocol n m k d c_k ε
    proto.rounds ≤ mainRounds m d c_k ε ∧
    proto.WithinStrictBandwidth (mainBandwidth n m d c_k ε) S ∧
    (∀ out ∈ (proto.run S).support, (out ⟨0, by omega⟩).card ≤ k) ∧
    1 - ((m : ℝ) ^ d)⁻¹ ≤ ((proto.run S).toOuterMeasure
      {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
        (coverage S (out ⟨0, by omega⟩) : ℝ)}).toReal := by
  obtain ⟨_, h1, h2, h3, h4⟩ :=
    mainCoreProtocol_spec (d := d) hm hk_pos hk_le hc_pos hc_le hk_omega hε_pos hε_le false S
  exact ⟨h1, h2, h3, h4⟩

/-- Constructive wide-memory randomized MPC protocol for the space-round tradeoff remark
(`main.tex:129`). -/
@[expose] noncomputable def mainWideProtocol (n m k d : ℕ) (c_k ε : ℝ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  mainCoreProtocol n m k d c_k ε true

/-- `n`-independent round upper bound for the space-round tradeoff (`main.tex:129`):
`O((1 / (c_k² ε²)) · log m · (log(1 / (c_k ε)) + log m + log d) + (d / ε) · log m)`. -/
@[expose] noncomputable def mainWideRounds (m d : ℕ) (c_k ε : ℝ) : ℕ :=
  mainRoundsBound m d c_k ε true

/-- Strict symmetric bandwidth bound for the space-round tradeoff (`main.tex:129`):
`Õ(n / (c_k ε))` when `m ≤ n`. -/
@[expose] noncomputable def mainWideBandwidth (n m d : ℕ) (c_k ε : ℝ) : ℕ :=
  mainCoreBandwidth n m d c_k ε true

/-- Space-round tradeoff (`main.tex:129`): using `Õ(n / (c_k ε))` strict symmetric bandwidth per
machine, `mainWideProtocol` solves all LP guesses in a single parallel batch, reducing the LP
round complexity by a factor of `1 / (c_k ε)` to
`O((1 / (c_k² ε²)) · log m · (log(1 / (c_k ε)) + log m + log d) + (d / ε) · log m)`. -/
theorem thm_main_space_tradeoff {n m k d : ℕ} (hm : 2 ≤ m) (hk_pos : 0 < k) (hk_le : k ≤ m)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Fin m → Finset (Fin n)) :
    let proto := mainWideProtocol n m k d c_k ε
    proto.rounds ≤ mainWideRounds m d c_k ε ∧
    proto.WithinStrictBandwidth (mainWideBandwidth n m d c_k ε) S ∧
    (∀ out ∈ (proto.run S).support, (out ⟨0, by omega⟩).card ≤ k) ∧
    1 - ((m : ℝ) ^ d)⁻¹ ≤ ((proto.run S).toOuterMeasure
      {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
        (coverage S (out ⟨0, by omega⟩) : ℝ)}).toReal := by
  obtain ⟨_, h1, h2, h3, h4⟩ :=
    mainCoreProtocol_spec (d := d) hm hk_pos hk_le hc_pos hc_le hk_omega hε_pos hε_le true S
  exact ⟨h1, h2, h3, h4⟩


/-- `subsampleBandwidth n m` is bounded above by `mainBandwidth n m d c_k ε`. -/
theorem subsampleBandwidth_le_mainBandwidth (n m d : ℕ) (c_k ε : ℝ) :
    subsampleBandwidth n m ≤ mainBandwidth n m d c_k ε := by
  unfold mainBandwidth mainCoreBandwidth
  exact le_trans (le_max_left _ _) (le_max_left _ _)

end Papers.arxiv_2411_11277

end
