module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.TimeSpaceLowerBound
public import Papers.arxiv_2409_07580.ReadK
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Space Resilient PRC (`SSR`): Construction and Robustness (Section 6.1–6.2)

This module formalizes Construction 6.6 (`cons: enc_time-space`, `time-space.tex:21-35`),
Lemma 6.6 (`lemma: bounded_dependence`, `time-space.tex:59-65`),
and Lemma 6.7 (`lem: time_space_robust`, `time-space.tex:67-106`) of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`).

## Main definitions

* `Papers.arxiv_2409_07580.ssrJoin`, `ssrHead`, `ssrTail`: concatenation and splitting of
  `n + k'`-bit SSR codewords.
* `Papers.arxiv_2409_07580.ssrNoiseRate`, `ssrScheme`: Construction 6.6 (`SSR[ℓ, ε, k', δ]`).

## Main results

* `bounded_dependence` (`lemma: bounded_dependence`, `time-space.tex:59-65`): no coordinate appears
  in `ω(log n)` of `k' ≤ n` independent uniform `O(log n)`-sparse vectors except with negligible
  probability.
* `timeSpace_robust` (`lem: time_space_robust`, `time-space.tex:67-106`): robustness of `ssrScheme`
  to `BSC(p)` for every constant `p ∈ [0, 1 / 2)` and `δ > 0`.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Codeword concatenation and Construction 6.6 (`cons: enc_time-space`) -/

/-- Concatenate `a : Fin n → Bool` and `b : Fin k → Bool` into `Fin (n + k) → Bool`. -/
@[expose]
def ssrJoin {n k : ℕ} (a : Fin n → Bool) (b : Fin k → Bool) : Fin (n + k) → Bool :=
  Fin.append a b

@[simp]
theorem ssrJoin_castAdd {n k : ℕ} (a : Fin n → Bool) (b : Fin k → Bool) (i : Fin n) :
    ssrJoin a b (Fin.castAdd k i) = a i :=
  Fin.append_left a b i

@[simp]
theorem ssrJoin_natAdd {n k : ℕ} (a : Fin n → Bool) (b : Fin k → Bool) (j : Fin k) :
    ssrJoin a b (Fin.natAdd n j) = b j :=
  Fin.append_right a b j

/-- First `n` bits of a codeword `x : Fin (n + k) → Bool`. -/
@[expose]
def ssrHead {n k : ℕ} (x : Fin (n + k) → Bool) : Fin n → Bool :=
  fun i => x (Fin.castAdd k i)

/-- Last `k` bits of a codeword `x : Fin (n + k) → Bool`. -/
@[expose]
def ssrTail {n k : ℕ} (x : Fin (n + k) → Bool) : Fin k → Bool :=
  fun j => x (Fin.natAdd n j)

@[simp]
theorem ssrHead_ssrJoin {n k : ℕ} (a : Fin n → Bool) (b : Fin k → Bool) :
    ssrHead (ssrJoin a b) = a := by
  funext i; simp [ssrHead]

@[simp]
theorem ssrTail_ssrJoin {n k : ℕ} (a : Fin n → Bool) (b : Fin k → Bool) :
    ssrTail (ssrJoin a b) = b := by
  funext j; simp [ssrTail]

@[simp]
theorem ssrJoin_ssrHead_ssrTail {n k : ℕ} (x : Fin (n + k) → Bool) :
    ssrJoin (ssrHead x) (ssrTail x) = x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [ssrHead]
  · simp [ssrTail]

/-- Equivalence `(Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool)`. -/
@[expose]
def ssrSplitEquiv (n k : ℕ) : (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) where
  toFun x := (ssrHead x, ssrTail x)
  invFun p := ssrJoin p.1 p.2
  left_inv x := ssrJoin_ssrHead_ssrTail x
  right_inv p := Prod.ext (ssrHead_ssrJoin p.1 p.2) (ssrTail_ssrJoin p.1 p.2)

/-- Noise rate `1 / 2 - ε` as an element of `ℝ≥0` whenever `ε ≤ 1 / 2`. -/
@[expose]
noncomputable def ssrNoiseRate (ε : ℝ≥0) (hε : ε ≤ 1 / 2) : ℝ≥0 :=
  ⟨(1 / 2 : ℝ) - (ε : ℝ), by
    have h1 : (ε : ℝ) ≤ 1 / 2 := by exact_mod_cast hε
    linarith⟩

theorem ssrNoiseRate_coe (ε : ℝ≥0) (hε : ε ≤ 1 / 2) :
    (ssrNoiseRate ε hε : ℝ) = 1 / 2 - (ε : ℝ) :=
  rfl

theorem ssrNoiseRate_le_one (ε : ℝ≥0) (hε : ε ≤ 1 / 2) : ssrNoiseRate ε hε ≤ 1 := by
  rw [← NNReal.coe_le_coe, ssrNoiseRate_coe, NNReal.coe_one]
  linarith [NNReal.coe_nonneg ε]

/-- **Construction 6.6 (`cons: enc_time-space`, `time-space.tex:21-35`)**:
the small-space resilient zero-bit secret-key PRC `SSR[ℓ, ε, k', δ]`. -/
@[expose]
noncomputable def ssrScheme (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) : ZeroBitSecretKeyPRC where
  SK n := Fin (k' n) → Fin n → Bool
  codeLen n := n + k' n
  keyGen n :=
    Cslib.Probability.PMF.pi fun _ : Fin (k' n) =>
      Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
        (hammingSphere_nonempty (hℓ n))
  encode n sk :=
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun a =>
      (bernoulliPi (fun _ : Fin (k' n) => ssrNoiseRate (ε n) (hε n))
        (fun _ => ssrNoiseRate_le_one (ε n) (hε n))).map fun e =>
          ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j))
  decode n sk x :=
    PMF.pure <| @decide
      (IsDeltaBiased (1 / (2 * (n : ℝ) ^ (0.4 : ℝ))) (ssrHead x) ∧
        (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
          ((Finset.univ.filter fun j : Fin (k' n) =>
            boolInnerProd (ssrHead x) (sk j) = ssrTail x j).card : ℝ))
      (Classical.propDecidable _)

@[simp]
theorem ssrScheme_codeLen (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) (n : ℕ) :
    (ssrScheme ℓ k' hℓ ε hε δ).codeLen n = n + k' n :=
  rfl

theorem ssrScheme_keyGen (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) (n : ℕ) :
    (ssrScheme ℓ k' hℓ ε hε δ).keyGen n =
      Cslib.Probability.PMF.pi fun _ : Fin (k' n) =>
        Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
          (hammingSphere_nonempty (hℓ n)) :=
  rfl

theorem ssrScheme_encode (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) (n : ℕ)
    (sk : Fin (k' n) → Fin n → Bool) :
    (ssrScheme ℓ k' hℓ ε hε δ).encode n sk =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun a =>
        (bernoulliPi (fun _ : Fin (k' n) => ssrNoiseRate (ε n) (hε n))
          (fun _ => ssrNoiseRate_le_one (ε n) (hε n))).map fun e =>
            ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) :=
  rfl

theorem ssrScheme_decode (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) (n : ℕ)
    (sk : Fin (k' n) → Fin n → Bool) (x : Fin (n + k' n) → Bool) :
    (ssrScheme ℓ k' hℓ ε hε δ).decode n sk x =
      PMF.pure (@decide
        (IsDeltaBiased (1 / (2 * (n : ℝ) ^ (0.4 : ℝ))) (ssrHead x) ∧
          (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤
            ((Finset.univ.filter fun j : Fin (k' n) =>
              boolInnerProd (ssrHead x) (sk j) = ssrTail x j).card : ℝ))
        (Classical.propDecidable _)) :=
  rfl

/-! ### Asymptotic decay helper for stretched exponentials `exp (-c * n ^ α)` -/

/-- If `c > 0` and `α > 0`, then `n ↦ exp (-c * n ^ α)` is `Negligible`. -/
theorem negligible_exp_neg_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Negligible fun n => Real.toNNReal (Real.exp (-c * (n : ℝ) ^ α)) := by
  rw [negligible_iff_coe]
  intro d
  have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) ^ α ≤ c / ((d : ℝ) + 1) :=
    (hlog_div.comp tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (by positivity))
  have hinv_zero : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hinv_zero
  refine (hsmall.and (Filter.eventually_ge_atTop 2)).mono fun n ⟨hsm, hn2⟩ => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  dsimp only
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hle : ((d : ℝ) + 1) * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ α := by
    have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos α)).mp hsm
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    have h3 : ((d : ℝ) + 1) * (c / ((d : ℝ) + 1) * (n : ℝ) ^ α) = c * (n : ℝ) ^ α := by
      field_simp
    linarith
  have hexp : Real.exp (-c * (n : ℝ) ^ α) ≤ 1 / ((n : ℝ) ^ (d + 1)) := by
    rw [show 1 / ((n : ℝ) ^ (d + 1)) = Real.exp (-((d : ℝ) + 1) * Real.log (n : ℝ)) by
      rw [one_div, neg_mul, Real.exp_neg, ← Nat.cast_add_one, Real.exp_nat_mul,
        Real.exp_log hn_pos]]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg hn_pos.le d)
  refine hmul.trans (le_of_eq ?_)
  rw [pow_succ]; field_simp

private theorem toOuterMeasure_ne_top_ssr {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc _ ≤ p.toOuterMeasure Set.univ := OuterMeasure.mono _ (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]

private theorem outerMeasure_iUnion_finset_le_ssr {ι α : Type*} (μ : OuterMeasure α) (S : Finset ι)
    (f : ι → Set α) : μ (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a S, f i) = f a ∪ ⋃ i ∈ S, f i := by ext x; simp
    rw [hunion]
    exact (measure_union_le (f a) _).trans (add_le_add le_rfl ih)

private theorem toOuterMeasure_map_eq_ssr {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∀ b : β, s.indicator (p.map f) b = ∑' a : α, if b ∈ s ∧ b = f a then p a else 0 := by
    intro b
    by_cases hb : b ∈ s
    · rw [Set.indicator_of_mem hb, PMF.map_apply]
      exact tsum_congr fun a => by
        by_cases hbf : b = f a
        · subst hbf; simp [hb]
        · simp [hbf]
    · rw [Set.indicator_of_notMem hb]; simp [hb]
  simp_rw [h1]; rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · by_cases ha : f a ∈ s
    · rw [Set.indicator_of_mem (show a ∈ f ⁻¹' s from ha)]; simp [ha]
    · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' s from ha)]; simp [ha]
  · intro b hb; simp [hb]

/-! ### Lemma 6.6 (`lemma: bounded_dependence`, `time-space.tex:59-65`) -/

private theorem uniformSphere_coord_law {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : 0 < n) (t : Fin n) :
    (Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n) (hammingSphere_nonempty hℓ)).map
        (fun s => s t) =
      bernoulliPMF (Real.toNNReal ((ℓ : ℝ) / (n : ℝ)))
        (by
          rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
          exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hℓ)) := by
  have hsw := hypergeometricSphere_subsetWeight_eq hℓ ({t} : Finset (Fin n))
  have hmap_comp : (Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
        (hammingSphere_nonempty hℓ)).map (fun s => s t) =
      ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
        (hammingSphere_nonempty hℓ)).map (subsetWeight ({t} : Finset (Fin n)))).map
        (fun k => decide (k = 1)) := by
    rw [PMF.map_comp]
    congr 1; funext s
    simp only [Function.comp_def, subsetWeight_eq_card_filter]
    cases hs : s t <;> simp [Finset.filter_singleton, hs]
  rw [hmap_comp, hsw]
  have hcard_le : ({t} : Finset (Fin n)).card ≤ n := by
    simpa using Finset.card_le_univ ({t} : Finset (Fin n))
  have hprob_true : (((hypergeometricPMF n ℓ ({t} : Finset (Fin n)).card hℓ
        hcard_le).map (fun k => decide (k = 1))) true).toReal =
      (ℓ : ℝ) / (n : ℝ) := by
    rw [PMF.map_apply, tsum_eq_single 1]
    · simp only [decide_true, ↓reduceIte, hypergeometricPMF_apply, Finset.card_singleton]
      rw [hypergeometricWeight_of_le (le_rfl : 1 ≤ 1)]
      simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right,
        ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_one, mul_one]
    · intro k hk; simp [hk]
  ext b
  have hle1 : Real.toNNReal ((ℓ : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hℓ)
  cases b
  · rw [bernoulliPMF_false]
    have hsum1 := Cslib.Probability.PMF.toReal_true_add_toReal_false
      ((hypergeometricPMF n ℓ ({t} : Finset (Fin n)).card hℓ hcard_le).map
        (fun k => decide (k = 1)))
    have hfalse : (((hypergeometricPMF n ℓ ({t} : Finset (Fin n)).card hℓ hcard_le).map
        (fun k => decide (k = 1))) false).toReal =
        1 - (ℓ : ℝ) / (n : ℝ) := by linarith
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hfalse,
      ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
      ENNReal.toReal_sub_of_le (by exact_mod_cast hle1) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal, Real.coe_toNNReal _ (by positivity)]
  · rw [bernoulliPMF_true, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hprob_true,
      ENNReal.ofReal_eq_coe_nnreal (by positivity), Real.toNNReal_of_nonneg (by positivity)]

/-- **Lemma 6.6 (`lemma: bounded_dependence`, `time-space.tex:59-65`)**:
if `ℓ(n) ≤ C_ℓ log n`, `k'(n) ≤ n`, and `d(n) = ω(log n)`, then when `S_1, ..., S_{k'}` are drawn
independently and uniformly from `S_{ℓ(n), n}`, the probability that some coordinate `t ∈ Fin n`
occurs in at least `d(n)` sets is negligible in `n`. -/
theorem bounded_dependence {ℓ k' d : ℕ → ℕ} (hℓ : ∀ n, ℓ n ≤ n)
    {C_ℓ : ℝ} (hCℓ : 0 < C_ℓ)
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ C_ℓ * Real.log (n : ℝ))
    (hk'_le : ∀ᶠ n : ℕ in Filter.atTop, k' n ≤ n)
    (hd_omega : ∀ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (n : ℝ) ≤ (d n : ℝ)) :
    Negligible fun n =>
      Real.toNNReal (((Cslib.Probability.PMF.pi fun _ : Fin (k' n) =>
        Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
          (hammingSphere_nonempty (hℓ n))).toOuterMeasure
        {sk | ∃ t : Fin n, d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t =
          true).card}).toReal) := by
  classical
  rw [negligible_iff_coe]
  intro deg
  have hinv_zero : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hinv_zero
  have hd_big := hd_omega (max (2 * C_ℓ) (6 * ((deg : ℝ) + 2)))
  refine (((hℓ_hi.and hk'_le).and hd_big).and (Filter.eventually_ge_atTop 2)).mono
    fun n ⟨⟨⟨hℓhi, hkle⟩, hdb⟩, hn2⟩ => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  dsimp only
  rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  let P := Cslib.Probability.PMF.pi fun _ : Fin (k' n) =>
    Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n) (hammingSphere_nonempty (hℓ n))
  have hunion : {sk : Fin (k' n) → Fin n → Bool |
        ∃ t : Fin n, d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t = true).card} =
      ⋃ t ∈ (Finset.univ : Finset (Fin n)),
        {sk | d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t = true).card} := by
    ext sk; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  have htop_t : ∀ t : Fin n,
      P.toOuterMeasure {sk | d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t =
        true).card} ≠ ⊤ :=
    fun _ => toOuterMeasure_ne_top_ssr _ _
  have hprob_ub : (P.toOuterMeasure {sk | ∃ t : Fin n,
        d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t = true).card}).toReal ≤
      ∑ t : Fin n, (P.toOuterMeasure
        {sk | d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t = true).card}).toReal := by
    rw [hunion, ← ENNReal.toReal_sum fun t _ => htop_t t]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun t _ => htop_t t)
      (outerMeasure_iUnion_finset_le_ssr P.toOuterMeasure Finset.univ _)
  have hper_t : ∀ t : Fin n,
      (P.toOuterMeasure {sk | d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t =
        true).card}).toReal ≤
        1 / ((n : ℝ) ^ (deg + 2)) := by
    intro t
    let p_t : ℝ≥0 := Real.toNNReal ((ℓ n : ℝ) / (n : ℝ))
    have hp_t_coe : (p_t : ℝ) = (ℓ n : ℝ) / (n : ℝ) := Real.coe_toNNReal _ (by positivity)
    have hp_t : p_t ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, hp_t_coe]
      exact (div_le_one hn_pos).mpr (by exact_mod_cast hℓ n)
    have hmap_law : P.map (fun sk j => sk j t) =
      bernoulliPi (fun _ : Fin (k' n) => p_t) (fun _ => hp_t) := by
      ext v
      rw [PMF.map_apply, tsum_fintype, bernoulliPi_apply]
      have hfac : ∀ j : Fin (k' n), bernoulliPMF p_t hp_t (v j) =
          ∑ s : Fin n → Bool, if v j = s t then
            Cslib.Probability.PMF.uniformOfFinset (hammingSphere (ℓ n) n)
              (hammingSphere_nonempty (hℓ n)) s else 0 := fun j => by
        rw [← uniformSphere_coord_law (hℓ n) (by omega) t, PMF.map_apply, tsum_fintype]
        exact Finset.sum_congr rfl fun s _ => by by_cases h : v j = s t <;> simp [h]
      simp_rw [hfac, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun sk _ => ?_
      by_cases hv : v = fun j => sk j t
      · subst hv; simp [P, Cslib.Probability.PMF.pi_apply]
      · simp only [hv, ↓reduceIte]
        have ⟨j, hj⟩ : ∃ j, v j ≠ sk j t := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    have hprob_eq : (P.toOuterMeasure {sk | d n ≤
          (Finset.univ.filter fun j : Fin (k' n) => sk j t = true).card}).toReal =
        ((bernoulliPi (fun _ : Fin (k' n) => p_t) (fun _ => hp_t)).toOuterMeasure
          {v | (d n : ℝ) ≤ (hammingWeight v : ℝ)}).toReal := by
      rw [← hmap_law, toOuterMeasure_map_eq_ssr]
      congr 2; ext sk
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hammingWeight_eq_card_filter, Nat.cast_le]
    rw [hprob_eq]
    have hd_ge_2C : 2 * C_ℓ * Real.log (n : ℝ) ≤ (d n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le).trans hdb
    have hd_ge_6deg : 6 * ((deg : ℝ) + 2) * Real.log (n : ℝ) ≤ (d n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le).trans hdb
    have hd_pos : (0 : ℝ) < d n := by
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCℓ) hlog_pos]
    by_cases hμ0 : (k' n : ℝ) * (p_t : ℝ) = 0
    · have hzero : (bernoulliPi (fun _ : Fin (k' n) => p_t) (fun _ => hp_t)).toOuterMeasure
          {v | (d n : ℝ) ≤ (hammingWeight v : ℝ)} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff]
        refine Set.disjoint_left.mpr fun v hv hge => ?_
        have hwt0 : hammingWeight v = 0 := by
          rw [hammingWeight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          rcases mul_eq_zero.mp hμ0 with hk0 | hp0
          · have hkn0 : k' n = 0 := Nat.cast_eq_zero.mp hk0
            have := j.isLt; omega
          · rw [PMF.mem_support_iff, bernoulliPi_apply] at hv
            intro hvj; apply hv
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            rw [hvj, bernoulliPMF_true, show p_t = 0 from NNReal.coe_eq_zero.mp hp0]; simp
        simp only [Set.mem_ofPred_eq, hwt0, Nat.cast_zero] at hge
        linarith
      rw [hzero, ENNReal.toReal_zero]; positivity
    · have hμ_pos : 0 < (k' n : ℝ) * (p_t : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hμ0)
      have hk'_ne : (k' n : ℝ) ≠ 0 := left_ne_zero_of_mul hμ0
      have hp_ne : (p_t : ℝ) ≠ 0 := right_ne_zero_of_mul hμ0
      have hμ_le : (k' n : ℝ) * (p_t : ℝ) ≤ C_ℓ * Real.log (n : ℝ) := by
        have hk_r : (k' n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkle
        calc (k' n : ℝ) * (p_t : ℝ) ≤ (n : ℝ) * ((ℓ n : ℝ) / (n : ℝ)) := by
              rw [hp_t_coe]
              exact mul_le_mul_of_nonneg_right hk_r (by positivity)
          _ = (ℓ n : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
          _ ≤ C_ℓ * Real.log (n : ℝ) := hℓhi
      set δ_c : ℝ := (d n : ℝ) / ((k' n : ℝ) * (p_t : ℝ)) - 1
      have hδ_ge1 : 1 ≤ δ_c := by
        have h2 : 2 ≤ (d n : ℝ) / ((k' n : ℝ) * (p_t : ℝ)) :=
          (le_div_iff₀ hμ_pos).mpr (by linarith)
        linarith
      have h1d : (1 + δ_c) * ((k' n : ℝ) * (p_t : ℝ)) = (d n : ℝ) := by
        dsimp only [δ_c]; field_simp; ring
      have hch := chernoff_upper (n := k' n) p_t hp_t (by linarith : 0 ≤ δ_c)
      rw [h1d] at hch
      refine hch.trans ?_
      rw [show 1 / ((n : ℝ) ^ (deg + 2)) = Real.exp (-((deg : ℝ) + 2) * Real.log (n : ℝ)) by
        rw [one_div, neg_mul, Real.exp_neg,
          show (deg : ℝ) + 2 = ((deg + 2 : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_nat_mul, Real.exp_log hn_pos]]
      refine Real.exp_le_exp.mpr ?_
      have hquad : (d n : ℝ) / 6 ≤ δ_c ^ 2 * ((k' n : ℝ) * (p_t : ℝ)) / (2 + δ_c) := by
        have hδμ : (d n : ℝ) / 2 ≤ δ_c * ((k' n : ℝ) * (p_t : ℝ)) := by
          have : δ_c * ((k' n : ℝ) * (p_t : ℝ)) = (d n : ℝ) - (k' n : ℝ) * (p_t : ℝ) := by
            dsimp only [δ_c]; field_simp
          linarith
        have hfrac : 1 / 3 ≤ δ_c / (2 + δ_c) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        calc (d n : ℝ) / 6 = (1 / 3) * ((d n : ℝ) / 2) := by ring
          _ ≤ (δ_c / (2 + δ_c)) * (δ_c * ((k' n : ℝ) * (p_t : ℝ))) :=
              mul_le_mul hfrac hδμ (by positivity) (by positivity)
          _ = δ_c ^ 2 * ((k' n : ℝ) * (p_t : ℝ)) / (2 + δ_c) := by ring
      linarith
  have htot_le : (P.toOuterMeasure {sk | ∃ t : Fin n,
        d n ≤ (Finset.univ.filter fun j : Fin (k' n) => sk j t = true).card}).toReal ≤
      (n : ℝ) * (1 / ((n : ℝ) ^ (deg + 2))) := by
    calc _ ≤ ∑ _t : Fin n, (1 / ((n : ℝ) ^ (deg + 2))) :=
          hprob_ub.trans (Finset.sum_le_sum fun t _ => hper_t t)
      _ = (n : ℝ) * (1 / ((n : ℝ) ^ (deg + 2))) := by simp
  have hmul := mul_le_mul_of_nonneg_left htot_le (pow_nonneg hn_pos.le deg)
  refine hmul.trans (le_of_eq ?_)
  rw [show deg + 2 = deg + 1 + 1 by omega, pow_succ, pow_succ]; field_simp

/-! ### Lemma 6.7 (`lem: time_space_robust`, `time-space.tex:67-106`) -/

private theorem bernoulliPi_split {n k : ℕ} (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPi (fun _ : Fin (n + k) => p) (fun _ => hp)).map (ssrSplitEquiv n k) =
      (bernoulliPi (fun _ : Fin n => p) (fun _ => hp)).bind fun e₁ =>
        (bernoulliPi (fun _ : Fin k => p) (fun _ => hp)).map fun e₂ => (e₁, e₂) := by
  ext ⟨e₁, e₂⟩
  rw [PMF.map_apply, tsum_eq_single (ssrJoin e₁ e₂)]
  · have heq : ssrSplitEquiv n k (ssrJoin e₁ e₂) = (e₁, e₂) := by
      simp [ssrSplitEquiv]
    simp only [heq, ↓reduceIte]
    rw [PMF.bind_apply, tsum_eq_single e₁]
    · rw [PMF.map_apply, tsum_eq_single e₂]
      · simp only [↓reduceIte, bernoulliPi_apply]
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          change bernoulliPMF p hp (ssrHead (ssrJoin e₁ e₂) i) = _
          rw [ssrHead_ssrJoin]
        · refine Finset.prod_congr rfl fun j _ => ?_
          change bernoulliPMF p hp (ssrTail (ssrJoin e₁ e₂) j) = _
          rw [ssrTail_ssrJoin]
      · intro e₂' h; simp [Ne.symm h]
    · intro e₁' h
      have h0 : ((bernoulliPi (fun _ : Fin k => p) (fun _ => hp)).map fun e₂' => (e₁', e₂')) (e₁,
        e₂) = 0 := by
        rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun e₂' => by simp [Ne.symm h]
      simp [h0]
  · intro e he
    have hne : (e₁, e₂) ≠ ssrSplitEquiv n k e := fun h => he (by
      have := congrArg (ssrSplitEquiv n k).symm h
      simpa [ssrSplitEquiv] using this.symm)
    simp [hne]

/-- **Finite robustness bound for `ssrScheme` under `BSC(p)`**: for every `n`, `ℓ ≤ n`, `k'`,
`p, ε ≤ 1 / 2`, and `q_p ∈ [p, 1 / 2)`, if every `d ≤ q_p * n` yields conditional match probability
`≥ α`, and `τ := k' / 2 + n^δ √k' ≤ α * k'`, then the `BSC(p)` decoding failure probability is at
most `2 exp (-n^{0.2} / 8) + exp (-2 (q_p - p)² n) + exp (-2 (α k' - τ)² / k')`. -/
theorem timeSpace_robust_finite {ℓf k'f : ℕ → ℕ} (hℓf : ∀ m, ℓf m ≤ m)
    {εf : ℕ → ℝ≥0} (hεf : ∀ m, εf m ≤ 1 / 2) {n : ℕ} (hk' : 0 < k'f n)
    {p : ℝ≥0} (hp : p ≤ 1) {δ q_p α : ℝ} (hpq : (p : ℝ) ≤ q_p)
    (hα : ∀ d : ℕ, d ≤ n → (d : ℝ) ≤ q_p * (n : ℝ) →
      α ≤ 1 / 2 + (εf n : ℝ) * (1 - 2 * (p : ℝ)) * hypergeometricParityBias n d (ℓf n))
    (hτ : (k'f n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k'f n : ℝ) ≤ α * (k'f n : ℝ)) :
    (Game.failProbability <|
      ((ssrScheme ℓf k'f hℓf εf hεf δ).keyGen n).bind fun sk =>
        ((ssrScheme ℓf k'f hℓf εf hεf δ).encode n sk).bind fun x =>
          (bscChannel p hp (n + k'f n) x).bind fun y =>
            (ssrScheme ℓf k'f hℓf εf hεf δ).decode n sk y : ℝ) ≤
      2 * Real.exp (-((1 / (2 * (n : ℝ) ^ (0.4 : ℝ))) ^ 2 * (n : ℝ) / 2)) +
      Real.exp (-2 * (q_p - (p : ℝ)) ^ 2 * (n : ℝ)) +
      Real.exp (-2 * (α * (k'f n : ℝ) - ((k'f n : ℝ) / 2 +
        (n : ℝ) ^ δ * Real.sqrt (k'f n : ℝ))) ^ 2 / (k'f n : ℝ)) := by
  classical
  let ℓ : ℕ := ℓf n
  let k' : ℕ := k'f n
  let ε : ℝ≥0 := εf n
  have hℓ : ℓ ≤ n := hℓf n
  have hε : ε ≤ 1 / 2 := hεf n
  let scheme := ssrScheme ℓf k'f hℓf εf hεf δ
  let thresh : ℝ := (k' : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' : ℝ)
  let σ : ℝ := 1 / (2 * (n : ℝ) ^ (0.4 : ℝ))
  have hσ0 : 0 ≤ σ := by positivity
  -- Rewrite the `BSC(p)` experiment using `ssrSplitEquiv` and `atilde = a ⊕ e_head`.
  let U_a := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let P_sk : PMF (Fin k' → Fin n → Bool) := Cslib.Probability.PMF.pi fun _ : Fin k' =>
    Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n) (hammingSphere_nonempty hℓ)
  let P_e := bernoulliPi (fun _ : Fin k' => ssrNoiseRate ε hε)
    (fun _ => ssrNoiseRate_le_one ε hε)
  let P_eh := bernoulliPi (fun _ : Fin n => p) (fun _ => hp)
  let P_et := bernoulliPi (fun _ : Fin k' => p) (fun _ => hp)
  have hexp_eq : (P_sk.bind fun sk => (scheme.encode n sk).bind fun x =>
        (bscChannel p hp (n + k') x).bind fun y => scheme.decode n sk y) =
      P_eh.bind fun eh => U_a.bind fun atilde =>
        P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
          @decide (IsDeltaBiased σ atilde ∧
            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
              boolInnerProd eh (sk j) =
                xor (e j) (et j)).card : ℝ)) (Classical.propDecidable _) := by
    change (P_sk.bind fun sk =>
        (U_a.bind fun a => P_e.map fun e =>
          ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j))).bind fun x =>
          ((bernoulliPi (fun _ : Fin (n + k') => p) (fun _ => hp)).map
            fun ec i => xor (x i) (ec i)).bind fun y =>
            PMF.pure (@decide (IsDeltaBiased σ (ssrHead y) ∧
              thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                boolInnerProd (ssrHead y) (sk j) = ssrTail y j).card : ℝ))
              (Classical.propDecidable _))) = _
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    -- Split `e_chan : Fin (n + k') → Bool` into `(eh, et)` via `bernoulliPi_split`.
    have hchan : ∀ (a : Fin n → Bool) (sk : Fin k' → Fin n → Bool) (e : Fin k' → Bool),
        ((bernoulliPi (fun _ : Fin (n + k') => p) (fun _ => hp)).bind fun ec =>
          PMF.pure (@decide (IsDeltaBiased σ (ssrHead fun idx =>
              xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx) (ec idx)) ∧
            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
              boolInnerProd (ssrHead fun idx =>
                xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx) (ec idx)) (sk j) =
              ssrTail (fun idx =>
                xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx)
                  (ec idx)) j).card : ℝ))
            (Classical.propDecidable _))) =
        P_eh.bind fun eh => P_et.map fun et =>
          @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
              boolInnerProd eh (sk j) =
                xor (e j) (et j)).card : ℝ)) (Classical.propDecidable _) := by
      intro a sk e
      have hsplit := bernoulliPi_split (n := n) (k := k') p hp
      have h1 : ((bernoulliPi (fun _ : Fin (n +
        k') => p) (fun _ => hp)).map (ssrSplitEquiv n k')).bind
          (fun pair => PMF.pure (@decide (IsDeltaBiased σ (fun i => xor (a i) (pair.1 i)) ∧
            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
              boolInnerProd pair.1 (sk j) = xor (e j) (pair.2 j)).card : ℝ))
            (Classical.propDecidable _))) =
          P_eh.bind fun eh => P_et.map fun et =>
            @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
              thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
              (Classical.propDecidable _) := by
        rw [hsplit]; simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]; rfl
      rw [← h1, PMF.bind_map]
      congr 1; funext ec
      congr 1
      have hhead : (ssrHead fun idx =>
          xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx) (ec idx)) =
          fun i => xor (a i) (ssrHead ec i) := by
        funext i; simp [ssrHead]
      have htail : ∀ j : Fin k', ssrTail (fun idx =>
          xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx) (ec idx)) j =
          xor (xor (boolInnerProd a (sk j)) (e j)) (ssrTail ec j) := fun j => by
        simp [ssrTail]
      have hcond : ∀ j : Fin k',
          (boolInnerProd (fun i => xor (a i) (ssrHead ec i)) (sk j) =
            xor (xor (boolInnerProd a (sk j)) (e j)) (ssrTail ec j)) ↔
          (boolInnerProd (ssrHead ec) (sk j) = xor (e j) (ssrTail ec j)) := fun j => by
        rw [boolInnerProd_xor_left]
        cases boolInnerProd a (sk j) <;> cases boolInnerProd (ssrHead ec) (sk j) <;>
          cases e j <;> cases ssrTail ec j <;> decide
      have hfilt : (Finset.univ.filter fun j : Fin k' =>
            boolInnerProd (ssrHead fun idx =>
              xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx) (ec idx)) (sk j) =
            ssrTail (fun idx =>
              xor (ssrJoin a (fun j => xor (boolInnerProd a (sk j)) (e j)) idx) (ec idx)) j) =
          Finset.univ.filter fun j : Fin k' =>
            boolInnerProd (ssrHead ec) (sk j) = xor (e j) (ssrTail ec j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhead, htail, hcond]
      rw [hfilt, hhead]; rfl
    simp_rw [hchan]
    -- Reorder `U_a`, `P_sk`, `P_e`, `P_eh`, `P_et` and change variables `atilde = a ⊕ eh`.
    have hswap1 : (U_a.bind fun a => P_sk.bind fun sk => P_e.bind fun e =>
          P_eh.bind fun eh => P_et.map fun et =>
            @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
              thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
              (Classical.propDecidable _)) =
        P_eh.bind fun eh => U_a.bind fun a => P_sk.bind fun sk =>
          P_e.bind fun e => P_et.map fun et =>
          @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
              boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
            (Classical.propDecidable _) := by
      have h1 : ∀ a : Fin n → Bool,
          (P_sk.bind fun sk => P_e.bind fun e => P_eh.bind fun eh => P_et.map fun et =>
            @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
              thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
              (Classical.propDecidable _)) =
          P_eh.bind fun eh => P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
            @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
              thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
              (Classical.propDecidable _) := fun a => by
        have h2 : ∀ sk : Fin k' → Fin n → Bool,
            (P_e.bind fun e => P_eh.bind fun eh => P_et.map fun et =>
              @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
                thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                  boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
                (Classical.propDecidable _)) =
            P_eh.bind fun eh => P_e.bind fun e => P_et.map fun et =>
              @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
                thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                  boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
                (Classical.propDecidable _) := fun sk => PMF.bind_comm P_e P_eh _
        simp_rw [h2]; exact PMF.bind_comm P_sk P_eh _
      simp_rw [h1]; exact PMF.bind_comm U_a P_eh _
    rw [hswap1]
    congr 1; funext eh
    let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun a i => xor (a i) (eh i)
        invFun := fun atilde i => xor (atilde i) (eh i)
        left_inv := fun a => by funext i; dsimp only; cases a i <;> cases eh i <;> rfl
        right_inv := fun atilde => by funext i; dsimp only; cases atilde i <;> cases eh i <;> rfl }
    let f : (Fin n → Bool) → PMF Bool := fun atilde =>
      P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
        @decide (IsDeltaBiased σ atilde ∧
          thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
            boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
          (Classical.propDecidable _)
    have hfun : (fun a => P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
        @decide (IsDeltaBiased σ (fun i => xor (a i) (eh i)) ∧
          thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
            boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
          (Classical.propDecidable _)) = fun a => f (φ a) := rfl
    exact (congrArg U_a.bind hfun).trans (Cslib.Probability.PMF.uniformOfFintype_bind_equiv φ f)
  -- Now bound `failProbability` = `Pr[false]` by `Pr[¬ IsDeltaBiased σ atilde] + Pr[|eh| > q_p n] +
  -- Hoeffding`.
  rw [Game.coe_failProbability]
  change ((P_sk.bind fun sk => (scheme.encode n sk).bind fun x =>
    (bscChannel p hp (n + k') x).bind fun y => scheme.decode n sk y) false).toReal ≤ _
  rw [hexp_eq]
  -- Conditional bound for a fixed `eh` with `|eh| ≤ q_p * n`:
  have hcond_eh : ∀ eh : Fin n → Bool, (hammingWeight eh : ℝ) ≤ q_p * (n : ℝ) →
      ((P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
        @decide (thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
          boolInnerProd eh (sk j) =
            xor (e j) (et j)).card : ℝ)) (Classical.propDecidable _)) false).toReal ≤
        Real.exp (-2 * (α * (k' : ℝ) - thresh) ^ 2 / (k' : ℝ)) := by
    intro eh heh
    -- Under `(P_sk, P_e, P_et)`, the `k'` bits `w_j = decide (eh · sk_j = e_j ⊕ et_j)` are i.i.d.!
    let q_one : PMF Bool :=
      (Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
        (hammingSphere_nonempty hℓ)).bind fun s =>
        (bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).bind fun e_j =>
          (bernoulliPMF p hp).map fun et_j => decide (boolInnerProd eh s = xor e_j et_j)
    have hlaw_w : (P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
          (fun j : Fin k' => decide (boolInnerProd eh (sk j) = xor (e j) (et j)))) =
        Cslib.Probability.PMF.pi fun _ : Fin k' => q_one := by
      ext w
      rw [Cslib.Probability.PMF.pi_apply]
      have hfac : ∀ j : Fin k', q_one (w j) =
          ∑ s : Fin n → Bool, ∑ e_j : Bool, ∑ et_j : Bool,
            Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
              (hammingSphere_nonempty hℓ) s *
            (bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε) e_j *
              (if w j = decide (boolInnerProd eh s =
                xor e_j et_j) then bernoulliPMF p hp et_j else 0)) := by
        intro j
        simp only [q_one, PMF.bind_apply, PMF.map_apply, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e_j _ =>
          Finset.sum_congr rfl fun et_j _ => ?_
        by_cases h : w j = decide (boolInnerProd eh s = xor e_j et_j) <;> simp [h]
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      simp_rw [Fintype.prod_sum]
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun sk _ => ?_
      rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun et _ => ?_
      simp only [P_sk, P_e, P_et, bernoulliPi_apply, Cslib.Probability.PMF.pi_apply,
        Finset.prod_mul_distrib]
      by_cases hw : w = fun j => decide (boolInnerProd eh (sk j) = xor (e j) (et j))
      · subst hw; simp
      · simp only [hw, ↓reduceIte, mul_zero]
        have ⟨j, hj⟩ : ∃ j, w j ≠ decide (boolInnerProd eh (sk j) = xor (e j) (et j)) := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        have hzero : ∏ i : Fin k', (if w i = decide (boolInnerProd eh (sk i) =
          xor (e i) (et i)) then
            bernoulliPMF p hp (et i) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        rw [hzero, mul_zero, mul_zero]
    -- Compute `q_one true = 1 / 2 + ε * (1 - 2 p) * hypergeometricParityBias n |eh| ℓ ≥ α`.
    have hq_ge : α ≤ (q_one true).toReal := by
      have hcond_eq : q_one =
          (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
            (hammingSphere_nonempty hℓ)).map
              (boolInnerProd eh)).bind fun b₁ =>
            ((bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).bind fun e_j =>
              (bernoulliPMF p hp).map fun et_j => xor e_j et_j).map fun b₂ => xor b₁ b₂).map
            Bool.not := by
        simp only [q_one, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        congr 1; funext s; congr 1; funext e_j; congr 1; funext et_j
        cases boolInnerProd eh s <;> cases e_j <;> cases et_j <;> decide
      have htrue_eq : (q_one true).toReal =
          ((((Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
            (hammingSphere_nonempty hℓ)).map
              (boolInnerProd eh)).bind fun b₁ =>
            ((bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).bind fun e_j =>
              (bernoulliPMF p hp).map fun et_j => xor e_j et_j).map
              fun b₂ => xor b₁ b₂) false).toReal := by
        rw [hcond_eq, PMF.map_apply, tsum_bool]
        simp
      rw [htrue_eq, xor_two_indep_prob, xor_two_indep_prob, bernoulliPMF_false_toReal,
        bernoulliPMF_false_toReal, ssrNoiseRate_coe]
      have hS_prob : (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
            (hammingSphere_nonempty hℓ)).map (boolInnerProd eh)) false).toReal =
          (1 + hypergeometricParityBias n (hammingWeight eh) ℓ) / 2 := by
        have h1 := hypergeometricSphere_parity_prob hℓ (Finset.univ.filter fun i : Fin n => eh i =
          true)
        have hcard : (Finset.univ.filter fun i : Fin n => eh i = true).card = hammingWeight eh :=
          (hammingWeight_eq_card_filter eh).symm
        rw [hcard, hypergeometricParityBias_symm hℓ (hammingWeight_le eh)] at h1
        exact h1
      rw [hS_prob]
      have hsimp : (1 + (2 * ((1 + hypergeometricParityBias n (hammingWeight eh) ℓ) / 2) - 1) *
            (2 * ((1 + (2 * (1 - (1 / 2 - (ε : ℝ))) - 1) * (2 * (1 - (p : ℝ)) - 1)) / 2) - 1)) / 2 =
          1 / 2 + (ε : ℝ) * (1 -
            2 * (p : ℝ)) * hypergeometricParityBias n (hammingWeight eh) ℓ := by
        ring
      rw [hsimp]
      exact hα (hammingWeight eh) (hammingWeight_le eh) heh
    -- Apply Hoeffding (`pi_sum_le_mean_sub`) to `k'` i.i.d. `q_one` variables!
    have hcomp_dec : (P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
          @decide (thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
            boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ)) (Classical.propDecidable _)) =
        (Cslib.Probability.PMF.pi fun _ : Fin k' => q_one).map fun w =>
          @decide (thresh ≤ (hammingWeight w : ℝ)) (Classical.propDecidable _) := by
      rw [← hlaw_w, PMF.map_bind]
      congr 1; funext sk
      rw [PMF.map_bind]
      congr 1; funext e
      rw [PMF.map_comp]
      refine congrArg (fun f => PMF.map f P_et) (funext fun et => ?_)
      simp only [Function.comp_def, hammingWeight_eq_card_filter, decide_eq_true_eq]
    rw [hcomp_dec]
    have hfalse_eq : (((Cslib.Probability.PMF.pi fun _ : Fin k' => q_one).map fun w =>
          @decide (thresh ≤ (hammingWeight w : ℝ)) (Classical.propDecidable _)) false).toReal =
        ((Cslib.Probability.PMF.pi fun _ : Fin k' => q_one).toOuterMeasure
          {w | (hammingWeight w : ℝ) < thresh}).toReal := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      congr 1; refine tsum_congr fun w => ?_
      by_cases hw : (hammingWeight w : ℝ) < thresh
      · rw [Set.indicator_of_mem (show w ∈ {w | (hammingWeight w : ℝ) < thresh} from hw)]
        simp [not_le.mpr hw]
      · rw [Set.indicator_of_notMem (show w ∉ {w | (hammingWeight w : ℝ) < thresh} from hw)]
        simp [not_lt.mp hw]
    rw [hfalse_eq]
    let score : Fin k' → Bool → ℝ := fun _ b => if b then 1 else 0
    have hscore : ∀ i b, b ∈ q_one.support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b _; cases b <;> simp [score]
    have hmean : ∑ i : Fin k', ∑ b : Bool, (q_one b).toReal * score i b =
      (k' : ℝ) * (q_one true).toReal := by
      have h1 : ∀ i : Fin k', ∑ b : Bool, (q_one b).toReal * score i b = (q_one true).toReal :=
        fun _ => by
        rw [Fintype.sum_bool]; simp [score]
      simp_rw [h1]; simp
    set μ := (k' : ℝ) * (q_one true).toReal
    set gap := μ - thresh
    have hτ' : thresh ≤ α * (k' : ℝ) := hτ
    have hgap_ge : α * (k' : ℝ) - thresh ≤ gap := by
      have : α * (k' : ℝ) ≤ μ := by
        have := mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg k')
        dsimp only [μ]; linarith
      dsimp only [gap]; linarith
    have hgap0 : 0 ≤ gap := by linarith [hτ']
    have hsub : {w : Fin k' → Bool | (hammingWeight w : ℝ) < thresh} ⊆
        {w | ∑ i : Fin k', score i (w i) ≤
          (∑ i : Fin k', ∑ b : Bool, (q_one b).toReal * score i b) - gap} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      rw [hmean, show ∑ i : Fin k', score i (w i) =
        (hammingWeight w : ℝ) from (hammingWeight_eq_sum w).symm]
      dsimp only [gap, μ]; linarith
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub (fun _ : Fin k' => q_one) score
      (bound := 1) (ε := gap) (by norm_num) hscore hgap0
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top_ssr _ _)
      ((Cslib.Probability.PMF.pi fun _ : Fin k' => q_one).toOuterMeasure.mono hsub)
    refine hmono.trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
    rw [Fintype.card_fin]
    have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast hk'
    have hsq : (α * (k' : ℝ) - thresh) ^ 2 ≤ gap ^ 2 :=
      pow_le_pow_left₀ (by linarith [hτ']) hgap_ge 2
    rw [show -2 * gap ^ 2 / ((k' : ℝ) * 1 ^ 2) = -2 * gap ^ 2 / (k' : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hk'_pos.le
  -- Bound `Pr[|eh| > q_p * n]` by Hoeffding.
  have heh_tail : (P_eh.toOuterMeasure {eh | q_p * (n : ℝ) < (hammingWeight eh : ℝ)}).toReal ≤
      Real.exp (-2 * (q_p - (p : ℝ)) ^ 2 * (n : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hemp : {eh : Fin 0 → Bool | q_p * ((0 : ℕ) : ℝ) < (hammingWeight eh : ℝ)} = ∅ := by
        ext eh; simp [hammingWeight_eq_card_filter]
      rw [hemp]; simp
    · let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
      have hscore : ∀ i b, b ∈ (bernoulliPMF p hp).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
        intro _ b _; cases b <;> simp [score]
      have hmean : ∑ i : Fin n, ∑ b : Bool, (bernoulliPMF p hp b).toReal * score i b =
        (n : ℝ) * (p : ℝ) := by
        have h1 : ∀ i : Fin n, ∑ b : Bool, (bernoulliPMF p hp b).toReal * score i b = (p : ℝ) :=
          fun _ => by
          rw [Fintype.sum_bool]; simp [score]
        simp_rw [h1]; simp
      set ε_h : ℝ := (q_p - (p : ℝ)) * (n : ℝ)
      have hε_h0 : 0 ≤ ε_h := by have : 0 ≤ q_p - (p : ℝ) := sub_nonneg.mpr hpq; positivity
      have hsub : {eh : Fin n → Bool | q_p * (n : ℝ) < (hammingWeight eh : ℝ)} ⊆
          {eh | (∑ i : Fin n, ∑ b : Bool, (bernoulliPMF p hp b).toReal * score i b) + ε_h ≤
            ∑ i : Fin n, score i (eh i)} := by
        intro eh heh
        simp only [Set.mem_ofPred_eq] at heh ⊢
        rw [hmean, show ∑ i : Fin n, score i (eh i) = (hammingWeight eh : ℝ) from
          (hammingWeight_eq_sum eh).symm]
        dsimp only [ε_h]; linarith
      have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add (fun _ : Fin n => bernoulliPMF p hp)
        score (bound := 1) (ε := ε_h) (by norm_num) hscore hε_h0
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top_ssr _ _)
        (P_eh.toOuterMeasure.mono hsub)
      refine hmono.trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
      rw [Fintype.card_fin]
      have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
      apply le_of_eq; dsimp only [ε_h]; field_simp
  -- Combine the 3 failure events cleanly in `ℝ≥0∞`.
  set B_bias := 2 * Real.exp (-(σ ^ 2 * (n : ℝ) / 2))
  set B_eh := Real.exp (-2 * (q_p - (p : ℝ)) ^ 2 * (n : ℝ))
  set B_w := Real.exp (-2 * (α * (k' : ℝ) - thresh) ^ 2 / (k' : ℝ))
  have hB_enn : ((P_eh.bind fun eh => U_a.bind fun atilde =>
        P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
          @decide (IsDeltaBiased σ atilde ∧
            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
              boolInnerProd eh (sk j) =
                xor (e j) (et j)).card : ℝ)) (Classical.propDecidable _)) false) ≤
      ENNReal.ofReal B_eh + ENNReal.ofReal B_bias + ENNReal.ofReal B_w := by
    rw [PMF.bind_apply]
    calc ∑' eh, P_eh eh * _
        ≤ ∑' eh, ({eh' | q_p * (n : ℝ) < (hammingWeight eh' : ℝ)}.indicator P_eh eh +
            P_eh eh * (ENNReal.ofReal B_bias + ENNReal.ofReal B_w)) := by
          refine tsum_le_tsum fun eh => ?_
          by_cases heh : (hammingWeight eh : ℝ) ≤ q_p * (n : ℝ)
          · rw [Set.indicator_of_notMem
                (show eh ∉ {eh' | q_p * (n : ℝ) < (hammingWeight eh' : ℝ)} from not_lt.mpr heh),
              zero_add]
            refine mul_le_mul le_rfl ?_ zero_le zero_le
            rw [PMF.bind_apply]
            calc ∑' atilde, U_a atilde * _
                ≤ ∑' atilde, ({a' | ¬ IsDeltaBiased σ a'}.indicator U_a atilde +
                  U_a atilde * ENNReal.ofReal B_w) := by
                  refine tsum_le_tsum fun atilde => ?_
                  by_cases ha : IsDeltaBiased σ atilde
                  · rw [Set.indicator_of_notMem
                      (show atilde ∉ {a' | ¬ IsDeltaBiased σ a'} from not_not.mpr ha), zero_add]
                    refine mul_le_mul le_rfl ?_ zero_le zero_le
                    have hsimpl : (P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
                          @decide (IsDeltaBiased σ atilde ∧
                            thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                              boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
                            (Classical.propDecidable _)) =
                        (P_sk.bind fun sk => P_e.bind fun e => P_et.map fun et =>
                          @decide (thresh ≤ ((Finset.univ.filter fun j : Fin k' =>
                            boolInnerProd eh (sk j) = xor (e j) (et j)).card : ℝ))
                            (Classical.propDecidable _)) := by
                      congr 1; funext sk; congr 1; funext e; congr 1; funext et
                      simp [ha]
                    rw [hsimpl, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                    exact ENNReal.ofReal_le_ofReal (hcond_eh eh heh)
                  · rw [Set.indicator_of_mem (show atilde ∈ {a' | ¬ IsDeltaBiased σ a'} from ha)]
                    calc U_a atilde * _ ≤ U_a atilde * 1 :=
                      mul_le_mul le_rfl (PMF.coe_le_one _ _) zero_le zero_le
                      _ = U_a atilde := mul_one _
                      _ ≤ _ := le_self_add
              _ = U_a.toOuterMeasure {a' | ¬ IsDeltaBiased σ a'} + ENNReal.ofReal B_w := by
                  rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, U_a.tsum_coe,
                    one_mul]
              _ ≤ ENNReal.ofReal B_bias + ENNReal.ofReal B_w := by
                  refine add_le_add ?_ le_rfl
                  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top_ssr _ _)]
                  exact ENNReal.ofReal_le_ofReal (uniform_not_isDeltaBiased_le hσ0)
          · push Not at heh
            rw [Set.indicator_of_mem
              (show eh ∈ {eh' | q_p * (n : ℝ) < (hammingWeight eh' : ℝ)} from heh)]
            calc P_eh eh * _ ≤ P_eh eh * 1 := mul_le_mul le_rfl (PMF.coe_le_one _ _) zero_le zero_le
              _ = P_eh eh := mul_one _
              _ ≤ _ := le_self_add
      _ = P_eh.toOuterMeasure {eh' | q_p * (n : ℝ) < (hammingWeight eh' : ℝ)} +
            (ENNReal.ofReal B_bias + ENNReal.ofReal B_w) := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, P_eh.tsum_coe, one_mul]
      _ ≤ ENNReal.ofReal B_eh + ENNReal.ofReal B_bias + ENNReal.ofReal B_w := by
          rw [add_assoc]
          refine add_le_add ?_ le_rfl
          rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top_ssr _ _)]
          exact ENNReal.ofReal_le_ofReal heh_tail
  have htop : ENNReal.ofReal B_eh + ENNReal.ofReal B_bias + ENNReal.ofReal B_w ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩,
      ENNReal.ofReal_ne_top⟩
  have hmono := ENNReal.toReal_mono htop hB_enn
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hmono
  linarith

/-- **Lemma 6.7 (`lem: time_space_robust`, `time-space.tex:67-106`)**:
for any constant `p ∈ [0, 1 / 2)`, any constant `δ > 0`, any `ε : ℕ → ℝ≥0` with `0 < ε n ≤ 1 / 2`,
and any `k' : ℕ → ℕ` with `(2 * n ^ (2 * δ) / ε n) ^ 2 ≤ k' n` eventually, there exists a constant
`c > 0` such that taking `ℓ n = min n ⌊c * log n⌋`, `ssrScheme ℓ k' _ ε hε δ` is robust to
`BSC(p)`. -/
theorem timeSpace_robust {p : ℝ≥0} (hp : (p : ℝ) < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℕ → ℝ≥0} (hε_pos : ∀ n, 0 < ε n) (hε_le : ∀ n, ε n ≤ 1 / 2)
    {k' : ℕ → ℕ}
    (hk' : ∀ᶠ n : ℕ in Filter.atTop, (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 ≤ (k' n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      (ssrScheme (fun n => min n ⌊c * Real.log (n : ℝ)⌋₊) k' (fun _ => min_le_left _ _)
        ε hε_le δ).IsRobust (bscChannel p
          (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith)) := by
  have hp1 : p ≤ 1 := by rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith
  set q_p : ℝ := ((p : ℝ) + 1 / 2) / 2
  have hpq : (p : ℝ) < q_p := by dsimp only [q_p]; linarith
  have hq_lt : q_p < 1 / 2 := by dsimp only [q_p]; linarith
  set γ : ℝ := (1 - 2 * q_p) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_le1 : γ ≤ 1 := by dsimp only [γ]; linarith [NNReal.coe_nonneg p]
  set A : ℝ := max 1 (-Real.log γ)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_log : -Real.log γ ≤ A := le_max_right _ _
  set c : ℝ := δ / (2 * A)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  let ℓ : ℕ → ℕ := fun n => min n ⌊c * Real.log (n : ℝ)⌋₊
  have hℓ_le : ∀ n, ℓ n ≤ n := fun _ => min_le_left _ _
  -- Asymptotic inequalities ensuring `hypergeometric_parity_bias_ge_alternating` applies.
  have hlog_div : Filter.Tendsto (fun n : ℕ => c * Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)
    := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h1 := ((tendsto_const_nhds (x := c)).mul h0).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_one, mul_div_assoc] using h1
  have hlog2_div : Filter.Tendsto (fun n : ℕ => (c * Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.5)).tendsto_div_nhds_zero
    have hsq := ((tendsto_const_nhds (x := c ^ 2)).mul (h0.mul h0)).comp tendsto_natCast_atTop_atTop
    have heq : ∀ᶠ n : ℕ in Filter.atTop,
        c ^ 2 * ((Real.log (n : ℝ) / (n : ℝ) ^ (0.5 : ℝ)) *
          (Real.log (n : ℝ) / (n : ℝ) ^ (0.5 : ℝ))) =
          (c * Real.log (n : ℝ)) ^ 2 / (n : ℝ) :=
      (Filter.eventually_ge_atTop 1).mono fun n hn1 => by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [div_mul_div_comm, ← sq, ← Real.rpow_add hn_pos]; norm_num; ring
    simpa using hsq.congr' heq
  have hs1 : ∀ᶠ n : ℕ in Filter.atTop, c * Real.log (n : ℝ) / (n : ℝ) < γ :=
    hlog_div.eventually (gt_mem_nhds hγ_pos)
  have hs2 : ∀ᶠ n : ℕ in Filter.atTop, (c * Real.log (n : ℝ)) ^ 2 / (n : ℝ) < γ ^ 2 :=
    hlog2_div.eventually (gt_mem_nhds (sq_pos_of_pos hγ_pos))
  have h12p : 0 < (1 - 2 * (p : ℝ)) / 2 := by linarith
  have hpow_big : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((1 - 2 * (p : ℝ)) / 2) ≤ (n : ℝ) ^ (δ / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  -- Build the negligible upper-bound function as a sum of 3 stretched exponentials.
  have hneg1 : Negligible fun n => Real.toNNReal (2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)))
    := by
    have h := (negligible_exp_neg_rpow (c := 1 / 8) (α :=
      0.2) (by norm_num) (by norm_num)).const_mul 2
    refine isErrorClass_negligible.mono h fun n => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hneg2 : Negligible fun n => Real.toNNReal (Real.exp (-(2 * (q_p -
    (p : ℝ)) ^ 2) * (n : ℝ) ^ (1 : ℝ))) :=
    negligible_exp_neg_rpow (c := 2 * (q_p - (p : ℝ)) ^ 2) (α := 1) (by positivity) (by norm_num)
  have hneg3 : Negligible fun n => Real.toNNReal (Real.exp (-2 * (n : ℝ) ^ (2 * δ))) :=
    negligible_exp_neg_rpow (c := 2) (α := 2 * δ) (by norm_num) (by positivity)
  have hsum_neg := (hneg1.add hneg2).add hneg3
  rw [ZeroBitSecretKeyPRC.isRobust_iff, negligible_iff_coe]
  rw [negligible_iff_coe] at hsum_neg
  intro deg
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hsum_neg deg)
  refine (((hk'.and (hs1.and hs2)).and hpow_big).and (Filter.eventually_ge_atTop 2)).mono
    fun n ⟨⟨⟨hk'n, ⟨hsm1, hsm2⟩⟩, hpb⟩, hn2⟩ => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hε_n : (0 : ℝ) < (ε n : ℝ) := by exact_mod_cast hε_pos n
  have hk'_pos_r : (0 : ℝ) < k' n := by
    have h1 : 0 < (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 := by positivity
    linarith
  have hk'_pos : 0 < k' n := by exact_mod_cast hk'_pos_r
  have hℓ_le_clog : (ℓ n : ℝ) ≤ c * Real.log (n : ℝ) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  -- Check the conditional match lower bound `α = 1 / 2 + ε n / n^δ`.
  set α : ℝ := 1 / 2 + (ε n : ℝ) / (n : ℝ) ^ δ
  have hα_cond : ∀ d : ℕ, d ≤ n → (d : ℝ) ≤ q_p * (n : ℝ) →
      α ≤ 1 / 2 + (ε n : ℝ) * (1 - 2 * (p : ℝ)) * hypergeometricParityBias n d (ℓ n) := by
    intro d _ hdq
    have hℓ_lt_γn : (ℓ n : ℝ) < γ * (n : ℝ) :=
      hℓ_le_clog.trans_lt ((div_lt_iff₀ hn_pos).mp hsm1)
    have hsum_lt_r : 2 * (d : ℝ) + (ℓ n : ℝ) < (n : ℝ) := by dsimp only [γ] at hℓ_lt_γn; linarith
    have hsum_lt : 2 * d + ℓ n < n := by exact_mod_cast hsum_lt_r
    have hrem_ge : γ * (n : ℝ) ≤ (n : ℝ) - 2 * (d : ℝ) - (ℓ n : ℝ) := by
      dsimp only [γ] at hℓ_lt_γn ⊢; linarith
    have hquad_r : 2 * (d : ℝ) * (ℓ n : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (d : ℝ) - (ℓ n : ℝ)) ^ 2 := by
      have h1 : (c * Real.log (n : ℝ)) ^ 2 < γ ^ 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsm2
      have h2 : (ℓ n : ℝ) ^ 2 ≤ (c * Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le_clog 2
      have h3 : 2 * (d : ℝ) ≤ (n : ℝ) := by nlinarith
      have h4 : 2 * (d : ℝ) * (ℓ n : ℝ) ^ 2 ≤ (n : ℝ) * (γ ^ 2 * (n : ℝ)) :=
        mul_le_mul h3 (h2.trans h1.le) (by positivity) hn_pos.le
      have h5 : (γ * (n : ℝ)) ^ 2 ≤ ((n : ℝ) - 2 * (d : ℝ) - (ℓ n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrem_ge 2
      linarith [show (n : ℝ) * (γ ^ 2 * (n : ℝ)) = (γ * (n : ℝ)) ^ 2 by ring]
    have hquad : 2 * d * (ℓ n) ^ 2 ≤ (n - 2 * d - ℓ n) ^ 2 := by
      have hsub_cast : ((n - 2 * d - ℓ n : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) - (ℓ n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have : ((2 * d * (ℓ n) ^ 2 : ℕ) : ℝ) ≤ (((n - 2 * d - ℓ n) ^ 2 : ℕ) : ℝ) := by
        push_cast; rw [hsub_cast]; exact hquad_r
      exact_mod_cast this
    have hbias_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 2)) ≤ hypergeometricParityBias n d (ℓ n) := by
      have halt := hypergeometric_parity_bias_ge_alternating hsum_lt hquad
      have hbase : γ ≤ 1 - (2 * (d : ℝ) + (ℓ n : ℝ)) / (n : ℝ) := by
        rw [show 1 - (2 * (d : ℝ) + (ℓ n : ℝ)) / (n : ℝ) =
          ((n : ℝ) - 2 * (d : ℝ) - (ℓ n : ℝ)) / (n : ℝ) by field_simp; ring]
        exact (le_div_iff₀ hn_pos).mpr hrem_ge
      have hγ_pow : (n : ℝ) ^ (-(δ / 2)) ≤ γ ^ (ℓ n) := by
        rw [Real.rpow_def_of_pos hn_pos,
          show γ ^ (ℓ n) = Real.exp ((ℓ n : ℝ) * Real.log γ) by
            rw [Real.exp_nat_mul, Real.exp_log hγ_pos]]
        refine Real.exp_le_exp.mpr ?_
        have hneg_log : -A ≤ Real.log γ := by linarith
        have h1 : -(A * (ℓ n : ℝ)) ≤ (ℓ n : ℝ) * Real.log γ := by
          have := mul_le_mul_of_nonneg_left hneg_log (Nat.cast_nonneg (α := ℝ) (ℓ n))
          linarith
        have h2 : A * (ℓ n : ℝ) ≤ (δ / 2) * Real.log (n : ℝ) := by
          have h3 := mul_le_mul_of_nonneg_left hℓ_le_clog (by linarith : 0 ≤ A)
          have h4 : A * (c * Real.log (n : ℝ)) = (δ / 2) * Real.log (n : ℝ) := by
            dsimp only [c]; field_simp
          linarith
        linarith
      have hpow_le : γ ^ (ℓ n) ≤ (1 - (2 * (d : ℝ) + (ℓ n : ℝ)) / (n : ℝ)) ^ (ℓ n) :=
        pow_le_pow_left₀ hγ_pos.le hbase (ℓ n)
      linarith
    have hprod_ge : (n : ℝ) ^ (-δ) ≤ (1 - 2 * (p : ℝ)) * hypergeometricParityBias n d (ℓ n) := by
      have h12_ge : (n : ℝ) ^ (-(δ / 2)) ≤ (1 - 2 * (p : ℝ)) / 2 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) h12p,
          ← one_div]
        exact hpb
      calc (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-(δ / 2)) * (n : ℝ) ^ (-(δ / 2)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ ((1 - 2 * (p : ℝ)) / 2) * (2 * hypergeometricParityBias n d (ℓ n)) := by
            have h2 : (n : ℝ) ^ (-(δ / 2)) ≤ 2 * hypergeometricParityBias n d (ℓ n) := by linarith
            exact mul_le_mul h12_ge h2 (by positivity) (by positivity)
        _ = (1 - 2 * (p : ℝ)) * hypergeometricParityBias n d (ℓ n) := by ring
    dsimp only [α]
    have hdiv_eq : (ε n : ℝ) / (n : ℝ) ^ δ = (ε n : ℝ) * (n : ℝ) ^ (-δ) := by
      rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    rw [hdiv_eq, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod_ge hε_n.le)
  -- Check `thresh ≤ α * k'` and `2 * (α k' - thresh)^2 / k' ≥ 2 * n^(2 δ)`.
  have hrt_ge : 2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ) ≤ Real.sqrt (k' n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    exact hk'n
  have hgap_ge : (ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ) ≤
      α * (k' n : ℝ) - ((k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ)) := by
    have h1 : (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤ (ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ) := by
      have hmul : 2 * (n : ℝ) ^ (2 * δ) ≤ Real.sqrt (k' n : ℝ) * (ε n : ℝ) :=
        (div_le_iff₀ hε_n).mp hrt_ge
      have hsq : ((n : ℝ) ^ δ) ^ 2 = (n : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have h2 : 2 * ((n : ℝ) ^ δ) ^ 2 * Real.sqrt (k' n : ℝ) ≤
          (ε n : ℝ) * (Real.sqrt (k' n : ℝ) * Real.sqrt (k' n : ℝ)) := by
        rw [hsq]
        have := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (k' n : ℝ))
        linarith
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ δ)]
      nlinarith
    dsimp only [α]
    have : (1 / 2 + (ε n : ℝ) / (n : ℝ) ^ δ) * (k' n : ℝ) - (k' n : ℝ) / 2 =
        2 * ((ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ)) := by ring
    linarith
  have hτ_le : (k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ) ≤ α * (k' n : ℝ) := by
    have : 0 ≤ (ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ) := by positivity
    linarith
  have hfin := timeSpace_robust_finite hℓ_le hε_le hk'_pos hp1 hpq.le hα_cond hτ_le
  -- Bound each of the 3 terms in `hfin` by the corresponding stretched exponential.
  have ht1 : 2 * Real.exp (-((1 / (2 * (n : ℝ) ^ (0.4 : ℝ))) ^ 2 * (n : ℝ) / 2)) =
      2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) := by
    congr 2
    have hpow : ((n : ℝ) ^ (0.4 : ℝ)) ^ 2 = (n : ℝ) ^ (0.8 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (0.4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hdiv : (n : ℝ) / (n : ℝ) ^ (0.8 : ℝ) = (n : ℝ) ^ (0.2 : ℝ) := by
      calc (n : ℝ) / (n : ℝ) ^ (0.8 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (0.8 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 - 0.8 : ℝ) := (Real.rpow_sub hn_pos 1 0.8).symm
        _ = (n : ℝ) ^ (0.2 : ℝ) := by norm_num
    rw [div_pow, one_pow, mul_pow, hpow]
    have : (1 / ((2 : ℝ) ^ 2 * (n : ℝ) ^ (0.8 : ℝ))) * (n : ℝ) / 2 =
        (1 / 8 : ℝ) * ((n : ℝ) / (n : ℝ) ^ (0.8 : ℝ)) := by ring
    rw [this, hdiv]; ring
  have ht2 : Real.exp (-2 * (q_p - (p : ℝ)) ^ 2 * (n : ℝ)) =
      Real.exp (-(2 * (q_p - (p : ℝ)) ^ 2) * (n : ℝ) ^ (1 : ℝ)) := by
    rw [Real.rpow_one]; congr 1; ring
  have ht3 : Real.exp (-2 * (α * (k' n : ℝ) - ((k' n : ℝ) / 2 +
    (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ))) ^ 2 / (k' n : ℝ)) ≤
      Real.exp (-2 * (n : ℝ) ^ (2 * δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq1 : ((ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ)) ^ 2 ≤
        (α * (k' n : ℝ) - ((k' n : ℝ) / 2 + (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap_ge 2
    have hdiv_ge : 2 * (n : ℝ) ^ (2 * δ) ≤
        2 * ((ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ)) ^ 2 / (k' n : ℝ) := by
      have hsimp : 2 * ((ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ)) ^ 2 / (k' n : ℝ) =
          ((ε n : ℝ) ^ 2 / (2 * ((n : ℝ) ^ δ) ^ 2)) * (k' n : ℝ) := by field_simp
      rw [hsimp]
      have hpow2 : ((n : ℝ) ^ δ) ^ 2 = (n : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hpow4 : ((n : ℝ) ^ (2 * δ)) ^ 2 = (n : ℝ) ^ (4 * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * δ)) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hk'n
        (show 0 ≤ (ε n : ℝ) ^ 2 / (2 * ((n : ℝ) ^ δ) ^ 2) by positivity)
      have hL : (ε n : ℝ) ^ 2 / (2 * ((n : ℝ) ^ δ) ^ 2) * (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 =
          2 * (n : ℝ) ^ (2 * δ) := by
        rw [div_pow, mul_pow, hpow2, hpow4]
        have hsplit : (n : ℝ) ^ (4 * δ) = (n : ℝ) ^ (2 * δ) * (n : ℝ) ^ (2 * δ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hsplit]; field_simp
      linarith
    have hdiv_ge2 : 2 * ((ε n : ℝ) / (2 * (n : ℝ) ^ δ) * (k' n : ℝ)) ^ 2 / (k' n : ℝ) ≤
        2 * (α * (k' n : ℝ) - ((k' n : ℝ) / 2 +
          (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ))) ^ 2 / (k' n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hk'_pos_r.le
    rw [show -2 * (α * (k' n : ℝ) - ((k' n : ℝ) / 2 +
      (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ))) ^ 2 / (k' n : ℝ) =
      -(2 * (α * (k' n : ℝ) - ((k' n : ℝ) / 2 +
        (n : ℝ) ^ δ * Real.sqrt (k' n : ℝ))) ^ 2 / (k' n : ℝ)) by ring]
    linarith
  dsimp only
  rw [Pi.add_apply, Pi.add_apply, NNReal.coe_add, NNReal.coe_add,
    Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_pos.le deg)
  rw [ht1, ht2] at hfin
  refine hfin.trans (by linarith [ht3])

end Papers.arxiv_2409_07580
