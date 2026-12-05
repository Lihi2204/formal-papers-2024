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

public import Papers.arxiv_2409_07580.WeakXORBase
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Weak Planted XOR Public-Key PRC Construction (Section 5.3–5.7)

This module formalizes the weak planted XOR public-key PRC scheme (`cons: enc_LPN`), its robustness
(`lem: weakxor_robustness`), pseudosoundness (`lem: weakxor_pseudosoundness`), pseudorandomness
(`lem: weakxor_pseudorandomness`), and amplified main theorem (`thm: weakxor_bigtm`) from Section 5
of Ghentiyala and Guruswami, *New constructions of pseudorandom codes* (`arXiv:2409.07580`,
`weakxor.tex:83-146`).

## Main definitions

* `Papers.arxiv_2409_07580.weakXORScheme`: Construction 5.3 (`cons: enc_LPN`).
* `Papers.arxiv_2409_07580.multiLPNRandReducer`: randomized single-sample hybrid reducer.
* `Papers.arxiv_2409_07580.weakXORToSamples`, `weakXORToUniform`: post-processing kernels.

## Main results

* `weakxor_decode_prob_eq`, `weakxor_robustness_finite`, `weakxor_robustness` (Lemma 5.4).
* `weakxor_pseudosoundness` (Lemma 5.5).
* `multiLPN_randReducer_advantage_eq` & `weakxor_pseudorandomness` (Lemma 5.6).
* `weakxor_main_theorem` (Theorem 5.7, `thm: weakxor_bigtm`) & `weakxor_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF Matrix

/-! ### Construction 5.3 (`cons: enc_LPN`, `weakxor.tex:84-95`) -/

/-- **Construction 5.3 (`cons: enc_LPN`, `weakxor.tex:84-95`)**: the base weak planted XOR
zero-bit public-key scheme `weakXOR[m, t, ε, η]`. -/
@[expose]
noncomputable def weakXORScheme (m t : ℕ → ℕ) (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    (ε η : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1) (hη : ∀ n, η n ≤ 1) : ZeroBitPublicKeyPRC where
  SK n := Finset (Fin n)
  PK n := Matrix (Fin n) (Fin (m n)) (ZMod 2)
  codeLen n := n
  keyGen n := (plantedXORDistWithSecret n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).map Prod.swap
  encode n G :=
    (bernoulliZMod2Pi (m n) (η n) (hη n)).bind fun u =>
      (bernoulliZMod2Pi n (η n) (hη n)).map fun e =>
        zmod2VecToBool (G *ᵥ u + e)
  decode _ S x := PMF.pure (!subsetParity S x)

/-! ### Lemma 5.4 (`lem: weakxor_robustness`, `weakxor.tex:97-115`) -/

/-- Exact decoding probability of `weakXORScheme` on a fixed key `(S, G)` under the
`d`-hypergeometric channel:
`Pr[Decode(S, Hyp_d(Enc(G))) = 1] =
  (1 + (1 - 2 η)^|rowSum S G| * (1 - 2 η)^|S| * hypergeometricParityBias n d |S|) / 2`. -/
theorem weakxor_decode_prob_eq {n m d : ℕ} (hd : d ≤ n) (η : ℝ≥0) (hη : η ≤ 1)
    (S : Finset (Fin n)) (G : Matrix (Fin n) (Fin m) (ZMod 2)) :
    ((((bernoulliZMod2Pi m η hη).bind fun u =>
        (bernoulliZMod2Pi n η hη).map fun e => zmod2VecToBool (G *ᵥ u + e)).bind fun x =>
          (hypergeometricChannel n d hd x).bind fun y =>
            PMF.pure (!subsetParity S y)) true).toReal =
      (1 + (1 - 2 * (η : ℝ)) ^ (zmod2Support (rowSum S G)).card *
        (1 - 2 * (η : ℝ)) ^ S.card * hypergeometricParityBias n d S.card) / 2 := by
  have hparity_split : ∀ (u : Fin m → ZMod 2) (e : Fin n → ZMod 2) (e' : Fin n → Bool),
      subsetParity S (fun i => xor (zmod2VecToBool (G *ᵥ u + e) i) (e' i)) =
        xor (xor (subsetParity (zmod2Support (rowSum S G)) (zmod2VecToBool u))
          (subsetParity S (zmod2VecToBool e))) (subsetParity S e') := by
    intro u e e'
    have hvec : (fun i => xor (zmod2VecToBool (G *ᵥ u + e) i) (e' i)) =
        zmod2VecToBool (G *ᵥ u + e + boolVecToZMod2 e') := by
      funext i
      simp only [zmod2VecToBool_apply, Pi.add_apply, zmod2ToBool_add, boolVecToZMod2_apply,
        zmod2ToBool_boolToZMod2]
    rw [hvec, ← zmod2ToBool_sum_eq_subsetParity]
    have hsum : ∑ i ∈ S, (G *ᵥ u + e + boolVecToZMod2 e') i =
        dotProduct (rowSum S G) u + (∑ i ∈ S, e i) + ∑ i ∈ S, boolVecToZMod2 e' i := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      congr 2
      simp only [Matrix.mulVec, dotProduct, rowSum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum, zmod2ToBool_add, zmod2ToBool_add, zmod2ToBool_dotProduct,
      zmod2ToBool_sum_eq_subsetParity, zmod2ToBool_sum_eq_subsetParity]
    congr 1
    have hcancel : zmod2VecToBool (boolVecToZMod2 e') = e' := (zmod2VecEquiv n).right_inv e'
    rw [hcancel]
  let X₁ : PMF Bool := (bernoulliZMod2Pi m η hη).map fun u =>
    subsetParity (zmod2Support (rowSum S G)) (zmod2VecToBool u)
  let X₂ : PMF Bool := (bernoulliZMod2Pi n η hη).map fun e => subsetParity S (zmod2VecToBool e)
  let X₃ : PMF Bool := (Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n)
    (hammingSphere_nonempty hd)).map (subsetParity S)
  have hlaw : (((bernoulliZMod2Pi m η hη).bind fun u =>
        (bernoulliZMod2Pi n η hη).map fun e => zmod2VecToBool (G *ᵥ u + e)).bind fun x =>
          (hypergeometricChannel n d hd x).bind fun y => PMF.pure (!subsetParity S y)) =
      ((X₁.bind fun b₁ => X₂.map fun b₂ => xor b₁ b₂).bind fun b₁₂ =>
        X₃.map fun b₃ => xor b₁₂ b₃).map (! ·) := by
    simp only [hypergeometricChannel_eq_map, X₁, X₂, X₃, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    congr 1; funext u; congr 1; funext e; congr 1; funext e'
    simp only [hparity_split]; rfl
  rw [hlaw]
  have hnot_true : ∀ P : PMF Bool, ((P.map (! ·)) true).toReal = (P false).toReal := fun P => by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  rw [hnot_true, xor_two_indep_prob, xor_two_indep_prob]
  have hX₁ : (X₁ false).toReal =
    (1 + (1 - 2 * (η : ℝ)) ^ (zmod2Support (rowSum S G)).card) / 2 := by
    have h1 : X₁ = ((bernoulliZMod2Pi m η hη).map zmod2VecToBool).map
        (subsetParity (zmod2Support (rowSum S G))) := by
      rw [PMF.map_comp]; rfl
    rw [h1, bernoulliZMod2Pi_map_zmod2VecToBool, bernoulliPi_subsetParity_false]
  have hX₂ : (X₂ false).toReal = (1 + (1 - 2 * (η : ℝ)) ^ S.card) / 2 := by
    have h1 : X₂ = ((bernoulliZMod2Pi n η hη).map zmod2VecToBool).map (subsetParity S) := by
      rw [PMF.map_comp]; rfl
    rw [h1, bernoulliZMod2Pi_map_zmod2VecToBool, bernoulliPi_subsetParity_false]
  have hX₃ : (X₃ false).toReal = (1 + hypergeometricParityBias n d S.card) / 2 :=
    hypergeometricSphere_parity_prob hd S
  rw [hX₁, hX₂, hX₃]
  ring

/-- **Finite hypergeometric robustness of `weakXORScheme`**: for `η ≤ 1 / 2`, `2 * d + |S| < n`,
and `2 * d * |S|² ≤ (n - 2 * d - |S|)²`, the decoding probability is at least
`1 / 2 + (1 / 4) * (1 - 2 η)^|rowSum S G| * (1 - 2 η)^|S| * (1 - (2 d + |S|) / n)^|S|`. -/
theorem weakxor_robustness_finite {n m d : ℕ} (hd : d ≤ n) {η : ℝ≥0} (hη : η ≤ 1)
    (hη_half : (η : ℝ) ≤ 1 / 2) (S : Finset (Fin n)) (G : Matrix (Fin n) (Fin m) (ZMod 2))
    (hsum_lt : 2 * d + S.card < n)
    (hquad : 2 * d * S.card ^ 2 ≤ (n - 2 * d - S.card) ^ 2) :
    (1 / 2 : ℝ) + (1 / 4 : ℝ) * (1 - 2 * (η : ℝ)) ^ (zmod2Support (rowSum S G)).card *
        (1 - 2 * (η : ℝ)) ^ S.card * (1 - (2 * (d : ℝ) + (S.card : ℝ)) / (n : ℝ)) ^ S.card ≤
      ((((bernoulliZMod2Pi m η hη).bind fun u =>
        (bernoulliZMod2Pi n η hη).map fun e => zmod2VecToBool (G *ᵥ u + e)).bind fun x =>
          (hypergeometricChannel n d hd x).bind fun y =>
            PMF.pure (!subsetParity S y)) true).toReal := by
  rw [weakxor_decode_prob_eq hd η hη S G]
  have hbias := hypergeometric_parity_bias_ge_alternating hsum_lt hquad
  have h1 : 0 ≤ (1 - 2 * (η : ℝ)) ^ (zmod2Support (rowSum S G)).card :=
    pow_nonneg (by linarith) _
  have h2 : 0 ≤ (1 - 2 * (η : ℝ)) ^ S.card := pow_nonneg (by linarith) _
  have hmul : (1 - 2 * (η : ℝ)) ^ (zmod2Support (rowSum S G)).card * (1 - 2 * (η : ℝ)) ^ S.card *
        ((1 / 2 : ℝ) * (1 - (2 * (d : ℝ) + (S.card : ℝ)) / (n : ℝ)) ^ S.card) ≤
      (1 - 2 * (η : ℝ)) ^ (zmod2Support (rowSum S G)).card * (1 - 2 * (η : ℝ)) ^ S.card *
        hypergeometricParityBias n d S.card :=
    mul_le_mul_of_nonneg_left hbias (mul_nonneg h1 h2)
  linarith

private theorem one_sub_two_mul_ge_exp_neg_four {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    Real.exp (-4 * x) ≤ 1 - 2 * x := by
  have ht0 : 0 ≤ 4 * x := by linarith
  have ht1 : 4 * x ≤ 1 := by linarith
  have hexp_conv : Real.exp (-4 * x) ≤ 1 - (1 - Real.exp (-1)) * (4 * x) := by
    have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (show 0 ≤ 1 - 4 * x by linarith) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hcv
    rw [show -(4 * x) = -4 * x by ring] at hcv
    linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  nlinarith

/-- Every key pair `(S, G)` in the support of `(weakXORScheme ...).keyGen n` has `S.card = t n`. -/
private theorem weakXORScheme_keyGen_card {m t : ℕ → ℕ}
    (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    {ε η : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1) (hη : ∀ n, η n ≤ 1) (n : ℕ)
    {kp : (weakXORScheme m t ht0 htn ε η hε hη).SK n × (weakXORScheme m t ht0 htn ε η hε hη).PK n}
    (hkp : kp ∈ ((weakXORScheme m t ht0 htn ε η hε hη).keyGen n).support) :
    kp.1.card = t n := by
  simp only [weakXORScheme] at hkp
  rcases (PMF.mem_support_map_iff Prod.swap _ kp).mp hkp with ⟨⟨G, S⟩, hGS, hswap⟩
  have hS : S = kp.1 := by simpa using congrArg Prod.fst hswap
  rw [plantedXORDistWithSecret_eq_cond] at hGS
  rcases (PMF.mem_support_bind_iff _ _ _).mp hGS with ⟨S', hS', hGS'⟩
  have hS'card : S'.card = t n := by
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFinset_apply] at hS'
    by_contra hnot
    have hnm : S' ∉ (Finset.univ : Finset (Fin n)).powersetCard (t n) := fun hm =>
      hnot (Finset.mem_powersetCard.mp hm).2
    exact hS' (by simp [hnm])
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (hS'card ▸ ht0 n)
  simp only [hS'ne, ↓reduceDIte] at hGS'
  rcases (PMF.mem_support_bind_iff _ _ _).mp hGS' with ⟨v, _, hv⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hv with ⟨_, _, heq⟩
  have hSS' : S' = S := congrArg Prod.snd heq
  rw [← hS, ← hSS', hS'card]

/-- **Lemma 5.4 (`lem: weakxor_robustness`, `weakxor.tex:97-115`)**:
for `t(n) ≤ C_t log n`, `η(n) = o(1)`, `ε(n) * η(n) * m(n) ≤ C_ε log (n + 2)` (covering all
`m = poly(n)` and `ε = O(log(m) / (η m))`, including `ε = 0`), and any constant `p ∈ [0, 1/2)`,
there exist a polynomial exponent `K` and a `1 - negl(n)` key subset `Good` on which `weakXORScheme`
decodes every `d`-hypergeometric channel (`d ≤ p n`) with probability at least `1 / 2 + 1 / n^K`. -/
theorem weakxor_robustness {m t : ℕ → ℕ}
    (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    {ε η : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1) (hη : ∀ n, η n ≤ 1)
    {p C_t C_ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (_hCt : 0 ≤ C_t) (hCε : 0 ≤ C_ε)
    (hη_o1 : Filter.Tendsto (fun n => (η n : ℝ)) Filter.atTop (nhds 0))
    (ht_log : ∀ᶠ n : ℕ in Filter.atTop, (t n : ℝ) ≤ C_t * Real.log (n : ℝ))
    (hε_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (ε n : ℝ) * (η n : ℝ) * (m n : ℝ) ≤ C_ε * Real.log ((n : ℝ) + 2)) :
    let base := weakXORScheme m t ht0 htn ε η hε hη
    ∃ (K : ℕ) (Good : ∀ n, Set (base.SK n × base.PK n)),
      Negligible (fun n =>
        Real.toNNReal ((base.keyGen n).toOuterMeasure (Good n)ᶜ).toReal) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ kp ∈ Good n, ∀ (d : ℕ) (hd : d ≤ n),
        (d : ℝ) ≤ p * (n : ℝ) →
        (1 / 2 : ℝ) + 1 / ((n : ℝ) ^ K) ≤
          (((base.encode n kp.2).bind fun a =>
            (hypergeometricChannel n d hd a).bind fun y => base.decode n kp.1 y) true).toReal := by
  intro base
  set K₁ : ℕ := Nat.ceil (4 * (2 * C_ε + 1)) + 1
  set γ : ℝ := (1 - 2 * p) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp only [γ]; linarith
  set A_p : ℝ := -Real.log γ
  have hAp_pos : 0 < A_p := by
    rw [show A_p = -Real.log γ from rfl, neg_pos]
    exact Real.log_neg hγ_pos hγ_lt1
  set K₂ : ℕ := Nat.ceil (C_t * (1 + A_p)) + 2
  set K : ℕ := K₁ + K₂ + 2
  let Good : ∀ n, Set (base.SK n × base.PK n) := fun n =>
    {kp | kp.1.card = t n ∧
      1 / ((n : ℝ) + 2) ^ K₁ ≤
        (1 - 2 * (η n : ℝ)) ^ (zmod2Support (rowSum kp.1 kp.2)).card}
  refine ⟨K, Good, ?_, ?_⟩
  · -- Prove `Pr[(S, G) ∉ Good n]` is `Negligible`.
    rw [negligible_iff_coe]
    intro deg
    have hη_small : ∀ᶠ n : ℕ in Filter.atTop, (η n : ℝ) ≤ min (1 / 4) (1 / (6 * ((deg : ℝ) + 1))) :=
      hη_o1.eventually (Iic_mem_nhds (by positivity))
    have hten : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ deg / ((n : ℝ) + 2) ^ (deg + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : (n : ℝ) ^ deg ≤ ((n : ℝ) + 2) ^ deg :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) deg
      calc (n : ℝ) ^ deg / ((n : ℝ) + 2) ^ (deg + 1)
          ≤ ((n : ℝ) + 2) ^ deg / ((n : ℝ) + 2) ^ (deg + 1) :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = ((n : ℝ) + 2)⁻¹ := by rw [pow_succ]; field_simp
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hten
    refine (hη_small.and hε_bound).mono fun n ⟨hηn, hεn⟩ => ?_
    have hη_le_quarter : (η n : ℝ) ≤ 1 / 4 := hηn.trans (min_le_left _ _)
    have hη_le_deg : (η n : ℝ) ≤ 1 / (6 * ((deg : ℝ) + 1)) := hηn.trans (min_le_right _ _)
    have hfail_le : ((base.keyGen n).toOuterMeasure (Good n)ᶜ).toReal ≤
        1 / ((n : ℝ) + 2) ^ (deg + 1) := by
      -- Map `(S, G)` to `v = rowSum S G ~ bernoulliZMod2Pi`, then to Bool `bernoulliPi`.
      have hcard_supp : ∀ kp ∈ (base.keyGen n).support, kp.1.card = t n := fun _ hkp =>
        weakXORScheme_keyGen_card ht0 htn hε hη n hkp
      by_cases hη0 : (η n : ℝ) = 0
      · have hzero : (base.keyGen n).toOuterMeasure (Good n)ᶜ = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff]
          refine Set.disjoint_left.mpr fun kp hkp hnot => hnot ?_
          refine ⟨hcard_supp kp hkp, ?_⟩
          rw [hη0]
          have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ K₁ := one_le_pow₀ (by linarith)
          simpa using div_le_one_of_le₀ h1 (by positivity)
        rw [hzero, ENNReal.toReal_zero]; positivity
      · have hη_pos : 0 < (η n : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hη0)
        set B : ℝ := (2 * C_ε + 1) * Real.log ((n : ℝ) + 2) / (η n : ℝ)
        have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
        have hB_pos : 0 < B := by positivity
        have hsub_bad : ((base.keyGen n).toOuterMeasure (Good n)ᶜ).toReal ≤
            ((bernoulliPi (fun _ : Fin (m n) => ε n) (fun _ => hε n)).toOuterMeasure
              {x | B ≤ (hammingWeight x : ℝ)}).toReal := by
          have hlaw_bool : (base.keyGen n).map (fun kp => zmod2VecToBool (rowSum kp.1 kp.2)) =
              bernoulliPi (fun _ : Fin (m n) => ε n) (fun _ => hε n) := by
            have h1 : (base.keyGen n).map (fun kp => zmod2VecToBool (rowSum kp.1 kp.2)) =
                ((plantedXORDistWithSecret n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).map
                  (fun p => rowSum p.2 p.1)).map zmod2VecToBool := by
              simp only [base, weakXORScheme, PMF.map_comp]; rfl
            rw [h1, plantedXORDistWithSecret_rowSum_law, bernoulliZMod2Pi_map_zmod2VecToBool]
          rw [← hlaw_bool]
          let μ_row : PMF (Fin (m n) → Bool) :=
            (base.keyGen n).map (fun kp => zmod2VecToBool (rowSum kp.1 kp.2))
          have htop : μ_row.toOuterMeasure {x | B ≤ (hammingWeight x : ℝ)} ≠ ⊤ := by
            refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
            calc μ_row.toOuterMeasure {x | B ≤ (hammingWeight x : ℝ)}
                ≤ μ_row.toOuterMeasure Set.univ := μ_row.toOuterMeasure.mono (Set.subset_univ _)
              _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
          refine ENNReal.toReal_mono htop ?_
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          have hmap_ind : ∀ (p : PMF (base.SK n × base.PK n))
              (f : base.SK n × base.PK n → Fin (m n) → Bool) (A : Set (Fin (m n) → Bool)),
              ∑' x, A.indicator (p.map f) x = ∑' kp, (f ⁻¹' A).indicator p kp := by
            classical
            intro p f A
            have h1 : ∀ x, A.indicator (p.map f) x = ∑' kp, if x ∈ A ∧
              x = f kp then p kp else 0 := by
              intro x
              by_cases hx : x ∈ A
              · rw [Set.indicator_of_mem hx, PMF.map_apply]
                refine tsum_congr fun kp => ?_
                by_cases hxf : x = f kp
                · subst hxf; simp [hx]
                · simp [hxf]
              · rw [Set.indicator_of_notMem hx]; simp [hx]
            simp_rw [h1]; rw [tsum_comm]
            refine tsum_congr fun kp => ?_
            rw [tsum_eq_single (f kp)]
            · by_cases h : f kp ∈ A
              · rw [Set.indicator_of_mem (show kp ∈ f ⁻¹' A from h)]; simp [h]
              · rw [Set.indicator_of_notMem (show kp ∉ f ⁻¹' A from h)]; simp [h]
            · intro x hx; simp [hx]
          rw [hmap_ind]
          refine tsum_le_tsum fun kp => ?_
          by_cases hkp : kp ∈ (base.keyGen n).support
          · by_cases hbad : kp ∈ (Good n)ᶜ
            · have hgt : B ≤ (hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) : ℝ) := by
                by_contra hlt; push Not at hlt
                apply hbad
                refine ⟨hcard_supp kp hkp, ?_⟩
                have hwt_eq : (zmod2Support (rowSum kp.1 kp.2)).card =
                    hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) := by
                  rw [zmod2Support_eq_filter, hammingWeight_eq_card_filter]; rfl
                rw [hwt_eq]
                have hexp1 : Real.exp (-4 * (η n : ℝ)) ≤ 1 - 2 * (η n : ℝ) :=
                  one_sub_two_mul_ge_exp_neg_four hη_pos.le hη_le_quarter
                have hexp2 : Real.exp (-4 * (η n : ℝ) *
                      (hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) : ℝ)) ≤
                    (1 - 2 * (η n : ℝ)) ^ hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) := by
                  calc Real.exp (-4 * (η n : ℝ) *
                          (hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) : ℝ))
                      = (Real.exp (-4 * (η n : ℝ))) ^
                          hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) := by
                        rw [← Real.exp_nat_mul]; congr 1; ring
                    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 _
                have hB_exp : 1 / ((n : ℝ) + 2) ^ K₁ ≤
                    Real.exp (-4 * (η n : ℝ) *
                      (hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) : ℝ)) := by
                  have hK₁_ge : 4 * (2 * C_ε + 1) ≤ (K₁ : ℝ) := by
                    have := Nat.le_ceil (4 * (2 * C_ε + 1))
                    have : (Nat.ceil (4 * (2 * C_ε + 1)) : ℝ) ≤ K₁ := by
                      exact_mod_cast Nat.le_succ _
                    linarith
                  have h4B : 4 * (η n : ℝ) * B = 4 * (2 * C_ε + 1) * Real.log ((n : ℝ) + 2) := by
                    dsimp only [B]; field_simp
                  have h1 : 1 / ((n : ℝ) + 2) ^ K₁ =
                      Real.exp (-(K₁ : ℝ) * Real.log ((n : ℝ) + 2)) := by
                    rw [one_div, neg_mul, Real.exp_neg, Real.exp_nat_mul,
                      Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
                  rw [h1]
                  refine Real.exp_le_exp.mpr ?_
                  have h2 : 4 * (η n : ℝ) *
                      (hammingWeight (zmod2VecToBool (rowSum kp.1 kp.2)) : ℝ) ≤
                      4 * (η n : ℝ) * B :=
                    mul_le_mul_of_nonneg_left hlt.le (by positivity)
                  have h3 : 4 * (2 * C_ε + 1) * Real.log ((n : ℝ) + 2) ≤
                      (K₁ : ℝ) * Real.log ((n : ℝ) + 2) :=
                    mul_le_mul_of_nonneg_right hK₁_ge hlog_pos.le
                  linarith
                exact hB_exp.trans hexp2
              rw [Set.indicator_of_mem hbad, Set.indicator_of_mem (show kp ∈ _ from hgt)]
            · rw [Set.indicator_of_notMem hbad]; exact bot_le
          · rw [PMF.mem_support_iff, not_not] at hkp
            simp [Set.indicator_apply, hkp]
        refine hsub_bad.trans ?_
        by_cases hμ0 : (m n : ℝ) * (ε n : ℝ) = 0
        · have hzero : (bernoulliPi (fun _ : Fin (m n) => ε n) (fun _ => hε n)).toOuterMeasure
              {x | B ≤ (hammingWeight x : ℝ)} = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff]
            refine Set.disjoint_left.mpr fun x hx hge => ?_
            have hwt0 : hammingWeight x = 0 := by
              rw [hammingWeight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _
              rcases mul_eq_zero.mp hμ0 with hm0 | hε0
              · have hm0' : m n = 0 := Nat.cast_eq_zero.mp hm0
                have := j.isLt; omega
              · rw [PMF.mem_support_iff, bernoulliPi_apply] at hx
                intro hxj
                apply hx
                refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                rw [hxj, bernoulliPMF_true]
                have : ε n = 0 := NNReal.coe_eq_zero.mp hε0
                simp [this]
            simp only [Set.mem_ofPred_eq, hwt0, Nat.cast_zero] at hge
            linarith
          rw [hzero, ENNReal.toReal_zero]; positivity
        · have hμ_pos : 0 < (m n : ℝ) * (ε n : ℝ) :=
            lt_of_le_of_ne (by positivity) (Ne.symm hμ0)
          have hm_ne : (m n : ℝ) ≠ 0 := left_ne_zero_of_mul hμ0
          have hε_ne : (ε n : ℝ) ≠ 0 := right_ne_zero_of_mul hμ0
          have hμ_le : (m n : ℝ) * (ε n : ℝ) ≤ B / 2 := by
            have h1 : (m n : ℝ) * (ε n : ℝ) * (η n : ℝ) ≤ C_ε * Real.log ((n : ℝ) + 2) := by
              linarith
            have h2 : (m n : ℝ) * (ε n : ℝ) ≤ C_ε * Real.log ((n : ℝ) + 2) / (η n : ℝ) :=
              (le_div_iff₀ hη_pos).mpr h1
            have h3 : C_ε * Real.log ((n : ℝ) + 2) / (η n : ℝ) ≤ B / 2 := by
              dsimp only [B]
              have h4 : 2 * C_ε ≤ 2 * C_ε + 1 := by linarith
              have : C_ε * Real.log ((n : ℝ) + 2) / (η n : ℝ) =
                  (2 * C_ε) * Real.log ((n : ℝ) + 2) / (η n : ℝ) / 2 := by ring
              rw [this]
              exact div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h4 hlog_pos.le) hη_pos.le) (by norm_num)
            exact h2.trans h3
          set δ_c : ℝ := B / ((m n : ℝ) * (ε n : ℝ)) - 1
          have hδ_ge1 : 1 ≤ δ_c := by
            have : 2 ≤ B / ((m n : ℝ) * (ε n : ℝ)) :=
              (le_div_iff₀ hμ_pos).mpr (by linarith)
            linarith
          have h1d : (1 + δ_c) * ((m n : ℝ) * (ε n : ℝ)) = B := by
            dsimp only [δ_c]; field_simp; ring
          have hch := chernoff_upper (n := m n) (ε n) (hε n) (by linarith : 0 ≤ δ_c)
          rw [h1d] at hch
          refine hch.trans ?_
          have hpow_eq : 1 / ((n : ℝ) + 2) ^ (deg + 1) =
              Real.exp (-((deg : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
            rw [one_div, neg_mul, Real.exp_neg, ← Nat.cast_add_one, Real.exp_nat_mul,
              Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          rw [hpow_eq]
          refine Real.exp_le_exp.mpr ?_
          have hquad_ge : B / 6 ≤ δ_c ^ 2 * ((m n : ℝ) * (ε n : ℝ)) / (2 + δ_c) := by
            have h2d_pos : 0 < 2 + δ_c := by linarith
            have hδμ : B / 2 ≤ δ_c * ((m n : ℝ) * (ε n : ℝ)) := by
              have : δ_c * ((m n : ℝ) * (ε n : ℝ)) = B - (m n : ℝ) * (ε n : ℝ) := by
                dsimp only [δ_c]; field_simp
              linarith
            have hfrac : 1 / 3 ≤ δ_c / (2 + δ_c) := by
              rw [div_le_div_iff₀ (by norm_num) h2d_pos]; linarith
            calc B / 6 = (1 / 3) * (B / 2) := by ring
              _ ≤ (δ_c / (2 + δ_c)) * (δ_c * ((m n : ℝ) * (ε n : ℝ))) :=
                  mul_le_mul hfrac hδμ (by positivity) (by positivity)
              _ = δ_c ^ 2 * ((m n : ℝ) * (ε n : ℝ)) / (2 + δ_c) := by ring
          have hB6 : ((deg : ℝ) + 1) * Real.log ((n : ℝ) + 2) ≤ B / 6 := by
            have hinv : 6 * ((deg : ℝ) + 1) ≤ 1 / (η n : ℝ) := by
              rw [le_div_iff₀ hη_pos]
              have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * ((deg : ℝ) + 1))).mp hη_le_deg
              linarith
            have h2c : (1 : ℝ) ≤ 2 * C_ε + 1 := by linarith
            have hB_ge : (1 / (η n : ℝ)) * Real.log ((n : ℝ) + 2) ≤ B := by
              dsimp only [B]
              calc (1 / (η n : ℝ)) * Real.log ((n : ℝ) + 2)
                  = 1 * Real.log ((n : ℝ) + 2) / (η n : ℝ) := by ring
                _ ≤ (2 * C_ε + 1) * Real.log ((n : ℝ) + 2) / (η n : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h2c hlog_pos.le) hη_pos.le
            have hmul := mul_le_mul_of_nonneg_right hinv hlog_pos.le
            linarith
          linarith
    dsimp only
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    calc (n : ℝ) ^ deg * ((base.keyGen n).toOuterMeasure (Good n)ᶜ).toReal
        ≤ (n : ℝ) ^ deg * (1 / ((n : ℝ) + 2) ^ (deg + 1)) :=
          mul_le_mul_of_nonneg_left hfail_le (by positivity)
      _ = (n : ℝ) ^ deg / ((n : ℝ) + 2) ^ (deg + 1) := by ring
  · -- Prove eventual `1 / 2 + 1 / n^K` robustness on `Good n`.
    have hη_quarter : ∀ᶠ n : ℕ in Filter.atTop, (η n : ℝ) ≤ 1 / 4 :=
      hη_o1.eventually (Iic_mem_nhds (by norm_num))
    have hlog_div : Filter.Tendsto (fun n : ℕ => C_t * Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Filter.Tendsto (fun x : ℝ => C_t * (Real.log x / x)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := C_t)).mul h0
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, mul_div_assoc] using h2
    have hlog2_div : Filter.Tendsto (fun n : ℕ => (C_t * Real.log (n : ℝ)) ^ 2 / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have h1 : Filter.Tendsto (fun x : ℝ => C_t ^ 2 * (Real.log x ^ 2 / x))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := C_t ^ 2)).mul h0
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      have heq : (fun n : ℕ => C_t ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ))) =
          fun n : ℕ => (C_t * Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by funext n; ring
      rwa [Function.comp_def, heq] at h2
    have hsmall1 : ∀ᶠ n : ℕ in Filter.atTop, C_t * Real.log (n : ℝ) / (n : ℝ) < γ :=
      hlog_div.eventually (gt_mem_nhds hγ_pos)
    have hsmall2 : ∀ᶠ n : ℕ in Filter.atTop, (C_t * Real.log (n : ℝ)) ^ 2 / (n : ℝ) < γ ^ 2 :=
      hlog2_div.eventually (gt_mem_nhds (sq_pos_of_pos hγ_pos))
    have hbig : ∀ᶠ n : ℕ in Filter.atTop, max 4 (2 ^ K₁) ≤ n :=
      Filter.eventually_ge_atTop (max 4 (2 ^ K₁))
    refine ((((hη_quarter.and ht_log).and (hsmall1.and hsmall2)).and hbig)).mono
      fun n ⟨⟨⟨hηq, htlog⟩, ⟨hs1, hs2⟩⟩, hnbig⟩ => ?_
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hnbig
    have hn2K : 2 ^ K₁ ≤ n := le_trans (le_max_right _ _) hnbig
    intro kp hkp d hd hdp
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have ht_lt_γn : (t n : ℝ) < γ * (n : ℝ) := by
      have h1 : C_t * Real.log (n : ℝ) < γ * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hs1
      exact htlog.trans_lt h1
    have hsum_lt_r : 2 * (d : ℝ) + (t n : ℝ) < (n : ℝ) := by
      have : 2 * (d : ℝ) ≤ 2 * p * (n : ℝ) := by linarith
      dsimp only [γ] at ht_lt_γn; linarith
    have hsum_lt : 2 * d + kp.1.card < n := by
      rw [hkp.1]; exact_mod_cast hsum_lt_r
    have hrem_ge : γ * (n : ℝ) ≤ (n : ℝ) - 2 * (d : ℝ) - (t n : ℝ) := by
      have : 2 * (d : ℝ) ≤ 2 * p * (n : ℝ) := by linarith
      dsimp only [γ] at ht_lt_γn ⊢; linarith
    have hquad_r : 2 * (d : ℝ) * (t n : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (d : ℝ) - (t n : ℝ)) ^ 2 := by
      have h1 : (C_t * Real.log (n : ℝ)) ^ 2 < γ ^ 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hs2
      have h2 : (t n : ℝ) ^ 2 ≤ (C_t * Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) htlog 2
      have h3 : 2 * (d : ℝ) ≤ (n : ℝ) := by nlinarith
      have h4 : 2 * (d : ℝ) * (t n : ℝ) ^ 2 ≤ (n : ℝ) * (γ ^ 2 * (n : ℝ)) :=
        mul_le_mul h3 (h2.trans h1.le) (by positivity) hn_pos.le
      have h5 : (n : ℝ) * (γ ^ 2 * (n : ℝ)) = (γ * (n : ℝ)) ^ 2 := by ring
      have h6 : (γ * (n : ℝ)) ^ 2 ≤ ((n : ℝ) - 2 * (d : ℝ) - (t n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrem_ge 2
      linarith
    have hquad : 2 * d * kp.1.card ^ 2 ≤ (n - 2 * d - kp.1.card) ^ 2 := by
      have hcard : kp.1.card = t n := hkp.1
      rw [hcard]
      have hsub_cast : ((n - 2 * d - t n : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) - (t n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have : ((2 * d * t n ^ 2 : ℕ) : ℝ) ≤ (((n - 2 * d - t n) ^ 2 : ℕ) : ℝ) := by
        push_cast; rw [hsub_cast]; exact hquad_r
      exact_mod_cast this
    have hfin := weakxor_robustness_finite hd (hη n) (by linarith : (η n : ℝ) ≤ 1 / 2)
      kp.1 kp.2 hsum_lt hquad
    refine le_trans ?_ hfin
    refine add_le_add le_rfl ?_
    rw [hkp.1]
    have hbase_ge : γ ≤ 1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ) := by
      rw [show 1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ) =
        ((n : ℝ) - 2 * (d : ℝ) - (t n : ℝ)) / (n : ℝ) by field_simp; ring]
      exact (le_div_iff₀ hn_pos).mpr hrem_ge
    have hη_pow : Real.exp (-(t n : ℝ)) ≤ (1 - 2 * (η n : ℝ)) ^ t n := by
      have h1 : Real.exp (-1) ≤ 1 - 2 * (η n : ℝ) := by
        have := one_sub_two_mul_ge_exp_neg_four (NNReal.coe_nonneg _) hηq
        exact (Real.exp_le_exp.mpr (by linarith)).trans this
      calc Real.exp (-(t n : ℝ)) = (Real.exp (-1)) ^ t n := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    have hγ_pow : Real.exp (-A_p * (t n : ℝ)) ≤
        (1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ)) ^ t n := by
      calc Real.exp (-A_p * (t n : ℝ)) = (Real.exp (-A_p)) ^ t n := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ = γ ^ t n := by rw [show -A_p = Real.log γ by simp [A_p], Real.exp_log hγ_pos]
        _ ≤ _ := pow_le_pow_left₀ hγ_pos.le hbase_ge _
    have hprod_t : 1 / (n : ℝ) ^ K₂ ≤
        (1 / 4 : ℝ) * ((1 - 2 * (η n : ℝ)) ^ t n *
          (1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ)) ^ t n) := by
      have h1 : Real.exp (-(1 + A_p) * (t n : ℝ)) ≤
          (1 - 2 * (η n : ℝ)) ^ t n * (1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ)) ^ t n := by
        calc Real.exp (-(1 + A_p) * (t n : ℝ))
            = Real.exp (-(t n : ℝ)) * Real.exp (-A_p * (t n : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := mul_le_mul hη_pow hγ_pow (Real.exp_pos _).le (pow_nonneg (by linarith) _)
      have h2 : 1 / (n : ℝ) ^ (K₂ - 2) ≤ Real.exp (-(1 + A_p) * (t n : ℝ)) := by
        have hK₂_ge : C_t * (1 + A_p) ≤ ((K₂ - 2 : ℕ) : ℝ) := by
          have : K₂ - 2 = Nat.ceil (C_t * (1 + A_p)) := by omega
          rw [this]; exact Nat.le_ceil _
        have hinv_eq : 1 / (n : ℝ) ^ (K₂ - 2) =
            Real.exp (-(((K₂ - 2 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
          rw [one_div, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
        rw [hinv_eq]
        refine Real.exp_le_exp.mpr ?_
        have h3 : (1 + A_p) * (t n : ℝ) ≤ (1 + A_p) * (C_t * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left htlog (by linarith)
        have h4 : (1 + A_p) * (C_t * Real.log (n : ℝ)) ≤ ((K₂ - 2 : ℕ) : ℝ) * Real.log (n : ℝ) := by
          have : (1 + A_p) * (C_t * Real.log (n : ℝ)) = (C_t * (1 + A_p)) * Real.log (n : ℝ) := by
            ring
          rw [this]; exact mul_le_mul_of_nonneg_right hK₂_ge hlog_nn
        linarith
      have h4le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        nlinarith
      calc 1 / (n : ℝ) ^ K₂
          = (1 / (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ (K₂ - 2)) := by
            have hK₂eq : K₂ = 2 + (K₂ - 2) := by omega
            conv_lhs => rw [hK₂eq, pow_add, ← one_div_mul_one_div]
        _ ≤ (1 / 4 : ℝ) * Real.exp (-(1 + A_p) * (t n : ℝ)) :=
            mul_le_mul (one_div_le_one_div_of_le (by norm_num) h4le) h2 (by positivity)
              (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hK₁_bound : 1 / (n : ℝ) ^ (K₁ + 2) ≤ 1 / ((n : ℝ) + 2) ^ K₁ := by
      have hle_n : ((n : ℝ) + 2) ^ K₁ ≤ (n : ℝ) ^ (K₁ + 2) := by
        have h1 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
          have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
          linarith
        have h2 : ((n : ℝ) + 2) ^ K₁ ≤ (2 * (n : ℝ)) ^ K₁ :=
          pow_le_pow_left₀ (by positivity) h1 K₁
        have h3 : (2 : ℝ) ^ K₁ ≤ (n : ℝ) := by exact_mod_cast hn2K
        have h4 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith
        calc ((n : ℝ) + 2) ^ K₁ ≤ (2 * (n : ℝ)) ^ K₁ := h2
          _ = (2 : ℝ) ^ K₁ * (n : ℝ) ^ K₁ := mul_pow 2 (n : ℝ) K₁
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ K₁ :=
              mul_le_mul_of_nonneg_right (h3.trans h4) (by positivity)
          _ = (n : ℝ) ^ (K₁ + 2) := by rw [mul_comm, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) hle_n
    have hK_eq : 1 / (n : ℝ) ^ K = (1 / (n : ℝ) ^ (K₁ + 2)) * (1 / (n : ℝ) ^ K₂) := by
      have : K = (K₁ + 2) + K₂ := by omega
      rw [this, pow_add, ← one_div_mul_one_div]
    rw [hK_eq]
    have hgood_v : 1 / (n : ℝ) ^ (K₁ + 2) ≤
        (1 - 2 * (η n : ℝ)) ^ (zmod2Support (rowSum kp.1 kp.2)).card :=
      hK₁_bound.trans hkp.2
    calc (1 / (n : ℝ) ^ (K₁ + 2)) * (1 / (n : ℝ) ^ K₂)
        ≤ (1 - 2 * (η n : ℝ)) ^ (zmod2Support (rowSum kp.1 kp.2)).card *
            ((1 / 4 : ℝ) * ((1 - 2 * (η n : ℝ)) ^ t n *
              (1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ)) ^ t n)) :=
          mul_le_mul hgood_v hprod_t (by positivity) (pow_nonneg (by linarith) _)
      _ = (1 / 4 : ℝ) * (1 - 2 * (η n : ℝ)) ^ (zmod2Support (rowSum kp.1 kp.2)).card *
            (1 - 2 * (η n : ℝ)) ^ t n * (1 - (2 * (d : ℝ) + (t n : ℝ)) / (n : ℝ)) ^ t n := by
          ring

/-! ### Lemma 5.5 (`lem: weakxor_pseudosoundness`, `weakxor.tex:118-125`) -/

/-- **Lemma 5.5 (`lem: weakxor_pseudosoundness`, `weakxor.tex:118-125`)**: for every nonempty key
`S : Finset (Fin n)`, a uniformly random word `x ← {0, 1}^n` decodes to `1` (and to `⊥`) with
probability exactly `1 / 2`. -/
theorem weakxor_pseudosoundness {m t : ℕ → ℕ} (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    {ε η : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1) (hη : ∀ n, η n ≤ 1) (n : ℕ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind
      ((weakXORScheme m t ht0 htn ε η hε hη).decode n S)) true).toReal = 1 / 2 := by
  have h1 : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind
        ((weakXORScheme m t ht0 htn ε η hε hη).decode n S)) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (subsetParity S)).map (! ·) := by
    simp only [weakXORScheme, PMF.map_comp]; rfl
  rw [h1]
  have hnot_true : ∀ P : PMF Bool, ((P.map (! ·)) true).toReal = (P false).toReal := fun P => by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  rw [hnot_true]
  exact uniform_subsetParity_eq_half_aux S hS

/-! ### Lemma 5.6 (`lem: weakxor_pseudorandomness`, `weakxor.tex:128-135`) -/

/-- Randomized single-sample hybrid reducer from `q`-sample shared-matrix LPN to single-sample LPN:
samples `j ← Fin q` uniformly and embeds the challenge `(G, b)` into slot `j` via
`multiLPNHybridReducer` (outputting `false` when `q = 0`). -/
noncomputable def multiLPNRandReducer {n m q : ℕ} (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2))
    (A : Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2) → PMF Bool) :
    Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2) → PMF Bool :=
  fun x =>
    if hq : 0 < q then
      let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (Fin q)).bind fun j =>
        multiLPNHybridReducer secretLaw errLaw j A x
    else PMF.pure false

/-- **Exact randomized-hybrid identity for multi-sample LPN**: for any `q`,
`adv(multiLPNSample, multiLPNUniform; A) =
  q * adv(singleLPNSample, singleLPNUniform; multiLPNRandReducer A)`. -/
theorem multiLPN_randReducer_advantage_eq {n m q : ℕ} (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2))
    (A : Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2) → PMF Bool) :
    (Game.advantage ((multiLPNSample n m q secretLaw errLaw).bind A)
      ((multiLPNUniform n m q).bind A) : ℝ) =
      (q : ℝ) * (Game.advantage
        ((singleLPNSample n m secretLaw errLaw).bind (multiLPNRandReducer secretLaw errLaw A))
        ((singleLPNUniform n m).bind (multiLPNRandReducer secretLaw errLaw A)) : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have heq : multiLPNSample n m 0 secretLaw errLaw = multiLPNUniform n m 0 := by
      ext ⟨G, ys⟩
      simp [multiLPNSample_eq_bind, multiLPNUniform_eq_bind, PMF.bind_apply, PMF.map_apply,
        Cslib.Probability.PMF.pi_apply]
    rw [heq, Game.advantage_self]; simp
  · let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hH0 : multiLPNHybrid n m q secretLaw errLaw 0 = multiLPNSample n m q secretLaw errLaw := by
      simp [multiLPNHybrid_eq_bind, multiLPNSample_eq_bind]
    have hHq : multiLPNHybrid n m q secretLaw errLaw q = multiLPNUniform n m q := by
      simp [multiLPNHybrid_eq_bind, multiLPNUniform_eq_bind, Fin.is_lt]
    have hstep_L : ∀ j : Fin q,
        (singleLPNSample n m secretLaw errLaw).bind (multiLPNHybridReducer secretLaw errLaw j A) =
          (multiLPNHybrid n m q secretLaw errLaw j.val).bind A := by
      intro j
      rw [singleLPNSample_eq_bind, multiLPNHybrid_eq_bind]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, multiLPNHybridReducer_eq_bind]
      congr 1; funext G
      let D : Fin q → PMF (Fin n → ZMod 2) := fun i =>
        if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
        else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e
      let P : PMF (Fin n → ZMod 2) := secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e
      have hrep : (P.bind fun b => Cslib.Probability.PMF.pi fun i : Fin q =>
            if i = j then PMF.pure b else D i) =
          Cslib.Probability.PMF.pi fun i : Fin q => if i = j then P else D i := by
        classical
        ext v
        rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply]
        have ht : ∀ b : Fin n → ZMod 2,
            P b * (Cslib.Probability.PMF.pi fun i : Fin q => if i = j then PMF.pure b else D i) v =
              if b = v j then P (v j) * ∏ i ∈ Finset.univ.erase j, D i (v i) else 0 := by
          intro b
          rw [Cslib.Probability.PMF.pi_apply,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, PMF.pure_apply]
          by_cases hb : b = v j
          · subst hb
            simp only [↓reduceIte, one_mul]
            congr 1
            exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          · simp [hb, Ne.symm hb]
        simp_rw [ht, tsum_ite_eq]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      have hinner : (secretLaw.bind fun s => errLaw.bind fun e =>
          (Cslib.Probability.PMF.pi fun i : Fin q =>
            if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
            else if i = j then PMF.pure (G *ᵥ s + e)
            else secretLaw.bind fun s' => errLaw.map fun e' => G *ᵥ s' + e').bind fun ys =>
              A (G, ys)) =
          (P.bind fun b => Cslib.Probability.PMF.pi fun i : Fin q =>
            if i = j then PMF.pure b else D i).bind fun ys => A (G, ys) := by
        simp only [P, D, PMF.bind_bind]
        congr 1; funext s; rw [PMF.bind_map]
        congr 1; funext e; congr 1
        refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hinner, hrep]
      congr 1
      refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
      by_cases hij : i = j
      · subst hij; simp [P]
      · simp [D, hij]
    have hstep_R : ∀ j : Fin q,
        (singleLPNUniform n m).bind (multiLPNHybridReducer secretLaw errLaw j A) =
          (multiLPNHybrid n m q secretLaw errLaw (j.val + 1)).bind A := by
      intro j
      rw [singleLPNUniform_eq_bind, multiLPNHybrid_eq_bind]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, multiLPNHybridReducer_eq_bind]
      congr 1; funext G
      let D : Fin q → PMF (Fin n → ZMod 2) := fun i =>
        if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
        else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e
      let U : PMF (Fin n → ZMod 2) := Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
      have hrep : (U.bind fun b => Cslib.Probability.PMF.pi fun i : Fin q =>
            if i = j then PMF.pure b else D i) =
          Cslib.Probability.PMF.pi fun i : Fin q => if i = j then U else D i := by
        classical
        ext v
        rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply]
        have ht : ∀ b : Fin n → ZMod 2,
            U b * (Cslib.Probability.PMF.pi fun i : Fin q => if i = j then PMF.pure b else D i) v =
              if b = v j then U (v j) * ∏ i ∈ Finset.univ.erase j, D i (v i) else 0 := by
          intro b
          rw [Cslib.Probability.PMF.pi_apply,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, PMF.pure_apply]
          by_cases hb : b = v j
          · subst hb
            simp only [↓reduceIte, one_mul]
            congr 1
            exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          · simp [hb, Ne.symm hb]
        simp_rw [ht, tsum_ite_eq]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      have hinner : (U.bind fun b =>
          (Cslib.Probability.PMF.pi fun i : Fin q =>
            if i.val < j.val then U
            else if i = j then PMF.pure b
            else secretLaw.bind fun s' => errLaw.map fun e' => G *ᵥ s' + e').bind fun ys =>
              A (G, ys)) =
          (U.bind fun b => Cslib.Probability.PMF.pi fun i : Fin q =>
            if i = j then PMF.pure b else D i).bind fun ys => A (G, ys) := by
        simp only [U, D, PMF.bind_bind]
        congr 1; funext b; congr 1
        refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hinner, hrep]
      congr 1
      refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
      by_cases hij : i = j
      · subst hij; simp [U]
      · have hiff : i.val < j.val + 1 ↔ i.val < j.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
        simp [D, hij, hiff]
    have hrand_prob : ∀ P : PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)),
        ((P.bind (multiLPNRandReducer secretLaw errLaw A)) true).toReal =
          (∑ j : Fin q, ((P.bind (multiLPNHybridReducer secretLaw errLaw j A)) true).toReal) /
            (q : ℝ) := fun P => by
      have hcomm : P.bind (multiLPNRandReducer secretLaw errLaw A) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin q)).bind fun j =>
            P.bind (multiLPNHybridReducer secretLaw errLaw j A) := by
        have hred : multiLPNRandReducer secretLaw errLaw A = fun x =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin q)).bind fun j =>
              multiLPNHybridReducer secretLaw errLaw j A x := funext fun x => by
          simp only [multiLPNRandReducer, hq, ↓reduceDIte]
        rw [hred]
        exact PMF.bind_comm _ _ _
      rw [hcomm, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
    simp only [Game.coe_advantage, Game.coe_succProbability]
    rw [hrand_prob (singleLPNSample n m secretLaw errLaw), hrand_prob (singleLPNUniform n m)]
    simp_rw [hstep_L, hstep_R]
    set f : ℕ → ℝ := fun k => (((multiLPNHybrid n m q secretLaw errLaw k).bind A) true).toReal
    have htele : ∑ j : Fin q, (f j.val - f (j.val + 1)) = f 0 - f q := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k + 1)) q, Finset.sum_range_sub']
    have hdiff : (∑ j : Fin q, f j.val) / (q : ℝ) - (∑ j : Fin q, f (j.val + 1)) / (q : ℝ) =
        (f 0 - f q) / (q : ℝ) := by
      rw [← sub_div, ← Finset.sum_sub_distrib, htele]
    rw [hdiff, abs_div, abs_of_pos hq_pos, mul_div_cancel₀ _ hq_pos.ne']
    simp [f, hH0, hHq]

/-- Post-processing kernel converting `G` into `(G, q` independent `weakXORScheme` encodings `)`
(`weakxor.tex:133`). -/
noncomputable def weakXORToSamples (m : ℕ → ℕ) (η : ℕ → ℝ≥0) (hη : ∀ n, η n ≤ 1) (q : ℕ → ℕ)
    (n : ℕ) (G : Matrix (Fin n) (Fin (m n)) (ZMod 2)) :
    PMF (Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin (q n) → Fin n → Bool)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
    (bernoulliZMod2Pi (m n) (η n) (hη n)).bind fun u =>
      (bernoulliZMod2Pi n (η n) (hη n)).map fun e =>
        zmod2VecToBool (G *ᵥ u + e)).map fun xs => (G, xs)

/-- Post-processing kernel pairing `G` with `q` independent uniform `n`-bit strings. -/
noncomputable def weakXORToUniform (m : ℕ → ℕ) (q : ℕ → ℕ) (n : ℕ)
    (G : Matrix (Fin n) (Fin (m n)) (ZMod 2)) :
    PMF (Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin (q n) → Fin n → Bool)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
    Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun xs => (G, xs)

/-- **Lemma 5.6 (`lem: weakxor_pseudorandomness`, `weakxor.tex:128-135`)**:
for any polynomially bounded `q`, if `XOR_{m, t, ε}` holds and sparse-secret `LPN[η]` holds (with
secret `u ← Ber(m, η)` and error `e ← Ber(n, η)`), then `q` samples from `weakXORScheme` are
`Negligible`-indistinguishable from `q` uniform strings. -/
theorem weakxor_pseudorandomness {m t q : ℕ → ℕ} (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    {ε η : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1) (hη : ∀ n, η n ≤ 1)
    (hq_poly : Cslib.PolynomiallyBounded q)
    {AdmMat : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) → PMF Bool) → Prop}
    {AdmLPN : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin n → ZMod 2) → PMF Bool) → Prop}
    {AdmQ : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin (q n) → Fin n → Bool) →
      PMF Bool) → Prop}
    (hXOR : WeakPlantedXORAssumption m t ht0 htn ε hε AdmMat)
    (hLPN : EnsembleIndistinguishable
      (fun n => singleLPNSample n (m n) (bernoulliZMod2Pi (m n) (η n) (hη n))
        (bernoulliZMod2Pi n (η n) (hη n)))
      (fun n => singleLPNUniform n (m n)) AdmLPN Negligible)
    (hcl_samples : ∀ A, AdmQ A →
      AdmMat (fun n G => (weakXORToSamples m η hη q n G).bind (A n)))
    (hcl_unif : ∀ A, AdmQ A →
      AdmMat (fun n G => (weakXORToUniform m q n G).bind (A n)))
    (hcl_lpn : ∀ A, AdmQ A →
      AdmLPN (fun n => multiLPNRandReducer (bernoulliZMod2Pi (m n) (η n) (hη n))
        (bernoulliZMod2Pi n (η n) (hη n))
        (fun ⟨G, ys⟩ => A n (G, fun j => zmod2VecToBool (ys j))))) :
    let base := weakXORScheme m t ht0 htn ε η hε hη
    EnsembleIndistinguishable (base.multiSampleReal q) (base.multiSampleUniform q)
      AdmQ Negligible := by
  intro base
  have hreal_eq : base.multiSampleReal q =
      fun n => (plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).bind
        (weakXORToSamples m η hη q n) := by
    funext n
    simp only [ZeroBitPublicKeyPRC.multiSampleReal_eq_bind, base, weakXORScheme,
      plantedXORDist_eq_map, weakXORToSamples, PMF.bind_map, Function.comp_def, Prod.snd_swap]
  have hunif_eq : base.multiSampleUniform q =
      fun n => (plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).bind
        (weakXORToUniform m q n) := by
    funext n
    simp only [ZeroBitPublicKeyPRC.multiSampleUniform_eq_bind, base, weakXORScheme,
      plantedXORDist_eq_map, weakXORToUniform, PMF.bind_map, Function.comp_def, Prod.snd_swap]
  have hhop1 : EnsembleIndistinguishable
      (fun n => (plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).bind
        (weakXORToSamples m η hη q n))
      (fun n => (uniformMatrixDist n (m n)).bind (weakXORToSamples m η hη q n))
      AdmQ Negligible :=
    hXOR.symm.postprocess (weakXORToSamples m η hη q) hcl_samples
  have hhop3 : EnsembleIndistinguishable
      (fun n => (uniformMatrixDist n (m n)).bind (weakXORToUniform m q n))
      (fun n => (plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).bind
        (weakXORToUniform m q n))
      AdmQ Negligible :=
    hXOR.postprocess (weakXORToUniform m q) hcl_unif
  have hhop2 : EnsembleIndistinguishable
      (fun n => (uniformMatrixDist n (m n)).bind (weakXORToSamples m η hη q n))
      (fun n => (uniformMatrixDist n (m n)).bind (weakXORToUniform m q n))
      AdmQ Negligible := by
    intro A hA
    let Az : ∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin (q n) → Fin n → ZMod 2) → PMF Bool :=
      fun n ⟨G, ys⟩ => A n (G, fun j => zmod2VecToBool (ys j))
    have hmap_samples : ∀ n,
        ((uniformMatrixDist n (m n)).bind (weakXORToSamples m η hη q n)).bind (A n) =
          (multiLPNSample n (m n) (q n) (bernoulliZMod2Pi (m n) (η n) (hη n))
            (bernoulliZMod2Pi n (η n) (hη n))).bind (Az n) := by
      intro n
      rw [uniformMatrixDist_eq_uniform, multiLPNSample_eq_bind]
      unfold weakXORToSamples
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      congr 1; funext G
      have hpi_map : (Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
            (bernoulliZMod2Pi (m n) (η n) (hη n)).bind fun u =>
              (bernoulliZMod2Pi n (η n) (hη n)).map fun e => zmod2VecToBool (G *ᵥ u + e)) =
          (Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
            (bernoulliZMod2Pi (m n) (η n) (hη n)).bind fun u =>
              (bernoulliZMod2Pi n (η n) (hη n)).map fun e => G *ᵥ u + e).map
            (fun ys j => zmod2VecToBool (ys j)) := by
        let φ : (Fin (q n) → Fin n → ZMod 2) ≃ (Fin (q n) → Fin n → Bool) :=
          Equiv.piCongrRight fun _ => zmod2VecEquiv n
        ext xs
        rw [PMF.map_apply, tsum_eq_single (φ.symm xs)]
        · have heq : (fun j => zmod2VecToBool (φ.symm xs j)) = xs := by
            funext j; exact (zmod2VecEquiv n).right_inv (xs j)
          simp only [heq, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : ((bernoulliZMod2Pi (m n) (η n) (hη n)).bind fun u =>
                (bernoulliZMod2Pi n (η n) (hη n)).map fun e => zmod2VecToBool (G *ᵥ u + e)) =
              ((bernoulliZMod2Pi (m n) (η n) (hη n)).bind fun u =>
                (bernoulliZMod2Pi n (η n) (hη n)).map fun e => G *ᵥ u + e).map zmod2VecToBool := by
            rw [PMF.map_bind]; congr 1; funext u; rw [PMF.map_comp]; rfl
          rw [h1, PMF.map_apply, tsum_eq_single (φ.symm xs j)]
          · have hright : zmod2VecToBool (φ.symm xs j) = xs j := (zmod2VecEquiv n).right_inv (xs j)
            simp [hright]
          · intro y hy
            have hne : xs j ≠ zmod2VecToBool y := fun h => hy (by
              apply (zmod2VecEquiv n).injective
              exact h.symm.trans ((zmod2VecEquiv n).right_inv (xs j)).symm)
            simp [hne]
        · intro ys hys
          have hne : xs ≠ fun j => zmod2VecToBool (ys j) := fun h => hys (by
            apply φ.injective
            rw [φ.apply_symm_apply]
            exact h.symm)
          simp [hne]
      rw [hpi_map, PMF.bind_map]; rfl
    have hmap_unif : ∀ n,
        ((uniformMatrixDist n (m n)).bind (weakXORToUniform m q n)).bind (A n) =
          (multiLPNUniform n (m n) (q n)).bind (Az n) := by
      intro n
      rw [uniformMatrixDist_eq_uniform, multiLPNUniform_eq_bind]
      unfold weakXORToUniform
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      congr 1; funext G
      let φ : (Fin (q n) → Fin n → ZMod 2) ≃ (Fin (q n) → Fin n → Bool) :=
        Equiv.piCongrRight fun _ => zmod2VecEquiv n
      have hpi_unif : (Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
            Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) =
          (Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
            Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map φ := by
        rw [Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_uniformOfFintype]
        exact (Cslib.Probability.PMF.uniformOfFintype_map_equiv φ).symm
      rw [hpi_unif, PMF.bind_map]; rfl
    have hneg_single := hLPN _ (hcl_lpn A hA)
    have hneg_mul := hneg_single.polynomiallyBounded_mul hq_poly
    refine isErrorClass_negligible.mono hneg_mul fun n => ?_
    change (Game.advantage _ _ : ℝ) ≤ (q n : ℝ) * (Game.advantage _ _ : ℝ)
    rw [hmap_samples n, hmap_unif n,
      multiLPN_randReducer_advantage_eq (bernoulliZMod2Pi (m n) (η n) (hη n))
        (bernoulliZMod2Pi n (η n) (hη n)) (Az n)]
  rw [hreal_eq, hunif_eq]
  exact (hhop1.trans isErrorClass_negligible hhop2).trans isErrorClass_negligible hhop3

/-! ### Theorem 5.7 (`thm: weakxor_bigtm`, `weakxor.tex:143-146`) -/

/-- **Theorem 5.7 (`thm: weakxor_bigtm`, `weakxor.tex:143-146`)**:
for any constant `p ∈ [0, 1/2)`, `t(n) ≤ C_t log n`, `η(n) = o(1)`, and
`ε(n) * η(n) * m(n) ≤ C_ε log(n + 2)` (covering `m = poly(n)` and `ε = O(log(m)/(η m))`,
including `ε = 0`), under `XOR_{m, t, ε}` and sparse-secret `LPN[η]`, amplifying `weakXORScheme`
via Lemma 2.18 yields a `(1 - negl, 1 - negl, negl)`-public-key zero-bit PRC robust to EVERY
`p`-bounded channel. -/
theorem weakxor_main_theorem {m t : ℕ → ℕ}
    (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    {ε η : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1) (hη : ∀ n, η n ≤ 1)
    {p C_t C_ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (hCt : 0 ≤ C_t) (hCε : 0 ≤ C_ε)
    (hη_o1 : Filter.Tendsto (fun n => (η n : ℝ)) Filter.atTop (nhds 0))
    (ht_log : ∀ᶠ n : ℕ in Filter.atTop, (t n : ℝ) ≤ C_t * Real.log (n : ℝ))
    (hε_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (ε n : ℝ) * (η n : ℝ) * (m n : ℝ) ≤ C_ε * Real.log ((n : ℝ) + 2)) :
    ∃ (K : ℕ),
      let base := weakXORScheme m t ht0 htn ε η hε hη
      let rep : ℕ → ℕ := fun n => (n + 1) ^ (2 * K + 1)
      let τ : ℕ → ℝ := fun n => (rep n : ℝ) * (1 + 1 / ((n : ℝ) ^ K)) / 2
      let amp := amplifyPublicPRC base rep τ
      (∀ E : BinaryChannel, IsPBoundedChannel p E → amp.IsRobust E) ∧
      amp.IsSound ∧
      (∀ (q : ℕ → ℕ),
        Cslib.PolynomiallyBounded q →
        ∀ (AdmMat : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) → PMF Bool) → Prop)
        (AdmLPN : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin n → ZMod 2) → PMF Bool) → Prop)
        (AdmQ : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) × (Fin (q n * rep n) → Fin n → Bool) →
          PMF Bool) → Prop)
        (AdmAmp : (∀ n, amp.PK n × (Fin (q n) → Fin (amp.codeLen n) → Bool) → PMF Bool) → Prop),
        WeakPlantedXORAssumption m t ht0 htn ε hε AdmMat →
        EnsembleIndistinguishable
          (fun n => singleLPNSample n (m n) (bernoulliZMod2Pi (m n) (η n) (hη n))
            (bernoulliZMod2Pi n (η n) (hη n)))
          (fun n => singleLPNUniform n (m n)) AdmLPN Negligible →
        (∀ A, AdmQ A →
          AdmMat (fun n G => (weakXORToSamples m η hη (fun l => q l * rep l) n G).bind (A n))) →
        (∀ A, AdmQ A →
          AdmMat (fun n G => (weakXORToUniform m (fun l => q l * rep l) n G).bind (A n))) →
        (∀ A, AdmQ A →
          AdmLPN (fun n => multiLPNRandReducer (bernoulliZMod2Pi (m n) (η n) (hη n))
            (bernoulliZMod2Pi n (η n) (hη n))
            (fun ⟨G, ys⟩ => A n (G, fun j => zmod2VecToBool (ys j))))) →
        (∀ B, AdmAmp B →
          AdmQ (fun n x => (amplifyPostprocess base rep q n x).bind (B n))) →
        EnsembleIndistinguishable (amp.multiSampleReal q) (amp.multiSampleUniform q)
          AdmAmp Negligible) := by
  set p' : ℝ := (p + 1 / 2) / 2
  set δ_gap : ℝ := (1 / 2 - p) / 2
  have hp'0 : 0 ≤ p' := by dsimp only [p']; linarith
  have hp'1 : p' < 1 / 2 := by dsimp only [p']; linarith
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hp'_sub : p' - δ_gap = p := by dsimp only [p', δ_gap]; ring
  obtain ⟨K, Good0, hGood0_neg, hrob_ev⟩ :=
    weakxor_robustness ht0 htn hε hη hp'0 hp'1 hCt hCε hη_o1 ht_log hε_bound
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hrob_ev
  refine ⟨K, ?_⟩
  intro base rep τ amp
  let α : ℕ → ℝ := fun n => (1 / 2 : ℝ) + 1 / ((n : ℝ) ^ K)
  let δ : ℕ → ℝ := fun _ => (1 / 2 : ℝ)
  have hτ_eq : (fun n => (rep n : ℝ) * (α n + δ n) / 2) = τ := by
    funext n; simp only [τ, α, δ]; ring
  let Good : ∀ n, Set (base.SK n × base.PK n) :=
    fun n => if N₀ ≤ n then Good0 n ∩ (base.keyGen n).support else ∅
  have hGood_neg : Negligible fun n =>
      (Real.toNNReal ((base.keyGen n).toOuterMeasure (Good n)ᶜ).toReal : ℝ≥0) := by
    rw [negligible_iff_coe] at hGood0_neg
    rw [negligible_iff_coe]
    intro d
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hGood0_neg d)
    refine (Filter.eventually_ge_atTop N₀).mono fun n hn0 => ?_
    have hmeas_eq : (base.keyGen n).toOuterMeasure (Good n)ᶜ =
        ((weakXORScheme m t ht0 htn ε η hε hη).keyGen n).toOuterMeasure (Good0 n)ᶜ := by
      simp only [Good, hn0, ↓reduceIte, PMF.toOuterMeasure_apply]
      refine tsum_congr fun kp => ?_
      by_cases hsupp : kp ∈ (base.keyGen n).support
      · by_cases h0 : kp ∈ Good0 n
        · have h1 : kp ∉ (Good0 n ∩ (base.keyGen n).support)ᶜ := fun h => h ⟨h0, hsupp⟩
          have h2 : kp ∉ (Good0 n)ᶜ := fun h => h h0
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        · have h1 : kp ∈ (Good0 n ∩ (base.keyGen n).support)ᶜ := fun h => h0 h.1
          have h2 : kp ∈ (Good0 n)ᶜ := h0
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        have hsupp' : ((weakXORScheme m t ht0 htn ε η hε hη).keyGen n) kp = 0 := hsupp
        by_cases h1 : kp ∈ (Good0 n ∩ (base.keyGen n).support)ᶜ <;>
          by_cases h2 : kp ∈ (Good0 n)ᶜ <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h2, hsupp, hsupp']
    dsimp only
    rw [hmeas_eq]
  have hn_pos : ∀ n, 0 < base.codeLen n := fun n => lt_of_lt_of_le (ht0 n) (htn n)
  have hlen_neg : Negligible fun n =>
      Real.toNNReal (Real.exp (-2 * δ_gap ^ 2 * (base.codeLen n : ℝ))) := by
    have hne := negligible_exp_neg_of_linear (f := fun n => 2 * δ_gap ^ 2 * (n : ℝ))
      (c := 2 * δ_gap ^ 2) (by positivity) (Filter.Eventually.of_forall fun n => le_rfl)
    convert hne using 1
    funext n; congr 1; simp [base, weakXORScheme]
  have hamp := amplify_public base α δ p' δ_gap K hδ_pos hn_pos hlen_neg
    (Filter.Eventually.of_forall fun n => by simp [α, δ]) Good hGood_neg
    (fun n kp hkp d hd hdp => by
      by_cases hn0 : N₀ ≤ n
      · simp only [Good, hn0, ↓reduceIte] at hkp
        exact hN₀ n hn0 kp hkp.1 d hd hdp
      · simp only [Good, hn0, ↓reduceIte, Set.mem_empty_iff_false] at hkp)
    (fun n kp hkp => by
      by_cases hn0 : N₀ ≤ n
      · simp only [Good, hn0, ↓reduceIte] at hkp
        have hcard : kp.1.card = t n := weakXORScheme_keyGen_card ht0 htn hε hη n hkp.2
        have hSne : kp.1.Nonempty := Finset.card_pos.mp (hcard ▸ ht0 n)
        exact (weakxor_pseudosoundness ht0 htn hε hη n kp.1 hSne).le
      · simp only [Good, hn0, ↓reduceIte, Set.mem_empty_iff_false] at hkp)
  rcases hamp with ⟨hR, hS, hP⟩
  have hrep_def : (fun lam => (lam + 1) ^ (2 * K + 1)) = rep := rfl
  rw [hrep_def, hτ_eq] at hR hS hP
  refine ⟨fun E hE => hR E (by rwa [hp'_sub]), hS, ?_⟩
  intro q hq_poly AdmMat AdmLPN AdmQ AdmAmp hXOR hLPN hcl1 hcl2 hcl3 hclAmp
  have hrep_poly : Cslib.PolynomiallyBounded rep := by
    change Cslib.PolynomiallyBounded (fun n => (n + 1) ^ (2 * K + 1))
    fun_prop
  have hqt_poly : Cslib.PolynomiallyBounded (fun l => q l * rep l) := hq_poly.mul hrep_poly
  have hbase_pr := weakxor_pseudorandomness ht0 htn hε hη hqt_poly hXOR hLPN hcl1 hcl2 hcl3
  exact hP q AdmQ AdmAmp Negligible hbase_pr hclAmp

/-! ### Non-vacuity witness for Section 5 (`weakXORScheme` on a concrete `10 × 4` matrix) -/

/-- Explicit non-degenerate witness on `n = 10, m = 4, t = 2` with `η = 1 / 4` and `d = 1`:
concrete key `(S, G)` with `S = {0, 1}`, `rowSum S G` of weight `1`, exact `weakxor_decode_prob_eq`
value strictly greater than `1 / 2`, and `hypergeometric_parity_bias_ge_alternating` holding. -/
theorem weakxor_nonvacuous_witness :
    let S : Finset (Fin 10) := {0, 1}
    let G : Matrix (Fin 10) (Fin 4) (ZMod 2) := fun i j =>
      if i = 0 ∧ j = 0 then 1 else 0
    S.card = 2 ∧
    (zmod2Support (rowSum S G)).card = 1 ∧
    (1 / 2 : ℝ) < ((((bernoulliZMod2Pi 4 (1 / 4 : ℝ≥0)
        (by rw [← NNReal.coe_le_coe]; norm_num)).bind fun u =>
        (bernoulliZMod2Pi 10 (1 / 4 : ℝ≥0)
          (by rw [← NNReal.coe_le_coe]; norm_num)).map fun e =>
          zmod2VecToBool (G *ᵥ u + e)).bind fun x =>
            (hypergeometricChannel 10 1 (by omega) x).bind fun y =>
              PMF.pure (!subsetParity S y)) true).toReal := by
  intro S G
  have hScard : S.card = 2 := by decide
  have hsupp : (zmod2Support (rowSum S G)).card = 1 := by
    have heq : zmod2Support (rowSum S G) = {0} := by
      ext j
      fin_cases j <;> decide
    rw [heq]; simp
  refine ⟨hScard, hsupp, ?_⟩
  rw [weakxor_decode_prob_eq (by omega) (1 / 4 : ℝ≥0)
    (by rw [← NNReal.coe_le_coe]; norm_num) S G, hScard, hsupp]
  have hbias : (1 / 2 : ℝ) * (1 - (2 * (1 : ℝ) + (2 : ℝ)) / (10 : ℝ)) ^ 2 ≤
      hypergeometricParityBias 10 1 2 := by
    simpa using hypergeometric_parity_bias_ge_alternating (n := 10) (m := 1) (t := 2)
      (by decide) (by decide)
  have hpos : (0 : ℝ) < hypergeometricParityBias 10 1 2 := by norm_num at hbias; linarith
  norm_num
  linarith

end Papers.arxiv_2409_07580

