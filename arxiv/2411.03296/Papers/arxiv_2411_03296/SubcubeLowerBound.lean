module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.SubcubeTrees

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcube-Like Lower Bounds for `BiNC` under `AND_k` Oracles

This module proves `lem:subcube bound` and `thm:binc lb` for subcube, `0.8`-subcube-like, and
`p = 2^{-k}` `γ_k`-subcube-like protocols (`arXiv:2411.03296`, Sections 5.1, 5.2, and 5.4):

## Main definitions

* `Papers.arxiv_2411_03296.andKBit`, `Papers.arxiv_2411_03296.andKOracle`: blockwise `AND_k`
  reduction from uniform bits to `2^{-k}`-biased oracles (`main.tex:879`).
* `Papers.arxiv_2411_03296.dangerousCodewords`: codewords with at least `ζ * n` coordinates
  touched by fixed sets `(I, J)` (`main.tex:707`).
* `Papers.arxiv_2411_03296.gammaK`: sharp density threshold `γ_k = 1 - 1 / (2 * k * 2^k)`.

## Main results

* `Papers.arxiv_2411_03296.map_andKOracle_bipartite_uniform`: pushing the uniform distribution
  through `(andKOracle, andKOracle)` produces `pBiasedBipartiteOracle`.
* `Papers.arxiv_2411_03296.card_dangerousCodewords_le`: list-recovery bounds the number of
  dangerous codewords by `L`.
* `Papers.arxiv_2411_03296.subcubeLike_andK_binc_success_le`: unified `lem:subcube bound` and
  `thm:binc lb` for Kraft-valid `γ_k`-subcube-like protocols.
* `Papers.arxiv_2411_03296.dense_point_eight_counterexample_k6`: compiling Formalization Note
  witness for `main.tex:885-886`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 3. `AND_k` oracle reduction and unified subcube-like lower bound (`lem:subcube bound`) -/

section SubcubeLikeLowerBound

/-- Fold a `k`-bit block into a single `2^{-k}`-biased bit via logical `AND_k` (`main.tex:879`):
returns `true` (`1`) iff all `k` bits are `true`. -/
def andKBit {k : ℕ} (b : Fin k → Bool) : Bool :=
  decide (∀ j : Fin k, b j = true)

/-- Induce an oracle `Fin m → Alpha → Bool` from an expanded uniform bitstring
`Fin m × Alpha × Fin k → Bool` via blockwise `AND_k` (`main.tex:879`). -/
def andKOracle {m k : ℕ} {Alpha : Type*} (u : (Fin m × Alpha × Fin k) → Bool) :
    Fin m → Alpha → Bool :=
  fun i e => andKBit fun j => u (i, e, j)

/-- Pushing the uniform distribution on `{0, 1}^{Fin k}` through `andKBit` yields the
`2^{-k}`-biased bit distribution `pBiasedBit (2^{-k})`. -/
theorem map_andKBit_uniform (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → Bool)).map andKBit =
      pBiasedBit ((2 : ℝ) ^ (-(k : ℝ))) (by
        have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        simpa using h1) := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype]
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) = ((2 ^ k : ℕ) : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  cases b with
  | true =>
    have honly : ∀ f : Fin k → Bool,
        (true = andKBit f) ↔ f = fun _ => true := by
      intro f
      simp only [andKBit, eq_comm (a := true), decide_eq_true_eq, funext_iff]
    rw [Finset.sum_eq_single (fun _ : Fin k => true)]
    · have htrue : true = andKBit (fun _ : Fin k => true) := (honly _).mpr rfl
      have hite :
          (if true = andKBit (fun _ : Fin k => true) then
            PMF.uniformOfFintype (Fin k → Bool) (fun _ => true) else 0) =
          PMF.uniformOfFintype (Fin k → Bool) (fun _ => true) := by
        simp only [← htrue, ↓reduceIte]
      trans PMF.uniformOfFintype (Fin k → Bool) (fun _ => true)
      · convert hite
      rw [PMF.uniformOfFintype_apply, hcard]
      simp only [pBiasedBit_apply, ↓reduceIte, h2k]
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_cast
    · intro f _ hf
      have hnt : ¬(true = andKBit f) := mt (honly f).mp hf
      simp only [hnt, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  | false =>
    have hiff : ∀ f : Fin k → Bool,
        (false = andKBit f) ↔ f ≠ fun _ => true := by
      intro f
      simp only [andKBit, eq_comm (a := false), decide_eq_false_iff_not, ne_eq, funext_iff]
    have hsum_eq :
        (∑ b : Fin k → Bool,
          if false = andKBit b then PMF.uniformOfFintype (Fin k → Bool) b else 0) =
        ∑ f ∈ (Finset.univ : Finset (Fin k → Bool)).erase (fun _ => true),
          ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
      have hfilt : Finset.univ.filter (fun f : Fin k → Bool => false = andKBit f) =
          Finset.univ.erase (fun _ => true) := by
        ext f; simp [hiff]
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [PMF.uniformOfFintype_apply, hcard]
    convert (hsum_eq.trans (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hcard, nsmul_eq_mul])).trans ?_
    simp only [pBiasedBit_apply, Bool.false_eq_true, ↓reduceIte, h2k]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    have hne : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnt : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h2 : ((2 ^ k - 1 : ℕ) : ℝ≥0∞) + 1 = ((2 ^ k : ℕ) : ℝ≥0∞) := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      exact_mod_cast Nat.sub_add_cancel hpos
    rw [ENNReal.ofReal_natCast]
    refine ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr hne) ?_
    calc ((2 ^ k - 1 : ℕ) : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹
        = (((2 ^ k - 1 : ℕ) : ℝ≥0∞) + 1) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by ring
      _ = ((2 ^ k : ℕ) : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by rw [h2]
      _ = 1 := ENNReal.mul_inv_cancel hne hnt

/-- Pushing the uniform distribution on `{0, 1}^{Fin m × Alpha × Fin k}` through `andKOracle`
yields `pBiasedOracle m Alpha (2^{-k})`. -/
theorem map_andKOracle_uniform (m k : ℕ) (Alpha : Type*) [Fintype Alpha] [DecidableEq Alpha] :
    (PMF.uniformOfFintype ((Fin m × Alpha × Fin k) → Bool)).map andKOracle =
      pBiasedOracle m Alpha ((2 : ℝ) ^ (-(k : ℝ))) (by
        have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        simpa using h1) := by
  classical
  set p : ℝ := (2 : ℝ) ^ (-(k : ℝ))
  have hp1 : p ≤ 1 := by
    have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    simpa [p] using h1
  ext H
  rw [PMF.map_apply, tsum_fintype]
  have h1bit : ∀ b : Bool,
      ((Finset.univ.filter fun f : Fin k → Bool => andKBit f = b).card : ℝ≥0∞) *
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ = pBiasedBit p hp1 b := by
    intro b
    have h := congrArg (fun μ : PMF Bool => μ b) (map_andKBit_uniform k)
    rw [PMF.map_apply, tsum_fintype] at h
    rw [← h]
    symm
    have hconv :
        (∑ b_1 : Fin k → Bool,
            if b = andKBit b_1 then PMF.uniformOfFintype (Fin k → Bool) b_1 else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Bool => andKBit f = b),
            ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [PMF.uniformOfFintype_apply]
      have hcard' : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
      rw [hcard']
      by_cases hc : andKBit f = b
      · subst hc; simp
      · have hc' : ¬(b = andKBit f) := fun h => hc h.symm
        simp only [hc, hc', ↓reduceIte]
    have hfin : (∑ f ∈ Finset.univ.filter (fun f : Fin k → Bool => andKBit f = b),
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) =
        ((Finset.univ.filter fun f : Fin k → Bool => andKBit f = b).card : ℝ≥0∞) *
          ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    trans (∑ f ∈ Finset.univ.filter (fun f : Fin k → Bool => andKBit f = b),
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)
    · convert hconv
    · exact hfin
  -- Count `u` with `andKOracle u = H` via product over `Fin m × Alpha`.
  let eCur : ((Fin m × Alpha × Fin k) → Bool) ≃ ((Fin m × Alpha) → (Fin k → Bool)) :=
    { toFun := fun u ie j => u (ie.1, ie.2, j)
      invFun := fun g t => g (t.1, t.2.1) t.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcount :
      (Finset.univ.filter fun u : (Fin m × Alpha × Fin k) → Bool => H = andKOracle u).card =
        ∏ i : Fin m, ∏ a : Alpha,
          (Finset.univ.filter fun f : Fin k → Bool => andKBit f = H i a).card := by
    have hbij :
        (Finset.univ.filter fun u : (Fin m × Alpha × Fin k) → Bool => H = andKOracle u).card =
          (Fintype.piFinset fun ie : Fin m × Alpha =>
            Finset.univ.filter fun f : Fin k → Bool => andKBit f = H ie.1 ie.2).card := by
      refine Finset.card_nbij' eCur eCur.symm ?_ ?_ (fun _ _ => eCur.left_inv _)
        (fun _ _ => eCur.right_inv _)
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset] at hu ⊢
        intro ⟨i, a⟩
        have := congrFun (congrFun hu i) a
        exact this.symm
      · intro g hg
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset] at hg ⊢
        funext i a
        exact (hg (i, a)).symm
    rw [hbij, Fintype.card_piFinset, Fintype.prod_prod_type]
  have hsum_unif :
      (∑ b : (Fin m × Alpha × Fin k) → Bool,
        if H = andKOracle b then PMF.uniformOfFintype ((Fin m × Alpha × Fin k) → Bool) b else 0) =
      ((Finset.univ.filter fun u : (Fin m × Alpha × Fin k) → Bool => H = andKOracle u).card :
        ℝ≥0∞) * ((Fintype.card ((Fin m × Alpha × Fin k) → Bool) : ℝ≥0∞)⁻¹) := by
    have hstep :
        (∑ b : (Fin m × Alpha × Fin k) → Bool,
          if H = andKOracle b then PMF.uniformOfFintype ((Fin m × Alpha × Fin k) → Bool) b
          else 0) =
        ∑ _u ∈ Finset.univ.filter (fun u : (Fin m × Alpha × Fin k) → Bool => H = andKOracle u),
          ((Fintype.card ((Fin m × Alpha × Fin k) → Bool) : ℝ≥0∞)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [PMF.uniformOfFintype_apply]
    exact hstep.trans (by simp [Finset.sum_const, nsmul_eq_mul])
  have hlhs :
      (∑ b : (Fin m × Alpha × Fin k) → Bool,
        if H = andKOracle b then PMF.uniformOfFintype ((Fin m × Alpha × Fin k) → Bool) b else 0) =
      ((Finset.univ.filter fun u : (Fin m × Alpha × Fin k) → Bool => H = andKOracle u).card :
        ℝ≥0∞) * ((Fintype.card ((Fin m × Alpha × Fin k) → Bool) : ℝ≥0∞)⁻¹) := hsum_unif
  trans (((Finset.univ.filter fun u : (Fin m × Alpha × Fin k) → Bool => H = andKOracle u).card :
        ℝ≥0∞) * ((Fintype.card ((Fin m × Alpha × Fin k) → Bool) : ℝ≥0∞)⁻¹))
  · convert hlhs
  rw [hcount]
  have hcard : Fintype.card ((Fin m × Alpha × Fin k) → Bool) =
      ∏ _i : Fin m, ∏ _a : Alpha, 2 ^ k := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  rw [hcard, Nat.cast_prod, Nat.cast_prod]
  simp only [Nat.cast_prod, pBiasedOracle_apply, pBiasedSingleOracle_apply]
  have hinv_prod :
      (∏ _i : Fin m, ∏ _a : Alpha, ((2 ^ k : ℕ) : ℝ≥0∞))⁻¹ =
        ∏ _i : Fin m, ∏ _a : Alpha, ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ENNReal.inv_pow]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => h1bit (H i a)

/-- Pushing the uniform product distribution on Alice's and Bob's expanded bitstrings through
`(andKOracle, andKOracle)` yields `pBiasedBipartiteOracle`. -/
theorem map_andKOracle_bipartite_uniform (nA nB k : ℕ) (Alpha : Type*) [Fintype Alpha]
    [DecidableEq Alpha] :
    (PMF.uniformOfFintype (((Fin nA × Alpha × Fin k) → Bool) ×
        ((Fin nB × Alpha × Fin k) → Bool))).map (fun p => (andKOracle p.1, andKOracle p.2)) =
      pBiasedBipartiteOracle nA nB Alpha ((2 : ℝ) ^ (-(k : ℝ))) (by
        have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        simpa using h1) := by
  classical
  set p : ℝ := (2 : ℝ) ^ (-(k : ℝ))
  have hp1 : p ≤ 1 := by
    have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    simpa [p] using h1
  have hunif_prod :
      PMF.uniformOfFintype (((Fin nA × Alpha × Fin k) → Bool) ×
          ((Fin nB × Alpha × Fin k) → Bool)) =
        (PMF.uniformOfFintype ((Fin nA × Alpha × Fin k) → Bool)).bind fun uA =>
          (PMF.uniformOfFintype ((Fin nB × Alpha × Fin k) → Bool)).map (uA, ·) := by
    ext ⟨uA, uB⟩
    rw [PMF.uniformOfFintype_apply, PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single uA]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single uB]
      · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have h0 : ((PMF.uniformOfFintype ((Fin nB × Alpha × Fin k) →
        Bool)).map (a, ·)) (uA, uB) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hunif_prod, pBiasedBipartiteOracle_eq_bind, ← map_andKOracle_uniform nA k Alpha,
    ← map_andKOracle_uniform nB k Alpha]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Single-codeword `AND_k` probability bound on a `γ`-dense set**: if
`X ⊆ {0, 1}^{Fin m × Alpha × Fin k}` is `γ`-dense on `Iᶜ` and `c : Fin m → Alpha` has at least `M`
coordinates `i` whose entire `k`-bit block `{(i, c i, j) | j : Fin k}` is disjoint from `I`, then
at most `|X| * ((2^k - 1) / 2^{γ * k})^M` elements `x ∈ X` satisfy
`∀ i, andKOracle x i (c i) = false`. -/
theorem card_andK_zero_le_of_isGammaDense {m k : ℕ} {Alpha : Type*} [Fintype Alpha]
    [DecidableEq Alpha] {γ : ℝ} {X : Finset ((Fin m × Alpha × Fin k) → Bool)}
    {I : Finset (Fin m × Alpha × Fin k)} (hd : IsGammaDense γ X Iᶜ)
    (c : Fin m → Alpha) {M : ℕ}
    (hM : M ≤ (Finset.univ.filter fun i : Fin m => ∀ j : Fin k, (i, c i, j) ∉ I).card) :
    ((X.filter fun x => ∀ i : Fin m, andKOracle x i (c i) = false).card : ℝ) ≤
      (X.card : ℝ) * (((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(γ * (k : ℝ)))) ^ M := by
  classical
  let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ∀ j : Fin k, (i, c i, j) ∉ I
  obtain ⟨U₀, hU₀sub, hU₀card⟩ := Finset.exists_subset_card_eq hM
  -- Collect the `M * k` unfixed bit indices `B = U₀ × {c i} × Fin k ⊆ Iᶜ`.
  let B : Finset (Fin m × Alpha × Fin k) :=
    (U₀ ×ˢ (Finset.univ : Finset (Fin k))).image fun p => (p.1, c p.1, p.2)
  have hBsub : B ⊆ Iᶜ := by
    intro q hq
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
    have hiU : i ∈ U := hU₀sub (Finset.mem_product.mp hij).1
    exact Finset.mem_compl.mpr ((Finset.mem_filter.mp hiU).2 j)
  have hBcard : B.card = M * k := by
    rw [Finset.card_image_of_injOn, Finset.card_product, hU₀card, Finset.card_univ,
      Fintype.card_fin]
    intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  -- Set of all non-all-true block assignments `a : U₀ → Fin k → Bool`.
  let goodBlocks : Finset (Fin k → Bool) :=
    Finset.univ.filter fun f : Fin k → Bool => andKBit f = false
  have hcard_goodBlocks : goodBlocks.card = 2 ^ k - 1 := by
    have hfilt : goodBlocks = Finset.univ.erase (fun _ : Fin k => true) := by
      ext f
      simp only [goodBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true, andKBit, decide_eq_false_iff_not, ne_eq, funext_iff]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  let goodAssigns : Finset (U₀ → Fin k → Bool) := Fintype.piFinset fun _ : U₀ => goodBlocks
  have hcard_goodAssigns : goodAssigns.card = (2 ^ k - 1) ^ M := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hU₀card,
      hcard_goodBlocks]
  -- Every `x ∈ X` with `andKOracle x i (c i) = false` restricts to some `a ∈ goodAssigns`.
  let liftAssign (a : U₀ → Fin k → Bool) : (Fin m × Alpha × Fin k) → Bool :=
    fun q => if h : q.1 ∈ U₀ then a ⟨q.1, h⟩ q.2.2 else false
  have hcover :
      X.filter (fun x => ∀ i : Fin m, andKOracle x i (c i) = false) ⊆
        goodAssigns.biUnion fun a => X.filter fun x => ∀ q ∈ B, x q = liftAssign a q := by
    intro x hx
    obtain ⟨hxX, hx0⟩ := Finset.mem_filter.mp hx
    let a : U₀ → Fin k → Bool := fun i j => x (i.1, c i.1, j)
    refine Finset.mem_biUnion.mpr ⟨a, ?_, Finset.mem_filter.mpr ⟨hxX, ?_⟩⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0 i.1⟩
    · intro q hq
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
      have hi : i ∈ U₀ := (Finset.mem_product.mp hij).1
      simp [liftAssign, a, hi]
  have hcard_le :
      ((X.filter fun x => ∀ i : Fin m, andKOracle x i (c i) = false).card : ℝ) ≤
        ∑ a ∈ goodAssigns,
          ((X.filter fun x => ∀ q ∈ B, x q = liftAssign a q).card : ℝ) := by
    have hnat : (X.filter fun x => ∀ i : Fin m, andKOracle x i (c i) = false).card ≤
        ∑ a ∈ goodAssigns, (X.filter fun x => ∀ q ∈ B, x q = liftAssign a q).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc ((X.filter fun x => ∀ i : Fin m, andKOracle x i (c i) = false).card : ℝ)
      ≤ ∑ a ∈ goodAssigns,
          ((X.filter fun x => ∀ q ∈ B, x q = liftAssign a q).card : ℝ) := hcard_le
    _ ≤ ∑ _a ∈ goodAssigns, (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (B.card : ℝ))) :=
        Finset.sum_le_sum fun a _ => hd.2 B hBsub (liftAssign a)
    _ = (goodAssigns.card : ℝ) * ((X.card : ℝ) * (2 : ℝ) ^ (-(γ * (B.card : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (X.card : ℝ) * (((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(γ * (k : ℝ)))) ^ M := by
        rw [hcard_goodAssigns, hBcard, Nat.cast_pow, Nat.cast_mul, mul_pow,
          ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : -(γ * (k : ℝ)) * (M : ℝ) = -(γ * ((M : ℝ) * (k : ℝ))) := by ring
        rw [hexp]
        ring

/-- Set of **dangerous** codewords `c ∈ C` at fixed coordinate sets `(I, J)` (`main.tex:707`):
codewords having at least `ζ * n` blocks where at least one bit of `H_i(c_i)` is fixed in
`(I, J)`. -/
def dangerousCodewords {n k : ℕ} {Alpha : Type*} [DecidableEq Alpha]
    (C : Finset (Fin n → Alpha)) (ζ : ℝ)
    (I : Finset (Fin (n / 2) × Alpha × Fin k))
    (J : Finset (Fin (n - n / 2) × Alpha × Fin k)) : Finset (Fin n → Alpha) :=
  C.filter fun c =>
    ζ * (n : ℝ) ≤
      ((Finset.univ.filter fun i : Fin n =>
          if hi : (i : ℕ) < n / 2 then ∃ j : Fin k, (⟨i, hi⟩, c i, j) ∈ I
          else ∃ j : Fin k, (⟨(i : ℕ) - n / 2, by omega⟩, c i, j) ∈ J).card : ℝ)

theorem dangerousCodewords_mono {n k : ℕ} {Alpha : Type*} [DecidableEq Alpha]
    (C : Finset (Fin n → Alpha)) (ζ : ℝ)
    {I₁ I₂ : Finset (Fin (n / 2) × Alpha × Fin k)}
    {J₁ J₂ : Finset (Fin (n - n / 2) × Alpha × Fin k)}
    (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂) :
    dangerousCodewords C ζ I₁ J₁ ⊆ dangerousCodewords C ζ I₂ J₂ := by
  intro c hc
  obtain ⟨hcC, hcnt⟩ := Finset.mem_filter.mp hc
  refine Finset.mem_filter.mpr ⟨hcC, hcnt.trans ?_⟩
  exact Nat.cast_le.mpr (Finset.card_le_card fun i hi => by
    have hfi := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs with hlt
    · simp only [hlt, ↓reduceDIte] at hfi
      obtain ⟨j, hj⟩ := hfi
      exact ⟨j, hI hj⟩
    · simp only [hlt, ↓reduceDIte] at hfi
      obtain ⟨j, hj⟩ := hfi
      exact ⟨j, hJ hj⟩)

theorem dangerousCodewords_empty {n k : ℕ} {Alpha : Type*} [DecidableEq Alpha]
    (C : Finset (Fin n → Alpha)) {ζ : ℝ} (hζ : 0 < ζ) (hn : 0 < n) :
    dangerousCodewords (k := k) C ζ ∅ ∅ = ∅ := by
  ext c
  simp only [dangerousCodewords, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _
  have h0 : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, ¬p i) →
      (Finset.univ.filter p).card = 0 := fun p _ hp => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => hp i
  rw [h0 _ (fun i => by split_ifs <;> simp), Nat.cast_zero]
  have hpos : (0 : ℝ) < ζ * (n : ℝ) := by positivity
  linarith

/-- List-recovery bounds the number of dangerous codewords (`main.tex:717-719`): whenever
`I.card + J.card ≤ ℓ` and `C` is `(ζ, ℓ, L)` list-recoverable, `|dangerousCodewords C ζ I J| ≤
  L`. -/
theorem card_dangerousCodewords_le {n k ℓ L : ℕ} {Alpha : Type*} [DecidableEq Alpha]
    {C : Finset (Fin n → Alpha)} {ζ : ℝ}
    (hLR : IsListRecoverableCode (C : Set (Fin n → Alpha)) ζ ℓ L)
    {I : Finset (Fin (n / 2) × Alpha × Fin k)}
    {J : Finset (Fin (n - n / 2) × Alpha × Fin k)}
    (hcod : I.card + J.card ≤ ℓ) :
    (dangerousCodewords C ζ I J).card ≤ L := by
  let S : Fin n → Finset Alpha := fun i =>
    if hi : (i : ℕ) < n / 2 then
      (I.filter fun p => p.1 = ⟨i, hi⟩).image fun p => p.2.1
    else
      (J.filter fun p => p.1 = ⟨(i : ℕ) - n / 2, by omega⟩).image fun p => p.2.1
  have hS : ∀ i : Fin n, (S i).card ≤ ℓ := by
    intro i
    dsimp only [S]
    split_ifs
    · exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by omega)
    · exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by omega)
  have hsub : (dangerousCodewords C ζ I J : Set (Fin n → Alpha)) ⊆
      {x ∈ (C : Set (Fin n → Alpha)) |
        ζ * (n : ℝ) ≤ ((InformationTheory.agreementFinset x S).card : ℝ)} := by
    intro c hc
    obtain ⟨hcC, hcnt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hc)
    refine ⟨Finset.mem_coe.mpr hcC, hcnt.trans ?_⟩
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    have hfi := (Finset.mem_filter.mp hi).2
    rw [InformationTheory.mem_agreementFinset]
    dsimp only [S]
    split_ifs with hlt
    · simp only [hlt, ↓reduceDIte] at hfi
      obtain ⟨j, hj⟩ := hfi
      exact Finset.mem_image.mpr ⟨(⟨i, hlt⟩, c i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
    · simp only [hlt, ↓reduceDIte] at hfi
      obtain ⟨j, hj⟩ := hfi
      exact Finset.mem_image.mpr
        ⟨(⟨(i : ℕ) - n / 2, by omega⟩, c i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
  have hncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hncard
  exact hncard.trans (hLR S hS)

/-- **Unified `lem:subcube bound` + tree induction for `γ`-subcube-like `AND_k` protocols**
(`main.tex:704-786, 883-888`): if `C` is `(ζ, ℓ, L)` list-recoverable and every non-`abort` node of
`T` has codimension `≤ ℓ`, then the number of newly-successful inputs `(x, y) ∈ X × Y` (whose
output `c ∈ C` is not yet dangerous at `(I, J)`) is at most
`((L - |dangerousCodewords C ζ I J| + 1) * α) * |X| * |Y|`, where
`α = ((2^k - 1) * 2^{-γ k})^M` and `M` is a lower bound on unfixed coordinates on either half
(`M ≤ n / 2 - ⌊ζ n⌋`). -/
theorem subcubeLike_andK_newSuccess_le {n k ℓ L M : ℕ} {Alpha : Type*} [Fintype Alpha]
    [DecidableEq Alpha] {C : Finset (Fin n → Alpha)} {ζ γ : ℝ}
    (hLR : IsListRecoverableCode (C : Set (Fin n → Alpha)) ζ ℓ L)
    (hM_bound : ∀ m : ℕ, (m : ℝ) < ζ * (n : ℝ) → M + m ≤ n / 2)
    {X : Finset ((Fin (n / 2) × Alpha × Fin k) → Bool)}
    {Y : Finset ((Fin (n - n / 2) × Alpha × Fin k) → Bool)}
    {I : Finset (Fin (n / 2) × Alpha × Fin k)}
    {J : Finset (Fin (n - n / 2) × Alpha × Fin k)}
    (T : SubcubeLikeTree γ (Fin n → Alpha) X Y I J)
    (hcod : T.AllNodesCodimLe ℓ) :
    let α : ℝ := (((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(γ * (k : ℝ)))) ^ M
    ((∑ x ∈ X, ∑ y ∈ Y,
        @ite ℝ (∃ c ∈ C, T.run x y = some c ∧ c ∉ dangerousCodewords C ζ I J ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c)
          (Classical.propDecidable _) (1 : ℝ) 0)) ≤
      ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) * α *
        ((X.card : ℝ) * (Y.card : ℝ)) := by
  classical
  intro α
  have hα_nonneg : 0 ≤ α := by positivity
  -- Helper: for any `c ∈ C \ dangerousCodewords C ζ I J`, both Alice and Bob have at least `M`
  -- completely unfixed blocks of `c`.
  have hunfixed_A : ∀ {I₀ : Finset (Fin (n / 2) × Alpha × Fin k)}
      {J₀ : Finset (Fin (n - n / 2) × Alpha × Fin k)} {c : Fin n → Alpha},
      c ∈ C → c ∉ dangerousCodewords C ζ I₀ J₀ →
      M ≤ (Finset.univ.filter fun i : Fin (n / 2) =>
        ∀ j : Fin k, (i, c ⟨i, by omega⟩, j) ∉ I₀).card := by
    intro I₀ J₀ c hcC hcNot
    have hlt : ((Finset.univ.filter fun i : Fin n =>
        if hi : (i : ℕ) < n / 2 then ∃ j : Fin k, (⟨i, hi⟩, c i, j) ∈ I₀
        else ∃ j : Fin k, (⟨(i : ℕ) - n / 2, by omega⟩, c i, j) ∈ J₀).card : ℝ) < ζ * (n : ℝ) := by
      by_contra hge
      push Not at hge
      exact hcNot (Finset.mem_filter.mpr ⟨hcC, hge⟩)
    have hfixA_le :
        (Finset.univ.filter fun i : Fin (n / 2) =>
          ∃ j : Fin k, (i, c ⟨i, by omega⟩, j) ∈ I₀).card ≤
        (Finset.univ.filter fun i : Fin n =>
          if hi : (i : ℕ) < n / 2 then ∃ j : Fin k, (⟨i, hi⟩, c i, j) ∈ I₀
          else ∃ j : Fin k, (⟨(i : ℕ) - n / 2, by omega⟩, c i, j) ∈ J₀).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (n / 2) => (⟨i, by omega⟩ : Fin n)) ?_ ?_
      · intro i hi
        have hfi := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simpa [i.isLt] using hfi
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n / 2))))
      (p := fun i : Fin (n / 2) => ∃ j : Fin k, (i, c ⟨i, by omega⟩, j) ∈ I₀)
    have heq_neg :
        (Finset.univ.filter fun i : Fin (n / 2) =>
          ¬∃ j : Fin k, (i, c ⟨i, by omega⟩, j) ∈ I₀) =
        Finset.univ.filter fun i : Fin (n / 2) =>
          ∀ j : Fin k, (i, c ⟨i, by omega⟩, j) ∉ I₀ := by
      ext i; simp
    rw [heq_neg, Finset.card_univ, Fintype.card_fin] at hcomp
    have hMle := hM_bound _ hlt
    omega
  have hunfixed_B : ∀ {I₀ : Finset (Fin (n / 2) × Alpha × Fin k)}
      {J₀ : Finset (Fin (n - n / 2) × Alpha × Fin k)} {c : Fin n → Alpha},
      c ∈ C → c ∉ dangerousCodewords C ζ I₀ J₀ →
      M ≤ (Finset.univ.filter fun i : Fin (n - n / 2) =>
        ∀ j : Fin k, (i, c ⟨n / 2 + i, by omega⟩, j) ∉ J₀).card := by
    intro I₀ J₀ c hcC hcNot
    have hlt : ((Finset.univ.filter fun i : Fin n =>
        if hi : (i : ℕ) < n / 2 then ∃ j : Fin k, (⟨i, hi⟩, c i, j) ∈ I₀
        else ∃ j : Fin k, (⟨(i : ℕ) - n / 2, by omega⟩, c i, j) ∈ J₀).card : ℝ) < ζ * (n : ℝ) := by
      by_contra hge
      push Not at hge
      exact hcNot (Finset.mem_filter.mpr ⟨hcC, hge⟩)
    have hfixB_le :
        (Finset.univ.filter fun i : Fin (n - n / 2) =>
          ∃ j : Fin k, (i, c ⟨n / 2 + i, by omega⟩, j) ∈ J₀).card ≤
        (Finset.univ.filter fun i : Fin n =>
          if hi : (i : ℕ) < n / 2 then ∃ j : Fin k, (⟨i, hi⟩, c i, j) ∈ I₀
          else ∃ j : Fin k, (⟨(i : ℕ) - n / 2, by omega⟩, c i, j) ∈ J₀).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (n - n / 2) => (⟨n / 2 +
        i, by omega⟩ : Fin n)) ?_ ?_
      · intro i hi
        have hfi := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hnot : ¬(n / 2 + (i : ℕ) < n / 2) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨n / 2 + (i : ℕ) - n / 2, by omega⟩ : Fin (n - n / 2)) = i := by
          ext; dsimp; omega
        simpa [hsub] using hfi
      · intro i₁ _ i₂ _ h
        have := congrArg Fin.val h
        dsimp at this
        exact Fin.ext (by omega)
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n - n / 2))))
      (p := fun i : Fin (n - n / 2) => ∃ j : Fin k, (i, c ⟨n / 2 + i, by omega⟩, j) ∈ J₀)
    have heq_neg :
        (Finset.univ.filter fun i : Fin (n - n / 2) =>
          ¬∃ j : Fin k, (i, c ⟨n / 2 + i, by omega⟩, j) ∈ J₀) =
        Finset.univ.filter fun i : Fin (n - n / 2) =>
          ∀ j : Fin k, (i, c ⟨n / 2 + i, by omega⟩, j) ∉ J₀ := by
      ext i; simp
    rw [heq_neg, Finset.card_univ, Fintype.card_fin] at hcomp
    have hMle := hM_bound _ hlt
    omega
  -- Structural induction on `T`.
  suffices ∀ {X : Finset ((Fin (n / 2) × Alpha × Fin k) → Bool)}
      {Y : Finset ((Fin (n - n / 2) × Alpha × Fin k) → Bool)}
      {I : Finset (Fin (n / 2) × Alpha × Fin k)}
      {J : Finset (Fin (n - n / 2) × Alpha × Fin k)}
      (T : SubcubeLikeTree γ (Fin n → Alpha) X Y I J),
      T.AllNodesCodimLe ℓ →
      ((∑ x ∈ X, ∑ y ∈ Y,
          if ∃ c ∈ C, T.run x y = some c ∧ c ∉ dangerousCodewords C ζ I J ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle x) (andKOracle y) c
          then (1 : ℝ) else 0)) ≤
        ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) * α *
          ((X.card : ℝ) * (Y.card : ℝ)) by
    refine le_trans (le_of_eq ?_) (this T hcod)
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      by_cases h : ∃ c ∈ C, T.run x y = some c ∧ c ∉ dangerousCodewords C ζ I J ∧
        BipartiteNullCodewordRel (C : Set (Fin n → Alpha)) (andKOracle x) (andKOracle y) c <;>
        simp [h]
  intro X Y I J T hcod
  induction T with
  | abort =>
    simp only [SubcubeLikeTree.run_abort, reduceCtorEq, false_and, and_false, exists_false,
      ↓reduceIte, Finset.sum_const_zero]
    positivity
  | @output X Y I J z hnode =>
    by_cases hz : z ∈ C ∧ z ∉ dangerousCodewords C ζ I J
    · have hB := card_andK_zero_le_of_isGammaDense hnode.denseY
        (fun j : Fin (n - n / 2) => z ⟨n / 2 + j, by omega⟩) (hunfixed_B hz.1 hz.2)
      have hle :
          ∑ x ∈ X, ∑ y ∈ Y,
              (if ∃ c ∈ C, (SubcubeLikeTree.output z hnode).run x y = some c ∧
                  c ∉ dangerousCodewords C ζ I J ∧
                  BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                    (andKOracle x) (andKOracle y) c
              then (1 : ℝ) else 0) ≤
            (X.card : ℝ) *
              ((Y.filter fun y =>
                  ∀ j : Fin (n - n / 2), andKOracle y j (z ⟨n / 2 + j, by omega⟩) =
                    false).card : ℝ) := by
        calc ∑ x ∈ X, ∑ y ∈ Y,
              (if ∃ c ∈ C, (SubcubeLikeTree.output z hnode).run x y = some c ∧
                  c ∉ dangerousCodewords C ζ I J ∧
                  BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                    (andKOracle x) (andKOracle y) c
              then (1 : ℝ) else 0)
            ≤ ∑ _x ∈ X, ∑ y ∈ Y,
              (if ∀ j : Fin (n - n / 2), andKOracle y j (z ⟨n / 2 + j, by omega⟩) = false
              then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso
                obtain ⟨c, -, hrun, -, hrel⟩ := h1
                have hcz : z = c := Option.some.inj hrun
                subst hcz
                exact h2 (bipartiteNullCodewordRel_iff.mp hrel).2.2
              · norm_num
              · exact le_rfl
          _ = (X.card : ℝ) *
                ((Y.filter fun y =>
                  ∀ j : Fin (n - n / 2), andKOracle y j (z ⟨n / 2 + j, by omega⟩) =
                    false).card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (X.card : ℝ) * ((Y.card : ℝ) * α) :=
            hle.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
        _ = (1 : ℝ) * α * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
        _ ≤ ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) * α *
              ((X.card : ℝ) * (Y.card : ℝ)) := by
            have h1 : (1 : ℝ) ≤ ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_pos _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hα_nonneg)
              (by positivity)
    · have hzero :
          ∑ x ∈ X, ∑ y ∈ Y,
              (if ∃ c ∈ C, (SubcubeLikeTree.output z hnode).run x y = some c ∧
                  c ∉ dangerousCodewords C ζ I J ∧
                  BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                    (andKOracle x) (andKOracle y) c
              then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        have hne : ¬∃ c ∈ C, (SubcubeLikeTree.output z hnode).run x y = some c ∧
            c ∉ dangerousCodewords C ζ I J ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c := by
          rintro ⟨c, hcC, hrun, hcNot, -⟩
          have hcz : z = c := Option.some.inj hrun
          subst hcz
          exact hz ⟨hcC, hcNot⟩
        simp only [hne, ↓reduceIte]
      rw [hzero]
      positivity
  | @alice X Y I J ar msg len hnode I' hmono next ih =>
    have hcardD_le : (dangerousCodewords C ζ I J).card ≤ L :=
      card_dangerousCodewords_le hLR hcod.1
    rw [← Finset.sum_fiberwise_of_maps_to (g := msg) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hXsum : (X.card : ℝ) = ∑ m : Fin ar, ((X.filter fun x => msg x = m).card : ℝ) := by
      have hnat : X.card = ∑ m : Fin ar, (X.filter fun x => msg x = m).card := by
        simpa using (Finset.sum_card_fiberwise_eq_card_filter X Finset.univ msg).symm
      exact_mod_cast hnat
    rw [hXsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    set Xm := X.filter fun x => msg x = m
    cases hTm : next m with
    | abort =>
      have h0 : ∑ x ∈ Xm, ∑ y ∈ Y,
          (if ∃ c ∈ C, (SubcubeLikeTree.alice msg len hnode I' hmono next).run x y = some c ∧
              c ∉ dangerousCodewords C ζ I J ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle x) (andKOracle y) c
          then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
        have hmx : msg x = m := (Finset.mem_filter.mp hx).2
        have hne : ¬∃ c ∈ C, (SubcubeLikeTree.alice msg len hnode I' hmono next).run x y = some c ∧
            c ∉ dangerousCodewords C ζ I J ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c := by
          rintro ⟨c, -, hrun, -, -⟩
          rw [SubcubeLikeTree.run_alice, hmx, hTm] at hrun
          simp at hrun
        simp only [hne, ↓reduceIte]
      rw [h0]
      positivity
    | _ =>
      have hcod_m : (next m).AllNodesCodimLe ℓ := hcod.2 m
      have hcod_node : (I' m).card + J.card ≤ ℓ := by
        cases hTm' : next m <;> rw [hTm'] at hTm hcod_m
        · exact absurd hTm (by simp)
        · exact hcod_m
        · exact hcod_m.1
        · exact hcod_m.1
      have hcardDm_le : (dangerousCodewords C ζ (I' m) J).card ≤ L :=
        card_dangerousCodewords_le hLR hcod_node
      have hDsub : dangerousCodewords C ζ I J ⊆ dangerousCodewords C ζ (I' m) J :=
        dangerousCodewords_mono C ζ (hmono m) (Finset.Subset.refl J)
      set newD := dangerousCodewords C ζ (I' m) J \ dangerousCodewords C ζ I J
      have hnewD_card : newD.card + (dangerousCodewords C ζ I J).card =
          (dangerousCodewords C ζ (I' m) J).card :=
        Finset.card_sdiff_add_card_eq_card hDsub
      -- Split each `(x, y) ∈ Xm × Y` into (a) `c ∉ D(I' m, J)` and (b) `c ∈ newD`.
      have hsplit :
          ∑ x ∈ Xm, ∑ y ∈ Y,
              (if ∃ c ∈ C, (SubcubeLikeTree.alice msg len hnode I' hmono next).run x y = some c ∧
                  c ∉ dangerousCodewords C ζ I J ∧
                  BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                    (andKOracle x) (andKOracle y) c
              then (1 : ℝ) else 0) ≤
            (∑ x ∈ Xm, ∑ y ∈ Y,
                if ∃ c ∈ C, (next m).run x y = some c ∧
                    c ∉ dangerousCodewords C ζ (I' m) J ∧
                    BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                      (andKOracle x) (andKOracle y) c
                then (1 : ℝ) else 0) +
            ∑ c ∈ newD, ∑ _x ∈ Xm, ∑ y ∈ Y,
                (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
                then (1 : ℝ) else 0) := by
        have hswap :
            ∑ c ∈ newD, ∑ _x ∈ Xm, ∑ y ∈ Y,
                (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
                then (1 : ℝ) else 0) =
              ∑ x ∈ Xm, ∑ y ∈ Y, ∑ c ∈ newD,
                (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
                then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have hmx : msg x = m := (Finset.mem_filter.mp hx).2
        have hsum_nn : (0 : ℝ) ≤ ∑ c ∈ newD,
            (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
            then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        split_ifs with h1 h2
        · linarith
        · obtain ⟨c, hcC, hrun, hcNot, hrel⟩ := h1
          have hrun' : (next m).run x y = some c := by
            rw [SubcubeLikeTree.run_alice] at hrun
            rwa [hmx] at hrun
          have hcIn : c ∈ dangerousCodewords C ζ (I' m) J := by
            by_contra hcNot'
            exact h2 ⟨c, hcC, hrun', hcNot', hrel⟩
          have hcNew : c ∈ newD := Finset.mem_sdiff.mpr ⟨hcIn, hcNot⟩
          have hB0 := (bipartiteNullCodewordRel_iff.mp hrel).2.2
          have hterm : (1 : ℝ) ≤ ∑ c' ∈ newD,
              (if ∀ j : Fin (n - n / 2), andKOracle y j (c' ⟨n / 2 + j, by omega⟩) = false
              then (1 : ℝ) else 0) := by
            calc (1 : ℝ)
                = (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
                  then (1 : ℝ) else 0) := by simp [hB0]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c' => if ∀ j : Fin (n - n / 2),
                    andKOracle y j (c' ⟨n / 2 + j, by omega⟩) = false then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hcNew
          linarith
        · linarith
        · linarith
      have hnew_bound :
          ∑ c ∈ newD, ∑ _x ∈ Xm, ∑ y ∈ Y,
              (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
              then (1 : ℝ) else 0) ≤
            (newD.card : ℝ) * α * ((Xm.card : ℝ) * (Y.card : ℝ)) := by
        calc ∑ c ∈ newD, ∑ _x ∈ Xm, ∑ y ∈ Y,
              (if ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) = false
              then (1 : ℝ) else 0)
            = ∑ c ∈ newD, (Xm.card : ℝ) *
                ((Y.filter fun y =>
                  ∀ j : Fin (n - n / 2), andKOracle y j (c ⟨n / 2 + j, by omega⟩) =
                    false).card : ℝ) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ _c ∈ newD, (Xm.card : ℝ) * ((Y.card : ℝ) * α) := by
              refine Finset.sum_le_sum fun c hc => ?_
              obtain ⟨hcIn, hcNot⟩ := Finset.mem_sdiff.mp hc
              have hcC : c ∈ C := (Finset.mem_filter.mp hcIn).1
              exact mul_le_mul_of_nonneg_left
                (card_andK_zero_le_of_isGammaDense hnode.denseY
                  (fun j => c ⟨n / 2 + j, by omega⟩) (hunfixed_B hcC hcNot))
                (Nat.cast_nonneg _)
          _ = (newD.card : ℝ) * α * ((Xm.card : ℝ) * (Y.card : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hih := ih m (hcod.2 m)
      have hcancel :
          ((L - (dangerousCodewords C ζ (I' m) J).card + 1 : ℕ) : ℝ) + (newD.card : ℝ) =
            ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L - (dangerousCodewords C ζ (I' m) J).card + 1 + newD.card =
          L - (dangerousCodewords C ζ I J).card + 1)
      calc _ ≤ ((L - (dangerousCodewords C ζ (I' m) J).card + 1 : ℕ) : ℝ) * α *
                ((Xm.card : ℝ) * (Y.card : ℝ)) +
              (newD.card : ℝ) * α * ((Xm.card : ℝ) * (Y.card : ℝ)) :=
            hsplit.trans (add_le_add hih hnew_bound)
        _ = (((L - (dangerousCodewords C ζ (I' m) J).card + 1 : ℕ) : ℝ) + (newD.card : ℝ)) * α *
              ((Xm.card : ℝ) * (Y.card : ℝ)) := by ring
        _ = ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) * α *
              ((Xm.card : ℝ) * (Y.card : ℝ)) := by rw [hcancel]
  | @bob X Y I J ar msg len hnode J' hmono next ih =>
    have hcardD_le : (dangerousCodewords C ζ I J).card ≤ L :=
      card_dangerousCodewords_le hLR hcod.1
    have hYsum : (Y.card : ℝ) = ∑ m : Fin ar, ((Y.filter fun y => msg y = m).card : ℝ) := by
      have hnat : Y.card = ∑ m : Fin ar, (Y.filter fun y => msg y = m).card := by
        simpa using (Finset.sum_card_fiberwise_eq_card_filter Y Finset.univ msg).symm
      exact_mod_cast hnat
    have hpart_sum :
        ∑ x ∈ X, ∑ y ∈ Y,
            (if ∃ c ∈ C, (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = some c ∧
                c ∉ dangerousCodewords C ζ I J ∧
                BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                  (andKOracle x) (andKOracle y) c
            then (1 : ℝ) else 0) =
          ∑ m : Fin ar, ∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
            (if ∃ c ∈ C, (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = some c ∧
                c ∉ dangerousCodewords C ζ I J ∧
                BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                  (andKOracle x) (andKOracle y) c
            then (1 : ℝ) else 0) := by
      trans ∑ x ∈ X, ∑ m : Fin ar, ∑ y ∈ Y.filter (fun y => msg y = m),
          (if ∃ c ∈ C, (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = some c ∧
              c ∉ dangerousCodewords C ζ I J ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle x) (andKOracle y) c
          then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun x _ =>
          (Finset.sum_fiberwise_of_maps_to (g := msg) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) _).symm
      · exact Finset.sum_comm
    rw [hpart_sum, hYsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    set Ym := Y.filter fun y => msg y = m
    cases hTm : next m with
    | abort =>
      have h0 : ∑ x ∈ X, ∑ y ∈ Ym,
          (if ∃ c ∈ C, (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = some c ∧
              c ∉ dangerousCodewords C ζ I J ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle x) (andKOracle y) c
          then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => ?_
        have hmy : msg y = m := (Finset.mem_filter.mp hy).2
        have hne : ¬∃ c ∈ C, (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = some c ∧
            c ∉ dangerousCodewords C ζ I J ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c := by
          rintro ⟨c, -, hrun, -, -⟩
          rw [SubcubeLikeTree.run_bob, hmy, hTm] at hrun
          simp at hrun
        simp only [hne, ↓reduceIte]
      rw [h0]
      positivity
    | _ =>
      have hcod_m : (next m).AllNodesCodimLe ℓ := hcod.2 m
      have hcod_node : I.card + (J' m).card ≤ ℓ := by
        cases hTm' : next m <;> rw [hTm'] at hTm hcod_m
        · exact absurd hTm (by simp)
        · exact hcod_m
        · exact hcod_m.1
        · exact hcod_m.1
      have hcardDm_le : (dangerousCodewords C ζ I (J' m)).card ≤ L :=
        card_dangerousCodewords_le hLR hcod_node
      have hDsub : dangerousCodewords C ζ I J ⊆ dangerousCodewords C ζ I (J' m) :=
        dangerousCodewords_mono C ζ (Finset.Subset.refl I) (hmono m)
      set newD := dangerousCodewords C ζ I (J' m) \ dangerousCodewords C ζ I J
      have hnewD_card : newD.card + (dangerousCodewords C ζ I J).card =
          (dangerousCodewords C ζ I (J' m)).card :=
        Finset.card_sdiff_add_card_eq_card hDsub
      have hsplit :
          ∑ x ∈ X, ∑ y ∈ Ym,
              (if ∃ c ∈ C, (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = some c ∧
                  c ∉ dangerousCodewords C ζ I J ∧
                  BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                    (andKOracle x) (andKOracle y) c
              then (1 : ℝ) else 0) ≤
            (∑ x ∈ X, ∑ y ∈ Ym,
                if ∃ c ∈ C, (next m).run x y = some c ∧
                    c ∉ dangerousCodewords C ζ I (J' m) ∧
                    BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                      (andKOracle x) (andKOracle y) c
                then (1 : ℝ) else 0) +
            ∑ c ∈ newD, ∑ x ∈ X, ∑ _y ∈ Ym,
                (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
                then (1 : ℝ) else 0) := by
        have hswap :
            ∑ c ∈ newD, ∑ x ∈ X, ∑ _y ∈ Ym,
                (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
                then (1 : ℝ) else 0) =
              ∑ x ∈ X, ∑ y ∈ Ym, ∑ c ∈ newD,
                (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
                then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y hy => ?_
        have hmy : msg y = m := (Finset.mem_filter.mp hy).2
        have hsum_nn : (0 : ℝ) ≤ ∑ c ∈ newD,
            (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
            then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        split_ifs with h1 h2
        · linarith
        · obtain ⟨c, hcC, hrun, hcNot, hrel⟩ := h1
          have hrun' : (next m).run x y = some c := by
            rw [SubcubeLikeTree.run_bob] at hrun
            rwa [hmy] at hrun
          have hcIn : c ∈ dangerousCodewords C ζ I (J' m) := by
            by_contra hcNot'
            exact h2 ⟨c, hcC, hrun', hcNot', hrel⟩
          have hcNew : c ∈ newD := Finset.mem_sdiff.mpr ⟨hcIn, hcNot⟩
          have hA0 := (bipartiteNullCodewordRel_iff.mp hrel).2.1
          have hterm : (1 : ℝ) ≤ ∑ c' ∈ newD,
              (if ∀ i : Fin (n / 2), andKOracle x i (c' ⟨i, by omega⟩) = false
              then (1 : ℝ) else 0) := by
            calc (1 : ℝ)
                = (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
                  then (1 : ℝ) else 0) := by simp [hA0]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c' => if ∀ i : Fin (n / 2),
                    andKOracle x i (c' ⟨i, by omega⟩) = false then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hcNew
          linarith
        · linarith
        · linarith
      have hnew_bound :
          ∑ c ∈ newD, ∑ x ∈ X, ∑ _y ∈ Ym,
              (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
              then (1 : ℝ) else 0) ≤
            (newD.card : ℝ) * α * ((X.card : ℝ) * (Ym.card : ℝ)) := by
        calc ∑ c ∈ newD, ∑ x ∈ X, ∑ _y ∈ Ym,
              (if ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false
              then (1 : ℝ) else 0)
            = ∑ c ∈ newD,
                ((X.filter fun x =>
                  ∀ i : Fin (n / 2), andKOracle x i (c ⟨i, by omega⟩) = false).card : ℝ) *
                (Ym.card : ℝ) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
              ring
          _ ≤ ∑ _c ∈ newD, ((X.card : ℝ) * α) * (Ym.card : ℝ) := by
              refine Finset.sum_le_sum fun c hc => ?_
              obtain ⟨hcIn, hcNot⟩ := Finset.mem_sdiff.mp hc
              have hcC : c ∈ C := (Finset.mem_filter.mp hcIn).1
              exact mul_le_mul_of_nonneg_right
                (card_andK_zero_le_of_isGammaDense hnode.denseX
                  (fun i => c ⟨i, by omega⟩) (hunfixed_A hcC hcNot))
                (Nat.cast_nonneg _)
          _ = (newD.card : ℝ) * α * ((X.card : ℝ) * (Ym.card : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hih := ih m (hcod.2 m)
      have hcancel :
          ((L - (dangerousCodewords C ζ I (J' m)).card + 1 : ℕ) : ℝ) + (newD.card : ℝ) =
            ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L - (dangerousCodewords C ζ I (J' m)).card + 1 + newD.card =
          L - (dangerousCodewords C ζ I J).card + 1)
      calc _ ≤ ((L - (dangerousCodewords C ζ I (J' m)).card + 1 : ℕ) : ℝ) * α *
                ((X.card : ℝ) * (Ym.card : ℝ)) +
              (newD.card : ℝ) * α * ((X.card : ℝ) * (Ym.card : ℝ)) :=
            hsplit.trans (add_le_add hih hnew_bound)
        _ = (((L - (dangerousCodewords C ζ I (J' m)).card + 1 : ℕ) : ℝ) + (newD.card : ℝ)) * α *
              ((X.card : ℝ) * (Ym.card : ℝ)) := by ring
        _ = ((L - (dangerousCodewords C ζ I J).card + 1 : ℕ) : ℝ) * α *
              ((X.card : ℝ) * (Ym.card : ℝ)) := by rw [hcancel]

/-- Sharp density constant `γ_k = 1 - 1 / (2 * k * 2^k)` ensuring
`(2^k - 1) * 2^{-γ_k k} ≤ 2^{-2^{-k}/2}` for every `k ≥ 1` (repairing `γ = 0.8` at
`main.tex:885-886`). -/
@[expose] def gammaK (k : ℕ) : ℝ :=
  1 - 1 / (2 * (k : ℝ) * (2 : ℝ) ^ k)

theorem gammaK_eq (k : ℕ) : gammaK k = 1 - 1 / (2 * (k : ℝ) * (2 : ℝ) ^ k) := rfl

theorem gammaK_lt_one {k : ℕ} (hk : 1 ≤ k) : gammaK k < 1 := by
  unfold gammaK
  have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ) * (2 : ℝ) ^ k) := by positivity
  linarith

theorem gammaK_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ gammaK k := by
  unfold gammaK
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden : (1 : ℝ) ≤ 2 * (k : ℝ) * (2 : ℝ) ^ k := by nlinarith
  have hdiv : 1 / (2 * (k : ℝ) * (2 : ℝ) ^ k) ≤ 1 := div_le_one_of_le₀ hden (by positivity)
  linarith

theorem andK_base_le_two_rpow {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(gammaK k * (k : ℝ))) ≤
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k * (1 - ((2 : ℝ) ^ k)⁻¹) := by
    rw [Nat.cast_sub h2k_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  have hexp_eq : -(gammaK k * (k : ℝ)) = -(k : ℝ) + ((2 : ℝ) ^ k)⁻¹ / 2 := by
    unfold gammaK
    field_simp
    ring
  rw [hcast, hexp_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hcancel : (2 : ℝ) ^ k * (1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ k)⁻¹ *
      (2 : ℝ) ^ (((2 : ℝ) ^ k)⁻¹ / 2)) =
      (1 - ((2 : ℝ) ^ k)⁻¹) * (2 : ℝ) ^ (((2 : ℝ) ^ k)⁻¹ / 2) := by
    field_simp
  rw [hcancel]
  set u : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hu_pos : 0 < u := by positivity
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (2 : ℝ) ^ (u / 2) = Real.exp ((u / 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have h3 : (2 : ℝ) ^ (-(u / 2)) = Real.exp (-(u / 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [h2, h3]
  calc (1 - u) * Real.exp ((u / 2) * Real.log 2)
      ≤ Real.exp (-u) * Real.exp ((u / 2) * Real.log 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-u + (u / 2) * Real.log 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(u / 2) * Real.log 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith

/-- **Success probability upper bound for any Kraft-valid `γ_k`-subcube-like `AND_k` protocol**
(`lem:subcube bound` + `thm:binc lb` for subcube, `0.8`-subcube-like, and `p = 2^{-k}`
`γ_k`-subcube-like protocols, `main.tex:704-786, 883-888`): if `C` is `(ζ, ℓ, L)` list-recoverable
with `0 < ζ ≤ 0.4`, `n ≥ 20`, and `T` has communication cost `maxCost` satisfying
`⌈(maxCost + 1 / ln 2) / ε⌉₊ ≤ ℓ`, then the success probability of `T` on `BiNC^C_n` under the
uniform `AND_k` oracle is at most `ε + (L + 1) * 2^{-(2^{-k} / 2) * ⌊0.05 * n⌋}`. -/
theorem subcubeLike_andK_binc_success_le {n k ℓ L : ℕ} {Alpha : Type*} [Fintype Alpha]
    [DecidableEq Alpha] {C : Finset (Fin n → Alpha)} {ζ : ℝ}
    (hk : 1 ≤ k) (hn : 20 ≤ n) (hζ0 : 0 < ζ) (hζ : ζ ≤ 0.4)
    (hLR : IsListRecoverableCode (C : Set (Fin n → Alpha)) ζ ℓ L)
    (T : SubcubeLikeTree (gammaK k) (Fin n → Alpha) Finset.univ Finset.univ ∅ ∅)
    (hK : T.toVarProtocol.IsKraft) {ε : ℝ} (hε : 0 < ε)
    (hcost : ⌈((T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / ε⌉₊ ≤ ℓ) :
    ((@Finset.filter _ (fun p : ((Fin (n / 2) × Alpha × Fin k) → Bool) ×
          ((Fin (n - n / 2) × Alpha × Fin k) → Bool) =>
        ∃ c, T.run p.1 p.2 = some c ∧
          BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
            (andKOracle p.1) (andKOracle p.2) c) (Classical.decPred _) Finset.univ).card : ℝ) /
      (2 : ℝ) ^ (Fintype.card (Fin (n / 2) × Alpha × Fin k) +
        Fintype.card (Fin (n - n / 2) × Alpha × Fin k)) ≤
      ε + ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by
  classical
  set ιA := Fin (n / 2) × Alpha × Fin k
  set ιB := Fin (n - n / 2) × Alpha × Fin k
  set N := Fintype.card ιA + Fintype.card ιB
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  set K : ℕ := ⌈((T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / ε⌉₊
  set T' := T.truncateCodim K
  have hclean := SubcubeLikeTree.subcubeLike_cleanup T hK hε
  have hcod_ℓ : T'.AllNodesCodimLe ℓ := by
    have hmono : ∀ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
        {J : Finset ιB} (S : SubcubeLikeTree (gammaK k) (Fin n → Alpha) X Y I J),
        S.AllNodesCodimLe K → S.AllNodesCodimLe ℓ := by
      intro X Y I J S hS
      induction S with
      | abort => trivial
      | output _ _ => exact hS.trans hcost
      | alice _ _ _ _ _ _ ih => exact ⟨hS.1.trans hcost, fun m => ih m (hS.2 m)⟩
      | bob _ _ _ _ _ _ ih => exact ⟨hS.1.trans hcost, fun m => ih m (hS.2 m)⟩
    exact hmono T' hclean.2.1
  have hM_bound : ∀ m : ℕ, (m : ℝ) < ζ * (n : ℝ) → n / 20 + m ≤ n / 2 := by
    intro m hm
    have h1 : (m : ℝ) < (0.4 : ℝ) * (n : ℝ) := lt_of_lt_of_le hm (by nlinarith)
    have h2 : 10 * m < 4 * n := by
      have : (10 * m : ℝ) < (4 * n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have htree := subcubeLike_andK_newSuccess_le hLR hM_bound T' hcod_ℓ
  rw [dangerousCodewords_empty C hζ0 (by omega)] at htree
  simp only [Finset.card_empty, Nat.sub_zero, Finset.notMem_empty, not_false_eq_true,
    true_and] at htree
  have htree' :
      (∑ x : ιA → Bool, ∑ y : ιB → Bool,
        if ∃ c ∈ C, T'.run x y = some c ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c
        then (1 : ℝ) else 0) ≤
      ((L + 1 : ℕ) : ℝ) *
        ((((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(gammaK k * (k : ℝ)))) ^ (n / 20)) *
        (((Finset.univ : Finset (ιA → Bool)).card : ℝ) *
          ((Finset.univ : Finset (ιB → Bool)).card : ℝ)) := by
    refine le_trans (le_of_eq ?_) htree
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      by_cases h : ∃ c ∈ C, T'.run x y = some c ∧
        BipartiteNullCodewordRel (C : Set (Fin n → Alpha)) (andKOracle x) (andKOracle y) c <;>
        simp [h]
  -- Relate `T` success to `T' ≠ T` (bounded by `ε`) plus `T'` success.
  have hsplit_card :
      ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
          ∃ c, T.run p.1 p.2 = some c ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle p.1) (andKOracle p.2) c).card : ℝ) ≤
        ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
            (T.run p.1 p.2).isSome ∧ T'.run p.1 p.2 ≠ T.run p.1 p.2).card : ℝ) +
        ∑ x : ιA → Bool, ∑ y : ιB → Bool,
          (if ∃ c ∈ C, T'.run x y = some c ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle x) (andKOracle y) c
          then (1 : ℝ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h1 : ∃ c, T.run x y = some c ∧
        BipartiteNullCodewordRel (C : Set (Fin n → Alpha)) (andKOracle x) (andKOracle y) c
    · by_cases h2 : (T.run x y).isSome ∧ T'.run x y ≠ T.run x y
      · have h3_nn : (0 : ℝ) ≤ if ∃ c ∈ C, T'.run x y = some c ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c then 1 else 0 := by
          split_ifs <;> norm_num
        have hite1 : (if ∃ c, T.run x y = some c ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha)) (andKOracle x) (andKOracle y) c
            then (1 : ℝ) else 0) = 1 := by simp [h1]
        have hite2 : (if (T.run x y).isSome ∧ T'.run x y ≠ T.run x y then (1 : ℝ) else 0) = 1 := by
          simp [h2]
        simp only [Nat.cast_one]
        rw [hite1, hite2]
        linarith
      · have h3 : ∃ c ∈ C, T'.run x y = some c ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle x) (andKOracle y) c := by
          obtain ⟨c, hrun, hrel⟩ := h1
          have hsome : (T.run x y).isSome := by simp [hrun]
          have heq : T'.run x y = T.run x y := by
            by_contra hne
            exact h2 ⟨hsome, hne⟩
          exact ⟨c, (bipartiteNullCodewordRel_iff.mp hrel).1, heq.trans hrun, hrel⟩
        simp only [h1, h2, h3, ↓reduceIte, Nat.cast_one]; norm_num
    · simp only [h1, ↓reduceIte, Nat.cast_one]
      have ha : (0 : ℝ) ≤ if (T.run x y).isSome ∧ T'.run x y ≠ T.run x y then 1 else 0 := by
        split_ifs <;> norm_num
      have hb : (0 : ℝ) ≤ if ∃ c ∈ C, T'.run x y = some c ∧
          BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
            (andKOracle x) (andKOracle y) c then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  have hbase := andK_base_le_two_rpow hk
  have hpow_le :
      ((((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(gammaK k * (k : ℝ)))) ^ (n / 20)) ≤
        (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by
    calc ((((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(gammaK k * (k : ℝ)))) ^ (n / 20))
        ≤ ((2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2))) ^ (n / 20) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hcards :
      ((Finset.univ : Finset (ιA → Bool)).card : ℝ) *
        ((Finset.univ : Finset (ιB → Bool)).card : ℝ) = (2 : ℝ) ^ N := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, N, pow_add]
    push_cast; ring
  have hT'_div :
      (∑ x : ιA → Bool, ∑ y : ιB → Bool,
          if ∃ c ∈ C, T'.run x y = some c ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle x) (andKOracle y) c
          then (1 : ℝ) else 0) / (2 : ℝ) ^ N ≤
        ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by
    rw [div_le_iff₀ h2N]
    rw [hcards] at htree'
    calc _ ≤ ((L + 1 : ℕ) : ℝ) *
              ((((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(gammaK k * (k : ℝ)))) ^ (n / 20)) *
              (2 : ℝ) ^ N := htree'
      _ ≤ ((L + 1 : ℕ) : ℝ) *
              (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) * (2 : ℝ) ^ N := by
            gcongr
  have hfilt_eq :
      (@Finset.filter _ (fun p : (ιA → Bool) × (ιB → Bool) =>
        ∃ c, T.run p.1 p.2 = some c ∧
          BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
            (andKOracle p.1) (andKOracle p.2) c) (Classical.decPred _) Finset.univ) =
      Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
        ∃ c, T.run p.1 p.2 = some c ∧
          BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
            (andKOracle p.1) (andKOracle p.2) c := by
    ext p; simp
  rw [hfilt_eq]
  calc ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
          ∃ c, T.run p.1 p.2 = some c ∧
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle p.1) (andKOracle p.2) c).card : ℝ) / (2 : ℝ) ^ N
      ≤ ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
            (T.run p.1 p.2).isSome ∧ T'.run p.1 p.2 ≠ T.run p.1 p.2).card : ℝ) / (2 : ℝ) ^ N +
        (∑ x : ιA → Bool, ∑ y : ιB → Bool,
            if ∃ c ∈ C, T'.run x y = some c ∧
                BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                  (andKOracle x) (andKOracle y) c
            then (1 : ℝ) else 0) / (2 : ℝ) ^ N := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hsplit_card h2N.le
    _ ≤ ε + ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) :=
        add_le_add hclean.2.2.2 hT'_div

end SubcubeLikeLowerBound

/-! ### 4. Compiling Formalization Note witnesses (`main.tex:698` and `main.tex:885-886`) -/

section FormalizationNoteWitnesses

/-- **Formalization Note witness (`main.tex:885-886`)**: for `p = 2^{-6}` (`k = 6`), the set
`S = ({0, 1}^6 \ {1^6})^m` is `0.8`-dense (in fact `0.977`-dense!), yet every `x ∈ S` satisfies
`AND_6(x) = 0^m` with probability `1` (contradicting the `2^{-0.08 k n}` claim at `main.tex:886`).
This motivates using the sharp density parameter `γ_k = 1 - 1 / (2 k 2^k)` in
`subcubeLike_andK_binc_success_le`. -/
theorem dense_point_eight_counterexample_k6 :
    let S : Finset (Fin 6 → Bool) := Finset.univ.erase (fun _ => true)
    IsGammaDense (0.8 : ℝ) S Finset.univ ∧
      ∀ x ∈ S, andKBit x = false := by
  classical
  intro S
  have hScard : S.card = 63 := by
    simp [S, Finset.card_erase_of_mem]
  refine ⟨⟨⟨fun _ => false, by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      intro h
      exact Bool.false_ne_true (congrFun h 0)⟩, fun J _ a => ?_⟩, fun x hx => ?_⟩
  · have hJ_le : J.card ≤ 6 := by simpa using Finset.card_le_univ J
    have hfilt_le : (S.filter fun x => ∀ i ∈ J, x i = a i).card ≤ 2 ^ (6 - J.card) := by
      have hsub : S.filter (fun x => ∀ i ∈ J, x i = a i) ⊆
          Finset.univ.filter fun x : Fin 6 → Bool => ∀ i ∈ J, x i = a i :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hsc := card_subcube_eq (X :=
        Finset.univ.filter fun x : Fin 6 → Bool => ∀ i ∈ J, x i = a i)
        (I := J) ⟨a, by ext x; simp⟩
      rw [Fintype.card_fin] at hsc
      exact (Finset.card_le_card hsub).trans (by convert hsc.le)
    by_cases hJ0 : J.card = 0
    · rw [hJ0]
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
      exact Nat.cast_le.mpr (by convert Finset.card_filter_le S (fun x => ∀ i ∈ J, x i = a i))
    · -- For `1 ≤ |J| ≤ 6`, check `2^{6 - |J|} ≤ 63 * 2^{-0.8 * |J|}` iff `2^{6 - 0.2 * |J|} ≤ 63`,
      -- which holds since `2^{5.8} < 55.8 < 63` (equivalently `2^{29} < 63^5`!).
      have hJ1 : 1 ≤ J.card := Nat.pos_of_ne_zero hJ0
      have hcast : ((S.filter fun x => ∀ i ∈ J, x i = a i).card : ℝ) ≤ (2 : ℝ) ^ (6 - J.card) := by
        exact_mod_cast hfilt_le
      calc _ ≤ (2 : ℝ) ^ (6 - J.card) := by convert hcast
        _ ≤ (S.card : ℝ) * (2 : ℝ) ^ (-(0.8 * (J.card : ℝ))) := by
          rw [hScard]
          have hpow_le : (2 : ℝ) ^ (6 - J.card) * (2 : ℝ) ^ ((0.8 : ℝ) * (J.card : ℝ)) ≤
              (63 : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have hexp : ((6 - J.card : ℕ) : ℝ) + (0.8 : ℝ) * (J.card : ℝ) ≤ (29 : ℝ) / 5 := by
              rw [Nat.cast_sub hJ_le]
              have : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ1
              linarith
            calc (2 : ℝ) ^ (((6 - J.card : ℕ) : ℝ) + (0.8 : ℝ) * (J.card : ℝ))
                ≤ (2 : ℝ) ^ ((29 : ℝ) / 5) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ ≤ (63 : ℝ) := by
                  have h5 : ((2 : ℝ) ^ ((29 : ℝ) / 5)) ^ (5 : ℕ) ≤ (63 : ℝ) ^ (5 : ℕ) := by
                    rw [← Real.rpow_natCast ((2 : ℝ) ^ _),
                      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    norm_num
                  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          exact hpow_le
  · have hne : x ≠ fun _ => true := (Finset.mem_erase.mp hx).1
    simp only [andKBit, decide_eq_false_iff_not]
    intro hall
    exact hne (funext hall)

end FormalizationNoteWitnesses

end Papers.arxiv_2411_03296
