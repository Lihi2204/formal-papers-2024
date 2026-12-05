module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_07026.Prelims
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Index Distributions `D_θ` and `D'_b` (Section 3.2)

This module formalizes the hard distribution `D_θ` for `biased-index(θ)` (`def:bias-index`),
the alternate de-correlated sampling distribution `D'_b`, and the four distributional claims
underpinning the biased-index entropy lower bound:
**Claim 3.7** (`clm:prob-sample-D1`), **Claim 3.8** (`clm:cD-two-same`),
**Observation 3.9** (`obs:ind-cond-M-T`), and **Claim 3.10** (`clm:entropy-large`).

## Main definitions

* `Papers.arxiv_2404_07026.balancedStrings`: the set `L_{n/2}` of balanced Boolean strings of
  length `n` with Hamming weight `n / 2`.
* `Papers.arxiv_2404_07026.biasedIndexDist`: the joint distribution `D_θ` of `(W, Y, ρ)`.
* `Papers.arxiv_2404_07026.biasedIndexAltDist`: the alternate distribution `D'_b` of `(T, Y, ρ)`.

## Main results

* `Papers.arxiv_2404_07026.biasedIndexDist_snd_apply`: **Claim 3.7** (`clm:prob-sample-D1`).
* `Papers.arxiv_2404_07026.biasedIndexAltDist_map_eq`: **Claim 3.8** (`clm:cD-two-same`).
* `Papers.arxiv_2404_07026.biasedIndexAltDist_indep_cond_T`: **Observation 3.9**
  (`obs:ind-cond-M-T`).
* `Papers.arxiv_2404_07026.biasedIndexAltDist_condEntropy_Y_given_T`: **Claim 3.10**
  (`clm:entropy-large`).
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

/-! ### Balanced strings `L_{n/2}` -/

/-- The support of a Boolean string `Y : Fin n → Bool` as a `Finset (Fin n)`. -/
def bitSupport {n : ℕ} (Y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => Y i = true

theorem mem_bitSupport_iff {n : ℕ} {Y : Fin n → Bool} {i : Fin n} :
    i ∈ bitSupport Y ↔ Y i = true := by
  simp [bitSupport]

theorem card_bitSupport_le {n : ℕ} (Y : Fin n → Bool) : (bitSupport Y).card ≤ n := by
  simpa [bitSupport, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => Y i = true)

/-- Indicator Boolean string of a `Finset (Fin n)`. -/
def indicatorString {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp] theorem bitSupport_indicatorString {n : ℕ} (S : Finset (Fin n)) :
    bitSupport (indicatorString S) = S := by
  ext i; simp [bitSupport, indicatorString]

@[simp] theorem indicatorString_bitSupport {n : ℕ} (Y : Fin n → Bool) :
    indicatorString (bitSupport Y) = Y := by
  funext i; cases h : Y i <;> simp [bitSupport, indicatorString, h]

theorem indicatorString_injective {n : ℕ} :
    Function.Injective (indicatorString (n := n)) :=
  Function.LeftInverse.injective bitSupport_indicatorString

/-- The set `L_{n/2}` of Boolean strings in `{0, 1}^n` with exactly `n / 2` ones. -/
def balancedStrings (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun Y => (bitSupport Y).card = n / 2

theorem mem_balancedStrings_iff {n : ℕ} {Y : Fin n → Bool} :
    Y ∈ balancedStrings n ↔ (bitSupport Y).card = n / 2 := by
  simp [balancedStrings]

theorem card_balancedStrings (n : ℕ) : (balancedStrings n).card = n.choose (n / 2) := by
  have hbij : (balancedStrings n).card =
      ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).card := by
    refine Finset.card_bij (fun Y _ => bitSupport Y) ?_ ?_ ?_
    · intro Y hY
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_balancedStrings_iff.mp hY)⟩
    · intro Y₁ _ Y₂ _ h
      rw [← indicatorString_bitSupport Y₁, ← indicatorString_bitSupport Y₂, h]
    · intro S hS
      refine ⟨indicatorString S, ?_, bitSupport_indicatorString S⟩
      rw [mem_balancedStrings_iff, bitSupport_indicatorString]
      exact (Finset.mem_powersetCard.mp hS).2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem balancedStrings_nonempty (n : ℕ) : (balancedStrings n).Nonempty := by
  rw [← Finset.card_pos, card_balancedStrings]
  exact Nat.choose_pos (Nat.div_le_self n 2)

/-- Pairs `(Y, ρ) ∈ L_{n/2} × Fin n` with `Y ρ = w`. -/
def balancedPairsWithBit (n : ℕ) (w : Bool) : Finset ((Fin n → Bool) × Fin n) :=
  (balancedStrings n ×ˢ Finset.univ).filter fun p => p.1 p.2 = w

theorem mem_balancedPairsWithBit_iff {n : ℕ} {w : Bool} {p : (Fin n → Bool) × Fin n} :
    p ∈ balancedPairsWithBit n w ↔ p.1 ∈ balancedStrings n ∧ p.1 p.2 = w := by
  simp [balancedPairsWithBit]

theorem card_balancedPairsWithBit {n : ℕ} (heven : Even n) (w : Bool) :
    (balancedPairsWithBit n w).card = (n / 2) * n.choose (n / 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := balancedPairsWithBit (m + m) w) (t := balancedStrings (m + m))
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  rw [hpart]
  have hfib : ∀ Y ∈ balancedStrings (m + m),
      ((balancedPairsWithBit (m + m) w).filter fun p => p.1 = Y).card = m := by
    intro Y hY
    have hYcard : (bitSupport Y).card = m := by
      simpa [hdiv] using mem_balancedStrings_iff.mp hY
    have hbij : ((balancedPairsWithBit (m + m) w).filter fun p => p.1 = Y).card =
        (Finset.univ.filter fun ρ : Fin (m + m) => Y ρ = w).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, balancedPairsWithBit, Finset.mem_product, Finset.mem_univ,
          and_true, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro ρ hρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        exact ⟨(Y, ρ), by simp [balancedPairsWithBit, hY, hρ], rfl⟩
    rw [hbij]
    cases w
    · have hcomp : (Finset.univ.filter fun ρ : Fin (m + m) => Y ρ = false) = (bitSupport Y)ᶜ := by
        ext ρ; cases h : Y ρ <;> simp [bitSupport, h]
      rw [hcomp, Finset.card_compl, Fintype.card_fin, hYcard]
      omega
    · exact hYcard
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, card_balancedStrings, hdiv,
    mul_comm]

theorem balancedPairsWithBit_nonempty {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (w : Bool) :
    (balancedPairsWithBit n w).Nonempty := by
  rw [← Finset.card_pos, card_balancedPairsWithBit heven w]
  exact Nat.mul_pos (by omega) (Nat.choose_pos (Nat.div_le_self n 2))

/-! ### Distribution `D_θ` (`def:bias-index`) and Claim 3.7 (`clm:prob-sample-D1`) -/

/-- Convert `θ ∈ [-1/2, 1/2]` to the coin bias `1/2 + θ ∈ [0, 1]`. -/
noncomputable def biasToUnitInterval (θ : ℝ) (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2) : I :=
  ⟨1 / 2 + θ, by linarith, by linarith⟩

@[simp] theorem biasToUnitInterval_coe (θ : ℝ) (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (biasToUnitInterval θ hθ0 hθ1 : ℝ) = 1 / 2 + θ := by
  rfl

/-- Distribution `D_θ` of `(W, Y, ρ)` in `biased-index(θ)` (`lb.tex:224-228`):
sample `W ~ Bernoulli(1/2 + θ)`, then sample `(Y, ρ)` uniformly from `L_{n/2} × [n]`
conditioned on `Y(ρ) = W`. -/
noncomputable def biasedIndexDist (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (θ : ℝ) (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    PMF (Bool × (Fin n → Bool) × Fin n) :=
  (coin (biasToUnitInterval θ hθ0 hθ1)).bind fun w =>
    (uniformOfFinset (balancedPairsWithBit n w) (balancedPairsWithBit_nonempty hn heven w)).map
      fun p => (w, p)

theorem biasedIndexDist_bind {n : ℕ} {γ : Type*} (hn : 2 ≤ n) (heven : Even n)
    {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (f : Bool × (Fin n → Bool) × Fin n → PMF γ) :
    (biasedIndexDist n hn heven θ hθ0 hθ1).bind f =
      (coin (biasToUnitInterval θ hθ0 hθ1)).bind fun w =>
        (uniformOfFinset (balancedPairsWithBit n w)
          (balancedPairsWithBit_nonempty hn heven w)).bind fun p => f (w, p) := by
  simp [biasedIndexDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]

theorem biasedIndexDist_map_fst {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (biasedIndexDist n hn heven θ hθ0 hθ1).map Prod.fst =
      coin (biasToUnitInterval θ hθ0 hθ1) := by
  simp only [biasedIndexDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : ∀ a : Bool,
      (uniformOfFinset (balancedPairsWithBit n a)
        (balancedPairsWithBit_nonempty hn heven a)).map (fun _ => a) = PMF.pure a :=
    fun a => PMF.map_const _ a
  simp_rw [hconst, PMF.bind_pure]

theorem biasedIndexDist_apply {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (w : Bool) (Y : Fin n → Bool) (ρ : Fin n) :
    biasedIndexDist n hn heven θ hθ0 hθ1 (w, (Y, ρ)) =
      if Y ∈ balancedStrings n ∧ Y ρ = w then
        coin (biasToUnitInterval θ hθ0 hθ1) w * (((n / 2) * n.choose (n / 2) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  simp only [biasedIndexDist, PMF.bind_apply, PMF.map_apply]
  rw [tsum_fintype, Finset.sum_eq_single w]
  · rw [tsum_fintype, Finset.sum_eq_single (Y, ρ)]
    · simp only [↓reduceIte]
      rw [uniformOfFinset_apply, card_balancedPairsWithBit heven w]
      simp only [balancedPairsWithBit, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, Nat.cast_mul]
      split_ifs <;> simp
    · intro p _ hp
      simp [show ¬((w, (Y, ρ)) = (w, p)) from fun h => hp (Prod.mk.inj h).2.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro w' _ hw'
    refine mul_eq_zero_of_right _ ?_
    rw [tsum_fintype]
    exact Finset.sum_eq_zero fun a _ => by
      simp [show ¬((w, (Y, ρ)) = (w', a)) from fun h => hw' (Prod.mk.inj h).1.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mem_support_biasedIndexDist {n : ℕ} {hn : 2 ≤ n} {heven : Even n}
    {θ : ℝ} {hθ0 : -1 / 2 ≤ θ} {hθ1 : θ ≤ 1 / 2}
    {x : Bool × (Fin n → Bool) × Fin n}
    (hx : x ∈ (biasedIndexDist n hn heven θ hθ0 hθ1).support) :
    x.2.1 ∈ balancedStrings n ∧ x.2.1 x.2.2 = x.1 := by
  rcases x with ⟨w, Y, ρ⟩
  rw [PMF.mem_support_iff, biasedIndexDist_apply] at hx
  by_contra h
  simp [h] at hx

/-- **Claim 3.7** (`clm:prob-sample-D1`, `lb.tex:252-260`): in `D_θ`, for every
`(Y, ρ) ∈ L_{n/2} × Fin n`,
`Pr[Y, ρ] = (1 + 2θ) / (n * C(n, n/2))` when `Y ρ = true`, and
`Pr[Y, ρ] = (1 - 2θ) / (n * C(n, n/2))` when `Y ρ = false`. -/
theorem biasedIndexDist_snd_apply {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    {Y : Fin n → Bool} (hY : Y ∈ balancedStrings n) (ρ : Fin n) :
    (((biasedIndexDist n hn heven θ hθ0 hθ1).map Prod.snd) (Y, ρ)).toReal =
      if Y ρ = true then (1 + 2 * θ) / ((n : ℝ) * (n.choose (n / 2) : ℝ))
      else (1 - 2 * θ) / ((n : ℝ) * (n.choose (n / 2) : ℝ)) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Y ρ)]
  · rw [Finset.sum_eq_single (Y, ρ)]
    · simp only [↓reduceIte, biasedIndexDist_apply, hY, and_self, ENNReal.toReal_mul,
        coin_apply_toReal, biasToUnitInterval, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Nat.cast_mul]
      obtain ⟨m, rfl⟩ := heven
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv]
      cases hYr : Y ρ <;> simp only [↓reduceIte, Bool.false_eq_true]
      · push_cast; field_simp; ring
      · push_cast; field_simp; ring
    · intro p _ hp
      simp [Ne.symm hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro w _ hw
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : (Y, ρ) = p
    · subst hp
      simp [biasedIndexDist_apply, hY, Ne.symm hw]
    · simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Marginal of `Y` under `D_θ` is uniform on `L_{n/2}` (independent of `θ`). -/
theorem biasedIndexDist_map_Y {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (biasedIndexDist n hn heven θ hθ0 hθ1).map (fun x => x.2.1) =
      uniformOfFinset (balancedStrings n) (balancedStrings_nonempty n) := by
  ext Y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hcomp : (biasedIndexDist n hn heven θ hθ0 hθ1).map (fun x => x.2.1) =
      ((biasedIndexDist n hn heven θ hθ0 hθ1).map Prod.snd).map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single Y]
  · rw [ENNReal.toReal_sum (fun _ _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    by_cases hY : Y ∈ balancedStrings n
    · simp only [↓reduceIte, uniformOfFinset_apply, hY, card_balancedStrings, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      simp_rw [biasedIndexDist_snd_apply hn heven hθ0 hθ1 hY]
      obtain ⟨m, rfl⟩ := heven
      have hdiv : (m + m) / 2 = m := by omega
      have hYcard : (bitSupport Y).card = m := by simpa [hdiv] using mem_balancedStrings_iff.mp hY
      have hcomp_card : (Finset.univ.filter fun ρ : Fin (m + m) => ¬Y ρ = true).card = m := by
        have : (Finset.univ.filter fun ρ : Fin (m + m) => ¬Y ρ = true) = (bitSupport Y)ᶜ := by
          ext ρ; simp [bitSupport]
        rw [this, Finset.card_compl, Fintype.card_fin, hYcard]; omega
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hYcard' : (Finset.univ.filter fun ρ : Fin (m + m) => Y ρ = true).card = m := hYcard
      rw [hYcard', hcomp_card, hdiv]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hc_ne : ((m + m).choose m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m ≤ m + m)).ne'
      push_cast
      field_simp
      ring
    · simp only [uniformOfFinset_apply, hY, ↓reduceIte, ENNReal.toReal_zero]
      refine Finset.sum_eq_zero fun ρ _ => ?_
      have h0 : ((biasedIndexDist n hn heven θ hθ0 hθ1).map Prod.snd) (Y, ρ) = 0 := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : (Y, ρ) = p
        · subst hp; simp [biasedIndexDist_apply, hY]
        · simp [hp]
      simp [h0]
  · intro Y' _ hY'
    exact Finset.sum_eq_zero fun ρ _ => by simp [Ne.symm hY']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Alternate distribution `D'_b` for integer `b ∈ [n / 2, n]` -/

/-- Nonemptiness of `(Finset.univ : Finset (Fin n)).powersetCard b` for `b ≤ n`. -/
theorem powersetCard_univ_nonempty {n b : ℕ} (hb : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).powersetCard b).Nonempty := by
  rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos hb

/-- Conditional distribution of `(Y, ρ)` given a fixed `b`-subset `T ⊆ Fin n`: sample `S ⊆ T`
of size `n / 2` uniformly (setting `Y = indicatorString S`) and independently sample `ρ ∈ T`
uniformly (`lb.tex:237-240`). -/
noncomputable def biasedIndexAltCond (n : ℕ) (T : Finset (Fin n)) (hT_lo : n / 2 ≤ T.card)
    (hT_pos : 0 < T.card) : PMF ((Fin n → Bool) × Fin n) :=
  (uniformOfFinset (T.powersetCard (n / 2)) (by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hT_lo)).bind fun S =>
    (uniformOfFinset T (Finset.card_pos.mp hT_pos)).map fun ρ => (indicatorString S, ρ)

/-- Alternate distribution `D'_b` of `(T, Y, ρ)` for integer `b` with `n / 2 ≤ b ≤ n`
(`lb.tex:233-240`). -/
noncomputable def biasedIndexAltDist (n b : ℕ) (hn : 2 ≤ n) (hb_lo : n / 2 ≤ b) (hb_hi : b ≤ n) :
    PMF (Finset (Fin n) × (Fin n → Bool) × Fin n) :=
  (uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard b)
    (powersetCard_univ_nonempty hb_hi)).bind fun T =>
    if hT : T.card = b then
      (biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map fun p => (T, p)
    else PMF.pure (T, (fun _ => false, ⟨0, by omega⟩))

theorem biasedIndexAltCond_map_snd {n : ℕ} (T : Finset (Fin n)) (hT_lo : n / 2 ≤ T.card)
    (hT_pos : 0 < T.card) :
    (biasedIndexAltCond n T hT_lo hT_pos).map Prod.snd =
      uniformOfFinset T (Finset.card_pos.mp hT_pos) := by
  simp [biasedIndexAltCond, PMF.map_bind, PMF.map_comp, Function.comp_def,
    show (fun x : Fin n => x) = id from rfl, PMF.map_id]

theorem biasedIndexAltDist_map {n b : ℕ} {γ : Type*} (hn : 2 ≤ n) (hb_lo : n / 2 ≤ b)
    (hb_hi : b ≤ n) (f : Finset (Fin n) × (Fin n → Bool) × Fin n → γ) :
    (biasedIndexAltDist n b hn hb_lo hb_hi).map f =
      (uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard b)
        (powersetCard_univ_nonempty hb_hi)).bind fun T =>
        (if hT : T.card = b then
          biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))
        else PMF.pure (fun _ => false, ⟨0, by omega⟩)).map fun p => f (T, p) := by
  simp only [biasedIndexAltDist, PMF.map_bind]
  congr 1; funext T
  split_ifs <;> simp [PMF.map_comp, Function.comp_def]

theorem biasedIndexAltCond_apply {n : ℕ} (T : Finset (Fin n)) (hT_lo : n / 2 ≤ T.card)
    (hT_pos : 0 < T.card) (Y : Fin n → Bool) (ρ : Fin n) :
    biasedIndexAltCond n T hT_lo hT_pos (Y, ρ) =
      if bitSupport Y ⊆ T ∧ (bitSupport Y).card = n / 2 ∧ ρ ∈ T then
        ((T.card.choose (n / 2) : ℝ≥0∞)⁻¹) * ((T.card : ℝ≥0∞)⁻¹)
      else 0 := by
  simp only [biasedIndexAltCond, PMF.bind_apply, PMF.map_apply]
  rw [tsum_fintype, Finset.sum_eq_single (bitSupport Y)]
  · rw [tsum_fintype, Finset.sum_eq_single ρ]
    · simp only [indicatorString_bitSupport, ↓reduceIte, uniformOfFinset_apply,
        Finset.mem_powersetCard, Finset.card_powersetCard]
      by_cases h1 : bitSupport Y ⊆ T ∧ (bitSupport Y).card = n / 2
      · by_cases h2 : ρ ∈ T
        · simp [h1.1, h1.2, h2]
        · simp [h1.1, h1.2, h2]
      · simp only [h1, ↓reduceIte, zero_mul]
        have hnot : ¬(bitSupport Y ⊆ T ∧ (bitSupport Y).card = n / 2 ∧ ρ ∈ T) :=
          fun h => h1 ⟨h.1, h.2.1⟩
        simp [hnot]
    · intro ρ' _ hρ'
      simp [indicatorString_bitSupport, Ne.symm hρ']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro S _ hS
    refine mul_eq_zero_of_right _ ?_
    rw [tsum_fintype]
    exact Finset.sum_eq_zero fun a _ => by
      simp [show ¬((Y, ρ) = (indicatorString S, a)) from fun h => by
        have hY := (Prod.mk.inj h).1
        apply hS
        rw [hY, bitSupport_indicatorString]]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Observation 3.9** (`obs:ind-cond-M-T`, `lb.tex:313-318`): conditioned on `T`, `Y` (and hence
`(Y, M)` for any deterministic message `M = msg Y`) is independent of `ρ`, and `ρ` is uniform on
`T`. -/
theorem biasedIndexAltDist_indep_cond_T {n b : ℕ} (T : Finset (Fin n)) (hT : T.card = b)
    (hn : 2 ≤ n) (hb_lo : n / 2 ≤ b) :
    AreIndep (biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))) := by
  have h1 : biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega)) =
      ((uniformOfFinset (T.powersetCard (n / 2)) (by
        rw [← Finset.card_pos, Finset.card_powersetCard]
        exact Nat.choose_pos (hT.symm ▸ hb_lo))).map indicatorString).bind fun Y =>
        (uniformOfFinset T (Finset.card_pos.mp (hT.symm ▸ (by omega)))).map fun ρ => (Y, ρ) := by
    simp [biasedIndexAltCond, PMF.bind_map, Function.comp_def]
  rw [areIndep_iff]
  intro Y ρ
  rw [h1]
  have hfst : (((uniformOfFinset (T.powersetCard (n / 2)) (by
        rw [← Finset.card_pos, Finset.card_powersetCard]
        exact Nat.choose_pos (hT.symm ▸ hb_lo))).map indicatorString).bind fun Y =>
        (uniformOfFinset T (Finset.card_pos.mp (hT.symm ▸ (by omega)))).map fun ρ => (Y, ρ)).map
      Prod.fst =
      (uniformOfFinset (T.powersetCard (n / 2)) (by
        rw [← Finset.card_pos, Finset.card_powersetCard]
        exact Nat.choose_pos (hT.symm ▸ hb_lo))).map indicatorString := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hconst : ∀ Y : Fin n → Bool,
        (uniformOfFinset T (Finset.card_pos.mp (hT.symm ▸ (by omega)))).map
          (fun _ => Y) = PMF.pure Y :=
      fun Y => PMF.map_const _ Y
    simp_rw [hconst, PMF.bind_pure]
  have hsnd : (((uniformOfFinset (T.powersetCard (n / 2)) (by
        rw [← Finset.card_pos, Finset.card_powersetCard]
        exact Nat.choose_pos (hT.symm ▸ hb_lo))).map indicatorString).bind fun Y =>
        (uniformOfFinset T (Finset.card_pos.mp (hT.symm ▸ (by omega)))).map fun ρ => (Y, ρ)).map
      Prod.snd =
      uniformOfFinset T (Finset.card_pos.mp (hT.symm ▸ (by omega))) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun x : Fin n => x) = id from rfl, PMF.map_id]
  rw [hfst, hsnd, bind_map_prodMk_apply]

/-- Number of `b`-subsets `T ⊆ Fin n` containing a fixed `r`-subset `A` equals
`(n - r).choose (b - r)`. -/
private theorem card_powersetCard_superset {n b : ℕ} (A : Finset (Fin n)) (hAb : A.card ≤ b) :
    (((Finset.univ : Finset (Fin n)).powersetCard b).filter fun T => A ⊆ T).card =
      (n - A.card).choose (b - A.card) := by
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard b).filter fun T => A ⊆ T).card =
      ((Aᶜ : Finset (Fin n)).powersetCard (b - A.card)).card := by
    refine Finset.card_bij (fun T _ => T \ A) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff] at hx
        exact Finset.mem_compl.mpr hx.2
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2, hT.1]
    · intro T₁ hT₁ T₂ hT₂ h
      simp only [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, h]
    · intro R hR
      rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRcard⟩
      have hdisj : Disjoint R A := by
        rw [Finset.disjoint_left]
        intro x hx
        exact Finset.mem_compl.mp (hRsub hx)
      refine ⟨R ∪ A, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hRcard, Nat.sub_add_cancel hAb],
          Finset.subset_union_right⟩
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

/-- **Claim 3.8** (`clm:cD-two-same`, `lb.tex:272-310`): pushing `(T, Y, ρ) ↦ (Y ρ, Y, ρ)` under
`D'_b` yields `D_{θ_b}` with `θ_b = n / (2 b) - 1 / 2` (so `1 / 2 + θ_b = n / (2 b)`). -/
theorem biasedIndexAltDist_map_eq {n b : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (hb_lo : n / 2 ≤ b) (hb_hi : b ≤ n) :
    (biasedIndexAltDist n b hn hb_lo hb_hi).map (fun x => (x.2.1 x.2.2, x.2)) =
      biasedIndexDist n hn heven ((n : ℝ) / (2 * (b : ℝ)) - 1 / 2)
        (by
          have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
          have : (0 : ℝ) ≤ (n : ℝ) / (2 * (b : ℝ)) := by positivity
          linarith)
        (by
          have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
          have hle : (n : ℝ) ≤ 2 * (b : ℝ) := by
            have : n ≤ 2 * b := by
              rcases heven with ⟨m, hm⟩
              omega
            exact_mod_cast this
          have : (n : ℝ) / (2 * (b : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hle
          linarith) := by
  classical
  have h_ex : ∃ m, n = m + m := heven
  obtain ⟨m, hm_eq⟩ := h_ex
  subst hm_eq
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have hbm : m ≤ b := by omega
  have hb2m : b ≤ m + m := hb_hi
  set θb : ℝ := ((m + m : ℕ) : ℝ) / (2 * (b : ℝ)) - 1 / 2
  have hθ0 : -1 / 2 ≤ θb := by
    have : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ) / (2 * (b : ℝ)) := by positivity
    dsimp only [θb]; linarith
  have hθ1 : θb ≤ 1 / 2 := by
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hle : ((m + m : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
      have : (m : ℝ) ≤ b := by exact_mod_cast hbm
      push_cast; linarith
    have : ((m + m : ℕ) : ℝ) / (2 * (b : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hle
    dsimp only [θb]; linarith
  ext ⟨w, Y, ρ⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [biasedIndexDist_apply, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  -- Simplify LHS to a sum over `T ∈ powersetCard b`.
  have hlhs :
      ∑ T : Finset (Fin (m + m)), ∑ p : (Fin (m + m) → Bool) × Fin (m + m),
        (if (w, (Y, ρ)) = (p.1 p.2, p) then
          biasedIndexAltDist (m + m) b hn hb_lo hb_hi (T, p) else 0) =
      if Y ∈ balancedStrings (m + m) ∧ Y ρ = w then
        ((((Finset.univ : Finset (Fin (m + m))).powersetCard b).filter
            fun T => bitSupport Y ⊆ T ∧ ρ ∈ T).card : ℝ≥0∞) *
          (((m + m).choose b : ℝ≥0∞)⁻¹ * ((b.choose m : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹))
      else 0 := by
    have hinner (T : Finset (Fin (m + m))) :
        ∑ p : (Fin (m + m) → Bool) × Fin (m + m),
          (if (w, (Y, ρ)) = (p.1 p.2, p) then
            biasedIndexAltDist (m + m) b hn hb_lo hb_hi (T, p) else 0) =
        if Y ρ = w then biasedIndexAltDist (m + m) b hn hb_lo hb_hi (T, (Y, ρ)) else 0 := by
      rw [Finset.sum_eq_single (Y, ρ)]
      · by_cases hYr : Y ρ = w
        · simp [hYr]
        · simp [hYr, Ne.symm hYr]
      · intro p _ hp
        simp [show ¬((w, (Y, ρ)) = (p.1 p.2, p)) from fun h => hp (Prod.mk.inj h).2.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    by_cases hYr : Y ρ = w
    · simp only [hYr, ↓reduceIte, and_true]
      have hterm (T : Finset (Fin (m + m))) :
          biasedIndexAltDist (m + m) b hn hb_lo hb_hi (T, (Y, ρ)) =
          if T ∈ (Finset.univ : Finset (Fin (m + m))).powersetCard b ∧
              bitSupport Y ⊆ T ∧ (bitSupport Y).card = m ∧ ρ ∈ T then
            ((m + m).choose b : ℝ≥0∞)⁻¹ * ((b.choose m : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹)
          else 0 := by
        simp only [biasedIndexAltDist, PMF.bind_apply]
        rw [tsum_fintype, Finset.sum_eq_single T]
        · by_cases hT : T ∈ (Finset.univ : Finset (Fin (m + m))).powersetCard b
          · have hTcard : T.card = b := (Finset.mem_powersetCard.mp hT).2
            simp only [hTcard, ↓reduceDIte, uniformOfFinset_apply, hT, ↓reduceIte,
              Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, PMF.map_apply]
            rw [tsum_fintype, Finset.sum_eq_single (Y, ρ)]
            · simp only [↓reduceIte, biasedIndexAltCond_apply, hTcard, hdiv, true_and]
              split_ifs <;> simp
            · intro p _ hp
              simp [show ¬((T, (Y, ρ)) = (T, p)) from fun h => hp (Prod.mk.inj h).2.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [uniformOfFinset_apply, hT, ↓reduceIte, zero_mul, false_and]
        · intro T' _ hT'
          have h0 : (if hT : T'.card = b then
              (biasedIndexAltCond (m + m) T' (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map
                fun p => (T', p)
            else PMF.pure (T', (fun _ => false, ⟨0, by omega⟩))) (T, (Y, ρ)) = 0 := by
            split_ifs
            · rw [PMF.map_apply, tsum_fintype]
              exact Finset.sum_eq_zero fun p _ => by
                simp [show ¬((T, (Y, ρ)) = (T', p)) from fun h => hT' (Prod.mk.inj h).1.symm]
            · simp [PMF.pure_apply, show ¬((T, (Y, ρ)) = (T', _)) from fun h =>
                hT' (Prod.mk.inj h).1.symm]
          rw [h0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      by_cases hY : Y ∈ balancedStrings (m + m)
      · have hYc : (bitSupport Y).card = m := by simpa [hdiv] using mem_balancedStrings_iff.mp hY
        simp only [hY, hYc, true_and, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        refine congrArg (fun s : Finset (Finset (Fin (m + m))) => (s.card : ℝ≥0∞) * _) ?_
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · have hYc : (bitSupport Y).card ≠ m := by
          intro hc; exact hY (mem_balancedStrings_iff.mpr (by rw [hdiv]; exact hc))
        simp only [hY, hYc, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
    · simp [hYr]
  dsimp only
  refine Eq.trans (congrArg ENNReal.toReal (Eq.trans ?_ hlhs)) ?_
  · refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> rfl
  by_cases hcond : Y ∈ balancedStrings (m + m) ∧ Y ρ = w
  · rcases hcond with ⟨hY, hYr⟩
    have hYc : (bitSupport Y).card = m := by simpa [hdiv] using mem_balancedStrings_iff.mp hY
    simp only [hY, hYr, and_self, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, coin_apply_toReal, biasToUnitInterval, hdiv]
    -- Compare counts in the two cases `w = true` (`ρ ∈ bitSupport Y`) and `w = false`.
    have hchoose_mul : (m + m).choose b * b.choose m = (m + m).choose m * m.choose (b - m) := by
      have h := Nat.choose_mul (n := m + m) (k := b) (s := m) hbm
      simpa [show m + m - m = m by omega] using h
    have hchoose_mul_r : ((m + m).choose b : ℝ) * (b.choose m : ℝ) =
        ((m + m).choose m : ℝ) * (m.choose (b - m) : ℝ) := by exact_mod_cast hchoose_mul
    have hm_pos : (0 : ℝ) < m := by positivity
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hcm_pos : (0 : ℝ) < (m + m).choose m := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ m + m)
    have hcb_pos : (0 : ℝ) < (m + m).choose b := by exact_mod_cast Nat.choose_pos hb2m
    have hcbm_pos : (0 : ℝ) < b.choose m := by exact_mod_cast Nat.choose_pos hbm
    have hcmbm_pos : (0 : ℝ) < m.choose (b - m) := by
      exact_mod_cast Nat.choose_pos (by omega : b - m ≤ m)
    cases w
    · -- `w = false`, so `ρ ∉ bitSupport Y` and `(insert ρ (bitSupport Y)).card = m + 1`.
      have hnotmem : ρ ∉ bitSupport Y := by simp [bitSupport, hYr]
      have hfilt :
          ((Finset.univ : Finset (Fin (m + m))).powersetCard b).filter
            (fun T => bitSupport Y ⊆ T ∧ ρ ∈ T) =
          ((Finset.univ : Finset (Fin (m + m))).powersetCard b).filter
            (fun T => insert ρ (bitSupport Y) ⊆ T) := by
        ext T; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
      rw [hfilt]
      have hcard_ins : (insert ρ (bitSupport Y)).card = m + 1 := by
        rw [Finset.card_insert_of_notMem hnotmem, hYc]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
      by_cases hbm_eq : b = m
      · subst hbm_eq
        have hemp : (((Finset.univ : Finset (Fin (b + b))).powersetCard b).filter
            fun T => insert ρ (bitSupport Y) ⊆ T) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro T hT
          simp only [Finset.mem_filter] at hT
          have hTc : T.card = b := (Finset.mem_powersetCard.mp hT.1).2
          have hle := Finset.card_le_card hT.2
          rw [hcard_ins, hTc] at hle
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
        push_cast; field_simp; ring
      · have hbm_lt : m + 1 ≤ b := by omega
        rw [card_powersetCard_superset (insert ρ (bitSupport Y)) (by omega), hcard_ins]
        have hsub1 : m + m - (m + 1) = m - 1 := by omega
        rw [hsub1]
        have habsorb : (b - m) * m.choose (b - m) = m * (m - 1).choose (b - (m + 1)) := by
          cases hm' : m with
          | zero => omega
          | succ m' =>
            cases hd : b - (m' + 1) with
            | zero => omega
            | succ d' =>
              have h := Nat.add_one_mul_choose_eq m' d'
              have hsub2 : b - (m' + 1 + 1) = d' := by omega
              rw [hsub2, Nat.add_sub_cancel]
              simpa [mul_comm] using h.symm
        have habsorb_r : ((b - m : ℕ) : ℝ) * (m.choose (b - m) : ℝ) =
            (m : ℝ) * ((m - 1).choose (b - (m + 1)) : ℝ) := by exact_mod_cast habsorb
        rw [Nat.cast_sub hbm] at habsorb_r
        have hθ_simp : 1 - (1 / 2 + θb) = ((b : ℝ) - (m : ℝ)) / (b : ℝ) := by
          dsimp only [θb]; push_cast; field_simp; ring
        rw [hθ_simp]
        have hratio : ((m - 1).choose (b - (m + 1)) : ℝ) =
            ((b : ℝ) - (m : ℝ)) / (m : ℝ) * (m.choose (b - m) : ℝ) := by
          field_simp; linarith
        rw [hratio]
        have hcb_eq : ((m + m).choose b : ℝ)⁻¹ * ((b.choose m : ℝ)⁻¹) =
            ((m + m).choose m : ℝ)⁻¹ * ((m.choose (b - m) : ℝ)⁻¹) := by
          rw [← mul_inv, ← mul_inv, hchoose_mul_r]
        have hrearr :
            ((b : ℝ) - (m : ℝ)) / (m : ℝ) * (m.choose (b - m) : ℝ) *
              (((m + m).choose b : ℝ)⁻¹ * ((b.choose m : ℝ)⁻¹ * (b : ℝ)⁻¹)) =
            (((m + m).choose b : ℝ)⁻¹ * (b.choose m : ℝ)⁻¹) *
              (((b : ℝ) - (m : ℝ)) / (m : ℝ) * (m.choose (b - m) : ℝ) * (b : ℝ)⁻¹) := by ring
        rw [hrearr, hcb_eq]
        field_simp
    · -- `w = true`, so `ρ ∈ bitSupport Y`.
      have hmem : ρ ∈ bitSupport Y := by simp [bitSupport, hYr]
      have hfilt :
          ((Finset.univ : Finset (Fin (m + m))).powersetCard b).filter
            (fun T => bitSupport Y ⊆ T ∧ ρ ∈ T) =
          ((Finset.univ : Finset (Fin (m + m))).powersetCard b).filter
            (fun T => bitSupport Y ⊆ T) := by
        ext T; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2 hmem⟩⟩
      rw [hfilt, card_powersetCard_superset (bitSupport Y) (by omega), hYc,
        show m + m - m = m by omega]
      simp only [↓reduceIte, Nat.cast_mul]
      have hθ_simp : 1 / 2 + θb = (m : ℝ) / (b : ℝ) := by
        dsimp only [θb]; push_cast; field_simp; ring
      rw [hθ_simp]
      have hcb_eq : ((m + m).choose b : ℝ)⁻¹ * ((b.choose m : ℝ)⁻¹) =
          ((m + m).choose m : ℝ)⁻¹ * ((m.choose (b - m) : ℝ)⁻¹) := by
        rw [← mul_inv, ← mul_inv, hchoose_mul_r]
      have hrearr :
          (m.choose (b - m) : ℝ) *
            (((m + m).choose b : ℝ)⁻¹ * ((b.choose m : ℝ)⁻¹ * (b : ℝ)⁻¹)) =
          (((m + m).choose b : ℝ)⁻¹ * (b.choose m : ℝ)⁻¹) *
            ((m.choose (b - m) : ℝ) * (b : ℝ)⁻¹) := by ring
      rw [hrearr, hcb_eq]
      field_simp
  · simp [hcond]

/-! ### Conditional entropy lower bound (`clm:entropy-large` & augmented chain rule) -/

/-- For any fixed `b`-subset `T` (`n / 2 ≤ b ≤ n`), `H(Y | T = T) = log₂ C(b, n / 2)`. -/
theorem entropy_biasedIndexAltCond_fst {n b : ℕ} (T : Finset (Fin n)) (hT : T.card = b)
    (hn : 2 ≤ n) (hb_lo : n / 2 ≤ b) :
    entropy ((biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map Prod.fst) =
      Real.logb 2 (b.choose (n / 2)) := by
  have hmap :
      (biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map Prod.fst =
      (uniformOfFinset (T.powersetCard (n / 2)) (by
        rw [← Finset.card_pos, Finset.card_powersetCard]
        exact Nat.choose_pos (hT.symm ▸ hb_lo))).map indicatorString := by
    simp only [biasedIndexAltCond, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hconst : ∀ a : Finset (Fin n),
        (uniformOfFinset T (Finset.card_pos.mp (hT.symm ▸ (by omega)))).map
          (fun _ => indicatorString a) = PMF.pure (indicatorString a) :=
      fun a => PMF.map_const _ (indicatorString a)
    simp_rw [hconst]
    rfl
  rw [hmap, entropy_map_of_injective _ indicatorString_injective, entropy_uniformOfFinset,
    Finset.card_powersetCard, hT]

/-- **Claim 3.10** (`clm:entropy-large`, `lb.tex:322-340`): for even `n ≥ 2` and `n / 2 ≤ b ≤ n`,
`H(Y | T) = log₂ C(b, n / 2)`, and this satisfies
`H(Y | T) ≥ b * H₂((n / 2) / b) - (1 / 2) * log₂(2 n)`
(and hence `≥ b * H₂((n / 2) / b) - 2 log₂ n`). -/
theorem biasedIndexAltDist_condEntropy_Y_given_T {n b : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (hb_lo : n / 2 ≤ b) (hb_hi : b ≤ n) :
    conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => (x.1, x.2.1)) =
        Real.logb 2 (b.choose (n / 2)) ∧
      (b : ℝ) * binEntropyBits (((n / 2 : ℕ) : ℝ) / (b : ℝ)) - (1 / 2) * Real.logb 2 (2 * n) ≤
        Real.logb 2 (b.choose (n / 2)) := by
  have hce :
      conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => (x.1, x.2.1)) =
        Real.logb 2 (b.choose (n / 2)) := by
    have hmap :
        (biasedIndexAltDist n b hn hb_lo hb_hi).map (fun x => (x.1, x.2.1)) =
        (uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard b)
          (powersetCard_univ_nonempty hb_hi)).bind fun T =>
          (if hT : T.card = b then
            (biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map Prod.fst
          else PMF.pure (fun _ => false)).map (T, ·) := by
      simp only [biasedIndexAltDist, PMF.map_bind]
      congr 1; funext T
      split_ifs <;> simp [PMF.map_comp, Function.comp_def]
    rw [hmap, conditionalEntropy_bind_pair]
    have hterm (T : Finset (Fin n)) :
        (uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard b)
            (powersetCard_univ_nonempty hb_hi) T).toReal *
          entropy (if hT : T.card = b then
            (biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map Prod.fst
          else PMF.pure (fun _ => false)) =
        (uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard b)
            (powersetCard_univ_nonempty hb_hi) T).toReal *
          Real.logb 2 (b.choose (n / 2)) := by
      by_cases hT : T ∈ (Finset.univ : Finset (Fin n)).powersetCard b
      · have hTc : T.card = b := (Finset.mem_powersetCard.mp hT).2
        simp only [hTc, ↓reduceDIte, entropy_biasedIndexAltCond_fst T hTc hn hb_lo]
      · simp [uniformOfFinset_apply, hT]
    simp_rw [hterm]
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  refine ⟨hce, ?_⟩
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  by_cases hbm : b = m
  · subst hbm
    have h1 : (b : ℝ) / (b : ℝ) = 1 := div_self (by exact_mod_cast (by omega : b ≠ 0))
    rw [h1, binEntropyBits_one, mul_zero, Nat.choose_self, Nat.cast_one, Real.logb_one]
    have hlog_nonneg : 0 ≤ Real.logb 2 (2 * ((b + b : ℕ) : ℝ)) :=
      Real.logb_nonneg one_lt_two (by
        have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm
        push_cast; linarith)
    linarith
  · have hq1 : 1 ≤ m := hm
    have hqp : m ≤ b - 1 := by omega
    have hst := (choose_bounds_stirling_sharp hq1 hqp).1
    have h2n_pos : (0 : ℝ) < 2 * ((m + m : ℕ) : ℝ) := by positivity
    have hdenom : 8 * (m : ℝ) * ((b - m : ℕ) : ℝ) / (b : ℝ) ≤ 2 * ((m + m : ℕ) : ℝ) := by
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      rw [div_le_iff₀ hb_pos]
      have h1 : ((b - m : ℕ) : ℝ) = (b : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
      have h2 : (b : ℝ) ≤ 2 * (m : ℝ) := by
        have : (b : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hb_hi
        push_cast at this; linarith
      rw [h1]; push_cast; nlinarith
    have hratio_ge : 1 / (2 * ((m + m : ℕ) : ℝ)) ≤
        (b : ℝ) / (8 * (m : ℝ) * ((b - m : ℕ) : ℝ)) := by
      have hbm_pos : (0 : ℝ) < (b - m : ℕ) := by exact_mod_cast (by omega : 0 < b - m)
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have h1 : (b : ℝ) / (8 * (m : ℝ) * ((b - m : ℕ) : ℝ)) =
          (8 * (m : ℝ) * ((b - m : ℕ) : ℝ) / (b : ℝ))⁻¹ := by
        rw [inv_div]
      rw [h1, one_div]
      exact inv_anti₀ (by positivity) hdenom
    have hlb : (2 : ℝ) ^ ((b : ℝ) * binEntropyBits ((m : ℝ) / (b : ℝ))) *
        Real.sqrt (1 / (2 * ((m + m : ℕ) : ℝ))) ≤ (b.choose m : ℝ) := by
      refine le_trans ?_ hst
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_ge)
        (Real.rpow_nonneg two_pos.le _)
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr (by positivity))) hlb
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
        (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.logb_rpow two_pos one_lt_two.ne', Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_div one_ne_zero h2n_pos.ne', Real.logb_one, zero_sub] at hlog
    linarith


end Papers.arxiv_2404_07026
