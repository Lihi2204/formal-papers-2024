module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Union
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite `PMF` Probability Helpers, Bernoulli Subsampling, and Rational Median

Shared finite-support probability utilities for `Papers.arxiv_2406_16515`, built directly on
`Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.coin`, and `Cslib.Probability.PMF.*`.

## Main definitions

* `Papers.arxiv_2406_16515.ratUnitInterval`: clamps a rational ratio `num / den` into `[0, 1]`.
* `Papers.arxiv_2406_16515.reducePMF`: independent Bernoulli subsampling `Reduce(S, p)`
  (Algorithm 2, `main.tex:295-302`).
* `Papers.arxiv_2406_16515.medianRat`: lower median of a finite family of rationals (used in
  Algorithm 4, `main.tex:327`).
* `Papers.arxiv_2406_16515.pmfExpect`, `Papers.arxiv_2406_16515.pmfVar`: finite-`PMF`
  expectation and variance.

## Main results

* `Papers.arxiv_2406_16515.toOuterMeasure_empty_toReal`,
  `Papers.arxiv_2406_16515.prob_pi_coord`, `Papers.arxiv_2406_16515.prob_pi_two_coords`:
  empty-event probability, single-coordinate marginal, and pairwise independence for
  `Cslib.Probability.PMF.pi`.
* `Papers.arxiv_2406_16515.prob_mem_reducePMF`,
  `Papers.arxiv_2406_16515.prob_mem_both_reducePMF`: first- and second-order retention
  probabilities of `Reduce(S, p)`.
* `Papers.arxiv_2406_16515.medianRat_le`, `Papers.arxiv_2406_16515.le_medianRat`: majority
  bounds for `medianRat`.
* `Papers.arxiv_2406_16515.pmf_markov`, `Papers.arxiv_2406_16515.pmf_chebyshev`,
  `Papers.arxiv_2406_16515.pmfVar_pi_sum`: Markov, Chebyshev, and variance additivity over
  independent product draws.
-/

public section

namespace Papers.arxiv_2406_16515

open Finset
open scoped unitInterval ENNReal

/-! ### Finite-support `PMF` probability helpers -/

/-- Total real probability mass of a `PMF` over a finite type equals `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = ∑' a : α, p a := (tsum_fintype (L := SummationFilter.unconditional α)
    (fun a => p a)).symm
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, htsum, p.tsum_coe, ENNReal.toReal_one]

/-- Predicate event probability written directly with `if P a then 1 else 0`. -/
theorem toOuterMeasure_pred_toReal {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop)
    [DecidablePred P] :
    (p.toOuterMeasure {a | P a}).toReal = ∑ a : α, (p a).toReal * if P a then (1 : ℝ) else 0 := by
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rfl

/-- Event probability under `PMF.bind` expands as a finite sum. -/
theorem toOuterMeasure_bind_toReal {α β : Type*} [Fintype α] [Finite β]
    (p : PMF α) (k : α → PMF β) (E : Set β) :
    ((p.bind k).toOuterMeasure E).toReal =
      ∑ a : α, (p a).toReal * ((k a).toOuterMeasure E).toReal := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]

/-- Event probability under `PMF.map` equals the preimage probability. -/
theorem toOuterMeasure_map_toReal {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (E : Set β) :
    ((p.map f).toOuterMeasure E).toReal = (p.toOuterMeasure (f ⁻¹' E)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.sum_map_mul,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rfl

/-- Event probability under `PMF.pure`. -/
theorem toOuterMeasure_pure_toReal {α : Type*} [Finite α] (a : α) (E : Set α)
    [Decidable (a ∈ E)] :
    ((PMF.pure a).toOuterMeasure E).toReal = if a ∈ E then 1 else 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsingle : ∀ x : α, (if x ∈ E then (PMF.pure a x).toReal else 0) =
      if x = a then (if a ∈ E then (1 : ℝ) else 0) else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx; simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hx]
  simp_rw [hsingle, Finset.sum_ite_eq']
  simp

/-- Event probabilities agree whenever two events coincide on `p.support`. -/
theorem toOuterMeasure_congr_support {α : Type*} [Finite α] (p : PMF α) {E F : Set α}
    (h : ∀ a ∈ p.support, a ∈ E ↔ a ∈ F) :
    (p.toOuterMeasure E).toReal = (p.toOuterMeasure F).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ p.support
  · simp [h a ha]
  · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

/-- Monotonicity of real outer measure under support implication. -/
theorem toOuterMeasure_mono_support {α : Type*} [Finite α] (p : PMF α) {E F : Set α}
    (h : ∀ a ∈ p.support, a ∈ E → a ∈ F) :
    (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure F).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · by_cases hE : a ∈ E
    · simp [hE, h a ha hE]
    · simp only [hE, ↓reduceIte]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

/-- Constant event `Set.univ` has real probability `1`. -/
theorem toOuterMeasure_univ_toReal {α : Type*} [Finite α] (p : PMF α) :
    (p.toOuterMeasure Set.univ).toReal = 1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp [pmf_sum_toReal_eq_one]

/-- Empty event `∅` has real probability `0`. -/
theorem toOuterMeasure_empty_toReal {α : Type*} (p : PMF α) :
    (p.toOuterMeasure ∅).toReal = 0 := by
  simp

/-- Marginal event probability on a single coordinate of `Cslib.Probability.PMF.pi`. -/
theorem prob_pi_coord {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Finite (β i)] (f : ∀ i, PMF (β i)) (a : ι) (P : β a → Prop) :
    ((Cslib.Probability.PMF.pi f).toOuterMeasure {ω | P (ω a)}).toReal =
      ((f a).toOuterMeasure {x | P x}).toReal := by
  classical
  have : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  rw [← Cslib.Probability.PMF.pi_bind_update f a, toOuterMeasure_bind_toReal,
    toOuterMeasure_pred_toReal]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have hsupp : ∀ ω ∈ (Cslib.Probability.PMF.pi (Function.update f a (PMF.pure v))).support,
      ω a = v := by
    intro ω hω
    have ha := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hω a
    simpa [Function.update_self, PMF.mem_support_pure_iff] using ha
  by_cases hv : P v
  · simp only [hv, ↓reduceIte]
    rw [toOuterMeasure_congr_support (F := Set.univ) _ fun ω hω => by simp [hsupp ω hω, hv],
      toOuterMeasure_univ_toReal]
  · simp only [hv, ↓reduceIte]
    rw [toOuterMeasure_congr_support (F := ∅) _ fun ω hω => by simp [hsupp ω hω, hv],
      toOuterMeasure_empty_toReal]

/-- Independence of two distinct coordinates of `Cslib.Probability.PMF.pi`. -/
theorem prob_pi_two_coords {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Finite (β i)] (f : ∀ i, PMF (β i)) {a b : ι} (hab : a ≠ b)
    (Pa : β a → Prop) (Pb : β b → Prop) :
    ((Cslib.Probability.PMF.pi f).toOuterMeasure {ω | Pa (ω a) ∧ Pb (ω b)}).toReal =
      ((f a).toOuterMeasure {x | Pa x}).toReal * ((f b).toOuterMeasure {y | Pb y}).toReal := by
  classical
  have : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  rw [← Cslib.Probability.PMF.pi_bind_update f a, toOuterMeasure_bind_toReal]
  have hinner : ∀ va : β a,
      ((Cslib.Probability.PMF.pi (Function.update f a (PMF.pure va))).toOuterMeasure
        {ω | Pa (ω a) ∧ Pb (ω b)}).toReal =
      (if Pa va then (1 : ℝ) else 0) * ((f b).toOuterMeasure {y | Pb y}).toReal := by
    intro va
    rw [← Cslib.Probability.PMF.pi_bind_update (Function.update f a (PMF.pure va)) b,
      toOuterMeasure_bind_toReal]
    have hfb : Function.update f a (PMF.pure va) b = f b := Function.update_of_ne hab.symm _ _
    rw [hfb, toOuterMeasure_pred_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun vb _ => ?_
    have hsupp : ∀ ω ∈ (Cslib.Probability.PMF.pi
        (Function.update (Function.update f a (PMF.pure va)) b (PMF.pure vb))).support,
        ω a = va ∧ ω b = vb := by
      intro ω hω
      have hall := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hω
      refine ⟨?_, ?_⟩
      · have ha := hall a
        simpa [Function.update_of_ne hab, Function.update_self] using ha
      · have hb := hall b
        simpa [Function.update_self] using hb
    by_cases hva : Pa va <;> by_cases hvb : Pb vb
    · rw [toOuterMeasure_congr_support (F := Set.univ) _ fun ω hω => by
        simp [hsupp ω hω, hva, hvb], toOuterMeasure_univ_toReal]
      simp [hva, hvb]
    · rw [toOuterMeasure_congr_support (F := ∅) _ fun ω hω => by
        simp [hsupp ω hω, hva, hvb], toOuterMeasure_empty_toReal]
      simp [hva, hvb]
    · rw [toOuterMeasure_congr_support (F := ∅) _ fun ω hω => by
        simp [hsupp ω hω, hva, hvb], toOuterMeasure_empty_toReal]
      simp [hva, hvb]
    · rw [toOuterMeasure_congr_support (F := ∅) _ fun ω hω => by
        simp [hsupp ω hω, hva, hvb], toOuterMeasure_empty_toReal]
      simp [hva, hvb]
  simp_rw [hinner, ← mul_assoc]
  rw [← Finset.sum_mul, ← toOuterMeasure_pred_toReal]

/-- Independence of two sequential independent draws `p.bind fun x => q.map (x, ·)`. -/
theorem prob_bind_map_pair {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : PMF β) (Pa : α → Prop) (Pb : β → Prop) :
    ((p.bind fun x => q.map (x, ·)).toOuterMeasure {z | Pa z.1 ∧ Pb z.2}).toReal =
      (p.toOuterMeasure {x | Pa x}).toReal * (q.toOuterMeasure {y | Pb y}).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_bind_toReal]
  have hinner : ∀ x : α, ((q.map (x, ·)).toOuterMeasure {z | Pa z.1 ∧ Pb z.2}).toReal =
      (if Pa x then (1 : ℝ) else 0) * (q.toOuterMeasure {y | Pb y}).toReal := by
    intro x
    rw [toOuterMeasure_map_toReal]
    by_cases hx : Pa x
    · simp [hx]
    · simp [hx]
  simp_rw [hinner, ← mul_assoc]
  rw [← Finset.sum_mul, ← toOuterMeasure_pred_toReal]

/-! ### Clamped rational ratios and `Reduce(S, p)` (Algorithm 2) -/

/-- Clamped rational ratio `num / den ∈ [0, 1]` as a `unitInterval` element. -/
@[expose]
noncomputable def ratUnitInterval (num den : ℚ) : I :=
  ⟨min 1 (max 0 ((num / den : ℚ) : ℝ)),
    le_min zero_le_one (le_max_left _ _),
    min_le_left _ _⟩

/-- When `0 ≤ num ≤ den` and `0 < den`, `(ratUnitInterval num den : ℝ) = num / den`. -/
theorem ratUnitInterval_coe {num den : ℚ} (hnum : 0 ≤ num) (hden : 0 < den) (hle : num ≤ den) :
    (ratUnitInterval num den : ℝ) = (num : ℝ) / (den : ℝ) := by
  have hnumR : (0 : ℝ) ≤ num := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hleR : (num : ℝ) ≤ den := by exact_mod_cast hle
  have hdiv0 : 0 ≤ (num : ℝ) / (den : ℝ) := div_nonneg hnumR hdenR.le
  have hdiv1 : (num : ℝ) / (den : ℝ) ≤ 1 := (div_le_one hdenR).mpr hleR
  change min 1 (max 0 ((num / den : ℚ) : ℝ)) = (num : ℝ) / (den : ℝ)
  rw [Rat.cast_div, max_eq_right hdiv0, min_eq_right hdiv1]

/-- Independent Bernoulli subsampling `Reduce(S, p)` (Algorithm 2, `main.tex:295-302`): each
element of `S` is retained independently with probability `p ∈ [0, 1]`. -/
noncomputable def reducePMF {α : Type*} [Fintype α]
    (S : Finset α) (p : I) : PMF (Finset α) :=
  (Cslib.Probability.PMF.pi fun _ : α => Cslib.Probability.PMF.coin p).map
    fun coins => S.filter fun x => coins x = true

/-- Every set in the support of `reducePMF S p` is a subset of `S`. -/
theorem mem_support_reducePMF_subset {α : Type*} [Fintype α]
    {S T : Finset α} {p : I} (hT : T ∈ (reducePMF S p).support) :
    T ⊆ S := by
  rw [reducePMF, PMF.mem_support_map_iff] at hT
  obtain ⟨coins, -, rfl⟩ := hT
  exact Finset.filter_subset _ S

/-- Probability that `Cslib.Probability.PMF.coin p` outputs `true` equals `(p : ℝ)`. -/
theorem prob_coin_true (p : I) :
    ((Cslib.Probability.PMF.coin p).toOuterMeasure {b | b = true}).toReal = (p : ℝ) := by
  classical
  rw [toOuterMeasure_pred_toReal]
  simp [Cslib.Probability.PMF.coin_apply_toReal]

/-- Single-element retention probability in `reducePMF`: `Pr[a ∈ Reduce(S, p)] = p` if `a ∈ S`,
else `0`. -/
theorem prob_mem_reducePMF {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (p : I) (a : α) :
    ((reducePMF S p).toOuterMeasure {T | a ∈ T}).toReal = if a ∈ S then (p : ℝ) else 0 := by
  rw [reducePMF, toOuterMeasure_map_toReal]
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    have hset : (fun coins : α → Bool => S.filter fun x => coins x = true) ⁻¹' {T | a ∈ T} =
        {coins | coins a = true} := by ext coins; simp [ha]
    rw [hset, prob_pi_coord (fun _ : α => Cslib.Probability.PMF.coin p) a (fun b => b = true),
      prob_coin_true]
  · simp only [ha, ↓reduceIte]
    have hset : (fun coins : α → Bool => S.filter fun x => coins x = true) ⁻¹' {T | a ∈ T} = ∅ := by
      ext coins; simp [ha]
    rw [hset, toOuterMeasure_empty_toReal]

/-- Pairwise retention probability in `reducePMF` for distinct elements `a ≠ b`:
`Pr[a ∈ Reduce(S, p) ∧ b ∈ Reduce(S, p)] = p²` if `a, b ∈ S`, else `0`. -/
theorem prob_mem_both_reducePMF {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (p : I) {a b : α} (hab : a ≠ b) :
    ((reducePMF S p).toOuterMeasure {T | a ∈ T ∧ b ∈ T}).toReal =
      if a ∈ S ∧ b ∈ S then (p : ℝ) * (p : ℝ) else 0 := by
  rw [reducePMF, toOuterMeasure_map_toReal]
  by_cases habS : a ∈ S ∧ b ∈ S
  · simp only [habS.1, habS.2, and_self, ↓reduceIte]
    have hset : (fun coins : α → Bool => S.filter fun x => coins x = true) ⁻¹'
        {T | a ∈ T ∧ b ∈ T} = {coins | coins a = true ∧ coins b = true} := by
      ext coins; simp [habS.1, habS.2]
    rw [hset, prob_pi_two_coords (fun _ : α => Cslib.Probability.PMF.coin p) hab
      (fun x => x = true) (fun y => y = true), prob_coin_true]
  · simp only [habS, ↓reduceIte]
    have hset : (fun coins : α → Bool => S.filter fun x => coins x = true) ⁻¹'
        {T | a ∈ T ∧ b ∈ T} = ∅ := by
      ext coins
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_filter,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩; exact habS ⟨ha, hb⟩
    rw [hset, toOuterMeasure_empty_toReal]

/-! ### Exact rational lower median (`medianRat`, matching `Cslib.median`) -/

/-- Exact rational lower median of a finite family `v : ι → ℚ` (matching `Cslib.median` over `ℝ`):
the least `v i` weakly above at least half of the family (and `0` if `ι` is empty). -/
def medianRat {ι : Type*} [Fintype ι] (v : ι → ℚ) : ℚ :=
  if h : (Finset.univ.filter fun i : ι => Fintype.card ι ≤ 2 * #{j | v j ≤ v i}).Nonempty then
    (Finset.univ.filter fun i : ι => Fintype.card ι ≤ 2 * #{j | v j ≤ v i}).inf' h v
  else 0

/-- If strictly more than half of `v : ι → ℚ` lies weakly below `b`, then `medianRat v ≤ b`. -/
theorem medianRat_le {ι : Type*} [Fintype ι] {v : ι → ℚ} {b : ℝ}
    (hb : Fintype.card ι < 2 * #{j | (v j : ℝ) ≤ b}) :
    (medianRat v : ℝ) ≤ b := by
  classical
  have hne : ({j : ι | (v j : ℝ) ≤ b} : Finset ι).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image ({j : ι | (v j : ℝ) ≤ b} : Finset ι) v hne
  have hcand : Fintype.card ι ≤ 2 * #{j : ι | v j ≤ v i₀} := by
    have hle : #{j : ι | (v j : ℝ) ≤ b} ≤ #{j : ι | v j ≤ v i₀} :=
      Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax j hj⟩
    omega
  have hmem : i₀ ∈ Finset.univ.filter fun i : ι => Fintype.card ι ≤ 2 * #{j | v j ≤ v i} :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcand⟩
  unfold medianRat
  split_ifs with h
  · have hinf : (Finset.univ.filter fun i : ι =>
        Fintype.card ι ≤ 2 * #{j | v j ≤ v i}).inf' h v ≤ v i₀ := Finset.inf'_le v hmem
    have hinfR : (((Finset.univ.filter fun i : ι =>
        Fintype.card ι ≤ 2 * #{j | v j ≤ v i}).inf' h v : ℚ) : ℝ) ≤ (v i₀ : ℝ) := by
      exact_mod_cast hinf
    exact hinfR.trans (Finset.mem_filter.mp hi₀).2
  · exact absurd ⟨i₀, hmem⟩ h

/-- If strictly more than half of `v : ι → ℚ` lies weakly above `a`, then `a ≤ medianRat v`. -/
theorem le_medianRat {ι : Type*} [Fintype ι] {v : ι → ℚ} {a : ℝ}
    (ha : Fintype.card ι < 2 * #{j | a ≤ (v j : ℝ)}) :
    a ≤ (medianRat v : ℝ) := by
  classical
  unfold medianRat
  split_ifs with h
  · have hmem : ∃ i ∈ Finset.univ.filter (fun i : ι => Fintype.card ι ≤ 2 * #{j | v j ≤ v i}),
        (Finset.univ.filter fun i : ι => Fintype.card ι ≤ 2 * #{j | v j ≤ v i}).inf' h v = v i :=
      Finset.exists_mem_eq_inf' h v
    obtain ⟨i, hi, heq⟩ := hmem
    rw [heq]
    refine le_of_not_gt fun hlt => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint ({j : ι | v j ≤ v i} : Finset ι) ({j : ι | a ≤ (v j : ℝ)} : Finset ι) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 => by
        have h1R : (v j : ℝ) ≤ (v i : ℝ) := by exact_mod_cast h1
        exact not_lt_of_ge h2 (h1R.trans_lt hlt)
    have hcard := Finset.card_union_of_disjoint hdisj ▸
      Finset.card_le_univ
        (({j : ι | v j ≤ v i} : Finset ι) ∪ ({j : ι | a ≤ (v j : ℝ)} : Finset ι))
    omega
  · obtain ⟨j₀, -⟩ : ({j : ι | a ≤ (v j : ℝ)} : Finset ι).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ v ⟨j₀, Finset.mem_univ _⟩
    refine absurd ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩ h
    rw [Finset.filter_true_of_mem fun j _ => hmax j (Finset.mem_univ _), Finset.card_univ]
    omega

/-- `medianRat` of a constant nonempty family equals the constant. -/
theorem medianRat_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℚ) :
    medianRat (fun _ : ι => c) = c := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have h1 : (medianRat (fun _ : ι => c) : ℝ) ≤ (c : ℝ) :=
    medianRat_le (by simp only [le_refl, Finset.filter_true, Finset.card_univ]; omega)
  have h2 : (c : ℝ) ≤ (medianRat (fun _ : ι => c) : ℝ) :=
    le_medianRat (by simp only [le_refl, Finset.filter_true, Finset.card_univ]; omega)
  exact_mod_cast le_antisymm h1 h2

/-! ### Expectation, variance, Markov, and Chebyshev on finite `PMF`s -/

/-- Real expectation `E_p[f]` over a finite type. -/
@[expose]
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * f a

/-- Linearity of expectation for random subset cardinalities: if every `S a` in the support of `μ`
is a subset of `U`, then `E_μ[|S|] = ∑ b ∈ U, Pr_μ[b ∈ S]`. -/
theorem pmfExpect_card_eq_sum_prob {α β : Type*} [Fintype α]
    (μ : PMF α) (S : α → Finset β) (U : Finset β)
    (hsub : ∀ a ∈ μ.support, S a ⊆ U) :
    pmfExpect μ (fun a => ((S a).card : ℝ)) =
      ∑ b ∈ U, (μ.toOuterMeasure {a | b ∈ S a}).toReal := by
  classical
  unfold pmfExpect
  have hrew : ∑ a, (μ a).toReal * ((S a).card : ℝ) =
      ∑ a, ∑ b ∈ U, (μ a).toReal * (if b ∈ S a then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ μ.support
    · have hc : ((S a).card : ℝ) = ∑ b ∈ U, if b ∈ S a then (1 : ℝ) else 0 := by
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hsub a ha)]
      rw [hc, Finset.mul_sum]
    · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hz]
  rw [hrew, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => (toOuterMeasure_pred_toReal _ _).symm

/-- Scaling linearity of `pmfExpect`: `E_p[c · f] = c · E_p[f]`. -/
theorem pmfExpect_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun a => c * f a) = c * pmfExpect p f := by
  unfold pmfExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Additivity of `pmfExpect`: `E_p[f + g] = E_p[f] + E_p[g]`. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a => f a + g a) = pmfExpect p f + pmfExpect p g := by
  unfold pmfExpect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => mul_add _ _ _

/-- `pmfExpect` depends only on values inside `p.support`. -/
theorem pmfExpect_congr_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : pmfExpect p f = pmfExpect p g := by
  unfold pmfExpect
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

/-- Finite-sum linearity of `pmfExpect`: `E_p[∑_{b ∈ U} f b] = ∑_{b ∈ U} E_p[f b]`. -/
theorem pmfExpect_sum_finset {α β : Type*} [Fintype α] (p : PMF α) (U : Finset β)
    (f : β → α → ℝ) :
    pmfExpect p (fun a => ∑ b ∈ U, f b a) = ∑ b ∈ U, pmfExpect p (f b) := by
  unfold pmfExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation of a `0`/`1` indicator equals the real event probability. -/
theorem pmfExpect_indicator {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop)
    [DecidablePred P] :
    pmfExpect p (fun a => if P a then (1 : ℝ) else 0) = (p.toOuterMeasure {a | P a}).toReal := by
  unfold pmfExpect
  exact (toOuterMeasure_pred_toReal p P).symm

/-- Law of total expectation for `PMF.bind` on finite types. -/
theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : α → PMF β)
    (f : β → ℝ) :
    pmfExpect (p.bind q) f = pmfExpect p (fun a => pmfExpect (q a) f) := by
  unfold pmfExpect
  exact Cslib.Probability.PMF.sum_bind_mul p q f

/-- Law of the unconscious statistician for `PMF.map` on finite types. -/
theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → β)
    (f : β → ℝ) :
    pmfExpect (p.map g) f = pmfExpect p (fun a => f (g a)) := by
  unfold pmfExpect
  exact Cslib.Probability.PMF.sum_map_mul p g f

/-- Real variance `Var_p[f] = E_p[(f - E_p[f])²]` over a finite type. -/
@[expose]
noncomputable def pmfVar {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  pmfExpect p fun a => (f a - pmfExpect p f) ^ 2

/-- `Var_p[f] = E_p[f²] - (E_p[f])²`. -/
theorem pmfVar_eq_expect_sq_sub_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f = pmfExpect p (fun a => f a ^ 2) - (pmfExpect p f) ^ 2 := by
  unfold pmfVar pmfExpect
  set μ := ∑ a : α, (p a).toReal * f a
  have h1 : ∑ a : α, (p a).toReal * (f a - μ) ^ 2 =
      ∑ a : α, ((p a).toReal * f a ^ 2 - 2 * μ * ((p a).toReal * f a) + (p a).toReal * μ ^ 2) :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    pmf_sum_toReal_eq_one]
  ring

/-- `Var_p[f] ≤ E_p[f²]`. -/
theorem pmfVar_le_expect_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f ≤ pmfExpect p (fun a => f a ^ 2) := by
  rw [pmfVar_eq_expect_sq_sub_sq]
  nlinarith [sq_nonneg (pmfExpect p f)]

/-- Markov's inequality for nonnegative real functions on finite `PMF`s. -/
theorem pmf_markov {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {a | t ≤ f a}).toReal ≤ pmfExpect p f / t := by
  classical
  rw [le_div_iff₀ ht, toOuterMeasure_pred_toReal, Finset.sum_mul, pmfExpect]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  by_cases ha : t ≤ f a
  · simp only [ha, ↓reduceIte, mul_one]
    exact mul_le_mul_of_nonneg_left ha hp
  · simp only [ha, ↓reduceIte, mul_zero, zero_mul]
    exact mul_nonneg hp (hf a)

/-- Chebyshev's inequality on finite `PMF`s: `Pr[|f - E[f]| ≥ t] ≤ Var[f] / t²`. -/
theorem pmf_chebyshev {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {a | t ≤ |f a - pmfExpect p f|}).toReal ≤ pmfVar p f / t ^ 2 := by
  have hsub : ∀ a ∈ p.support,
      a ∈ {a | t ≤ |f a - pmfExpect p f|} → a ∈ {a | t ^ 2 ≤ (f a - pmfExpect p f) ^ 2} := by
    intro a _ ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hsq : t ^ 2 ≤ |f a - pmfExpect p f| ^ 2 := by nlinarith [abs_nonneg (f a - pmfExpect p f)]
    rwa [sq_abs] at hsq
  exact (toOuterMeasure_mono_support p hsub).trans
    (pmf_markov p (fun a => sq_nonneg _) (sq_pos_of_pos ht))

/-- Expectation of a sum of independent coordinates equals the sum of expectations. -/
theorem pmfExpect_pi_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (f : ι → α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.pi p) (fun ω => ∑ i : ι, f i (ω i)) =
      ∑ i : ι, pmfExpect (p i) (f i) := by
  unfold pmfExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmap := Cslib.Probability.PMF.sum_map_mul (Cslib.Probability.PMF.pi p)
    (fun ω : ι → α => ω i) (f i)
  rw [Cslib.Probability.PMF.pi_map_eval] at hmap
  exact hmap.symm

/-- Variance of a sum of independent coordinates equals the sum of variances. -/
theorem pmfVar_pi_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (f : ι → α → ℝ) :
    pmfVar (Cslib.Probability.PMF.pi p) (fun ω => ∑ i : ι, f i (ω i)) =
      ∑ i : ι, pmfVar (p i) (f i) := by
  classical
  unfold pmfVar
  rw [pmfExpect_pi_sum]
  set g : ι → α → ℝ := fun i a => f i a - pmfExpect (p i) (f i)
  have hg_mean : ∀ i : ι, pmfExpect (p i) (g i) = 0 := by
    intro i
    unfold pmfExpect g
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    exact sub_self _
  have hsq : ∀ ω : ι → α,
      ((∑ i : ι, f i (ω i)) - ∑ i : ι, pmfExpect (p i) (f i)) ^ 2 =
        ∑ i : ι, ∑ j : ι, g i (ω i) * g j (ω j) := by
    intro ω
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hsq' : (fun ω : ι → α => ((∑ i : ι, f i (ω i)) - ∑ i : ι, pmfExpect (p i) (f i)) ^ 2) =
      fun ω => ∑ i : ι, ∑ j : ι, g i (ω i) * g j (ω j) := funext hsq
  rw [hsq']
  unfold pmfExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hcross : ∀ j : ι, j ≠ i →
      ∑ ω : ι → α, (Cslib.Probability.PMF.pi p ω).toReal * (g i (ω i) * g j (ω j)) = 0 := by
    intro j hji
    rw [← Cslib.Probability.PMF.pi_bind_update p i, Cslib.Probability.PMF.sum_bind_mul]
    have hinner : ∀ vi : α,
        ∑ ω : ι → α, (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure vi)) ω).toReal *
          (g i (ω i) * g j (ω j)) = 0 := by
      intro vi
      have hconst : ∑ ω : ι → α,
            (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure vi)) ω).toReal *
              (g i (ω i) * g j (ω j)) =
          g i vi * ∑ ω : ι → α,
            (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure vi)) ω).toReal *
              g j (ω j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : ω ∈ (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure vi))).support
        · have hi := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hω i
          simp only [Function.update_self, PMF.mem_support_pure_iff] at hi
          rw [hi]; ring
        · have hz : Cslib.Probability.PMF.pi (Function.update p i (PMF.pure vi)) ω = 0 := by
            simpa [PMF.mem_support_iff] using hω
          simp [hz]
      rw [hconst]
      have hmap := Cslib.Probability.PMF.sum_map_mul
        (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure vi)))
        (fun ω : ι → α => ω j) (g j)
      rw [Cslib.Probability.PMF.pi_map_eval, Function.update_of_ne hji] at hmap
      rw [← hmap, show (∑ b : α, (p j b).toReal * g j b) = pmfExpect (p j) (g j) from rfl,
        hg_mean j, mul_zero]
    simp only [hinner, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i (fun j _ hji => hcross j hji) (fun h => absurd (Finset.mem_univ i) h)]
  have hmap := Cslib.Probability.PMF.sum_map_mul (Cslib.Probability.PMF.pi p)
    (fun ω : ι → α => ω i) (fun a => g i a * g i a)
  rw [Cslib.Probability.PMF.pi_map_eval] at hmap
  rw [← hmap]
  refine Finset.sum_congr rfl fun a _ => by simp only [g, sq, pmfExpect]

/-- Variance scales quadratically under constant multiplication: `Var[c * f] = c² * Var[f]`. -/
theorem pmfVar_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfVar p (fun a => c * f a) = c ^ 2 * pmfVar p f := by
  unfold pmfVar pmfExpect
  dsimp only
  have hmean : ∑ a : α, (p a).toReal * (c * f a) = c * ∑ a : α, (p a).toReal * f a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hmean]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

end Papers.arxiv_2406_16515
