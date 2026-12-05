module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.Dynamics.TopologicalEntropy.Symbolic
import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Standing-Assumption Counterexamples for Scale and Potential Covering Entropy Bounds

This module constructs standing-assumption-compliant dynamical systems on nontrivial compact Borel
metric spaces `(X, d)` satisfying `Dynamics.HasSpecification` under standard Lean axioms:

1. **Non-invertible Romagnoli pentagon shift (`PentagonShiftSpace`, `pentagonShift`)**: on the
   one-sided full `5`-shift with the `8`-adically weighted cyclic pentagon metric, uniform
   Bernoulli measure `pentagonMeasure`, and `5`-cylinder open cover `pentagonOpenCover` of diameter
   `≤ 5 / 2` and Lebesgue number `≥ 3 / 2` (under both ball and diameter conventions), every
   `δ ∈ (0, 1)` satisfies
   `katokLowerScaleEntropy ≤ katokUpperScaleEntropy < ENNReal.ofReal openCoverMeasureEntropy`.
2. **Scaled two-sided binary shift (`ScaledBitShiftSpace`, `scaledBitShift`)**: an invertible
   homeomorphism with `Dynamics.HasSpecification` and ergodic uniform Bernoulli measure of
   Kolmogorov–Sinai entropy `log 2` on a compact Borel metric space of diameter `≤ 3 / 10 < 1 / 2`,
   refuting both the swapped-argument `(f, δ, ε)` scale-entropy inequality at `ψ = 0 ≥ 0` and the
   unrestricted-sign potential spanning lower bound at `ψ = -1` under standard `(f, ε, δ)` order.

## Main declarations

- `Papers.arxiv_2407_15027.PentagonShiftSpace`, `Papers.arxiv_2407_15027.pentagonShift`,
  `Papers.arxiv_2407_15027.pentagonMeasure`, `Papers.arxiv_2407_15027.pentagonOpenCover`
- `Papers.arxiv_2407_15027.hasSpecification_pentagonShift`,
  `Papers.arxiv_2407_15027.katokUpperScaleEntropy_lt_pentagon`,
  `Papers.arxiv_2407_15027.exists_counterexample_cover_entropy_upper`
- `Papers.arxiv_2407_15027.katokPotentialSpanSum`,
  `Papers.arxiv_2407_15027.ScaledBitShiftSpace`, `Papers.arxiv_2407_15027.scaledBitShift`,
  `Papers.arxiv_2407_15027.scaledBitMeasure`
- `Papers.arxiv_2407_15027.counterexample_potential_span_swapped_args`,
  `Papers.arxiv_2407_15027.counterexample_potential_span_neg_potential`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- `\label{lem 3.3}` (`main.tex` lines 619–623): `katokUpperScaleEntropy_lt_pentagon`,
  `exists_counterexample_cover_entropy_upper`.
- `\label{lem 3.4}` (`main.tex` lines 628–637): `katokPotentialSpanSum`,
  `counterexample_potential_span_swapped_args`, `counterexample_potential_span_neg_potential`.

## Formalization Notes

Documents statement discrepancies in `\label{lem 3.3}` (omitted invertibility hypothesis on `f`
when using `inf_{ξ ≻ 𝒰} h_μ(f, ξ)`) and `\label{lem 3.4}` (swapped `(δ, ε)` argument order in
`h̲_μ`, `h̄_μ` and omitted nonnegativity hypothesis `ψ ≥ 0` from Section 2.2); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_15027

open Bornology Dynamics ExpGrowth Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

/-! ### Part 1: Non-Invertible Pentagon Shift Counterexample -/

/-- Cyclic graph distance on the `5`-cycle `Fin 5`, taking values in `{0, 1, 2}`. -/
def pentagonDist (a b : Fin 5) : ℕ := min ((a.1 + 5 - b.1) % 5) ((b.1 + 5 - a.1) % 5)

/-- Definitional unfolding of `pentagonDist`. -/
lemma pentagonDist_def (a b : Fin 5) :
    pentagonDist a b = min ((a.1 + 5 - b.1) % 5) ((b.1 + 5 - a.1) % 5) := by rfl

private lemma pentagonDist_self (a : Fin 5) : pentagonDist a a = 0 := by revert a; decide
private lemma pentagonDist_eq_zero {a b : Fin 5} : pentagonDist a b = 0 ↔ a = b := by
  revert a b; decide
private lemma pentagonDist_comm (a b : Fin 5) : pentagonDist a b = pentagonDist b a := by
  revert a b; decide
private lemma pentagonDist_triangle (a b c : Fin 5) :
    pentagonDist a c ≤ pentagonDist a b + pentagonDist b c := by revert a b c; decide
private lemma pentagonDist_le_two (a b : Fin 5) : pentagonDist a b ≤ 2 := by revert a b; decide
private lemma card_pentagonBall_eq_three (a : Fin 5) :
    (Finset.univ.filter fun s : Fin 5 ↦ pentagonDist s a ≤ 1).card = 3 := by revert a; decide

/-- Dedicated wrapper around `ℕ → Fin 5` carrying the `8`-adically weighted cyclic pentagon metric
locally inside `Papers.arxiv_2407_15027`. -/
@[ext]
structure PentagonShiftSpace where
  /-- Underlying one-sided `Fin 5`-valued sequence. -/
  seq : ℕ → Fin 5

/-- Weighted metric `∑' k : ℕ, pentagonDist (x.seq k) (y.seq k) / 8 ^ k` on `PentagonShiftSpace`. -/
noncomputable def pentagonShiftDist (x y : PentagonShiftSpace) : ℝ :=
  ∑' k : ℕ, (pentagonDist (x.seq k) (y.seq k) : ℝ) / (8 : ℝ) ^ k

/-- Definitional unfolding of `pentagonShiftDist`. -/
lemma pentagonShiftDist_def (x y : PentagonShiftSpace) :
    pentagonShiftDist x y = ∑' k : ℕ, (pentagonDist (x.seq k) (y.seq k) : ℝ) / (8 : ℝ) ^ k := by
  rfl

private lemma hasSum_inv_eight_pow : HasSum (fun k : ℕ ↦ (1 : ℝ) / (8 : ℝ) ^ k) (8 / 7) := by
  have h := hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by positivity) (by norm_num)
  norm_num at h; exact h.congr_fun fun k ↦ by rw [one_div, ← inv_pow, ← one_div]

private lemma summable_pentagonShiftDist (x y : PentagonShiftSpace) :
    Summable fun k : ℕ ↦ (pentagonDist (x.seq k) (y.seq k) : ℝ) / (8 : ℝ) ^ k :=
  (hasSum_inv_eight_pow.summable.mul_left 2).of_nonneg_of_le
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)) fun k ↦ by
      have h2 : (pentagonDist (x.seq k) (y.seq k) : ℝ) ≤ 2 := by
        exact_mod_cast pentagonDist_le_two _ _
      exact (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq (by ring)

private lemma term_le_pentagonShiftDist (x y : PentagonShiftSpace) (k : ℕ) :
    (pentagonDist (x.seq k) (y.seq k) : ℝ) / (8 : ℝ) ^ k ≤ pentagonShiftDist x y :=
  (summable_pentagonShiftDist x y).le_tsum k fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (by positivity)

private lemma coord0_le_pentagonShiftDist (x y : PentagonShiftSpace) :
    (pentagonDist (x.seq 0) (y.seq 0) : ℝ) ≤ pentagonShiftDist x y := by
  simpa using term_le_pentagonShiftDist x y 0

private lemma pentagonShiftDist_le_sum_range_add_tail (x y : PentagonShiftSpace) (N : ℕ) :
    pentagonShiftDist x y ≤
      (∑ k ∈ Finset.range N, (pentagonDist (x.seq k) (y.seq k) : ℝ) / (8 : ℝ) ^ k) +
        (16 / 7 : ℝ) / (8 : ℝ) ^ N := by
  rw [pentagonShiftDist_def, ← (summable_pentagonShiftDist x y).sum_add_tsum_nat_add N]
  refine add_le_add le_rfl ?_
  have htail : HasSum (fun j : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / (8 : ℝ) ^ (j + N)))
      ((16 / 7 : ℝ) / (8 : ℝ) ^ N) := by
    rw [show (fun j : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / (8 : ℝ) ^ (j + N))) =
        fun j : ℕ ↦ (2 / (8 : ℝ) ^ N) * ((1 : ℝ) / (8 : ℝ) ^ j) from
      funext fun j ↦ by rw [pow_add]; ring]
    convert hasSum_inv_eight_pow.mul_left (2 / (8 : ℝ) ^ N) using 1; ring
  refine ((summable_nat_add_iff N).mpr (summable_pentagonShiftDist x y)).tsum_le_tsum
    (fun j ↦ ?_) htail.summable |>.trans_eq htail.tsum_eq
  have h2 : (pentagonDist (x.seq (j + N)) (y.seq (j + N)) : ℝ) ≤ 2 := by
    exact_mod_cast pentagonDist_le_two _ _
  exact (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq (by ring)

private lemma pentagonShiftDist_le_coord0_add_tail (x y : PentagonShiftSpace) :
    pentagonShiftDist x y ≤ (pentagonDist (x.seq 0) (y.seq 0) : ℝ) + 2 / 7 := by
  have h := pentagonShiftDist_le_sum_range_add_tail x y 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, pow_one] at h; linarith

private lemma exists_eight_tail_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (16 / 7 : ℝ) / (8 : ℝ) ^ N < ε := by
  have htend : Tendsto (fun N : ℕ ↦ (16 / 7 : ℝ) * (1 / 8 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ))
      (by positivity) (by norm_num)).const_mul (16 / 7)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  exact ⟨N, by simpa [one_div, inv_pow, div_eq_mul_inv] using hN⟩

private lemma isOpen_pentagon_iff (s : Set PentagonShiftSpace) :
    @IsOpen PentagonShiftSpace (TopologicalSpace.induced PentagonShiftSpace.seq Pi.topologicalSpace)
        s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, pentagonShiftDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨t, ht_open, rfl⟩ := hs
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp ht_open x.seq hx
    refine ⟨1 / (8 : ℝ) ^ (I.sup id), by positivity, fun y hy ↦ hsub fun i hi ↦ ?_⟩
    have hpow : (1 : ℝ) / (8 : ℝ) ^ (I.sup id) ≤ (1 : ℝ) / (8 : ℝ) ^ i :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Finset.le_sup (f := id) hi))
    have h1 : (pentagonDist (x.seq i) (y.seq i) : ℝ) < 1 :=
      (div_lt_div_iff_of_pos_right (by positivity)).mp
        ((term_le_pentagonShiftDist x y i).trans_lt (hy.trans_le hpow))
    have h0 : pentagonDist (x.seq i) (y.seq i) = 0 :=
      Nat.lt_one_iff.mp (by exact_mod_cast h1)
    exact pentagonDist_eq_zero.mp h0 ▸ (hu i hi).2
  · refine ⟨PentagonShiftSpace.mk ⁻¹' s, isOpen_pi_iff.mpr fun ω hω ↦ ?_, by ext ⟨_⟩; rfl⟩
    obtain ⟨ε, hε, hball⟩ := hs ⟨ω⟩ hω
    obtain ⟨N, hN⟩ := exists_eight_tail_lt hε
    refine ⟨Finset.range N, fun i ↦ {ω i},
      fun i _ ↦ ⟨isOpen_discrete _, rfl⟩, fun η hη ↦ hball ⟨η⟩ ?_⟩
    have hsum0 : (∑ k ∈ Finset.range N, (pentagonDist (ω k) (η k) : ℝ) / (8 : ℝ) ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [show η k = ω k from hη k (Finset.mem_coe.mpr hk), pentagonDist_self]; simp
    have hle := pentagonShiftDist_le_sum_range_add_tail ⟨ω⟩ ⟨η⟩ N
    rw [hsum0, zero_add] at hle; exact hle.trans_lt hN

noncomputable instance instMetricSpacePentagonShift : MetricSpace PentagonShiftSpace :=
  @MetricSpace.ofDistTopology PentagonShiftSpace
    (TopologicalSpace.induced PentagonShiftSpace.seq Pi.topologicalSpace) pentagonShiftDist
    (fun x ↦ by simp [pentagonShiftDist, pentagonDist_self])
    (fun x y ↦ by simp only [pentagonShiftDist, pentagonDist_comm])
    (fun x y z ↦ by
      rw [pentagonShiftDist_def, pentagonShiftDist_def, pentagonShiftDist_def,
        ← (summable_pentagonShiftDist x y).tsum_add (summable_pentagonShiftDist y z)]
      refine (summable_pentagonShiftDist x z).tsum_le_tsum (fun k ↦ ?_)
        ((summable_pentagonShiftDist x y).add (summable_pentagonShiftDist y z))
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast pentagonDist_triangle (x.seq k) (y.seq k) (z.seq k))
    (by exact isOpen_pentagon_iff)
    fun {x y} h ↦ PentagonShiftSpace.ext <| funext fun k ↦ by
      have hle : (pentagonDist (x.seq k) (y.seq k) : ℝ) / (8 : ℝ) ^ k ≤ 0 := by
        simpa [h] using term_le_pentagonShiftDist x y k
      have hpos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
      have h0 : (pentagonDist (x.seq k) (y.seq k) : ℝ) ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_right hle hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne', zero_mul] at hm
      exact pentagonDist_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast h0))

private lemma isInducing_pentagon_seq : Topology.IsInducing PentagonShiftSpace.seq := ⟨rfl⟩

/-- Homeomorphism identifying `PentagonShiftSpace` with `ℕ → Fin 5` in the product topology. -/
def pentagonHomeomorph : PentagonShiftSpace ≃ₜ (ℕ → Fin 5) where
  toFun := PentagonShiftSpace.seq
  invFun := PentagonShiftSpace.mk
  left_inv := by intro ⟨_⟩; rfl
  right_inv := by intro _; rfl
  continuous_toFun := by exact isInducing_pentagon_seq.continuous
  continuous_invFun := by exact isInducing_pentagon_seq.continuous_iff.mpr continuous_id

instance instCompactSpacePentagonShift : CompactSpace PentagonShiftSpace :=
  pentagonHomeomorph.symm.compactSpace

instance instNontrivialPentagonShift : Nontrivial PentagonShiftSpace :=
  ⟨⟨fun _ ↦ 0⟩, ⟨fun _ ↦ 1⟩, fun h ↦ by simpa using congrFun (congrArg PentagonShiftSpace.seq h) 0⟩

noncomputable instance instMeasurableSpacePentagonShift : MeasurableSpace PentagonShiftSpace :=
  borel PentagonShiftSpace

instance instBorelSpacePentagonShift : BorelSpace PentagonShiftSpace := ⟨rfl⟩

instance instStandardBorelSpacePentagonShift : StandardBorelSpace PentagonShiftSpace := by
  have : SecondCountableTopology PentagonShiftSpace := pentagonHomeomorph.secondCountableTopology
  have : PolishSpace PentagonShiftSpace := inferInstance
  infer_instance

/-- One-sided left shift `x ↦ (k ↦ x (k + 1))` on `PentagonShiftSpace`. -/
def pentagonShift (x : PentagonShiftSpace) : PentagonShiftSpace := ⟨fun k ↦ x.seq (k + 1)⟩

/-- Definitional unfolding of `pentagonShift`. -/
lemma pentagonShift_def (x : PentagonShiftSpace) :
    pentagonShift x = ⟨fun k ↦ x.seq (k + 1)⟩ := by rfl

/-- Coordinatewise evaluation of `pentagonShift`. -/
@[simp, grind =]
lemma pentagonShift_seq (x : PentagonShiftSpace) (k : ℕ) :
    (pentagonShift x).seq k = x.seq (k + 1) := by rfl

private lemma pentagonShift_iterate_seq (n : ℕ) (x : PentagonShiftSpace) (k : ℕ) :
    (pentagonShift^[n] x).seq k = x.seq (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih]; simp [Nat.add_assoc]

/-- `pentagonShift` is continuous on `PentagonShiftSpace`. -/
theorem continuous_pentagonShift : Continuous pentagonShift :=
  isInducing_pentagon_seq.continuous_iff.mpr <|
    continuous_pi fun k ↦ (continuous_apply (k + 1)).comp isInducing_pentagon_seq.continuous

private lemma nat_intervals_disjoint_of_gap {k N : ℕ} {a b : Fin k → ℕ}
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + (N + 1) ≤ a ⟨j + 1, hj⟩)
    {j₁ j₂ : Fin k} (hlt : j₁ < j₂) : b j₁ + N < a j₂ := by
  have hstep (d : ℕ) : ∀ h : j₁.1 + d + 1 < k, b j₁ + (N + 1) ≤ a ⟨j₁.1 + d + 1, h⟩ := by
    induction d with
    | zero => exact hgap j₁.1
    | succ d ih =>
      intro h; have hp : j₁.1 + d + 1 < k := by omega
      have h1 := ih hp; have h2 := hab ⟨j₁.1 + d + 1, hp⟩; have h3 := hgap (j₁.1 + d + 1) (by omega)
      rw [show (⟨j₁.1 + (d + 1) + 1, h⟩ : Fin k) = ⟨j₁.1 + d + 1 + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]; omega
  have hlt' : j₁.1 < j₂.1 := hlt
  have h := hstep (j₂.1 - j₁.1 - 1) (by omega)
  rw [show (⟨j₁.1 + (j₂.1 - j₁.1 - 1) + 1, by omega⟩ : Fin k) = j₂ from
    Fin.ext (by dsimp; omega)] at h; omega

/-- `pentagonShift` satisfies the specification property (`Dynamics.HasSpecification`). -/
theorem hasSpecification_pentagonShift : HasSpecification pentagonShift := by
  rw [hasSpecification_iff_exists_gap]; intro ε hε
  obtain ⟨N, hN⟩ := exists_eight_tail_lt hε
  refine ⟨N + 1, fun k _ x a b hab hgap ↦ ?_⟩
  classical
  let y : PentagonShiftSpace := ⟨fun m ↦
    if h : ∃ j : Fin k, a j ≤ m ∧ m ≤ b j + N then (x h.choose).seq (m - a h.choose) else 0⟩
  have hy_eq (j : Fin k) (m : ℕ) (hm1 : a j ≤ m) (hm2 : m ≤ b j + N) :
      y.seq m = (x j).seq (m - a j) := by
    have hex : ∃ j' : Fin k, a j' ≤ m ∧ m ≤ b j' + N := ⟨j, hm1, hm2⟩
    simp only [y, dite_eq_left hex]
    suffices hex.choose = j by rw [this]
    rcases lt_trichotomy hex.choose j with hlt | heq | hgt
    · have := nat_intervals_disjoint_of_gap hab hgap hlt; have := hex.choose_spec.2; omega
    · exact heq
    · have := nat_intervals_disjoint_of_gap hab hgap hgt; have := hex.choose_spec.1; omega
  refine ⟨y, fun j i hi1 hi2 ↦ ?_⟩
  have hsum0 : (∑ r ∈ Finset.range N, (pentagonDist ((pentagonShift^[i] y).seq r)
      ((pentagonShift^[i - a j] (x j)).seq r) : ℝ) / (8 : ℝ) ^ r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have := Finset.mem_range.mp hr
      rw [pentagonShift_iterate_seq, pentagonShift_iterate_seq,
        hy_eq j (r + i) (by omega) (by omega), show r + i - a j = r + (i - a j) by omega,
        pentagonDist_self, Nat.cast_zero, zero_div]
  have hle := pentagonShiftDist_le_sum_range_add_tail
    (pentagonShift^[i] y) (pentagonShift^[i - a j] (x j)) N
  rw [hsum0, zero_add] at hle; exact hle.trans_lt hN

/-- Uniform i.i.d. Bernoulli probability measure on `PentagonShiftSpace`. -/
noncomputable def pentagonMeasure : Measure PentagonShiftSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 5))).map
    pentagonHomeomorph.symm.toMeasurableEquiv

/-- Definitional unfolding of `pentagonMeasure`. -/
lemma pentagonMeasure_def :
    pentagonMeasure = (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 5))).map
      pentagonHomeomorph.symm.toMeasurableEquiv := by rfl

instance instIsProbabilityMeasurePentagonMeasure : IsProbabilityMeasure pentagonMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    pentagonHomeomorph.symm.toMeasurableEquiv.measurable.aemeasurable).mpr inferInstance

/-- `pentagonShift` is ergodic with respect to `pentagonMeasure`. -/
theorem ergodic_pentagonShift : Ergodic pentagonShift pentagonMeasure :=
  MeasurePreserving.ergodic_of_ergodic_semiconj
    ⟨pentagonHomeomorph.symm.toMeasurableEquiv.measurable, rfl⟩
    (Measure.ergodic_shift_infinitePi_const (uniformOn (Set.univ : Set (Fin 5))))
    continuous_pentagonShift.measurable
    fun ω ↦ PentagonShiftSpace.ext (funext fun k ↦ TauCeti.Probability.shift_apply ω k)

/-- Clopen cylinder `U a = {x | pentagonDist (x.seq 0) a ≤ 1}` of `3` adjacent symbols in `Fin 5`.
-/
def pentagonCylinder (a : Fin 5) : Set PentagonShiftSpace :=
  {x : PentagonShiftSpace | pentagonDist (x.seq 0) a ≤ 1}

/-- Definitional unfolding of `pentagonCylinder`. -/
lemma pentagonCylinder_def (a : Fin 5) :
    pentagonCylinder a = {x : PentagonShiftSpace | pentagonDist (x.seq 0) a ≤ 1} := by rfl

/-- Membership characterization for `pentagonCylinder`. -/
@[simp, grind =]
lemma mem_pentagonCylinder_iff {a : Fin 5} {x : PentagonShiftSpace} :
    x ∈ pentagonCylinder a ↔ pentagonDist (x.seq 0) a ≤ 1 := by rfl

private lemma continuous_pentagon_coord (k : ℕ) :
    Continuous fun x : PentagonShiftSpace ↦ x.seq k :=
  (continuous_apply k).comp isInducing_pentagon_seq.continuous

/-- Finite `5`-element open cover `{pentagonCylinder a | a : Fin 5}` of `PentagonShiftSpace`. -/
noncomputable def pentagonOpenCover : Finset (Set PentagonShiftSpace) :=
  Finset.univ.image pentagonCylinder

/-- Definitional unfolding of `pentagonOpenCover`. -/
lemma pentagonOpenCover_def : pentagonOpenCover = Finset.univ.image pentagonCylinder := by rfl

/-- `pentagonOpenCover` is a finite open cover of `Set.univ : Set PentagonShiftSpace`. -/
theorem isOpenCover_pentagonOpenCover :
    IsOpenCover Set.univ (pentagonOpenCover : Set (Set PentagonShiftSpace)) :=
  ⟨fun _ hU ↦ let ⟨a, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    h ▸ (isOpen_discrete {b : Fin 5 | pentagonDist b a ≤ 1}).preimage (continuous_pentagon_coord 0),
   fun x _ ↦ Set.mem_sUnion.mpr ⟨pentagonCylinder (x.seq 0),
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    by simp [pentagonDist_self]⟩⟩

/-- Every member of `pentagonOpenCover` is bounded of diameter at most `5 / 2`. -/
theorem diam_pentagonOpenCover_le :
    ∀ U ∈ pentagonOpenCover, IsBounded U ∧ Metric.diam U ≤ 5 / 2 := fun _ _ ↦
  ⟨isCompact_univ.isBounded.subset (Set.subset_univ _),
   Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ by
    have h := pentagonShiftDist_le_sum_range_add_tail x y 0
    change pentagonShiftDist x y ≤ 5 / 2
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, div_one, zero_add] at h; linarith⟩

/-- Ball Lebesgue-number property of `pentagonOpenCover` at scale `ε₂ = 3 / 2`: every open
`(3 / 2)`-ball is contained in some member of `pentagonOpenCover`. -/
theorem lebesgue_ball_pentagonOpenCover (x : PentagonShiftSpace) :
    ∃ U ∈ pentagonOpenCover, Metric.ball x (3 / 2) ⊆ U := by
  refine ⟨pentagonCylinder (x.seq 0), Finset.mem_image_of_mem _ (Finset.mem_univ _), fun y hy ↦ ?_⟩
  have hlt : (pentagonDist (y.seq 0) (x.seq 0) : ℝ) < 2 :=
    (coord0_le_pentagonShiftDist y x).trans_lt ((Metric.mem_ball.mp hy).trans (by norm_num))
  have h2 : pentagonDist (y.seq 0) (x.seq 0) < 2 := by exact_mod_cast hlt
  exact mem_pentagonCylinder_iff.mpr (by omega)

/-- Diameter Lebesgue-number property of `pentagonOpenCover` at scale `ε₂ = 3 / 2`: every subset
of diameter at most `3 / 2` is contained in some member of `pentagonOpenCover`. -/
theorem lebesgue_diam_pentagonOpenCover {A : Set PentagonShiftSpace}
    (hdiam : Metric.diam A ≤ 3 / 2) : ∃ U ∈ pentagonOpenCover, A ⊆ U := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨pentagonCylinder 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), Set.empty_subset _⟩
  · refine ⟨pentagonCylinder (x.seq 0), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      fun y hy ↦ ?_⟩
    have hdist : dist y x ≤ 3 / 2 := (Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset (Set.subset_univ _)) hy hx).trans hdiam
    have hlt : (pentagonDist (y.seq 0) (x.seq 0) : ℝ) < 2 :=
      (coord0_le_pentagonShiftDist y x).trans_lt (lt_of_le_of_lt hdist (by norm_num))
    have h2 : pentagonDist (y.seq 0) (x.seq 0) < 2 := by exact_mod_cast hlt
    exact mem_pentagonCylinder_iff.mpr (by omega)

private def pentagonCons (s : Fin 5) (z : PentagonShiftSpace) : PentagonShiftSpace :=
  ⟨fun k ↦ match k with | 0 => s | k + 1 => z.seq k⟩

private lemma continuous_pentagonCons (s : Fin 5) : Continuous (pentagonCons s) :=
  isInducing_pentagon_seq.continuous_iff.mpr <| continuous_pi fun k ↦ by
    cases k with | zero => exact continuous_const | succ k => exact continuous_pentagon_coord k

private lemma pentagonMeasure_real_coord0_inter (s : Fin 5) {E : Set PentagonShiftSpace}
    (hE : MeasurableSet E) :
    pentagonMeasure.real ({x : PentagonShiftSpace | x.seq 0 = s} ∩ E) =
      (1 / 5 : ℝ) * pentagonMeasure.real (pentagonCons s ⁻¹' E) := by
  let p₅ : Measure (Fin 5) := uniformOn (Set.univ : Set (Fin 5))
  let ν := Measure.infinitePi fun _ : ℕ ↦ p₅
  let e := pentagonHomeomorph.symm.toMeasurableEquiv
  let consNat : Fin 5 × (ℕ → Fin 5) → (ℕ → Fin 5) :=
    fun q k ↦ match k with | 0 => q.1 | k + 1 => q.2 k
  have hmeas_cons : Measurable consNat := measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  have hprod : (p₅.prod ν).map consNat = ν := by
    refine Measure.eq_infinitePi _ fun I t ht ↦ ?_
    classical
    rw [Measure.map_apply hmeas_cons (MeasurableSet.pi I.countable_toSet fun i _ ↦ ht i)]
    let A : Set (Fin 5) := if 0 ∈ I then t 0 else Set.univ
    let J : Finset ℕ := I.preimage Nat.succ Nat.succ_injective.injOn
    have hpre : consNat ⁻¹' Set.pi I t = A ×ˢ Set.pi J (fun k ↦ t (k + 1)) := by
      ext ⟨a, ω⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, J,
        Finset.mem_preimage, A]
      exact ⟨fun h ↦ ⟨by split_ifs with h0 <;> [exact h 0 h0; exact Set.mem_univ a],
          fun k hk ↦ h (k + 1) hk⟩, fun ⟨ha, hω⟩ i hi ↦ by
            cases i with | zero => simpa [A, hi] using ha | succ k => exact hω k hi⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ ↦ ht (k + 1))]
    by_cases h0 : 0 ∈ I
    · rw [show I = insert 0 (J.image Nat.succ) by ext (_ | k) <;> simp [J, h0],
        Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      simp [A, h0]
    · rw [show I = J.image Nat.succ by ext (_ | k) <;> simp [J, h0],
        Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]; simp [A, h0]
  have hmeas_cyl : MeasurableSet {x : PentagonShiftSpace | x.seq 0 = s} :=
    (measurableSet_singleton s).preimage (continuous_pentagon_coord 0).measurable
  have hp5_pt : p₅ {s} = 1 / 5 := by
    rw [show p₅ = uniformOn (Set.univ : Set (Fin 5)) from rfl, uniformOn_univ,
      Measure.count_singleton]; norm_num
  have hμ : pentagonMeasure ({x : PentagonShiftSpace | x.seq 0 = s} ∩ E) =
      (1 / 5 : ℝ≥0∞) * pentagonMeasure (pentagonCons s ⁻¹' E) := by
    change (ν.map e) ({x : PentagonShiftSpace | x.seq 0 = s} ∩ E) =
      (1 / 5 : ℝ≥0∞) * (ν.map e) (pentagonCons s ⁻¹' E)
    rw [Measure.map_apply e.measurable (hmeas_cyl.inter hE),
      Measure.map_apply e.measurable ((continuous_pentagonCons s).measurable hE)]
    nth_rw 1 [← hprod]
    rw [Measure.map_apply hmeas_cons (e.measurable (hmeas_cyl.inter hE)),
      show consNat ⁻¹' (e ⁻¹' ({x | x.seq 0 = s} ∩ E)) =
        ({s} : Set (Fin 5)) ×ˢ (e ⁻¹' (pentagonCons s ⁻¹' E)) by
        ext ⟨a, ω⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨rfl, h2⟩ ↦ ⟨rfl, h2⟩⟩,
      Measure.prod_prod, hp5_pt]
  rw [Measure.real, hμ, ENNReal.toReal_mul, Measure.real]; norm_num

private def fiberCard {α : Type*} [DecidableEq α] (φ : Fin 5 → α) (c : α) : ℕ :=
  (Finset.univ.filter fun s : Fin 5 ↦ φ s = c).card

private lemma fiber_shannon_pentagon_ge {α : Type*} [DecidableEq α] (φ : Fin 5 → α)
    (hle3 : ∀ c : α, fiberCard φ c ≤ 3) :
    Real.negMulLog (3 / 5) + Real.negMulLog (2 / 5) ≤
      ∑ c ∈ Finset.univ.image φ, Real.negMulLog ((fiberCard φ c : ℝ) / 5) := by
  let m : Fin 5 → ℕ := fun s ↦ fiberCard φ (φ s)
  have hm_pos (s : Fin 5) : 1 ≤ m s :=
    Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
  have hsum_eq : ∑ c ∈ Finset.univ.image φ, Real.negMulLog ((fiberCard φ c : ℝ) / 5) =
      ∑ s : Fin 5, (-(1 / 5 : ℝ) * Real.log ((m s : ℝ) / 5)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ)
      (fun s _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ s))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : ∑ s ∈ Finset.univ.filter (fun s ↦ φ s = c), (-(1 / 5 : ℝ) * Real.log ((m s : ℝ) / 5))
        = ∑ _s ∈ Finset.univ.filter (fun s ↦ φ s = c),
            (-(1 / 5 : ℝ) * Real.log ((fiberCard φ c : ℝ) / 5)) :=
      Finset.sum_congr rfl fun s hs ↦ by dsimp only [m]; rw [(Finset.mem_filter.mp hs).2]
    rw [hc, Finset.sum_const, ← fiberCard, nsmul_eq_mul, Real.negMulLog]; ring
  rw [hsum_eq]
  let S₃ : Finset (Fin 5) := Finset.univ.filter fun s : Fin 5 ↦ m s = 3
  have hS₃_card : S₃.card ≤ 3 := by
    rcases S₃.eq_empty_or_nonempty with hemp | ⟨s₀, hs₀⟩
    · simp [hemp]
    · have hsub : S₃ ⊆ Finset.univ.filter (fun t : Fin 5 ↦ φ t = φ s₀) := fun s hs ↦ by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ s, ?_⟩; by_contra hne
        have hdisj : Disjoint (Finset.univ.filter fun t : Fin 5 ↦ φ t = φ s)
            (Finset.univ.filter fun t : Fin 5 ↦ φ t = φ s₀) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hun : ((Finset.univ.filter fun t : Fin 5 ↦ φ t = φ s) ∪
            (Finset.univ.filter fun t : Fin 5 ↦ φ t = φ s₀)).card ≤ 5 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
        have hms : (Finset.univ.filter fun t ↦ φ t = φ s).card = 3 := (Finset.mem_filter.mp hs).2
        have hms₀ : (Finset.univ.filter fun t ↦ φ t = φ s₀).card = 3 := (Finset.mem_filter.mp hs₀).2
        rw [Finset.card_union_of_disjoint hdisj, hms, hms₀] at hun; omega
      exact (Finset.card_le_card hsub).trans_eq (Finset.mem_filter.mp hs₀).2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin 5 ↦ m s = 3)]
  have h1 : ∑ s ∈ S₃, (-(1 / 5 : ℝ) * Real.log ((m s : ℝ) / 5)) =
      (S₃.card : ℝ) * (-(1 / 5 : ℝ) * Real.log (3 / 5)) := by
    have hc1 : ∑ s ∈ S₃, (-(1 / 5 : ℝ) * Real.log ((m s : ℝ) / 5)) =
        ∑ _s ∈ S₃, (-(1 / 5 : ℝ) * Real.log (3 / 5)) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]; norm_num
    rw [hc1, Finset.sum_const, nsmul_eq_mul]
  have h2 : ((5 - S₃.card : ℕ) : ℝ) * (-(1 / 5 : ℝ) * Real.log (2 / 5)) ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin 5 ↦ ¬m s = 3),
        (-(1 / 5 : ℝ) * Real.log ((m s : ℝ) / 5)) := by
    have hcard_c : (Finset.univ.filter fun s : Fin 5 ↦ ¬m s = 3).card = 5 - S₃.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (fun s : Fin 5 ↦ m s = 3)
      change S₃.card + (Finset.univ.filter fun s : Fin 5 ↦ ¬m s = 3).card = _ at htot
      rw [Finset.card_univ, Fintype.card_fin] at htot; omega
    rw [← hcard_c, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hne3 : m s ≠ 3 := (Finset.mem_filter.mp hs).2
    have hle2 : m s ≤ 2 := by have h3 : m s ≤ 3 := hle3 (φ s); omega
    have hlog := Real.log_le_log (div_pos (Nat.cast_pos.mpr (hm_pos s)) (by norm_num))
      (div_le_div_of_nonneg_right (by exact_mod_cast hle2) (by norm_num) : (m s : ℝ) / 5 ≤ 2 / 5)
    linarith
  have hlog23 : Real.log (2 / 5) ≤ Real.log (3 / 5) := Real.log_le_log (by norm_num) (by norm_num)
  have hcard_r : (S₃.card : ℝ) ≤ 3 := by exact_mod_cast hS₃_card
  rw [Nat.cast_sub (hS₃_card.trans (by omega))] at h2
  rw [h1]; simp only [Real.negMulLog]; nlinarith

/-- Every measurable finite partition refining `pentagonOpenCover` has dynamical entropy at least
`Real.negMulLog (3 / 5) + Real.negMulLog (2 / 5)` under `pentagonShift`, so
`openCoverMeasureEntropy` satisfies the same lower bound. -/
theorem openCoverMeasureEntropy_pentagon_ge :
    Real.negMulLog (3 / 5) + Real.negMulLog (2 / 5) ≤
      openCoverMeasureEntropy pentagonShift pentagonMeasure
        (pentagonOpenCover : Set (Set PentagonShiftSpace)) := by
  classical
  let c_low : ℝ := Real.negMulLog (3 / 5) + Real.negMulLog (2 / 5)
  have hmp := ergodic_pentagonShift.toMeasurePreserving
  obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card
    pentagonOpenCover.finite_toSet
    (fun U hU ↦ (isOpenCover_pentagonOpenCover.1 U hU).measurableSet)
    isOpenCover_pentagonOpenCover.2
  rw [openCoverMeasureEntropy_def]
  refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEqξ⟩ ↦ hEqξ ▸ ?_
  let profMap : PentagonShiftSpace → (Fin 5 → ξ.parts) :=
    fun z s ↦ ξ.indexedPartition.index (pentagonCons s z)
  let Prof : Finpartition (Set.univ : Set PentagonShiftSpace) := Finpartition.ofFibers profMap
  have hProf_meas : ∀ E ∈ Prof.parts, MeasurableSet E := fun E hE ↦ by
    obtain ⟨z₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
    rw [show profMap ⁻¹' {profMap z₀} = ⋂ s : Fin 5, pentagonCons s ⁻¹' (profMap z₀ s).1 by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff]
      exact forall_congr' fun s ↦ ξ.indexedPartition.mem_iff_index_eq.symm]
    exact MeasurableSet.iInter fun s ↦
      (continuous_pentagonCons s).measurable (hξ _ (profMap z₀ s).2)
  have hcond_ge (Q₀ : Finpartition (Set.univ : Set PentagonShiftSpace))
      (hQ₀ : ∀ D ∈ Q₀.parts, MeasurableSet D) :
      c_low ≤ condPartitionEntropy pentagonMeasure ξ (Q₀.preimage pentagonShift) := by
    let R₀ := Q₀ ⊓ Prof
    have hR₀_meas : ∀ D ∈ R₀.parts, MeasurableSet D :=
      fun _ hD ↦ Finpartition.measurableSet_of_mem_inf hQ₀ hProf_meas hD
    let R := R₀.preimage pentagonShift
    have hR_meas : ∀ B ∈ R.parts, MeasurableSet B :=
      fun _ hB ↦ Finpartition.measurableSet_of_mem_preimage hR₀_meas hmp.measurable hB
    refine le_trans ?_ (condPartitionEntropy_mono_right hξ hR_meas
      (Finpartition.preimage_mono inf_le_left _))
    have hinf_sum : partitionEntropy pentagonMeasure (ξ ⊓ R) =
        ∑ B ∈ R.parts, ∑ C ∈ ξ.parts, Real.negMulLog (pentagonMeasure.real (C ∩ B)) := by
      rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty,
        sum_erase_empty_image (ξ.parts ×ˢ R.parts) (fun bc ↦ bc.1 ∩ bc.2)
          (fun bc₁ h₁ bc₂ h₂ hne ↦ by
            rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
            · exact (ξ.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
                Set.inter_subset_left Set.inter_subset_left
            · exact (R.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
                fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
          _ (by simp), Finset.sum_product, Finset.sum_comm]
    rw [condPartitionEntropy_def, hinf_sum, partitionEntropy_def, ← Finset.sum_sub_distrib]
    have hB_ge (B : Set PentagonShiftSpace) (hB : B ∈ R.parts) :
        c_low * pentagonMeasure.real B ≤
          (∑ C ∈ ξ.parts, Real.negMulLog (pentagonMeasure.real (C ∩ B))) -
            Real.negMulLog (pentagonMeasure.real B) := by
      obtain ⟨hBne, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
      have hD_meas : MeasurableSet D := hR₀_meas D hD
      have hDne : D.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hBne (by rw [h0, Set.preimage_empty])
      obtain ⟨z₀, hz₀⟩ := hDne
      obtain ⟨E, hE, hDE⟩ := (inf_le_right : R₀ ≤ Prof) hD
      obtain ⟨_, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
      have hg_eq : ∀ z ∈ D, profMap z = profMap z₀ := fun z hz ↦ (hDE hz).trans (hDE hz₀).symm
      let φ : Fin 5 → Set PentagonShiftSpace := fun s ↦ (profMap z₀ s).1
      have hCB_real (C : Set PentagonShiftSpace) (hC : C ∈ ξ.parts) :
          pentagonMeasure.real (C ∩ pentagonShift ⁻¹' D) =
            ((fiberCard φ C : ℝ) / 5) * pentagonMeasure.real (pentagonShift ⁻¹' D) := by
        have hunion : C ∩ pentagonShift ⁻¹' D = ⋃ s ∈ (Finset.univ : Finset (Fin 5)),
            {x : PentagonShiftSpace | x.seq 0 = s} ∩ (C ∩ pentagonShift ⁻¹' D) := by ext x; simp
        rw [hunion, measureReal_biUnion_finset (μ := pentagonMeasure) (s := Finset.univ)
          (f := fun s : Fin 5 ↦ {x : PentagonShiftSpace | x.seq 0 = s} ∩ (C ∩ pentagonShift ⁻¹' D))
          (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.1.symm.trans hx₂.1))
          (fun s _ ↦ ((measurableSet_singleton s).preimage
            (continuous_pentagon_coord 0).measurable).inter
              ((hξ C hC).inter (hmp.measurable hD_meas)))]
        have hterm (s : Fin 5) (_ : s ∈ (Finset.univ : Finset (Fin 5))) :
            pentagonMeasure.real
              ({x : PentagonShiftSpace | x.seq 0 = s} ∩ (C ∩ pentagonShift ⁻¹' D)) =
              if φ s = C then (1 / 5 : ℝ) * pentagonMeasure.real D else 0 := by
          rw [pentagonMeasure_real_coord0_inter s ((hξ C hC).inter (hmp.measurable hD_meas)),
            show pentagonCons s ⁻¹' (C ∩ pentagonShift ⁻¹' D) = (pentagonCons s ⁻¹' C) ∩ D from rfl]
          by_cases hφ : φ s = C
          · rw [ite_eq_left hφ, Set.inter_eq_right.mpr fun z hz ↦
              hφ ▸ ξ.indexedPartition.mem_iff_index_eq.mpr (congrFun (hg_eq z hz) s)]
          · have hdisj_CD : Disjoint (pentagonCons s ⁻¹' C) D :=
              Set.disjoint_left.mpr fun z hzC hzD ↦ Set.disjoint_left.mp
                (ξ.disjoint (profMap z₀ s).2 hC hφ)
                (ξ.indexedPartition.mem_iff_index_eq.mpr (congrFun (hg_eq z hzD) s)) hzC
            rw [ite_eq_right hφ, hdisj_CD.inter_eq, measureReal_empty, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, ← fiberCard, nsmul_eq_mul,
          hmp.measureReal_preimage hD_meas.nullMeasurableSet]; ring
      have hexp (C : Set PentagonShiftSpace) (hC : C ∈ ξ.parts) :
          Real.negMulLog (pentagonMeasure.real (C ∩ pentagonShift ⁻¹' D)) =
            pentagonMeasure.real (pentagonShift ⁻¹' D) * Real.negMulLog ((fiberCard φ C : ℝ) / 5) +
            ((fiberCard φ C : ℝ) / 5) * Real.negMulLog (pentagonMeasure.real (pentagonShift ⁻¹' D))
            := by rw [hCB_real C hC, Real.negMulLog_mul]
      have hcard_sum : ∑ C ∈ ξ.parts, ((fiberCard φ C : ℝ) / 5) = 1 := by
        dsimp only [fiberCard]
        rw [← Finset.sum_div, ← Nat.cast_sum,
          ← Finset.card_eq_sum_card_fiberwise (fun s _ ↦ (profMap z₀ s).2),
          Finset.card_univ, Fintype.card_fin]; norm_num
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hcard_sum, one_mul, add_sub_cancel_right]
      have hsum_img : ∑ C ∈ ξ.parts, Real.negMulLog ((fiberCard φ C : ℝ) / 5) =
          ∑ C ∈ Finset.univ.image φ, Real.negMulLog ((fiberCard φ C : ℝ) / 5) := by
        symm; refine Finset.sum_subset (fun C hC ↦ by
            obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hC; exact (profMap z₀ s).2)
          fun C _ hnot ↦ ?_
        dsimp only [fiberCard]
        rw [Finset.eq_empty_of_forall_notMem fun s hs ↦
          hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (Finset.mem_filter.mp hs).2⟩)]; simp
      rw [hsum_img, mul_comm c_low]
      refine mul_le_mul_of_nonneg_left (fiber_shannon_pentagon_ge φ fun C ↦ ?_) measureReal_nonneg
      by_cases hCmem : C ∈ Finset.univ.image φ
      · obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.mp hCmem
        obtain ⟨U, hU, hCU⟩ := href (φ s₀) (profMap z₀ s₀).2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
        have hsub_b : (Finset.univ.filter fun s : Fin 5 ↦ φ s = φ s₀) ⊆
            Finset.univ.filter (fun s : Fin 5 ↦ pentagonDist s a ≤ 1) := fun s hs ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, mem_pentagonCylinder_iff.mp <| hCU <| by
            rw [← (Finset.mem_filter.mp hs).2]; exact ξ.indexedPartition.mem_index _⟩
        exact (Finset.card_le_card hsub_b).trans_eq (card_pentagonBall_eq_three a)
      · dsimp only [fiberCard]
        rw [Finset.eq_empty_of_forall_notMem fun s hs ↦
          hCmem (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (Finset.mem_filter.mp hs).2⟩)]; simp
    have hsum_R : ∑ B ∈ R.parts, pentagonMeasure.real B = 1 := by
      have hsup : (⋃ B ∈ R.parts, B) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
      simpa only [id_eq, hsup, probReal_univ] using
        (measureReal_biUnion_finset (μ := pentagonMeasure) (s := R.parts) (f := id)
          (fun _ h₁ _ h₂ hne ↦ R.disjoint h₁ h₂ hne) (fun B hB ↦ hR_meas B hB)).symm
    calc c_low = ∑ B ∈ R.parts, c_low * pentagonMeasure.real B := by
            rw [← Finset.mul_sum, hsum_R, mul_one]
      _ ≤ ∑ B ∈ R.parts, ((∑ C ∈ ξ.parts, Real.negMulLog (pentagonMeasure.real (C ∩ B))) -
            Real.negMulLog (pentagonMeasure.real B)) := Finset.sum_le_sum hB_ge
  have hn_ge : ∀ n : ℕ, (n : ℝ) * c_low ≤
      partitionEntropy pentagonMeasure (ξ.dynamicalRefinement pentagonShift n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hQn_meas : ∀ D ∈ (ξ.dynamicalRefinement pentagonShift n).parts, MeasurableSet D :=
        fun _ hD ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ hmp.measurable n hD
      rw [Finpartition.dynamicalRefinement_succ, partitionEntropy_inf_eq_add_condPartitionEntropy,
        hmp.partitionEntropy_preimage hQn_meas, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih (hcond_ge _ hQn_meas)
  rw [dynamicalPartitionEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨n, hn, hEq⟩ ↦ hEq ▸
    (le_div_iff₀ (Nat.cast_pos.mpr (Set.mem_Ici.mp hn))).mpr (by linarith [hn_ge n])

private def pentagonPieceIdx (p : Fin 5 × Fin 5) : Fin 4 :=
  if pentagonDist p.1 4 ≤ 1 ∧ pentagonDist p.2 1 ≤ 1 then 0
  else if pentagonDist p.1 2 ≤ 1 ∧ pentagonDist p.2 3 ≤ 1 then 1
  else if pentagonDist p.1 0 ≤ 1 ∧ pentagonDist p.2 4 ≤ 1 then 2
  else 3

private def pentagonSquareCenter : Fin 4 → Fin 5 × Fin 5 := ![(4, 1), (2, 3), (0, 4), (1, 0)]

private lemma pentagonPieceIdx_in_square (p : Fin 5 × Fin 5) :
    pentagonDist p.1 (pentagonSquareCenter (pentagonPieceIdx p)).1 ≤ 1 ∧
      pentagonDist p.2 (pentagonSquareCenter (pentagonPieceIdx p)).2 ≤ 1 := by revert p; decide

private lemma card_pentagonPieceIdx (r : Fin 4) :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ pentagonPieceIdx p = r).card =
      ![9, 8, 5, 3] r := by revert r; decide

private lemma dynSetCover_pentagon_sub_bowenBall (n : ℕ) {E : Set PentagonShiftSpace}
    (hE : E ∈ dynSetCover pentagonShift (pentagonOpenCover : Set (Set PentagonShiftSpace)) n) :
    ∃ c : PentagonShiftSpace, E ⊆ bowenBall pentagonShift n c (3 / 2) := by
  cases n with
  | zero => exact ⟨⟨fun _ ↦ 0⟩, by simp⟩
  | succ m =>
    obtain ⟨U, hU, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
    have hex : ∀ k : Fin (m + 1), ∃ a : Fin 5, pentagonCylinder a = U k := fun k ↦
      let ⟨a, _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU k)); ⟨a, heq⟩
    choose a ha_eq using hex
    let c : PentagonShiftSpace := ⟨fun j ↦ if hj : j < m + 1 then a ⟨j, hj⟩ else 0⟩
    refine ⟨c, fun x hx ↦ mem_bowenBall_iff.mpr fun k hk ↦ ?_⟩
    have hxU : pentagonShift^[k] x ∈ U ⟨k, hk⟩ := Set.mem_iInter.mp hx ⟨k, hk⟩
    rw [← ha_eq ⟨k, hk⟩, mem_pentagonCylinder_iff, pentagonShift_iterate_seq, zero_add] at hxU
    have hck : (pentagonShift^[k] c).seq 0 = a ⟨k, hk⟩ := by
      rw [pentagonShift_iterate_seq, zero_add]; simp [c, hk]
    have hle := pentagonShiftDist_le_coord0_add_tail (pentagonShift^[k] x) (pentagonShift^[k] c)
    rw [pentagonShift_iterate_seq, zero_add, hck] at hle
    have hxU_r : (pentagonDist (x.seq k) (a ⟨k, hk⟩) : ℝ) ≤ 1 := by exact_mod_cast hxU
    change pentagonShiftDist (pentagonShift^[k] x) (pentagonShift^[k] c) < 3 / 2; linarith

/-- Upper bound on Katok's upper scale entropy at `ε₂ = 3 / 2` via the `4`-piece two-step partition
refining `dynSetCover pentagonShift pentagonOpenCover 2`. -/
theorem katokUpperScaleEntropy_pentagon_le {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokUpperScaleEntropy pentagonMeasure pentagonShift (3 / 2) δ ≤
      ENNReal.ofReal ((Real.negMulLog (9 / 25) + Real.negMulLog (8 / 25) +
        Real.negMulLog (5 / 25) + Real.negMulLog (3 / 25)) / 2) := by
  classical
  let δ' : ℝ≥0∞ := δ / 2
  have hδ'0 : 0 < δ' := ENNReal.div_pos hδ0.ne' ENNReal.ofNat_ne_top
  have hδ'_lt : δ' < δ := ENNReal.half_lt_self hδ0.ne' (ne_top_of_lt hδ1)
  have hδ'1 : δ' < 1 := hδ'_lt.trans hδ1
  have hlt_sub : 1 - δ < 1 - δ' := ENNReal.sub_lt_of_lt_add hδ1.le <|
    (tsub_add_cancel_of_le hδ'1.le).symm.trans_lt <|
      ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hδ'_lt
  have hmincard (n : ℕ) :
      katokBallMincard pentagonMeasure pentagonShift n (3 / 2) δ ≤
        katokOpenCoverMincard pentagonMeasure pentagonShift n
          (pentagonOpenCover : Set (Set PentagonShiftSpace)) δ' := by
    refine le_iInf₂ fun 𝒢 ⟨h𝒢_sub, h𝒢_cov⟩ ↦ ?_
    choose center hcenter using fun E : 𝒢 ↦
      dynSetCover_pentagon_sub_bowenBall n (h𝒢_sub (Finset.mem_coe.mpr E.2))
    let S : Finset PentagonShiftSpace := 𝒢.attach.image center
    have hcov_S : 1 - δ < pentagonMeasure (⋃ c ∈ S, bowenBall pentagonShift n c (3 / 2)) :=
      lt_of_lt_of_le hlt_sub (h𝒢_cov.trans (measure_mono fun x hx ↦
        let ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
        Set.mem_iUnion₂.mpr ⟨center ⟨E, hE⟩,
          Finset.mem_image_of_mem center (Finset.mem_attach _ _), hcenter ⟨E, hE⟩ hxE⟩))
    exact (iInf₂_le S hcov_S).trans (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp)))
  have hkatok_le_rom :
      katokUpperScaleEntropy pentagonMeasure pentagonShift (3 / 2) δ ≤
        ENNReal.ofReal (romagnoliOpenCoverEntropy pentagonShift pentagonMeasure
          (pentagonOpenCover : Set (Set PentagonShiftSpace))) :=
    (EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦
        ENat.toENNReal_mono (hmincard n))).trans_eq <| by
      rw [← katokOpenCoverUpperEntropy_def]
      exact katokOpenCoverUpperEntropy_eq_romagnoliOpenCoverEntropy ergodic_pentagonShift
        pentagonOpenCover.finite_toSet
        (fun U hU ↦ (isOpenCover_pentagonOpenCover.1 U hU).measurableSet)
        isOpenCover_pentagonOpenCover.2 hδ'0 hδ'1
  let ev01 : PentagonShiftSpace → Fin 5 × Fin 5 := fun x ↦ (x.seq 0, x.seq 1)
  have hev01_cont : Continuous ev01 :=
    (continuous_pentagon_coord 0).prodMk (continuous_pentagon_coord 1)
  let g₂ : PentagonShiftSpace → Fin 4 := pentagonPieceIdx ∘ ev01
  have hg₂_cont : Continuous g₂ := continuous_of_discreteTopology.comp hev01_cont
  let Q₂ : Finpartition (Set.univ : Set PentagonShiftSpace) := Finpartition.ofFibers g₂
  have hQ₂_meas : ∀ C ∈ Q₂.parts, MeasurableSet C :=
    fun _ hC ↦ Finpartition.measurableSet_of_mem_ofFibers hg₂_cont.measurable hC
  have hQ₂_ref : IsCoverRefinement (Q₂.parts : Set (Set PentagonShiftSpace))
      (dynSetCover pentagonShift (pentagonOpenCover : Set (Set PentagonShiftSpace)) 2) := by
    intro C hC; obtain ⟨x₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
    let c := pentagonSquareCenter (g₂ x₀)
    let U : Fin 2 → Set PentagonShiftSpace := ![pentagonCylinder c.1, pentagonCylinder c.2]
    refine ⟨⋂ k : Fin 2, pentagonShift^[k.1] ⁻¹' U k,
      mem_dynSetCover_succ_iff.mpr ⟨U, fun k ↦ by
        fin_cases k <;> exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        rfl⟩, fun x hx ↦ Set.mem_iInter.mpr fun k ↦ ?_⟩
    have hgx : pentagonPieceIdx (x.seq 0, x.seq 1) = g₂ x₀ := hx
    have hsq := pentagonPieceIdx_in_square (x.seq 0, x.seq 1); rw [hgx] at hsq
    fin_cases k <;> [exact mem_pentagonCylinder_iff.mpr hsq.1;
      exact mem_pentagonCylinder_iff.mpr hsq.2]
  have hQ₂_ent : partitionEntropy pentagonMeasure Q₂ =
      Real.negMulLog (9 / 25) + Real.negMulLog (8 / 25) +
        Real.negMulLog (5 / 25) + Real.negMulLog (3 / 25) := by
    have hparts : Q₂.parts = (Finset.univ.image fun r : Fin 4 ↦ g₂ ⁻¹' {r}).erase ∅ := by
      ext B; simp only [Q₂, Finpartition.mem_ofFibers_parts, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, g₂ x, h⟩, ?_⟩
      rintro ⟨hB, r, rfl⟩; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
      exact ⟨x, by simpa using hx ▸ rfl⟩
    have heq_sum : ∑ B ∈ Q₂.parts, Real.negMulLog (pentagonMeasure.real B) =
        ∑ r : Fin 4, Real.negMulLog (pentagonMeasure.real (g₂ ⁻¹' {r})) :=
      hparts ▸ sum_erase_empty_image Finset.univ (fun r : Fin 4 ↦ g₂ ⁻¹' {r})
        (fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g₂) _ (by simp)
    have hprob_r (r : Fin 4) : pentagonMeasure.real (g₂ ⁻¹' {r}) = (![9, 8, 5, 3] r : ℝ) / 25 := by
      let p₅ : Measure (Fin 5) := uniformOn (Set.univ : Set (Fin 5))
      have hmap01 : pentagonMeasure.map ev01 = p₅.prod p₅ := by
        rw [pentagonMeasure_def, Measure.map_map hev01_cont.measurable
          pentagonHomeomorph.symm.toMeasurableEquiv.measurable]
        exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ p₅) (by decide)
      let Sr : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ pentagonPieceIdx p = r
      rw [show g₂ ⁻¹' {r} = ev01 ⁻¹' (Sr : Set (Fin 5 × Fin 5)) by ext x; simp [g₂, ev01, Sr],
        Measure.real, ← Measure.map_apply hev01_cont.measurable MeasurableSet.of_discrete, hmap01,
        show (Sr : Set (Fin 5 × Fin 5)) = ⋃ p ∈ Sr, ({p} : Set (Fin 5 × Fin 5)) by ext; simp,
        measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun _ _ ↦ MeasurableSet.of_discrete)]
      have hpt (p : Fin 5 × Fin 5) : (p₅.prod p₅) {p} = 1 / 25 := by
        dsimp only [p₅]
        rw [show ({p} : Set (Fin 5 × Fin 5)) = {p.1} ×ˢ {p.2} by ext ⟨a, b⟩; simp [Prod.ext_iff],
          Measure.prod_prod, uniformOn_univ, uniformOn_univ, Measure.count_singleton,
          Measure.count_singleton, Fintype.card_fin, one_div, one_div,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      rw [Finset.sum_congr rfl (fun p _ ↦ hpt p), Finset.sum_const, card_pentagonPieceIdx r,
        nsmul_eq_mul, ENNReal.toReal_mul]
      fin_cases r <;> norm_num
    rw [partitionEntropy_def, heq_sum, Fin.sum_univ_four, hprob_r 0, hprob_r 1, hprob_r 2,
      hprob_r 3]; norm_num
  exact hkatok_le_rom.trans <| ENNReal.ofReal_le_ofReal <|
    (romagnoliOpenCoverEntropy_le_div_openCoverStaticEntropy pentagonShift pentagonMeasure _
      (by omega : 1 ≤ 2)).trans <|
      div_le_div_of_nonneg_right
        ((openCoverStaticEntropy_le_partitionEntropy pentagonMeasure hQ₂_meas hQ₂_ref).trans_eq
          hQ₂_ent) (by norm_num)

private lemma pentagon_entropy_gap_pos :
    (Real.negMulLog (9 / 25) + Real.negMulLog (8 / 25) +
      Real.negMulLog (5 / 25) + Real.negMulLog (3 / 25)) / 2 <
    Real.negMulLog (3 / 5) + Real.negMulLog (2 / 5) := by
  have hl9 : Real.log (9 / 25) = 2 * Real.log 3 - 2 * Real.log 5 := by
    rw [show (9 / 25 : ℝ) = (3 : ℝ) ^ 2 / (5 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
  have hl8 : Real.log (8 / 25) = 3 * Real.log 2 - 2 * Real.log 5 := by
    rw [show (8 / 25 : ℝ) = (2 : ℝ) ^ 3 / (5 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
  have hl5 : Real.log (5 / 25) = -Real.log 5 := by
    rw [show (5 / 25 : ℝ) = (5 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hl3 : Real.log (3 / 25) = Real.log 3 - 2 * Real.log 5 := by
    rw [show (3 / 25 : ℝ) = 3 / (5 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
  have hl35 : Real.log (3 / 5) = Real.log 3 - Real.log 5 :=
    Real.log_div (by positivity) (by positivity)
  have hl25 : Real.log (2 / 5) = Real.log 2 - Real.log 5 :=
    Real.log_div (by positivity) (by positivity)
  have hdiff : (Real.negMulLog (3 / 5) + Real.negMulLog (2 / 5)) -
      (Real.negMulLog (9 / 25) + Real.negMulLog (8 / 25) +
        Real.negMulLog (5 / 25) + Real.negMulLog (3 / 25)) / 2 =
      (1 / 50 : ℝ) * (5 * Real.log 5 + 4 * Real.log 2 - 9 * Real.log 3) := by
    simp only [Real.negMulLog, hl9, hl8, hl5, hl3, hl35, hl25]; ring
  have hlog_eq : 5 * Real.log 5 + 4 * Real.log 2 - 9 * Real.log 3 = Real.log (50000 / 19683) := by
    rw [show (50000 / 19683 : ℝ) = ((5 : ℝ) ^ 5 * (2 : ℝ) ^ 4) / (3 : ℝ) ^ 9 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]; ring
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 50000 / 19683)]

/-- On `PentagonShiftSpace`, for every tolerance `δ ∈ (0, 1)`, both Katok lower and upper scale
entropies at the Lebesgue scale `ε₂ = 3 / 2` are strictly smaller than
`ENNReal.ofReal (openCoverMeasureEntropy pentagonShift pentagonMeasure pentagonOpenCover)`. -/
theorem katokUpperScaleEntropy_lt_pentagon {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokLowerScaleEntropy pentagonMeasure pentagonShift (3 / 2) δ ≤
        katokUpperScaleEntropy pentagonMeasure pentagonShift (3 / 2) δ ∧
      katokUpperScaleEntropy pentagonMeasure pentagonShift (3 / 2) δ <
        ENNReal.ofReal (openCoverMeasureEntropy pentagonShift pentagonMeasure
          (pentagonOpenCover : Set (Set PentagonShiftSpace))) := by
  refine ⟨katokLowerScaleEntropy_le_upper _ _ _ _,
    (katokUpperScaleEntropy_pentagon_le hδ0 hδ1).trans_lt ?_⟩
  have hlt := pentagon_entropy_gap_pos.trans_le openCoverMeasureEntropy_pentagon_ge
  have hnn : 0 ≤ (Real.negMulLog (9 / 25) + Real.negMulLog (8 / 25) +
      Real.negMulLog (5 / 25) + Real.negMulLog (3 / 25)) / 2 := by
    refine div_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) (by norm_num) <;>
      exact Real.negMulLog_nonneg (by norm_num) (by norm_num)
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

/-- **Standing-assumption counterexample to the non-invertible open-cover scale upper bound**:
there exist a nontrivial compact Borel metric space `(X, d)`, a continuous map `f : X → X` with
`Dynamics.HasSpecification f`, an `f`-ergodic Borel probability measure `μ`, scales `0 < ε₂ < ε₁`,
and a finite open cover `𝒰 : Finset (Set X)` of `Set.univ` with diameter `≤ ε₁` and Lebesgue
number `≥ ε₂` (in both the open-ball and subset-diameter senses) such that for every `δ ∈ (0, 1)`,
`katokLowerScaleEntropy μ f ε₂ δ ≤ katokUpperScaleEntropy μ f ε₂ δ` and
`katokUpperScaleEntropy μ f ε₂ δ < ENNReal.ofReal (openCoverMeasureEntropy f μ 𝒰)`. -/
theorem exists_counterexample_cover_entropy_upper :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : Nontrivial X) (f : X → X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (ε₁ ε₂ : ℝ) (𝒰 : Finset (Set X)),
      Continuous f ∧ HasSpecification f ∧ Ergodic f μ ∧
      0 < ε₂ ∧ ε₂ < ε₁ ∧
      IsOpenCover Set.univ (𝒰 : Set (Set X)) ∧
      (∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ ε₁) ∧
      (∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) ∧
      (∀ A : Set X, Metric.diam A ≤ ε₂ → ∃ U ∈ 𝒰, A ⊆ U) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ≥0∞) 1,
        katokLowerScaleEntropy μ f ε₂ δ ≤ katokUpperScaleEntropy μ f ε₂ δ ∧
          katokUpperScaleEntropy μ f ε₂ δ <
            ENNReal.ofReal (openCoverMeasureEntropy f μ (𝒰 : Set (Set X))) :=
  ⟨PentagonShiftSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    pentagonShift, pentagonMeasure, inferInstance, 5 / 2, 3 / 2, pentagonOpenCover,
    continuous_pentagonShift, hasSpecification_pentagonShift, ergodic_pentagonShift,
    by norm_num, by norm_num, isOpenCover_pentagonOpenCover, diam_pentagonOpenCover_le,
    lebesgue_ball_pentagonOpenCover, fun _ hA ↦ lebesgue_diam_pentagonOpenCover hA,
    fun _ hδ ↦ katokUpperScaleEntropy_lt_pentagon hδ.1 hδ.2⟩

/-! ### Part 2: Invertible Scaled Two-Sided Shift Counterexamples for Potential Spanning Sums -/

/-- Measure-theoretic `(n, ε)`-spanning partition sum $N_n^\mu(\psi, \delta, \varepsilon)$ with
potential `ψ : X → ℝ` at measure tolerance `δ : ℝ` and scale `ε : ℝ`: the infimum of
`∑ x ∈ E, Real.exp (Real.log (1 / ε) * birkhoffSum f ψ n x)` over all subsets `G ⊆ X` with
`ENNReal.ofReal (1 - δ) ≤ μ G` and all finite `(n, ε)`-spanning sets `E : Finset X` for `G`. -/
noncomputable def katokPotentialSpanSum {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : X → X) (ψ : X → ℝ) (n : ℕ) (δ ε : ℝ) : ℝ :=
  sInf {w : ℝ | ∃ G : Set X, ENNReal.ofReal (1 - δ) ≤ μ G ∧
    ∃ E : Finset X, IsMetricSpanning f G n ε (E : Set X) ∧
      w = ∑ x ∈ E, Real.exp (Real.log (1 / ε) * birkhoffSum f ψ n x)}

/-- Definitional unfolding of `katokPotentialSpanSum`. -/
lemma katokPotentialSpanSum_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : X → X) (ψ : X → ℝ) (n : ℕ) (δ ε : ℝ) :
    katokPotentialSpanSum μ f ψ n δ ε =
      sInf {w : ℝ | ∃ G : Set X, ENNReal.ofReal (1 - δ) ≤ μ G ∧
        ∃ E : Finset X, IsMetricSpanning f G n ε (E : Set X) ∧
          w = ∑ x ∈ E, Real.exp (Real.log (1 / ε) * birkhoffSum f ψ n x)} := by rfl

/-- Dedicated wrapper around `ℤ → Bool` equipped with `(1 / 10)` times the dyadically weighted
two-sided shift metric so that `diam ≤ 3 / 10 < 1 / 2` and all instances stay local. -/
@[ext]
structure ScaledBitShiftSpace where
  /-- Underlying bi-infinite `Bool`-valued sequence. -/
  seq : ℤ → Bool

/-- Rescaled weighted shift distance `(1 / 10) * shiftWeightedDist x.seq y.seq` on
`ScaledBitShiftSpace`. -/
noncomputable def scaledBitDist (x y : ScaledBitShiftSpace) : ℝ :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  (1 / 10 : ℝ) * shiftWeightedDist x.seq y.seq

/-- Definitional unfolding of `scaledBitDist`. -/
lemma scaledBitDist_def (x y : ScaledBitShiftSpace) :
    scaledBitDist x y =
      (let _ : MetricSpace Bool := boolDiscreteMetricSpace
       (1 / 10 : ℝ) * shiftWeightedDist x.seq y.seq) := by rfl

private lemma isOpen_scaledBit_iff (s : Set ScaledBitShiftSpace) :
    @IsOpen ScaledBitShiftSpace
        (TopologicalSpace.induced ScaledBitShiftSpace.seq Pi.topologicalSpace) s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, scaledBitDist x y < ε → y ∈ s := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine ⟨fun ⟨t, ht_open, hts⟩ x hx ↦ ?_, fun hs ↦ ?_⟩
  · subst hts; obtain ⟨ε, hε, hball⟩ := (isOpen_pi_iff_shiftWeightedDist t).mp ht_open x.seq hx
    exact ⟨ε / 10, by positivity, fun y hy ↦ hball y.seq (by dsimp [scaledBitDist] at hy; linarith)⟩
  · refine ⟨ScaledBitShiftSpace.mk ⁻¹' s,
      (isOpen_pi_iff_shiftWeightedDist _).mpr fun ω hω ↦ ?_, by ext ⟨_⟩; rfl⟩
    obtain ⟨ε, hε, hball⟩ := hs ⟨ω⟩ hω
    exact ⟨10 * ε, by positivity, fun η hη ↦ hball ⟨η⟩ (by dsimp [scaledBitDist]; linarith)⟩

noncomputable instance instMetricSpaceScaledBitShift : MetricSpace ScaledBitShiftSpace :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  @MetricSpace.ofDistTopology ScaledBitShiftSpace
    (TopologicalSpace.induced ScaledBitShiftSpace.seq Pi.topologicalSpace) scaledBitDist
    (fun x ↦ by simp [scaledBitDist])
    (fun x y ↦ by simp [scaledBitDist, shiftWeightedDist_comm])
    (fun x y z ↦ by dsimp [scaledBitDist]; linarith [shiftWeightedDist_triangle x.seq y.seq z.seq])
    (by exact isOpen_scaledBit_iff)
    fun {x y} h ↦ ScaledBitShiftSpace.ext <| funext fun n ↦ by
      dsimp only [scaledBitDist] at h
      have hw0 : shiftWeightedDist x.seq y.seq = 0 := by linarith
      have hle : dist (x.seq n) (y.seq n) / (2 : ℝ) ^ n.natAbs ≤ 0 := by
        simpa [hw0] using div_two_pow_le_shiftWeightedDist x.seq y.seq n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n.natAbs := by positivity
      have h0 : dist (x.seq n) (y.seq n) ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_right hle hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne', zero_mul] at hm
      exact eq_of_dist_eq_zero (le_antisymm h0 dist_nonneg)

private lemma isInducing_scaledBit_seq : Topology.IsInducing ScaledBitShiftSpace.seq := ⟨rfl⟩

private lemma bowenBall_scaledBit_half_eq_univ (f : ScaledBitShiftSpace → ScaledBitShiftSpace)
    (n : ℕ) (c : ScaledBitShiftSpace) : bowenBall f n c (1 / 2) = Set.univ := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hdiam_bool : Metric.diam (Set.univ : Set Bool) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ by
      change (if a = b then (0 : ℝ) else 1) ≤ 1; split_ifs <;> norm_num
  refine Set.eq_univ_of_forall fun y ↦ mem_bowenBall_iff.mpr fun k _ ↦ ?_
  change (1 / 10 : ℝ) * shiftWeightedDist (f^[k] y).seq (f^[k] c).seq < 1 / 2
  linarith [shiftWeightedDist_le_diam (f^[k] y).seq (f^[k] c).seq]

/-- Homeomorphism identifying `ScaledBitShiftSpace` with `ℤ → Bool` in the product topology. -/
def scaledBitHomeomorph : ScaledBitShiftSpace ≃ₜ (ℤ → Bool) where
  toFun := ScaledBitShiftSpace.seq
  invFun := ScaledBitShiftSpace.mk
  left_inv := by intro ⟨_⟩; rfl
  right_inv := by intro _; rfl
  continuous_toFun := by exact isInducing_scaledBit_seq.continuous
  continuous_invFun := by exact isInducing_scaledBit_seq.continuous_iff.mpr continuous_id

instance instCompactSpaceScaledBitShift : CompactSpace ScaledBitShiftSpace :=
  scaledBitHomeomorph.symm.compactSpace

instance instNontrivialScaledBitShift : Nontrivial ScaledBitShiftSpace :=
  ⟨⟨fun _ ↦ false⟩, ⟨fun _ ↦ true⟩,
    fun h ↦ by simpa using congrFun (congrArg ScaledBitShiftSpace.seq h) 0⟩

noncomputable instance instMeasurableSpaceScaledBitShift : MeasurableSpace ScaledBitShiftSpace :=
  borel ScaledBitShiftSpace

instance instBorelSpaceScaledBitShift : BorelSpace ScaledBitShiftSpace := ⟨rfl⟩

instance instStandardBorelSpaceScaledBitShift : StandardBorelSpace ScaledBitShiftSpace := by
  have : SecondCountableTopology ScaledBitShiftSpace := scaledBitHomeomorph.secondCountableTopology
  have : PolishSpace ScaledBitShiftSpace := inferInstance
  infer_instance

/-- Two-sided left shift homeomorphism `x ↦ (k ↦ x (k + 1))` on `ScaledBitShiftSpace`. -/
def scaledBitShift : ScaledBitShiftSpace ≃ₜ ScaledBitShiftSpace where
  toFun x := ⟨fun k ↦ x.seq (k + 1)⟩
  invFun x := ⟨fun k ↦ x.seq (k - 1)⟩
  left_inv := by
    intro x; exact ScaledBitShiftSpace.ext (funext fun k ↦ congrArg x.seq (Int.sub_add_cancel k 1))
  right_inv := by
    intro x; exact ScaledBitShiftSpace.ext (funext fun k ↦ congrArg x.seq (Int.add_sub_cancel k 1))
  continuous_toFun := by
    exact isInducing_scaledBit_seq.continuous_iff.mpr <|
      continuous_pi fun k ↦ (continuous_apply (k + 1)).comp isInducing_scaledBit_seq.continuous
  continuous_invFun := by
    exact isInducing_scaledBit_seq.continuous_iff.mpr <|
      continuous_pi fun k ↦ (continuous_apply (k - 1)).comp isInducing_scaledBit_seq.continuous

/-- Definitional action of `scaledBitShift` on points. -/
lemma scaledBitShift_def (x : ScaledBitShiftSpace) :
    scaledBitShift x = ⟨fun k ↦ x.seq (k + 1)⟩ := by rfl

/-- Coordinatewise evaluation of `scaledBitShift`. -/
@[simp, grind =]
lemma scaledBitShift_seq (x : ScaledBitShiftSpace) (k : ℤ) :
    (scaledBitShift x).seq k = x.seq (k + 1) := by rfl

/-- `scaledBitShift` satisfies the specification property (`Dynamics.HasSpecification`). -/
theorem hasSpecification_scaledBitShift : HasSpecification ⇑scaledBitShift := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let mZ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  exact (@hasSpecification_iff_of_homeomorph_compactSpace (ℤ → Bool) ScaledBitShiftSpace
    mZ.toPseudoMetricSpace inferInstance inferInstance inferInstance scaledBitHomeomorph.symm
    ⇑(twoSidedShift Bool) ⇑scaledBitShift (fun _ ↦ rfl)).mp
    (hasSpecification_twoSidedShift_weighted Bool)

/-- Uniform i.i.d. Bernoulli probability measure on `ScaledBitShiftSpace`. -/
noncomputable def scaledBitMeasure : Measure ScaledBitShiftSpace :=
  (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool)).map
    scaledBitHomeomorph.symm.toMeasurableEquiv

/-- Definitional unfolding of `scaledBitMeasure`. -/
lemma scaledBitMeasure_def :
    scaledBitMeasure = (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool)).map
      scaledBitHomeomorph.symm.toMeasurableEquiv := by rfl

instance instIsProbabilityMeasureScaledBitMeasure : IsProbabilityMeasure scaledBitMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    scaledBitHomeomorph.symm.toMeasurableEquiv.measurable.aemeasurable).mpr inferInstance

private def projIntToNat (x : ℤ → Bool) (n : ℕ) : Bool := x (n : ℤ)

private lemma measurePreserving_projIntToNat :
    MeasurePreserving projIntToNat
      (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool))
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) :=
  ⟨measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n : ℤ),
    Measure.map_infinitePi_infinitePi_of_inj Int.ofNat_injective⟩

private lemma ergodic_twoSidedShift_bool :
    Ergodic ⇑(twoSidedShift Bool)
      (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool)) := by
  let p₂ : Measure Bool := uniformOn (Set.univ : Set Bool)
  let νZ := Measure.infinitePi fun _ : ℤ ↦ p₂
  let νN := Measure.infinitePi fun _ : ℕ ↦ p₂
  have hmpZ : MeasurePreserving ⇑(twoSidedShift Bool) νZ νZ :=
    ⟨(twoSidedShift Bool).continuous.measurable,
      Measure.map_infinitePi_infinitePi_of_inj (add_left_injective (1 : ℤ))⟩
  let shNeg : ℕ → (ℤ → Bool) → (ℕ → Bool) := fun M x n ↦ x ((n : ℤ) - (M : ℤ))
  have hshNeg_meas (M : ℕ) : Measurable (shNeg M) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply ((n : ℤ) - (M : ℤ))
  let 𝒜 : Set (Set (ℤ → Bool)) :=
    {A | ∃ (M : ℕ) (C : Set (ℕ → Bool)), MeasurableSet C ∧ A = shNeg M ⁻¹' C}
  have h𝒜_alg : IsSetAlgebra 𝒜 :=
    { empty_mem := ⟨0, ∅, .empty, rfl⟩
      compl_mem := fun {_} ⟨M, C, hC, hA⟩ ↦ ⟨M, Cᶜ, hC.compl, hA ▸ rfl⟩
      union_mem := fun {_ _} ⟨M₁, C₁, hC₁, hA₁⟩ ⟨M₂, C₂, hC₂, hA₂⟩ ↦ by
        let M := max M₁ M₂
        refine ⟨M, (TauCeti.Probability.shift Bool)^[M - M₁] ⁻¹' C₁ ∪
          (TauCeti.Probability.shift Bool)^[M - M₂] ⁻¹' C₂,
          (TauCeti.Probability.measurable_shift_iterate (M - M₁) hC₁).union
            (TauCeti.Probability.measurable_shift_iterate (M - M₂) hC₂), ?_⟩
        have hrel (m : ℕ) (hm : m ≤ M) (D : Set (ℕ → Bool)) :
            shNeg M ⁻¹' ((TauCeti.Probability.shift Bool)^[M - m] ⁻¹' D) = shNeg m ⁻¹' D := by
          ext x; simp only [Set.mem_preimage]
          suffices (TauCeti.Probability.shift Bool)^[M - m] (shNeg M x) = shNeg m x by rw [this]
          funext n; rw [TauCeti.Probability.shift_iterate_apply]
          exact congrArg x (by dsimp [shNeg]; omega)
        rw [hA₁, hA₂, Set.preimage_union, hrel M₁ (le_max_left _ _), hrel M₂ (le_max_right _ _)] }
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = MeasurableSpace.pi := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun _ ⟨M, _, hC, hA⟩ ↦
        hA ▸ hshNeg_meas M hC)
      (iSup_le fun z ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s hs ↦ ?_)
    let M : ℕ := z.natAbs
    let n : ℕ := (z + (M : ℤ)).toNat
    have hzn : (n : ℤ) - (M : ℤ) = z := by dsimp [M, n]; omega
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨M, (fun y : ℕ → Bool ↦ y n) ⁻¹' s, measurable_pi_apply n hs, by
        ext x; simp only [Set.mem_preimage]; dsimp only [shNeg]; rw [hzn]⟩
  rw [hmpZ.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜_alg h𝒜_gen]
  rintro A ⟨M, C, hC, rfl⟩
  have hErgN : Ergodic (TauCeti.Probability.shift Bool) νN :=
    Measure.ergodic_shift_infinitePi_const p₂
  have hiterM : (⇑(twoSidedShift Bool))^[M] ⁻¹' (shNeg M ⁻¹' C) = projIntToNat ⁻¹' C := by
    ext x; simp only [Set.mem_preimage]
    suffices shNeg M ((⇑(twoSidedShift Bool))^[M] x) = projIntToNat x by rw [this]
    funext n; dsimp only [shNeg, projIntToNat]; rw [twoSidedShift_iterate_apply]
    exact congrArg x (by omega)
  have hA_real : νZ.real (shNeg M ⁻¹' C) = νN.real C := by
    rw [← (hmpZ.iterate M).measureReal_preimage (hshNeg_meas M hC).nullMeasurableSet,
      hiterM, measurePreserving_projIntToNat.measureReal_preimage hC.nullMeasurableSet]
  have hinter_real (k : ℕ) :
      νZ.real ((shNeg M ⁻¹' C) ∩ (⇑(twoSidedShift Bool))^[k] ⁻¹' (shNeg M ⁻¹' C)) =
        νN.real (C ∩ (TauCeti.Probability.shift Bool)^[k] ⁻¹' C) := by
    have hm_inter : MeasurableSet
        ((shNeg M ⁻¹' C) ∩ (⇑(twoSidedShift Bool))^[k] ⁻¹' (shNeg M ⁻¹' C)) :=
      (hshNeg_meas M hC).inter ((hmpZ.iterate k).measurable (hshNeg_meas M hC))
    have hcomm : (⇑(twoSidedShift Bool))^[M] ⁻¹'
        ((⇑(twoSidedShift Bool))^[k] ⁻¹' (shNeg M ⁻¹' C)) =
        (⇑(twoSidedShift Bool))^[k] ⁻¹' ((⇑(twoSidedShift Bool))^[M] ⁻¹' (shNeg M ⁻¹' C)) := by
      ext x; simp only [Set.mem_preimage, ← Function.iterate_add_apply, Nat.add_comm]
    have hsemik : (⇑(twoSidedShift Bool))^[k] ⁻¹' (projIntToNat ⁻¹' C) =
        projIntToNat ⁻¹' ((TauCeti.Probability.shift Bool)^[k] ⁻¹' C) := by
      ext x; simp only [Set.mem_preimage]
      suffices projIntToNat ((⇑(twoSidedShift Bool))^[k] x) =
          (TauCeti.Probability.shift Bool)^[k] (projIntToNat x) by rw [this]
      funext n; rw [TauCeti.Probability.shift_iterate_apply, projIntToNat,
        twoSidedShift_iterate_apply]; exact congrArg x (by omega)
    rw [← (hmpZ.iterate M).measureReal_preimage hm_inter.nullMeasurableSet,
      Set.preimage_inter, hcomm, hiterM, hsemik, ← Set.preimage_inter,
      measurePreserving_projIntToNat.measureReal_preimage
        (hC.inter (TauCeti.Probability.measurable_shift_iterate k hC)).nullMeasurableSet]
  have hlim := (hErgN.toMeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter.mp hErgN)
    C C hC hC
  simpa only [hA_real, hinter_real, probReal_univ, mul_one, sq, Set.inter_comm] using hlim

/-- `scaledBitShift` is ergodic with respect to `scaledBitMeasure`. -/
theorem ergodic_scaledBitShift : Ergodic ⇑scaledBitShift scaledBitMeasure :=
  MeasurePreserving.ergodic_of_ergodic_semiconj
    ⟨scaledBitHomeomorph.symm.toMeasurableEquiv.measurable, rfl⟩ ergodic_twoSidedShift_bool
    scaledBitShift.continuous.measurable fun _ ↦ rfl

/-- Kolmogorov–Sinai entropy of `(scaledBitShift, scaledBitMeasure)` equals `log 2`. -/
theorem kolmogorovSinaiEntropy_scaledBitShift :
    kolmogorovSinaiEntropy ⇑scaledBitShift scaledBitMeasure = ENNReal.ofReal (Real.log 2) := by
  let p₂ : Measure Bool := uniformOn (Set.univ : Set Bool)
  let νZ := Measure.infinitePi fun _ : ℤ ↦ p₂
  have hmpZ := ergodic_twoSidedShift_bool.toMeasurePreserving
  have hcongr := hmpZ.kolmogorovSinaiEntropy_congr_equiv ergodic_scaledBitShift.toMeasurePreserving
    ⟨scaledBitHomeomorph.symm.toMeasurableEquiv.measurable, scaledBitMeasure_def.symm⟩
    (fun _ ↦ rfl)
  rw [← hcongr]
  refine le_antisymm ?_ ?_
  · have her : (kolmogorovSinaiEntropy ⇑(twoSidedShift Bool) νZ : EReal) ≤
        ((ENNReal.ofReal (Real.log 2) : ℝ≥0∞) : EReal) := by
      refine (kolmogorovSinaiEntropy_le_coverEntropy (twoSidedShift Bool).continuous hmpZ).trans ?_
      rw [coverEntropy_twoSidedShift_univ Bool, Fintype.card_bool, Nat.cast_ofNat,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal,
        ite_eq_right (by norm_num), EReal.coe_ennreal_ofReal,
        max_eq_left (Real.log_nonneg one_le_two)]
    simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal her
  · have hle := (measurePreserving_shift_infinitePi p₂).kolmogorovSinaiEntropy_le_of_semiconj
      (T := ⇑(twoSidedShift Bool)) measurePreserving_projIntToNat
      (fun x ↦ funext fun n ↦ by simp [projIntToNat, TauCeti.Probability.shift_apply])
    rwa [kolmogorovSinaiEntropy_shift_bool_uniform] at hle

private lemma katokPotentialSpanSum_const_scaledBit (c : ℝ) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    katokPotentialSpanSum scaledBitMeasure ⇑scaledBitShift (fun _ ↦ c) n δ (1 / 2) =
      Real.exp (Real.log 2 * ((n : ℝ) * c)) := by
  have hbirk (x : ScaledBitShiftSpace) :
      birkhoffSum ⇑scaledBitShift (fun _ ↦ c) n x = (n : ℝ) * c := by simp [birkhoffSum]
  let val : ℝ := Real.exp (Real.log 2 * ((n : ℝ) * c))
  let S : Set ℝ := {w : ℝ | ∃ G : Set ScaledBitShiftSpace,
    ENNReal.ofReal (1 - δ) ≤ scaledBitMeasure G ∧
    ∃ E : Finset ScaledBitShiftSpace, IsMetricSpanning ⇑scaledBitShift G n (1 / 2) (E : Set _) ∧
      w = ∑ x ∈ E, Real.exp (Real.log (1 / (1 / 2 : ℝ)) *
        birkhoffSum ⇑scaledBitShift (fun _ ↦ c) n x)}
  change sInf S = val
  have hmem_val : val ∈ S := by
    let x₀ : ScaledBitShiftSpace := ⟨fun _ ↦ false⟩
    refine ⟨Set.univ, by simpa using hδ0, {x₀}, fun y _ ↦ ⟨x₀, by simp, ?_⟩, by simp [val, hbirk]⟩
    rw [bowenBall_scaledBit_half_eq_univ]; exact Set.mem_univ y
  have hle_all : ∀ w ∈ S, val ≤ w := by
    rintro _ ⟨G, hG, E, hE, rfl⟩
    have hGne : G.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hG
      exact not_lt_of_ge hG (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨y₀, hy₀⟩ := hGne; obtain ⟨x₀, hx₀E, _⟩ := hE y₀ hy₀
    have hpos_c : 1 ≤ E.card := Finset.card_pos.mpr ⟨x₀, Finset.mem_coe.mp hx₀E⟩
    simp_rw [show Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 by norm_num, hbirk,
      Finset.sum_const, nsmul_eq_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast hpos_c)
  exact le_antisymm (csInf_le ⟨val, hle_all⟩ hmem_val) (le_csInf ⟨val, hmem_val⟩ hle_all)

private lemma katokScaleEntropy_scaledBit_half_eq_zero {δ : ℝ≥0∞} (hδ0 : 0 < δ) :
    katokLowerScaleEntropy scaledBitMeasure ⇑scaledBitShift (1 / 2) δ = 0 ∧
      katokUpperScaleEntropy scaledBitMeasure ⇑scaledBitShift (1 / 2) δ = 0 := by
  have hup0 : katokUpperScaleEntropy scaledBitMeasure ⇑scaledBitShift (1 / 2) δ = 0 := by
    have hcard1 (n : ℕ) : katokBallMincard scaledBitMeasure ⇑scaledBitShift n (1 / 2) δ ≤ 1 := by
      let x₀ : ScaledBitShiftSpace := ⟨fun _ ↦ false⟩
      have hcov : 1 - δ < scaledBitMeasure (⋃ x ∈ ({x₀} : Finset ScaledBitShiftSpace),
          bowenBall ⇑scaledBitShift n x (1 / 2)) := by
        simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
          bowenBall_scaledBit_half_eq_univ, measure_univ]
        exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0.ne'
      exact (iInf₂_le ({x₀} : Finset ScaledBitShiftSpace) hcov).trans (by simp)
    rw [katokUpperScaleEntropy_def]
    have hle : expGrowthSup (fun n ↦
        (katokBallMincard scaledBitMeasure ⇑scaledBitShift n (1 / 2) δ : ℝ≥0∞)) ≤ 0 :=
      (expGrowthSup_monotone fun n ↦
        (ENat.toENNReal_mono (hcard1 n)).trans_eq ENat.toENNReal_one).trans_eq
          (expGrowthSup_const one_ne_zero ENNReal.one_ne_top)
    exact nonpos_iff_eq_zero.mp ((EReal.toENNReal_le_toENNReal hle).trans_eq EReal.toENNReal_zero)
  exact ⟨nonpos_iff_eq_zero.mp ((katokLowerScaleEntropy_le_upper _ _ _ _).trans_eq hup0), hup0⟩

/-- **Invertible specification counterexample to the literal swapped-argument inequality**
(`ψ = 0 ≥ 0`, `ε = 1 / 2 ∈ (0, 1)`): on `ScaledBitShiftSpace`, `scaledBitShift` is a homeomorphism
with `Dynamics.HasSpecification` and ergodic Borel probability measure `scaledBitMeasure`, the zero
potential `ψ = 0` is continuous and nonnegative with `∫ ψ dμ = 0`, for every `δ ∈ (0, 1)` and
every `n : ℕ` the normalized log potential spanning sum `(1 / n) * log N_n^μ(0, δ / 2, 1 / 2)` is
identically `0`, yet the swapped-argument entropies `h̲_μ(f, δ, 1 / 2)` and `h̄_μ(f, δ, 1 / 2)`
converge to `ENNReal.ofReal (Real.log 2) > 0` as `δ → 0⁺`. -/
theorem counterexample_potential_span_swapped_args :
    HasSpecification ⇑scaledBitShift ∧
      Ergodic ⇑scaledBitShift scaledBitMeasure ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
        (1 / (n : ℝ)) * Real.log
          (katokPotentialSpanSum scaledBitMeasure ⇑scaledBitShift (0 : C(ScaledBitShiftSpace, ℝ))
            n (δ / 2) (1 / 2)) = 0) ∧
      Tendsto (fun δ : ℝ ↦ katokLowerScaleEntropy scaledBitMeasure ⇑scaledBitShift δ (1 / 2))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.log 2))) ∧
      Tendsto (fun δ : ℝ ↦ katokUpperScaleEntropy scaledBitMeasure ⇑scaledBitShift δ (1 / 2))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.log 2))) ∧
      0 < Real.log 2 + Real.log (1 / (4 * (1 / 2 : ℝ))) *
          ∫ x, (0 : C(ScaledBitShiftSpace, ℝ)) x ∂scaledBitMeasure := by
  refine ⟨hasSpecification_scaledBitShift, ergodic_scaledBitShift, ?_, ?_, ?_,
    by simp [Real.log_pos one_lt_two]⟩
  · intro δ hδ n
    have h1 : katokPotentialSpanSum scaledBitMeasure ⇑scaledBitShift (fun _ ↦ (0 : ℝ))
        n (δ / 2) (1 / 2) = 1 := by
      simpa using katokPotentialSpanSum_const_scaledBit 0 n (by linarith [hδ.1])
        (by linarith [hδ.2])
    change (1 / (n : ℝ)) * Real.log
      (katokPotentialSpanSum scaledBitMeasure ⇑scaledBitShift (fun _ ↦ (0 : ℝ))
        n (δ / 2) (1 / 2)) = 0
    rw [h1, Real.log_one, mul_zero]
  · rw [← kolmogorovSinaiEntropy_scaledBitShift]
    exact tendsto_katokLowerScaleEntropy_eq_kolmogorovSinaiEntropy
      ergodic_scaledBitShift (by norm_num) (by norm_num)
  · rw [← kolmogorovSinaiEntropy_scaledBitShift]
    exact tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy
      ergodic_scaledBitShift (by norm_num) (by norm_num)

/-- **Invertible specification counterexample for negative potentials even under standard Katok
argument order `(f, ε, δ)`** (`ψ = -1`, `ε = 1 / 2 ∈ (0, 1)`): on `ScaledBitShiftSpace`, for the
continuous constant potential `ψ = -1` and every `δ ∈ (0, 1)`:
- `(1 / n) * log N_n^μ(ψ, δ / 2, 1 / 2) = -log 2` for every `n ≥ 1` (hence converges to `-log 2`
  as `n → ∞`, and subsequently as `δ → 0⁺`);
- both `katokLowerScaleEntropy` and `katokUpperScaleEntropy` at `(1 / 2, ENNReal.ofReal δ)` equal
  `0`;
- the right-hand side `0 + log(1 / (4 * (1 / 2))) * ∫ ψ dμ` equals `+log 2`, strictly exceeding
  `-log 2`. -/
theorem counterexample_potential_span_neg_potential :
    let ψ : C(ScaledBitShiftSpace, ℝ) := ContinuousMap.const ScaledBitShiftSpace (-1 : ℝ)
    HasSpecification ⇑scaledBitShift ∧
      Ergodic ⇑scaledBitShift scaledBitMeasure ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        katokLowerScaleEntropy scaledBitMeasure ⇑scaledBitShift (1 / 2) (ENNReal.ofReal δ) = 0 ∧
        katokUpperScaleEntropy scaledBitMeasure ⇑scaledBitShift (1 / 2) (ENNReal.ofReal δ) = 0 ∧
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
            (katokPotentialSpanSum scaledBitMeasure ⇑scaledBitShift ψ n (δ / 2) (1 / 2)))
          atTop (𝓝 (-Real.log 2))) ∧
      -Real.log 2 < 0 + Real.log (1 / (4 * (1 / 2 : ℝ))) * ∫ x, ψ x ∂scaledBitMeasure := by
  intro ψ; refine ⟨hasSpecification_scaledBitShift, ergodic_scaledBitShift, ?_, ?_⟩
  · intro δ hδ
    have h0 := katokScaleEntropy_scaledBit_half_eq_zero (ENNReal.ofReal_pos.mpr hδ.1)
    refine ⟨h0.1, h0.2, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : katokPotentialSpanSum scaledBitMeasure ⇑scaledBitShift ψ n (δ / 2) (1 / 2) =
        Real.exp (Real.log 2 * ((n : ℝ) * (-1))) :=
      katokPotentialSpanSum_const_scaledBit (-1) n (by linarith [hδ.1]) (by linarith [hδ.2])
    rw [hexp, Real.log_exp]; field_simp
  · rw [show ∫ x, ψ x ∂scaledBitMeasure = -1 by simp [ψ],
      show Real.log (1 / (4 * (1 / 2 : ℝ))) = -Real.log 2 by
        rw [show (1 / (4 * (1 / 2 : ℝ))) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]]
    linarith [Real.log_pos one_lt_two]

end Papers.arxiv_2407_15027
