module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.CombiningStoch
public import CslibFrontier.Probability.Product
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of Data-Dependent Bernoulli Prefix Sums (Lemma 7.2 / `Lemma_RandAlg`)

This module formalizes Lemma 7.2 (`Lemma_RandAlg`, `main.tex:750–797`) of Skachkov, Ponomaryov,
Dorn, and Demin (arXiv:2410.01760), together with the quantitative non-asymptotic upper bound used
in Lemma 7.3 (`Lemma_MainResult`).

Given i.i.d. Bernoulli(`γ`) bits `ξ : Fin T → Bool` and an arbitrary (possibly non-adapted,
omniscient) deterministic stopping size `N : (Fin T → Bool) → ℕ` with `N ξ ≤ T`, we prove via
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul` (the multiplicative Chernoff bound) that for any
upper bound `μ₀ ≥ γ` and threshold `α > μ₀`,
`E[S(ξ, N(ξ))] ≤ θ(μ₀, α) + α · E[N(ξ)]`,
where `θ(μ₀, α) = exp(β) / (exp(β) - 1)²` with `δ = α / μ₀ - 1` and `β = δ² μ₀ / (2 + δ)`.
Combining this upper bound with its symmetric counterpart for `1 - ξ` yields the asymptotic
convergence `E[S(ξ, N_T(ξ))] / E[N_T(ξ)] → γ` as `E[N_T(ξ)] → +∞`.

## Main definitions

* `Papers.arxiv_2410_01760.bernoulliTuplePMF`: product distribution of `T` i.i.d. `Bernoulli(γ)`
  variables on `Fin T → Bool`.
* `Papers.arxiv_2410_01760.prefixOnes`: number `S(ξ, m)` of `true` entries among the first `m`
  coordinates of `ξ : Fin T → Bool`.
* `Papers.arxiv_2410_01760.expectedReal`: real-valued expectation over a finite `PMF`.
* `Papers.arxiv_2410_01760.chernoffTheta`: explicit geometric-series constant
  `exp(β) / (exp(β) - 1)²`.

## Main results

* `Papers.arxiv_2410_01760.bernoulli_prefixOnes_expect_le_of_le`: quantitative non-asymptotic
  upper bound `E[S(ξ, N(ξ))] ≤ chernoffTheta μ₀ α + α · E[N(ξ)]` for any `γ ≤ μ₀ < α`.
* `Papers.arxiv_2410_01760.bernoulli_prefixOnes_expect_ge`: symmetric lower bound.
* `Papers.arxiv_2410_01760.lemma_randAlg`: Lemma 7.2 (`Lemma_RandAlg`), convergence of
  `E[S(ξ, N_T(ξ))] / E[N_T(ξ)]` to `γ` as `E[N_T(ξ)] → +∞`.
-/

open Cslib.Probability.PMF Filter
open scoped ENNReal Topology

public section

namespace Papers.arxiv_2410_01760

/-! ### Definitions and basic finite-sum identities -/

/-- Product distribution of `T` i.i.d. `Bernoulli(γ)` Boolean random variables on `Fin T → Bool`. -/
@[expose] noncomputable def bernoulliTuplePMF (T : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    PMF (Fin T → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin T ↦ bernoulliPMF γ hγ0 hγ1

/-- Number `S(ξ, m)` of `true` values among the first `m` coordinates of `ξ : Fin T → Bool`. -/
@[expose] def prefixOnes {T : ℕ} (ξ : Fin T → Bool) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ ξ i = true).card

/-- Real-valued expectation of `f : ι → ℝ` under a finite probability mass function `p : PMF ι`. -/
@[expose] noncomputable def expectedReal {ι : Type*} [Fintype ι] (p : PMF ι) (f : ι → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

/-- Explicit Chernoff geometric-series constant `θ(μ₀, α) = exp(β) / (exp(β) - 1)²`, where
`δ = α / μ₀ - 1` and `β = δ² μ₀ / (2 + δ)`. -/
@[expose] noncomputable def chernoffTheta (μ₀ α : ℝ) : ℝ :=
  let δ := α / μ₀ - 1
  let β := δ ^ 2 * μ₀ / (2 + δ)
  Real.exp β / (Real.exp β - 1) ^ 2

theorem expectedReal_eq_sum {ι : Type*} [Fintype ι] (p : PMF ι) (f : ι → ℝ) :
    expectedReal p f = ∑ x, (p x).toReal * f x := rfl

theorem bernoulliTuplePMF_apply (T : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ξ : Fin T → Bool) :
    bernoulliTuplePMF T γ hγ0 hγ1 ξ = ∏ i : Fin T, bernoulliPMF γ hγ0 hγ1 (ξ i) := by
  unfold bernoulliTuplePMF
  exact Cslib.Probability.PMF.pi_apply _ _

theorem prefixOnes_le {T : ℕ} (ξ : Fin T → Bool) (m : ℕ) : prefixOnes ξ m ≤ m := by
  unfold prefixOnes
  have hsub : (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ ξ i = true).image Fin.val ⊆
      Finset.range m := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1
  calc (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ ξ i = true).card
      = ((Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ ξ i = true).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

theorem prefixOnes_add_not {T : ℕ} (ξ : Fin T → Bool) {m : ℕ} (hm : m ≤ T) :
    prefixOnes ξ m + prefixOnes (fun i ↦ !(ξ i)) m = m := by
  unfold prefixOnes
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ ξ i = true)
      (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ (!ξ i) = true) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    have hb₁ := (Finset.mem_filter.mp h₁).2.2
    have hb₂ := (Finset.mem_filter.mp h₂).2.2
    simp [hb₁] at hb₂
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ ξ i = true) ∪
      (Finset.univ.filter fun i : Fin T ↦ i.val < m ∧ (!ξ i) = true) =
      Finset.univ.filter fun i : Fin T ↦ i.val < m := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ξ i <;> simp
  rw [hunion]
  have himg : (Finset.univ.filter fun i : Fin T ↦ i.val < m).image Fin.val = Finset.range m := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; exact ⟨⟨v, lt_of_lt_of_le hv hm⟩, hv, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

theorem chernoffTheta_pos {μ₀ α : ℝ} (hμ₀ : 0 < μ₀) (hμα : μ₀ < α) :
    0 < chernoffTheta μ₀ α := by
  unfold chernoffTheta
  have hδ : 0 < α / μ₀ - 1 := by
    have : 1 < α / μ₀ := (one_lt_div hμ₀).mpr hμα
    linarith
  have hβ : 0 < (α / μ₀ - 1) ^ 2 * μ₀ / (2 + (α / μ₀ - 1)) := by positivity
  have hexp : 1 < Real.exp ((α / μ₀ - 1) ^ 2 * μ₀ / (2 + (α / μ₀ - 1))) :=
    Real.one_lt_exp_iff.mpr hβ
  have hden : 0 < (Real.exp ((α / μ₀ - 1) ^ 2 * μ₀ / (2 + (α / μ₀ - 1))) - 1) ^ 2 := by
    nlinarith
  exact div_pos (Real.exp_pos _) hden

/-- Finite geometric-derivative upper bound: for `0 ≤ r < 1` and any `T`,
`∑_{n=0}^T n · r^n ≤ r / (1 - r)²`. -/
private theorem sum_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ n ∈ Finset.range (T + 1), (n : ℝ) * r ^ n ≤ r / (1 - r) ^ 2 := by
  have hident : ∀ m : ℕ,
      (1 - r) ^ 2 * ∑ n ∈ Finset.range (m + 1), (n : ℝ) * r ^ n =
        r - ((m : ℝ) + 1) * r ^ (m + 1) + (m : ℝ) * r ^ (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hrem : 0 ≤ ((T : ℝ) + 1) * r ^ (T + 1) - (T : ℝ) * r ^ (T + 2) := by
    have hfac : ((T : ℝ) + 1) * r ^ (T + 1) - (T : ℝ) * r ^ (T + 2) =
        r ^ (T + 1) * (1 + (T : ℝ) * (1 - r)) := by ring
    rw [hfac]
    have h1 : 0 ≤ 1 - r := by linarith
    positivity
  have hmul : (1 - r) ^ 2 * ∑ n ∈ Finset.range (T + 1), (n : ℝ) * r ^ n ≤ r := by
    rw [hident T]; linarith
  have hpos : 0 < (1 - r) ^ 2 := by nlinarith
  exact (le_div_iff₀' hpos).mpr hmul

/-! ### Quantitative non-asymptotic prefix-sum bounds -/

/-- General quantitative upper bound for `Lemma_RandAlg` on any finite probability space `(Ω, P)`
equipped with an i.i.d. `Bernoulli(γ)` projection `ξ : Ω → Fin T → Bool` (`0 ≤ γ ≤ μ₀ < α`):
for ANY random stopping time `N : Ω → ℕ` with `N ω ≤ T` (which may depend on all of `ω`, not just
`ξ ω`), `E_P[S(ξ ω, N ω)] ≤ chernoffTheta μ₀ α + α · E_P[N ω]`. -/
theorem bernoulli_prefixOnes_expect_le_of_map {Ω : Type*} [Fintype Ω] (Q : PMF Ω)
    (T : ℕ) {γ μ₀ α : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ₀ : 0 < μ₀) (hγμ : γ ≤ μ₀) (hμα : μ₀ < α)
    (ξ : Ω → Fin T → Bool) (hmap : Q.map ξ = bernoulliTuplePMF T γ hγ0 hγ1)
    (N : Ω → ℕ) (hN : ∀ ω, N ω ≤ T) :
    expectedReal Q (fun ω ↦ (prefixOnes (ξ ω) (N ω) : ℝ)) ≤
      chernoffTheta μ₀ α + α * expectedReal Q (fun ω ↦ (N ω : ℝ)) := by
  classical
  let P := bernoulliTuplePMF T γ hγ0 hγ1
  set δ := α / μ₀ - 1
  have hδ : 0 < δ := by
    have : 1 < α / μ₀ := (one_lt_div hμ₀).mpr hμα
    linarith
  set β := δ ^ 2 * μ₀ / (2 + δ)
  have hβ : 0 < β := by positivity
  -- Maximal `n ∈ {0, ..., T}` with `α * n ≤ S(η, n)`
  let Nstar : (Fin T → Bool) → ℕ := fun η ↦
    ((Finset.range (T + 1)).filter fun (n : ℕ) ↦ α * (n : ℝ) ≤ (prefixOnes η n : ℝ)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ T),
        by simp [prefixOnes]⟩⟩
  have hNstar_mem : ∀ η, Nstar η ∈
      (Finset.range (T + 1)).filter fun (n : ℕ) ↦ α * (n : ℝ) ≤ (prefixOnes η n : ℝ) :=
    fun η ↦ Finset.max'_mem _ _
  have hNstar_le : ∀ η n, n ≤ T → α * (n : ℝ) ≤ (prefixOnes η n : ℝ) → n ≤ Nstar η := by
    intro η n hn hge
    exact Finset.le_max' _ n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
  -- Pointwise bound `S(ξ ω, N ω) ≤ N*(ξ ω) + α * N ω`
  have hpt : ∀ ω, (prefixOnes (ξ ω) (N ω) : ℝ) ≤ (Nstar (ξ ω) : ℝ) + α * (N ω : ℝ) := by
    intro ω
    by_cases hge : α * (N ω : ℝ) ≤ (prefixOnes (ξ ω) (N ω) : ℝ)
    · have h1 : N ω ≤ Nstar (ξ ω) := hNstar_le (ξ ω) (N ω) (hN ω) hge
      have h2 : (prefixOnes (ξ ω) (N ω) : ℝ) ≤ (N ω : ℝ) :=
        Nat.cast_le.mpr (prefixOnes_le (ξ ω) (N ω))
      have h3 : (N ω : ℝ) ≤ (Nstar (ξ ω) : ℝ) := Nat.cast_le.mpr h1
      have h4 : 0 ≤ α * (N ω : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    · push Not at hge
      have hnn : (0 : ℝ) ≤ (Nstar (ξ ω) : ℝ) := Nat.cast_nonneg _
      linarith
  -- Step 1: take expectation of pointwise bound and push forward `N*(ξ ω)` along `hmap`
  have hexp_pt : expectedReal Q (fun ω ↦ (prefixOnes (ξ ω) (N ω) : ℝ)) ≤
      expectedReal P (fun η ↦ (Nstar η : ℝ)) +
        α * expectedReal Q (fun ω ↦ (N ω : ℝ)) := by
    have hpush : expectedReal P (fun η ↦ (Nstar η : ℝ)) =
        expectedReal Q (fun ω ↦ (Nstar (ξ ω) : ℝ)) := by
      unfold expectedReal
      rw [show P = Q.map ξ from hmap.symm, Cslib.Probability.PMF.sum_map_mul]
    rw [hpush]
    unfold expectedReal
    calc ∑ ω, (Q ω).toReal * (prefixOnes (ξ ω) (N ω) : ℝ)
        ≤ ∑ ω, (Q ω).toReal * ((Nstar (ξ ω) : ℝ) + α * (N ω : ℝ)) := by
          refine Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
      _ = (∑ ω, (Q ω).toReal * (Nstar (ξ ω) : ℝ)) +
            α * ∑ ω, (Q ω).toReal * (N ω : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (Q _).toReal α,
            ← Finset.mul_sum]
  -- Step 2: Chernoff upper tail for each `n ≤ T`
  have htail : ∀ n : ℕ, n ≤ T →
      (P.toOuterMeasure {ξ | α * (n : ℝ) ≤ (prefixOnes ξ n : ℝ)}).toReal ≤
        Real.exp (-β * (n : ℝ)) := by
    intro n hn
    let score : Fin T → Bool → ℝ := fun i b ↦ if i.val < n ∧ b = true then 1 else 0
    have hscore : ∀ (i : Fin T) (b : Bool),
        b ∈ (bernoulliPMF γ hγ0 hγ1).support → score i b ∈ Set.Icc 0 1 := by
      intro i b _
      dsimp only [score]; split_ifs <;> simp
    have hsum_eq : ∀ ξ : Fin T → Bool,
        ∑ i : Fin T, score i (ξ i) = (prefixOnes ξ n : ℝ) := by
      intro ξ
      unfold prefixOnes
      simp only [score, Finset.sum_boole]
    have hmean : ∑ i : Fin T, ∑ b : Bool,
        ((bernoulliPMF γ hγ0 hγ1) b).toReal * score i b ≤ (n : ℝ) * μ₀ := by
      have hcoord : ∀ i : Fin T,
          ∑ b : Bool, ((bernoulliPMF γ hγ0 hγ1) b).toReal * score i b =
            if i.val < n then γ else 0 := by
        intro i
        rw [Fintype.sum_bool]
        simp only [score, bernoulliPMF_true, bernoulliPMF_false, ENNReal.toReal_ofReal hγ0]
        by_cases hi : i.val < n <;> simp [hi]
      simp_rw [hcoord]
      have hfilt_card : (Finset.univ.filter fun i : Fin T ↦ i.val < n).card = n := by
        have himg : (Finset.univ.filter fun i : Fin T ↦ i.val < n).image Fin.val =
            Finset.range n := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hv; exact ⟨⟨v, lt_of_lt_of_le hv hn⟩, hv, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
      rw [← Finset.sum_filter, Finset.sum_const, hfilt_card, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hγμ (Nat.cast_nonneg n)
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (p := fun _ : Fin T ↦ bernoulliPMF γ hγ0 hγ1) score hscore hmean hδ.le
    have hlhs : (1 + δ) * ((n : ℝ) * μ₀) = α * (n : ℝ) := by
      dsimp only [δ]; field_simp [hμ₀.ne']; ring
    have hrhs : -(δ ^ 2 * ((n : ℝ) * μ₀) / (2 + δ)) = -β * (n : ℝ) := by
      dsimp only [β]; ring
    simp_rw [hsum_eq, hlhs, hrhs] at hch
    exact hch
  -- Step 3: bound `E[Nstar]` by `∑_{n=0}^T n · exp(-β n) ≤ chernoffTheta μ₀ α`
  have hNstar_expect : expectedReal P (fun ξ ↦ (Nstar ξ : ℝ)) ≤ chernoffTheta μ₀ α := by
    have hle_sum : ∀ ξ, (Nstar ξ : ℝ) ≤
        ∑ n ∈ Finset.range (T + 1),
          if α * (n : ℝ) ≤ (prefixOnes ξ n : ℝ) then (n : ℝ) else 0 := by
      intro ξ
      have hm := Finset.mem_filter.mp (hNstar_mem ξ)
      have h1 : (Nstar ξ : ℝ) =
          if α * (Nstar ξ : ℝ) ≤ (prefixOnes ξ (Nstar ξ) : ℝ) then (Nstar ξ : ℝ) else 0 := by
        simp [hm.2]
      rw [h1]
      exact Finset.single_le_sum
        (f := fun (n : ℕ) ↦ if α * (n : ℝ) ≤ (prefixOnes ξ n : ℝ) then (n : ℝ) else 0)
        (fun n _ ↦ by split_ifs <;> positivity) hm.1
    calc expectedReal P (fun ξ ↦ (Nstar ξ : ℝ))
        ≤ ∑ ξ, (P ξ).toReal *
            ∑ n ∈ Finset.range (T + 1),
              if α * (n : ℝ) ≤ (prefixOnes ξ n : ℝ) then (n : ℝ) else 0 := by
          unfold expectedReal
          exact Finset.sum_le_sum fun ξ _ ↦
            mul_le_mul_of_nonneg_left (hle_sum ξ) ENNReal.toReal_nonneg
      _ = ∑ n ∈ Finset.range (T + 1),
            (n : ℝ) * ∑ ξ, if α * (n : ℝ) ≤ (prefixOnes ξ n : ℝ) then (P ξ).toReal else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ n ∈ Finset.range (T + 1),
            (n : ℝ) * (P.toOuterMeasure {ξ | α * (n : ℝ) ≤ (prefixOnes ξ n : ℝ)}).toReal := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          rfl
      _ ≤ ∑ n ∈ Finset.range (T + 1), (n : ℝ) * (Real.exp (-β)) ^ n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnT : n ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
          exact htail n hnT
      _ ≤ Real.exp (-β) / (1 - Real.exp (-β)) ^ 2 :=
          sum_nat_mul_pow_le (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) T
      _ = chernoffTheta μ₀ α := by
          unfold chernoffTheta
          change Real.exp (-β) / (1 - Real.exp (-β)) ^ 2 = Real.exp β / (Real.exp β - 1) ^ 2
          have hpos : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
          have hne1 : Real.exp β - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hβ]
          have hne2 : 1 - Real.exp (-β) ≠ 0 := by
            linarith [Real.exp_lt_one_iff.mpr (show -β < 0 by linarith)]
          rw [Real.exp_neg]
          field_simp [hpos, hne1, hne2]
  linarith

/-- Quantitative upper bound for `Lemma_RandAlg` directly on `bernoulliTuplePMF T γ`. -/
theorem bernoulli_prefixOnes_expect_le_of_le (T : ℕ) {γ μ₀ α : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ₀ : 0 < μ₀) (hγμ : γ ≤ μ₀) (hμα : μ₀ < α)
    (N : (Fin T → Bool) → ℕ) (hN : ∀ ξ, N ξ ≤ T) :
    expectedReal (bernoulliTuplePMF T γ hγ0 hγ1) (fun ξ ↦ (prefixOnes ξ (N ξ) : ℝ)) ≤
      chernoffTheta μ₀ α +
        α * expectedReal (bernoulliTuplePMF T γ hγ0 hγ1) (fun ξ ↦ (N ξ : ℝ)) :=
  bernoulli_prefixOnes_expect_le_of_map (bernoulliTuplePMF T γ hγ0 hγ1) T
    hγ0 hγ1 hμ₀ hγμ hμα id (PMF.map_id _) N hN

/-- Bitwise negation of `bernoulliTuplePMF T γ` is `bernoulliTuplePMF T (1 - γ)`. -/
private theorem bernoulliTuplePMF_map_not (T : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (bernoulliTuplePMF T γ hγ0 hγ1).map (fun ξ i ↦ !(ξ i)) =
      bernoulliTuplePMF T (1 - γ) (sub_nonneg.mpr hγ1) (by linarith) := by
  classical
  let flip : (Fin T → Bool) → (Fin T → Bool) := fun ξ i ↦ !(ξ i)
  have hinv : ∀ ξ, flip (flip ξ) = ξ := fun ξ ↦ funext fun i ↦ Bool.not_not (ξ i)
  refine PMF.ext fun η ↦ ?_
  change (bernoulliTuplePMF T γ hγ0 hγ1).map flip η = _
  rw [PMF.map_apply, tsum_eq_single (flip η)]
  · simp only [hinv, ↓reduceIte, bernoulliTuplePMF, Cslib.Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hη : η i
    · simp [flip, hη]
    · simp [flip, hη]
  · intro ξ hξ
    have hne : η ≠ flip ξ := fun h ↦ hξ (by rw [h, hinv])
    simp [hne]

/-- Symmetric quantitative lower bound for `Lemma_RandAlg`:
for any `0 < α' < γ < 1` and deterministic `N : (Fin T → Bool) → ℕ` with `N ξ ≤ T`,
`α' · E[N(ξ)] - chernoffTheta (1 - γ) (1 - α') ≤ E[S(ξ, N(ξ))]`. -/
theorem bernoulli_prefixOnes_expect_ge (T : ℕ) {γ α' : ℝ}
    (hα'0 : 0 < α') (hαγ : α' < γ) (hγ1 : γ < 1)
    (N : (Fin T → Bool) → ℕ) (hN : ∀ ξ, N ξ ≤ T) :
    α' * expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le) (fun ξ ↦ (N ξ : ℝ)) -
        chernoffTheta (1 - γ) (1 - α') ≤
      expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le)
        (fun ξ ↦ (prefixOnes ξ (N ξ) : ℝ)) := by
  let flip : (Fin T → Bool) → (Fin T → Bool) := fun ξ i ↦ !(ξ i)
  have hinv : ∀ ξ, flip (flip ξ) = ξ := fun ξ ↦ funext fun i ↦ Bool.not_not (ξ i)
  have hup := bernoulli_prefixOnes_expect_le_of_le T (γ := 1 - γ) (μ₀ := 1 - γ) (α := 1 - α')
    (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
    (fun η ↦ N (flip η)) (fun η ↦ hN (flip η))
  have hmap := bernoulliTuplePMF_map_not T (by linarith : 0 ≤ γ) hγ1.le
  have hE1 : expectedReal (bernoulliTuplePMF T (1 - γ) (by linarith) (by linarith))
      (fun η ↦ (prefixOnes η (N (flip η)) : ℝ)) =
      expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le)
        (fun ξ ↦ (prefixOnes (flip ξ) (N ξ) : ℝ)) := by
    unfold expectedReal
    rw [← hmap, Cslib.Probability.PMF.sum_map_mul]
    exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hinv]
  have hE2 : expectedReal (bernoulliTuplePMF T (1 - γ) (by linarith) (by linarith))
      (fun η ↦ (N (flip η) : ℝ)) =
      expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le) (fun ξ ↦ (N ξ : ℝ)) := by
    unfold expectedReal
    rw [← hmap, Cslib.Probability.PMF.sum_map_mul]
    exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hinv]
  rw [hE1, hE2] at hup
  have hsum_eq :
      expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le)
          (fun ξ ↦ (prefixOnes ξ (N ξ) : ℝ)) +
        expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le)
          (fun ξ ↦ (prefixOnes (flip ξ) (N ξ) : ℝ)) =
      expectedReal (bernoulliTuplePMF T γ (by linarith) hγ1.le) (fun ξ ↦ (N ξ : ℝ)) := by
    unfold expectedReal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← mul_add, ← Nat.cast_add, prefixOnes_add_not ξ (hN ξ)]
  linarith

/-! ### Lemma 7.2 (`Lemma_RandAlg`) -/

/-- **Lemma 7.2 (`Lemma_RandAlg`)**:
Let `ξ = (ξ₁, …, ξ_T)` be i.i.d. `Bernoulli(γ)` with `γ ∈ (0, 1)`, and let `N_T(ξ) ≤ T` be a
deterministic function of `ξ` such that `E[N_T(ξ)] → +∞` as `T → +∞`. Then
`E[S(ξ, N_T(ξ))] / E[N_T(ξ)] → γ` as `T → +∞`. -/
theorem lemma_randAlg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (N : (T : ℕ) → (Fin T → Bool) → ℕ) (hN : ∀ T ξ, N T ξ ≤ T)
    (hdiv : Tendsto (fun T ↦ expectedReal (bernoulliTuplePMF T γ hγ0.le hγ1.le)
      (fun ξ ↦ (N T ξ : ℝ))) atTop atTop) :
    Tendsto (fun T ↦
      expectedReal (bernoulliTuplePMF T γ hγ0.le hγ1.le)
        (fun ξ ↦ (prefixOnes ξ (N T ξ) : ℝ)) /
      expectedReal (bernoulliTuplePMF T γ hγ0.le hγ1.le) (fun ξ ↦ (N T ξ : ℝ)))
      atTop (𝓝 γ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let α₁ := min ((γ + 1) / 2) (γ + ε / 2)
  let α₂ := max (γ / 2) (γ - ε / 2)
  have hα₁_gt : γ < α₁ := lt_min (by linarith) (by linarith)
  have hα₁_le : α₁ ≤ γ + ε / 2 := min_le_right _ _
  have hα₂_pos : 0 < α₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hα₂_lt : α₂ < γ := max_lt (by linarith) (by linarith)
  have hα₂_ge : γ - ε / 2 ≤ α₂ := le_max_right _ _
  let θ₁ := chernoffTheta γ α₁
  let θ₂ := chernoffTheta (1 - γ) (1 - α₂)
  have hθ₁ : 0 < θ₁ := chernoffTheta_pos hγ0 hα₁_gt
  have hθ₂ : 0 < θ₂ := chernoffTheta_pos (by linarith) (by linarith)
  let M := max (max (2 * θ₁ / ε) (2 * θ₂ / ε)) 1
  obtain ⟨T₀, hT₀⟩ := (Filter.tendsto_atTop_atTop.mp hdiv) (M + 1)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  set EN := expectedReal (bernoulliTuplePMF T γ hγ0.le hγ1.le) (fun ξ ↦ (N T ξ : ℝ))
  set ES := expectedReal (bernoulliTuplePMF T γ hγ0.le hγ1.le)
    (fun ξ ↦ (prefixOnes ξ (N T ξ) : ℝ))
  have hEN_ge : M + 1 ≤ EN := hT₀ T hT
  have hEN_pos : 0 < EN := by
    have : (1 : ℝ) ≤ M := le_max_right _ _
    linarith
  have hEN_gt1 : 2 * θ₁ / ε < EN := by
    have : 2 * θ₁ / ε ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hEN_gt2 : 2 * θ₂ / ε < EN := by
    have : 2 * θ₂ / ε ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hup := bernoulli_prefixOnes_expect_le_of_le T hγ0.le hγ1.le hγ0 le_rfl hα₁_gt (N T) (hN T)
  have hlo := bernoulli_prefixOnes_expect_ge T hα₂_pos hα₂_lt hγ1 (N T) (hN T)
  have hθ₁_div : θ₁ / EN < ε / 2 := by
    rw [div_lt_iff₀ hEN_pos]
    linarith [(div_lt_iff₀ hε).mp hEN_gt1]
  have hθ₂_div : θ₂ / EN < ε / 2 := by
    rw [div_lt_iff₀ hEN_pos]
    linarith [(div_lt_iff₀ hε).mp hEN_gt2]
  have hdiv_up : ES / EN ≤ θ₁ / EN + α₁ := by
    rw [div_le_iff₀ hEN_pos, add_mul, div_mul_cancel₀ _ hEN_pos.ne']
    linarith
  have hdiv_lo : α₂ - θ₂ / EN ≤ ES / EN := by
    rw [le_div_iff₀ hEN_pos, sub_mul, div_mul_cancel₀ _ hEN_pos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2410_01760
