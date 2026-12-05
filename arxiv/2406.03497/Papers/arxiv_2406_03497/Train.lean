module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2406_03497.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic

/-!
# Local Density and Train Structure of Normalized Divisor Functions

Formalization of Section 2 ("Local density") of Evelina Dubovski,
*Divisor Functions: Train-like Structure and Density Properties* (`arXiv:2406.03497`):

* Monotonicity and asymptotic limit of prime-multiple sequences $\{f_s(np)\}_{p \nmid n}$
  for $s > 0$, together with the non-monotonicity witness for $n = 2, s = 1$ when $p \mid n$.
* Definition of a `Train` (`IsTrain` / `Train`): an ordered sequence of linked strictly
  decreasing real sequences ("cars") such that every term of each car lies strictly above every
  term of the preceding car and the infimum of each car equals the supremum of the preceding car.
* Local density of `posDivisorRange s` from above for $s > 0$.
* Enumeration `coprimePrimeEnum n` of primes not dividing $n$, prefix products `carPrefix n j`,
  car terms `divisorCarTerm s n j k`, inter-car strict ordering, exact `sSup`/`sInf`
  identities, and instantiation `divisorTrain s hs n hn : Train`.
* Quantitative Wolke-type approximation on `posDivisorRange s`: infinitely many solutions to
  $|f_s(n) - a| \le C / n^s$ and to $|f_s(n) - a| \le 1 / n^{s - \varepsilon}$ for
  $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2406_03497.divisorRatio_mul_prime_strictAnti`,
  `Papers.arxiv_2406_03497.divisorRatio_mul_prime_strictAnti_above`,
  `Papers.arxiv_2406_03497.tendsto_divisorRatio_mul_prime`,
  `Papers.arxiv_2406_03497.tendsto_divisorRatio_mul_nth_prime`.
- `Papers.arxiv_2406_03497.IsTrain`, `Papers.arxiv_2406_03497.isTrain_iff`,
  `Papers.arxiv_2406_03497.Train`, `Papers.arxiv_2406_03497.Train.ext`,
  `Papers.arxiv_2406_03497.Train.car_lt_of_lt`,
  `Papers.arxiv_2406_03497.Train.bddAbove_car`,
  `Papers.arxiv_2406_03497.Train.bddBelow_car_succ`,
  `Papers.arxiv_2406_03497.Train.bddBelow_car`.
- `Papers.arxiv_2406_03497.remark_divisorRatio_two_mul_not_decreasing`.
- `Papers.arxiv_2406_03497.local_density_Ioo`,
  `Papers.arxiv_2406_03497.local_density_lt`,
  `Papers.arxiv_2406_03497.local_density_mem_Icc`,
  `Papers.arxiv_2406_03497.local_density`.
- `Papers.arxiv_2406_03497.coprimePrimeEnum`,
  `Papers.arxiv_2406_03497.coprimePrimeEnum_def`,
  `Papers.arxiv_2406_03497.coprimePrimeEnum_prime`,
  `Papers.arxiv_2406_03497.coprimePrimeEnum_not_dvd`,
  `Papers.arxiv_2406_03497.coprimePrimeEnum_strictMono`,
  `Papers.arxiv_2406_03497.coprimePrimeEnum_lt_iff`,
  `Papers.arxiv_2406_03497.carPrefix`, `Papers.arxiv_2406_03497.carPrefix_def`,
  `Papers.arxiv_2406_03497.divisorCarTerm`, `Papers.arxiv_2406_03497.divisorCarTerm_def`,
  `Papers.arxiv_2406_03497.divisorCarTerm_mem_posDivisorRange`,
  `Papers.arxiv_2406_03497.prop1_strictMono_prefix`,
  `Papers.arxiv_2406_03497.prop1_car_lt_next`,
  `Papers.arxiv_2406_03497.sSup_range_divisorCarTerm`,
  `Papers.arxiv_2406_03497.sInf_range_divisorCarTerm`,
  `Papers.arxiv_2406_03497.sInf_range_divisorCarTerm_zero`,
  `Papers.arxiv_2406_03497.isTrain_divisorCarTerm`,
  `Papers.arxiv_2406_03497.divisorTrain`.
- `Papers.arxiv_2406_03497.divisorRatio_mul_prime_sub`,
  `Papers.arxiv_2406_03497.wolke_on_range`,
  `Papers.arxiv_2406_03497.wolke_on_range_sub_eps_two_le`,
  `Papers.arxiv_2406_03497.wolke_on_range_sub_eps`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`), Section 2:
  - `\label{lm1}`: `divisorRatio_mul_prime_strictAnti`, `divisorRatio_mul_prime_strictAnti_above`,
    `tendsto_divisorRatio_mul_prime`, `tendsto_divisorRatio_mul_nth_prime`.
  - `\label{train}`: `IsTrain`, `Train`, and associated API lemmas.
  - Non-monotonicity remark ($n = 2$, $s = 1$, $p = 2$):
    `remark_divisorRatio_two_mul_not_decreasing`.
  - `\label{thm1}`: `local_density_Ioo`, `local_density_lt`, `local_density_mem_Icc`,
    `local_density`.
  - `\label{prop1}`: `coprimePrimeEnum`, `carPrefix`, `divisorCarTerm`,
    `divisorCarTerm_mem_posDivisorRange`, `prop1_strictMono_prefix`, `prop1_car_lt_next`,
    `sSup_range_divisorCarTerm`, `sInf_range_divisorCarTerm`, `sInf_range_divisorCarTerm_zero`,
    `isTrain_divisorCarTerm`, `divisorTrain`.
  - `\label{thm_Wolke}`:
    `divisorRatio_mul_prime_sub`, `wolke_on_range`, `wolke_on_range_sub_eps_two_le`,
    `wolke_on_range_sub_eps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

open scoped Topology

section PrimeMultipleAsymptotics

/-- For $s > 0$, $n > 0$, and primes $p_1 < p_2$ not dividing $n$,
`divisorRatio s (n * p₂) < divisorRatio s (n * p₁)`. -/
theorem divisorRatio_mul_prime_strictAnti {s : ℝ} (hs : 0 < s) {n p₁ p₂ : ℕ} (hn : 0 < n)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hndvd₁ : ¬ p₁ ∣ n) (hndvd₂ : ¬ p₂ ∣ n)
    (hlt : p₁ < p₂) :
    divisorRatio s (n * p₂) < divisorRatio s (n * p₁) := by
  rw [divisorRatio_mul_prime_of_not_dvd hp₁ hndvd₁, divisorRatio_mul_prime_of_not_dvd hp₂ hndvd₂]
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
  have hp_lt : (p₁ : ℝ) < (p₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hrpow : (p₂ : ℝ) ^ (-s) < (p₁ : ℝ) ^ (-s) :=
    Real.rpow_lt_rpow_of_neg hp₁_pos hp_lt (neg_lt_zero.mpr hs)
  exact mul_lt_mul_of_pos_left (add_lt_add_right hrpow 1) (divisorRatio_pos hn)

/-- For $s > 0$, $n > 0$, and primes $n < p_1 < p_2$,
`divisorRatio s (n * p₂) < divisorRatio s (n * p₁)`. -/
theorem divisorRatio_mul_prime_strictAnti_above {s : ℝ} (hs : 0 < s) {n p₁ p₂ : ℕ} (hn : 0 < n)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hn₁ : n < p₁) (h₁₂ : p₁ < p₂) :
    divisorRatio s (n * p₂) < divisorRatio s (n * p₁) :=
  divisorRatio_mul_prime_strictAnti hs hn hp₁ hp₂
    (Nat.not_dvd_of_pos_of_lt hn hn₁)
    (Nat.not_dvd_of_pos_of_lt hn (hn₁.trans h₁₂)) h₁₂

/-- For $s > 0$ and any $n \in \mathbb{N}$, $f_s(np) \to f_s(n)$ as $p \to \infty$ along primes. -/
theorem tendsto_divisorRatio_mul_prime {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Filter.Tendsto (fun p : ℕ ↦ divisorRatio s (n * p))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 (divisorRatio s n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_mul, divisorRatio_zero]
    exact tendsto_const_nhds
  · let F : Filter ℕ := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
    let g : ℕ → ℝ := fun p ↦ divisorRatio s n * (1 + (p : ℝ) ^ (-s))
    have hpow : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-s)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    have hg_top : Filter.Tendsto g Filter.atTop (𝓝 (divisorRatio s n)) := by
      simpa [g] using ((tendsto_const_nhds (x := (1 : ℝ))).add hpow).const_mul (divisorRatio s n)
    have hg : Filter.Tendsto g F (𝓝 (divisorRatio s n)) := hg_top.mono_left inf_le_left
    have hp_ev : ∀ᶠ p : ℕ in F, p.Prime :=
      Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
    have hgt_ev : ∀ᶠ p : ℕ in F, n < p :=
      (Filter.eventually_gt_atTop n).filter_mono inf_le_left
    refine hg.congr' ?_
    filter_upwards [hp_ev, hgt_ev] with p hp hgt
    exact (divisorRatio_mul_prime_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt hn hgt)).symm

/-- For $s > 0$ and any $n \in \mathbb{N}$, $f_s(n p_k) \to f_s(n)$ as $k \to \infty$, where $p_k$
is the $k$-th prime. -/
theorem tendsto_divisorRatio_mul_nth_prime {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ divisorRatio s (n * Nat.nth Nat.Prime k))
      Filter.atTop (𝓝 (divisorRatio s n)) := by
  refine (tendsto_divisorRatio_mul_prime hs n).comp (Filter.tendsto_inf.mpr ⟨?_, ?_⟩)
  · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  · exact Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime))

end PrimeMultipleAsymptotics

section TrainStructure

/-- Predicate characterizing a train: an ordered family `cars : ℕ → ℕ → ℝ` of strictly
decreasing sequences ("cars") such that every term of each car is strictly greater than every
term of the preceding car and the infimum of each car equals the supremum of the preceding
car. -/
structure IsTrain (cars : ℕ → ℕ → ℝ) : Prop where
  /-- Every term of car `j + 1` is strictly greater than every term of car `j`. -/
  car_lt_next : ∀ j m k : ℕ, cars j m < cars (j + 1) k
  /-- The infimum of car `j + 1` equals the supremum of car `j`. -/
  sInf_next_eq_sSup : ∀ j : ℕ, sInf (Set.range (cars (j + 1))) = sSup (Set.range (cars j))
  /-- Each car is a strictly decreasing sequence. -/
  strictAnti_car : ∀ j : ℕ, StrictAnti (cars j)

/-- Characterization of `IsTrain` as a conjunction of its three defining properties. -/
theorem isTrain_iff (cars : ℕ → ℕ → ℝ) :
    IsTrain cars ↔
      (∀ j m k : ℕ, cars j m < cars (j + 1) k) ∧
      (∀ j : ℕ, sInf (Set.range (cars (j + 1))) = sSup (Set.range (cars j))) ∧
      (∀ j : ℕ, StrictAnti (cars j)) :=
  ⟨fun h ↦ ⟨h.car_lt_next, h.sInf_next_eq_sSup, h.strictAnti_car⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- In a train, every term of car `j` is strictly greater than every term of any earlier car
`i < j`. -/
theorem IsTrain.car_lt_of_lt {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) {i j : ℕ} (hij : i < j)
    (m k : ℕ) : cars i m < cars j k := by
  induction j generalizing k with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · exact (ih hij' 0).trans (h.car_lt_next j 0 k)
    · exact h.car_lt_next i m k

/-- Every car of a train is bounded above. -/
theorem IsTrain.bddAbove_car {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) (j : ℕ) :
    BddAbove (Set.range (cars j)) := by
  refine ⟨cars (j + 1) 0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (h.car_lt_next j m 0).le

/-- Every successor car `j + 1` of a train is bounded below. -/
theorem IsTrain.bddBelow_car_succ {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) (j : ℕ) :
    BddBelow (Set.range (cars (j + 1))) := by
  refine ⟨cars j 0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (h.car_lt_next j 0 k).le

/-- Every car `j > 0` of a train is bounded below. -/
theorem IsTrain.bddBelow_car {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) {j : ℕ} (hj : 0 < j) :
    BddBelow (Set.range (cars j)) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact h.bddBelow_car_succ j'

/-- The supremum of car `j` in a train equals its initial term `cars j 0`. -/
theorem IsTrain.sSup_car_eq_zero {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) (j : ℕ) :
    sSup (Set.range (cars j)) = cars j 0 :=
  IsGreatest.csSup_eq ⟨⟨0, rfl⟩, fun _ ⟨k, hk⟩ ↦ hk ▸ (h.strictAnti_car j).antitone (Nat.zero_le k)⟩

/-- The infimum of car `j + 1` in a train equals the initial term `cars j 0` of car `j`. -/
theorem IsTrain.sInf_next_eq_car_zero {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) (j : ℕ) :
    sInf (Set.range (cars (j + 1))) = cars j 0 :=
  (h.sInf_next_eq_sSup j).trans (h.sSup_car_eq_zero j)

/-- A train: an ordered family of strictly decreasing real sequences ("cars") such that every term
of each car is strictly greater than every term of the preceding car and the infimum of each car
equals the supremum of the preceding car. -/
@[ext]
structure Train where
  /-- The sequence of cars `j ↦ (k ↦ cars j k)`. -/
  cars : ℕ → ℕ → ℝ
  /-- Every term of car `j + 1` is strictly greater than every term of car `j`. -/
  car_lt_next : ∀ j m k : ℕ, cars j m < cars (j + 1) k
  /-- The infimum of car `j + 1` equals the supremum of car `j`. -/
  sInf_next_eq_sSup : ∀ j : ℕ, sInf (Set.range (cars (j + 1))) = sSup (Set.range (cars j))
  /-- Each car is a strictly decreasing sequence. -/
  strictAnti_car : ∀ j : ℕ, StrictAnti (cars j)

/-- Every `Train` satisfies `IsTrain` on its `cars` family. -/
theorem Train.isTrain (T : Train) : IsTrain T.cars :=
  ⟨T.car_lt_next, T.sInf_next_eq_sSup, T.strictAnti_car⟩

/-- Construct a `Train` from a family of sequences satisfying `IsTrain`. -/
def IsTrain.toTrain {cars : ℕ → ℕ → ℝ} (h : IsTrain cars) : Train :=
  ⟨cars, h.car_lt_next, h.sInf_next_eq_sSup, h.strictAnti_car⟩

/-- In a `Train`, every term of car `j` is strictly greater than every term of any earlier car
`i < j`. -/
theorem Train.car_lt_of_lt (T : Train) {i j : ℕ} (hij : i < j) (m k : ℕ) :
    T.cars i m < T.cars j k :=
  T.isTrain.car_lt_of_lt hij m k

/-- Every car of a `Train` is bounded above. -/
theorem Train.bddAbove_car (T : Train) (j : ℕ) : BddAbove (Set.range (T.cars j)) :=
  T.isTrain.bddAbove_car j

/-- Every successor car `j + 1` of a `Train` is bounded below. -/
theorem Train.bddBelow_car_succ (T : Train) (j : ℕ) :
    BddBelow (Set.range (T.cars (j + 1))) :=
  T.isTrain.bddBelow_car_succ j

/-- Every car `j > 0` of a `Train` is bounded below. -/
theorem Train.bddBelow_car (T : Train) {j : ℕ} (hj : 0 < j) :
    BddBelow (Set.range (T.cars j)) :=
  T.isTrain.bddBelow_car hj

/-- The supremum of car `j` in a `Train` equals its initial term `T.cars j 0`. -/
theorem Train.sSup_car_eq_zero (T : Train) (j : ℕ) :
    sSup (Set.range (T.cars j)) = T.cars j 0 :=
  T.isTrain.sSup_car_eq_zero j

/-- The infimum of car `j + 1` in a `Train` equals the initial term `T.cars j 0` of car `j`. -/
theorem Train.sInf_next_eq_car_zero (T : Train) (j : ℕ) :
    sInf (Set.range (T.cars (j + 1))) = T.cars j 0 :=
  T.isTrain.sInf_next_eq_car_zero j

end TrainStructure

section RemarkAndLocalDensity

/-- Non-monotonicity witness for $n = 2$ and $s = 1$ when $p = 2 \mid n$:
$f_1(2 \cdot 2) = 7/4 < 2 = f_1(2 \cdot 3)$ and $f_1(2 \cdot 5) = 9/5$. -/
theorem remark_divisorRatio_two_mul_not_decreasing :
    divisorRatio 1 (2 * 2) = 7 / 4 ∧
    divisorRatio 1 (2 * 3) = 2 ∧
    divisorRatio 1 (2 * 5) = 9 / 5 ∧
    divisorRatio 1 (2 * 2) < divisorRatio 1 (2 * 3) := by
  have h2 : divisorRatio 1 2 = 3 / 2 := by
    rw [divisorRatio_prime Nat.prime_two]
    norm_num
  have h4 : divisorRatio 1 (2 * 2) = 7 / 4 := by
    have hpow : divisorRatio 1 (2 * 2) = divisorRatio 1 (2 ^ 2) := by ring_nf
    rw [hpow, divisorRatio_prime_pow_eq_geom_sum Nat.prime_two 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    norm_num
  have h6 : divisorRatio 1 (2 * 3) = 2 := by
    rw [divisorRatio_mul_prime_of_not_dvd Nat.prime_three (by decide), h2]
    norm_num
  have h10 : divisorRatio 1 (2 * 5) = 9 / 5 := by
    rw [divisorRatio_mul_prime_of_not_dvd Nat.prime_five (by decide), h2]
    norm_num
  refine ⟨h4, h6, h10, ?_⟩
  linarith

/-- Strict local density from above: for $s > 0$, $r \in R(f_s)$, and $\varepsilon > 0$, there are
infinitely many positive integers $m$ with $r < f_s(m) < r + \varepsilon$. -/
theorem local_density_Ioo {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : r ∈ posDivisorRange s)
    {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {m : ℕ | 0 < m ∧ r < divisorRatio s m ∧ divisorRatio s m < r + ε} := by
  rcases mem_posDivisorRange.mp hr with ⟨n, hn, rfl⟩
  have hev : ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      divisorRatio s (n * p) < divisorRatio s n + ε :=
    (tendsto_divisorRatio_mul_prime hs n)
      (Iio_mem_nhds (lt_add_of_pos_right (divisorRatio s n) hε))
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine Set.infinite_iff_exists_gt.mpr fun K ↦ ?_
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (max (max N (n + 1)) (K + 1))
  have hNp : N ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMp
  have hnp : n < p := lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hMp)
  have hKp : K < p := lt_of_lt_of_le (Nat.lt_succ_self K) ((le_max_right _ _).trans hMp)
  refine ⟨n * p, ⟨mul_pos hn hp.pos, ?_, hN p hNp hp⟩, ?_⟩
  · exact divisorRatio_dvd_lt hn (dvd_mul_right n p) (lt_mul_of_one_lt_right hn hp.one_lt)
  · exact lt_of_lt_of_le hKp (Nat.le_mul_of_pos_left p hn)

/-- Strict local density from above at $f_s(n)$ for $n > 0$ and $s > 0$: for every
$\varepsilon > 0$, there are infinitely many positive integers $m$ with
$f_s(n) < f_s(m) < f_s(n) + \varepsilon$. -/
theorem local_density_lt {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {m : ℕ | 0 < m ∧ divisorRatio s n < divisorRatio s m ∧
      divisorRatio s m < divisorRatio s n + ε} :=
  local_density_Ioo hs (mem_posDivisorRange.mpr ⟨n, hn, rfl⟩) hε

/-- Local density from above: for $s > 0$, $r \in R(f_s)$, and $\varepsilon > 0$, there are
infinitely many positive integers $m$ with $f_s(m) \in [r, r + \varepsilon]$. -/
theorem local_density_mem_Icc {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : r ∈ posDivisorRange s)
    {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {m : ℕ | 0 < m ∧ r ≤ divisorRatio s m ∧ divisorRatio s m ≤ r + ε} := by
  refine (local_density_Ioo hs hr hε).mono ?_
  rintro m ⟨hm, h1, h2⟩
  exact ⟨hm, h1.le, h2.le⟩

/-- Local density from above at $f_s(n)$ for $n > 0$ and $s > 0$: for every $\varepsilon > 0$,
there are infinitely many positive integers $m$ with
$f_s(n) \le f_s(m) \le f_s(n) + \varepsilon$. -/
theorem local_density {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {m : ℕ | 0 < m ∧ divisorRatio s n ≤ divisorRatio s m ∧
      divisorRatio s m ≤ divisorRatio s n + ε} :=
  local_density_mem_Icc hs (mem_posDivisorRange.mpr ⟨n, hn, rfl⟩) hε

end RemarkAndLocalDensity

section CoprimePrimeTrains

/-- Increasing enumeration `k ↦ coprimePrimeEnum n k` of the prime numbers not dividing `n`. -/
noncomputable def coprimePrimeEnum (n : ℕ) : ℕ → ℕ :=
  Nat.nth (fun p ↦ p.Prime ∧ ¬ p ∣ n)

/-- Definitional unfolding of `coprimePrimeEnum`. -/
theorem coprimePrimeEnum_def (n k : ℕ) :
    coprimePrimeEnum n k = Nat.nth (fun p ↦ p.Prime ∧ ¬ p ∣ n) k :=
  rfl

/-- For every positive natural number `n`, the set of primes not dividing `n` is infinite. -/
theorem infinite_setOf_prime_not_dvd {n : ℕ} (hn : 0 < n) :
    (Set.ofPred (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ n)).Infinite := by
  have heq : {p : ℕ | p.Prime} \ (n.primeFactors : Set ℕ) =
      Set.ofPred (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ n) := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors, hn.ne',
      ne_eq, not_false_eq_true, and_true, not_and]
    exact ⟨fun ⟨hp, hnd⟩ ↦ ⟨hp, fun hd ↦ hnd hp hd⟩, fun ⟨hp, hnd⟩ ↦ ⟨hp, fun _ ↦ hnd⟩⟩
  rw [← heq]
  exact Nat.infinite_setOfPred_prime.sdiff n.primeFactors.finite_toSet

/-- For $n > 0$ and every $k \in \mathbb{N}$, `coprimePrimeEnum n k` is prime. -/
theorem coprimePrimeEnum_prime {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (coprimePrimeEnum n k).Prime :=
  (Nat.nth_mem_of_infinite (infinite_setOf_prime_not_dvd hn) k).1

/-- For $n > 0$ and every $k \in \mathbb{N}$, `coprimePrimeEnum n k` does not divide `n`. -/
theorem coprimePrimeEnum_not_dvd {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ¬ coprimePrimeEnum n k ∣ n :=
  (Nat.nth_mem_of_infinite (infinite_setOf_prime_not_dvd hn) k).2

/-- For $n > 0$, `coprimePrimeEnum n` is strictly increasing. -/
theorem coprimePrimeEnum_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (coprimePrimeEnum n) :=
  Nat.nth_strictMono (infinite_setOf_prime_not_dvd hn)

/-- Order equivalence for `coprimePrimeEnum n` when $n > 0$. -/
theorem coprimePrimeEnum_lt_iff {n : ℕ} (hn : 0 < n) {j k : ℕ} :
    coprimePrimeEnum n j < coprimePrimeEnum n k ↔ j < k :=
  Nat.nth_lt_nth (infinite_setOf_prime_not_dvd hn)

/-- Weak order equivalence for `coprimePrimeEnum n` when $n > 0$. -/
theorem coprimePrimeEnum_le_iff {n : ℕ} (hn : 0 < n) {j k : ℕ} :
    coprimePrimeEnum n j ≤ coprimePrimeEnum n k ↔ j ≤ k :=
  Nat.nth_le_nth (infinite_setOf_prime_not_dvd hn)

/-- Any prime $p \nmid n$ that exceeds `coprimePrimeEnum n (j - 1)` (when $j > 0$) satisfies
`coprimePrimeEnum n j ≤ p`. -/
theorem coprimePrimeEnum_le_of_not_dvd {n : ℕ} (hn : 0 < n) (j : ℕ) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ n) (hgt : 0 < j → coprimePrimeEnum n (j - 1) < p) :
    coprimePrimeEnum n j ≤ p := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coprimePrimeEnum_def, Nat.nth_zero]
    exact Nat.sInf_le ⟨hp, hndvd⟩
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (Nat.nth_add_one_le_iff (infinite_setOf_prime_not_dvd hn) ⟨hp, hndvd⟩).mpr
      (hgt (Nat.succ_pos j'))

/-- Prefix product $q_1 q_2 \cdots q_j = \prod_{i=0}^{j-1} \mathrm{coprimePrimeEnum}\; n\; i$
of the first $j$ primes not dividing $n$. -/
noncomputable def carPrefix (n j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, coprimePrimeEnum n i

/-- Definitional unfolding of `carPrefix`. -/
theorem carPrefix_def (n j : ℕ) :
    carPrefix n j = ∏ i ∈ Finset.range j, coprimePrimeEnum n i :=
  rfl

/-- At $j = 0$, `carPrefix n 0 = 1`. -/
@[simp, grind =]
theorem carPrefix_zero (n : ℕ) : carPrefix n 0 = 1 := by
  simp [carPrefix_def]

/-- Recursion relation `carPrefix n (j + 1) = carPrefix n j * coprimePrimeEnum n j`. -/
theorem carPrefix_succ (n j : ℕ) :
    carPrefix n (j + 1) = carPrefix n j * coprimePrimeEnum n j := by
  rw [carPrefix_def, Finset.prod_range_succ, carPrefix_def]

/-- For $n > 0$ and every $j \in \mathbb{N}$, `carPrefix n j > 0`. -/
theorem carPrefix_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < carPrefix n j :=
  Finset.prod_pos fun i _ ↦ (coprimePrimeEnum_prime hn i).pos

private lemma not_dvd_prod_coprimePrimeEnum {n : ℕ} (hn : 0 < n) (S : Finset ℕ) {p : ℕ}
    (hp : p.Prime) (hlt : ∀ i ∈ S, coprimePrimeEnum n i < p) :
    ¬ p ∣ ∏ i ∈ S, coprimePrimeEnum n i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hp.not_dvd_one
  | @insert i S hiS ih =>
    rw [Finset.prod_insert hiS]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpi | hpS
    · have heq : p = coprimePrimeEnum n i :=
        (Nat.dvd_prime (coprimePrimeEnum_prime hn i)).mp hpi |>.resolve_left hp.ne_one
      exact (hlt i (Finset.mem_insert_self i S)).ne heq.symm
    · exact ih (fun m hm ↦ hlt m (Finset.mem_insert_of_mem hm)) hpS

private lemma not_dvd_mul_carPrefix_of_forall_lt {n : ℕ} (hn : 0 < n) (j : ℕ) {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ n) (hlt : ∀ i < j, coprimePrimeEnum n i < p) :
    ¬ p ∣ n * carPrefix n j := by
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with hdn | hdp
  · exact hndvd hdn
  · rw [carPrefix_def] at hdp
    exact not_dvd_prod_coprimePrimeEnum hn (Finset.range j) hp
      (fun i hi ↦ hlt i (Finset.mem_range.mp hi)) hdp

private lemma not_dvd_mul_carPrefix_of_le {n : ℕ} (hn : 0 < n) {j k : ℕ} (hjk : j ≤ k) :
    ¬ coprimePrimeEnum n k ∣ n * carPrefix n j :=
  not_dvd_mul_carPrefix_of_forall_lt hn j (coprimePrimeEnum_prime hn k)
    (coprimePrimeEnum_not_dvd hn k)
    fun _ hi ↦ (coprimePrimeEnum_strictMono hn) (hi.trans_le hjk)

/-- The $k$-th term of the $j$-th car in the train based at $n$:
$f_s(n \cdot (\prod_{i < j} q_i) \cdot q_{j + k})$. -/
noncomputable def divisorCarTerm (s : ℝ) (n j k : ℕ) : ℝ :=
  divisorRatio s (n * carPrefix n j * coprimePrimeEnum n (j + k))

/-- Definitional unfolding of `divisorCarTerm`. -/
theorem divisorCarTerm_def (s : ℝ) (n j k : ℕ) :
    divisorCarTerm s n j k = divisorRatio s (n * carPrefix n j * coprimePrimeEnum n (j + k)) :=
  rfl

/-- The initial term of car `j` equals $f_s(n \cdot \mathrm{carPrefix}\; n\; (j + 1))$. -/
theorem divisorCarTerm_zero (s : ℝ) (n j : ℕ) :
    divisorCarTerm s n j 0 = divisorRatio s (n * carPrefix n (j + 1)) := by
  rw [divisorCarTerm_def, add_zero, carPrefix_succ, mul_assoc]

/-- Every term of `divisorCarTerm s n j` belongs to `posDivisorRange s` when $n > 0$. -/
theorem divisorCarTerm_mem_posDivisorRange (s : ℝ) {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    divisorCarTerm s n j k ∈ posDivisorRange s :=
  mem_posDivisorRange.mpr ⟨n * carPrefix n j * coprimePrimeEnum n (j + k),
    mul_pos (mul_pos hn (carPrefix_pos hn j)) (coprimePrimeEnum_prime hn (j + k)).pos, rfl⟩

/-- Each car `divisorCarTerm s n j` is strictly decreasing for $s > 0$ and $n > 0$. -/
theorem strictAnti_divisorCarTerm {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    StrictAnti (divisorCarTerm s n j) := by
  intro k₁ k₂ hk
  simp only [divisorCarTerm_def]
  exact divisorRatio_mul_prime_strictAnti hs (mul_pos hn (carPrefix_pos hn j))
    (coprimePrimeEnum_prime hn (j + k₁)) (coprimePrimeEnum_prime hn (j + k₂))
    (not_dvd_mul_carPrefix_of_le hn (Nat.le_add_right j k₁))
    (not_dvd_mul_carPrefix_of_le hn (Nat.le_add_right j k₂))
    ((coprimePrimeEnum_strictMono hn) (Nat.add_lt_add_left hk j))

/-- For $s > 0$ and $n > 0$, car `j` converges to $f_s(n \cdot \mathrm{carPrefix}\; n\; j)$
as $k \to \infty$. -/
theorem tendsto_divisorCarTerm {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Filter.Tendsto (divisorCarTerm s n j) Filter.atTop
      (𝓝 (divisorRatio s (n * carPrefix n j))) := by
  have hfun : divisorCarTerm s n j =
      fun k ↦ divisorRatio s (n * carPrefix n j * coprimePrimeEnum n (j + k)) := rfl
  rw [hfun]
  refine (tendsto_divisorRatio_mul_prime hs (n * carPrefix n j)).comp
    (Filter.tendsto_inf.mpr ⟨?_, ?_⟩)
  · exact ((coprimePrimeEnum_strictMono hn).comp fun _ _ h ↦ Nat.add_lt_add_left h j).tendsto_atTop
  · exact Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall fun k ↦ coprimePrimeEnum_prime hn (j + k))

/-- Prefix monotonicity: for $s > 0$, $n > 0$, $j \in \mathbb{N}$, and any prime $p \nmid n$ with
`coprimePrimeEnum n j < p`, the map $i \mapsto f_s(n \cdot \mathrm{carPrefix}\; n\; i \cdot p)$ is
strictly increasing for $i \le j + 1$. -/
theorem prop1_strictMono_prefix {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) (j : ℕ)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ n) (hlt : coprimePrimeEnum n j < p) :
    StrictMonoOn (fun i ↦ divisorRatio s (n * carPrefix n i * p)) (Set.Iic (j + 1)) := by
  intro i₁ hi₁ i₂ hi₂ hi
  dsimp only
  have hnd₁ : ¬ p ∣ n * carPrefix n i₁ :=
    not_dvd_mul_carPrefix_of_forall_lt hn i₁ hp hndvd fun m hm ↦
      lt_of_le_of_lt ((coprimePrimeEnum_strictMono hn).monotone
        (Nat.le_of_lt_succ (hm.trans_le hi₁))) hlt
  have hnd₂ : ¬ p ∣ n * carPrefix n i₂ :=
    not_dvd_mul_carPrefix_of_forall_lt hn i₂ hp hndvd fun m hm ↦
      lt_of_le_of_lt ((coprimePrimeEnum_strictMono hn).monotone
        (Nat.le_of_lt_succ (hm.trans_le hi₂))) hlt
  rw [divisorRatio_mul_prime_of_not_dvd hp hnd₁, divisorRatio_mul_prime_of_not_dvd hp hnd₂]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hps : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) hs
  have hfac_pos : 0 < 1 + (p : ℝ) ^ (-s) := by
    rw [Real.rpow_neg hp_pos.le s]
    linarith [inv_pos.mpr (zero_lt_one.trans hps)]
  have hpos₁ : 0 < n * carPrefix n i₁ := mul_pos hn (carPrefix_pos hn i₁)
  have hdvd : n * carPrefix n i₁ ∣ n * carPrefix n i₂ := by
    refine mul_dvd_mul_left n ?_
    rw [carPrefix_def, carPrefix_def]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hi.le)
  have hlt_prod : n * carPrefix n i₁ < n * carPrefix n i₂ := by
    refine mul_lt_mul_of_pos_left ?_ hn
    have hstep : carPrefix n i₁ < carPrefix n (i₁ + 1) := by
      rw [carPrefix_succ]
      exact lt_mul_of_one_lt_right (carPrefix_pos hn i₁) (coprimePrimeEnum_prime hn i₁).one_lt
    have hle_rest : carPrefix n (i₁ + 1) ≤ carPrefix n i₂ := by
      refine Nat.le_of_dvd (carPrefix_pos hn i₂) ?_
      rw [carPrefix_def, carPrefix_def]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hi)
    exact hstep.trans_le hle_rest
  exact mul_lt_mul_of_pos_right (divisorRatio_dvd_lt hpos₁ hdvd hlt_prod) hfac_pos

/-- Inter-car inequality: for $s > 0$, $n > 0$, $j \in \mathbb{N}$, and primes $p_1, p_2 \nmid n$
with $p_1 > \mathrm{coprimePrimeEnum}\; n\; (j - 1)$ (when $j > 0$) and
$p_2 > \mathrm{coprimePrimeEnum}\; n\; j$,
$f_s(n \cdot \mathrm{carPrefix}\; n\; j \cdot p_1) <
f_s(n \cdot \mathrm{carPrefix}\; n\; (j + 1) \cdot p_2)$. -/
theorem prop1_car_lt_next {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) (j : ℕ)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hndvd₁ : ¬ p₁ ∣ n) (hndvd₂ : ¬ p₂ ∣ n)
    (hp₁_gt : 0 < j → coprimePrimeEnum n (j - 1) < p₁)
    (hp₂_gt : coprimePrimeEnum n j < p₂) :
    divisorRatio s (n * carPrefix n j * p₁) < divisorRatio s (n * carPrefix n (j + 1) * p₂) := by
  have hle₁ : coprimePrimeEnum n j ≤ p₁ := coprimePrimeEnum_le_of_not_dvd hn j hp₁ hndvd₁ hp₁_gt
  have hnd_car₁ : ¬ p₁ ∣ n * carPrefix n j :=
    not_dvd_mul_carPrefix_of_forall_lt hn j hp₁ hndvd₁ fun i hi ↦
      lt_of_lt_of_le ((coprimePrimeEnum_strictMono hn) hi) hle₁
  have hnd_qj : ¬ coprimePrimeEnum n j ∣ n * carPrefix n j :=
    not_dvd_mul_carPrefix_of_le hn le_rfl
  have hle_mid : divisorRatio s (n * carPrefix n j * p₁) ≤
      divisorRatio s (n * carPrefix n (j + 1)) := by
    rw [carPrefix_succ, ← mul_assoc, divisorRatio_mul_prime_of_not_dvd hp₁ hnd_car₁,
      divisorRatio_mul_prime_of_not_dvd (coprimePrimeEnum_prime hn j) hnd_qj]
    refine mul_le_mul_of_nonneg_left ?_ (divisorRatio_nonneg s _)
    have hqj_pos : (0 : ℝ) < (coprimePrimeEnum n j : ℝ) :=
      Nat.cast_pos.mpr (coprimePrimeEnum_prime hn j).pos
    rcases eq_or_lt_of_le hle₁ with heq | hlt
    · rw [heq]
    · exact add_le_add_right (Real.rpow_lt_rpow_of_neg hqj_pos (Nat.cast_lt.mpr hlt)
        (neg_lt_zero.mpr hs)).le 1
  have hnd_car₂ : ¬ p₂ ∣ n * carPrefix n (j + 1) :=
    not_dvd_mul_carPrefix_of_forall_lt hn (j + 1) hp₂ hndvd₂ fun i hi ↦
      lt_of_le_of_lt ((coprimePrimeEnum_strictMono hn).monotone (Nat.lt_succ_iff.mp hi)) hp₂_gt
  have hmid_lt : divisorRatio s (n * carPrefix n (j + 1)) <
      divisorRatio s (n * carPrefix n (j + 1) * p₂) := by
    rw [divisorRatio_mul_prime_of_not_dvd hp₂ hnd_car₂]
    have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂.pos
    have hfac : 1 < 1 + (p₂ : ℝ) ^ (-s) := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hp₂_pos (-s))
    exact lt_mul_of_one_lt_right (divisorRatio_pos (mul_pos hn (carPrefix_pos hn (j + 1)))) hfac
  exact hle_mid.trans_lt hmid_lt

/-- Exact supremum of car `j`:
$\sup_k \mathrm{divisorCarTerm}\; s\; n\; j\; k = f_s(n \cdot \mathrm{carPrefix}\; n\; (j + 1))$. -/
theorem sSup_range_divisorCarTerm {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    sSup (Set.range (divisorCarTerm s n j)) = divisorRatio s (n * carPrefix n (j + 1)) := by
  rw [← divisorCarTerm_zero]
  exact IsGreatest.csSup_eq
    ⟨⟨0, rfl⟩, fun _ ⟨k, hk⟩ ↦ hk ▸ (strictAnti_divisorCarTerm hs hn j).antitone (Nat.zero_le k)⟩

private lemma sInf_range_of_strictAnti_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : StrictAnti f)
    (htend : Filter.Tendsto f Filter.atTop (𝓝 L)) :
    sInf (Set.range f) = L := by
  have hglb : IsGLB (Set.range f) L := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact le_of_tendsto htend ((Filter.eventually_ge_atTop k).mono fun m hm ↦ hf.antitone hm)
    · intro b hb
      refine ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
      have hk : f k ∈ Set.range f := ⟨k, rfl⟩
      exact hb hk
  exact hglb.csInf_eq (Set.range_nonempty f)

/-- Exact infimum of car `j`:
$\inf_k \mathrm{divisorCarTerm}\; s\; n\; j\; k = f_s(n \cdot \mathrm{carPrefix}\; n\; j)$. -/
theorem sInf_range_divisorCarTerm {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    sInf (Set.range (divisorCarTerm s n j)) = divisorRatio s (n * carPrefix n j) :=
  sInf_range_of_strictAnti_tendsto (strictAnti_divisorCarTerm hs hn j)
    (tendsto_divisorCarTerm hs hn j)

/-- Exact infimum of the initial car ($j = 0$):
$\inf_k \mathrm{divisorCarTerm}\; s\; n\; 0\; k = f_s(n)$. -/
theorem sInf_range_divisorCarTerm_zero {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    sInf (Set.range (divisorCarTerm s n 0)) = divisorRatio s n := by
  rw [sInf_range_divisorCarTerm hs hn 0, carPrefix_zero, mul_one]

/-- For every $s > 0$ and $n > 0$, `divisorCarTerm s n` forms a train (`IsTrain`). -/
theorem isTrain_divisorCarTerm {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    IsTrain (divisorCarTerm s n) where
  car_lt_next j m k := by
    simp only [divisorCarTerm_def]
    refine prop1_car_lt_next hs hn j (coprimePrimeEnum_prime hn (j + m))
      (coprimePrimeEnum_prime hn (j + 1 + k)) (coprimePrimeEnum_not_dvd hn (j + m))
      (coprimePrimeEnum_not_dvd hn (j + 1 + k)) ?_ ?_
    · intro hj
      exact (coprimePrimeEnum_strictMono hn) (by omega)
    · exact (coprimePrimeEnum_strictMono hn) (by omega)
  sInf_next_eq_sSup j := by
    rw [sInf_range_divisorCarTerm hs hn (j + 1), sSup_range_divisorCarTerm hs hn j]
  strictAnti_car j := strictAnti_divisorCarTerm hs hn j

/-- The canonical train of normalized divisor ratios based at $n > 0$ for exponent $s > 0$. -/
@[simps]
noncomputable def divisorTrain (s : ℝ) (hs : 0 < s) (n : ℕ) (hn : 0 < n) : Train where
  cars := divisorCarTerm s n
  car_lt_next := (isTrain_divisorCarTerm hs hn).car_lt_next
  sInf_next_eq_sSup := (isTrain_divisorCarTerm hs hn).sInf_next_eq_sSup
  strictAnti_car := (isTrain_divisorCarTerm hs hn).strictAnti_car

end CoprimePrimeTrains

section QuantitativeWolkeApproximation

/-- Exact difference identity for prime multiples: for $m > 0$ and prime $p \nmid m$,
$f_s(mp) - f_s(m) = \frac{f_s(m) m^s}{(mp)^s}$. -/
theorem divisorRatio_mul_prime_sub {s : ℝ} {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) :
    divisorRatio s (m * p) - divisorRatio s m =
      divisorRatio s m * (m : ℝ) ^ s / ((m * p : ℕ) : ℝ) ^ s := by
  rw [divisorRatio_mul_prime_of_not_dvd hp hndvd]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hms_ne : (m : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hm_pos s).ne'
  have hps_ne : (p : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp_pos s).ne'
  rw [Nat.cast_mul, Real.mul_rpow hm_pos.le hp_pos.le, Real.rpow_neg hp_pos.le s]
  field_simp
  ring

/-- Quantitative rational-rate approximation on `posDivisorRange s`: for $s > 0$ and every
$a \in R(f_s)$, there exists $C > 0$ such that $|f_s(n) - a| \le C / n^s$ has infinitely many
positive integer solutions $n$. -/
theorem wolke_on_range {s : ℝ} (hs : 0 < s) {a : ℝ} (ha : a ∈ posDivisorRange s) :
    ∃ C > 0, Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio s n - a| ≤ C / (n : ℝ) ^ s} := by
  rcases mem_posDivisorRange.mp ha with ⟨m, hm, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨divisorRatio s m * (m : ℝ) ^ s,
    mul_pos (divisorRatio_pos hm) (Real.rpow_pos_of_pos hm_pos s), ?_⟩
  refine Set.infinite_iff_exists_gt.mpr fun K ↦ ?_
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (max (m + 1) (K + 1))
  have hmp : m < p := lt_of_lt_of_le (Nat.lt_succ_self m) ((le_max_left _ _).trans hMp)
  have hKp : K < p := lt_of_lt_of_le (Nat.lt_succ_self K) ((le_max_right _ _).trans hMp)
  have hndvd : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm hmp
  refine ⟨m * p, ⟨mul_pos hm hp.pos, ?_⟩, lt_of_lt_of_le hKp (Nat.le_mul_of_pos_left p hm)⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hps : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) hs
  have hinv : (0 : ℝ) < (p : ℝ) ^ (-s) := by
    rw [Real.rpow_neg hp_pos.le s]
    exact inv_pos.mpr (zero_lt_one.trans hps)
  have hlt : divisorRatio s m < divisorRatio s (m * p) := by
    rw [divisorRatio_mul_prime_of_not_dvd hp hndvd]
    exact lt_mul_of_one_lt_right (divisorRatio_pos hm) (lt_add_of_pos_right 1 hinv)
  rw [abs_of_pos (sub_pos.mpr hlt), divisorRatio_mul_prime_sub hm hp hndvd]

/-- Shifted-exponent approximation on `posDivisorRange s` with $n \ge 2$: for $s > 0$,
$a \in R(f_s)$, and $\varepsilon > 0$, there are infinitely many $n \ge 2$ satisfying
$|f_s(n) - a| \le 1 / n^{s - \varepsilon}$. -/
theorem wolke_on_range_sub_eps_two_le {s : ℝ} (hs : 0 < s) {a : ℝ}
    (ha : a ∈ posDivisorRange s) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (s - ε)} := by
  obtain ⟨C, _, hS⟩ := wolke_on_range hs ha
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (Filter.eventually_ge_atTop C))
  have hinf : ({n : ℕ | 0 < n ∧ |divisorRatio s n - a| ≤ C / (n : ℝ) ^ s} \
      (Finset.range (max 2 N) : Set ℕ)).Infinite :=
    hS.sdiff (Finset.finite_toSet _)
  refine hinf.mono fun n hn ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hn
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N) hn.2
  have hnN : N ≤ n := le_trans (le_max_right 2 N) hn.2
  refine ⟨hn2, hn.1.2.trans ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn_pos s
  have h2 : (0 : ℝ) < (n : ℝ) ^ (s - ε) := Real.rpow_pos_of_pos hn_pos (s - ε)
  rw [div_le_div_iff₀ h1 h2, one_mul]
  calc
    C * (n : ℝ) ^ (s - ε) ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (s - ε) :=
      mul_le_mul_of_nonneg_right (hN n hnN) h2.le
    _ = (n : ℝ) ^ (ε + (s - ε)) := (Real.rpow_add hn_pos ε (s - ε)).symm
    _ = (n : ℝ) ^ s := by ring_nf

/-- Shifted-exponent approximation on `posDivisorRange s`: for $s > 0$, $a \in R(f_s)$, and
$\varepsilon > 0$, there are infinitely many positive integers $n$ satisfying
$|f_s(n) - a| \le 1 / n^{s - \varepsilon}$. -/
theorem wolke_on_range_sub_eps {s : ℝ} (hs : 0 < s) {a : ℝ}
    (ha : a ∈ posDivisorRange s) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (s - ε)} := by
  refine (wolke_on_range_sub_eps_two_le hs ha hε).mono ?_
  rintro n ⟨hn, h⟩
  exact ⟨by omega, h⟩

end QuantitativeWolkeApproximation

end Papers.arxiv_2406_03497
