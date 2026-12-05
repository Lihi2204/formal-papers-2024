module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vorashil Farzaliyev, "Expansions of real
   numbers in non-integer bases and charaterisation of Lazy expansion of 1", arXiv:2412.10378
   (v1), https://arxiv.org/abs/2412.10378v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2412_10378.Basic

/-!
# Beta-Expansion Algorithms and Combined Greedy/Lazy Expansions

Formalization of the three $\beta$-expansion algorithms in Chapter 1 and the combined
greedy/lazy expansion construction in Chapter 2, Section 2.1 of Farzaliyev (`arXiv:2412.10378v1`),
under standard Lean axioms:

1. **Algorithm 1.1** (`alg1StepIndex`, `alg1Map`, `alg1Orbit`, `alg1Exp`): iterative subtraction
   of the largest available negative power $\beta^{-m}$, proved valid in both the finite case
   (`lemma1_1`) and the infinite case (`lemma1_2`) via monotone bounded convergence.
2. **Algorithm 1.2 — Greedy Map $T$** (`greedyMap`, `greedyOrbit`, `greedyDigit`): full binary
   digit sequence generation on $[0, 1 / (\beta - 1)]$ for $\beta \in (1, 2)$, proved convergent
   in `lemma1_3`.
3. **Section 1.3 — Lazy Map $R$** (`lazyMap`, `lazyOrbit`, `lazyDigit`): threshold-shifted
   expansion map with threshold $(\beta(\beta - 1))^{-1}$, proved convergent in
   `lazyDigit_evalBeta`.
4. **Chapter 2, Section 2.1 — Combined $T$/$R$ Expansions** (`mixedStep`, `mixedOrbit`,
   `mixedDigit`): interval partition $[0, \beta^{-1}) \cup [\beta^{-1}, (\beta(\beta - 1))^{-1}]
   \cup ((\beta(\beta - 1))^{-1}, (\beta - 1)^{-1}]$, overlap/switchability properties, and
   convergence `mixedDigit_evalBeta` for arbitrary binary switching schedules $u : \mathbb{N} \to
   \mathrm{Bool}$.

## Main declarations

* `alg1StepIndex`, `alg1Map`, `alg1Orbit`, `alg1Exp`: Algorithm 1.1 state map, orbit, and
  positive exponent sequence.
* `lemma1_1`, `lemma1_2`: finite and infinite convergence of Algorithm 1.1 for $\beta > 1$ and
  $x \ge 0$.
* `greedyMap`, `greedyOrbit`, `greedyDigit`, `lemma1_3`: greedy map $T$, orbit, digit sequence,
  and convergence $\mathrm{evalBeta}\,\beta\,(\mathrm{greedyDigit}\,\beta\,x) = x$.
* `lazyMap`, `lazyOrbit`, `lazyDigit`, `lazyDigit_evalBeta`: lazy map $R$, orbit, digit sequence,
  and convergence $\mathrm{evalBeta}\,\beta\,(\mathrm{lazyDigit}\,\beta\,x) = x$.
* `mixedStep`, `mixedStepDigit`, `mixedOrbit`, `mixedDigit`, `mixedDigit_evalBeta`: non-autonomous
  switching between $T$ and $R$ and convergence of the resulting binary $\beta$-expansions.

## Source correspondence

* `main.tex` (`arXiv:2412.10378v1`):
  * Chapter 1, Section 1.1 (lines 93–243) — `alg1StepIndex`, `alg1Map`, `alg1Orbit`, `alg1Exp`,
    `alg1_sub_orbit_eq_sum`, `lemma1_1`, `lemma1_2`.
  * Chapter 1, Section 1.2 & Figure 1.1 (`graph3.png`, lines 244–337) — `greedyMap`,
    `greedyOrbit`, `greedyDigit`, `greedy_sum_eq_sub`, `lemma1_3`.
  * Chapter 1, Section 1.3 & Figure 1.2 (`graph4.png`, lines 339–374) — `lazyMap`, `lazyOrbit`,
    `lazyDigit`, `lazy_sum_eq_sub`, `lazyDigit_evalBeta`.
  * Chapter 2, Section 2.1 & Figure 2.1 (`graph1.png`, lines 378–425) —
    `inv_lt_inv_mul_sub_one`, `inv_mul_sub_one_lt_inv_sub_one`, `greedyMap_eq_lazyMap_of_lt_inv`,
    `greedyMap_eq_lazyMap_of_inv_mul_sub_one_lt`, `switchable_mem_Icc_on_middle`, `mixedStep`,
    `mixedOrbit`, `mixedDigit`, `mixedDigit_evalBeta`.

## Formalization Notes

* In Chapter 1, Section 1.1 (lines 102–111), the displayed piecewise formula for $T(x)$ writes
  strict inequalities $\beta^{-(n-1)} > x > \beta^{-n}$ and omits boundary values $x = \beta^{-n}$;
  `alg1StepIndex` uses $(\beta^{m+1})^{-1} \le y$ so boundary values are included cleanly.
* In Chapter 2, Section 2.1 (lines 398–401 and 407–410), the displayed prose formulas for
  $T^{(i)}(x)$ on $[0, \beta^{-1})$ and $[\beta^{-1}, (\beta(\beta - 1))^{-1}]$ have the $-1$
  shift swapped relative to Section 1.2, `graph1.png`, and the digit assignments $a_i = 0$ and
  $a_i = 1$ on lines 403 and 412; the formalization follows Section 1.2 and `graph1.png`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10378

open Filter Topology

/-! ### Chapter 1, Section 1.1: Algorithm 1.1 -/

/-- Existence of a natural number `m` such that `(β ^ (m + 1))⁻¹ ≤ y` when `1 < β` and `0 < y`. -/
theorem exists_inv_pow_succ_le {β y : ℝ} (hβ : 1 < β) (hy : 0 < y) :
    ∃ m : ℕ, (β ^ (m + 1))⁻¹ ≤ y := by
  have htend : Tendsto (fun m : ℕ ↦ (β ^ (m + 1))⁻¹) atTop (nhds 0) :=
    (summable_inv_pow_succ hβ).tendsto_atTop_zero
  obtain ⟨m, hm⟩ := (htend.eventually (eventually_lt_nhds hy)).exists
  exact ⟨m, le_of_lt hm⟩

/-- Least index `m : ℕ` with `(β ^ (m + 1))⁻¹ ≤ y`, representing `m₁ - 1` where `m₁ ≥ 1` is the
smallest positive integer satisfying `β ^ (-m₁) ≤ y`. -/
noncomputable def alg1StepIndex (β y : ℝ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, (β ^ (m + 1))⁻¹ ≤ y then Nat.find h else 0

/-- Defining inequality `(β ^ (alg1StepIndex β y + 1))⁻¹ ≤ y` for `1 < β` and `0 < y`. -/
theorem alg1StepIndex_spec {β y : ℝ} (hβ : 1 < β) (hy : 0 < y) :
    (β ^ (alg1StepIndex β y + 1))⁻¹ ≤ y := by
  have hex := exists_inv_pow_succ_le hβ hy
  dsimp [alg1StepIndex]
  split_ifs
  exact Nat.find_spec hex

/-- Minimality of `alg1StepIndex β y`: any smaller index `m` satisfies `y < (β ^ (m + 1))⁻¹`. -/
theorem alg1StepIndex_lt {β y : ℝ} (hβ : 1 < β) (hy : 0 < y) {m : ℕ}
    (hm : m < alg1StepIndex β y) : y < (β ^ (m + 1))⁻¹ := by
  have hex := exists_inv_pow_succ_le hβ hy
  dsimp [alg1StepIndex] at hm
  split_ifs at hm
  exact lt_of_not_ge (Nat.find_min hex hm)

/-- One step of the subtraction map `T(y)` in Algorithm 1.1: subtracts the largest available
negative power `(β ^ (m + 1))⁻¹ ≤ y` when `0 < y`, and fixes `y ≤ 0` at `0`. -/
noncomputable def alg1Map (β y : ℝ) : ℝ :=
  if 0 < y then y - (β ^ (alg1StepIndex β y + 1))⁻¹ else 0

/-- `alg1Map β y` is nonnegative whenever `1 < β` and `0 ≤ y`. -/
theorem alg1Map_nonneg {β y : ℝ} (hβ : 1 < β) (hy : 0 ≤ y) : 0 ≤ alg1Map β y := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [alg1Map]
  · dsimp [alg1Map]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    exact sub_nonneg.mpr (alg1StepIndex_spec hβ hpos)

/-- `alg1Map β y` is strictly smaller than `y` whenever `1 < β` and `0 < y`. -/
theorem alg1Map_lt_self {β y : ℝ} (hβ : 1 < β) (hy : 0 < y) : alg1Map β y < y := by
  dsimp [alg1Map]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  have hpow : 0 < (β ^ (alg1StepIndex β y + 1))⁻¹ :=
    inv_pos.mpr (pow_pos (by linarith) _)
  linarith

/-- `alg1Map β y ≤ y` whenever `1 < β` and `0 ≤ y`. -/
theorem alg1Map_le_self {β y : ℝ} (hβ : 1 < β) (hy : 0 ≤ y) : alg1Map β y ≤ y := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [alg1Map]
  · exact le_of_lt (alg1Map_lt_self hβ hpos)

/-- Orbit `T^{(n)}(x)` under Algorithm 1.1. -/
noncomputable def alg1Orbit (β x : ℝ) (n : ℕ) : ℝ :=
  (alg1Map β)^[n] x

/-- Base case `alg1Orbit β x 0 = x`. -/
@[simp]
theorem alg1Orbit_zero (β x : ℝ) : alg1Orbit β x 0 = x :=
  rfl

/-- Recursive step `alg1Orbit β x (n + 1) = alg1Map β (alg1Orbit β x n)`. -/
theorem alg1Orbit_succ (β x : ℝ) (n : ℕ) :
    alg1Orbit β x (n + 1) = alg1Map β (alg1Orbit β x n) :=
  Function.iterate_succ_apply' _ _ _

/-- Positive exponent `m_{n+1} = alg1StepIndex β (alg1Orbit β x n) + 1 ≥ 1` produced at step
`n` of Algorithm 1.1. -/
noncomputable def alg1Exp (β x : ℝ) (n : ℕ) : ℕ :=
  alg1StepIndex β (alg1Orbit β x n) + 1

/-- Difference between consecutive orbit iterates when `0 < alg1Orbit β x n`. -/
theorem alg1Orbit_sub_succ {β x : ℝ} {n : ℕ} (hpos : 0 < alg1Orbit β x n) :
    alg1Orbit β x n - alg1Orbit β x (n + 1) = (β ^ (alg1Exp β x n))⁻¹ := by
  rw [alg1Orbit_succ]
  dsimp [alg1Map, alg1Exp]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
  ring

/-- Nonnegativity invariance `0 ≤ alg1Orbit β x n` for `1 < β` and `0 ≤ x`. -/
theorem alg1Orbit_nonneg {β x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ alg1Orbit β x n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [alg1Orbit_succ]
    exact alg1Map_nonneg hβ ih

/-- Antitonicity of `alg1Orbit β x` for `1 < β` and `0 ≤ x`. -/
theorem alg1Orbit_antitone {β x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) :
    Antitone (alg1Orbit β x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [alg1Orbit_succ]
  exact alg1Map_le_self hβ (alg1Orbit_nonneg hβ hx n)

/-- Upper bound `alg1Orbit β x n ≤ x` for `1 < β` and `0 ≤ x`. -/
theorem alg1Orbit_le_self {β x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) (n : ℕ) :
    alg1Orbit β x n ≤ x :=
  alg1Orbit_antitone hβ hx (Nat.zero_le n)

/-- Strict antitonicity of `alg1Orbit β x` when all orbit iterates are strictly positive. -/
theorem alg1Orbit_strictAnti {β x : ℝ} (hβ : 1 < β) (hpos : ∀ n : ℕ, 0 < alg1Orbit β x n) :
    StrictAnti (alg1Orbit β x) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [alg1Orbit_succ]
  exact alg1Map_lt_self hβ (hpos n)

/-- Telescoping identity `x - alg1Orbit β x n = ∑ i ∈ Finset.range n, (β ^ (alg1Exp β x i))⁻¹`
while all prior orbit iterates remain strictly positive. -/
theorem alg1_sub_orbit_eq_sum {β x : ℝ} {n : ℕ} (hpos : ∀ i < n, 0 < alg1Orbit β x i) :
    x - alg1Orbit β x n = ∑ i ∈ Finset.range n, (β ^ (alg1Exp β x i))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (fun i hi ↦ hpos i (Nat.lt_succ_of_lt hi)),
      ← alg1Orbit_sub_succ (hpos n (Nat.lt_succ_self n))]
    ring

/-- Finite termination identity for Algorithm 1.1: if `alg1Orbit β x n = 0` with strictly
positive earlier iterates, then `x` equals the finite sum of the first `n` powers
`(β ^ (alg1Exp β x i))⁻¹`. -/
theorem lemma1_1 {β x : ℝ} (_hβ : 1 < β) (_hx : 0 ≤ x) {n : ℕ}
    (hzero : alg1Orbit β x n = 0) (hpos : ∀ i < n, 0 < alg1Orbit β x i) :
    x = ∑ i ∈ Finset.range n, (β ^ (alg1Exp β x i))⁻¹ := by
  have htel := alg1_sub_orbit_eq_sum hpos
  rwa [hzero, sub_zero] at htel

/-- If all orbit iterates of Algorithm 1.1 remain strictly positive, then `alg1Orbit β x n`
converges to `0` as `n → ∞`. -/
theorem tendsto_alg1Orbit_zero {β x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x)
    (hpos : ∀ n : ℕ, 0 < alg1Orbit β x n) :
    Tendsto (alg1Orbit β x) atTop (nhds 0) := by
  have hanti := alg1Orbit_antitone hβ hx
  have hbdd : BddBelow (Set.range (alg1Orbit β x)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact alg1Orbit_nonneg hβ hx n⟩
  set a := ⨅ n : ℕ, alg1Orbit β x n
  have ha_tend : Tendsto (alg1Orbit β x) atTop (nhds a) :=
    tendsto_atTop_ciInf hanti hbdd
  have ha_nonneg : 0 ≤ a := le_ciInf fun n ↦ alg1Orbit_nonneg hβ hx n
  have ha_eq : a = 0 := by
    by_contra ha_ne
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha_ne)
    have ha_shift : Tendsto (fun n : ℕ ↦ alg1Orbit β x (n + 1)) atTop (nhds a) :=
      (tendsto_add_atTop_iff_nat 1).mpr ha_tend
    have hdiff : Tendsto (fun n : ℕ ↦ alg1Orbit β x n - alg1Orbit β x (n + 1)) atTop
        (nhds (a - a)) := ha_tend.sub ha_shift
    rw [sub_self] at hdiff
    have hpow_tend : Tendsto (fun n : ℕ ↦ (β ^ (alg1Exp β x n))⁻¹) atTop (nhds 0) :=
      hdiff.congr fun n ↦ alg1Orbit_sub_succ (hpos n)
    have hmul_tend : Tendsto (fun n : ℕ ↦ β * (β ^ (alg1Exp β x n))⁻¹) atTop (nhds 0) := by
      simpa using hpow_tend.const_mul β
    have hβ_inv_pos : 0 < β⁻¹ := inv_pos.mpr (by linarith)
    have hev₁ := hmul_tend.eventually (eventually_lt_nhds ha_pos)
    have hev₂ := hpow_tend.eventually (eventually_lt_nhds hβ_inv_pos)
    obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
    have hidx_pos : 0 < alg1StepIndex β (alg1Orbit β x n) := by
      by_contra h0
      have hidx0 : alg1StepIndex β (alg1Orbit β x n) = 0 := Nat.eq_zero_of_not_pos h0
      have hpow1 : (β ^ (alg1Exp β x n))⁻¹ = β⁻¹ := by
        simp [alg1Exp, hidx0]
      linarith
    set m := alg1StepIndex β (alg1Orbit β x n) - 1
    have hm_lt : m < alg1StepIndex β (alg1Orbit β x n) := Nat.sub_lt hidx_pos Nat.one_pos
    have horb_lt : alg1Orbit β x n < (β ^ (m + 1))⁻¹ :=
      alg1StepIndex_lt hβ (hpos n) hm_lt
    have hm_succ : m + 1 = alg1StepIndex β (alg1Orbit β x n) :=
      Nat.sub_add_cancel hidx_pos
    have hpow_rel : (β ^ (m + 1))⁻¹ = β * (β ^ (alg1Exp β x n))⁻¹ := by
      have hβ0 : β ≠ 0 := by linarith
      rw [hm_succ]
      dsimp [alg1Exp]
      rw [pow_succ', mul_inv]
      field_simp
    have ha_le : a ≤ alg1Orbit β x n := ciInf_le hbdd n
    linarith
  rwa [ha_eq] at ha_tend

/-- Infinite convergence of Algorithm 1.1: if `alg1Orbit β x n > 0` for all `n : ℕ`, then the
series `∑' n, (β ^ (alg1Exp β x n))⁻¹` is summable and converges to `x`. -/
theorem lemma1_2 {β x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x)
    (hpos : ∀ n : ℕ, 0 < alg1Orbit β x n) :
    Summable (fun n : ℕ ↦ (β ^ (alg1Exp β x n))⁻¹) ∧
      x = ∑' n : ℕ, (β ^ (alg1Exp β x n))⁻¹ := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (β ^ (alg1Exp β x n))⁻¹ := fun n ↦
    inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have hsum_le : ∀ n : ℕ, ∑ i ∈ Finset.range n, (β ^ (alg1Exp β x i))⁻¹ ≤ x := by
    intro n
    rw [← alg1_sub_orbit_eq_sum (fun i _ ↦ hpos i)]
    linarith [alg1Orbit_nonneg hβ hx n]
  have hsum : Summable (fun n : ℕ ↦ (β ^ (alg1Exp β x n))⁻¹) :=
    summable_of_sum_range_le hnonneg hsum_le
  have htend_part :
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (β ^ (alg1Exp β x i))⁻¹) atTop (nhds x) := by
    have hsub : Tendsto (fun n : ℕ ↦ x - alg1Orbit β x n) atTop (nhds (x - 0)) :=
      tendsto_const_nhds.sub (tendsto_alg1Orbit_zero hβ hx hpos)
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ alg1_sub_orbit_eq_sum (fun i _ ↦ hpos i)
  refine ⟨hsum, ?_⟩
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend_part).symm

/-! ### General Convergence Criterion for Bounded Binary Digit Orbits -/

/-- Telescoping partial sum identity for any digit-orbit recursion
`orb (n + 1) = β * orb n - (a n : ℝ)` with `orb 0 = x`. -/
theorem digit_orbit_sum_eq_sub {β x : ℝ} (hβ : 1 < β)
    (orb : ℕ → ℝ) (a : ℕ → Fin 2)
    (h0 : orb 0 = x)
    (hstep : ∀ n : ℕ, orb (n + 1) = β * orb n - (a n : ℝ)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a i : ℝ) * (β ^ (i + 1))⁻¹ =
      x - orb n * (β ^ n)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hstep n, pow_succ', mul_inv]
    field_simp
    ring

/-- General convergence theorem for bounded binary digit-orbit iterations: if `orb 0 = x`,
`0 ≤ orb n ≤ 1 / (β - 1)`, and `orb (n + 1) = β * orb n - (a n : ℝ)` for all `n`, then
`evalBeta β a = x`. -/
theorem evalBeta_eq_of_digit_orbit {β x : ℝ} (hβ : 1 < β)
    (orb : ℕ → ℝ) (a : ℕ → Fin 2)
    (h0 : orb 0 = x)
    (hnonneg : ∀ n : ℕ, 0 ≤ orb n)
    (hle : ∀ n : ℕ, orb n ≤ 1 / (β - 1))
    (hstep : ∀ n : ℕ, orb (n + 1) = β * orb n - (a n : ℝ)) :
    evalBeta β a = x := by
  have hinv_nonneg : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hpow_zero : Tendsto (fun n : ℕ ↦ (β ^ n)⁻¹) atTop (nhds 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
  have hupper : Tendsto (fun n : ℕ ↦ (1 / (β - 1)) * (β ^ n)⁻¹) atTop (nhds 0) := by
    simpa using hpow_zero.const_mul (1 / (β - 1))
  have horb_zero : Tendsto (fun n : ℕ ↦ orb n * (β ^ n)⁻¹) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_)
      (fun n ↦ ?_)
    · exact mul_nonneg (hnonneg n) (inv_nonneg.mpr (pow_nonneg (by linarith) _))
    · exact mul_le_mul_of_nonneg_right (hle n) (inv_nonneg.mpr (pow_nonneg (by linarith) _))
  have hpart :
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (a i : ℝ) * (β ^ (i + 1))⁻¹) atTop (nhds x) := by
    have hsub : Tendsto (fun n : ℕ ↦ x - orb n * (β ^ n)⁻¹) atTop (nhds (x - 0)) :=
      tendsto_const_nhds.sub horb_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ (digit_orbit_sum_eq_sub hβ orb a h0 hstep n).symm
  rw [evalBeta_def]
  exact tendsto_nhds_unique (summable_evalBeta hβ a).hasSum.tendsto_sum_nat hpart

/-! ### Chapter 1, Section 1.2: Algorithm 1.2 (Greedy Map $T$) -/

/-- Greedy transformation `T(y) = if β⁻¹ ≤ y then β * y - 1 else β * y`. -/
noncomputable def greedyMap (β y : ℝ) : ℝ :=
  if β⁻¹ ≤ y then β * y - 1 else β * y

/-- Greedy orbit `T^{(n)}(x)` starting from `x`. -/
noncomputable def greedyOrbit (β x : ℝ) (n : ℕ) : ℝ :=
  (greedyMap β)^[n] x

/-- Base case `greedyOrbit β x 0 = x`. -/
@[simp]
theorem greedyOrbit_zero (β x : ℝ) : greedyOrbit β x 0 = x :=
  rfl

/-- Recursive step `greedyOrbit β x (n + 1) = greedyMap β (greedyOrbit β x n)`. -/
theorem greedyOrbit_succ (β x : ℝ) (n : ℕ) :
    greedyOrbit β x (n + 1) = greedyMap β (greedyOrbit β x n) :=
  Function.iterate_succ_apply' _ _ _

/-- Binary digit `a_n ∈ {0, 1}` produced at step `n` of the greedy algorithm. -/
noncomputable def greedyDigit (β x : ℝ) (n : ℕ) : Fin 2 :=
  if β⁻¹ ≤ greedyOrbit β x n then 1 else 0

/-- `greedyMap β y` is nonnegative whenever `1 < β` and `0 ≤ y`. -/
theorem greedyMap_nonneg {β y : ℝ} (hβ : 1 < β) (hy : 0 ≤ y) : 0 ≤ greedyMap β y := by
  have hβ0 : β ≠ 0 := by linarith
  dsimp [greedyMap]
  split_ifs with hge
  · have h1 : 1 ≤ β * y := by
      calc (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ0).symm
        _ ≤ β * y := mul_le_mul_of_nonneg_left hge (by linarith)
    linarith
  · exact mul_nonneg (by linarith) hy

/-- `greedyMap β y ≤ 1 / (β - 1)` whenever `1 < β < 2` and `y ≤ 1 / (β - 1)`. -/
theorem greedyMap_le_inv_sub_one {β y : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hy : y ≤ 1 / (β - 1)) : greedyMap β y ≤ 1 / (β - 1) := by
  have hβ0 : β ≠ 0 := by linarith
  have hsub_pos : 0 < β - 1 := by linarith
  dsimp [greedyMap]
  split_ifs with hge
  · have hmul : β * y ≤ β * (1 / (β - 1)) := mul_le_mul_of_nonneg_left hy (by linarith)
    have hid : β * (1 / (β - 1)) - 1 = 1 / (β - 1) := by
      field_simp
      ring
    linarith
  · push Not at hge
    have hmul : β * y ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left (le_of_lt hge) (by linarith)
    rw [mul_inv_cancel₀ hβ0] at hmul
    have h1_le : (1 : ℝ) ≤ 1 / (β - 1) := by
      rw [le_div_iff₀ hsub_pos]
      linarith
    linarith

/-- Nonnegativity invariance `0 ≤ greedyOrbit β x n` for `1 < β` and `0 ≤ x`. -/
theorem greedyOrbit_nonneg {β x : ℝ} (hβ : 1 < β) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ greedyOrbit β x n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [greedyOrbit_succ]
    exact greedyMap_nonneg hβ ih

/-- Upper bound invariance `greedyOrbit β x n ≤ 1 / (β - 1)` for `1 < β < 2` and
`x ≤ 1 / (β - 1)`. -/
theorem greedyOrbit_le_inv_sub_one {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx : x ≤ 1 / (β - 1)) (n : ℕ) : greedyOrbit β x n ≤ 1 / (β - 1) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [greedyOrbit_succ]
    exact greedyMap_le_inv_sub_one hβ₁ hβ₂ ih

/-- Step relation `greedyOrbit β x (n + 1) = β * greedyOrbit β x n - (greedyDigit β x n : ℝ)`. -/
theorem greedyOrbit_succ_eq_sub_digit (β x : ℝ) (n : ℕ) :
    greedyOrbit β x (n + 1) = β * greedyOrbit β x n - (greedyDigit β x n : ℝ) := by
  rw [greedyOrbit_succ]
  dsimp [greedyMap, greedyDigit]
  split_ifs <;> norm_num

/-- Finite telescoping identity for the greedy expansion partial sums. -/
theorem greedy_sum_eq_sub {β x : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∑ i ∈ Finset.range n, (greedyDigit β x i : ℝ) * (β ^ (i + 1))⁻¹ =
      x - greedyOrbit β x n * (β ^ n)⁻¹ :=
  digit_orbit_sum_eq_sub hβ (greedyOrbit β x) (greedyDigit β x) rfl
    (greedyOrbit_succ_eq_sub_digit β x) n

/-- Convergence of the greedy expansion: for `1 < β < 2` and `x ∈ [0, 1 / (β - 1)]`,
`evalBeta β (greedyDigit β x) = x`. -/
theorem lemma1_3 {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) :
    evalBeta β (greedyDigit β x) = x :=
  evalBeta_eq_of_digit_orbit hβ₁ (greedyOrbit β x) (greedyDigit β x) rfl
    (greedyOrbit_nonneg hβ₁ hx₀) (greedyOrbit_le_inv_sub_one hβ₁ hβ₂ hx₁)
    (greedyOrbit_succ_eq_sub_digit β x)

/-- Membership `greedyDigit β x ∈ betaExpansionSet β x` for `1 < β < 2` and
`x ∈ [0, 1 / (β - 1)]`. -/
theorem greedyDigit_mem_betaExpansionSet {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) :
    greedyDigit β x ∈ betaExpansionSet β x :=
  lemma1_3 hβ₁ hβ₂ hx₀ hx₁

/-! ### Chapter 1, Section 1.3: Lazy Map $R$ -/

/-- Lazy transformation `R(y) = if y ≤ (β * (β - 1))⁻¹ then β * y else β * y - 1`. -/
noncomputable def lazyMap (β y : ℝ) : ℝ :=
  if y ≤ (β * (β - 1))⁻¹ then β * y else β * y - 1

/-- Lazy orbit `R^{(n)}(x)` starting from `x`. -/
noncomputable def lazyOrbit (β x : ℝ) (n : ℕ) : ℝ :=
  (lazyMap β)^[n] x

/-- Base case `lazyOrbit β x 0 = x`. -/
@[simp]
theorem lazyOrbit_zero (β x : ℝ) : lazyOrbit β x 0 = x :=
  rfl

/-- Recursive step `lazyOrbit β x (n + 1) = lazyMap β (lazyOrbit β x n)`. -/
theorem lazyOrbit_succ (β x : ℝ) (n : ℕ) :
    lazyOrbit β x (n + 1) = lazyMap β (lazyOrbit β x n) :=
  Function.iterate_succ_apply' _ _ _

/-- Binary digit `b_n ∈ {0, 1}` produced at step `n` of the lazy algorithm. -/
noncomputable def lazyDigit (β x : ℝ) (n : ℕ) : Fin 2 :=
  if lazyOrbit β x n ≤ (β * (β - 1))⁻¹ then 0 else 1

/-- `lazyMap β y` is nonnegative whenever `1 < β < 2` and `0 ≤ y`. -/
theorem lazyMap_nonneg {β y : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) (hy : 0 ≤ y) :
    0 ≤ lazyMap β y := by
  have hβ0 : β ≠ 0 := by linarith
  have hsub_pos : 0 < β - 1 := by linarith
  have hprod_pos : 0 < β * (β - 1) := mul_pos (by linarith) hsub_pos
  dsimp [lazyMap]
  split_ifs with hle
  · exact mul_nonneg (by linarith) hy
  · push Not at hle
    have hinv_lt : β⁻¹ ≤ (β * (β - 1))⁻¹ := by
      rw [inv_le_inv₀ (by linarith) hprod_pos]
      nlinarith
    have h1 : 1 ≤ β * y := by
      calc (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ0).symm
        _ ≤ β * y := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_le_of_lt hinv_lt hle))
            (by linarith)
    linarith

/-- `lazyMap β y ≤ 1 / (β - 1)` whenever `1 < β` and `y ≤ 1 / (β - 1)`. -/
theorem lazyMap_le_inv_sub_one {β y : ℝ} (hβ₁ : 1 < β) (hy : y ≤ 1 / (β - 1)) :
    lazyMap β y ≤ 1 / (β - 1) := by
  have hβ0 : β ≠ 0 := by linarith
  have hsub_pos : 0 < β - 1 := by linarith
  dsimp [lazyMap]
  split_ifs with hle
  · have hmul : β * y ≤ β * (β * (β - 1))⁻¹ := mul_le_mul_of_nonneg_left hle (by linarith)
    have hid : β * (β * (β - 1))⁻¹ = 1 / (β - 1) := by
      field_simp
    linarith
  · have hmul : β * y ≤ β * (1 / (β - 1)) := mul_le_mul_of_nonneg_left hy (by linarith)
    have hid : β * (1 / (β - 1)) - 1 = 1 / (β - 1) := by
      field_simp
      ring
    linarith

/-- Nonnegativity invariance `0 ≤ lazyOrbit β x n` for `1 < β < 2` and `0 ≤ x`. -/
theorem lazyOrbit_nonneg {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ lazyOrbit β x n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [lazyOrbit_succ]
    exact lazyMap_nonneg hβ₁ hβ₂ ih

/-- Upper bound invariance `lazyOrbit β x n ≤ 1 / (β - 1)` for `1 < β` and
`x ≤ 1 / (β - 1)`. -/
theorem lazyOrbit_le_inv_sub_one {β x : ℝ} (hβ₁ : 1 < β) (hx : x ≤ 1 / (β - 1)) (n : ℕ) :
    lazyOrbit β x n ≤ 1 / (β - 1) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [lazyOrbit_succ]
    exact lazyMap_le_inv_sub_one hβ₁ ih

/-- Step relation `lazyOrbit β x (n + 1) = β * lazyOrbit β x n - (lazyDigit β x n : ℝ)`. -/
theorem lazyOrbit_succ_eq_sub_digit (β x : ℝ) (n : ℕ) :
    lazyOrbit β x (n + 1) = β * lazyOrbit β x n - (lazyDigit β x n : ℝ) := by
  rw [lazyOrbit_succ]
  dsimp [lazyMap, lazyDigit]
  split_ifs <;> norm_num

/-- Finite telescoping identity for the lazy expansion partial sums. -/
theorem lazy_sum_eq_sub {β x : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∑ i ∈ Finset.range n, (lazyDigit β x i : ℝ) * (β ^ (i + 1))⁻¹ =
      x - lazyOrbit β x n * (β ^ n)⁻¹ :=
  digit_orbit_sum_eq_sub hβ (lazyOrbit β x) (lazyDigit β x) rfl
    (lazyOrbit_succ_eq_sub_digit β x) n

/-- Convergence of the lazy expansion: for `1 < β < 2` and `x ∈ [0, 1 / (β - 1)]`,
`evalBeta β (lazyDigit β x) = x`. -/
theorem lazyDigit_evalBeta {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) :
    evalBeta β (lazyDigit β x) = x :=
  evalBeta_eq_of_digit_orbit hβ₁ (lazyOrbit β x) (lazyDigit β x) rfl
    (lazyOrbit_nonneg hβ₁ hβ₂ hx₀) (lazyOrbit_le_inv_sub_one hβ₁ hx₁)
    (lazyOrbit_succ_eq_sub_digit β x)

/-- Membership `lazyDigit β x ∈ betaExpansionSet β x` for `1 < β < 2` and
`x ∈ [0, 1 / (β - 1)]`. -/
theorem lazyDigit_mem_betaExpansionSet {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) :
    lazyDigit β x ∈ betaExpansionSet β x :=
  lazyDigit_evalBeta hβ₁ hβ₂ hx₀ hx₁

/-! ### Chapter 2, Section 2.1: Combined $T$/$R$ Expansions -/

/-- Strict ordering `β⁻¹ < (β * (β - 1))⁻¹` of the greedy and lazy thresholds when `1 < β < 2`. -/
theorem inv_lt_inv_mul_sub_one {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    β⁻¹ < (β * (β - 1))⁻¹ := by
  have hprod_pos : 0 < β * (β - 1) := mul_pos (by linarith) (by linarith)
  rw [inv_lt_inv₀ (by linarith) hprod_pos]
  nlinarith

/-- Strict ordering `(β * (β - 1))⁻¹ < 1 / (β - 1)` of the lazy threshold and interval endpoint
when `1 < β`. -/
theorem inv_mul_sub_one_lt_inv_sub_one {β : ℝ} (hβ₁ : 1 < β) :
    (β * (β - 1))⁻¹ < 1 / (β - 1) := by
  have hsub_pos : 0 < β - 1 := by linarith
  have hprod_pos : 0 < β * (β - 1) := mul_pos (by linarith) hsub_pos
  rw [one_div, inv_lt_inv₀ hprod_pos hsub_pos]
  nlinarith

/-- On `[0, β⁻¹)`, `greedyMap β` and `lazyMap β` coincide and both equal `β * y`. -/
theorem greedyMap_eq_lazyMap_of_lt_inv {β y : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hy : y < β⁻¹) :
    greedyMap β y = β * y ∧ lazyMap β y = β * y := by
  have hy_le : y ≤ (β * (β - 1))⁻¹ := le_of_lt (lt_trans hy (inv_lt_inv_mul_sub_one hβ₁ hβ₂))
  dsimp [greedyMap, lazyMap]
  split_ifs <;> first | exact ⟨rfl, rfl⟩ | linarith

/-- On `((β * (β - 1))⁻¹, 1 / (β - 1)]`, `greedyMap β` and `lazyMap β` coincide and both equal
`β * y - 1`. -/
theorem greedyMap_eq_lazyMap_of_inv_mul_sub_one_lt {β y : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hy : (β * (β - 1))⁻¹ < y) :
    greedyMap β y = β * y - 1 ∧ lazyMap β y = β * y - 1 := by
  have hy_ge : β⁻¹ ≤ y := le_of_lt (lt_trans (inv_lt_inv_mul_sub_one hβ₁ hβ₂) hy)
  dsimp [greedyMap, lazyMap]
  split_ifs <;> first | exact ⟨rfl, rfl⟩ | linarith

/-- On the switchable middle interval `[β⁻¹, (β * (β - 1))⁻¹]`, `greedyMap β` and `lazyMap β`
take the distinct values `β * y - 1` and `β * y`, and both remain inside `[0, 1 / (β - 1)]`. -/
theorem switchable_mem_Icc_on_middle {β y : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hy₁ : β⁻¹ ≤ y) (hy₂ : y ≤ (β * (β - 1))⁻¹) :
    greedyMap β y = β * y - 1 ∧ lazyMap β y = β * y ∧
      β * y - 1 ∈ Set.Icc (0 : ℝ) (1 / (β - 1)) ∧
      β * y ∈ Set.Icc (0 : ℝ) (1 / (β - 1)) := by
  have hg : greedyMap β y = β * y - 1 := by
    dsimp [greedyMap]
    split_ifs; rfl
  have hl : lazyMap β y = β * y := by
    dsimp [lazyMap]
    split_ifs; rfl
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.mpr (by linarith)) hy₁
  have hy_top : y ≤ 1 / (β - 1) :=
    le_trans hy₂ (le_of_lt (inv_mul_sub_one_lt_inv_sub_one hβ₁))
  have hg_nonneg : 0 ≤ β * y - 1 := hg ▸ greedyMap_nonneg hβ₁ hy0
  have hg_top : β * y - 1 ≤ 1 / (β - 1) := hg ▸ greedyMap_le_inv_sub_one hβ₁ hβ₂ hy_top
  have hl_nonneg : 0 ≤ β * y := hl ▸ lazyMap_nonneg hβ₁ hβ₂ hy0
  have hl_top : β * y ≤ 1 / (β - 1) := hl ▸ lazyMap_le_inv_sub_one hβ₁ hy_top
  exact ⟨hg, hl, ⟨hg_nonneg, hg_top⟩, ⟨hl_nonneg, hl_top⟩⟩

/-- Choosing digit `1` (`β * y - 1`) in the middle interval moves strictly left (`β * y - 1 < y`),
whereas choosing digit `0` (`β * y`) moves strictly right (`y < β * y`). -/
theorem middle_choice_direction {β y : ℝ} (hβ₁ : 1 < β) (hy₁ : β⁻¹ ≤ y)
    (hy_top : y < 1 / (β - 1)) :
    β * y - 1 < y ∧ y < β * y := by
  have hsub_pos : 0 < β - 1 := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hy₁
  constructor
  · have hmul : (β - 1) * y < (β - 1) * (1 / (β - 1)) :=
      mul_lt_mul_of_pos_left hy_top hsub_pos
    have hid : (β - 1) * (1 / (β - 1)) = 1 := by field_simp
    linarith
  · nlinarith

/-- One step of the combined greedy/lazy dynamics: applies `greedyMap β` when `useGreedy = true`
and `lazyMap β` when `useGreedy = false`. -/
noncomputable def mixedStep (β : ℝ) (useGreedy : Bool) (y : ℝ) : ℝ :=
  if useGreedy then greedyMap β y else lazyMap β y

/-- Digit generated at one step of `mixedStep`: `1` when subtracting `1` (`β * y - 1`) and `0`
when multiplying (`β * y`). -/
noncomputable def mixedStepDigit (β : ℝ) (useGreedy : Bool) (y : ℝ) : Fin 2 :=
  if useGreedy then (if β⁻¹ ≤ y then 1 else 0)
  else (if y ≤ (β * (β - 1))⁻¹ then 0 else 1)

/-- `mixedStep β u y = β * y - (mixedStepDigit β u y : ℝ)` for every choice `u : Bool`. -/
theorem mixedStep_eq_sub_digit (β : ℝ) (u : Bool) (y : ℝ) :
    mixedStep β u y = β * y - (mixedStepDigit β u y : ℝ) := by
  cases u <;> dsimp [mixedStep, mixedStepDigit, greedyMap, lazyMap] <;> split_ifs <;> norm_num

/-- `mixedStep β u` preserves `[0, 1 / (β - 1)]` when `1 < β < 2`. -/
theorem mixedStep_mem_Icc {β y : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) (u : Bool)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1 / (β - 1)) :
    0 ≤ mixedStep β u y ∧ mixedStep β u y ≤ 1 / (β - 1) := by
  cases u
  · exact ⟨lazyMap_nonneg hβ₁ hβ₂ hy₀, lazyMap_le_inv_sub_one hβ₁ hy₁⟩
  · exact ⟨greedyMap_nonneg hβ₁ hy₀, greedyMap_le_inv_sub_one hβ₁ hβ₂ hy₁⟩

/-- Non-autonomous orbit of `x` under a schedule `u : ℕ → Bool` selecting `greedyMap β` (`true`)
or `lazyMap β` (`false`) at step `n`. -/
noncomputable def mixedOrbit (β x : ℝ) (u : ℕ → Bool) : ℕ → ℝ
  | 0 => x
  | n + 1 => mixedStep β (u n) (mixedOrbit β x u n)

/-- Base case `mixedOrbit β x u 0 = x`. -/
@[simp]
theorem mixedOrbit_zero (β x : ℝ) (u : ℕ → Bool) : mixedOrbit β x u 0 = x :=
  rfl

/-- Recursive step `mixedOrbit β x u (n + 1) = mixedStep β (u n) (mixedOrbit β x u n)`. -/
@[simp]
theorem mixedOrbit_succ (β x : ℝ) (u : ℕ → Bool) (n : ℕ) :
    mixedOrbit β x u (n + 1) = mixedStep β (u n) (mixedOrbit β x u n) :=
  rfl

/-- Binary coefficient sequence generated by `mixedOrbit β x u`. -/
noncomputable def mixedDigit (β x : ℝ) (u : ℕ → Bool) (n : ℕ) : Fin 2 :=
  mixedStepDigit β (u n) (mixedOrbit β x u n)

/-- Invariance `0 ≤ mixedOrbit β x u n ≤ 1 / (β - 1)` for `1 < β < 2` and `x ∈ [0, 1 / (β - 1)]`. -/
theorem mixedOrbit_mem_Icc {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) (u : ℕ → Bool) (n : ℕ) :
    0 ≤ mixedOrbit β x u n ∧ mixedOrbit β x u n ≤ 1 / (β - 1) := by
  induction n with
  | zero => exact ⟨hx₀, hx₁⟩
  | succ n ih => exact mixedStep_mem_Icc hβ₁ hβ₂ (u n) ih.1 ih.2

/-- Constant `true` schedule recovers `greedyOrbit` and `greedyDigit`. -/
theorem mixed_true_eq_greedy (β x : ℝ) (n : ℕ) :
    mixedOrbit β x (fun _ ↦ true) n = greedyOrbit β x n ∧
      mixedDigit β x (fun _ ↦ true) n = greedyDigit β x n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [mixedDigit, mixedStepDigit, mixedOrbit_zero, greedyDigit, greedyOrbit_zero,
      ↓reduceIte]
    rfl
  | succ n ih =>
    have horb : mixedOrbit β x (fun _ ↦ true) (n + 1) = greedyOrbit β x (n + 1) := by
      rw [mixedOrbit_succ, greedyOrbit_succ, ih.1]
      rfl
    refine ⟨horb, ?_⟩
    simp only [mixedDigit, mixedStepDigit, ↓reduceIte, greedyDigit, horb]

/-- Constant `false` schedule recovers `lazyOrbit` and `lazyDigit`. -/
theorem mixed_false_eq_lazy (β x : ℝ) (n : ℕ) :
    mixedOrbit β x (fun _ ↦ false) n = lazyOrbit β x n ∧
      mixedDigit β x (fun _ ↦ false) n = lazyDigit β x n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [mixedDigit, mixedStepDigit, mixedOrbit_zero, lazyDigit, lazyOrbit_zero,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  | succ n ih =>
    have horb : mixedOrbit β x (fun _ ↦ false) (n + 1) = lazyOrbit β x (n + 1) := by
      rw [mixedOrbit_succ, lazyOrbit_succ, ih.1]
      rfl
    refine ⟨horb, ?_⟩
    simp only [mixedDigit, mixedStepDigit, Bool.false_eq_true, ↓reduceIte, lazyDigit, horb]

/-- Convergence of combined greedy/lazy expansions: for every switching schedule `u : ℕ → Bool`,
`1 < β < 2`, and `x ∈ [0, 1 / (β - 1)]`, `evalBeta β (mixedDigit β x u) = x`. -/
theorem mixedDigit_evalBeta {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) (u : ℕ → Bool) :
    evalBeta β (mixedDigit β x u) = x :=
  evalBeta_eq_of_digit_orbit hβ₁ (mixedOrbit β x u) (mixedDigit β x u) rfl
    (fun n ↦ (mixedOrbit_mem_Icc hβ₁ hβ₂ hx₀ hx₁ u n).1)
    (fun n ↦ (mixedOrbit_mem_Icc hβ₁ hβ₂ hx₀ hx₁ u n).2)
    (fun n ↦ mixedStep_eq_sub_digit β (u n) (mixedOrbit β x u n))

/-- Membership `mixedDigit β x u ∈ betaExpansionSet β x` for every switching schedule `u`. -/
theorem mixedDigit_mem_betaExpansionSet {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / (β - 1)) (u : ℕ → Bool) :
    mixedDigit β x u ∈ betaExpansionSet β x :=
  mixedDigit_evalBeta hβ₁ hβ₂ hx₀ hx₁ u

end Papers.arxiv_2412_10378
