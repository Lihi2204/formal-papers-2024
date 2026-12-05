module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Landau's converse to
   H\" older's inequality", arXiv:2404.00843, https://arxiv.org/abs/2404.00843. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval

import PaperLib.Analysis.SequenceSpace.HolderConverse
import PaperLib.Analysis.SpecificLimits.AbelDini
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Abel–Dini Theorem, Landau's Converse to Hölder's Inequality, and Hellinger–Töplitz

This module formalizes the Abel–Dini convergence-divergence theorem, Landau's converse to
the infinite Hölder inequality (with the explicit normalized Abel–Dini counterexample sequence
for positive divergent sequences), and the Hellinger–Töplitz converse to the Cauchy–Schwarz
inequality from Melvyn B. Nathanson's *Landau's converse to Hölder's inequality*
(`arXiv:2404.00843`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00843.abel_dini_diverges`,
  `Papers.arxiv_2404_00843.abel_dini_converges`,
  `Papers.arxiv_2404_00843.abel_dini`,
  `Papers.arxiv_2404_00843.abel_dini_iff`,
  `Papers.arxiv_2404_00843.abel_dini_of_nonneg`,
  `Papers.arxiv_2404_00843.abel_dini_iff_of_nonneg`:
  The Abel–Dini convergence and divergence theorems on `ℕ+` for divergent positive (and
  nonnegative) series.
* `Papers.arxiv_2404_00843.landau_holder_converse`,
  `Papers.arxiv_2404_00843.landau_holder_converse_of_summable`,
  `Papers.arxiv_2404_00843.landau_holder_converse_positive_witness`:
  Landau's converse to Hölder's inequality for `ℓ^p` over any `RCLike` scalar field and
  Nathanson's explicit unit-norm Abel–Dini witness for divergent positive sequences.
* `Papers.arxiv_2404_00843.hellinger_toeplitz`,
  `Papers.arxiv_2404_00843.hellinger_toeplitz_two`:
  The Hellinger–Töplitz theorem as the `p = q = 2` specialization of Landau's converse.
* `Papers.arxiv_2404_00843.landau_nonvacuity_witness`:
  Concrete witness verifying joint satisfiability of the Abel–Dini dichotomy on the harmonic
  series `1 / n`, the positive side of Hellinger–Töplitz and Landau's converse on `1 / n ∈ ℓ^2`,
  and the contrapositive unit-norm Abel–Dini witness on the constant sequence `1 ∉ ℓ^2`.

## Source correspondence

* Section 2 and Appendix A of `arXiv:2404.00843`:
  - Hellinger–Töplitz theorem: `hellinger_toeplitz`, `hellinger_toeplitz_two`.
  - Abel–Dini theorem: `abel_dini_diverges`, `abel_dini_converges`, `abel_dini`, `abel_dini_iff`,
    `abel_dini_of_nonneg`, `abel_dini_iff_of_nonneg`.
  - Landau's theorem: `landau_holder_converse`, `landau_holder_converse_of_summable`,
    `landau_holder_converse_positive_witness`.
-/

public section

namespace Papers.arxiv_2404_00843

open scoped ENNReal

/-! ### Abel–Dini Convergence and Divergence Theorem -/

/-- **Abel–Dini divergence theorem**: for a divergent series `∑' n : ℕ+, x n` of positive real
numbers with partial sums `s n = ∑ i ∈ Finset.Iic n, x i`, the series
`∑' n : ℕ+, x n / s n ^ α` diverges whenever `α ≤ 1`. -/
theorem abel_dini_diverges {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 < x n) (hdiv : ¬ Summable x)
    {α : ℝ} (hα : α ≤ 1) :
    ¬ Summable fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α :=
  Real.not_summable_div_sum_pnat_rpow_of_le_one (fun n ↦ (hx n).le) hdiv hα

/-- **Abel–Dini convergence theorem**: for a divergent series `∑' n : ℕ+, x n` of positive real
numbers with partial sums `s n = ∑ i ∈ Finset.Iic n, x i`, the series
`∑' n : ℕ+, x n / s n ^ α` converges whenever `1 < α`. -/
theorem abel_dini_converges {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 < x n) (hdiv : ¬ Summable x)
    {α : ℝ} (hα : 1 < α) :
    Summable fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α :=
  Real.summable_div_sum_pnat_rpow_of_one_lt (fun n ↦ (hx n).le) hdiv hα

/-- **Abel–Dini convergence-divergence dichotomy**: for a divergent series `∑' n : ℕ+, x n` of
positive real numbers, `∑' n : ℕ+, x n / (∑ i ∈ Finset.Iic n, x i) ^ α` diverges for `α ≤ 1`
and converges for `1 < α`. -/
theorem abel_dini {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 < x n) (hdiv : ¬ Summable x) {α : ℝ} :
    (α ≤ 1 → ¬ Summable fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) ∧
      (1 < α → Summable fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) :=
  ⟨fun hα ↦ abel_dini_diverges hx hdiv hα, fun hα ↦ abel_dini_converges hx hdiv hα⟩

/-- Equivalence form of the **Abel–Dini theorem** for divergent positive series on `ℕ+`. -/
theorem abel_dini_iff {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 < x n) (hdiv : ¬ Summable x) {α : ℝ} :
    Summable (fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) ↔ 1 < α :=
  Real.summable_div_sum_pnat_rpow_iff (fun n ↦ (hx n).le) hdiv

/-- Nonnegative generalization of the **Abel–Dini dichotomy** on `ℕ+`. -/
theorem abel_dini_of_nonneg {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) (hdiv : ¬ Summable x)
    {α : ℝ} :
    (α ≤ 1 → ¬ Summable fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) ∧
      (1 < α → Summable fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) :=
  ⟨fun hα ↦ Real.not_summable_div_sum_pnat_rpow_of_le_one hx hdiv hα,
    fun hα ↦ Real.summable_div_sum_pnat_rpow_of_one_lt hx hdiv hα⟩

/-- Equivalence form of the **Abel–Dini theorem** for divergent nonnegative series on `ℕ+`. -/
theorem abel_dini_iff_of_nonneg {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) (hdiv : ¬ Summable x)
    {α : ℝ} :
    Summable (fun n : ℕ+ ↦ x n / (∑ i ∈ Finset.Iic n, x i) ^ α) ↔ 1 < α :=
  Real.summable_div_sum_pnat_rpow_iff hx hdiv

/-! ### Landau's Converse to Hölder's Inequality -/

/-- **Landau's converse to Hölder's inequality**: if `p` and `q` are Hölder conjugate exponents
and `x : ℕ+ → 𝕜` satisfies `x * y ∈ ℓ^1` for every `y ∈ ℓ^q(ℕ+, 𝕜)`, then `x ∈ ℓ^p(ℕ+, 𝕜)`. -/
theorem landau_holder_converse {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : ℕ+ → 𝕜)
    (hx : ∀ y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q), Memℓp (fun i ↦ x i * y i) 1) :
    Memℓp x (ENNReal.ofReal p) := by
  refine SequenceSpace.memℓp_of_forall_summable_norm_mul hpq fun y ↦ ?_
  have hy := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mp (hx y)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using hy

/-- Unconditional-sum variant of **Landau's converse to Hölder's inequality**: if
`∑' i, x i * y i` converges unconditionally for every `y ∈ ℓ^q(ℕ+, 𝕜)`, then
`x ∈ ℓ^p(ℕ+, 𝕜)`. -/
theorem landau_holder_converse_of_summable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (x : ℕ+ → 𝕜)
    (hx : ∀ y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q), Summable fun i ↦ x i * y i) :
    Memℓp x (ENNReal.ofReal p) :=
  SequenceSpace.memℓp_of_forall_summable_mul hpq hx

/-- **Explicit Abel–Dini witness for Landau's theorem**: given a positive sequence
`x : ℕ+ → ℝ` with `x ∉ ℓ^p`, there exist `lam > 0` and a positive unit-norm sequence
`y ∈ ℓ^q` defined by `1 / lam ^ q = ∑' i, x i ^ p / s i ^ q` and
`y i = lam * (x i ^ p) ^ (1 / q) / s i` (with `s i = ∑ j ∈ Finset.Iic i, x j ^ p`) such that
`∑' i, x i * y i` diverges and `x * y ∉ ℓ^1`. -/
theorem landau_holder_converse_positive_witness {p q : ℝ} (hpq : p.HolderConjugate q)
    {x : ℕ+ → ℝ} (hx : ∀ i : ℕ+, 0 < x i) (hnot : ¬ Memℓp x (ENNReal.ofReal p)) :
    ∃ (lam : ℝ) (y : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q)),
      0 < lam ∧
      (1 / lam ^ q = ∑' i : ℕ+, x i ^ p / (∑ j ∈ Finset.Iic i, x j ^ p) ^ q) ∧
      (∀ i : ℕ+, y i = lam * (x i ^ p) ^ (1 / q) / ∑ j ∈ Finset.Iic i, x j ^ p) ∧
      (∀ i : ℕ+, 0 < y i) ∧
      ‖y‖ = 1 ∧
      ¬ Summable (fun i : ℕ+ ↦ x i * y i) ∧
      ¬ Memℓp (fun i : ℕ+ ↦ x i * y i) 1 := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpq.nonneg
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hpq.pos
  have hq_pos : 0 < (ENNReal.ofReal q).toReal := by rw [hq_toReal]; exact hpq.symm.pos
  let a : ℕ+ → ℝ := fun i ↦ x i ^ p
  have ha_pos : ∀ i : ℕ+, 0 < a i := fun i ↦ Real.rpow_pos_of_pos (hx i) p
  have ha_nsum : ¬ Summable a := by
    intro hsum
    apply hnot
    rw [memℓp_gen_iff hp_pos, hp_toReal]
    have heq : (fun i : ℕ+ ↦ ‖x i‖ ^ p) = a :=
      funext fun i ↦ by rw [Real.norm_of_nonneg (hx i).le]
    rwa [heq]
  let s : ℕ+ → ℝ := fun i ↦ ∑ j ∈ Finset.Iic i, a j
  have hs_pos : ∀ i : ℕ+, 0 < s i := fun i ↦
    Finset.sum_pos (fun j _ ↦ ha_pos j) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  have hq_conv : Summable fun i : ℕ+ ↦ a i / s i ^ q :=
    abel_dini_converges ha_pos ha_nsum hpq.symm.lt
  let S : ℝ := ∑' i : ℕ+, a i / s i ^ q
  have hterm_pos : ∀ i : ℕ+, 0 < a i / s i ^ q := fun i ↦
    div_pos (ha_pos i) (Real.rpow_pos_of_pos (hs_pos i) q)
  have hS_pos : 0 < S := by
    have h1 := hq_conv.sum_le_tsum {1} fun i _ ↦ (hterm_pos i).le
    simp only [Finset.sum_singleton] at h1
    exact (hterm_pos 1).trans_le h1
  let lam : ℝ := (1 / S) ^ (1 / q)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (one_div_pos.mpr hS_pos) (1 / q)
  have hlam_rpow : lam ^ q = 1 / S := by
    dsimp only [lam]
    rw [← Real.rpow_mul (one_div_pos.mpr hS_pos).le, one_div_mul_cancel hpq.symm.ne_zero,
      Real.rpow_one]
  have hlam_inv_eq : 1 / lam ^ q = S := by rw [hlam_rpow, one_div_one_div]
  let yFun : ℕ+ → ℝ := fun i ↦ lam * (a i) ^ (1 / q) / s i
  have hyFun_pos : ∀ i : ℕ+, 0 < yFun i := fun i ↦
    div_pos (mul_pos hlam_pos (Real.rpow_pos_of_pos (ha_pos i) (1 / q))) (hs_pos i)
  have hyFun_rpow (i : ℕ+) : (yFun i) ^ q = lam ^ q * (a i / s i ^ q) := by
    dsimp only [yFun]
    rw [mul_div_assoc, Real.mul_rpow hlam_pos.le
        (div_nonneg (Real.rpow_nonneg (ha_pos i).le _) (hs_pos i).le),
      Real.div_rpow (Real.rpow_nonneg (ha_pos i).le _) (hs_pos i).le,
      ← Real.rpow_mul (ha_pos i).le, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  have hy_rpow_sum : Summable fun i : ℕ+ ↦ ‖yFun i‖ ^ q := by
    have heq : (fun i : ℕ+ ↦ ‖yFun i‖ ^ q) = fun i : ℕ+ ↦ lam ^ q * (a i / s i ^ q) := by
      ext i
      rw [Real.norm_of_nonneg (hyFun_pos i).le, hyFun_rpow i]
    rw [heq]
    exact hq_conv.mul_left (lam ^ q)
  have hy_mem : Memℓp yFun (ENNReal.ofReal q) := by
    rw [memℓp_gen_iff hq_pos, hq_toReal]
    exact hy_rpow_sum
  let y : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) := ⟨yFun, hy_mem⟩
  have hy_norm : ‖y‖ = 1 := by
    rw [lp.norm_eq_tsum_rpow hq_pos, hq_toReal]
    have hsum : ∑' i : ℕ+, ‖y i‖ ^ q = 1 := by
      have heq : (fun i : ℕ+ ↦ ‖y i‖ ^ q) = fun i : ℕ+ ↦ lam ^ q * (a i / s i ^ q) := by
        ext i
        change ‖yFun i‖ ^ q = _
        rw [Real.norm_of_nonneg (hyFun_pos i).le, hyFun_rpow i]
      rw [heq, tsum_mul_left, hlam_rpow, one_div_mul_cancel hS_pos.ne']
    rw [hsum, Real.one_rpow]
  have hxy_eq (i : ℕ+) : x i * y i = lam * (a i / s i) := by
    change x i * (lam * (a i) ^ (1 / q) / s i) = lam * (a i / s i)
    have hpow : x i * (a i) ^ (1 / q) = a i := by
      dsimp only [a]
      rw [← Real.rpow_mul (hx i).le, mul_one_div, hpq.div_conj_eq_sub_one,
        ← Real.rpow_one_add' (hx i).le (by linarith [hpq.lt]), add_sub_cancel]
    calc
      x i * (lam * (a i) ^ (1 / q) / s i) = lam * ((x i * (a i) ^ (1 / q)) / s i) := by ring
      _ = lam * (a i / s i) := by rw [hpow]
  have hdiv1 : ¬ Summable fun i : ℕ+ ↦ a i / s i := by
    simpa only [Real.rpow_one] using abel_dini_diverges ha_pos ha_nsum le_rfl
  have hxy_nsum : ¬ Summable fun i : ℕ+ ↦ x i * y i := by
    intro hsum
    apply hdiv1
    have hmul : Summable fun i : ℕ+ ↦ lam⁻¹ * (x i * y i) := hsum.mul_left lam⁻¹
    refine hmul.congr fun i ↦ ?_
    rw [hxy_eq i, inv_mul_cancel_left₀ hlam_pos.ne']
  have hxy_nmem : ¬ Memℓp (fun i : ℕ+ ↦ x i * y i) 1 := by
    intro hmem
    have hnorm_sum : Summable fun i : ℕ+ ↦ ‖x i * y i‖ := by
      have h := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mp hmem
      simpa only [ENNReal.toReal_one, Real.rpow_one] using h
    apply hxy_nsum
    refine hnorm_sum.congr fun i ↦ ?_
    exact Real.norm_of_nonneg (mul_pos (hx i) (hyFun_pos i)).le
  exact ⟨lam, y, hlam_pos, hlam_inv_eq, fun _ ↦ rfl, hyFun_pos, hy_norm, hxy_nsum, hxy_nmem⟩

/-! ### Hellinger–Töplitz Theorem -/

/-- **Hellinger–Töplitz theorem**: if `x : ℕ+ → 𝕜` satisfies `x * y ∈ ℓ^1` for every
`y ∈ ℓ^2(ℕ+, 𝕜)`, then `x ∈ ℓ^2(ℕ+, 𝕜)`. -/
theorem hellinger_toeplitz {𝕜 : Type*} [RCLike 𝕜] (x : ℕ+ → 𝕜)
    (hx : ∀ y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal 2), Memℓp (fun i ↦ x i * y i) 1) :
    Memℓp x (ENNReal.ofReal 2) :=
  landau_holder_converse Real.HolderConjugate.two_two x hx

/-- Direct `ENNReal`-exponent `2` formulation of the **Hellinger–Töplitz theorem**. -/
theorem hellinger_toeplitz_two {𝕜 : Type*} [RCLike 𝕜] (x : ℕ+ → 𝕜)
    (hx : ∀ y : lp (fun _ : ℕ+ ↦ 𝕜) 2, Memℓp (fun i ↦ x i * y i) 1) :
    Memℓp x 2 := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [← h2]
  exact hellinger_toeplitz x fun y ↦ hx ⟨y, h2 ▸ lp.memℓp y⟩

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witness verifying joint satisfiability of:
* the Abel–Dini dichotomy on the divergent harmonic series `x₁ n = 1 / n` (diverges at `α = 1`
  and converges at `α = 2`),
* the positive side of Hellinger–Töplitz and Landau's converse on `x₁ n = 1 / n ∈ ℓ^2`, and
* the contrapositive Abel–Dini witness on `x₂ n = 1 ∉ ℓ^2`, producing an explicit positive
  unit-norm `y ∈ ℓ^2` with `∑' i, x₂ i * y i` divergent and `x₂ * y ∉ ℓ^1`. -/
theorem landau_nonvacuity_witness :
    let x₁ : ℕ+ → ℝ := fun n ↦ 1 / (n : ℝ)
    let x₂ : ℕ+ → ℝ := fun _ ↦ 1
    (∀ n : ℕ+, 0 < x₁ n) ∧
      ¬ Summable x₁ ∧
      ¬ Summable (fun n : ℕ+ ↦ x₁ n / (∑ i ∈ Finset.Iic n, x₁ i) ^ (1 : ℝ)) ∧
      Summable (fun n : ℕ+ ↦ x₁ n / (∑ i ∈ Finset.Iic n, x₁ i) ^ (2 : ℝ)) ∧
      (∀ y : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2), Memℓp (fun i ↦ x₁ i * y i) 1) ∧
      Memℓp x₁ (ENNReal.ofReal 2) ∧
      (∀ y : lp (fun _ : ℕ+ ↦ ℝ) 2, Memℓp (fun i ↦ x₁ i * y i) 1) ∧
      Memℓp x₁ 2 ∧
      (∀ n : ℕ+, 0 < x₂ n) ∧
      ¬ Memℓp x₂ (ENNReal.ofReal 2) ∧
      ∃ (lam : ℝ) (y : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2)),
        0 < lam ∧
        (1 / lam ^ (2 : ℝ) =
          ∑' i : ℕ+, x₂ i ^ (2 : ℝ) / (∑ j ∈ Finset.Iic i, x₂ j ^ (2 : ℝ)) ^ (2 : ℝ)) ∧
        (∀ i : ℕ+, y i =
          lam * (x₂ i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) / ∑ j ∈ Finset.Iic i, x₂ j ^ (2 : ℝ)) ∧
        (∀ i : ℕ+, 0 < y i) ∧
        ‖y‖ = 1 ∧
        ¬ Summable (fun i : ℕ+ ↦ x₂ i * y i) ∧
        ¬ Memℓp (fun i : ℕ+ ↦ x₂ i * y i) 1 := by
  intro x₁ x₂
  have hx₁_pos : ∀ n : ℕ+, 0 < x₁ n := fun n ↦ div_pos zero_lt_one (Nat.cast_pos.mpr n.pos)
  have hx₁_div : ¬ Summable x₁ := by
    intro hs
    have hnat_succ : Summable fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) := by
      simpa only [x₁, Function.comp_def, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe] using
        (Equiv.pnatEquivNat.symm.summable_iff.mpr hs)
    have hnat : Summable fun m : ℕ ↦ 1 / (m : ℝ) :=
      (_root_.summable_nat_add_iff 1).mp (by
        simpa only [Nat.cast_add, Nat.cast_one] using hnat_succ)
    exact Real.not_summable_one_div_natCast hnat
  have h1_div : ¬ Summable (fun n : ℕ+ ↦ x₁ n / (∑ i ∈ Finset.Iic n, x₁ i) ^ (1 : ℝ)) :=
    (abel_dini hx₁_pos hx₁_div).1 le_rfl
  have h2_conv : Summable (fun n : ℕ+ ↦ x₁ n / (∑ i ∈ Finset.Iic n, x₁ i) ^ (2 : ℝ)) :=
    (abel_dini hx₁_pos hx₁_div).2 (by norm_num)
  have h2_eq : ENNReal.ofReal 2 = 2 := by norm_num
  have hx₁_sq_sum : Summable fun n : ℕ+ ↦ ‖x₁ n‖ ^ (2 : ℝ) := by
    have hnat : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hpnat : Summable fun n : ℕ+ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      hnat.comp_injective PNat.coe_injective
    refine hpnat.congr fun n ↦ ?_
    dsimp only [x₁]
    rw [Real.norm_of_nonneg (by positivity), one_div, Real.inv_rpow (Nat.cast_nonneg _)]
  have hx₁_mem_ofReal : Memℓp x₁ (ENNReal.ofReal 2) := by
    have hpos : 0 < (ENNReal.ofReal 2).toReal := by
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [memℓp_gen_iff hpos, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    exact hx₁_sq_sum
  have hx₁_prod_ofReal :
      ∀ y : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 2), Memℓp (fun i ↦ x₁ i * y i) 1 := by
    intro y
    have h22 : (ENNReal.ofReal 2).toReal.HolderConjugate (ENNReal.ofReal 2).toReal := by
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using
        Real.HolderConjugate.two_two
    have hsum : Summable fun i : ℕ+ ↦ ‖x₁ i‖ * ‖y i‖ := lp.summable_mul h22 ⟨x₁, hx₁_mem_ofReal⟩ y
    have hnorm : Summable fun i : ℕ+ ↦ ‖x₁ i * y i‖ := by simpa only [norm_mul] using hsum
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hnorm
  have hx₁_prod_two : ∀ y : lp (fun _ : ℕ+ ↦ ℝ) 2, Memℓp (fun i ↦ x₁ i * y i) 1 :=
    fun y ↦ hx₁_prod_ofReal ⟨y, h2_eq.symm ▸ lp.memℓp y⟩
  have hx₁_mem_two : Memℓp x₁ 2 := hellinger_toeplitz_two x₁ hx₁_prod_two
  have hx₁_mem_ht : Memℓp x₁ (ENNReal.ofReal 2) := hellinger_toeplitz x₁ hx₁_prod_ofReal
  have hx₂_pos : ∀ n : ℕ+, 0 < x₂ n := fun _ ↦ zero_lt_one
  have hx₂_nmem : ¬ Memℓp x₂ (ENNReal.ofReal 2) := by
    intro hmem
    have hpos : 0 < (ENNReal.ofReal 2).toReal := by
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [memℓp_gen_iff hpos, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hmem
    have hconst_pnat : Summable fun _ : ℕ+ ↦ (1 : ℝ) := by
      simpa only [x₂, norm_one, Real.one_rpow] using hmem
    have hconst_nat : Summable fun _ : ℕ ↦ (1 : ℝ) :=
      Equiv.pnatEquivNat.symm.summable_iff.mpr hconst_pnat
    have ht : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
      hconst_nat.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  obtain ⟨lam, y, hlam, hlam_eq, hy_eq, hy_pos, hy_norm, hxy_nsum, hxy_nmem⟩ :=
    landau_holder_converse_positive_witness Real.HolderConjugate.two_two hx₂_pos hx₂_nmem
  exact ⟨hx₁_pos, hx₁_div, h1_div, h2_conv, hx₁_prod_ofReal, hx₁_mem_ht,
    hx₁_prod_two, hx₁_mem_two, hx₂_pos, hx₂_nmem,
    ⟨lam, y, hlam, hlam_eq, hy_eq, hy_pos, hy_norm, hxy_nsum, hxy_nmem⟩⟩

end Papers.arxiv_2404_00843
