module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Young.SelfConjugateHooks

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hook-Length Statistics, Analytic Generating Functions, and Beta Constants

Combinatorial hook-length statistics, formal and analytic generating functions, infinite-product
identities, Beta-type integral constants, and conjecture statement comparing hook-length
multiplicities in self-conjugate partitions and partitions into distinct odd parts.

## Main declarations

- **Hook counts & formal series**: `oddDistinctHookCount` ($b_t^*(n)$, companion to
  `Nat.Partition.selfConjugateHookCount`), `oddDistinctHookCount_le`, `selfConjugateHookCount_le`,
  `oddDistinctHookSeries`.
- **Infinite product $\xi(q) = (-q; q^2)_\infty$**: `xi`, `xi_eq_tprod`, `xi_ne_zero`,
  `xi_ofReal`, `xi_ofReal_im`, `xi_ofReal_re`, `xi_real_pos`, `norm_xi_ofReal_eq`.
- **Analytic generating functions, ratios & averages**: `scHookGenFun` ($A_t^*(q)$),
  `oddDistinctHookGenFun` ($B_t^*(q)$), `scHookRatio` ($K_t(q)$), `oddDistinctHookRatio`
  ($L_t(q)$), `avgSCHookCount`, `avgOddDistinctHookCount`.
- **Summability & analytic identities**: `summable_oddDistincts_card_mul_pow`,
  `hasSum_oddDistincts_card_eq_xi`, `hasSum_selfConjugates_card_eq_xi`,
  `summable_selfConjugateHookCount_mul_pow`, `summable_oddDistinctHookCount_mul_pow`,
  `scHookGenFun_eq_even`, `scHookGenFun_eq_odd`, `scHookRatio_eq_even`, `scHookRatio_eq_odd`.
- **Beta integrals & constants**: `hookBetaIntegral`, `betaStarSum`, `betaStar`, `gammaStar`,
  `integrableOn_hookBetaIntegral`, `hookBetaIntegral_nonneg`, `hookBetaIntegral_pos`,
  `betaStarSum_nonneg`, `betaStar_pos`, `gammaStar_pos`.
- **Conjecture & witnesses**: `HookBiasConjecture`, `oddDistinctHookCount_witnesses`.

## Source correspondence

Source file: `main.tex`:
- Definitions (L176–177, L244, L601, L800–805): `Nat.Partition.selfConjugateHookCount`,
  `oddDistinctHookCount`, `oddDistinctHookSeries`, `xi`, `scHookGenFun`, `oddDistinctHookGenFun`,
  `scHookRatio`, `oddDistinctHookRatio`, `avgSCHookCount`, `avgOddDistinctHookCount`.
- `\label{conj}` (L179–186): `HookBiasConjecture`.
- `\label{aaos}` (L255–262): formal power series form is directly
  `Nat.Partition.selfConjugateHookSeries_eq_even` and
  `Nat.Partition.selfConjugateHookSeries_eq_odd`
  (`PaperLib.Combinatorics.Young.SelfConjugateHooks`);
  analytic unit-disk forms are `scHookGenFun_eq_even`, `scHookGenFun_eq_odd`,
  `scHookRatio_eq_even`, `scHookRatio_eq_odd`.
- `\label{betastarteven}`, $\gamma_t^*$ (L205, L555–563,
  L846–851): `hookBetaIntegral`, `betaStarSum`, `betaStar`, `gammaStar`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2406_18480

/-! ### Odd-Distinct Hook Counts and Formal Generating Series -/

/-- Total multiplicity of `t`-hooks across all partitions of `n` into distinct odd parts:
`b*_t(n) = ∑ p ∈ Nat.Partition.oddDistincts n, p.hookCount t`. -/
def oddDistinctHookCount (t n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.oddDistincts n, p.hookCount t

theorem oddDistinctHookCount_def (t n : ℕ) :
    oddDistinctHookCount t n = ∑ p ∈ Nat.Partition.oddDistincts n, p.hookCount t := rfl
@[simp, grind =] theorem oddDistinctHookCount_zero (n : ℕ) : oddDistinctHookCount 0 n = 0 := by
  simp [oddDistinctHookCount_def]
@[simp, grind =] theorem oddDistinctHookCount_of_zero (t : ℕ) : oddDistinctHookCount t 0 = 0 := by
  simp [oddDistinctHookCount_def]

private theorem hookCount_le_size {n : ℕ} (p : n.Partition) (t : ℕ) : p.hookCount t ≤ n := by
  rw [Nat.Partition.hookCount_def, YoungDiagram.hookCount_def, YoungDiagram.hookCells_def]
  exact (Finset.card_filter_le _ _).trans_eq (YoungDiagram.card_ofPartition p)

/-- The total `t`-hook count over partitions of `n` into distinct odd parts is at most
`n * #(oddDistincts n)`. -/
theorem oddDistinctHookCount_le (t n : ℕ) :
    oddDistinctHookCount t n ≤ n * (Nat.Partition.oddDistincts n).card := by
  rw [oddDistinctHookCount_def, mul_comm]
  exact (Finset.sum_le_sum fun p _ ↦ hookCount_le_size p t).trans (by simp)

/-- The total `t`-hook count over self-conjugate partitions of `n` is at most
`n * #(selfConjugates n)`. -/
theorem selfConjugateHookCount_le (t n : ℕ) :
    Nat.Partition.selfConjugateHookCount t n ≤ n * (Nat.Partition.selfConjugates n).card := by
  rw [Nat.Partition.selfConjugateHookCount_def, mul_comm]
  exact (Finset.sum_le_sum fun p _ ↦ hookCount_le_size p t).trans (by simp)

/-- Formal ordinary generating series `B*_t(X) = ∑_{n ≥ 0} b*_t(n) X^n` in `R⟦X⟧`. -/
noncomputable def oddDistinctHookSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddDistinctHookCount t n : R)

theorem oddDistinctHookSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    oddDistinctHookSeries R t = PowerSeries.mk fun n ↦ (oddDistinctHookCount t n : R) := rfl
@[simp, grind =] theorem coeff_oddDistinctHookSeries (R : Type*) [Semiring R] (t n : ℕ) :
    PowerSeries.coeff n (oddDistinctHookSeries R t) = (oddDistinctHookCount t n : R) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_oddDistinctHookSeries (R : Type*) [Semiring R] (t : ℕ) :
    PowerSeries.constantCoeff (oddDistinctHookSeries R t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oddDistinctHookSeries,
    oddDistinctHookCount_of_zero, Nat.cast_zero]
@[simp] theorem map_oddDistinctHookSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t : ℕ) : PowerSeries.map f (oddDistinctHookSeries R t) = oddDistinctHookSeries S t := by
  ext n; simp [PowerSeries.coeff_map]
@[simp] theorem oddDistinctHookSeries_zero (R : Type*) [Semiring R] :
    oddDistinctHookSeries R 0 = 0 := by ext n; simp

/-! ### The Infinite Product Factor `xi(q) = (-q; q^2)_∞` -/

/-- The infinite $q$-Pochhammer factor $\xi(q) = (-q; q^2)_\infty$ on `ℂ`. -/
noncomputable def xi (q : ℂ) : ℂ := TauCeti.qPochhammerInf (-q) (q ^ 2)

theorem xi_def (q : ℂ) : xi q = TauCeti.qPochhammerInf (-q) (q ^ 2) := rfl
@[simp, grind =] theorem xi_zero : xi 0 = 1 := by simp [xi_def]

private theorem norm_pow_lt_one_of {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem qPochhammerInf_neg_sq_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = ∏' k : ℕ, (1 + q ^ (2 * k + 1)) := by
  have hm_tail : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * (n + 1) + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul (norm_pow_lt_one_of hq two_ne_zero) (-q)).congr fun n ↦ by
      rw [← pow_mul, pow_succ]; ring
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 + q ^ (2 * k + 1)) hm_tail]
  exact congrArg₂ (· * ·) (by ring) (tprod_congr fun n ↦ by rw [← pow_mul, pow_succ]; ring)

/-- For `‖q‖ < 1`, $\xi(q) = \prod_{k = 0}^\infty (1 + q^{2k + 1})$. -/
theorem xi_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) : xi q = ∏' k : ℕ, (1 + q ^ (2 * k + 1)) :=
  qPochhammerInf_neg_sq_eq_tprod hq

/-- For `‖q‖ < 1`, $\xi(q) \neq 0$. -/
theorem xi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : xi q ≠ 0 :=
  xi_def q ▸ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_pow_lt_one_of hq two_ne_zero) (by rwa [norm_neg])

private theorem ofReal_tprod (f : ℕ → ℝ) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) := by
  by_cases hf : Multipliable f
  · exact ((hf.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq).symm
  · have hfc : ¬ Multipliable fun n : ℕ ↦ (f n : ℂ) := fun ⟨L, hL⟩ ↦ by
      have hre : Filter.Tendsto (fun s : Finset ℕ ↦ (∏ n ∈ s, (f n : ℂ)).re)
          Filter.atTop (nhds L.re) := (Complex.continuous_re.tendsto L).comp hL
      have hprod : (fun s : Finset ℕ ↦ (∏ n ∈ s, (f n : ℂ)).re) = fun s ↦ ∏ n ∈ s, f n :=
        funext fun s ↦ by rw [← Complex.ofReal_prod, Complex.ofReal_re]
      rw [hprod] at hre; exact hf ⟨L.re, hre⟩
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable hfc,
      Complex.ofReal_one]

/-- On the real axis, `xi (r : ℂ)` is the coercion of `(-r; r^2)_∞` in `ℝ`. -/
theorem xi_ofReal (r : ℝ) :
    xi (r : ℂ) = ((TauCeti.qPochhammerInf (-r) (r ^ 2) : ℝ) : ℂ) := by
  rw [xi_def, TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def]
  push_cast; rw [ofReal_tprod]; exact congrArg _ (tprod_congr fun n ↦ by push_cast; rfl)

/-- For real `r`, `xi (r : ℂ)` has vanishing imaginary part. -/
theorem xi_ofReal_im (r : ℝ) : (xi (r : ℂ)).im = 0 := by rw [xi_ofReal, Complex.ofReal_im]

/-- For real `r`, `(xi (r : ℂ)).re` equals `(-r; r^2)_∞` in `ℝ`. -/
theorem xi_ofReal_re (r : ℝ) : (xi (r : ℂ)).re = TauCeti.qPochhammerInf (-r) (r ^ 2) := by
  rw [xi_ofReal, Complex.ofReal_re]

/-- For `0 ≤ r < 1`, `(xi (r : ℂ)).re` is strictly positive (in fact at least `1`). -/
theorem xi_real_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) : 0 < (xi (r : ℂ)).re := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
  rw [xi_ofReal_re, qPochhammerInf_neg_sq_eq_tprod hr]
  have hge : 1 ≤ ∏' k : ℕ, (1 + r ^ (2 * k + 1)) :=
    ge_of_tendsto (TauCeti.multipliable_one_add_pow_odd hr).hasProd <|
      Filter.Eventually.of_forall fun s ↦
        Finset.one_le_prod₀ fun k _ ↦ by linarith [pow_nonneg hr₀ (2 * k + 1)]
  linarith

/-- For `0 ≤ r < 1`, `‖xi (r : ℂ)‖ = (xi (r : ℂ)).re`. -/
theorem norm_xi_ofReal_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ‖xi (r : ℂ)‖ = (xi (r : ℂ)).re := by
  rw [xi_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  exact abs_of_pos (xi_ofReal_re r ▸ xi_real_pos hr₀ hr₁)

/-! ### Analytic Generating Functions, Ratios, and Averages -/

/-- Analytic generating function $A_t^*(q) = \sum_{n \ge 0} a_t^*(n) q^n$. -/
noncomputable def scHookGenFun (t : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (Nat.Partition.selfConjugateHookCount t n : ℂ) * q ^ n

theorem scHookGenFun_def (t : ℕ) (q : ℂ) :
    scHookGenFun t q = ∑' n : ℕ, (Nat.Partition.selfConjugateHookCount t n : ℂ) * q ^ n := rfl
@[simp, grind =] theorem scHookGenFun_zero (q : ℂ) : scHookGenFun 0 q = 0 := by
  simp [scHookGenFun_def]
@[simp, grind =] theorem scHookGenFun_at_zero (t : ℕ) : scHookGenFun t 0 = 0 := by
  rw [scHookGenFun_def,
    show (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℂ) * (0 : ℂ) ^ n) = fun _ ↦ 0
      from funext fun n ↦ by cases n <;> simp, tsum_zero]

/-- Analytic generating function $B_t^*(q) = \sum_{n \ge 0} b_t^*(n) q^n$. -/
noncomputable def oddDistinctHookGenFun (t : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (oddDistinctHookCount t n : ℂ) * q ^ n

theorem oddDistinctHookGenFun_def (t : ℕ) (q : ℂ) :
    oddDistinctHookGenFun t q = ∑' n : ℕ, (oddDistinctHookCount t n : ℂ) * q ^ n := rfl
@[simp, grind =] theorem oddDistinctHookGenFun_zero (q : ℂ) : oddDistinctHookGenFun 0 q = 0 := by
  simp [oddDistinctHookGenFun_def]
@[simp, grind =] theorem oddDistinctHookGenFun_at_zero (t : ℕ) : oddDistinctHookGenFun t 0 = 0 := by
  rw [oddDistinctHookGenFun_def,
    show (fun n : ℕ ↦ (oddDistinctHookCount t n : ℂ) * (0 : ℂ) ^ n) = fun _ ↦ 0
      from funext fun n ↦ by cases n <;> simp, tsum_zero]

/-- Normalized generating-function ratio $K_t(q) = A_t^*(q) / \xi(q)$. -/
noncomputable def scHookRatio (t : ℕ) (q : ℂ) : ℂ := scHookGenFun t q / xi q

theorem scHookRatio_def (t : ℕ) (q : ℂ) : scHookRatio t q = scHookGenFun t q / xi q := rfl
@[simp, grind =] theorem scHookRatio_zero (q : ℂ) : scHookRatio 0 q = 0 := by simp [scHookRatio_def]
@[simp, grind =] theorem scHookRatio_at_zero (t : ℕ) : scHookRatio t 0 = 0 := by
  simp [scHookRatio_def]

/-- Normalized generating-function ratio $L_t(q) = B_t^*(q) / \xi(q)$. -/
noncomputable def oddDistinctHookRatio (t : ℕ) (q : ℂ) : ℂ := oddDistinctHookGenFun t q / xi q

theorem oddDistinctHookRatio_def (t : ℕ) (q : ℂ) :
    oddDistinctHookRatio t q = oddDistinctHookGenFun t q / xi q := rfl
@[simp, grind =] theorem oddDistinctHookRatio_zero (q : ℂ) : oddDistinctHookRatio 0 q = 0 := by
  simp [oddDistinctHookRatio_def]
@[simp, grind =] theorem oddDistinctHookRatio_at_zero (t : ℕ) : oddDistinctHookRatio t 0 = 0 := by
  simp [oddDistinctHookRatio_def]

/-- Average number of `t`-hooks across self-conjugate partitions of `n`. -/
noncomputable def avgSCHookCount (t n : ℕ) : ℝ :=
  (Nat.Partition.selfConjugateHookCount t n : ℝ) / ((Nat.Partition.selfConjugates n).card : ℝ)

theorem avgSCHookCount_def (t n : ℕ) :
    avgSCHookCount t n =
      (Nat.Partition.selfConjugateHookCount t n : ℝ) /
        ((Nat.Partition.selfConjugates n).card : ℝ) := rfl
@[simp, grind =] theorem avgSCHookCount_zero (n : ℕ) : avgSCHookCount 0 n = 0 := by
  simp [avgSCHookCount_def]
@[simp, grind =] theorem avgSCHookCount_of_zero (t : ℕ) : avgSCHookCount t 0 = 0 := by
  simp [avgSCHookCount_def]

/-- Average number of `t`-hooks across partitions of `n` into distinct odd parts. -/
noncomputable def avgOddDistinctHookCount (t n : ℕ) : ℝ :=
  (oddDistinctHookCount t n : ℝ) / ((Nat.Partition.oddDistincts n).card : ℝ)

theorem avgOddDistinctHookCount_def (t n : ℕ) :
    avgOddDistinctHookCount t n =
      (oddDistinctHookCount t n : ℝ) / ((Nat.Partition.oddDistincts n).card : ℝ) := rfl
@[simp, grind =] theorem avgOddDistinctHookCount_zero (n : ℕ) : avgOddDistinctHookCount 0 n = 0 :=
  by simp [avgOddDistinctHookCount_def]
@[simp, grind =] theorem avgOddDistinctHookCount_of_zero (t : ℕ) :
    avgOddDistinctHookCount t 0 = 0 := by simp [avgOddDistinctHookCount_def]

/-! ### Summability and Analytic Identities on the Unit Disk -/

private def oddWeight (S : Finset ℕ) : ℕ := ∑ k ∈ S, (2 * k + 1)

private def oddCutoffCount (N n : ℕ) : ℕ :=
  ((Finset.range N).powerset.filter fun S ↦ oddWeight S = n).card

private def oddFinsetToSC {n : ℕ} (S : Finset ℕ) (hS : oddWeight S = n) :
    {p : n.Partition // p ∈ Nat.Partition.selfConjugates n} :=
  ⟨(YoungDiagram.ofFrobeniusDiag S).toPartition
      (by rw [YoungDiagram.card_ofFrobeniusDiag]; exact hS), by
    rw [Nat.Partition.mem_selfConjugates, ← Nat.Partition.ofPartition_transpose_eq_iff,
      YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.transpose_ofFrobeniusDiag S⟩

private def oddFinsetEquivOddDistincts (n N : ℕ) (hN : n ≤ 2 * N) :
    {S : Finset ℕ // S ∈ (Finset.range N).powerset.filter fun S ↦ oddWeight S = n} ≃
      {p : n.Partition // p ∈ Nat.Partition.oddDistincts n} :=
  Equiv.trans
    { toFun := fun S ↦ oddFinsetToSC S.1 (Finset.mem_filter.mp S.2).2
      invFun := fun p ↦
        have hsc := Nat.Partition.ofPartition_transpose_eq_iff.mpr
          (Nat.Partition.mem_selfConjugates.mp p.2)
        have hwt : oddWeight (YoungDiagram.ofPartition p.1).frobArmsFinset = n := by
          rw [oddWeight, ← YoungDiagram.card_eq_sum_frobArmsFinset_of_transpose_eq hsc,
            YoungDiagram.card_ofPartition]
        ⟨(YoungDiagram.ofPartition p.1).frobArmsFinset,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun k hk ↦ by
            have hle := Finset.single_le_sum (f := fun x ↦ 2 * x + 1) (fun _ _ ↦ Nat.zero_le _) hk
            exact Finset.mem_range.mpr (by rw [oddWeight] at hwt; omega), hwt⟩⟩
      left_inv := fun S ↦ Subtype.ext <| by
        simp [oddFinsetToSC, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.frobArmsFinset_ofFrobeniusDiag]
      right_inv := fun p ↦ Subtype.ext <| YoungDiagram.ofPartition_injective <| by
        have hsc := Nat.Partition.ofPartition_transpose_eq_iff.mpr
          (Nat.Partition.mem_selfConjugates.mp p.2)
        simpa [oddFinsetToSC, YoungDiagram.ofPartition_toPartition] using
          YoungDiagram.ofFrobeniusDiag_frobArmsFinset_of_transpose_eq hsc }
    (Nat.Partition.selfConjugatesEquivOddDistincts n)

private theorem oddCutoffCount_le (N n : ℕ) :
    oddCutoffCount N n ≤ (Nat.Partition.oddDistincts n).card := by
  rw [oddCutoffCount, ← Nat.Partition.card_selfConjugates_eq_card_oddDistincts,
    ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun S : {S : Finset ℕ // S ∈ (Finset.range N).powerset.filter fun S ↦ oddWeight S = n} ↦
      oddFinsetToSC S.1 (Finset.mem_filter.mp S.2).2) fun S₁ S₂ h ↦ Subtype.ext ?_
  simpa [oddFinsetToSC, YoungDiagram.ofPartition_toPartition,
    YoungDiagram.frobArmsFinset_ofFrobeniusDiag] using
    congrArg (fun p : {p : n.Partition // p ∈ Nat.Partition.selfConjugates n} ↦
      (YoungDiagram.ofPartition p.1).frobArmsFinset) h

private theorem oddCutoffCount_eq {N n : ℕ} (hN : n ≤ 2 * N) :
    oddCutoffCount N n = (Nat.Partition.oddDistincts n).card := by
  rw [oddCutoffCount, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oddFinsetEquivOddDistincts n N hN)

private theorem prod_range_one_add_odd_pow {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1)) =
      ∑ n ∈ Finset.range (oddWeight (Finset.range N) + 1), (oddCutoffCount N n : R) * q ^ n := by
  rw [Finset.prod_one_add]
  have hpow : ∀ S ∈ (Finset.range N).powerset, ∏ k ∈ S, q ^ (2 * k + 1) = q ^ oddWeight S :=
    fun S _ ↦ by rw [oddWeight, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hpow]
  have hmaps : ∀ S ∈ (Finset.range N).powerset,
      oddWeight S ∈ Finset.range (oddWeight (Finset.range N) + 1) := fun S hS ↦
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconst : ∀ S ∈ (Finset.range N).powerset.filter (fun S ↦ oddWeight S = n),
      q ^ oddWeight S = q ^ n := fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, oddCutoffCount]

private theorem le_oddWeight_range (N : ℕ) : N ≤ oddWeight (Finset.range N) :=
  (by simp : N = ∑ _k ∈ Finset.range N, 1).trans_le (Finset.sum_le_sum fun k _ ↦ by omega)

private theorem summable_oddDistincts_card_mul_pow_real {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℝ) * r ^ n := by
  refine summable_of_sum_range_le (c := Real.exp (r / (1 - r ^ 2))) (fun _ ↦ by positivity)
    fun N ↦ ?_
  have hN_le : N ≤ oddWeight (Finset.range N) + 1 := (le_oddWeight_range N).trans (Nat.le_succ _)
  calc ∑ n ∈ Finset.range N, ((Nat.Partition.oddDistincts n).card : ℝ) * r ^ n
      = ∑ n ∈ Finset.range N, (oddCutoffCount N n : ℝ) * r ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [oddCutoffCount_eq (N := N) (n := n) (by have := Finset.mem_range.mp hn; omega)]
    _ ≤ ∑ n ∈ Finset.range (oddWeight (Finset.range N) + 1), (oddCutoffCount N n : ℝ) * r ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun _ _ _ ↦ by positivity
    _ = ∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1)) := (prod_range_one_add_odd_pow r N).symm
    _ ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (2 * k + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
          linarith [Real.add_one_le_exp (r ^ (2 * k + 1))]
    _ = Real.exp (∑ k ∈ Finset.range N, r ^ (2 * k + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (r / (1 - r ^ 2)) := by
        apply Real.exp_le_exp.mpr
        rw [show ∑ k ∈ Finset.range N, r ^ (2 * k + 1) = r * ∑ k ∈ Finset.range N, (r ^ 2) ^ k by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ, pow_mul, mul_comm], div_eq_mul_inv]
        have hr2 : r ^ 2 < 1 := by nlinarith
        exact mul_le_mul_of_nonneg_left
          (((summable_geometric_of_lt_one (sq_nonneg r) hr2).sum_le_tsum _
            (fun k _ ↦ pow_nonneg (sq_nonneg r) k)).trans_eq
            (tsum_geometric_of_lt_one (sq_nonneg r) hr2)) hr₀

/-- For `‖q‖ < 1`, the generating series `∑ n, #(oddDistincts n) * q ^ n` is summable. -/
theorem summable_oddDistincts_card_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℂ) * q ^ n :=
  Summable.of_norm <| by
    simpa only [norm_mul, norm_pow, Complex.norm_natCast] using
      summable_oddDistincts_card_mul_pow_real (norm_nonneg q) hq

/-- For `‖q‖ < 1`, the generating series of partitions into distinct odd parts sums to
`xi q = (-q; q^2)_∞`. -/
theorem hasSum_oddDistincts_card_eq_xi {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℂ) * q ^ n) (xi q) := by
  set a : ℕ → ℂ := fun n ↦ ((Nat.Partition.oddDistincts n).card : ℂ) * q ^ n
  have ha_norm : Summable fun n : ℕ ↦ ‖a n‖ := by
    simpa only [a, norm_mul, norm_pow, Complex.norm_natCast] using
      summable_oddDistincts_card_mul_pow_real (norm_nonneg q) hq
  have ha_sum : Summable a := Summable.of_norm ha_norm
  have hprod : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1)))
      Filter.atTop (nhds (xi q)) :=
    xi_eq_tprod hq ▸ (TauCeti.multipliable_one_add_pow_odd hq).hasProd.tendsto_prod_nat
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦ (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) - ∑ n ∈ Finset.range N, a n)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' n : ℕ, ‖a n‖)).sub ha_norm.hasSum.tendsto_sum_nat)
    have hN_le : N ≤ oddWeight (Finset.range N) + 1 := (le_oddWeight_range N).trans (Nat.le_succ _)
    rw [prod_range_one_add_odd_pow, ← Finset.sum_range_add_sum_Ico _ hN_le,
      Finset.sum_congr rfl fun n hn ↦ by
        change (oddCutoffCount N n : ℂ) * q ^ n = ((Nat.Partition.oddDistincts n).card : ℂ) * q ^ n
        rw [oddCutoffCount_eq (N := N) (n := n) (by have := Finset.mem_range.mp hn; omega)],
      add_sub_cancel_left]
    calc ‖∑ n ∈ Finset.Ico N (oddWeight (Finset.range N) + 1),
            (oddCutoffCount N n : ℂ) * q ^ n‖
        ≤ ∑ n ∈ Finset.Ico N (oddWeight (Finset.range N) + 1),
            ‖(oddCutoffCount N n : ℂ) * q ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico N (oddWeight (Finset.range N) + 1), ‖a n‖ :=
          Finset.sum_le_sum fun n _ ↦ by
            simp only [a, norm_mul, norm_pow, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (oddCutoffCount_le N n))
              (pow_nonneg (norm_nonneg q) n)
      _ ≤ (∑' n : ℕ, ‖a n‖) - ∑ n ∈ Finset.range N, ‖a n‖ := by
          rw [le_sub_iff_add_le', Finset.sum_range_add_sum_Ico _ hN_le]
          exact ha_norm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  exact (sub_eq_zero.mp (tendsto_nhds_unique (hprod.sub ha_sum.hasSum.tendsto_sum_nat)
    hdiff)).symm ▸ ha_sum.hasSum

/-- For `‖q‖ < 1`, the generating series of self-conjugate partitions sums to
`xi q = (-q; q^2)_∞`. -/
theorem hasSum_selfConjugates_card_eq_xi {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Nat.Partition.selfConjugates n).card : ℂ) * q ^ n) (xi q) := by
  simpa only [Nat.Partition.card_selfConjugates_eq_card_oddDistincts] using
    hasSum_oddDistincts_card_eq_xi hq

private theorem summable_mul_pow_of_le_mul_card {c : ℕ → ℕ}
    (hc : ∀ n : ℕ, c n ≤ n * (Nat.Partition.oddDistincts n).card) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (c n : ℂ) * q ^ n := by
  by_cases hq0 : q = 0
  · subst hq0
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hn)]
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    set r : ℝ := (‖q‖ + 1) / 2
    have hqr : ‖q‖ < r := by dsimp [r]; linarith
    set δ : ℝ := (r - ‖q‖) / ‖q‖
    have hδ : 0 < δ := _root_.div_pos (sub_pos.mpr hqr) hqpos
    refine Summable.of_norm_bounded ((summable_oddDistincts_card_mul_pow_real
      (hqpos.le.trans hqr.le) (by dsimp [r]; linarith)).mul_left δ⁻¹) fun n ↦ ?_
    have hpow : (n : ℝ) * ‖q‖ ^ n ≤ δ⁻¹ * r ^ n := by
      have h1 : 1 + (n : ℝ) * δ ≤ (r / ‖q‖) ^ n := by
        rw [show r / ‖q‖ = 1 + δ by dsimp [δ]; field_simp [hqpos.ne']; ring]
        exact one_add_mul_le_pow (by linarith) n
      have hmul := mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) * δ ≤ (r / ‖q‖) ^ n)
        (pow_nonneg hqpos.le n)
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hqpos.ne')] at hmul
      calc (n : ℝ) * ‖q‖ ^ n = δ⁻¹ * ((n : ℝ) * δ * ‖q‖ ^ n) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * r ^ n := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc (c n : ℝ) * ‖q‖ ^ n
        ≤ ((n * (Nat.Partition.oddDistincts n).card : ℕ) : ℝ) * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc n)) (pow_nonneg hqpos.le n)
      _ = ((Nat.Partition.oddDistincts n).card : ℝ) * ((n : ℝ) * ‖q‖ ^ n) := by push_cast; ring
      _ ≤ δ⁻¹ * (((Nat.Partition.oddDistincts n).card : ℝ) * r ^ n) := by
          linarith [mul_le_mul_of_nonneg_left hpow
            (Nat.cast_nonneg (Nat.Partition.oddDistincts n).card)]

/-- For `‖q‖ < 1`, the generating series `∑ n, a*_t(n) * q ^ n` is summable. -/
theorem summable_selfConjugateHookCount_mul_pow (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℂ) * q ^ n :=
  summable_mul_pow_of_le_mul_card
    (fun n ↦ Nat.Partition.card_selfConjugates_eq_card_oddDistincts n ▸
      selfConjugateHookCount_le t n) hq

/-- For `‖q‖ < 1`, the generating series `∑ n, b*_t(n) * q ^ n` is summable. -/
theorem summable_oddDistinctHookCount_mul_pow (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (oddDistinctHookCount t n : ℂ) * q ^ n :=
  summable_mul_pow_of_le_mul_card (fun n ↦ oddDistinctHookCount_le t n) hq

private theorem hasSum_coeff_X_pow_mul {f : ℂ⟦X⟧} {q S : ℂ}
    (hf : HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * q ^ n) S) (k : ℕ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((PowerSeries.X : ℂ⟦X⟧) ^ k * f) * q ^ n)
      (q ^ k * S) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k,
      PowerSeries.coeff i ((PowerSeries.X : ℂ⟦X⟧) ^ k * f) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)),
        zero_mul]
  rw [hzero, sub_zero]
  refine (hf.mul_left (q ^ k)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel, pow_add]
  ring

private theorem one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    1 - q ^ k ≠ 0 := fun h ↦ by
  have hlt := norm_pow_lt_one_of hq hk
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    1 + q ^ k ≠ 0 := fun h ↦ by
  have hlt := norm_pow_lt_one_of hq hk
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem hasSum_coeff_scHookSeries (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (Nat.Partition.selfConjugateHookSeries ℂ t) * q ^ n)
      (scHookGenFun t q) := by
  simpa only [Nat.Partition.coeff_selfConjugateHookSeries, scHookGenFun_def] using
    (summable_selfConjugateHookCount_mul_pow t hq).hasSum

private theorem hasSum_coeff_oddDistinctsSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (Nat.Partition.oddDistinctsSeries ℂ) * q ^ n)
      (xi q) := by
  simpa only [Nat.Partition.coeff_oddDistinctsSeries] using hasSum_oddDistincts_card_eq_xi hq

/-- Analytic Amdeberhan--Andrews--Ono--Singh formula for even hook lengths on the open unit disk:
for `1 ≤ t`, `Even t`, and `‖q‖ < 1`,
`A*_t(q) = (t * q^(2t) / (1 - q^(2t))) * (-q; q^2)_∞`. -/
theorem scHookGenFun_eq_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) {q : ℂ} (hq : ‖q‖ < 1) :
    scHookGenFun t q = ((t : ℂ) * q ^ (2 * t) / (1 - q ^ (2 * t))) * xi q := by
  let A := Nat.Partition.selfConjugateHookSeries ℂ t
  let D := Nat.Partition.oddDistinctsSeries ℂ
  have hA := hasSum_coeff_scHookSeries t hq
  have hL : HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((1 - (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t)) * A) *
      q ^ n) (scHookGenFun t q - q ^ (2 * t) * scHookGenFun t q) :=
    (hA.sub (hasSum_coeff_X_pow_mul hA (2 * t))).congr_fun fun n ↦ by
      rw [sub_mul, one_mul, map_sub]; ring
  have hR : HasSum (fun n : ℕ ↦ PowerSeries.coeff n
      (((t : ℂ) • (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t)) * D) * q ^ n)
      ((t : ℂ) * (q ^ (2 * t) * xi q)) :=
    ((hasSum_coeff_X_pow_mul (hasSum_coeff_oddDistinctsSeries hq) (2 * t)).mul_left
      (t : ℂ)).congr_fun fun n ↦ by
        rw [Algebra.smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [Nat.Partition.one_sub_X_pow_two_mul_selfConjugateHookSeries_even ℂ ht heven] at hL
  have heq := hL.unique hR
  rw [div_mul_eq_mul_div, eq_div_iff (one_sub_pow_ne_zero (k := 2 * t) hq (by omega))]
  linear_combination heq

/-- Analytic Amdeberhan--Andrews--Ono--Singh formula for odd hook lengths on the open unit disk:
for `Odd t` and `‖q‖ < 1`,
`A*_t(q) = (q^t * (1 + (t - 1) * q^t + t * q^(2t)) / ((1 - q^(2t)) * (1 + q^t))) * (-q; q^2)_∞`. -/
theorem scHookGenFun_eq_odd {t : ℕ} (hodd : Odd t) {q : ℂ} (hq : ‖q‖ < 1) :
    scHookGenFun t q =
      (q ^ t * (1 + ((t - 1 : ℕ) : ℂ) * q ^ t + (t : ℂ) * q ^ (2 * t)) /
        ((1 - q ^ (2 * t)) * (1 + q ^ t))) * xi q := by
  have ht : 1 ≤ t := hodd.pos
  let A := Nat.Partition.selfConjugateHookSeries ℂ t
  let D := Nat.Partition.oddDistinctsSeries ℂ
  have hA := hasSum_coeff_scHookSeries t hq
  have hX := hasSum_coeff_oddDistinctsSeries hq
  have hq2 : q ^ (2 * t) = q ^ t * q ^ t := by rw [← pow_add]; congr 1; omega
  have hq3 : q ^ (3 * t) = q ^ t * q ^ (2 * t) := by rw [← pow_add]; congr 1; omega
  have hX2 : (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t) = PowerSeries.X ^ t * PowerSeries.X ^ t := by
    rw [← pow_add]; congr 1; omega
  have hX3 : (PowerSeries.X : ℂ⟦X⟧) ^ (3 * t) = PowerSeries.X ^ t * PowerSeries.X ^ (2 * t) := by
    rw [← pow_add]; congr 1; omega
  have hL : HasSum (fun n : ℕ ↦ PowerSeries.coeff n
      ((1 - (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : ℂ⟦X⟧) ^ t) * A) * q ^ n)
      (scHookGenFun t q + q ^ t * scHookGenFun t q - q ^ (2 * t) * scHookGenFun t q -
        q ^ (3 * t) * scHookGenFun t q) :=
    (((hA.add (hasSum_coeff_X_pow_mul hA t)).sub (hasSum_coeff_X_pow_mul hA (2 * t))).sub
      (hasSum_coeff_X_pow_mul hA (3 * t))).congr_fun fun n ↦ by
        rw [show (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : ℂ⟦X⟧) ^ t) * A =
            A + PowerSeries.X ^ t * A - PowerSeries.X ^ (2 * t) * A - PowerSeries.X ^ (3 * t) * A
            by rw [hX3]; ring, map_sub, map_sub, map_add]; ring
  have hR : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (((PowerSeries.X : ℂ⟦X⟧) ^ t *
        (1 + ((t - 1 : ℕ) : ℂ) • (PowerSeries.X : ℂ⟦X⟧) ^ t +
          (t : ℂ) • (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t))) * D) * q ^ n)
      (q ^ t * xi q + ((t - 1 : ℕ) : ℂ) * (q ^ (2 * t) * xi q) +
        (t : ℂ) * (q ^ (3 * t) * xi q)) :=
    (((hasSum_coeff_X_pow_mul hX t).add
      ((hasSum_coeff_X_pow_mul hX (2 * t)).mul_left ((t - 1 : ℕ) : ℂ))).add
      ((hasSum_coeff_X_pow_mul hX (3 * t)).mul_left (t : ℂ))).congr_fun fun n ↦ by
        rw [show ((PowerSeries.X : ℂ⟦X⟧) ^ t * (1 + ((t - 1 : ℕ) : ℂ) • (PowerSeries.X : ℂ⟦X⟧) ^ t +
            (t : ℂ) • (PowerSeries.X : ℂ⟦X⟧) ^ (2 * t))) * D =
            PowerSeries.X ^ t * D + ((t - 1 : ℕ) : ℂ) • (PowerSeries.X ^ (2 * t) * D) +
              (t : ℂ) • (PowerSeries.X ^ (3 * t) * D) by
                simp only [Algebra.smul_def, hX3, hX2]; ring,
          map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
          smul_eq_mul]; ring
  rw [Nat.Partition.one_sub_X_pow_mul_selfConjugateHookSeries_odd ℂ hodd] at hL
  have heq := hL.unique hR
  have hden := mul_ne_zero (one_sub_pow_ne_zero (k := 2 * t) hq (by omega))
    (one_add_pow_ne_zero (k := t) hq (by omega))
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  rw [hq3] at heq
  rw [hq2] at heq ⊢
  linear_combination heq

/-- Rational formula for $K_t(q) = A_t^*(q) / \xi(q)$ when `1 ≤ t`, `Even t`, and `‖q‖ < 1`. -/
theorem scHookRatio_eq_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) {q : ℂ} (hq : ‖q‖ < 1) :
    scHookRatio t q = (t : ℂ) * q ^ (2 * t) / (1 - q ^ (2 * t)) := by
  rw [scHookRatio_def, scHookGenFun_eq_even ht heven hq, mul_div_cancel_right₀ _ (xi_ne_zero hq)]

/-- Rational formula for $K_t(q) = A_t^*(q) / \xi(q)$ when `Odd t` and `‖q‖ < 1`. -/
theorem scHookRatio_eq_odd {t : ℕ} (hodd : Odd t) {q : ℂ} (hq : ‖q‖ < 1) :
    scHookRatio t q =
      q ^ t * (1 + ((t - 1 : ℕ) : ℂ) * q ^ t + (t : ℂ) * q ^ (2 * t)) /
        ((1 - q ^ (2 * t)) * (1 + q ^ t)) := by
  rw [scHookRatio_def, scHookGenFun_eq_odd hodd hq, mul_div_cancel_right₀ _ (xi_ne_zero hq)]

/-! ### Beta Integrals and the Asymptotic Constants $\beta_t^*$ and $\gamma_t^*$ -/

/-- The Beta-type improper integral
$I(a, c) = \int_0^\infty \frac{\mathrm{e}^{-a x}}{(1 + \mathrm{e}^{-2 x})^c}\, \mathrm{d}x$. -/
noncomputable def hookBetaIntegral (a c : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c

theorem hookBetaIntegral_def (a c : ℕ) :
    hookBetaIntegral a c =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c := rfl

/-- Parameterized sum $S_{r, s}(t)$ assembling the Beta-integral formula for $\beta_t^*$. -/
noncomputable def betaStarSum (r : ℕ) (s : ℤ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat,
    (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
      hookBetaIntegral (2 * (2 * k + r)) (((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat

theorem betaStarSum_def (r : ℕ) (s : ℤ) (t : ℕ) :
    betaStarSum r s t =
      ∑ k ∈ Finset.range (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat,
        (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
          hookBetaIntegral (2 * (2 * k + r)) (((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat := rfl

/-- Leading asymptotic constant $\beta_t^*$ for $b_t^*(n)$, defined as
$S_{2, 0}(t) + S_{1, 0}(t)$ for even $t$ and $S_{1, 1}(t) + S_{2, -1}(t)$ for odd $t$. -/
noncomputable def betaStar (t : ℕ) : ℝ :=
  if Even t then betaStarSum 2 0 t + betaStarSum 1 0 t
  else betaStarSum 1 1 t + betaStarSum 2 (-1) t

theorem betaStar_def (t : ℕ) :
    betaStar t = if Even t then betaStarSum 2 0 t + betaStarSum 1 0 t
      else betaStarSum 1 1 t + betaStarSum 2 (-1) t := rfl

/-- Evaluation of `betaStar t` for even `t`. -/
theorem betaStar_even {t : ℕ} (ht : Even t) :
    betaStar t = betaStarSum 2 0 t + betaStarSum 1 0 t := by rw [betaStar_def, ite_eq_left ht]

/-- Evaluation of `betaStar t` for odd `t`. -/
theorem betaStar_odd {t : ℕ} (ht : Odd t) :
    betaStar t = betaStarSum 1 1 t + betaStarSum 2 (-1) t := by
  rw [betaStar_def, ite_eq_right (Nat.not_even_iff_odd.mpr ht)]

/-- Asymptotic hook-length bias ratio $\gamma_t^* = 1 / (2 \beta_t^*)$. -/
noncomputable def gammaStar (t : ℕ) : ℝ := 1 / (2 * betaStar t)

theorem gammaStar_def (t : ℕ) : gammaStar t = 1 / (2 * betaStar t) := rfl

/-- For `0 < a` and any `c : ℕ`, the integrand of `hookBetaIntegral a c` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_hookBetaIntegral {a : ℕ} (ha : 0 < a) (c : ℕ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c) (Set.Ioi (0 : ℝ)) := by
  have hdom := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Nat.cast_pos.mpr ha)) 0
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      ((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow c)
      fun _ ↦ pow_ne_zero c (by positivity)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact _root_.div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith [Real.exp_pos (-2 * x)]))

/-- `hookBetaIntegral a c` is nonnegative for all `a, c : ℕ`. -/
theorem hookBetaIntegral_nonneg (a c : ℕ) : 0 ≤ hookBetaIntegral a c :=
  MeasureTheory.integral_nonneg fun _ ↦ by positivity

/-- For `0 < a` and any `c : ℕ`, `hookBetaIntegral a c` is strictly positive. -/
theorem hookBetaIntegral_pos {a : ℕ} (ha : 0 < a) (c : ℕ) : 0 < hookBetaIntegral a c := by
  rw [hookBetaIntegral_def,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (integrableOn_hookBetaIntegral ha c)]
  have hsupp : Function.support
      (fun x : ℝ ↦ Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c) = Set.univ := by
    ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact ne_of_gt (by positivity)
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Each parameterized Beta-integral sum `betaStarSum r s t` is nonnegative. -/
theorem betaStarSum_nonneg (r : ℕ) (s : ℤ) (t : ℕ) : 0 ≤ betaStarSum r s t :=
  betaStarSum_def r s t ▸
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hookBetaIntegral_nonneg _ _)

private theorem betaStarSum_one_pos {s : ℤ} {t : ℕ} (h : 0 ≤ (t : ℤ) - 2 + s) :
    0 < betaStarSum 1 s t := by
  have h0 : 0 ∈ Finset.range (((t : ℤ) - 2 * (1 : ℕ) + s) / 6 + 1).toNat := by
    rw [Finset.mem_range]; omega
  rw [betaStarSum_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hookBetaIntegral_nonneg _ _)) h0)
  simp only [mul_zero, zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  exact hookBetaIntegral_pos (by omega) _

/-- For every `1 ≤ t`, `betaStar t` is strictly positive. -/
theorem betaStar_pos {t : ℕ} (ht : 1 ≤ t) : 0 < betaStar t := by
  rcases Nat.even_or_odd t with heven | hodd
  · rw [betaStar_even heven]
    have ht2 : 2 ≤ t := by rcases heven with ⟨m, rfl⟩; omega
    linarith [betaStarSum_nonneg 2 0 t, betaStarSum_one_pos (s := 0) (t := t) (by omega)]
  · rw [betaStar_odd hodd]
    linarith [betaStarSum_nonneg 2 (-1) t, betaStarSum_one_pos (s := 1) (t := t) (by omega)]

/-- For every `1 ≤ t`, `gammaStar t = 1 / (2 * betaStar t)` is strictly positive. -/
theorem gammaStar_pos {t : ℕ} (ht : 1 ≤ t) : 0 < gammaStar t := by
  rw [gammaStar_def]; exact one_div_pos.mpr (mul_pos two_pos (betaStar_pos ht))

/-! ### Hook-Length Bias Conjecture -/

/-- The Ballantine--Burson--Craig--Folsom--Wen and Craig--Dawsey--Han conjecture asserting that for
every `t ≥ 2`, self-conjugate partitions eventually contain at least as many `t`-hooks as partitions
into distinct odd parts, and the ratio `a*_t(n) / b*_t(n)` converges to a constant strictly greater
than `1`. -/
def HookBiasConjecture : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    (∃ N : ℕ, ∀ n : ℕ, N < n →
      oddDistinctHookCount t n ≤ Nat.Partition.selfConjugateHookCount t n) ∧
    (∃ γ : ℝ, 1 < γ ∧ Filter.Tendsto
      (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℝ) / (oddDistinctHookCount t n : ℝ))
      Filter.atTop (nhds γ))

theorem hookBiasConjecture_def :
    HookBiasConjecture ↔
      ∀ t : ℕ, 2 ≤ t →
        (∃ N : ℕ, ∀ n : ℕ, N < n →
          oddDistinctHookCount t n ≤ Nat.Partition.selfConjugateHookCount t n) ∧
        (∃ γ : ℝ, 1 < γ ∧ Filter.Tendsto (fun n : ℕ ↦
          (Nat.Partition.selfConjugateHookCount t n : ℝ) / (oddDistinctHookCount t n : ℝ))
          Filter.atTop (nhds γ)) := Iff.rfl

/-! ### Concrete Non-Vacuity Witnesses -/

private theorem oddDistinctHookCount_eq_of_singleton {n : ℕ} {S₀ : Finset ℕ}
    (hS : ((Finset.range n).powerset.filter fun S ↦ oddWeight S = n) = {S₀}) :
    ∃ p : n.Partition, p.parts = S₀.val.map (2 * · + 1) ∧
      ∀ t : ℕ, oddDistinctHookCount t n = p.hookCount t := by
  let x₀ : {S // S ∈ (Finset.range n).powerset.filter fun S ↦ oddWeight S = n} :=
    ⟨S₀, hS.symm ▸ Finset.mem_singleton_self S₀⟩
  refine ⟨(oddFinsetEquivOddDistincts n n (by omega) x₀).1, ?_, fun t ↦ ?_⟩
  · simp only [oddFinsetEquivOddDistincts, Equiv.trans_apply, Equiv.coe_fn_mk,
      Nat.Partition.selfConjugatesEquivOddDistincts_apply_parts, oddFinsetToSC,
      YoungDiagram.ofPartition_toPartition, YoungDiagram.frobArmsFinset_ofFrobeniusDiag, x₀]
  · rw [oddDistinctHookCount_def,
      ← Finset.sum_attach (Nat.Partition.oddDistincts n) (fun p ↦ p.hookCount t),
      ← Finset.sum_equiv (s := ((Finset.range n).powerset.filter fun S ↦ oddWeight S = n).attach)
        (oddFinsetEquivOddDistincts n n (by omega)) (by simp) fun _ _ ↦ rfl]
    exact Finset.sum_eq_single x₀ (fun y _ hne ↦ absurd (Subtype.ext <|
      Finset.mem_singleton.mp (hS ▸ y.2)) hne) fun hnot ↦ absurd (Finset.mem_attach _ x₀) hnot

/-- Concrete evaluations and non-vacuity witnesses for `oddDistinctHookCount`, `betaStar`, and
`gammaStar`, including the small-`n` bias reversal between `n = 3` (`b*_2(3) = 1 > 0 = a*_2(3)`)
and `n = 4` (`a*_2(4) = 2 > 1 = b*_2(4)`). -/
theorem oddDistinctHookCount_witnesses :
    (oddDistinctHookCount 1 1 = 1 ∧ oddDistinctHookCount 2 1 = 0 ∧ oddDistinctHookCount 3 1 = 0) ∧
    (oddDistinctHookCount 1 2 = 0 ∧ oddDistinctHookCount 2 2 = 0) ∧
    (oddDistinctHookCount 1 3 = 1 ∧ oddDistinctHookCount 2 3 = 1 ∧ oddDistinctHookCount 3 3 = 1) ∧
    (oddDistinctHookCount 1 4 = 2 ∧ oddDistinctHookCount 2 4 = 1 ∧ oddDistinctHookCount 3 4 = 0) ∧
    (Nat.Partition.selfConjugateHookCount 2 3 < oddDistinctHookCount 2 3 ∧
      oddDistinctHookCount 2 4 < Nat.Partition.selfConjugateHookCount 2 4) ∧
    (betaStar 1 = hookBetaIntegral 2 1 ∧ betaStar 2 = hookBetaIntegral 2 1 ∧
      betaStar 3 = hookBetaIntegral 2 2) ∧
    (0 < betaStar 2 ∧ 0 < gammaStar 2 ∧ 0 < betaStar 3 ∧ 0 < gammaStar 3) := by
  obtain ⟨p₁, hp₁, h₁⟩ := oddDistinctHookCount_eq_of_singleton (n := 1) (S₀ := {0}) (by decide)
  obtain ⟨p₃, hp₃, h₃⟩ := oddDistinctHookCount_eq_of_singleton (n := 3) (S₀ := {1}) (by decide)
  obtain ⟨p₄, hp₄, h₄⟩ := oddDistinctHookCount_eq_of_singleton (n := 4) (S₀ := {0, 1}) (by decide)
  have h2_empty : Nat.Partition.oddDistincts 2 = ∅ := by
    rw [← Finset.card_eq_zero, ← oddCutoffCount_eq (N := 2) (by omega), oddCutoffCount]; decide
  have h23 : oddDistinctHookCount 2 3 = 1 := by
    rw [h₃, Nat.Partition.hookCount_two_eq_card_filter p₃ le_rfl, hp₃]; decide
  have h24 : oddDistinctHookCount 2 4 = 1 := by
    rw [h₄, Nat.Partition.hookCount_two_eq_card_filter p₄ le_rfl, hp₄]; decide
  have hbeta : betaStar 1 = hookBetaIntegral 2 1 ∧ betaStar 2 = hookBetaIntegral 2 1 ∧
      betaStar 3 = hookBetaIntegral 2 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [betaStar_odd (by decide : Odd 1), betaStarSum_def, betaStarSum_def]; norm_num
    · rw [betaStar_even (by decide : Even 2), betaStarSum_def, betaStarSum_def]; norm_num
    · rw [betaStar_odd (by decide : Odd 3), betaStarSum_def, betaStarSum_def]; norm_num
  have hsc := Nat.Partition.selfConjugate_witnesses
  exact ⟨⟨by rw [h₁, Nat.Partition.hookCount_one_eq_card_filter p₁ le_rfl, hp₁]; decide,
      by rw [h₁, Nat.Partition.hookCount_two_eq_card_filter p₁ le_rfl, hp₁]; decide,
      by rw [h₁, Nat.Partition.hookCount_three_eq_card_filter p₁ le_rfl, hp₁]; decide⟩,
    ⟨by simp [oddDistinctHookCount_def, h2_empty], by simp [oddDistinctHookCount_def, h2_empty]⟩,
    ⟨by rw [h₃, Nat.Partition.hookCount_one_eq_card_filter p₃ le_rfl, hp₃]; decide, h23,
      by rw [h₃, Nat.Partition.hookCount_three_eq_card_filter p₃ le_rfl, hp₃]; decide⟩,
    ⟨by rw [h₄, Nat.Partition.hookCount_one_eq_card_filter p₄ le_rfl, hp₄]; decide, h24,
      by rw [h₄, Nat.Partition.hookCount_three_eq_card_filter p₄ le_rfl, hp₄]; decide⟩,
    ⟨by omega, by omega⟩, hbeta,
    ⟨betaStar_pos (by omega), gammaStar_pos (by omega),
      betaStar_pos (by omega), gammaStar_pos (by omega)⟩⟩

end Papers.arxiv_2406_18480

end
