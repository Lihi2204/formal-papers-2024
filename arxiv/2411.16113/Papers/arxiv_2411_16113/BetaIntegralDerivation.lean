module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_16113.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_16113.MainTheorem
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# Analytic Evaluation and Beta-Integral Derivation of the Univariate Generating Function

This module formalizes the analytic evaluation of `\eqref{e-2var}` over $\mathbb{R}$ and the
second derivation of `\eqref{e-0}` (`L305-L309`) from Ira M. Gessel, "Counting up-up-or-down-down
permutations" (`arXiv:2411.16113`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. Establish factorial upper bounds `p n k ≤ (2 * n)!` (`p_le_factorial`) and
   `uuddCount m ≤ m !` (`uuddCount_le_factorial`).
2. Specialize the formal bivariate generating function identity `pEGF_mul_denom` along
   $(X_0, X_1) \mapsto (x T, y T)$ in `PowerSeries ℝ` and evaluate at $1$ via
   `PowerSeries.evalAt_mul_of_summable_norm`, obtaining `pEGF_real_hasSum` and `pEGF_real_tsum`
   for $|x| + |y| < 1$.
3. Prove the Euler beta integral `betaIntegral_nat` by integration by parts.
4. Set $(x, y) \mapsto (t x, (1 - t) x)$ for $|x| < 1$, integrate term-by-term over $t \in [0, 1]$
   via `MeasureTheory.integral_tsum_of_summable_integral_norm`, and evaluate the right-hand
   integral (`integral_cosh_linear`) to deduce `\eqref{e-0}` (`uudd_hasSum_real`,
   `uudd_tsum_real_eq`, `uudd_tsum_real_eq_tanh`).

## Main declarations

* `p_le_factorial`, `uuddCount_le_factorial`: factorial bounds on $p_n(k)$ and $U_n$.
* `cosh_sub_mul_sinh_pos`: positivity of $\cosh z - z \sinh z$ for $|z| \le 1$.
* `pEGF_real_hasSum`, `pEGF_real_tsum`: convergent evaluation of `\eqref{e-2var}` on
  $|x| + |y| < 1$.
* `betaIntegral_nat`: evaluation of $\int_0^1 t^a (1 - t)^b \, dt = \frac{a!\,b!}{(a+b+1)!}$.
* `integral_cosh_linear`, `integral_pEGF_diag_eq_tsum`, `integral_pEGF_real_diag`: term-by-term
  and closed-form diagonal integrals.
* `uudd_hasSum_real`, `uudd_tsum_real_eq`, `uudd_tsum_real_eq_tanh`: beta-integral derivation
  of `\eqref{e-0}` for $|x| < 1$.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Section 1 (`L58-L60`, `\eqref{e-0}`): `uudd_hasSum_real`, `uudd_tsum_real_eq`,
    `uudd_tsum_real_eq_tanh`.
  * Section 2 (`L217-L223`, `\eqref{e-2var}`): `pEGF_real_hasSum`, `pEGF_real_tsum`.
  * Section 3 (`L305-L309`): `betaIntegral_nat`, `integral_cosh_linear`,
    `integral_pEGF_diag_eq_tsum`, `integral_pEGF_real_diag`, `uudd_hasSum_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

open scoped Nat

/-! ### Factorial Upper Bounds on `p n k` and `uuddCount m` -/

section FactorialBounds

/-- For every `n : ℕ` and `k : ℤ`, `p n k ≤ (2 * n)!`. -/
theorem p_le_factorial (n : ℕ) (k : ℤ) : p n k ≤ (2 * n)! := by
  by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) n
  · rw [p_eq_card_perm_filter]
    have hmem := Finset.mem_Icc.mp hk
    let m : Fin (2 * n + 1) := ⟨(k + n).toNat, by omega⟩
    let s : Fin (2 * n + 1) := Fin.last (2 * n)
    have hcard :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n + 1)) ↦
          IsUpUpOrDownDown σ ∧ (σ s : ℤ) - n = k).card ≤
          (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).card := by
      refine Finset.card_le_card_of_injOn
        (fun σ ↦ (Equiv.Perm.decomposeFin (σ * Equiv.swap 0 s)).2)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro σ₁ h₁ σ₂ h₂ heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
      have hm₁ : σ₁ s = m := by ext; dsimp [m]; omega
      have hm₂ : σ₂ s = m := by ext; dsimp [m]; omega
      have hf₁ : (Equiv.Perm.decomposeFin (σ₁ * Equiv.swap 0 s)).1 = m := by
        have hsym := Equiv.Perm.decomposeFin.symm_apply_apply (σ₁ * Equiv.swap 0 s)
        have h0 := congrArg (fun τ : Equiv.Perm (Fin (2 * n + 1)) ↦ τ 0) hsym
        rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hm₁] using h0
      have hf₂ : (Equiv.Perm.decomposeFin (σ₂ * Equiv.swap 0 s)).1 = m := by
        have hsym := Equiv.Perm.decomposeFin.symm_apply_apply (σ₂ * Equiv.swap 0 s)
        have h0 := congrArg (fun τ : Equiv.Perm (Fin (2 * n + 1)) ↦ τ 0) hsym
        rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hm₂] using h0
      have hpair : Equiv.Perm.decomposeFin (σ₁ * Equiv.swap 0 s) =
          Equiv.Perm.decomposeFin (σ₂ * Equiv.swap 0 s) := by
        ext <;> simp [hf₁, hf₂, heq]
      exact mul_right_cancel (Equiv.Perm.decomposeFin.injective hpair)
    simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hcard
  · rw [p_eq_zero_of_not_mem hk]
    exact Nat.zero_le _

/-- For every `m : ℕ`, `uuddCount m ≤ m !`. -/
theorem uuddCount_le_factorial (m : ℕ) : uuddCount m ≤ m ! := by
  rw [uuddCount_def, uuddPerms_def]
  calc
    (Finset.univ.filter (IsUpUpOrDownDown (m := m))).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card := Finset.card_filter_le _ _
    _ = m ! := by simp [Fintype.card_perm]

end FactorialBounds

/-! ### Real-Analytic Evaluation of `\eqref{e-2var}` -/

section AnalyticEGF

/-- For any real number `z` with `|z| ≤ 1`, `0 < Real.cosh z - z * Real.sinh z`. -/
theorem cosh_sub_mul_sinh_pos {z : ℝ} (hz : |z| ≤ 1) :
    0 < Real.cosh z - z * Real.sinh z := by
  have hc : 0 < Real.cosh z := Real.cosh_pos z
  have hmul : z * Real.tanh z < 1 := by
    calc
      z * Real.tanh z ≤ |z * Real.tanh z| := le_abs_self _
      _ = |z| * |Real.tanh z| := abs_mul _ _
      _ ≤ 1 * |Real.tanh z| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ = |Real.tanh z| := one_mul _
      _ < 1 := Real.abs_tanh_lt_one z
  have hfac : Real.cosh z - z * Real.sinh z = Real.cosh z * (1 - z * Real.tanh z) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc.ne']
  rw [hfac]
  exact mul_pos hc (sub_pos.mpr hmul)

private lemma hasSubst_smul_X_finTwo (x y : ℝ) :
    MvPowerSeries.HasSubst (![x • PowerSeries.X, y • PowerSeries.X] : Fin 2 → PowerSeries ℝ) :=
  MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.smul_X' x) (PowerSeries.HasSubst.smul_X' y)

private noncomputable def eval1DHom (x y : ℝ) :
    MvPowerSeries (Fin 2) ℝ →ₐ[ℝ] PowerSeries ℝ :=
  MvPowerSeries.substAlgHom (hasSubst_smul_X_finTwo x y)

private lemma eval1DHom_X_zero (x y : ℝ) :
    eval1DHom x y (MvPowerSeries.X 0) = x • PowerSeries.X := by
  rw [eval1DHom, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_smul_X_finTwo x y)]
  rfl

private lemma eval1DHom_X_one (x y : ℝ) :
    eval1DHom x y (MvPowerSeries.X 1) = y • PowerSeries.X := by
  rw [eval1DHom, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_smul_X_finTwo x y)]
  rfl

private lemma eval1DHom_powerSeriesSubst (x y : ℝ) (f : PowerSeries ℝ)
    {u : MvPowerSeries (Fin 2) ℝ} (hu : MvPowerSeries.constantCoeff u = 0) :
    eval1DHom x y (f.subst u) = f.subst (eval1DHom x y u) := by
  rw [eval1DHom, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_powerSeriesSubst (hasSubst_smul_X_finTwo x y)
      (PowerSeries.HasSubst.of_constantCoeff_zero hu) f]

private lemma smul_X_prod_finTwo (x y : ℝ) (d : Fin 2 →₀ ℕ) :
    (d.prod fun s e ↦ (![x • PowerSeries.X, y • PowerSeries.X] : Fin 2 → PowerSeries ℝ) s ^ e) =
      PowerSeries.monomial (d 0 + d 1) (x ^ d 0 * y ^ d 1) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, mul_pow, mul_pow,
    ← map_pow, ← map_pow]
  calc
    (PowerSeries.C (x ^ d 0) * PowerSeries.X ^ d 0) *
        (PowerSeries.C (y ^ d 1) * PowerSeries.X ^ d 1)
        = (PowerSeries.C (x ^ d 0) * PowerSeries.C (y ^ d 1)) *
            (PowerSeries.X ^ d 0 * PowerSeries.X ^ d 1) := by ring
    _ = PowerSeries.C (x ^ d 0 * y ^ d 1) * PowerSeries.X ^ (d 0 + d 1) := by
        rw [← map_mul, ← pow_add]
    _ = PowerSeries.monomial (d 0 + d 1) (x ^ d 0 * y ^ d 1) := by
        rw [PowerSeries.monomial_eq_C_mul_X_pow]

private lemma coeff_eval1DHom_pEGF_odd (x y : ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (eval1DHom x y (pEGF ℝ)) = 0 := by
  rw [eval1DHom, MvPowerSeries.substAlgHom_apply]
  change MvPowerSeries.coeff (Finsupp.single () (2 * n + 1)) _ = 0
  rw [MvPowerSeries.coeff_subst (hasSubst_smul_X_finTwo x y)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rw [smul_X_prod_finTwo, smul_eq_mul]
  change MvPowerSeries.coeff d (pEGF ℝ) *
      PowerSeries.coeff (2 * n + 1) (PowerSeries.monomial (d 0 + d 1) (x ^ d 0 * y ^ d 1)) = 0
  rw [PowerSeries.coeff_monomial]
  by_cases hd : d 0 + d 1 = 2 * n + 1
  · have ho : Odd (d 0 + d 1) := ⟨n, by omega⟩
    rw [ite_eq_left hd.symm, coeff_pEGF_of_odd ℝ ho, zero_mul]
  · rw [ite_eq_right (Ne.symm hd), mul_zero]

private lemma coeff_eval1DHom_pEGF_even (x y : ℝ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (eval1DHom x y (pEGF ℝ)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (p n k : ℝ) * (x ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
          (y ^ (n - k).toNat / ((n - k).toNat ! : ℝ)) := by
  rw [eval1DHom, MvPowerSeries.substAlgHom_apply]
  change MvPowerSeries.coeff (Finsupp.single () (2 * n)) _ = _
  rw [MvPowerSeries.coeff_subst (hasSubst_smul_X_finTwo x y)]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d (pEGF ℝ) •
          MvPowerSeries.coeff (Finsupp.single () (2 * n))
            (d.prod fun s e ↦
              (![x • PowerSeries.X, y • PowerSeries.X] : Fin 2 → PowerSeries ℝ) s ^ e) =
        if d 0 + d 1 = 2 * n then
          MvPowerSeries.coeff d (pEGF ℝ) * (x ^ d 0 * y ^ d 1)
        else 0 := fun d ↦ by
    rw [smul_X_prod_finTwo, smul_eq_mul]
    change MvPowerSeries.coeff d (pEGF ℝ) *
        PowerSeries.coeff (2 * n) (PowerSeries.monomial (d 0 + d 1) (x ^ d 0 * y ^ d 1)) = _
    rw [PowerSeries.coeff_monomial]
    by_cases hd : d 0 + d 1 = 2 * n
    · rw [ite_eq_left hd.symm, ite_eq_left hd]
    · rw [ite_eq_right (Ne.symm hd), ite_eq_right hd, mul_zero]
  simp_rw [hterm]
  let S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (2 * n + 1)).image fun i ↦
      Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (2 * n - i)
  have hsupp : Function.support (fun d : Fin 2 →₀ ℕ ↦
      if d 0 + d 1 = 2 * n then MvPowerSeries.coeff d (pEGF ℝ) * (x ^ d 0 * y ^ d 1) else 0) ⊆
      (S : Set (Fin 2 →₀ ℕ)) := by
    intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨heq, _⟩ := hd
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext s; fin_cases s <;> simp; omega
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine (Finset.sum_bij (fun k _ ↦
      Finsupp.single (0 : Fin 2) ((n : ℤ) + k).toNat +
        Finsupp.single (1 : Fin 2) ((n : ℤ) - k).toNat) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hkm := Finset.mem_Icc.mp hk
    rw [Finset.mem_image]
    refine ⟨((n : ℤ) + k).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    ext s; fin_cases s <;> simp; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_Icc.mp hk₁
    have h2 := Finset.mem_Icc.mp hk₂
    have h0 := DFunLike.congr_fun heq 0
    simp at h0
    omega
  · intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    have hir := Finset.mem_range.mp hi
    refine ⟨(i : ℤ) - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext s; fin_cases s <;> simp; omega
  · intro k hk
    have hkm := Finset.mem_Icc.mp hk
    have hd0 : (Finsupp.single (0 : Fin 2) ((n : ℤ) + k).toNat +
        Finsupp.single (1 : Fin 2) ((n : ℤ) - k).toNat) 0 = ((n : ℤ) + k).toNat := by simp
    have hd1 : (Finsupp.single (0 : Fin 2) ((n : ℤ) + k).toNat +
        Finsupp.single (1 : Fin 2) ((n : ℤ) - k).toNat) 1 = ((n : ℤ) - k).toNat := by simp
    have hsum : (Finsupp.single (0 : Fin 2) ((n : ℤ) + k).toNat +
          Finsupp.single (1 : Fin 2) ((n : ℤ) - k).toNat) 0 +
        (Finsupp.single (0 : Fin 2) ((n : ℤ) + k).toNat +
          Finsupp.single (1 : Fin 2) ((n : ℤ) - k).toNat) 1 = 2 * n := by
      rw [hd0, hd1]; omega
    rw [ite_eq_left hsum, coeff_pEGF_add_sub ℝ hkm, hd0, hd1, eq_ratCast]
    push_cast
    ring

private lemma abs_pEGF_term_le (n : ℕ) (u v : ℝ) :
    |∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      (p n k : ℝ) * (u ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
        (v ^ (n - k).toNat / ((n - k).toNat ! : ℝ))| ≤ (|u| + |v|) ^ (2 * n) := by
  calc
    |∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (p n k : ℝ) * (u ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
          (v ^ (n - k).toNat / ((n - k).toNat ! : ℝ))|
        ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            |(p n k : ℝ) * (u ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
              (v ^ (n - k).toNat / ((n - k).toNat ! : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((2 * n).choose ((n : ℤ) + k).toNat : ℝ) *
            |u| ^ ((n : ℤ) + k).toNat * |v| ^ ((n : ℤ) - k).toNat := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm := Finset.mem_Icc.mp hk
        have hle : (p n k : ℝ) ≤ ((2 * n)! : ℝ) := by exact_mod_cast p_le_factorial n k
        have hpos1 : (0 : ℝ) < ((n + k).toNat ! : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((n - k).toNat ! : ℝ) := by positivity
        have hch : ((2 * n).choose ((n : ℤ) + k).toNat : ℝ) =
            ((2 * n)! : ℝ) / (((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℝ) := by
          have hsub : 2 * n - ((n : ℤ) + k).toNat = ((n : ℤ) - k).toNat := by omega
          have hle_n : ((n : ℤ) + k).toNat ≤ 2 * n := by omega
          have hmul : (2 * n).choose ((n : ℤ) + k).toNat *
              (((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat !) = (2 * n)! := by
            rw [← hsub, ← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hle_n
          have hmulR : ((2 * n).choose ((n : ℤ) + k).toNat : ℝ) *
              (((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℝ) = ((2 * n)! : ℝ) := by
            exact_mod_cast hmul
          field_simp
          linarith
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hpos1, abs_of_pos hpos2, hch]
        calc
          (p n k : ℝ) * (|u| ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
              (|v| ^ (n - k).toNat / ((n - k).toNat ! : ℝ))
              = (p n k : ℝ) / (((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℝ) *
                  |u| ^ ((n : ℤ) + k).toNat * |v| ^ ((n : ℤ) - k).toNat := by
                ring
          _ ≤ ((2 * n)! : ℝ) / (((n : ℤ) + k).toNat ! * ((n : ℤ) - k).toNat ! : ℝ) *
                |u| ^ ((n : ℤ) + k).toNat * |v| ^ ((n : ℤ) - k).toNat := by
              gcongr
    _ = ∑ i ∈ Finset.range (2 * n + 1),
          ((2 * n).choose i : ℝ) * |u| ^ i * |v| ^ (2 * n - i) := by
        refine Finset.sum_bij (fun k _ ↦ ((n : ℤ) + k).toNat) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have := Finset.mem_Icc.mp hk₁
          have := Finset.mem_Icc.mp hk₂
          omega
        · intro i hi
          have := Finset.mem_range.mp hi
          exact ⟨(i : ℤ) - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have := Finset.mem_Icc.mp hk
          rw [show 2 * n - ((n : ℤ) + k).toNat = ((n : ℤ) - k).toNat by omega]
    _ = (|u| + |v|) ^ (2 * n) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private lemma summable_norm_eval1DHom_pEGF {x y : ℝ} (hxy : |x| + |y| < 1) :
    Summable fun m : ℕ ↦ ‖PowerSeries.coeff m (eval1DHom x y (pEGF ℝ)) • (1 : ℝ) ^ m‖ := by
  have hle : ∀ m : ℕ, ‖PowerSeries.coeff m (eval1DHom x y (pEGF ℝ)) • (1 : ℝ) ^ m‖ ≤
      (|x| + |y|) ^ m := fun m ↦ by
    rw [one_pow, smul_eq_mul, mul_one, Real.norm_eq_abs]
    rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [show m = 2 * n by omega, coeff_eval1DHom_pEGF_even]
      exact abs_pEGF_term_le n x y
    · rw [show m = 2 * n + 1 by omega, coeff_eval1DHom_pEGF_odd, abs_zero]
      positivity
  refine (summable_geometric_of_lt_one (by positivity) hxy).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hle

private lemma evalAt_rescale_cosh (r : ℝ) :
    (PowerSeries.rescale r (PowerSeries.cosh ℝ)).evalAt (1 : ℝ) = Real.cosh r := by
  rw [PowerSeries.evalAt_rescale, smul_eq_mul, mul_one, PowerSeries.evalAt_def]
  have hsum : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.cosh ℝ) • r ^ n) (Real.cosh r) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b (h : 2 * a = 2 * b) ↦ by omega
    rw [← hinj.hasSum_iff (fun m hm ↦ ?_)]
    · rw [show ((fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.cosh ℝ) • r ^ n) ∘
          fun k : ℕ ↦ 2 * k) = fun k : ℕ ↦ r ^ (2 * k) / ((2 * k)! : ℝ) by
        ext k
        dsimp only [Function.comp_apply]
        rw [PowerSeries.coeff_cosh_two_mul, eq_ratCast, smul_eq_mul]
        push_cast
        ring]
      exact Real.hasSum_cosh r
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact absurd ⟨k, show 2 * k = m by omega⟩ hm
      · rw [show m = 2 * k + 1 by omega, PowerSeries.coeff_cosh_two_mul_add_one, zero_smul]
  exact hsum.tsum_eq

private lemma evalAt_rescale_sinh (r : ℝ) :
    (PowerSeries.rescale r (PowerSeries.sinh ℝ)).evalAt (1 : ℝ) = Real.sinh r := by
  rw [PowerSeries.evalAt_rescale, smul_eq_mul, mul_one, PowerSeries.evalAt_def]
  have hsum : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.sinh ℝ) • r ^ n) (Real.sinh r) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
      fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
    rw [← hinj.hasSum_iff (fun m hm ↦ ?_)]
    · rw [show ((fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.sinh ℝ) • r ^ n) ∘
          fun k : ℕ ↦ 2 * k + 1) = fun k : ℕ ↦ r ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) by
        ext k
        dsimp only [Function.comp_apply]
        rw [PowerSeries.coeff_sinh_two_mul_add_one, eq_ratCast, smul_eq_mul]
        push_cast
        ring]
      exact Real.hasSum_sinh r
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show m = 2 * k by omega, PowerSeries.coeff_sinh_two_mul, zero_smul]
      · exact absurd ⟨k, show 2 * k + 1 = m by omega⟩ hm
  exact hsum.tsum_eq

private lemma summable_norm_rescale_cosh (r : ℝ) :
    Summable fun m : ℕ ↦
      ‖PowerSeries.coeff m (PowerSeries.rescale r (PowerSeries.cosh ℝ)) • (1 : ℝ) ^ m‖ := by
  have heq : (fun m : ℕ ↦
      ‖PowerSeries.coeff m (PowerSeries.rescale r (PowerSeries.cosh ℝ)) • (1 : ℝ) ^ m‖) =
      fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.cosh ℝ) • |r| ^ m := by
    ext m
    rw [one_pow, smul_eq_mul, mul_one, PowerSeries.coeff_rescale, Real.norm_eq_abs, abs_mul,
      abs_pow, smul_eq_mul]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m = 2 * k by omega, PowerSeries.coeff_cosh_two_mul]
      have hp : (0 : ℝ) ≤ algebraMap ℚ ℝ (1 / ((2 * k)! : ℚ)) := by
        rw [eq_ratCast]; positivity
      rw [abs_of_nonneg hp, mul_comm]
    · rw [show m = 2 * k + 1 by omega, PowerSeries.coeff_cosh_two_mul_add_one, abs_zero,
        mul_zero, zero_mul]
  rw [heq]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  rw [← hinj.summable_iff (fun m hm ↦ ?_)]
  · rw [show ((fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.cosh ℝ) • |r| ^ m) ∘
        fun k : ℕ ↦ 2 * k) = fun k : ℕ ↦ |r| ^ (2 * k) / ((2 * k)! : ℝ) by
      ext k
      dsimp only [Function.comp_apply]
      rw [PowerSeries.coeff_cosh_two_mul, eq_ratCast, smul_eq_mul]
      push_cast
      ring]
    exact (Real.hasSum_cosh |r|).summable
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k, show 2 * k = m by omega⟩ hm
    · rw [show m = 2 * k + 1 by omega, PowerSeries.coeff_cosh_two_mul_add_one, zero_smul]

private lemma summable_norm_rescale_sinh (r : ℝ) :
    Summable fun m : ℕ ↦
      ‖PowerSeries.coeff m (PowerSeries.rescale r (PowerSeries.sinh ℝ)) • (1 : ℝ) ^ m‖ := by
  have heq : (fun m : ℕ ↦
      ‖PowerSeries.coeff m (PowerSeries.rescale r (PowerSeries.sinh ℝ)) • (1 : ℝ) ^ m‖) =
      fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.sinh ℝ) • |r| ^ m := by
    ext m
    rw [one_pow, smul_eq_mul, mul_one, PowerSeries.coeff_rescale, Real.norm_eq_abs, abs_mul,
      abs_pow, smul_eq_mul]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m = 2 * k by omega, PowerSeries.coeff_sinh_two_mul, abs_zero, mul_zero, zero_mul]
    · rw [show m = 2 * k + 1 by omega, PowerSeries.coeff_sinh_two_mul_add_one]
      have hp : (0 : ℝ) ≤ algebraMap ℚ ℝ (1 / ((2 * k + 1)! : ℚ)) := by
        rw [eq_ratCast]; positivity
      rw [abs_of_nonneg hp, mul_comm]
  rw [heq]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  rw [← hinj.summable_iff (fun m hm ↦ ?_)]
  · rw [show ((fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.sinh ℝ) • |r| ^ m) ∘
        fun k : ℕ ↦ 2 * k + 1) = fun k : ℕ ↦ |r| ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) by
      ext k
      dsimp only [Function.comp_apply]
      rw [PowerSeries.coeff_sinh_two_mul_add_one, eq_ratCast, smul_eq_mul]
      push_cast
      ring]
    exact (Real.hasSum_sinh |r|).summable
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m = 2 * k by omega, PowerSeries.coeff_sinh_two_mul, zero_smul]
    · exact absurd ⟨k, show 2 * k + 1 = m by omega⟩ hm

private lemma summable_norm_smul_X (r : ℝ) :
    Summable fun m : ℕ ↦
      ‖PowerSeries.coeff m (r • (PowerSeries.X : PowerSeries ℝ)) • (1 : ℝ) ^ m‖ := by
  refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
  have hm1 : m ≠ 1 := by simpa using hm
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_X, ite_eq_right hm1, smul_zero, zero_smul,
    norm_zero]

private lemma summable_norm_denom (r : ℝ) :
    Summable fun m : ℕ ↦
      ‖PowerSeries.coeff m
          (PowerSeries.rescale r (PowerSeries.cosh ℝ) -
            (r • PowerSeries.X) * PowerSeries.rescale r (PowerSeries.sinh ℝ)) •
          (1 : ℝ) ^ m‖ := by
  have hmul : Summable fun m : ℕ ↦
      ‖PowerSeries.coeff m ((r • PowerSeries.X) * PowerSeries.rescale r (PowerSeries.sinh ℝ)) •
          (1 : ℝ) ^ m‖ := by
    rw [← summable_nat_add_iff 1]
    have hsh : (fun n : ℕ ↦
        ‖PowerSeries.coeff (n + 1)
            ((r • PowerSeries.X) * PowerSeries.rescale r (PowerSeries.sinh ℝ)) •
            (1 : ℝ) ^ (n + 1)‖) =
        fun n : ℕ ↦ |r| *
          ‖PowerSeries.coeff n (PowerSeries.rescale r (PowerSeries.sinh ℝ)) • (1 : ℝ) ^ n‖ := by
      ext n
      rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul, smul_eq_mul,
        one_pow, one_pow, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
    rw [hsh]
    exact (summable_norm_rescale_sinh r).mul_left |r|
  refine (Summable.add (summable_norm_rescale_cosh r) hmul).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [map_sub, sub_smul]
  exact norm_sub_le _ _

/-- **Analytic evaluation of `\eqref{e-2var}` over `ℝ`** (`HasSum` form): for `|x| + |y| < 1`,
$$\sum_{n=0}^\infty \sum_{k=-n}^n p_n(k) \frac{x^{n+k}}{(n+k)!}\frac{y^{n-k}}{(n-k)!}
  = \frac{\cosh((x-y)/\sqrt{2})}
         {\cosh((x+y)/\sqrt{2}) - ((x+y)/\sqrt{2})\sinh((x+y)/\sqrt{2})}.$$ -/
theorem pEGF_real_hasSum {x y : ℝ} (hxy : |x| + |y| < 1) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (p n k : ℝ) * (x ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
          (y ^ (n - k).toNat / ((n - k).toNat ! : ℝ)))
      (Real.cosh ((x - y) / Real.sqrt 2) /
        (Real.cosh ((x + y) / Real.sqrt 2) -
          ((x + y) / Real.sqrt 2) * Real.sinh ((x + y) / Real.sqrt 2))) := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs : 2 * s ^ 2 = 1 := by
    rw [show s = (Real.sqrt 2)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by norm_num),
      mul_inv_cancel₀ (by norm_num)]
  have halg := congrArg (eval1DHom x y) (pEGF_mul_denom ℝ hs)
  have hu_add : eval1DHom x y (s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) =
      ((x + y) / Real.sqrt 2) • PowerSeries.X := by
    rw [map_smul, map_add, eval1DHom_X_zero, eval1DHom_X_one, ← add_smul, smul_smul,
      show s * (x + y) = (x + y) / Real.sqrt 2 by dsimp [s]; ring]
  have hu_sub : eval1DHom x y (s • (MvPowerSeries.X 0 - MvPowerSeries.X 1)) =
      ((x - y) / Real.sqrt 2) • PowerSeries.X := by
    rw [map_smul, map_sub, eval1DHom_X_zero, eval1DHom_X_one, ← sub_smul, smul_smul,
      show s * (x - y) = (x - y) / Real.sqrt 2 by dsimp [s]; ring]
  rw [map_mul, map_sub, map_mul,
    eval1DHom_powerSeriesSubst x y (PowerSeries.cosh ℝ) (by simp),
    eval1DHom_powerSeriesSubst x y (PowerSeries.sinh ℝ) (by simp),
    eval1DHom_powerSeriesSubst x y (PowerSeries.cosh ℝ) (by simp),
    hu_add, hu_sub,
    ← PowerSeries.rescale_eq_subst, ← PowerSeries.rescale_eq_subst,
    ← PowerSeries.rescale_eq_subst] at halg
  let rAdd : ℝ := (x + y) / Real.sqrt 2
  let rSub : ℝ := (x - y) / Real.sqrt 2
  let D : PowerSeries ℝ :=
    PowerSeries.rescale rAdd (PowerSeries.cosh ℝ) -
      (rAdd • PowerSeries.X) * PowerSeries.rescale rAdd (PowerSeries.sinh ℝ)
  let P : PowerSeries ℝ := eval1DHom x y (pEGF ℝ)
  let N : PowerSeries ℝ := PowerSeries.rescale rSub (PowerSeries.cosh ℝ)
  have hDP : D * P = N := halg
  have heval_mul : D.evalAt (1 : ℝ) * P.evalAt (1 : ℝ) = N.evalAt (1 : ℝ) := by
    rw [← PowerSeries.evalAt_mul_of_summable_norm (summable_norm_denom rAdd)
      (summable_norm_eval1DHom_pEGF hxy), hDP]
  have hx_eval : (rAdd • (PowerSeries.X : PowerSeries ℝ)).evalAt (1 : ℝ) = rAdd := by
    rw [PowerSeries.evalAt_def, tsum_eq_single 1]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_X, ite_eq_right hn]
  have hD_eval : D.evalAt (1 : ℝ) = Real.cosh rAdd - rAdd * Real.sinh rAdd := by
    dsimp [D]
    rw [sub_eq_add_neg, PowerSeries.evalAt_add_of_summable_norm (summable_norm_rescale_cosh rAdd),
      PowerSeries.evalAt_neg,
      PowerSeries.evalAt_mul_of_summable_norm (summable_norm_smul_X rAdd)
        (summable_norm_rescale_sinh rAdd),
      evalAt_rescale_cosh, evalAt_rescale_sinh, hx_eval, ← sub_eq_add_neg]
    rw [← summable_nat_add_iff 1]
    have hsh : (fun n : ℕ ↦ ‖PowerSeries.coeff (n + 1)
        (-((rAdd • PowerSeries.X) * PowerSeries.rescale rAdd (PowerSeries.sinh ℝ))) •
          (1 : ℝ) ^ (n + 1)‖) =
        fun n : ℕ ↦ |rAdd| *
          ‖PowerSeries.coeff n (PowerSeries.rescale rAdd (PowerSeries.sinh ℝ)) •
            (1 : ℝ) ^ n‖ := by
      ext n
      rw [map_neg, neg_smul, norm_neg, smul_mul_assoc, PowerSeries.coeff_smul,
        PowerSeries.coeff_succ_X_mul, smul_eq_mul, one_pow, one_pow, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    rw [hsh]
    exact (summable_norm_rescale_sinh rAdd).mul_left |rAdd|
  have hN_eval : N.evalAt (1 : ℝ) = Real.cosh rSub := evalAt_rescale_cosh rSub
  have hrAdd_le : |rAdd| ≤ 1 := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hle1 : |x + y| ≤ 1 := (abs_add_le x y).trans hxy.le
    dsimp [rAdd]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (hle1.trans hsqrt)
  have hD_pos : 0 < D.evalAt (1 : ℝ) := by
    rw [hD_eval]
    exact cosh_sub_mul_sinh_pos hrAdd_le
  have hP_eval : P.evalAt (1 : ℝ) =
      Real.cosh rSub / (Real.cosh rAdd - rAdd * Real.sinh rAdd) := by
    rw [← hD_eval, ← hN_eval, ← heval_mul, mul_div_cancel_left₀ _ hD_pos.ne']
  have hsumP := PowerSeries.hasSum_evalAt_of_summable_norm (summable_norm_eval1DHom_pEGF hxy)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  rw [← hinj.hasSum_iff (fun m hm ↦ ?_)] at hsumP
  · convert hsumP using 1
    · ext n
      simp only [Function.comp_apply, one_pow, smul_eq_mul, mul_one]
      exact (coeff_eval1DHom_pEGF_even x y n).symm
    · dsimp only [P] at hP_eval
      exact hP_eval.symm
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k, show 2 * k = m by omega⟩ hm
    · rw [show m = 2 * k + 1 by omega, coeff_eval1DHom_pEGF_odd, zero_smul]

/-- **Analytic evaluation of `\eqref{e-2var}` over `ℝ`** (`tsum` form) for `|x| + |y| < 1`. -/
theorem pEGF_real_tsum {x y : ℝ} (hxy : |x| + |y| < 1) :
    (∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (p n k : ℝ) * (x ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
          (y ^ (n - k).toNat / ((n - k).toNat ! : ℝ))) =
      Real.cosh ((x - y) / Real.sqrt 2) /
        (Real.cosh ((x + y) / Real.sqrt 2) -
          ((x + y) / Real.sqrt 2) * Real.sinh ((x + y) / Real.sqrt 2)) :=
  (pEGF_real_hasSum hxy).tsum_eq

end AnalyticEGF

/-! ### Beta Integral and Term-by-Term Evaluation (`L305-L309`) -/

section BetaIntegral

/-- Euler beta integral on `[0, 1]` for natural exponents:
$\int_0^1 t^a (1 - t)^b \, dt = \frac{a!\, b!}{(a + b + 1)!}$. -/
theorem betaIntegral_nat (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b = (a ! * b ! : ℝ) / ((a + b + 1)! : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    have hfac : ((a + 1)! : ℝ) = ((a + 1 : ℕ) : ℝ) * (a ! : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    rw [hfac]
    have ha0 : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t ↦ -((b + 1 : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t ↦ t ^ (a + 1) / (a + 1 : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ a
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := h1.pow (b + 1)
      convert h2 using 1
      dsimp [u']
      push_cast
      ring
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦ by
      have h1 := (hasDerivAt_pow (a + 1) t).div_const (a + 1 : ℝ)
      convert h1 using 1
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      dsimp [v']
      push_cast
      field_simp
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hv' : IntervalIntegrable v' MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcomm : (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)) = fun t ↦ u t * v' t := by
      ext t; dsimp [u, v']; ring
    have hrem : (fun t : ℝ ↦ u' t * v t) =
        fun t ↦ -(((b + 1 : ℝ) / (a + 1 : ℝ)) * (t ^ (a + 1) * (1 - t) ^ b)) := by
      ext t; dsimp [u', v]; ring
    rw [hcomm, hibp, hrem, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hu1 : u 1 = 0 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v, zero_pow (Nat.succ_ne_zero a)]
    rw [hu1, hv0, zero_mul, mul_zero, sub_zero, zero_sub, neg_neg, ih (a + 1)]
    have hfa : ((a + 1)! : ℝ) = ((a : ℝ) + 1) * (a ! : ℝ) := by
      have h := Nat.factorial_succ a
      exact_mod_cast h
    have hfb : ((b + 1)! : ℝ) = ((b : ℝ) + 1) * (b ! : ℝ) := by
      have h := Nat.factorial_succ b
      exact_mod_cast h
    have hab : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hab, hfa, hfb]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((a + (b + 1) + 1)! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

private noncomputable def pEGFDiagTerm (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    (p n k : ℝ) *
      ((t * x) ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
      (((1 - t) * x) ^ (n - k).toNat / ((n - k).toNat ! : ℝ))

private lemma integral_pEGFDiagTerm (x : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, pEGFDiagTerm x n t =
      (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ) := by
  have heq : ∀ t : ℝ, pEGFDiagTerm x n t = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ((p n k : ℝ) * x ^ (2 * n) / (((n + k).toNat ! * (n - k).toNat ! : ℝ))) *
        (t ^ (n + k).toNat * (1 - t) ^ (n - k).toNat) := by
    intro t
    dsimp [pEGFDiagTerm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm := Finset.mem_Icc.mp hk
    have hdeg : (n + k).toNat + (n - k).toNat = 2 * n := by omega
    rw [mul_pow, mul_pow, ← hdeg, pow_add]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, betaIntegral_nat]
    have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((p n k : ℝ) * x ^ (2 * n) / (((n + k).toNat ! * (n - k).toNat ! : ℝ))) *
          ((((n + k).toNat ! : ℝ) * ((n - k).toNat ! : ℝ)) /
            (((n + k).toNat + (n - k).toNat + 1)! : ℝ)) =
          (p n k : ℝ) * (x ^ (2 * n) / ((2 * n + 1)! : ℝ)) := fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      have hdeg : (n + k).toNat + (n - k).toNat = 2 * n := by omega
      rw [hdeg]
      have hf1 : ((n + k).toNat ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((n - k).toNat ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((2 * n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_uudd : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, (p n k : ℝ)) =
        (uuddCount (2 * n + 1) : ℝ) := by
      exact_mod_cast sum_Icc_p_eq_uuddCount n
    rw [hsum_uudd]
    ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1

/-- Term-by-term integration of the diagonal specialization `(t x, (1 - t) x)` of
`\eqref{e-2var}` on `[0, 1]` for `|x| < 1`. -/
theorem integral_pEGF_diag_eq_tsum {x : ℝ} (hx : |x| < 1) :
    ∫ t in (0 : ℝ)..1,
        (∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          (p n k : ℝ) * ((t * x) ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
            (((1 - t) * x) ^ (n - k).toNat / ((n - k).toNat ! : ℝ))) =
      ∑' n : ℕ, (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (pEGFDiagTerm x n) μ := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (Continuous.intervalIntegrable (by unfold pEGFDiagTerm; fun_prop) 0 1)
  have hnorm_le : ∀ n : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖pEGFDiagTerm x n t‖ ≤ |x| ^ (2 * n) := by
    intro n t ht
    rw [Real.norm_eq_abs]
    have hle := abs_pEGF_term_le n (t * x) ((1 - t) * x)
    have hsum_abs : |t * x| + |(1 - t) * x| = |x| := by
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1]
      ring
    rw [hsum_abs] at hle
    exact hle
  have hF_sum : Summable fun n : ℕ ↦ ∫ t, ‖pEGFDiagTerm x n t‖ ∂μ := by
    have hle_int : ∀ n : ℕ, ∫ t, ‖pEGFDiagTerm x n t‖ ∂μ ≤ |x| ^ (2 * n) := fun n ↦ by
      have hint_norm : MeasureTheory.Integrable (fun t ↦ ‖pEGFDiagTerm x n t‖) μ :=
        (hF_int n).norm
      have hint_const : MeasureTheory.Integrable (fun _ : ℝ ↦ |x| ^ (2 * n)) μ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
          intervalIntegrable_const
      have hmono : ∫ t, ‖pEGFDiagTerm x n t‖ ∂μ ≤ ∫ _ : ℝ, |x| ^ (2 * n) ∂μ := by
        refine MeasureTheory.integral_mono_ae hint_norm hint_const ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        exact hnorm_le n t ht
      have hconst_val : (∫ _ : ℝ, |x| ^ (2 * n) ∂μ) = |x| ^ (2 * n) := by
        rw [MeasureTheory.integral_const, MeasureTheory.Measure.real_def]
        simp [μ, Real.volume_Ioc]
      exact hmono.trans_eq hconst_val
    have hgeom : Summable fun n : ℕ ↦ |x| ^ (2 * n) := by
      have hx2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
      simpa [pow_mul] using summable_geometric_of_lt_one (by positivity) hx2
    exact hgeom.of_nonneg_of_le
      (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) hle_int
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' n : ℕ, ∫ t, pEGFDiagTerm x n t ∂μ) =
      ∑' n : ℕ, (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ) := by
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_pEGFDiagTerm x n
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact htsum.symm.trans hlhs

/-- Evaluation of $\int_0^1 \cosh(((2t - 1)x)/\sqrt{2}) \, dt$ for $x \ne 0$. -/
theorem integral_cosh_linear {x : ℝ} (hx : x ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cosh (((2 * t - 1) * x) / Real.sqrt 2) =
      Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) / x := by
  let F : ℝ → ℝ := fun t ↦ (Real.sqrt 2 / (2 * x)) * Real.sinh (((2 * t - 1) * x) / Real.sqrt 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cosh (((2 * t - 1) * x) / Real.sqrt 2)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((2 * s - 1) * x) / Real.sqrt 2)
        (2 * x / Real.sqrt 2) t := by
      have h2 := ((hasDerivAt_id t).const_mul 2).sub_const 1
      have h3 := (h2.mul_const x).div_const (Real.sqrt 2)
      refine h3.congr_deriv ?_
      ring
    have hcomp := hlin.sinh
    refine (hcomp.const_mul (Real.sqrt 2 / (2 * x))).congr_deriv ?_
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cosh (((2 * t - 1) * x) / Real.sqrt 2))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [show ((2 * (1 : ℝ) - 1) * x) / Real.sqrt 2 = x / Real.sqrt 2 by ring,
    show ((2 * (0 : ℝ) - 1) * x) / Real.sqrt 2 = -(x / Real.sqrt 2) by ring,
    Real.sinh_neg]
  field_simp
  ring

/-- Closed-form diagonal integral evaluation for `0 < |x| < 1`. -/
theorem integral_pEGF_real_diag {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    ∑' n : ℕ, (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ) =
      Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) /
        (x * (Real.cosh (x / Real.sqrt 2) -
          (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2))) := by
  let denom : ℝ :=
    Real.cosh (x / Real.sqrt 2) - (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2)
  have hcongr : ∫ t in (0 : ℝ)..1,
        (∑' n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          (p n k : ℝ) * ((t * x) ^ (n + k).toNat / ((n + k).toNat ! : ℝ)) *
            (((1 - t) * x) ^ (n - k).toNat / ((n - k).toNat ! : ℝ))) =
      ∫ t in (0 : ℝ)..1, Real.cosh (((2 * t - 1) * x) / Real.sqrt 2) / denom := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hxy : |t * x| + |(1 - t) * x| < 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1]
      linarith
    have hev := pEGF_real_tsum hxy
    rw [show t * x - (1 - t) * x = (2 * t - 1) * x by ring,
      show t * x + (1 - t) * x = x by ring] at hev
    exact hev
  rw [← integral_pEGF_diag_eq_tsum hx, hcongr, intervalIntegral.integral_div,
    integral_cosh_linear hx0, div_div]

private lemma summable_uudd_div_factorial {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ) := by
  have hx2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  have hgeom : Summable fun n : ℕ ↦ |x| ^ (2 * n) := by
    simpa [pow_mul] using summable_geometric_of_lt_one (by positivity) hx2
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have hpos : (0 : ℝ) < ((2 * n + 1)! : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hpos]
  have hle : (uuddCount (2 * n + 1) : ℝ) ≤ ((2 * n + 1)! : ℝ) := by
    exact_mod_cast uuddCount_le_factorial (2 * n + 1)
  calc
    (uuddCount (2 * n + 1) : ℝ) * |x| ^ (2 * n) / ((2 * n + 1)! : ℝ)
        ≤ ((2 * n + 1)! : ℝ) * |x| ^ (2 * n) / ((2 * n + 1)! : ℝ) := by gcongr
    _ = |x| ^ (2 * n) := by field_simp

/-- **Univariate exponential generating function `\eqref{e-0}` over `ℝ`** (`HasSum` form) for
all `|x| < 1`:
$$\sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!}
  = \frac{\sqrt{2}\sinh(x/\sqrt{2})}{\cosh(x/\sqrt{2}) - (x/\sqrt{2})\sinh(x/\sqrt{2})}.$$ -/
theorem uudd_hasSum_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))
      (Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) /
        (Real.cosh (x / Real.sqrt 2) - (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2))) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [hasSum_zero]
  · have hsum : HasSum (fun n : ℕ ↦
        x * ((uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ)))
        (x * (∑' n : ℕ, (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ))) :=
      (summable_uudd_div_factorial hx).hasSum.mul_left x
    rw [integral_pEGF_real_diag hx hx0] at hsum
    have hterm : (fun n : ℕ ↦
        x * ((uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n) / ((2 * n + 1)! : ℝ))) =
        fun n : ℕ ↦ (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
      ext n
      rw [pow_succ']
      ring
    have hval : x * (Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) /
          (x * (Real.cosh (x / Real.sqrt 2) -
            (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2)))) =
        Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) /
          (Real.cosh (x / Real.sqrt 2) - (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2)) := by
      have hz : |x / Real.sqrt 2| ≤ 1 := by
        have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (hx.le.trans hsqrt)
      have hden : Real.cosh (x / Real.sqrt 2) -
          (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2) ≠ 0 :=
        (cosh_sub_mul_sinh_pos hz).ne'
      field_simp
    rwa [hterm, hval] at hsum

/-- **Univariate exponential generating function `\eqref{e-0}` over `ℝ`** (`sinh`/`cosh` `tsum`
form) for all `|x| < 1`. -/
theorem uudd_tsum_real_eq {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) =
      Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) /
        (Real.cosh (x / Real.sqrt 2) - (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2)) :=
  (uudd_hasSum_real hx).tsum_eq

/-- **Univariate exponential generating function `\eqref{e-0}` over `ℝ`** (`tanh` `tsum` form)
for all `|x| < 1`:
$$\sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!}
  = \frac{\sqrt{2}\tanh(x/\sqrt{2})}{1 - (x/\sqrt{2})\tanh(x/\sqrt{2})}.$$ -/
theorem uudd_tsum_real_eq_tanh {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (uuddCount (2 * n + 1) : ℝ) * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) =
      Real.sqrt 2 * Real.tanh (x / Real.sqrt 2) /
        (1 - (x / Real.sqrt 2) * Real.tanh (x / Real.sqrt 2)) := by
  rw [uudd_tsum_real_eq hx, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (x / Real.sqrt 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hz : |x / Real.sqrt 2| ≤ 1 := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (hx.le.trans hsqrt)
  have hden : Real.cosh (x / Real.sqrt 2) -
      (x / Real.sqrt 2) * Real.sinh (x / Real.sqrt 2) ≠ 0 :=
    (cosh_sub_mul_sinh_pos hz).ne'
  field_simp

end BetaIntegral

end Papers.arxiv_2411_16113
