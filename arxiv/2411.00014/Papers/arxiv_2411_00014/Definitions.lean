module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Fractional Calculus Operators, Complex Power Rules, and Volterra Uniqueness

Core fractional-calculus infrastructure for the formalization of Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`), under standard Lean axioms.

Because `MeasureTheory.riemannLiouvilleDerivOrder` and `MeasureTheory.caputoDerivOrder` vanish at
the upper integer endpoint $a = n$ due to the Gamma pole $\Gamma(0) = 0$, this module defines
unified left-sided Riemann–Liouville and Caputo derivatives `rlDeriv`, `rlInitTrace`, and
`caputoDeriv` (plus `Nat.ceil`-indexed wrappers `rlDerivUnified` and `caputoDerivUnified`)
covering the full half-open order range $n - 1 < a \le n$ ($n \in \mathbb{N}_+$), establishes
their linearity, locality, boundary-defect, and complex-exponent power-rule APIs, and provides
general Volterra–Gronwall uniqueness theorems on $(0, T]$ for both Riemann–Liouville and Caputo
integro-differential equations.

## Main declarations

- `Papers.«arxiv-2411.00014».nat_ceil_eq_of_Ioc`,
  `Papers.«arxiv-2411.00014».one_le_of_sub_one_lt_of_pos`: ceiling-index helpers for
  $n - 1 < a \le n$.
- `Papers.«arxiv-2411.00014».rlDeriv`, `Papers.«arxiv-2411.00014».rlDerivUnified`,
  `Papers.«arxiv-2411.00014».rlInitTrace`, `Papers.«arxiv-2411.00014».caputoDeriv`,
  `Papers.«arxiv-2411.00014».caputoDerivUnified`: unified Riemann–Liouville derivative, initial
  trace operator $D_{0+}^{a - r}$, and Caputo derivative on $n - 1 < a \le n$, with full
  `_def`/`_of_eq`/`_of_lt`/algebraic/congruence/linearity APIs and boundary-defect relation
  `rlDeriv_eq_caputoDeriv_add_sum`.
- `Papers.«arxiv-2411.00014».riemannLiouvilleIntegral_cpow`,
  `Papers.«arxiv-2411.00014».rlDeriv_cpow`, `Papers.«arxiv-2411.00014».rlInitTrace_cpow`,
  `Papers.«arxiv-2411.00014».caputoDeriv_cpow`, `Papers.«arxiv-2411.00014».caputoDeriv_pow_of_lt`,
  `Papers.«arxiv-2411.00014».rlDeriv_cpow_annihilate`,
  `Papers.«arxiv-2411.00014».rlInitTrace_cpow_diag`,
  `Papers.«arxiv-2411.00014».rlInitTrace_tendsto_zero_of_re_pos`: complex-exponent fractional
  calculus power rules and initial-trace evaluation on $(0, \infty)$.

## Source correspondence

- Equations `(1.2)`–`(1.4)`: left-sided Riemann–Liouville integral
  `MeasureTheory.riemannLiouvilleIntegral` and unified Riemann–Liouville derivative `rlDeriv` /
  `rlDerivUnified` for $n - 1 < a \le n$.
- Equation `(1.5)` and `(2.2)`: initial-trace operators `rlInitTrace n r a` ($1 \le r \le n$).
- Equations `(1.6)`–`(1.7)` and `(2.15)`–`(2.16)`: unified Caputo derivative `caputoDeriv` /
  `caputoDerivUnified` for $n - 1 < a \le n$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2411_00014

/-! ### Ceiling Helpers and Unified Fractional Operators -/

/-- For $n \in \mathbb{N}$ and $n - 1 < a \le n$, the integer ceiling `Nat.ceil a` equals $n$. -/
theorem nat_ceil_eq_of_Ioc {n : ℕ} {a : ℝ} (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ n) :
    Nat.ceil a = n := by
  by_cases hn : n = 0
  · subst hn; exact Nat.ceil_eq_zero.mpr (by simpa using hhi)
  · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [Nat.ceil_eq_iff (by exact_mod_cast hn)]
    exact ⟨by rw [Nat.cast_sub hpos, Nat.cast_one]; exact hlo, hhi⟩

/-- Any positive real $a > 0$ bounded above by $n : \mathbb{N}$ forces $1 \le n$. -/
theorem one_le_of_sub_one_lt_of_pos {n : ℕ} {a : ℝ} (ha : 0 < a) (hhi : a ≤ n) : 1 ≤ n := by
  by_contra h
  have hn0 : n = 0 := by omega
  rw [hn0, Nat.cast_zero] at hhi; linarith

/-- Unified left-sided Riemann–Liouville fractional derivative of order $a$ with ceiling $n$
($n - 1 < a \le n$), anchored at $0$: equal to `iteratedDeriv n h μ` at $a = n$ and
`MeasureTheory.riemannLiouvilleDerivOrder n a 0 h μ` for $a \ne n$. -/
noncomputable def rlDeriv (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) : ℂ :=
  if a = (n : ℝ) then iteratedDeriv n h μ
  else MeasureTheory.riemannLiouvilleDerivOrder n a 0 h μ

/-- Definitional unfolding of `rlDeriv`. -/
lemma rlDeriv_def (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n a h μ =
      if a = (n : ℝ) then iteratedDeriv n h μ
      else MeasureTheory.riemannLiouvilleDerivOrder n a 0 h μ := rfl

/-- Ceiling-indexed unified left-sided Riemann–Liouville derivative of order $a > 0$ anchored at
$0$. -/
noncomputable def rlDerivUnified (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) : ℂ :=
  rlDeriv (Nat.ceil a) a h μ

/-- Definitional unfolding of `rlDerivUnified`. -/
lemma rlDerivUnified_def (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlDerivUnified a h μ = rlDeriv (Nat.ceil a) a h μ := rfl

/-- When $n - 1 < a \le n$, `rlDerivUnified a h μ = rlDeriv n a h μ`. -/
theorem rlDerivUnified_eq_rlDeriv {n : ℕ} {a : ℝ} (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ n)
    (h : ℝ → ℂ) (μ : ℝ) :
    rlDerivUnified a h μ = rlDeriv n a h μ := by
  rw [rlDerivUnified_def, nat_ceil_eq_of_Ioc hlo hhi]

/-- At the integer boundary $a = n$, `rlDeriv n n h μ` reduces to `iteratedDeriv n h μ`. -/
@[simp, grind =]
theorem rlDeriv_of_eq (n : ℕ) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n (n : ℝ) h μ = iteratedDeriv n h μ := by
  rw [rlDeriv_def, ite_eq_left rfl]

/-- For $a \ne n$, `rlDeriv n a h μ` reduces to `MeasureTheory.riemannLiouvilleDerivOrder`. -/
theorem rlDeriv_of_ne {n : ℕ} {a : ℝ} (ha : a ≠ (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n a h μ = MeasureTheory.riemannLiouvilleDerivOrder n a 0 h μ := by
  rw [rlDeriv_def, ite_eq_right ha]

/-- Strictly below the ceiling $a < n$, `rlDeriv n a h μ` reduces to
`MeasureTheory.riemannLiouvilleDerivOrder`. -/
theorem rlDeriv_of_lt {n : ℕ} {a : ℝ} (ha : a < (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n a h μ = MeasureTheory.riemannLiouvilleDerivOrder n a 0 h μ :=
  rlDeriv_of_ne ha.ne h μ

@[simp, grind =]
theorem rlDeriv_zero (n : ℕ) (a μ : ℝ) : rlDeriv n a 0 μ = 0 := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [rlDeriv_of_eq]
  · rw [rlDeriv_of_ne ha, MeasureTheory.riemannLiouvilleDerivOrder_zero_fun]

@[simp, grind =]
theorem rlDeriv_neg (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n a (-h) μ = -rlDeriv n a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [rlDeriv_of_eq, iteratedDeriv_neg]
  · rw [rlDeriv_of_ne ha, rlDeriv_of_ne ha, MeasureTheory.riemannLiouvilleDerivOrder_neg]

@[simp, grind =]
theorem rlDeriv_const_smul (n : ℕ) (a c : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n a (c • h) μ = c • rlDeriv n a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [rlDeriv_of_eq, iteratedDeriv_const_smul_field]
  · rw [rlDeriv_of_ne ha, rlDeriv_of_ne ha, MeasureTheory.riemannLiouvilleDerivOrder_smul]

/-- Complex scalar homogeneity of `rlDeriv`. -/
theorem rlDeriv_const_mul (n : ℕ) (a : ℝ) (c : ℂ) (h : ℝ → ℂ) (μ : ℝ) :
    rlDeriv n a (fun t ↦ c * h t) μ = c * rlDeriv n a h μ := by
  have hmul : (fun t ↦ c * h t) = c • h := funext fun t ↦ (smul_eq_mul c (h t)).symm
  rw [hmul]
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [rlDeriv_of_eq, iteratedDeriv_const_smul_field]
  · rw [rlDeriv_of_ne ha, rlDeriv_of_ne ha, MeasureTheory.riemannLiouvilleDerivOrder_def,
      MeasureTheory.riemannLiouvilleDerivOrder_def]
    have heq : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (c • h) =
        c • MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h := by
      ext y
      simp only [Pi.smul_apply, MeasureTheory.riemannLiouvilleIntegral_def]
      rw [← integral_smul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ smul_comm _ c (h t)
    rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul]

/-- Locality of `rlDeriv` on `Set.Ioo 0 T` for $\mu \in (0, T)$. -/
theorem rlDeriv_congr_Ioo {n : ℕ} {a T μ : ℝ} {h₁ h₂ : ℝ → ℂ} (hμ : μ ∈ Ioo 0 T)
    (h : EqOn h₁ h₂ (Ioo 0 T)) :
    rlDeriv n a h₁ μ = rlDeriv n a h₂ μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; rw [rlDeriv_of_eq, rlDeriv_of_eq]
    exact (Filter.EventuallyEq.symm (by
      filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy; exact (h hy).symm)).iteratedDeriv_eq n
  · rw [rlDeriv_of_ne ha, rlDeriv_of_ne ha]
    exact MeasureTheory.riemannLiouvilleDerivOrder_congr hμ h

/-- Additivity of `rlDeriv` under $C^n$-regularity of the underlying integral or function at $\mu$.
-/
theorem rlDeriv_add {n : ℕ} {a μ : ℝ} {f g : ℝ → ℂ}
    (hf_eq : a = (n : ℝ) → ContDiffAt ℝ n f μ)
    (hg_eq : a = (n : ℝ) → ContDiffAt ℝ n g μ)
    (hf_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 f y)
    (hg_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 g y)
    (hf_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 f) μ)
    (hg_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g) μ) :
    rlDeriv n a (f + g) μ = rlDeriv n a f μ + rlDeriv n a g μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha
    rw [rlDeriv_of_eq, rlDeriv_of_eq, rlDeriv_of_eq, iteratedDeriv_add (hf_eq rfl) (hg_eq rfl)]
  · rw [rlDeriv_of_ne ha, rlDeriv_of_ne ha, rlDeriv_of_ne ha]
    exact MeasureTheory.riemannLiouvilleDerivOrder_add (hf_int ha) (hg_int ha) (hf_cd ha) (hg_cd ha)

/-- Subtractivity of `rlDeriv`. -/
theorem rlDeriv_sub {n : ℕ} {a μ : ℝ} {f g : ℝ → ℂ}
    (hf_eq : a = (n : ℝ) → ContDiffAt ℝ n f μ)
    (hg_eq : a = (n : ℝ) → ContDiffAt ℝ n g μ)
    (hf_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 f y)
    (hg_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 g y)
    (hf_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 f) μ)
    (hg_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g) μ) :
    rlDeriv n a (f - g) μ = rlDeriv n a f μ - rlDeriv n a g μ := by
  have hsub : f - g = f + fun x ↦ -g x := rfl
  have hneg : (fun x ↦ -g x) = -g := rfl
  rw [hsub, rlDeriv_add hf_eq (fun h ↦ (hg_eq h).neg) hf_int
    (fun h ↦ (hg_int h).mono fun y hy ↦ hy.neg) hf_cd (fun h ↦ by
      have heq : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (-g) =
          -MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g :=
        funext (MeasureTheory.riemannLiouvilleIntegral_neg ((n : ℝ) - a) 0 g)
      rw [hneg, heq]; exact (hg_cd h).neg), hneg, rlDeriv_neg, ← sub_eq_add_neg]

/-- Finite-sum linearity of `rlDeriv`. -/
theorem rlDeriv_sum {ι : Type*} (s : Finset ι) {n : ℕ} {a μ : ℝ} {f : ι → ℝ → ℂ}
    (hf_eq : a = (n : ℝ) → ∀ i ∈ s, ContDiffAt ℝ n (f i) μ)
    (hf_int : a ≠ (n : ℝ) → ∀ i ∈ s, ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (f i) y)
    (hf_cd : a ≠ (n : ℝ) → ∀ i ∈ s,
      ContDiffAt ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (f i)) μ) :
    rlDeriv n a (fun t ↦ ∑ i ∈ s, f i t) μ = ∑ i ∈ s, rlDeriv n a (f i) μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp_rw [rlDeriv_of_eq]; exact iteratedDeriv_fun_sum (hf_eq rfl)
  · simp_rw [rlDeriv_of_ne ha]
    exact MeasureTheory.riemannLiouvilleDerivOrder_sum s (hf_int ha) (hf_cd ha)

/-- Lower-order Riemann–Liouville initial-trace operator $D_{0+}^{a - r} h(\mu) =
\frac{\mathrm{d}^{n - r}}{\mathrm{d}\mu^{n - r}} (I_{0+}^{n - a} h)(\mu)$ for $1 \le r \le n$
($n - 1 < a \le n$), reducing to `iteratedDeriv (n - r) h μ` at $a = n$. -/
noncomputable def rlInitTrace (n r : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) : ℂ :=
  if a = (n : ℝ) then iteratedDeriv (n - r) h μ
  else iteratedDeriv (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) μ

/-- Definitional unfolding of `rlInitTrace`. -/
lemma rlInitTrace_def (n r : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a h μ =
      if a = (n : ℝ) then iteratedDeriv (n - r) h μ
      else iteratedDeriv (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) μ :=
  rfl

@[simp, grind =]
theorem rlInitTrace_of_eq (n r : ℕ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r (n : ℝ) h μ = iteratedDeriv (n - r) h μ := by
  rw [rlInitTrace_def, ite_eq_left rfl]

theorem rlInitTrace_of_ne {n r : ℕ} {a : ℝ} (ha : a ≠ (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a h μ =
      iteratedDeriv (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) μ := by
  rw [rlInitTrace_def, ite_eq_right ha]

theorem rlInitTrace_of_lt {n r : ℕ} {a : ℝ} (ha : a < (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a h μ =
      iteratedDeriv (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) μ :=
  rlInitTrace_of_ne ha.ne h μ

/-- At $r = 0$, `rlInitTrace n 0 a h μ` equals `rlDeriv n a h μ`. -/
@[simp, grind =]
theorem rlInitTrace_zero_left (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n 0 a h μ = rlDeriv n a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp
  · rw [rlInitTrace_of_ne ha, rlDeriv_of_ne ha, Nat.sub_zero,
      MeasureTheory.riemannLiouvilleDerivOrder_def]

/-- At $r = n$, `rlInitTrace n n a h μ` reduces to the $(n - a)$-th fractional integral (or $h(\mu)$
when $a = n$). -/
@[simp, grind =]
theorem rlInitTrace_self_right (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n n a h μ =
      if a = (n : ℝ) then h μ else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h μ := by
  rw [rlInitTrace_def, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_zero]

/-- For $r \le n$ and $a \ne n$, `rlInitTrace n r a h μ` agrees with
`MeasureTheory.riemannLiouvilleDerivOrder (n - r) (a - r) 0 h μ`. -/
theorem rlInitTrace_eq_riemannLiouvilleDerivOrder {n r : ℕ} (hr : r ≤ n) {a : ℝ}
    (ha : a ≠ (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a h μ =
      MeasureTheory.riemannLiouvilleDerivOrder (n - r) (a - (r : ℝ)) 0 h μ := by
  rw [rlInitTrace_of_ne ha, MeasureTheory.riemannLiouvilleDerivOrder_def,
    Nat.cast_sub hr, show (n : ℝ) - (r : ℝ) - (a - (r : ℝ)) = (n : ℝ) - a by ring]

@[simp, grind =]
theorem rlInitTrace_zero (n r : ℕ) (a μ : ℝ) : rlInitTrace n r a 0 μ = 0 := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp
  · rw [rlInitTrace_of_ne ha,
      show MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (0 : ℝ → ℂ) = 0 from
        funext (MeasureTheory.riemannLiouvilleIntegral_zero ((n : ℝ) - a) 0),
      iteratedDeriv_const_zero]

@[simp, grind =]
theorem rlInitTrace_neg (n r : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a (-h) μ = -rlInitTrace n r a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [iteratedDeriv_neg]
  · rw [rlInitTrace_of_ne ha, rlInitTrace_of_ne ha,
      show MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (-h) =
        -MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h from
        funext (MeasureTheory.riemannLiouvilleIntegral_neg ((n : ℝ) - a) 0 h),
      iteratedDeriv_neg]

@[simp, grind =]
theorem rlInitTrace_const_smul (n r : ℕ) (a c : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a (c • h) μ = c • rlInitTrace n r a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [iteratedDeriv_const_smul_field]
  · rw [rlInitTrace_of_ne ha, rlInitTrace_of_ne ha,
      show MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (c • h) =
        c • MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h from
        funext (MeasureTheory.riemannLiouvilleIntegral_const_smul ((n : ℝ) - a) 0 c h),
      iteratedDeriv_const_smul_field]

/-- Complex scalar homogeneity of `rlInitTrace`. -/
theorem rlInitTrace_const_mul (n r : ℕ) (a : ℝ) (c : ℂ) (h : ℝ → ℂ) (μ : ℝ) :
    rlInitTrace n r a (fun t ↦ c * h t) μ = c * rlInitTrace n r a h μ := by
  have hmul : (fun t ↦ c * h t) = c • h := funext fun t ↦ (smul_eq_mul c (h t)).symm
  rw [hmul]
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [iteratedDeriv_const_smul_field]
  · rw [rlInitTrace_of_ne ha, rlInitTrace_of_ne ha]
    have heq : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (c • h) =
        c • MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h := by
      ext y
      simp only [Pi.smul_apply, MeasureTheory.riemannLiouvilleIntegral_def]
      rw [← integral_smul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ smul_comm _ c (h t)
    rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul]

/-- Locality of `rlInitTrace` on `Set.Ioo 0 T` for $\mu \in (0, T)$. -/
theorem rlInitTrace_congr_Ioo {n r : ℕ} {a T μ : ℝ} {h₁ h₂ : ℝ → ℂ} (hμ : μ ∈ Ioo 0 T)
    (h : EqOn h₁ h₂ (Ioo 0 T)) :
    rlInitTrace n r a h₁ μ = rlInitTrace n r a h₂ μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; rw [rlInitTrace_of_eq, rlInitTrace_of_eq]
    have hev : h₁ =ᶠ[𝓝 μ] h₂ := by
      filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy; exact h hy
    exact hev.iteratedDeriv_eq (n - r)
  · rw [rlInitTrace_of_ne ha, rlInitTrace_of_ne ha]
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₁ =ᶠ[𝓝 μ]
        MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₂ := by
      filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy
      exact MeasureTheory.riemannLiouvilleIntegral_congr (h.mono (Ioo_subset_Ioo_right hy.2.le))
    exact hev.iteratedDeriv_eq (n - r)

/-- Additivity of `rlInitTrace`. -/
theorem rlInitTrace_add {n r : ℕ} {a μ : ℝ} {f g : ℝ → ℂ}
    (hf_eq : a = (n : ℝ) → ContDiffAt ℝ (n - r) f μ)
    (hg_eq : a = (n : ℝ) → ContDiffAt ℝ (n - r) g μ)
    (hf_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 f y)
    (hg_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 g y)
    (hf_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 f) μ)
    (hg_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g) μ) :
    rlInitTrace n r a (f + g) μ = rlInitTrace n r a f μ + rlInitTrace n r a g μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; rw [rlInitTrace_of_eq, rlInitTrace_of_eq, rlInitTrace_of_eq,
      iteratedDeriv_add (hf_eq rfl) (hg_eq rfl)]
  · rw [rlInitTrace_of_ne ha, rlInitTrace_of_ne ha, rlInitTrace_of_ne ha]
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (f + g) =ᶠ[𝓝 μ]
        MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 f +
          MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g := by
      filter_upwards [hf_int ha, hg_int ha] with y hfy hgy
      exact MeasureTheory.riemannLiouvilleIntegral_add hfy hgy
    rw [hev.iteratedDeriv_eq (n - r), iteratedDeriv_add (hf_cd ha) (hg_cd ha)]

/-- Subtractivity of `rlInitTrace`. -/
theorem rlInitTrace_sub {n r : ℕ} {a μ : ℝ} {f g : ℝ → ℂ}
    (hf_eq : a = (n : ℝ) → ContDiffAt ℝ (n - r) f μ)
    (hg_eq : a = (n : ℝ) → ContDiffAt ℝ (n - r) g μ)
    (hf_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 f y)
    (hg_int : a ≠ (n : ℝ) → ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 g y)
    (hf_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 f) μ)
    (hg_cd : a ≠ (n : ℝ) →
      ContDiffAt ℝ (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g) μ) :
    rlInitTrace n r a (f - g) μ = rlInitTrace n r a f μ - rlInitTrace n r a g μ := by
  have hsub : f - g = f + fun x ↦ -g x := rfl
  have hneg : (fun x ↦ -g x) = -g := rfl
  rw [hsub, rlInitTrace_add hf_eq (fun h ↦ (hg_eq h).neg) hf_int
    (fun h ↦ (hg_int h).mono fun y hy ↦ hy.neg) hf_cd (fun h ↦ by
      have heq : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (-g) =
          -MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 g :=
        funext (MeasureTheory.riemannLiouvilleIntegral_neg ((n : ℝ) - a) 0 g)
      rw [hneg, heq]; exact (hg_cd h).neg), hneg, rlInitTrace_neg, ← sub_eq_add_neg]

private lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} (s : Finset ι) {α μ : ℝ}
    {f : ι → ℝ → ℂ} (hint : ∀ i ∈ s, MeasureTheory.RiemannLiouvilleIntegrable α 0 (f i) μ) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun t ↦ ∑ i ∈ s, f i t) μ ∧
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun t ↦ ∑ i ∈ s, f i t) μ =
        ∑ i ∈ s, MeasureTheory.riemannLiouvilleIntegral α 0 (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MeasureTheory.riemannLiouvilleIntegrable_zero α 0 μ,
      MeasureTheory.riemannLiouvilleIntegral_zero α 0 μ⟩
  | insert i s hi ih =>
    have hi_int := hint i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t from
      funext fun t ↦ by simp [Finset.sum_insert hi]]
    exact ⟨hi_int.add hs_int, by
      rw [MeasureTheory.riemannLiouvilleIntegral_add hi_int hs_int, hs_eq, Finset.sum_insert hi]⟩

/-- Finite-sum linearity of `rlInitTrace`. -/
theorem rlInitTrace_sum {ι : Type*} (s : Finset ι) {n r : ℕ} {a μ : ℝ} {f : ι → ℝ → ℂ}
    (hf_eq : a = (n : ℝ) → ∀ i ∈ s, ContDiffAt ℝ (n - r) (f i) μ)
    (hf_int : a ≠ (n : ℝ) → ∀ i ∈ s, ∀ᶠ y in 𝓝 μ,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (f i) y)
    (hf_cd : a ≠ (n : ℝ) → ∀ i ∈ s,
      ContDiffAt ℝ (n - r) (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (f i)) μ) :
    rlInitTrace n r a (fun t ↦ ∑ i ∈ s, f i t) μ = ∑ i ∈ s, rlInitTrace n r a (f i) μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp_rw [rlInitTrace_of_eq]; exact iteratedDeriv_fun_sum (hf_eq rfl)
  · simp_rw [rlInitTrace_of_ne ha]
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (fun t ↦ ∑ i ∈ s, f i t) =ᶠ[𝓝 μ]
        fun y ↦
          ∑ i ∈ s, MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (f i) y := by
      filter_upwards [(Filter.eventually_all_finset s).mpr (hf_int ha)] with y hy
      exact (riemannLiouvilleIntegral_finset_sum s hy).2
    rw [hev.iteratedDeriv_eq (n - r), iteratedDeriv_fun_sum (hf_cd ha)]

/-- Unified left-sided Caputo fractional derivative of order $a$ with ceiling $n$
($n - 1 < a \le n$), anchored at $0$: equal to `iteratedDeriv n h μ` at $a = n$ and
`MeasureTheory.caputoDerivOrder n a 0 h μ` for $a \ne n$. -/
noncomputable def caputoDeriv (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) : ℂ :=
  if a = (n : ℝ) then iteratedDeriv n h μ
  else MeasureTheory.caputoDerivOrder n a 0 h μ

/-- Definitional unfolding of `caputoDeriv`. -/
lemma caputoDeriv_def (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n a h μ =
      if a = (n : ℝ) then iteratedDeriv n h μ
      else MeasureTheory.caputoDerivOrder n a 0 h μ := rfl

/-- Ceiling-indexed unified left-sided Caputo derivative of order $a > 0$ anchored at $0$. -/
noncomputable def caputoDerivUnified (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) : ℂ :=
  caputoDeriv (Nat.ceil a) a h μ

/-- Definitional unfolding of `caputoDerivUnified`. -/
lemma caputoDerivUnified_def (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDerivUnified a h μ = caputoDeriv (Nat.ceil a) a h μ := rfl

/-- When $n - 1 < a \le n$, `caputoDerivUnified a h μ = caputoDeriv n a h μ`. -/
theorem caputoDerivUnified_eq_caputoDeriv {n : ℕ} {a : ℝ} (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ n)
    (h : ℝ → ℂ) (μ : ℝ) :
    caputoDerivUnified a h μ = caputoDeriv n a h μ := by
  rw [caputoDerivUnified_def, nat_ceil_eq_of_Ioc hlo hhi]

/-- At the integer boundary $a = n$, `caputoDeriv n n h μ` reduces to `iteratedDeriv n h μ`. -/
@[simp, grind =]
theorem caputoDeriv_of_eq (n : ℕ) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n (n : ℝ) h μ = iteratedDeriv n h μ := by
  rw [caputoDeriv_def, ite_eq_left rfl]

/-- For $a \ne n$, `caputoDeriv n a h μ` reduces to `MeasureTheory.caputoDerivOrder n a 0 h μ`. -/
theorem caputoDeriv_of_ne {n : ℕ} {a : ℝ} (ha : a ≠ (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n a h μ = MeasureTheory.caputoDerivOrder n a 0 h μ := by
  rw [caputoDeriv_def, ite_eq_right ha]

/-- Strictly below the ceiling $a < n$, `caputoDeriv n a h μ` reduces to
`MeasureTheory.caputoDerivOrder n a 0 h μ`. -/
theorem caputoDeriv_of_lt {n : ℕ} {a : ℝ} (ha : a < (n : ℝ)) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n a h μ = MeasureTheory.caputoDerivOrder n a 0 h μ :=
  caputoDeriv_of_ne ha.ne h μ

@[simp, grind =]
theorem caputoDeriv_zero (n : ℕ) (a μ : ℝ) : caputoDeriv n a 0 μ = 0 := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [caputoDeriv_of_eq]
  · rw [caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_zero]

@[simp, grind =]
theorem caputoDeriv_neg (n : ℕ) (a : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n a (-h) μ = -caputoDeriv n a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [caputoDeriv_of_eq, iteratedDeriv_neg]
  · rw [caputoDeriv_of_ne ha, caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_neg]

theorem caputoDeriv_const_smul (n : ℕ) (a c : ℝ) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n a (c • h) μ = c • caputoDeriv n a h μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [caputoDeriv_of_eq, iteratedDeriv_const_smul_field]
  · rw [caputoDeriv_of_ne ha, caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_const_smul]

/-- Complex scalar homogeneity of `caputoDeriv`. -/
theorem caputoDeriv_const_mul (n : ℕ) (a : ℝ) (c : ℂ) (h : ℝ → ℂ) (μ : ℝ) :
    caputoDeriv n a (fun t ↦ c * h t) μ = c * caputoDeriv n a h μ := by
  have hmul : (fun t ↦ c * h t) = c • h := funext fun t ↦ (smul_eq_mul c (h t)).symm
  have hd : iteratedDeriv n (c • h) = c • iteratedDeriv n h := by
    ext t; exact iteratedDeriv_const_smul_field c h
  rw [hmul]
  by_cases ha : a = (n : ℝ)
  · subst ha; simp [caputoDeriv_of_eq, iteratedDeriv_const_smul_field]
  · rw [caputoDeriv_of_ne ha, caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_def,
      MeasureTheory.caputoDerivOrder_def, hd, MeasureTheory.riemannLiouvilleIntegral_def,
      MeasureTheory.riemannLiouvilleIntegral_def]
    have hcongr : ∫ t in Ioo 0 μ,
          ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) • (c • iteratedDeriv n h) t =
        ∫ t in Ioo 0 μ, c •
          (((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) • iteratedDeriv n h t) :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        simp only [Pi.smul_apply]; exact smul_comm _ c _
    rw [hcongr, integral_smul, smul_eq_mul]

/-- For $1 \le n$, `caputoDeriv n a` annihilates constant functions. -/
theorem caputoDeriv_const {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (c : ℂ) (μ : ℝ) :
    caputoDeriv n a (fun _ ↦ c) μ = 0 := by
  by_cases ha : a = (n : ℝ)
  · subst ha
    have h0 : iteratedDeriv n (fun _ : ℝ ↦ c) = 0 := by
      ext t; simp [iteratedDeriv_const, Nat.ne_of_gt (by omega : 0 < n)]
    rw [caputoDeriv_of_eq, h0, Pi.zero_apply]
  · rw [caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_const hn]

private lemma iteratedDeriv_const_mul_pow_eq_zero :
    ∀ {n k : ℕ}, k < n → ∀ (c : ℂ), iteratedDeriv n (fun t : ℝ ↦ c * (t : ℂ) ^ k) = 0
  | 0, _, hk, _ => by omega
  | n + 1, 0, _, c => by
    ext t
    simp [iteratedDeriv_const]
  | n + 1, k + 1, hk, c => by
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ ↦ c * (t : ℂ) ^ (k + 1)) =
        fun t : ℝ ↦ (c * ((k + 1 : ℕ) : ℂ)) * (t : ℂ) ^ k := by
      ext t
      have hd := ((hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal).const_mul c
      rw [hd.deriv]; simp only [Nat.add_sub_cancel]; ring
    rw [hderiv]
    exact iteratedDeriv_const_mul_pow_eq_zero (by omega) _

/-- For every $k < n$, `caputoDeriv n a` annihilates monomials $t \mapsto c t^k$. -/
theorem caputoDeriv_pow_of_lt {n k : ℕ} (hk : k < n) (a : ℝ) (c : ℂ) (μ : ℝ) :
    caputoDeriv n a (fun t : ℝ ↦ c * (t : ℂ) ^ k) μ = 0 := by
  have hd : iteratedDeriv n (fun t : ℝ ↦ c * (t : ℂ) ^ k) = 0 :=
    iteratedDeriv_const_mul_pow_eq_zero hk c
  by_cases ha : a = (n : ℝ)
  · subst ha; rw [caputoDeriv_of_eq, hd, Pi.zero_apply]
  · rw [caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_def, hd,
      MeasureTheory.riemannLiouvilleIntegral_zero]

/-- Locality of `caputoDeriv` on `Set.Ioo 0 T` for $\mu \in (0, T)$. -/
theorem caputoDeriv_congr_Ioo {n : ℕ} {a T μ : ℝ} {h₁ h₂ : ℝ → ℂ} (hμ : μ ∈ Ioo 0 T)
    (h : EqOn h₁ h₂ (Ioo 0 T)) :
    caputoDeriv n a h₁ μ = caputoDeriv n a h₂ μ := by
  by_cases ha : a = (n : ℝ)
  · subst ha; rw [caputoDeriv_of_eq, caputoDeriv_of_eq]
    have hev : h₁ =ᶠ[𝓝 μ] h₂ := by
      filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy; exact h hy
    exact hev.iteratedDeriv_eq n
  · rw [caputoDeriv_of_ne ha, caputoDeriv_of_ne ha]
    exact MeasureTheory.caputoDerivOrder_congr (h.mono (Ioo_subset_Ioo_right hμ.2.le))

/-- Additivity of `caputoDeriv` on $(0, T)$ under $C^n$-smoothness on $(0, T)$ and fractional
integrability of the $n$-th derivatives at $\mu$. -/
theorem caputoDeriv_add {n : ℕ} {a T μ : ℝ} {f g : ℝ → ℂ} (hμ : μ ∈ Ioo 0 T)
    (hf_cd : ContDiffOn ℝ n f (Ioo 0 T)) (hg_cd : ContDiffOn ℝ n g (Ioo 0 T))
    (hf_int : a ≠ (n : ℝ) →
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n f) μ)
    (hg_int : a ≠ (n : ℝ) →
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n g) μ) :
    caputoDeriv n a (f + g) μ = caputoDeriv n a f μ + caputoDeriv n a g μ := by
  have hmem : Ioo 0 T ∈ 𝓝 μ := isOpen_Ioo.mem_nhds hμ
  by_cases ha : a = (n : ℝ)
  · subst ha; rw [caputoDeriv_of_eq, caputoDeriv_of_eq, caputoDeriv_of_eq,
      iteratedDeriv_add (hf_cd.contDiffAt hmem) (hg_cd.contDiffAt hmem)]
  · rw [caputoDeriv_of_ne ha, caputoDeriv_of_ne ha, caputoDeriv_of_ne ha,
      MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def,
      MeasureTheory.caputoDerivOrder_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (iteratedDeriv n (f + g)) μ =
        MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (iteratedDeriv n f + iteratedDeriv n g) μ := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      have htT : Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hμ.2⟩
      exact iteratedDeriv_add (hf_cd.contDiffAt htT) (hg_cd.contDiffAt htT)
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add (hf_int ha) (hg_int ha)]

/-- Subtractivity of `caputoDeriv` on $(0, T)$. -/
theorem caputoDeriv_sub {n : ℕ} {a T μ : ℝ} {f g : ℝ → ℂ} (hμ : μ ∈ Ioo 0 T)
    (hf_cd : ContDiffOn ℝ n f (Ioo 0 T)) (hg_cd : ContDiffOn ℝ n g (Ioo 0 T))
    (hf_int : a ≠ (n : ℝ) →
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n f) μ)
    (hg_int : a ≠ (n : ℝ) →
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n g) μ) :
    caputoDeriv n a (f - g) μ = caputoDeriv n a f μ - caputoDeriv n a g μ := by
  have hneg_int : a ≠ (n : ℝ) →
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n (-g)) μ :=
    fun h ↦ by
      have heq : iteratedDeriv n (-g) = -iteratedDeriv n g := by
        ext t; exact iteratedDeriv_neg n g t
      rw [heq]; exact (hg_int h).neg
  have hsub : f - g = f + fun x ↦ -g x := rfl
  have hneg : (fun x ↦ -g x) = -g := rfl
  rw [hsub, caputoDeriv_add hμ hf_cd hg_cd.neg hf_int hneg_int, hneg, caputoDeriv_neg,
    ← sub_eq_add_neg]

/-- Finite-sum linearity of `caputoDeriv` on $(0, T)$. -/
theorem caputoDeriv_sum {ι : Type*} (s : Finset ι) {n : ℕ} {a T μ : ℝ} {f : ι → ℝ → ℂ}
    (hμ : μ ∈ Ioo 0 T) (hf_cd : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Ioo 0 T))
    (hf_int : a ≠ (n : ℝ) → ∀ i ∈ s,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 (iteratedDeriv n (f i)) μ) :
    caputoDeriv n a (fun t ↦ ∑ i ∈ s, f i t) μ = ∑ i ∈ s, caputoDeriv n a (f i) μ := by
  have hmem : Ioo 0 T ∈ 𝓝 μ := isOpen_Ioo.mem_nhds hμ
  by_cases ha : a = (n : ℝ)
  · subst ha; simp_rw [caputoDeriv_of_eq]
    exact iteratedDeriv_fun_sum fun i hi ↦ (hf_cd i hi).contDiffAt hmem
  · simp_rw [caputoDeriv_of_ne ha, MeasureTheory.caputoDerivOrder_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (iteratedDeriv n (fun t ↦ ∑ i ∈ s, f i t)) μ =
        MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (fun t ↦ ∑ i ∈ s, iteratedDeriv n (f i) t) μ := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      have htT : Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hμ.2⟩
      exact iteratedDeriv_fun_sum fun i hi ↦ (hf_cd i hi).contDiffAt htT
    rw [hcongr, (riemannLiouvilleIntegral_finset_sum s (hf_int ha)).2]

/-- Unified boundary-defect identity on $[0, T]$ relating `rlDeriv` and `caputoDeriv` for all
$n - 1 < a \le n$ ($n \ge 1$) and $f \in C^n([0, T])$. -/
theorem rlDeriv_eq_caputoDeriv_add_sum {n : ℕ} {a T μ : ℝ} {f : ℝ → ℂ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ n) (hμ : μ ∈ Ioo 0 T)
    (hf : ContDiffOn ℝ n f (Icc 0 T)) :
    rlDeriv n a f μ =
      caputoDeriv n a f μ +
        ∑ k ∈ Finset.range n,
          (μ ^ ((k : ℝ) - a) / Real.Gamma ((k : ℝ) + 1 - a)) •
            iteratedDerivWithin k f (Icc 0 T) 0 := by
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [rlDeriv_of_eq, caputoDeriv_of_eq]
    have hsum0 : ∑ k ∈ Finset.range n,
          (μ ^ ((k : ℝ) - (n : ℝ)) / Real.Gamma ((k : ℝ) + 1 - (n : ℝ))) •
            iteratedDerivWithin k f (Icc 0 T) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hpole : (k : ℝ) + 1 - (n : ℝ) = -((n - 1 - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hpole, Real.Gamma_neg_nat_eq_zero, div_zero, zero_smul]
    rw [hsum0, add_zero]
  · rw [rlDeriv_of_lt hlt, caputoDeriv_of_lt hlt]
    simpa only [sub_zero] using
      MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum_within
        hn hlo hlt hμ hf

/-! ### Complex-Exponent Fractional Power Rules on `(0, ∞)` -/

/-- Derivative of the complex power map $t \mapsto (t : \mathbb{C})^\beta$ on $(0, \infty)$. -/
theorem hasDerivAt_ofReal_cpow (β : ℂ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ β) (β * (μ : ℂ) ^ (β - 1)) μ := by
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ β) (β * (μ : ℂ) ^ (β - 1)) (μ : ℂ) := by
    simpa only [mul_one] using
      ((hasDerivAt_id' (μ : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hμ))
  exact hd.comp_ofReal

/-- Smoothness of $t \mapsto (t : \mathbb{C})^\beta$ on $(0, \infty)$. -/
theorem contDiffOn_ofReal_cpow (m : WithTop ℕ∞) (β : ℂ) :
    ContDiffOn ℝ m (fun t : ℝ ↦ (t : ℂ) ^ β) (Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ m (fun t : ℝ ↦ Real.log t) (Ioi (0 : ℝ)) :=
    (Real.contDiffOn_log.of_le le_top).mono fun t (ht : 0 < t) ↦ ht.ne'
  have hexp_c : ContDiff ℝ m Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := m)).restrict_scalars ℝ
  have hexp : ContDiffOn ℝ m (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * β)) (Ioi (0 : ℝ)) :=
    hexp_c.comp_contDiffOn ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const)
  refine hexp.congr fun t (ht : 0 < t) ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]

/-- Exact iterated derivative of $t \mapsto (t : \mathbb{C})^\beta / \Gamma(\beta + 1)$ on
$(0, \infty)$, valid for all $\beta \in \mathbb{C}$ without Gamma-pole side conditions. -/
theorem iteratedDeriv_cpow_div_Gamma (k : ℕ) (w : ℂ) {μ : ℝ} (hμ : 0 < μ) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ w / Complex.Gamma (w + 1)) μ =
      (μ : ℂ) ^ (w - (k : ℂ)) / Complex.Gamma (w - (k : ℂ) + 1) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ ↦ (t : ℂ) ^ w / Complex.Gamma (w + 1)) =ᶠ[𝓝 μ]
        fun t : ℝ ↦ (t : ℂ) ^ (w - 1) / Complex.Gamma (w - 1 + 1) := by
      filter_upwards [Ioi_mem_nhds hμ] with t (ht : 0 < t)
      rw [((hasDerivAt_ofReal_cpow w ht).div_const (Complex.Gamma (w + 1))).deriv,
        sub_add_cancel, div_eq_mul_inv, div_eq_mul_inv,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w]
      ring
    rw [hev.iteratedDeriv_eq k, ih (w - 1), Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring

/-- Iterated derivative of $t \mapsto (t : \mathbb{C})^\beta$ on $(0, \infty)$. -/
theorem iteratedDeriv_cpow (k : ℕ) (β : ℂ) {μ : ℝ} (hμ : 0 < μ) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ β) μ =
      (∏ j ∈ Finset.range k, (β - (j : ℂ))) * (μ : ℂ) ^ (β - (k : ℂ)) := by
  induction k generalizing μ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ β) =ᶠ[𝓝 μ]
        fun y ↦ (∏ j ∈ Finset.range k, (β - (j : ℂ))) * (y : ℂ) ^ (β - (k : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hμ] with y hy using ih hy
    have hmul := (hasDerivAt_ofReal_cpow (β - (k : ℂ)) hμ).const_mul
      (∏ j ∈ Finset.range k, (β - (j : ℂ)))
    rw [(hmul.congr_of_eventuallyEq hev).deriv, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show β - ((k : ℂ) + 1) = β - (k : ℂ) - 1 by ring]
    ring

/-- For $\alpha > 0$, $\mathrm{Re}(\beta) > -1$, and $\mu \ge 0$, $t \mapsto (t : \mathbb{C})^\beta$
is Riemann–Liouville integrable of order $\alpha$ anchored at $0$. -/
theorem riemannLiouvilleIntegrable_cpow {α : ℝ} {β : ℂ} (hα : 0 < α) (hβ : -1 < β.re)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun t : ℝ ↦ (t : ℂ) ^ β) μ := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le le_rfl _
  · rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    have hdom : IntegrableOn
        (fun t : ℝ ↦ ((μ - t) ^ (α - 1) / Real.Gamma α) • (t - 0) ^ β.re) (Ioo 0 μ) :=
      (MeasureTheory.riemannLiouvilleIntegrable_iff).mp
        (MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hα hβ 0 μ)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ((μ - t) ^ (α - 1) / Real.Gamma α) • (t : ℂ) ^ β)
        (volume.restrict (Ioo 0 μ)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hker : ContinuousOn (fun t : ℝ ↦ (μ - t) ^ (α - 1) / Real.Gamma α) (Ioo 0 μ) :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
          Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _
      exact hker.smul ((contDiffOn_ofReal_cpow 0 β).continuousOn.mono Ioo_subset_Ioi_self)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hμt : 0 < μ - t := sub_pos.mpr ht.2
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hμt _),
      abs_of_pos hG, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, smul_eq_mul, sub_zero]

/-- Complex-exponent Euler Beta power rule for the left-sided Riemann–Liouville integral:
for $\alpha > 0$, $\mathrm{Re}(\beta) > -1$, and $\mu > 0$,
$(I_{0+}^\alpha (t \mapsto t^\beta))(\mu) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + \alpha + 1)} \mu^{\beta + \alpha}$. -/
theorem riemannLiouvilleIntegral_cpow {α : ℝ} {β : ℂ} (hα : 0 < α) (hβ : -1 < β.re)
    {μ : ℝ} (hμ : 0 < μ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ (t : ℂ) ^ β) μ =
      (Complex.Gamma (β + 1) / Complex.Gamma (β + (α : ℂ) + 1)) * (μ : ℂ) ^ (β + (α : ℂ)) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  have hpull : (∫ t in Ioo 0 μ, ((μ - t) ^ (α - 1) / Real.Gamma α) • (t : ℂ) ^ β) =
      (Complex.Gamma (α : ℂ))⁻¹ *
        ∫ t in (0 : ℝ)..μ, (t : ℂ) ^ ((β + 1) - 1) * ((μ : ℂ) - t) ^ ((α : ℂ) - 1) := by
    rw [intervalIntegral.integral_of_le hμ.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_div, Complex.Gamma_ofReal,
      Complex.ofReal_cpow (sub_pos.mpr ht.2).le, Complex.ofReal_sub μ t, Complex.ofReal_sub α 1,
      Complex.ofReal_one, add_sub_cancel_right]
    ring
  rw [hpull, Complex.betaIntegral_scaled (β + 1) (α : ℂ) hμ]
  have hGα : Complex.Gamma (α : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hα])
  have hGβα : Complex.Gamma (β + 1 + (α : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := β + 1) (t := (α : ℂ))
    (by simp; linarith) (by simp [hα])
  have hbeta : Complex.betaIntegral (β + 1) (α : ℂ) =
      Complex.Gamma (β + 1) * Complex.Gamma (α : ℂ) / Complex.Gamma (β + 1 + (α : ℂ)) := by
    rw [hrel, mul_div_cancel_left₀ _ hGβα]
  rw [hbeta, show β + 1 + (α : ℂ) - 1 = β + (α : ℂ) by ring,
    show β + 1 + (α : ℂ) = β + (α : ℂ) + 1 by ring]
  field_simp [hGα]

/-- Constant-function evaluation of the complex Riemann–Liouville integral anchored at $0$:
for $\alpha > 0$, $\mu \ge 0$, and $c \in \mathbb{C}$,
$(I_{0+}^\alpha (t \mapsto c))(\mu) = \frac{\mu^\alpha}{\Gamma(\alpha + 1)} c$. -/
theorem riemannLiouvilleIntegral_const_complex {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) (c : ℂ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ ↦ c) μ =
      ((μ : ℂ) ^ (α : ℂ) / Complex.Gamma ((α : ℂ) + 1)) * c := by
  rw [MeasureTheory.riemannLiouvilleIntegral_const hα hμ c, sub_zero, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_cpow hμ, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    Complex.ofReal_one]

/-- Smoothness of `MeasureTheory.riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ (t : ℂ) ^ β)` on
$(0, \infty)$ for $\alpha > 0$ and $\mathrm{Re}(\beta) > -1$. -/
theorem contDiffAt_riemannLiouvilleIntegral_cpow {m : WithTop ℕ∞} {α : ℝ} {β : ℂ}
    (hα : 0 < α) (hβ : -1 < β.re) {μ : ℝ} (hμ : 0 < μ) :
    ContDiffAt ℝ m
      (MeasureTheory.riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ (t : ℂ) ^ β)) μ := by
  have hev : MeasureTheory.riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ (t : ℂ) ^ β) =ᶠ[𝓝 μ]
      fun y : ℝ ↦
        (Complex.Gamma (β + 1) / Complex.Gamma (β + (α : ℂ) + 1)) * (y : ℂ) ^ (β + (α : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hμ] with y hy; exact riemannLiouvilleIntegral_cpow hα hβ hy
  exact (contDiffAt_const.mul ((contDiffOn_ofReal_cpow m (β + (α : ℂ))).contDiffAt
    (Ioi_mem_nhds hμ))).congr_of_eventuallyEq hev

/-- Unified complex-exponent power rule for `rlDeriv` on $(0, \infty)$:
for $a \le n$, $\mathrm{Re}(\beta) > -1$, and $\mu > 0$,
$\mathrm{rlDeriv}\;n\;a\;(t \mapsto t^\beta)\;\mu =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - a)} \mu^{\beta - a}$, valid without Gamma-pole side
conditions. -/
theorem rlDeriv_cpow {n : ℕ} {a μ : ℝ} {β : ℂ} (hhi : a ≤ (n : ℝ))
    (hβ : -1 < β.re) (hμ : 0 < μ) :
    rlDeriv n a (fun t : ℝ ↦ (t : ℂ) ^ β) μ =
      (Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - (a : ℂ))) * (μ : ℂ) ^ (β - (a : ℂ)) := by
  have hGβ : Complex.Gamma (β + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [rlDeriv_of_eq]
    have hfun : (fun t : ℝ ↦ (t : ℂ) ^ β) =
        Complex.Gamma (β + 1) • (fun t : ℝ ↦ (t : ℂ) ^ β / Complex.Gamma (β + 1)) := by
      ext t; rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hGβ]
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_cpow_div_Gamma n β hμ, smul_eq_mul,
      Complex.ofReal_natCast, show β - (n : ℂ) + 1 = β + 1 - (n : ℂ) by ring]; ring
  · rw [rlDeriv_of_lt hlt, MeasureTheory.riemannLiouvilleDerivOrder_def]
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (fun t : ℝ ↦ (t : ℂ) ^ β) =ᶠ[𝓝 μ]
        Complex.Gamma (β + 1) •
          fun y : ℝ ↦ (y : ℂ) ^ (β + ((n : ℂ) - (a : ℂ))) /
            Complex.Gamma (β + ((n : ℂ) - (a : ℂ)) + 1) := by
      filter_upwards [Ioi_mem_nhds hμ] with y hy
      rw [riemannLiouvilleIntegral_cpow (sub_pos.mpr hlt) hβ hy, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_natCast]; ring
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_smul_field,
      iteratedDeriv_cpow_div_Gamma n (β + ((n : ℂ) - (a : ℂ))) hμ, smul_eq_mul,
      show β + ((n : ℂ) - (a : ℂ)) - (n : ℂ) = β - (a : ℂ) by ring,
      show β - (a : ℂ) + 1 = β + 1 - (a : ℂ) by ring]; ring

/-- Unified complex-exponent power rule for `rlInitTrace` on $(0, \infty)$:
for $r \le n$, $a \le n$, $\mathrm{Re}(\beta) > -1$, and $\mu > 0$,
$\mathrm{rlInitTrace}\;n\;r\;a\;(t \mapsto t^\beta)\;\mu =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - (a - r))} \mu^{\beta - (a - r)}$. -/
theorem rlInitTrace_cpow {n r : ℕ} (hr : r ≤ n) {a μ : ℝ} {β : ℂ} (hhi : a ≤ (n : ℝ))
    (hβ : -1 < β.re) (hμ : 0 < μ) :
    rlInitTrace n r a (fun t : ℝ ↦ (t : ℂ) ^ β) μ =
      (Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - ((a : ℂ) - (r : ℂ)))) *
        (μ : ℂ) ^ (β - ((a : ℂ) - (r : ℂ))) := by
  have hcast : ((n - r : ℕ) : ℂ) = (n : ℂ) - (r : ℂ) := by rw [Nat.cast_sub hr]
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [rlInitTrace_of_eq]
    have hGβ : Complex.Gamma (β + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hfun : (fun t : ℝ ↦ (t : ℂ) ^ β) =
        Complex.Gamma (β + 1) • (fun t : ℝ ↦ (t : ℂ) ^ β / Complex.Gamma (β + 1)) := by
      ext t; rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hGβ]
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_cpow_div_Gamma (n - r) β hμ,
      smul_eq_mul, hcast, Complex.ofReal_natCast,
      show β - ((n : ℂ) - (r : ℂ)) + 1 = β + 1 - ((n : ℂ) - (r : ℂ)) by ring]
    ring
  · rw [rlInitTrace_of_lt hlt]
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (fun t : ℝ ↦ (t : ℂ) ^ β) =ᶠ[𝓝 μ]
        Complex.Gamma (β + 1) •
          fun y : ℝ ↦ (y : ℂ) ^ (β + ((n : ℂ) - (a : ℂ))) /
            Complex.Gamma (β + ((n : ℂ) - (a : ℂ)) + 1) := by
      filter_upwards [Ioi_mem_nhds hμ] with y hy
      rw [riemannLiouvilleIntegral_cpow (sub_pos.mpr hlt) hβ hy, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_natCast]; ring
    rw [hev.iteratedDeriv_eq (n - r), iteratedDeriv_const_smul_field,
      iteratedDeriv_cpow_div_Gamma (n - r) (β + ((n : ℂ) - (a : ℂ))) hμ, smul_eq_mul, hcast,
      show β + ((n : ℂ) - (a : ℂ)) - ((n : ℂ) - (r : ℂ)) = β - ((a : ℂ) - (r : ℂ)) by ring,
      show β - ((a : ℂ) - (r : ℂ)) + 1 = β + 1 - ((a : ℂ) - (r : ℂ)) by ring]; ring

/-- Unified complex-exponent power rule for `caputoDeriv` on $(0, \infty)$ when
$\mathrm{Re}(\beta) > n - 1$:
$\mathrm{caputoDeriv}\;n\;a\;(t \mapsto t^\beta)\;\mu =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - a)} \mu^{\beta - a}$. -/
theorem caputoDeriv_cpow {n : ℕ} {a μ : ℝ} {β : ℂ} (hhi : a ≤ (n : ℝ))
    (hβ : (n : ℝ) - 1 < β.re) (hμ : 0 < μ) :
    caputoDeriv n a (fun t : ℝ ↦ (t : ℂ) ^ β) μ =
      (Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - (a : ℂ))) * (μ : ℂ) ^ (β - (a : ℂ)) := by
  have hGβ : Complex.Gamma (β + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ β) =
      Complex.Gamma (β + 1) • (fun t : ℝ ↦ (t : ℂ) ^ β / Complex.Gamma (β + 1)) := by
    ext t; rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hGβ]
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [caputoDeriv_of_eq, hfun, iteratedDeriv_const_smul_field,
      iteratedDeriv_cpow_div_Gamma n β hμ, smul_eq_mul, Complex.ofReal_natCast,
      show β - (n : ℂ) + 1 = β + 1 - (n : ℂ) by ring]; ring
  · rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (iteratedDeriv n (fun t : ℝ ↦ (t : ℂ) ^ β)) μ =
        (Complex.Gamma (β + 1) / Complex.Gamma (β - (n : ℂ) + 1)) *
          MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
            (fun t : ℝ ↦ (t : ℂ) ^ (β - (n : ℂ))) μ := by
      have heq : EqOn (iteratedDeriv n (fun t : ℝ ↦ (t : ℂ) ^ β))
          ((Complex.Gamma (β + 1) / Complex.Gamma (β - (n : ℂ) + 1)) •
            fun t : ℝ ↦ (t : ℂ) ^ (β - (n : ℂ))) (Ioo 0 μ) := fun t ht ↦ by
        rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_cpow_div_Gamma n β ht.1,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [MeasureTheory.riemannLiouvilleIntegral_congr heq,
        MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hpull : ∫ t in Ioo 0 μ, ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
            ((Complex.Gamma (β + 1) / Complex.Gamma (β - (n : ℂ) + 1)) •
              fun t : ℝ ↦ (t : ℂ) ^ (β - (n : ℂ))) t =
          ∫ t in Ioo 0 μ, (Complex.Gamma (β + 1) / Complex.Gamma (β - (n : ℂ) + 1)) •
            (((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
              (t : ℂ) ^ (β - (n : ℂ))) :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          simp only [Pi.smul_apply]
          exact smul_comm _ (Complex.Gamma (β + 1) / Complex.Gamma (β - (n : ℂ) + 1)) _
      rw [hpull, integral_smul, smul_eq_mul]
    have hGβn : Complex.Gamma (β - (n : ℂ) + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [hcongr, riemannLiouvilleIntegral_cpow (sub_pos.mpr hlt) (by simp; linarith) hμ,
      Complex.ofReal_sub, Complex.ofReal_natCast,
      show β - (n : ℂ) + ((n : ℂ) - (a : ℂ)) = β - (a : ℂ) by ring,
      show β - (a : ℂ) + 1 = β + 1 - (a : ℂ) by ring]
    field_simp [hGβn]

/-- Singular kernel annihilation for `rlDeriv`: for $1 \le r \le n$, $n - 1 < a \le n$, and
$\mu > 0$, $\mathrm{rlDeriv}\;n\;a\;(t \mapsto t^{a - r})\;\mu = 0$. -/
theorem rlDeriv_cpow_annihilate {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {a μ : ℝ}
    (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) (hμ : 0 < μ) :
    rlDeriv n a (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - (r : ℂ))) μ = 0 := by
  have hre : -1 < ((a : ℂ) - (r : ℂ)).re := by
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    simp; linarith
  rw [rlDeriv_cpow hhi hre hμ]
  have hpole : (a : ℂ) - (r : ℂ) + 1 - (a : ℂ) = -((r - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hr1, Nat.cast_one]; ring
  rw [hpole, Complex.Gamma_neg_nat_eq_zero, div_zero, zero_mul]

/-- Diagonal initial-trace evaluation on the normalized singular basis $t \mapsto t^{a - r} /
\Gamma(a - r + 1)$: for $r \le n$, $n - 1 < a \le n$, and $\mu > 0$,
$\mathrm{rlInitTrace}\;n\;r\;a\;(t \mapsto t^{a - r} / \Gamma(a - r + 1))\;\mu = 1$. -/
theorem rlInitTrace_cpow_diag {n r : ℕ} (hrn : r ≤ n) {a μ : ℝ}
    (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) (hμ : 0 < μ) :
    rlInitTrace n r a
        (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - (r : ℂ)) / Complex.Gamma ((a : ℂ) - (r : ℂ) + 1)) μ =
      1 := by
  have hre : -1 < ((a : ℂ) - (r : ℂ)).re := by
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    simp; linarith
  have hG : Complex.Gamma ((a : ℂ) - (r : ℂ) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.one_re]; linarith)
  have hdiv : (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - (r : ℂ)) /
        Complex.Gamma ((a : ℂ) - (r : ℂ) + 1)) =
      fun t : ℝ ↦ (Complex.Gamma ((a : ℂ) - (r : ℂ) + 1))⁻¹ * (t : ℂ) ^ ((a : ℂ) - (r : ℂ)) := by
    ext t; rw [div_eq_inv_mul]
  rw [hdiv, rlInitTrace_const_mul, rlInitTrace_cpow hrn hhi hre hμ,
    show (a : ℂ) - (r : ℂ) + 1 - ((a : ℂ) - (r : ℂ)) = 1 by ring,
    show (a : ℂ) - (r : ℂ) - ((a : ℂ) - (r : ℂ)) = 0 by ring,
    Complex.Gamma_one, div_one, Complex.cpow_zero, mul_one, inv_mul_cancel₀ hG]

private lemma tendsto_ofReal_cpow_nhdsGT_zero {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun μ : ℝ ↦ (μ : ℂ) ^ w) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun μ : ℝ ↦ (μ : ℂ) ^ w) 0 :=
    (Complex.continuous_ofReal_cpow_const hw).continuousAt
  have h0 : ((0 : ℝ) : ℂ) ^ w = 0 := by
    rw [Complex.ofReal_zero, Complex.zero_cpow (by intro h; simp [h] at hw)]
  simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Off-diagonal initial-trace vanishing as $\mu \to 0^+$: for $r, s \le n$ with $r \ne s$
and $n - 1 < a \le n$, `rlInitTrace n r a (fun t ↦ (t : ℂ) ^ (a - s))` tends to $0$ as
$\mu \to 0^+$. -/
theorem rlInitTrace_cpow_off_diag {n r s : ℕ} (hrn : r ≤ n) (hsn : s ≤ n) (hrs : r ≠ s)
    {a : ℝ} (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) :
    Tendsto (rlInitTrace n r a (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - (s : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
  have hre : -1 < ((a : ℂ) - (s : ℂ)).re := by
    have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    simp; linarith
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · have hev : rlInitTrace n r a (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - (s : ℂ))) =ᶠ[𝓝[>] 0]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      rw [rlInitTrace_cpow hrn hhi hre hμ]
      have hpole : (a : ℂ) - (s : ℂ) + 1 - ((a : ℂ) - (r : ℂ)) = -((s - r - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hpole, Complex.Gamma_neg_nat_eq_zero, div_zero, zero_mul]
    exact tendsto_const_nhds.congr' hev.symm
  · have hev : rlInitTrace n r a (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - (s : ℂ))) =ᶠ[𝓝[>] 0]
        fun μ : ℝ ↦
          (Complex.Gamma ((a : ℂ) - (s : ℂ) + 1) / Complex.Gamma (((r : ℂ) - (s : ℂ)) + 1)) *
            (μ : ℂ) ^ ((r : ℂ) - (s : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      rw [rlInitTrace_cpow hrn hhi hre hμ]
      have h1 : (a : ℂ) - (s : ℂ) + 1 - ((a : ℂ) - (r : ℂ)) = (r : ℂ) - (s : ℂ) + 1 := by ring
      have h2 : (a : ℂ) - (s : ℂ) - ((a : ℂ) - (r : ℂ)) = (r : ℂ) - (s : ℂ) := by ring
      rw [h1, h2]
    have hpos : 0 < ((r : ℂ) - (s : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re, sub_pos]; exact_mod_cast hgt
    refine Tendsto.congr' hev.symm ?_
    simpa only [mul_zero] using (tendsto_ofReal_cpow_nhdsGT_zero hpos).const_mul _

/-- General initial-trace vanishing for powers $\beta$ exceeding $a - r$: if $r \le n$,
$n - 1 < a \le n$, and $a - r < \mathrm{Re}(\beta)$, then
`rlInitTrace n r a (fun t ↦ (t : ℂ) ^ β)` tends to $0$ as $\mu \to 0^+$. -/
theorem rlInitTrace_tendsto_zero_of_re_pos {n r : ℕ} (hrn : r ≤ n) {a : ℝ} {β : ℂ}
    (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) (hβ : a - (r : ℝ) < β.re) :
    Tendsto (rlInitTrace n r a (fun t : ℝ ↦ (t : ℂ) ^ β)) (𝓝[>] 0) (𝓝 0) := by
  have hre : -1 < β.re := by
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    linarith
  have hpos : 0 < (β - ((a : ℂ) - (r : ℂ))).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]; linarith
  have hev : rlInitTrace n r a (fun t : ℝ ↦ (t : ℂ) ^ β) =ᶠ[𝓝[>] 0]
      fun μ : ℝ ↦
        (Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - ((a : ℂ) - (r : ℂ)))) *
          (μ : ℂ) ^ (β - ((a : ℂ) - (r : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    exact rlInitTrace_cpow hrn hhi hre hμ
  refine Tendsto.congr' hev.symm ?_
  simpa only [mul_zero] using (tendsto_ofReal_cpow_nhdsGT_zero hpos).const_mul _


end Papers.arxiv_2411_00014
