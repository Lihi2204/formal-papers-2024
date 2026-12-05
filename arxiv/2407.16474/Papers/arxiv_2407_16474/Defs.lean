module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa,
"Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators",
arXiv:2407.16474 (v1), https://arxiv.org/abs/2407.16474.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Szász-Mirakjan-Durrmeyer Operators and Exponential Growth Spaces

Formalization of the foundational definitions, function spaces $E_A$ and $E$, basis functions
$s_{n,k}(x)$, generalized Szász-Mirakjan-Durrmeyer operators $S_{n,j}$ ($j \in \mathbb{Z}$),
monomial preservation, infinite differentiability, iterated derivative formulas, and exponential
growth closure (`Lemma 2` and its remark) from Abel, Acu, Heilmann, and Raşa,
*Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*
(`arXiv:2407.16474v1`).

## Main declarations

* Exponential growth spaces (`E_A` and `E`): `Papers.arxiv_2407_16474.MemExpGrowthClass`,
  `Papers.arxiv_2407_16474.MemExpGrowthUnion`, `Papers.arxiv_2407_16474.expGrowthSubmodule`,
  `Papers.arxiv_2407_16474.expGrowthUnionSubmodule`, and closure lemmas (`zero`, `const`, `pow`,
  `exp`, `add`, `smul`, `abs`, `mono`, `bounded_continuousOn`, `indicator_Ici`).
* Szász basis functions `s_{a,k}`: `Papers.arxiv_2407_16474.szaszBasis`, positivity, boundary
  value,
  Poisson partition of unity (`hasSum_szaszBasis`, `tsum_szaszBasis`), derivatives
  (`hasDerivAt_szaszBasis`, `iteratedDeriv_szaszBasis`), and weighted Gamma/exponential integrals
  (`integral_szaszBasis_mul_pow`, `integral_szaszBasis_mul_exp`, `szaszBasis_mul_div_sub_eq`,
  `integrableOn_szaszBasis_mul_of_memExpGrowthClass`).
* Generalized Szász-Mirakjan-Durrmeyer operators `S_{n,j}`: `Papers.arxiv_2407_16474.szaszOp`,
  nonpositive-index representation (`szaszOp_of_nonpos`), boundary values
  (`szaszOp_zero_of_one_le`, `szaszOp_zero_of_nonpos`), linearity, positivity, monotonicity,
  `szaszOp_one`, `szaszOp_pow_self`, smoothness (`contDiff_szaszOp`), `iteratedDeriv_szaszOp`,
  and exponential growth mapping (`szaszOp_exp_le`, `szaszOp_memExpGrowthClass_two_mul`).

## Source correspondence

* `main.tex`:
  - Section 1 (Definition of $E_A$ and $E$): `MemExpGrowthClass`, `MemExpGrowthUnion`,
    `expGrowthSubmodule`, `expGrowthUnionSubmodule`.
  - Section 1 (Definition of $S_{n,j}$ and $s_{n,k}$): `szaszBasis`, `szaszOp`,
    `szaszOp_of_nonpos`, `szaszOp_one`, `szaszOp_pow_self`, `szaszOp_zero_of_one_le`,
    `szaszOp_zero_of_nonpos`.
  - Section 1 (`\label{lem.1}` and Remark): `szaszOp_memExpGrowthClass_two_mul`, `szaszOp_exp_le`.
  - Section 5 (derivative identities for $s_{n,k}^{(m)}$ and $(S_{n,j} f)^{(m)}$):
    `iteratedDeriv_szaszBasis`, `contDiff_szaszOp`, `iteratedDeriv_szaszOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open MeasureTheory Set
open scoped Nat

section ExpGrowthSpaces

/-- Membership in the exponential growth space $E_A$ ($A \ge 0$): functions $f : \mathbb{R} \to
\mathbb{R}$ that are locally integrable on $[0, \infty)$ and satisfy $|f(t)| \le K e^{At}$ for
all $t \in [0, \infty)$ and some $K > 0$. -/
def MemExpGrowthClass (A : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ A ∧ LocallyIntegrableOn f (Set.Ici 0) ∧
    ∃ K > 0, ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t)

/-- Unfolding characterization of `MemExpGrowthClass`. -/
lemma memExpGrowthClass_def (A : ℝ) (f : ℝ → ℝ) :
    MemExpGrowthClass A f ↔
      0 ≤ A ∧ LocallyIntegrableOn f (Set.Ici 0) ∧
        ∃ K > 0, ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t) :=
  Iff.rfl

/-- Nonnegativity of the growth exponent `A` for any function in `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.nonneg {A : ℝ} {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) : 0 ≤ A :=
  hf.1

/-- Local integrability on `[0, ∞)` for any function in `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.locallyIntegrableOn {A : ℝ} {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    LocallyIntegrableOn f (Set.Ici 0) :=
  hf.2.1

/-- Exponential growth bound on `[0, ∞)` for any function in `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.exists_bound {A : ℝ} {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    ∃ K > 0, ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t) :=
  hf.2.2

/-- Membership in the union $E = \bigcup_{A \ge 0} E_A$ of all exponential growth classes. -/
def MemExpGrowthUnion (f : ℝ → ℝ) : Prop :=
  ∃ A ≥ 0, MemExpGrowthClass A f

/-- Unfolding characterization of `MemExpGrowthUnion`. -/
lemma memExpGrowthUnion_def (f : ℝ → ℝ) :
    MemExpGrowthUnion f ↔ ∃ A ≥ 0, MemExpGrowthClass A f :=
  Iff.rfl

/-- Any function in `MemExpGrowthClass A` belongs to `MemExpGrowthUnion`. -/
lemma MemExpGrowthClass.memExpGrowthUnion {A : ℝ} {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    MemExpGrowthUnion f :=
  ⟨A, hf.1, hf⟩

/-- Congruence on `[0, ∞)` for `MemExpGrowthClass`. -/
lemma MemExpGrowthClass.congr {A : ℝ} {f g : ℝ → ℝ} (hf : MemExpGrowthClass A f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : MemExpGrowthClass A g := by
  refine ⟨hf.1, hf.2.1.congr (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦ hfg ht),
    ?_⟩
  obtain ⟨K, hK, hbound⟩ := hf.2.2
  exact ⟨K, hK, fun t ht ↦ by rw [← hfg ht]; exact hbound t ht⟩

/-- Congruence on `[0, ∞)` for `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.congr {f g : ℝ → ℝ} (hf : MemExpGrowthUnion f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : MemExpGrowthUnion g :=
  let ⟨A, hA, hAf⟩ := hf
  ⟨A, hA, hAf.congr hfg⟩

/-- Zero function belongs to `MemExpGrowthClass A` for every `A ≥ 0`. -/
lemma MemExpGrowthClass.zero {A : ℝ} (hA : 0 ≤ A) : MemExpGrowthClass A (0 : ℝ → ℝ) := by
  refine ⟨hA, (locallyIntegrableOn_const 0), 1, zero_lt_one, fun t ht ↦ ?_⟩
  simp only [Pi.zero_apply, abs_zero, one_mul]
  exact (Real.exp_pos _).le

/-- Constant functions belong to `MemExpGrowthClass A` for every `A ≥ 0`. -/
lemma MemExpGrowthClass.const {A : ℝ} (hA : 0 ≤ A) (c : ℝ) :
    MemExpGrowthClass A (fun _ ↦ c) := by
  refine ⟨hA, locallyIntegrableOn_const c, |c| + 1, by positivity, fun t ht ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (A * t) := Real.one_le_exp (mul_nonneg hA ht)
  calc
    |c| ≤ |c| + 1 := le_add_of_nonneg_right zero_le_one
    _ = (|c| + 1) * 1 := (mul_one _).symm
    _ ≤ (|c| + 1) * Real.exp (A * t) := by gcongr

/-- Monomials `t ↦ t ^ r` belong to `MemExpGrowthClass A` for every `A > 0`. -/
lemma MemExpGrowthClass.pow {A : ℝ} (hA : 0 < A) (r : ℕ) :
    MemExpGrowthClass A (fun t ↦ t ^ r) := by
  refine ⟨hA.le, (continuous_pow r).continuousOn.locallyIntegrableOn measurableSet_Ici,
    (r ! : ℝ) / A ^ r, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hpow := Real.pow_div_factorial_le_exp (A * t) (mul_nonneg hA.le ht0) r
  rw [mul_pow] at hpow
  rw [abs_of_nonneg (pow_nonneg ht0 r)]
  have hAr : (0 : ℝ) < A ^ r := pow_pos hA r
  have hrf : (0 : ℝ) < r ! := Nat.cast_pos.mpr (Nat.factorial_pos r)
  calc
    t ^ r = ((r ! : ℝ) / A ^ r) * (A ^ r * t ^ r / (r ! : ℝ)) := by field_simp
    _ ≤ ((r ! : ℝ) / A ^ r) * Real.exp (A * t) := by gcongr

/-- Exponential functions `t ↦ Real.exp (A * t)` belong to `MemExpGrowthClass A` for `A ≥ 0`. -/
lemma MemExpGrowthClass.exp {A : ℝ} (hA : 0 ≤ A) :
    MemExpGrowthClass A (fun t ↦ Real.exp (A * t)) := by
  have hcont : ContinuousOn (fun t ↦ Real.exp (A * t)) (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨hA, hcont.locallyIntegrableOn measurableSet_Ici, 1, zero_lt_one, fun t _ ↦ ?_⟩
  rw [one_mul, abs_of_pos (Real.exp_pos _)]

/-- Exponential functions `t ↦ Real.exp (a * t)` belong to `MemExpGrowthClass A` when `a ≤ A` and
`0 ≤ A`. -/
lemma MemExpGrowthClass.exp_mul {a A : ℝ} (ha : a ≤ A) (hA : 0 ≤ A) :
    MemExpGrowthClass A (fun t ↦ Real.exp (a * t)) := by
  have hcont : ContinuousOn (fun t ↦ Real.exp (a * t)) (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨hA, hcont.locallyIntegrableOn measurableSet_Ici, 1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [one_mul, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha ht)

/-- Addition closure for `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.add {A : ℝ} {f g : ℝ → ℝ} (hf : MemExpGrowthClass A f)
    (hg : MemExpGrowthClass A g) : MemExpGrowthClass A (f + g) := by
  refine ⟨hf.1, hf.2.1.add hg.2.1, ?_⟩
  obtain ⟨K₁, hK₁, hb₁⟩ := hf.2.2
  obtain ⟨K₂, hK₂, hb₂⟩ := hg.2.2
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, fun t ht ↦ ?_⟩
  calc
    |(f + g) t| = |f t + g t| := rfl
    _ ≤ |f t| + |g t| := abs_add_le _ _
    _ ≤ K₁ * Real.exp (A * t) + K₂ * Real.exp (A * t) := add_le_add (hb₁ t ht) (hb₂ t ht)
    _ = (K₁ + K₂) * Real.exp (A * t) := (add_mul _ _ _).symm

/-- Scalar multiplication closure for `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.smul {A : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    MemExpGrowthClass A (c • f) := by
  refine ⟨hf.1, hf.2.1.smul c, ?_⟩
  obtain ⟨K, hK, hb⟩ := hf.2.2
  refine ⟨(|c| + 1) * K, mul_pos (by positivity) hK, fun t ht ↦ ?_⟩
  calc
    |(c • f) t| = |c| * |f t| := by simp [abs_mul]
    _ ≤ (|c| + 1) * |f t| := by gcongr; linarith
    _ ≤ (|c| + 1) * (K * Real.exp (A * t)) := by gcongr; exact hb t ht
    _ = (|c| + 1) * K * Real.exp (A * t) := (mul_assoc _ _ _).symm

/-- Negation closure for `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.neg {A : ℝ} {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    MemExpGrowthClass A (-f) := by
  simpa using hf.smul (-1)

/-- Subtraction closure for `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.sub {A : ℝ} {f g : ℝ → ℝ} (hf : MemExpGrowthClass A f)
    (hg : MemExpGrowthClass A g) : MemExpGrowthClass A (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Absolute value closure for `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.abs {A : ℝ} {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    MemExpGrowthClass A (fun t ↦ |f t|) := by
  refine ⟨hf.1, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hf.2.1.norm
  · obtain ⟨K, hK, hb⟩ := hf.2.2
    exact ⟨K, hK, fun t ht ↦ by simpa only [abs_abs] using hb t ht⟩

/-- Monotonicity of `MemExpGrowthClass` in the growth exponent `A`. -/
lemma MemExpGrowthClass.mono {A B : ℝ} {f : ℝ → ℝ} (hAB : A ≤ B)
    (hf : MemExpGrowthClass A f) : MemExpGrowthClass B f := by
  refine ⟨hf.1.trans hAB, hf.2.1, ?_⟩
  obtain ⟨K, hK, hb⟩ := hf.2.2
  refine ⟨K, hK, fun t ht ↦ (hb t ht).trans ?_⟩
  gcongr

/-- Bounded functions that are continuous on `[0, ∞)` belong to `MemExpGrowthClass A` for every
`A ≥ 0`. -/
lemma MemExpGrowthClass.bounded_continuousOn {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0)) (hbdd : ∃ C, ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ C) :
    MemExpGrowthClass A f := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨hA, hcont.locallyIntegrableOn measurableSet_Ici, max C 1, by positivity, fun t ht ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (A * t) := Real.one_le_exp (mul_nonneg hA ht)
  calc
    |f t| ≤ C := hC t ht
    _ ≤ max C 1 := le_max_left C 1
    _ = max C 1 * 1 := (mul_one _).symm
    _ ≤ max C 1 * Real.exp (A * t) := by gcongr

/-- Indicator by a measurable set preserves `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.indicator {A : ℝ} {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : MemExpGrowthClass A f) : MemExpGrowthClass A (s.indicator f) := by
  refine ⟨hf.1, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
    intro k hks hk
    exact ((hf.2.1.integrableOn_compact_subset hks hk).indicator hs)
  · obtain ⟨K, hK, hb⟩ := hf.2.2
    refine ⟨K, hK, fun t ht ↦ ?_⟩
    by_cases hts : t ∈ s
    · simpa [Set.indicator_of_mem hts] using hb t ht
    · simp only [Set.indicator_of_notMem hts, abs_zero]
      exact mul_nonneg hK.le (Real.exp_pos _).le

/-- Indicator by a closed ray `[c, ∞)` preserves `MemExpGrowthClass A`. -/
lemma MemExpGrowthClass.indicator_Ici {A : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    MemExpGrowthClass A ((Set.Ici c).indicator f) :=
  hf.indicator measurableSet_Ici

/-- Zero function belongs to `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.zero : MemExpGrowthUnion (0 : ℝ → ℝ) :=
  (MemExpGrowthClass.zero le_rfl).memExpGrowthUnion

/-- Constant functions belong to `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.const (c : ℝ) : MemExpGrowthUnion (fun _ ↦ c) :=
  (MemExpGrowthClass.const le_rfl c).memExpGrowthUnion

/-- Monomials belong to `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.pow (r : ℕ) : MemExpGrowthUnion (fun t ↦ t ^ r) :=
  (MemExpGrowthClass.pow zero_lt_one r).memExpGrowthUnion

/-- Exponential functions `t ↦ Real.exp (a * t)` belong to `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.exp (a : ℝ) : MemExpGrowthUnion (fun t ↦ Real.exp (a * t)) :=
  (MemExpGrowthClass.exp_mul (le_max_left a 0) (le_max_right a 0)).memExpGrowthUnion

/-- Addition closure for `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.add {f g : ℝ → ℝ} (hf : MemExpGrowthUnion f)
    (hg : MemExpGrowthUnion g) : MemExpGrowthUnion (f + g) := by
  obtain ⟨A₁, _, hf₁⟩ := hf
  obtain ⟨A₂, _, hg₂⟩ := hg
  exact ((hf₁.mono (le_max_left A₁ A₂)).add (hg₂.mono (le_max_right A₁ A₂))).memExpGrowthUnion

/-- Scalar multiplication closure for `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.smul (c : ℝ) {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) :
    MemExpGrowthUnion (c • f) :=
  let ⟨_, _, hfA⟩ := hf
  (hfA.smul c).memExpGrowthUnion

/-- Negation closure for `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.neg {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) : MemExpGrowthUnion (-f) :=
  let ⟨_, _, hfA⟩ := hf
  hfA.neg.memExpGrowthUnion

/-- Subtraction closure for `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.sub {f g : ℝ → ℝ} (hf : MemExpGrowthUnion f)
    (hg : MemExpGrowthUnion g) : MemExpGrowthUnion (f - g) :=
  hf.add hg.neg

/-- Absolute value closure for `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.abs {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) :
    MemExpGrowthUnion (fun t ↦ |f t|) :=
  let ⟨_, _, hfA⟩ := hf
  hfA.abs.memExpGrowthUnion

/-- Bounded functions continuous on `[0, ∞)` belong to `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.bounded_continuousOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ici 0))
    (hbdd : ∃ C, ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ C) : MemExpGrowthUnion f :=
  (MemExpGrowthClass.bounded_continuousOn le_rfl hcont hbdd).memExpGrowthUnion

/-- Indicator by `[c, ∞)` preserves `MemExpGrowthUnion`. -/
lemma MemExpGrowthUnion.indicator_Ici (c : ℝ) {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) :
    MemExpGrowthUnion ((Set.Ici c).indicator f) :=
  let ⟨_, _, hfA⟩ := hf
  (hfA.indicator_Ici c).memExpGrowthUnion

/-- The exponential growth space $E_A$ ($A \ge 0$) bundled as a real submodule of $\mathbb{R} \to
\mathbb{R}$. -/
def expGrowthSubmodule (A : ℝ) (hA : 0 ≤ A) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | MemExpGrowthClass A f}
  zero_mem' := MemExpGrowthClass.zero hA
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership characterization for `expGrowthSubmodule`. -/
@[simp, grind =]
lemma mem_expGrowthSubmodule_iff {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ} :
    f ∈ expGrowthSubmodule A hA ↔ MemExpGrowthClass A f :=
  Iff.rfl

/-- The union $E = \bigcup_{A \ge 0} E_A$ bundled as a real submodule of $\mathbb{R} \to
\mathbb{R}$. -/
def expGrowthUnionSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | MemExpGrowthUnion f}
  zero_mem' := MemExpGrowthUnion.zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership characterization for `expGrowthUnionSubmodule`. -/
@[simp, grind =]
lemma mem_expGrowthUnionSubmodule_iff {f : ℝ → ℝ} :
    f ∈ expGrowthUnionSubmodule ↔ MemExpGrowthUnion f :=
  Iff.rfl

end ExpGrowthSpaces

section SzaszBasis

/-- The Szász basis function $s_{a,k}(x) = \frac{(ax)^k}{k!} e^{-ax}$ for $k \ge 0$, extended by
$0$ for $k < 0$. -/
noncomputable def szaszBasis (a : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  if k < 0 then 0 else ((a * x) ^ k.toNat / (k.toNat ! : ℝ)) * Real.exp (-a * x)

/-- Unfolding identity for `szaszBasis`. -/
lemma szaszBasis_def (a : ℝ) (k : ℤ) (x : ℝ) :
    szaszBasis a k x =
      if k < 0 then 0 else ((a * x) ^ k.toNat / (k.toNat ! : ℝ)) * Real.exp (-a * x) :=
  rfl

/-- Vanishing of `szaszBasis` for negative integer index. -/
@[simp, grind =]
lemma szaszBasis_of_neg (a : ℝ) {k : ℤ} (hk : k < 0) (x : ℝ) :
    szaszBasis a k x = 0 := by
  simp [szaszBasis_def, hk]

/-- Explicit formula for `szaszBasis` at nonnegative integer index. -/
lemma szaszBasis_of_nonneg (a : ℝ) {k : ℤ} (hk : 0 ≤ k) (x : ℝ) :
    szaszBasis a k x = ((a * x) ^ k.toNat / (k.toNat ! : ℝ)) * Real.exp (-a * x) := by
  simp [szaszBasis_def, not_lt.mpr hk]

/-- Explicit formula for `szaszBasis` at natural-number index. -/
@[simp, grind =]
lemma szaszBasis_natCast (a : ℝ) (k : ℕ) (x : ℝ) :
    szaszBasis a (k : ℤ) x = ((a * x) ^ k / (k ! : ℝ)) * Real.exp (-a * x) := by
  rw [szaszBasis_of_nonneg a (Int.natCast_nonneg k) x, Int.toNat_natCast]

/-- Nonnegativity of `szaszBasis a k x` when `a ≥ 0` and `x ≥ 0`. -/
lemma szaszBasis_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ szaszBasis a k x := by
  rw [szaszBasis_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Evaluation of `szaszBasis` at `x = 0`. -/
@[simp, grind =]
lemma szaszBasis_zero_right (a : ℝ) (k : ℤ) :
    szaszBasis a k 0 = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk, hk.ne]
  · simp [szaszBasis_of_nonneg a le_rfl 0]
  · have hpos : 0 < k.toNat := Int.lt_toNat.mpr hk
    simp [szaszBasis_of_nonneg a hk.le 0, hk.ne', hpos.ne']

/-- The Szász basis functions form a Poisson partition of unity:
$\sum_{k=0}^\infty s_{a,k}(x) = 1$. -/
lemma hasSum_szaszBasis (a x : ℝ) : HasSum (fun k : ℕ ↦ szaszBasis a k x) 1 := by
  have hexp : HasSum (fun k : ℕ ↦ (a * x) ^ k / (k ! : ℝ)) (Real.exp (a * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * x)
  have hmul := hexp.mul_right (Real.exp (-a * x))
  have hprod : Real.exp (a * x) * Real.exp (-a * x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hprod] at hmul
  simpa only [szaszBasis_natCast] using hmul

/-- The infinite sum of `szaszBasis a k x` over `k : ℕ` equals `1`. -/
lemma tsum_szaszBasis (a x : ℝ) : ∑' k : ℕ, szaszBasis a k x = 1 :=
  (hasSum_szaszBasis a x).tsum_eq

/-- Derivative of `x ↦ szaszBasis a k x`:
$s_{a,k}'(x) = a (s_{a,k-1}(x) - s_{a,k}(x))$. -/
lemma hasDerivAt_szaszBasis (a : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (szaszBasis a k) (a * (szaszBasis a (k - 1) x - szaszBasis a k x)) x := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : k - 1 < 0 := by omega
    have hfun : szaszBasis a k = fun _ ↦ 0 := funext fun y ↦ szaszBasis_of_neg a hk y
    rw [szaszBasis_of_neg a hk1, szaszBasis_of_neg a hk, sub_self, mul_zero]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [hfun])
  · have hfun : szaszBasis a 0 = fun y ↦ Real.exp (-a * y) := by
      ext y
      simp [szaszBasis_of_nonneg a le_rfl y]
    have hder : HasDerivAt (fun y ↦ Real.exp (-a * y)) (Real.exp (-a * x) * (-a * 1)) x :=
      ((hasDerivAt_id x).const_mul (-a)).exp
    rw [szaszBasis_of_neg a (by omega), szaszBasis_of_nonneg a le_rfl x]
    simp only [Int.toNat_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    refine (hder.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [hfun])).congr_deriv ?_
    ring
  · set m : ℕ := k.toNat - 1
    have hkm : k = ((m + 1 : ℕ) : ℤ) := by
      have : 0 < k.toNat := Int.lt_toNat.mpr hk
      omega
    have hfun : szaszBasis a k =
        fun y ↦ ((a * y) ^ (m + 1) / ((m + 1)! : ℝ)) * Real.exp (-a * y) := by
      ext y
      rw [hkm, szaszBasis_natCast]
    have h1 : HasDerivAt (fun y ↦ (a * y) ^ (m + 1) / ((m + 1)! : ℝ))
        (((m + 1 : ℕ) : ℝ) * (a * x) ^ m * (a * 1) / ((m + 1)! : ℝ)) x :=
      (((hasDerivAt_id x).const_mul a).pow (m + 1)).div_const _
    have h2 : HasDerivAt (fun y ↦ Real.exp (-a * y)) (Real.exp (-a * x) * (-a * 1)) x :=
      ((hasDerivAt_id x).const_mul (-a)).exp
    have hder : HasDerivAt (szaszBasis a k)
        ((↑(m + 1) * (a * x) ^ m * (a * 1) / ↑(m + 1)!) * Real.exp (-a * x) +
          ((a * x) ^ (m + 1) / ↑(m + 1)!) * (Real.exp (-a * x) * (-a * 1))) x :=
      (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by rw [hfun]; rfl)
    refine hder.congr_deriv ?_
    have hksub : k - 1 = (m : ℤ) := by omega
    rw [hksub, szaszBasis_natCast, hkm, szaszBasis_natCast, Nat.factorial_succ]
    push_cast
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `x ↦ szaszBasis a k x`. -/
lemma contDiff_szaszBasis (a : ℝ) (k : ℤ) : ContDiff ℝ ⊤ (szaszBasis a k) := by
  by_cases hk : k < 0
  · have hfun : szaszBasis a k = fun _ ↦ 0 := funext fun y ↦ szaszBasis_of_neg a hk y
    rw [hfun]
    exact contDiff_const
  · have hfun : szaszBasis a k =
        fun y ↦ ((a * y) ^ k.toNat / (k.toNat ! : ℝ)) * Real.exp (-a * y) :=
      funext fun y ↦ szaszBasis_of_nonneg a (not_lt.mp hk) y
    rw [hfun]
    fun_prop

private lemma pascal_diff_sum (g : ℤ → ℝ) (m : ℕ) (j : ℤ) :
    ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * g (j - 1 - l) -
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * g (j - l) =
      ∑ l ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ (m + 1 - l) * ((m + 1).choose l : ℝ) * g (j - l) := by
  have h1 : ∑ l ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * g (j - 1 - l) =
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * g (j - (l + 1 : ℕ)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2
    omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero,
    Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, Nat.choose_self]
  have hcomb : ∑ l ∈ Finset.range m,
      ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * g (j - (l + 1 : ℕ)) -
        (-1 : ℝ) ^ (m - (l + 1)) * (m.choose (l + 1) : ℝ) * g (j - (l + 1 : ℕ))) =
      ∑ l ∈ Finset.range m,
        (-1 : ℝ) ^ (m + 1 - (l + 1)) * ((m + 1).choose (l + 1) : ℝ) * g (j - (l + 1 : ℕ)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : l < m := Finset.mem_range.mp hl
    have hm_sub : m - l = m - (l + 1) + 1 := by omega
    have hm1_sub : m + 1 - (l + 1) = m - l := by omega
    have hpow : (-1 : ℝ) ^ (m - l) = -((-1 : ℝ) ^ (m - (l + 1))) := by
      rw [hm_sub, pow_succ]
      ring
    have hch : ((m + 1).choose (l + 1) : ℝ) = (m.choose l : ℝ) + (m.choose (l + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m l
    rw [hm1_sub, hch, hpow]
    ring
  rw [Finset.sum_sub_distrib] at hcomb
  have hpow0 : -((-1 : ℝ) ^ m * g j) = (-1 : ℝ) ^ (m + 1) * g j := by
    rw [pow_succ]; ring
  have htail : g (j - ((m + 1 : ℕ) : ℤ)) = g (j - (m + 1 : ℕ)) := rfl
  linarith [hcomb, hpow0, htail]

/-- Higher derivative formula for `szaszBasis`:
$s_{a,k}^{(m)}(x) = a^m \sum_{\ell=0}^m (-1)^{m-\ell} \binom{m}{\ell} s_{a,k-\ell}(x)$. -/
theorem iteratedDeriv_szaszBasis (a : ℝ) (k : ℤ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (szaszBasis a k) x =
      a ^ m * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * szaszBasis a (k - l) x := by
  induction m generalizing k with
  | zero =>
    simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (szaszBasis a k) =
        fun y ↦ a * (szaszBasis a (k - 1) y - szaszBasis a k y) :=
      funext fun y ↦ (hasDerivAt_szaszBasis a k y).deriv
    rw [hderiv_eq]
    have hcd1 : ContDiffAt ℝ m (szaszBasis a (k - 1)) x :=
      (contDiff_szaszBasis a (k - 1)).contDiffAt.of_le le_top
    have hcd0 : ContDiffAt ℝ m (szaszBasis a k) x :=
      (contDiff_szaszBasis a k).contDiffAt.of_le le_top
    rw [iteratedDeriv_const_mul a (hcd1.sub hcd0), iteratedDeriv_fun_sub hcd1 hcd0]
    rw [ih (k - 1), ih k, ← mul_sub, ← mul_assoc, mul_comm a (a ^ m), ← pow_succ]
    congr 1
    exact pascal_diff_sum (fun j ↦ szaszBasis a j x) m k

private lemma integrableOn_exp_neg_mul_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ k) (Set.Ioi 0) := by
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((k + 1 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < k + 1)
  have hgam' : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k) (Set.Ioi 0) := by
    refine hgam.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ k) (Set.Ioi 0) := by
    have hmul := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦ Real.exp (-u) * u ^ k)
      0 ha).mpr (by simpa [mul_zero] using hgam')
    simpa [mul_zero] using hmul
  have heq : (fun t : ℝ ↦ Real.exp (-a * t) * t ^ k) =
      fun t : ℝ ↦ (a ^ k)⁻¹ * (Real.exp (-(a * t)) * (a * t) ^ k) := by
    ext t
    rw [mul_pow, neg_mul]
    have ha_ne : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
    field_simp
  rw [heq]
  exact hcomp.const_mul _

/-- Integrability on `(0, ∞)` of `t ↦ szaszBasis a m t * t ^ r` for `a > 0`. -/
lemma integrableOn_szaszBasis_mul_pow {a : ℝ} (ha : 0 < a) (m r : ℕ) :
    IntegrableOn (fun t ↦ szaszBasis a (m : ℤ) t * t ^ r) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ szaszBasis a (m : ℤ) t * t ^ r) =
      fun t : ℝ ↦ (a ^ m / (m ! : ℝ)) * (Real.exp (-a * t) * t ^ (m + r)) := by
    ext t
    rw [szaszBasis_natCast, mul_pow, pow_add]
    ring
  rw [heq]
  exact (integrableOn_exp_neg_mul_pow ha (m + r)).const_mul _

/-- Exact moment integral of `szaszBasis`:
$\int_0^\infty s_{a,m}(t)\, t^r\, dt = \frac{(m+r)!}{m!\, a^{r+1}}$ for $a > 0$. -/
theorem integral_szaszBasis_mul_pow {a : ℝ} (ha : 0 < a) (m r : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), szaszBasis a (m : ℤ) t * t ^ r =
      ((m + r)! : ℝ) / ((m ! : ℝ) * a ^ (r + 1)) := by
  have heq : (fun t : ℝ ↦ szaszBasis a (m : ℤ) t * t ^ r) =
      fun t : ℝ ↦ (a ^ m / (m ! : ℝ)) * (Real.exp (-a * t) * t ^ (m + r)) := by
    ext t
    rw [szaszBasis_natCast, mul_pow, pow_add]
    ring
  rw [heq, integral_const_mul]
  have hcomp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (m + r) =
      (a ^ (m + r))⁻¹ * (a⁻¹ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (m + r)) := by
    have h1 : (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (m + r)) =
        fun t : ℝ ↦ (a ^ (m + r))⁻¹ * (Real.exp (-(a * t)) * (a * t) ^ (m + r)) := by
      ext t
      rw [mul_pow, neg_mul]
      have ha_ne : a ^ (m + r) ≠ 0 := pow_ne_zero _ ha.ne'
      field_simp
    rw [h1, integral_const_mul,
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ (m + r)) 0 ha,
      mul_zero, smul_eq_mul]
  have hgam : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (m + r) = ((m + r)! : ℝ) := by
    have hG := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (m + r : ℕ) + 1)
    have hG' : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (((m + r : ℕ) : ℝ) + 1 - 1) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (m + r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [hG'] at hG
    rw [← hG, Real.Gamma_nat_eq_factorial]
  rw [hcomp, hgam]
  have ha_ne : a ≠ 0 := ha.ne'
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [pow_add, pow_succ]
  field_simp

private lemma szaszBasis_mul_exp_eq {a b : ℝ} (hab : a - b ≠ 0) (m : ℕ) (t : ℝ) :
    szaszBasis a (m : ℤ) t * Real.exp (b * t) =
      (a / (a - b)) ^ m * szaszBasis (a - b) (m : ℤ) t := by
  rw [szaszBasis_natCast, szaszBasis_natCast, div_pow, mul_pow, mul_pow]
  have hexp : Real.exp (-a * t) * Real.exp (b * t) = Real.exp (-(a - b) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    a ^ m * t ^ m / (m ! : ℝ) * Real.exp (-a * t) * Real.exp (b * t) =
        a ^ m * t ^ m / (m ! : ℝ) * Real.exp (-(a - b) * t) := by rw [← hexp]; ring
    _ = (a ^ m / (a - b) ^ m) * ((a - b) ^ m * t ^ m / (m ! : ℝ) * Real.exp (-(a - b) * t)) := by
        field_simp

/-- Integrability on `(0, ∞)` of `t ↦ szaszBasis a m t * Real.exp (b * t)` when `b < a`. -/
lemma integrableOn_szaszBasis_mul_exp {a b : ℝ} (hba : b < a) (m : ℕ) :
    IntegrableOn (fun t ↦ szaszBasis a (m : ℤ) t * Real.exp (b * t)) (Set.Ioi 0) := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have heq : (fun t ↦ (a / (a - b)) ^ m * (szaszBasis (a - b) (m : ℤ) t * t ^ 0)) =
      fun t ↦ szaszBasis a (m : ℤ) t * Real.exp (b * t) := by
    ext t
    rw [pow_zero, mul_one, szaszBasis_mul_exp_eq hab.ne' m t]
  rw [← heq]
  exact (integrableOn_szaszBasis_mul_pow hab m 0).const_mul _

/-- Exponential moment integral of `szaszBasis`:
$\int_0^\infty s_{a,m}(t)\, e^{bt}\, dt = \frac{(a/(a-b))^m}{a-b}$ for $b < a$. -/
theorem integral_szaszBasis_mul_exp {a b : ℝ} (hba : b < a) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), szaszBasis a (m : ℤ) t * Real.exp (b * t) =
      (a / (a - b)) ^ m / (a - b) := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have heq : (fun t ↦ szaszBasis a (m : ℤ) t * Real.exp (b * t)) =
      fun t ↦ (a / (a - b)) ^ m * szaszBasis (a - b) (m : ℤ) t :=
    funext (szaszBasis_mul_exp_eq hab.ne' m)
  rw [heq, integral_const_mul]
  have hint := integral_szaszBasis_mul_pow hab m 0
  simp only [pow_zero, mul_one, add_zero] at hint
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hint, pow_one, div_mul_cancel_left₀ hm_ne, div_eq_mul_inv]
  ring

/-- Exponential rescaling identity for `szaszBasis`:
$s_{a,k}(x) \left(\frac{a}{a-b}\right)^{k_+} = e^{\frac{ba}{a-b}x} s_{a^2/(a-b),k}(x)$
for $a \ne b$. -/
theorem szaszBasis_mul_div_sub_eq {a b : ℝ} (hab : a ≠ b) (k : ℤ) (x : ℝ) :
    szaszBasis a k x * (a / (a - b)) ^ k.toNat =
      Real.exp (b * a / (a - b) * x) * szaszBasis (a ^ 2 / (a - b)) k x := by
  by_cases hk : k < 0
  · simp [hk]
  · have hk0 : 0 ≤ k := not_lt.mp hk
    rw [szaszBasis_of_nonneg a hk0 x, szaszBasis_of_nonneg (a ^ 2 / (a - b)) hk0 x]
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hexp : Real.exp (-a * x) =
        Real.exp (b * a / (a - b) * x) * Real.exp (-(a ^ 2 / (a - b)) * x) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hexp, mul_pow, mul_pow, div_pow, div_pow, ← pow_mul]
    have hpow_sq : a ^ (2 * k.toNat) = a ^ k.toNat * a ^ k.toNat := by
      rw [two_mul, pow_add]
    rw [hpow_sq]
    ring

/-- Integrability on `(0, ∞)` of `t ↦ szaszBasis a k t * f t` whenever `f ∈ E_A` and `A < a`. -/
theorem integrableOn_szaszBasis_mul_of_memExpGrowthClass {a A : ℝ} (hAa : A < a) (k : ℤ)
    {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    IntegrableOn (fun t ↦ szaszBasis a k t * f t) (Set.Ioi 0) := by
  by_cases hk : k < 0
  · have hzero : (fun t ↦ szaszBasis a k t * f t) = 0 := by
      ext t
      simp [hk]
    rw [hzero]
    exact integrableOn_zero
  · have hk0 : 0 ≤ k := not_lt.mp hk
    have ha_pos : 0 < a := lt_of_le_of_lt hf.1 hAa
    obtain ⟨K, hK, hbound⟩ := hf.2.2
    have hdom : IntegrableOn (fun t ↦ K * (szaszBasis a (k.toNat : ℤ) t * Real.exp (A * t)))
        (Set.Ioi 0) :=
      (integrableOn_szaszBasis_mul_exp hAa k.toNat).const_mul K
    have haes : AEStronglyMeasurable (fun t ↦ szaszBasis a k t * f t)
        (volume.restrict (Set.Ioi 0)) := by
      have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
        (hf.2.1.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
      have hs_meas : AEStronglyMeasurable (szaszBasis a k) (volume.restrict (Set.Ioi 0)) := by
        rw [show szaszBasis a k = fun t ↦ ((a * t) ^ k.toNat / (k.toNat ! : ℝ)) * Real.exp (-a * t)
            from funext fun t ↦ szaszBasis_of_nonneg a hk0 t]
        exact (by fun_prop : Continuous fun t ↦
          ((a * t) ^ k.toNat / (k.toNat ! : ℝ)) * Real.exp (-a * t)).aestronglyMeasurable
      exact hs_meas.mul hf_meas
    refine hdom.mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ∈ Set.Ici (0 : ℝ) := Ioi_subset_Ici_self ht
    have hsb : 0 ≤ szaszBasis a k t := szaszBasis_nonneg ha_pos.le k ht0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb]
    calc
      szaszBasis a k t * |f t| ≤ szaszBasis a k t * (K * Real.exp (A * t)) := by
          gcongr; exact hbound t ht0
      _ = K * (szaszBasis a (k.toNat : ℤ) t * Real.exp (A * t)) := by
          rw [szaszBasis_natCast, szaszBasis_of_nonneg a hk0 t]; ring

end SzaszBasis

section SzaszOp

/-- The generalized Szász-Mirakjan-Durrmeyer operator $S_{n,j}$ ($j \in \mathbb{Z}$):
$$(S_{n,j}f)(x) = f(0) \sum_{k=0}^{j-1} s_{n,k}(x) +
\sum_{m=0}^\infty s_{n,m+j}(x)\, n \int_0^\infty s_{n,m}(t) f(t)\, dt.$$ -/
noncomputable def szaszOp (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f 0 * (∑ k ∈ Finset.range j.toNat, szaszBasis n k x) +
    ∑' m : ℕ, szaszBasis n (m + j) x * (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t)

/-- Unfolding identity for `szaszOp`. -/
lemma szaszOp_def (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    szaszOp n j f x =
      f 0 * (∑ k ∈ Finset.range j.toNat, szaszBasis n k x) +
        ∑' m : ℕ, szaszBasis n (m + j) x * (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t) :=
  rfl

private lemma tsum_nat_add_eq_tsum_of_zero {g : ℕ → ℝ} (r : ℕ) (hg : ∀ m < r, g m = 0) :
    ∑' m : ℕ, g (m + r) = ∑' m : ℕ, g m := by
  by_cases hsum : Summable g
  · have hsplit := hsum.sum_add_tsum_nat_add r
    have hzero : ∑ i ∈ Finset.range r, g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hg i (Finset.mem_range.mp hi)
    rw [hzero, zero_add] at hsplit
    exact hsplit
  · have hsum' : ¬ Summable (fun m ↦ g (m + r)) := fun h ↦ hsum ((summable_nat_add_iff r).mp h)
    rw [tsum_eq_zero_of_not_summable hsum', tsum_eq_zero_of_not_summable hsum]

/-- Equivalent representation of `szaszOp` writing the infinite series first with unshifted basis
$s_{n,k}(x)$ and shifted integral weight $s_{n,k-j}(t)$. -/
theorem szaszOp_eq_tsum_add (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    szaszOp n j f x =
      (∑' k : ℕ, szaszBasis n (k : ℤ) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n ((k : ℤ) - j) t * f t)) +
        f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis n (k : ℤ) x := by
  rw [szaszOp_def, add_comm]
  congr 1
  set g : ℤ → ℝ :=
    fun k ↦ szaszBasis n k x * (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (k - j) t * f t)
  have hlhs : (fun m : ℕ ↦ szaszBasis n (m + j) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t)) = fun m : ℕ ↦ g ((m : ℤ) + j) := by
    ext m
    simp only [g, add_sub_cancel_right]
  rw [hlhs]
  by_cases hj : j ≤ 0
  · set r : ℕ := (-j).toNat
    have hzero : ∀ m < r, g ((m : ℤ) + j) = 0 := by
      intro m hm
      have hm_neg : (m : ℤ) + j < 0 := by omega
      simp [g, szaszBasis_of_neg n hm_neg x]
    rw [← tsum_nat_add_eq_tsum_of_zero r hzero]
    refine tsum_congr fun k ↦ ?_
    congr 1; omega
  · set r : ℕ := j.toNat
    have hzero : ∀ k < r, g (k : ℤ) = 0 := by
      intro k hk
      have hk_neg : (k : ℤ) - j < 0 := by omega
      simp [g, szaszBasis_of_neg n hk_neg]
    rw [← tsum_nat_add_eq_tsum_of_zero r hzero]
    refine tsum_congr fun m ↦ ?_
    congr 1; omega

/-- Representation of `szaszOp` for nonpositive index `j ≤ 0`:
$$(S_{n,j}f)(x) = \sum_{k=0}^\infty s_{n,k}(x)\, n \int_0^\infty s_{n,k-j}(t) f(t)\, dt.$$ -/
theorem szaszOp_of_nonpos {n : ℝ} {j : ℤ} (hj : j ≤ 0) (f : ℝ → ℝ) (x : ℝ) :
    szaszOp n j f x =
      ∑' k : ℕ, szaszBasis n (k : ℤ) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n ((k : ℤ) - j) t * f t) := by
  rw [szaszOp_eq_tsum_add]
  have hj0 : j.toNat = 0 := Int.toNat_of_nonpos hj
  simp [hj0]

/-- Boundary evaluation at `x = 0` for `1 ≤ j`: $(S_{n,j} f)(0) = f(0)$. -/
theorem szaszOp_zero_of_one_le (n : ℝ) {j : ℤ} (hj : 1 ≤ j) (f : ℝ → ℝ) :
    szaszOp n j f 0 = f 0 := by
  rw [szaszOp_def]
  have hjpos : 0 < j.toNat := Int.lt_toNat.mpr (by omega)
  have hsum : ∑ k ∈ Finset.range j.toNat, szaszBasis n k 0 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [hk0]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hjpos) hnot
  have htsum : ∑' m : ℕ, szaszBasis n (m + j) 0 *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t) = 0 := by
    have hzero : ∀ m : ℕ, szaszBasis n (m + j) 0 *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t) = 0 := fun m ↦ by
      have hne : (m : ℤ) + j ≠ 0 := by omega
      simp [szaszBasis_zero_right, hne]
    rw [tsum_congr hzero, tsum_zero]
  rw [hsum, htsum, mul_one, add_zero]

/-- Boundary evaluation at `x = 0` for `j ≤ 0`:
$$(S_{n,j} f)(0) = n \int_0^\infty s_{n,-j}(t) f(t)\, dt.$$ -/
theorem szaszOp_zero_of_nonpos (n : ℝ) {j : ℤ} (hj : j ≤ 0) (f : ℝ → ℝ) :
    szaszOp n j f 0 = n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * f t := by
  rw [szaszOp_of_nonpos hj f 0]
  have heq : (fun k : ℕ ↦ szaszBasis n (k : ℤ) 0 *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n ((k : ℤ) - j) t * f t)) =
      fun k : ℕ ↦ if k = 0 then n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (-j) t * f t else 0 := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [szaszBasis_zero_right, hk]
  rw [heq, tsum_ite_eq]

/-- Congruence of `szaszOp` on `[0, ∞)`. -/
theorem szaszOp_congr {n : ℝ} {j : ℤ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) (x : ℝ) :
    szaszOp n j f x = szaszOp n j g x := by
  rw [szaszOp_def, szaszOp_def, hfg (Set.self_mem_Ici)]
  congr 1
  refine tsum_congr fun m ↦ ?_
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [hfg (Ioi_subset_Ici_self ht)]

private lemma abs_integral_szaszBasis_mul_le {n A K : ℝ} (hA : 0 ≤ A) (hAn : A < n) {f : ℝ → ℝ}
    (hf_int : ∀ m : ℕ, IntegrableOn (fun t ↦ szaszBasis n (m : ℤ) t * f t) (Set.Ioi 0))
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t)) (m : ℕ) :
    |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| ≤ K * (n / (n - A)) ^ (m + 1) := by
  have hn_pos : 0 < n := lt_of_le_of_lt hA hAn
  have hnorm : |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| ≤
      ∫ t in Set.Ioi (0 : ℝ), K * (szaszBasis n (m : ℤ) t * Real.exp (A * t)) := by
    calc
      |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| =
          ‖∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖szaszBasis n (m : ℤ) t * f t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), K * (szaszBasis n (m : ℤ) t * Real.exp (A * t)) := by
          refine setIntegral_mono_on (hf_int m).norm
            ((integrableOn_szaszBasis_mul_exp hAn m).const_mul K) measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : t ∈ Set.Ici (0 : ℝ) := Ioi_subset_Ici_self ht
          have hsb : 0 ≤ szaszBasis n (m : ℤ) t := szaszBasis_nonneg hn_pos.le m ht0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb]
          calc
            szaszBasis n (m : ℤ) t * |f t| ≤ szaszBasis n (m : ℤ) t * (K * Real.exp (A * t)) := by
                gcongr; exact hbound t ht0
            _ = K * (szaszBasis n (m : ℤ) t * Real.exp (A * t)) := by ring
  rw [integral_const_mul, integral_szaszBasis_mul_exp hAn m] at hnorm
  rw [abs_mul, abs_of_pos hn_pos]
  calc
    n * |∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t| ≤
        n * (K * ((n / (n - A)) ^ m / (n - A))) := by gcongr
    _ = K * (n / (n - A)) ^ (m + 1) := by rw [pow_succ]; ring

private lemma summable_szaszOp_majorant {n A K M : ℝ} (l : ℤ) :
    Summable fun m : ℕ ↦
      if (m : ℤ) + l < 0 then 0 else
        K * (n / (n - A)) ^ (l.natAbs + 1) * Real.exp (n * M) *
          (((n / (n - A)) * n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ)) := by
  set R : ℝ := n / (n - A)
  set C : ℝ := K * R ^ (l.natAbs + 1) * Real.exp (n * M)
  have hsum_exp : Summable fun k : ℕ ↦ C * ((R * n * M) ^ k / (k ! : ℝ)) :=
    (Real.summable_pow_div_factorial (R * n * M)).const_smul C
  by_cases hl : 0 ≤ l
  · have hfun : (fun m : ℕ ↦ if (m : ℤ) + l < 0 then 0 else
        C * ((R * n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ))) =
        fun m : ℕ ↦ C * ((R * n * M) ^ (m + l.toNat) / ((m + l.toNat)! : ℝ)) := by
      ext m
      have hnonneg : ¬ ((m : ℤ) + l < 0) := by omega
      have hto : (m + l).toNat = m + l.toNat := by omega
      simp [hnonneg, hto]
    rw [hfun]
    exact hsum_exp.comp_injective (add_left_injective l.toNat)
  · set r : ℕ := (-l).toNat
    have hr : (r : ℤ) = -l := by omega
    rw [← summable_nat_add_iff r]
    have hfun : (fun m : ℕ ↦ if ((m + r : ℕ) : ℤ) + l < 0 then 0 else
        C * ((R * n * M) ^ (((m + r : ℕ) : ℤ) + l).toNat /
          ((((m + r : ℕ) : ℤ) + l).toNat ! : ℝ))) =
        fun m : ℕ ↦ C * ((R * n * M) ^ m / (m ! : ℝ)) := by
      ext m
      have hto : (((m + r : ℕ) : ℤ) + l).toNat = m := by omega
      rw [hto]
      push_cast
      rw [hr]
      simp
    rw [hfun]
    exact hsum_exp

private lemma norm_szaszOp_term_le {n A K M : ℝ} (hA : 0 ≤ A) (hAn : A < n) {f : ℝ → ℝ}
    (hf_int : ∀ m : ℕ, IntegrableOn (fun t ↦ szaszBasis n (m : ℤ) t * f t) (Set.Ioi 0))
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f t| ≤ K * Real.exp (A * t)) (l : ℤ) {y : ℝ}
    (hy : |y| ≤ M) (m : ℕ) :
    ‖szaszBasis n (m + l) y * (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t)‖ ≤
      if (m : ℤ) + l < 0 then 0 else
        K * (n / (n - A)) ^ (l.natAbs + 1) * Real.exp (n * M) *
          (((n / (n - A)) * n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ)) := by
  have hn_pos : 0 < n := lt_of_le_of_lt hA hAn
  have hnA_pos : 0 < n - A := sub_pos.mpr hAn
  have hR1 : 1 ≤ n / (n - A) := (one_le_div hnA_pos).mpr (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg y).trans hy
  by_cases hml : (m : ℤ) + l < 0
  · simp [hml]
  · have hml0 : 0 ≤ (m : ℤ) + l := not_lt.mp hml
    simp only [hml, ↓reduceIte, Real.norm_eq_abs]
    rw [abs_mul]
    have hsb_abs : |szaszBasis n (m + l) y| ≤
        ((n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ)) * Real.exp (n * M) := by
      rw [szaszBasis_of_nonneg n hml0 y, abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_pos hn_pos, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have hpow_le : (n * |y|) ^ (m + l).toNat ≤ (n * M) ^ (m + l).toNat := by gcongr
      have hexp_le : Real.exp (-n * y) ≤ Real.exp (n * M) := by
        apply Real.exp_le_exp.mpr
        calc
          -n * y ≤ |-n * y| := le_abs_self _
          _ = n * |y| := by rw [abs_mul, abs_neg, abs_of_pos hn_pos]
          _ ≤ n * M := by gcongr
      gcongr
    have hint_abs := abs_integral_szaszBasis_mul_le hA hAn hf_int hbound m
    have hR_pow : (n / (n - A)) ^ (m + 1) ≤
        (n / (n - A)) ^ (l.natAbs + 1) * (n / (n - A)) ^ (m + l).toNat := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hR1 (by omega)
    have hK0 : 0 ≤ K := by
      have h0 := (abs_nonneg (f 0)).trans (hbound 0 Set.self_mem_Ici)
      simpa using h0
    calc
      |szaszBasis n (m + l) y| * |n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t| ≤
          (((n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ)) * Real.exp (n * M)) *
            (K * (n / (n - A)) ^ (m + 1)) := by gcongr
      _ ≤ (((n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ)) * Real.exp (n * M)) *
            (K * ((n / (n - A)) ^ (l.natAbs + 1) * (n / (n - A)) ^ (m + l).toNat)) := by gcongr
      _ = K * (n / (n - A)) ^ (l.natAbs + 1) * Real.exp (n * M) *
            (((n / (n - A)) * n * M) ^ (m + l).toNat / ((m + l).toNat ! : ℝ)) := by
          rw [mul_pow, mul_pow]
          ring

/-- Summability of the infinite series defining `szaszOp n j f x` whenever `f ∈ E_A` and
`A < n`. -/
theorem summable_szaszOp {n A : ℝ} (hAn : A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (x : ℝ) :
    Summable fun m : ℕ ↦
      szaszBasis n (m + j) x * (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t) := by
  obtain ⟨K, _, hbound⟩ := hf.2.2
  have hf_int : ∀ m : ℕ, IntegrableOn (fun t ↦ szaszBasis n (m : ℤ) t * f t) (Set.Ioi 0) :=
    fun m ↦ integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn m hf
  exact .of_norm_bounded (summable_szaszOp_majorant j) fun m ↦
    norm_szaszOp_term_le hf.1 hAn hf_int hbound j le_rfl m

/-- Additivity of `szaszOp` on `E_A` for `A < n`. -/
theorem szaszOp_add {n A : ℝ} (hAn : A < n) (j : ℤ) {f g : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (hg : MemExpGrowthClass A g) (x : ℝ) :
    szaszOp n j (f + g) x = szaszOp n j f x + szaszOp n j g x := by
  have hsum_f := summable_szaszOp hAn j hf x
  have hsum_g := summable_szaszOp hAn j hg x
  have htsum : (∑' m : ℕ, szaszBasis n (m + j) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * (f + g) t)) =
      (∑' m : ℕ, szaszBasis n (m + j) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t)) +
      (∑' m : ℕ, szaszBasis n (m + j) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * g t)) := by
    rw [← hsum_f.tsum_add hsum_g]
    refine tsum_congr fun m ↦ ?_
    have hmul_add : (fun t ↦ szaszBasis n (m : ℤ) t * (f + g) t) =
        fun t ↦ szaszBasis n (m : ℤ) t * f t + szaszBasis n (m : ℤ) t * g t := by
      ext t; simp [mul_add]
    rw [hmul_add, integral_add
      (integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn m hf)
      (integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn m hg)]
    ring
  rw [szaszOp_def, szaszOp_def, szaszOp_def, htsum]
  simp only [Pi.add_apply]
  ring

/-- Homogeneous scaling of `szaszOp`: `S_{n,j}(c • f) = c * S_{n,j} f`. -/
theorem szaszOp_smul (n : ℝ) (j : ℤ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    szaszOp n j (c • f) x = c * szaszOp n j f x := by
  rw [szaszOp_def, szaszOp_def]
  have htsum : (∑' m : ℕ, szaszBasis n (m + j) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * (c • f) t)) =
      c * ∑' m : ℕ, szaszBasis n (m + j) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hfun : (fun t ↦ szaszBasis n (m : ℤ) t * (c • f) t) =
        fun t ↦ c * (szaszBasis n (m : ℤ) t * f t) := by
      ext t; simp [smul_eq_mul]; ring
    rw [hfun, integral_const_mul]
    ring
  rw [htsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation property for `szaszOp`. -/
theorem szaszOp_neg (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    szaszOp n j (-f) x = -szaszOp n j f x := by
  simpa using szaszOp_smul n j (-1) f x

/-- Subtraction property for `szaszOp` on `E_A` for `A < n`. -/
theorem szaszOp_sub {n A : ℝ} (hAn : A < n) (j : ℤ) {f g : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (hg : MemExpGrowthClass A g) (x : ℝ) :
    szaszOp n j (f - g) x = szaszOp n j f x - szaszOp n j g x := by
  rw [sub_eq_add_neg, szaszOp_add hAn j hf hg.neg, szaszOp_neg, sub_eq_add_neg]

/-- Positivity of `szaszOp`: if `0 ≤ n`, `0 ≤ x`, and `f ≥ 0` on `[0, ∞)`, then `(S_{n,j} f)(x) ≥
0`. -/
theorem szaszOp_nonneg {n : ℝ} (hn : 0 ≤ n) (j : ℤ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ szaszOp n j f x := by
  rw [szaszOp_def]
  have h1 : 0 ≤ f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis n k x :=
    mul_nonneg (hf 0 Set.self_mem_Ici)
      (Finset.sum_nonneg fun k _ ↦ szaszBasis_nonneg hn k hx)
  have h2 : 0 ≤ ∑' m : ℕ, szaszBasis n (m + j) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * f t) := by
    refine tsum_nonneg fun m ↦ mul_nonneg (szaszBasis_nonneg hn (m + j) hx) ?_
    refine mul_nonneg hn (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
    exact mul_nonneg (szaszBasis_nonneg hn m (Ioi_subset_Ici_self ht))
      (hf t (Ioi_subset_Ici_self ht))
  exact add_nonneg h1 h2

/-- Monotonicity of `szaszOp` on `E_A` for `A < n`. -/
theorem szaszOp_mono {n A : ℝ} (hAn : A < n) (j : ℤ) {f g : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (hg : MemExpGrowthClass A g)
    (hfg : ∀ t ∈ Set.Ici (0 : ℝ), f t ≤ g t) {x : ℝ} (hx : 0 ≤ x) :
    szaszOp n j f x ≤ szaszOp n j g x := by
  have hn : 0 ≤ n := le_of_lt (lt_of_le_of_lt hf.1 hAn)
  have hnonneg : 0 ≤ szaszOp n j (g - f) x :=
    szaszOp_nonneg hn j (fun t ht ↦ sub_nonneg.mpr (hfg t ht)) hx
  rw [szaszOp_sub hAn j hg hf] at hnonneg
  linarith

/-- Triangle-inequality bound for `szaszOp` on `E_A` for `A < n`. -/
theorem abs_szaszOp_le {n A : ℝ} (hAn : A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) {x : ℝ} (hx : 0 ≤ x) :
    |szaszOp n j f x| ≤ szaszOp n j (fun t ↦ |f t|) x := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hle := szaszOp_mono hAn j hf.abs.neg hf (fun t _ ↦ neg_abs_le (f t)) hx
    rw [szaszOp_neg] at hle
    exact hle
  · exact szaszOp_mono hAn j hf hf.abs (fun t _ ↦ le_abs_self (f t)) hx

end SzaszOp

section PreservationAndSmoothness

/-- Constant preservation: `(S_{n,j} c)(x) = c` for `n > 0`. -/
theorem szaszOp_const {n : ℝ} (hn : 0 < n) (j : ℤ) (c x : ℝ) :
    szaszOp n j (fun _ ↦ c) x = c := by
  have hint : ∀ m : ℕ, n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * c = c := by
    intro m
    have h0 := integral_szaszBasis_mul_pow hn m 0
    simp only [pow_zero, mul_one, add_zero] at h0
    rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))] at h0
    have heq : (fun t : ℝ ↦ szaszBasis n (m : ℤ) t * c) = fun t ↦ c * szaszBasis n (m : ℤ) t := by
      ext t; ring
    rw [heq, integral_const_mul, h0, pow_one]
    field_simp
  rw [szaszOp_def]
  have htsum : (∑' m : ℕ, szaszBasis n (m + j) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * c)) =
      c * ∑' m : ℕ, szaszBasis n (m + j) x := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [hint m, mul_comm]
  rw [htsum, ← mul_add]
  suffices hsum : (∑ k ∈ Finset.range j.toNat, szaszBasis n k x) +
      ∑' m : ℕ, szaszBasis n (m + j) x = 1 by
    rw [hsum, mul_one]
  by_cases hj : j ≤ 0
  · have hj0 : j.toNat = 0 := Int.toNat_of_nonpos hj
    rw [hj0, Finset.range_zero, Finset.sum_empty, zero_add]
    set r : ℕ := (-j).toNat
    have hzero : ∀ m < r, szaszBasis n ((m : ℤ) + j) x = 0 := fun m hm ↦
      szaszBasis_of_neg n (by omega) x
    rw [← tsum_nat_add_eq_tsum_of_zero r hzero]
    have hsimp : (fun k : ℕ ↦ szaszBasis n (((k + r : ℕ) : ℤ) + j) x) =
        fun k : ℕ ↦ szaszBasis n (k : ℤ) x := by
      ext k; congr 1; omega
    rw [hsimp, tsum_szaszBasis]
  · have hj0 : 0 ≤ j := le_of_not_ge hj
    have hsimp : (fun m : ℕ ↦ szaszBasis n ((m : ℤ) + j) x) =
        fun m : ℕ ↦ szaszBasis n ((m + j.toNat : ℕ) : ℤ) x := by
      ext m; congr 1; omega
    rw [hsimp, (hasSum_szaszBasis n x).summable.sum_add_tsum_nat_add j.toNat, tsum_szaszBasis]

/-- Preservation of $e_0 = 1$: `(S_{n,j} 1)(x) = 1` for `n > 0`. -/
theorem szaszOp_one {n : ℝ} (hn : 0 < n) (j : ℤ) (x : ℝ) :
    szaszOp n j (fun _ ↦ 1) x = 1 :=
  szaszOp_const hn j 1 x

/-- Preservation of the monomial $e_j(t) = t^j$ for $j \ge 1$ and $n > 0$:
$(S_{n,j} e_j)(x) = x^j$. -/
theorem szaszOp_pow_self {n : ℝ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (x : ℝ) :
    szaszOp n j (fun t ↦ t ^ j.toNat) x = x ^ j.toNat := by
  have hjpos : 0 < j.toNat := Int.lt_toNat.mpr (by omega)
  rw [szaszOp_def, zero_pow hjpos.ne', zero_mul, zero_add]
  have hterm : (fun m : ℕ ↦ szaszBasis n (m + j) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * t ^ j.toNat)) =
      fun m : ℕ ↦ x ^ j.toNat * szaszBasis n m x := by
    ext m
    rw [integral_szaszBasis_mul_pow hn m j.toNat]
    have hmj : 0 ≤ (m : ℤ) + j := by omega
    have hto : ((m : ℤ) + j).toNat = m + j.toNat := by omega
    rw [szaszBasis_of_nonneg n hmj x, hto, szaszBasis_natCast, mul_pow, mul_pow, pow_add, pow_add]
    have hn_ne : n ≠ 0 := hn.ne'
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmj_ne : ((m + j.toNat)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ]
    field_simp
  rw [hterm, tsum_mul_left, tsum_szaszBasis, mul_one]

/-- First derivative of `szaszOp n j f`:
$(S_{n,j} f)'(x) = n \bigl((S_{n,j-1} f)(x) - (S_{n,j} f)(x)\bigr)$ whenever `f ∈ E_A` and
`A < n`. -/
theorem hasDerivAt_szaszOp {n A : ℝ} (hAn : A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (x : ℝ) :
    HasDerivAt (szaszOp n j f) (n * (szaszOp n (j - 1) f x - szaszOp n j f x)) x := by
  obtain ⟨K, _, hbound⟩ := hf.2.2
  have hf_int : ∀ m : ℕ, IntegrableOn (fun t ↦ szaszBasis n (m : ℤ) t * f t) (Set.Ioi 0) :=
    fun m ↦ integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn m hf
  set I : ℕ → ℝ := fun m ↦ n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t
  set M : ℝ := |x| + 1
  set R : ℝ := n / (n - A)
  set C₁ : ℝ := K * R ^ ((j - 1).natAbs + 1) * Real.exp (n * M)
  set C₂ : ℝ := K * R ^ (j.natAbs + 1) * Real.exp (n * M)
  set u : ℕ → ℝ := fun m ↦ |n| *
    ((if (m : ℤ) + (j - 1) < 0 then 0 else
        C₁ * ((R * n * M) ^ (m + (j - 1)).toNat / ((m + (j - 1)).toNat ! : ℝ))) +
      (if (m : ℤ) + j < 0 then 0 else
        C₂ * ((R * n * M) ^ (m + j).toNat / ((m + j).toNat ! : ℝ))))
  have hu : Summable u :=
    ((summable_szaszOp_majorant (j - 1)).add (summable_szaszOp_majorant j)).const_smul |n|
  have htsum_der : HasDerivAt
      (fun z ↦ ∑' m : ℕ, szaszBasis n (m + j) z * I m)
      (∑' m : ℕ, n * (szaszBasis n (m + (j - 1)) x - szaszBasis n (m + j) x) * I m) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (m : ℕ) z ↦ szaszBasis n ((m : ℤ) + j) z * I m)
      (g' := fun (m : ℕ) y ↦ n * (szaszBasis n ((m : ℤ) + (j - 1)) y -
        szaszBasis n ((m : ℤ) + j) y) * I m)
      hu Metric.isOpen_ball (convex_ball x 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self zero_lt_one) (summable_szaszOp hAn j hf x)
      (Metric.mem_ball_self zero_lt_one)
    · intro m y _
      have hd := (hasDerivAt_szaszBasis n (m + j) y).mul_const (I m)
      refine hd.congr_deriv ?_
      have hidx : (m : ℤ) + j - 1 = (m : ℤ) + (j - 1) := by omega
      rw [hidx]
    · intro m y hy
      have hyM : |y| ≤ M := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        calc
          |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := by linarith
          _ = M := add_comm 1 |x|
      have hnb := norm_szaszOp_term_le hf.1 hAn hf_int hbound (j - 1) hyM m
      have hnb0 := norm_szaszOp_term_le hf.1 hAn hf_int hbound j hyM m
      rw [Real.norm_eq_abs] at hnb hnb0 ⊢
      have htri : |n * (szaszBasis n (m + (j - 1)) y - szaszBasis n (m + j) y) * I m| ≤
          |n| * (|szaszBasis n (m + (j - 1)) y * I m| + |szaszBasis n (m + j) y * I m|) := by
        calc
          |n * (szaszBasis n (m + (j - 1)) y - szaszBasis n (m + j) y) * I m| =
              |n| * |szaszBasis n (m + (j - 1)) y * I m - szaszBasis n (m + j) y * I m| := by
            rw [← abs_mul]; congr 1; ring
          _ ≤ |n| * (|szaszBasis n (m + (j - 1)) y * I m| + |szaszBasis n (m + j) y * I m|) := by
            gcongr; exact abs_sub _ _
      refine htri.trans ?_
      dsimp only [u]
      exact mul_le_mul_of_nonneg_left (add_le_add hnb hnb0) (abs_nonneg n)
  have hfin_der : HasDerivAt
      (fun z ↦ f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis n k z)
      (f 0 * ∑ k ∈ Finset.range j.toNat,
        n * (szaszBasis n ((k : ℤ) - 1) x - szaszBasis n (k : ℤ) x)) x :=
    (HasDerivAt.fun_sum (u := Finset.range j.toNat)
      fun (k : ℕ) _ ↦ hasDerivAt_szaszBasis n (k : ℤ) x).const_mul (f 0)
  have htot : HasDerivAt (szaszOp n j f)
      (f 0 * ∑ k ∈ Finset.range j.toNat,
          n * (szaszBasis n ((k : ℤ) - 1) x - szaszBasis n (k : ℤ) x) +
        ∑' m : ℕ, n * (szaszBasis n (m + (j - 1)) x - szaszBasis n (m + j) x) * I m) x :=
    hfin_der.fun_add htsum_der
  refine htot.congr_deriv ?_
  have htsum_eq : (∑' m : ℕ, n * (szaszBasis n (m + (j - 1)) x - szaszBasis n (m + j) x) * I m) =
      n * ((∑' m : ℕ, szaszBasis n (m + (j - 1)) x * I m) -
        ∑' m : ℕ, szaszBasis n (m + j) x * I m) := by
    have hsub := (summable_szaszOp hAn (j - 1) hf x).tsum_sub (summable_szaszOp hAn j hf x)
    have harg : (fun m : ℕ ↦ n * (szaszBasis n (m + (j - 1)) x - szaszBasis n (m + j) x) * I m) =
        fun m : ℕ ↦ n * (szaszBasis n (m + (j - 1)) x * I m - szaszBasis n (m + j) x * I m) := by
      ext m; ring
    rw [harg, tsum_mul_left, hsub]
  have hfin_eq : f 0 * ∑ k ∈ Finset.range j.toNat, n * (szaszBasis n (k - 1) x - szaszBasis n k x) =
      n * (f 0 * ∑ k ∈ Finset.range (j - 1).toNat, szaszBasis n k x -
        f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis n k x) := by
    by_cases hj1 : 1 ≤ j
    · have hjto : j.toNat = (j - 1).toNat + 1 := by omega
      have htel : ∑ k ∈ Finset.range ((j - 1).toNat + 1),
          (szaszBasis n ((k : ℤ) - 1) x - szaszBasis n (k : ℤ) x) =
          -szaszBasis n ((j - 1).toNat : ℤ) x := by
        induction (j - 1).toNat with
        | zero =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Int.ofNat_zero,
            zero_sub, szaszBasis_of_neg n (by norm_num : (-1 : ℤ) < 0) x, zero_sub]
        | succ r ih =>
          have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
          rw [Finset.sum_range_succ, ih, hsub]
          ring
      have hdiff : ∑ k ∈ Finset.range (j - 1).toNat, szaszBasis n (k : ℤ) x -
          ∑ k ∈ Finset.range ((j - 1).toNat + 1), szaszBasis n (k : ℤ) x =
          -szaszBasis n ((j - 1).toNat : ℤ) x := by
        rw [Finset.sum_range_succ]; ring
      rw [← Finset.mul_sum, hjto, htel, ← mul_sub, hdiff]
      ring
    · have hj0 : j ≤ 0 := by omega
      simp [Int.toNat_of_nonpos hj0, Int.toNat_of_nonpos (by omega : j - 1 ≤ 0)]
  rw [htsum_eq, hfin_eq, szaszOp_def, szaszOp_def]
  ring

/-- Infinite differentiability / real analyticity (`ContDiff ℝ ⊤`) of `szaszOp n j f` whenever
`f ∈ E_A` and `A < n`. -/
theorem contDiff_szaszOp {n A : ℝ} (hAn : A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) : ContDiff ℝ ⊤ (szaszOp n j f) := by
  obtain ⟨K, _, hbound⟩ := hf.2.2
  have hn_pos : 0 < n := lt_of_le_of_lt hf.1 hAn
  have hnA_pos : 0 < n - A := sub_pos.mpr hAn
  have hR1 : 1 ≤ n / (n - A) := (one_le_div hnA_pos).mpr (by linarith [hf.1])
  have hf_int : ∀ m : ℕ, IntegrableOn (fun t ↦ szaszBasis n (m : ℤ) t * f t) (Set.Ioi 0) :=
    fun m ↦ integrableOn_szaszBasis_mul_of_memExpGrowthClass hAn m hf
  set I : ℕ → ℝ := fun m ↦ n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n (m : ℤ) t * f t
  set c : ℕ → ℝ := fun k ↦ if (k : ℤ) < j then 0 else n ^ k * I (k - j).toNat / (k ! : ℝ)
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r ↦ ?_
    set R : ℝ := n / (n - A)
    set C : ℝ := K * R ^ (j.natAbs + 1)
    have hmaj : Summable fun k : ℕ ↦ C * ((R * n * (r : ℝ)) ^ k / (k ! : ℝ)) :=
      (Real.summable_pow_div_factorial (R * n * (r : ℝ))).const_smul C
    refine .of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.2 k))
      (fun k ↦ ?_) hmaj
    rw [FormalMultilinearSeries.ofScalars_norm]
    by_cases hkj : (k : ℤ) < j
    · simp only [c, hkj, ↓reduceIte, norm_zero, zero_mul]
      positivity
    · simp only [c, hkj, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
        abs_of_pos hn_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k !))]
      have hint := abs_integral_szaszBasis_mul_le hf.1 hAn hf_int hbound (k - j).toNat
      have hk_le : (k - j).toNat + 1 ≤ (j.natAbs + 1) + k := by omega
      have hR_pow : R ^ ((k - j).toNat + 1) ≤ R ^ (j.natAbs + 1) * R ^ k := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hR1 hk_le
      calc
        n ^ k * |I (k - j).toNat| / (k ! : ℝ) * (r : ℝ) ^ k ≤
            n ^ k * (K * R ^ ((k - j).toNat + 1)) / (k ! : ℝ) * (r : ℝ) ^ k := by gcongr
        _ ≤ n ^ k * (K * (R ^ (j.natAbs + 1) * R ^ k)) / (k ! : ℝ) * (r : ℝ) ^ k := by gcongr
        _ = C * ((R * n * (r : ℝ)) ^ k / (k ! : ℝ)) := by rw [mul_pow, mul_pow]; ring
  have hp_an : AnalyticOnNhd ℝ p.sum Set.univ := by
    have heball : Metric.eball (0 : ℝ) p.radius = Set.univ := by rw [hrad]; simp
    simpa only [heball] using p.analyticOnNhd
  have hp_cd : ContDiff ℝ ⊤ p.sum := hp_an.contDiff
  have hfun_eq : szaszOp n j f =
      fun x ↦ f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis n k x +
        Real.exp (-n * x) * p.sum x := by
    ext x
    rw [szaszOp_def]
    congr 1
    change (∑' m : ℕ, szaszBasis n (m + j) x * I m) =
      Real.exp (-n * x) * (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c x)
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul]
    rw [← tsum_mul_left]
    have hterm_eq : ∀ k : ℕ, Real.exp (-n * x) * (c k * x ^ k) =
        if (k : ℤ) < j then 0 else szaszBasis n (k : ℤ) x * I (k - j).toNat := by
      intro k
      by_cases hkj : (k : ℤ) < j
      · simp [c, hkj]
      · simp only [c, hkj, ↓reduceIte, szaszBasis_natCast, mul_pow]
        ring
    simp_rw [hterm_eq]
    by_cases hj : j ≤ 0
    · set r : ℕ := (-j).toNat
      have hzero : ∀ m < r, szaszBasis n ((m : ℤ) + j) x * I m = 0 := fun m hm ↦ by
        rw [szaszBasis_of_neg n (by omega) x, zero_mul]
      rw [← tsum_nat_add_eq_tsum_of_zero r hzero]
      refine tsum_congr fun k ↦ ?_
      have hkj : ¬ ((k : ℤ) < j) := by omega
      have hidx1 : (((k + r : ℕ) : ℤ) + j) = (k : ℤ) := by omega
      have hidx2 : ((k : ℤ) - j).toNat = k + r := by omega
      rw [hidx1, hidx2]
      simp only [hkj, ↓reduceIte]
    · set r : ℕ := j.toNat
      have hzero : ∀ k < r,
          (if (k : ℤ) < j then 0 else szaszBasis n (k : ℤ) x * I (k - j).toNat) = 0 :=
        fun k hk ↦ by simp [show (k : ℤ) < j by omega]
      rw [← tsum_nat_add_eq_tsum_of_zero r hzero]
      refine tsum_congr fun m ↦ ?_
      have hkj : ¬ ((m : ℤ) + j < j) := by omega
      have hidx1 : ((m + r : ℕ) : ℤ) = (m : ℤ) + j := by omega
      have hidx2 : ((m : ℤ) + j - j).toNat = m := by omega
      rw [hidx1, hidx2]
      simp only [hkj, ↓reduceIte]
  rw [hfun_eq]
  have hcd_fin : ContDiff ℝ ⊤ (fun x ↦ f 0 * ∑ k ∈ Finset.range j.toNat, szaszBasis n k x) :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦ contDiff_szaszBasis n k)
  exact hcd_fin.add ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hp_cd)

/-- Higher derivative formula for `szaszOp`:
$(S_{n,j} f)^{(m)}(x) = n^m \sum_{\ell=0}^m (-1)^{m-\ell} \binom{m}{\ell} (S_{n,j-\ell} f)(x)$
whenever `f ∈ E_A` and `A < n`. -/
theorem iteratedDeriv_szaszOp {n A : ℝ} (hAn : A < n) (j : ℤ) (m : ℕ) {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) (x : ℝ) :
    iteratedDeriv m (szaszOp n j f) x =
      n ^ m * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * szaszOp n (j - l) f x := by
  induction m generalizing j with
  | zero =>
    simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (szaszOp n j f) =
        fun y ↦ n * (szaszOp n (j - 1) f y - szaszOp n j f y) :=
      funext fun y ↦ (hasDerivAt_szaszOp hAn j hf y).deriv
    rw [hderiv_eq]
    have hcd1 : ContDiffAt ℝ m (szaszOp n (j - 1) f) x :=
      (contDiff_szaszOp hAn (j - 1) hf).contDiffAt.of_le le_top
    have hcd0 : ContDiffAt ℝ m (szaszOp n j f) x :=
      (contDiff_szaszOp hAn j hf).contDiffAt.of_le le_top
    rw [iteratedDeriv_const_mul n (hcd1.sub hcd0), iteratedDeriv_fun_sub hcd1 hcd0]
    rw [ih (j - 1), ih j, ← mul_sub, ← mul_assoc, mul_comm n (n ^ m), ← pow_succ]
    congr 1
    exact pascal_diff_sum (fun l ↦ szaszOp n l f x) m j

end PreservationAndSmoothness

section Lemma1AndRemark

private lemma sum_szaszBasis_le_one {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, szaszBasis a (k : ℤ) x ≤ 1 := by
  have h1 := (hasSum_szaszBasis a x).summable.sum_add_tsum_nat_add N
  rw [tsum_szaszBasis] at h1
  have hts : 0 ≤ ∑' m : ℕ, szaszBasis a ((m + N : ℕ) : ℤ) x :=
    tsum_nonneg fun m ↦ szaszBasis_nonneg ha _ hx
  linarith

private lemma tsum_add_szaszBasis_le_one {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (N : ℕ) :
    ∑' m : ℕ, szaszBasis a ((m + N : ℕ) : ℤ) x ≤ 1 := by
  have h1 := (hasSum_szaszBasis a x).summable.sum_add_tsum_nat_add N
  rw [tsum_szaszBasis] at h1
  have hs : 0 ≤ ∑ k ∈ Finset.range N, szaszBasis a (k : ℤ) x :=
    Finset.sum_nonneg fun k _ ↦ szaszBasis_nonneg ha (k : ℤ) hx
  linarith

/-- Exponential-test-function upper bound for `szaszOp`: for `0 ≤ A < n`, `x ≥ 0`, and every
`j : ℤ`, $(S_{n,j} \exp_A)(x) \le 1 + \left(\frac{n-A}{n}\right)^{j-1} e^{\frac{An}{n-A} x}$. -/
theorem szaszOp_exp_le {n A : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    szaszOp n j (fun t ↦ Real.exp (A * t)) x ≤
      1 + ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) := by
  have hn_pos : 0 < n := lt_of_le_of_lt hA hAn
  have hnA_pos : 0 < n - A := sub_pos.mpr hAn
  have hnb : n ≠ A := hAn.ne'
  by_cases hj : j ≤ 0
  · rw [szaszOp_of_nonpos hj]
    have hterm : (fun k : ℕ ↦ szaszBasis n (k : ℤ) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n ((k : ℤ) - j) t * Real.exp (A * t))) =
        fun k : ℕ ↦ ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
          szaszBasis (n ^ 2 / (n - A)) (k : ℤ) x := by
      ext k
      have hkj0 : 0 ≤ (k : ℤ) - j := by omega
      have hto : ((k : ℤ) - j).toNat = k + (-j).toNat := by omega
      have hint := integral_szaszBasis_mul_exp hAn ((k : ℤ) - j).toNat
      rw [Int.natCast_toNat_eq_self.mpr hkj0] at hint
      have hzpow : ((n - A) / n) ^ (j - 1) = (n / (n - A)) ^ ((-j).toNat + 1) := by
        rw [show j - 1 = -(((-j).toNat + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, inv_div]
      have hres := szaszBasis_mul_div_sub_eq hnb (k : ℤ) x
      rw [Int.toNat_natCast] at hres
      rw [hint, hto, pow_add]
      calc
        szaszBasis n (k : ℤ) x * (n * ((n / (n - A)) ^ k * (n / (n - A)) ^ (-j).toNat / (n - A))) =
            (n / (n - A)) ^ ((-j).toNat + 1) * (szaszBasis n (k : ℤ) x * (n / (n - A)) ^ k) := by
          rw [pow_succ]; ring
        _ = ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
              szaszBasis (n ^ 2 / (n - A)) (k : ℤ) x := by
          rw [← hzpow, hres]; ring
    rw [hterm, tsum_mul_left, tsum_szaszBasis, mul_one]
    linarith
  · rw [szaszOp_def, mul_zero, Real.exp_zero, one_mul]
    have hsum1 := sum_szaszBasis_le_one hn_pos.le hx j.toNat
    have hterm2 : (fun m : ℕ ↦ szaszBasis n (m + j) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * Real.exp (A * t))) =
        fun m : ℕ ↦ ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
          szaszBasis (n ^ 2 / (n - A)) ((m + j.toNat : ℕ) : ℤ) x := by
      ext m
      rw [integral_szaszBasis_mul_exp hAn m, show (m : ℤ) + j = ((m + j.toNat : ℕ) : ℤ) by omega]
      have hres := szaszBasis_mul_div_sub_eq hnb ((m + j.toNat : ℕ) : ℤ) x
      rw [Int.toNat_natCast] at hres
      have hzpow : ((n - A) / n) ^ (j - 1) = ((n - A) / n) ^ (j.toNat - 1) := by
        rw [show j - 1 = ((j.toNat - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have hjpow : ((n - A) / n) ^ (j.toNat - 1) * (n / (n - A)) ^ (j.toNat - 1) = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ hn_pos.ne', div_self hnA_pos.ne', one_pow]
      have hidx : m + j.toNat = (m + 1) + (j.toNat - 1) := by omega
      rw [hzpow]
      have halg : szaszBasis n ((m + j.toNat : ℕ) : ℤ) x * (n * ((n / (n - A)) ^ m / (n - A))) *
          (((n - A) / n) ^ (j.toNat - 1) * (n / (n - A)) ^ (j.toNat - 1)) =
          ((n - A) / n) ^ (j.toNat - 1) *
            (szaszBasis n ((m + j.toNat : ℕ) : ℤ) x * (n / (n - A)) ^ (m + j.toNat)) := by
        rw [hidx, pow_add, pow_succ]; ring
      calc
        szaszBasis n ((m + j.toNat : ℕ) : ℤ) x * (n * ((n / (n - A)) ^ m / (n - A))) =
            szaszBasis n ((m + j.toNat : ℕ) : ℤ) x * (n * ((n / (n - A)) ^ m / (n - A))) *
              (((n - A) / n) ^ (j.toNat - 1) * (n / (n - A)) ^ (j.toNat - 1)) := by
          rw [hjpow, mul_one]
        _ = ((n - A) / n) ^ (j.toNat - 1) *
              (szaszBasis n ((m + j.toNat : ℕ) : ℤ) x * (n / (n - A)) ^ (m + j.toNat)) := halg
        _ = ((n - A) / n) ^ (j.toNat - 1) * Real.exp (A * n / (n - A) * x) *
              szaszBasis (n ^ 2 / (n - A)) ((m + j.toNat : ℕ) : ℤ) x := by
          rw [hres]; ring
    have htsum2 : (∑' m : ℕ, szaszBasis n (m + j) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n m t * Real.exp (A * t))) ≤
        ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) := by
      rw [hterm2, tsum_mul_left]
      have hle1 := tsum_add_szaszBasis_le_one (by positivity : 0 ≤ n ^ 2 / (n - A)) hx j.toNat
      calc
        ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
            ∑' m : ℕ, szaszBasis (n ^ 2 / (n - A)) ((m + j.toNat : ℕ) : ℤ) x ≤
            ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) * 1 := by gcongr
        _ = ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) := mul_one _
    exact add_le_add hsum1 htsum2

/-- Exponential growth closure of `szaszOp`: for `A ≥ 0`, `n > 2A`, `j : ℤ`, and `f ∈ E_A`, the
image $S_{n,j} f$ belongs to $E_{2A}$. -/
theorem szaszOp_memExpGrowthClass_two_mul {n A : ℝ} (hA : 0 ≤ A) (hn : 2 * A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : MemExpGrowthClass A f) :
    MemExpGrowthClass (2 * A) (szaszOp n j f) := by
  have hAn : A < n := by linarith
  have hn_pos : 0 < n := by linarith
  have hnA_pos : 0 < n - A := sub_pos.mpr hAn
  have hcd : ContDiff ℝ ⊤ (szaszOp n j f) := contDiff_szaszOp hAn j hf
  have hloc : LocallyIntegrableOn (szaszOp n j f) (Set.Ici 0) :=
    hcd.continuous.continuousOn.locallyIntegrableOn measurableSet_Ici
  refine ⟨by linarith, hloc, ?_⟩
  obtain ⟨K, hK, hbound⟩ := hf.2.2
  have hratio_le2 : n / (n - A) ≤ 2 := (div_le_iff₀ hnA_pos).mpr (by linarith)
  have hratio_le1 : (n - A) / n ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  refine ⟨K * (1 + (2 : ℝ) ^ (1 - j).toNat), mul_pos hK (by positivity), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have h1 := abs_szaszOp_le hAn j hf hx0
  have h2 : szaszOp n j (fun t ↦ |f t|) x ≤ szaszOp n j (fun t ↦ K * Real.exp (A * t)) x :=
    szaszOp_mono hAn j hf.abs ((MemExpGrowthClass.exp hA).smul K) hbound hx0
  have h3 : szaszOp n j (fun t ↦ K * Real.exp (A * t)) x =
      K * szaszOp n j (fun t ↦ Real.exp (A * t)) x :=
    szaszOp_smul n j K (fun t ↦ Real.exp (A * t)) x
  have h4 := szaszOp_exp_le hA hAn j hx0
  have hexp_1 : 1 ≤ Real.exp (2 * A * x) := Real.one_le_exp (by positivity)
  have hexp_2 : Real.exp (A * n / (n - A) * x) ≤ Real.exp (2 * A * x) := by
    apply Real.exp_le_exp.mpr
    have hmul : A * (n / (n - A)) ≤ A * 2 := mul_le_mul_of_nonneg_left hratio_le2 hA
    calc
      A * n / (n - A) * x = (A * (n / (n - A))) * x := by ring
      _ ≤ (A * 2) * x := mul_le_mul_of_nonneg_right hmul hx0
      _ = 2 * A * x := by ring
  have hzpow_le : ((n - A) / n) ^ (j - 1) ≤ (2 : ℝ) ^ (1 - j).toNat := by
    by_cases hj1 : 1 ≤ j
    · have hto : (1 - j).toNat = 0 := by omega
      have hle : j - 1 = ((j - 1).toNat : ℤ) := by omega
      rw [hto, pow_zero, hle, zpow_natCast]
      exact pow_le_one₀ (div_nonneg hnA_pos.le hn_pos.le) hratio_le1
    · have hexp : j - 1 = -((1 - j).toNat : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      exact pow_le_pow_left₀ (div_nonneg hn_pos.le hnA_pos.le) hratio_le2 _
  calc
    |szaszOp n j f x| ≤ K * szaszOp n j (fun t ↦ Real.exp (A * t)) x :=
        h1.trans (h2.trans h3.le)
    _ ≤ K * (1 + ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := by gcongr
    _ ≤ K * (1 * Real.exp (2 * A * x) + (2 : ℝ) ^ (1 - j).toNat * Real.exp (2 * A * x)) := by
        gcongr; rw [one_mul]; exact hexp_1
    _ = K * (1 + (2 : ℝ) ^ (1 - j).toNat) * Real.exp (2 * A * x) := by ring

end Lemma1AndRemark

end Papers.arxiv_2407_16474
