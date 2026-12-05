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

public import Papers.arxiv_2407_16474.Defs
public import Papers.arxiv_2407_16474.DiffOp

import Papers.arxiv_2407_16474.FiniteDiff
import Papers.arxiv_2407_16474.Localization
import Papers.arxiv_2407_16474.Moments
import Papers.arxiv_2407_16474.RateOfConvergence

/-!
# Complete Asymptotic Expansions and Simultaneous Approximation for $S_{n,j}$

Formalization of Section 5 ("Asymptotic expansions") together with the $\mathcal{D}_j^2 e_j = 0$
annihilation property from Abel, Acu, Heilmann, and Raşa,
*Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*
(`arXiv:2407.16474v1`).

## Main declarations

* **Annihilation of $e_j$ by $\mathcal{D}_j^2$**:
  `Papers.arxiv_2407_16474.diffOp2_pow_self`, `Papers.arxiv_2407_16474.diffOp2_pow_self_nat`.
* **Sikkema's class $H^{(k)}(x)$ and approximation lemma**:
  `Papers.arxiv_2407_16474.MemSikkemaClass`, `Papers.arxiv_2407_16474.memSikkemaClass_def`,
  `Papers.arxiv_2407_16474.MemSikkemaDecayClass`,
  `Papers.arxiv_2407_16474.memSikkemaDecayClass_def`,
  `Papers.arxiv_2407_16474.MemSikkemaDecayClass.memSikkemaClass`,
  `Papers.arxiv_2407_16474.sikkemaSubmodule`,
  `Papers.arxiv_2407_16474.mem_sikkemaSubmodule_iff`,
  `Papers.arxiv_2407_16474.sikkema_asymptotic`,
  `Papers.arxiv_2407_16474.sikkema_asymptotic_of_moments`.
* **Complete asymptotic expansion (`\label{theorem-asymptotic expansion}` and Remarks 22–24)**:
  `Papers.arxiv_2407_16474.szaszOp_asymptotic_expansion_of_continuousAt`,
  `Papers.arxiv_2407_16474.szaszOp_asymptotic_expansion`,
  `Papers.arxiv_2407_16474.szaszOp_asymptotic_expansion_all_orders`,
  `Papers.arxiv_2407_16474.szaszOp_asymptotic_expansion_pow_self`,
  `Papers.arxiv_2407_16474.diffOp2Pow_zero_param`,
  `Papers.arxiv_2407_16474.diffOp2Pow_one_param`,
  `Papers.arxiv_2407_16474.szaszOp_asymptotic_expansion_zero`,
  `Papers.arxiv_2407_16474.szaszOp_asymptotic_expansion_one`.
* **Simultaneous asymptotic expansion**:
  `Papers.arxiv_2407_16474.asympCoeff`, `Papers.arxiv_2407_16474.asympCoeff_def`,
  `Papers.arxiv_2407_16474.asympCoeff_zero`,
  `Papers.arxiv_2407_16474.asympCoeff_eq_zpow_mul_iteratedDeriv`,
  `Papers.arxiv_2407_16474.iteratedDeriv_asympCoeff_eq_sum`,
  `Papers.arxiv_2407_16474.iteratedDeriv_szaszOp_asymptotic_expansion_of_continuousAt`,
  `Papers.arxiv_2407_16474.iteratedDeriv_szaszOp_asymptotic_expansion`,
  `Papers.arxiv_2407_16474.iteratedDeriv_szaszOp_asymptotic_expansion_explicit_of_continuousAt`,
  `Papers.arxiv_2407_16474.iteratedDeriv_szaszOp_asymptotic_expansion_explicit`,
  `Papers.arxiv_2407_16474.iteratedDeriv_szaszOp_asymptotic_expansion_zero`.
* **Intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2407_16474.witness_exp_memExpGrowthUnion`,
  `Papers.arxiv_2407_16474.witness_exp_szaszOp_asymptotic_expansion`,
  `Papers.arxiv_2407_16474.witness_exp_iteratedDeriv_szaszOp_asymptotic_expansion`,
  `Papers.arxiv_2407_16474.witness_sikkema_asymptotic`.

## Source correspondence

* `main.tex` (`arXiv:2407.16474v1`):
  - Section 1 (line 252, $\mathcal{D}_j^2 e_j = 0$): `diffOp2_pow_self`, `diffOp2_pow_self_nat`.
  - Section 5 (`\label{Lemma-Sikkema}`, lines 955–983): `MemSikkemaClass`,
    `MemSikkemaDecayClass`, `sikkemaSubmodule`, `sikkema_asymptotic`,
    `sikkema_asymptotic_of_moments`.
  - Section 5 (`\label{theorem-asymptotic expansion}` and Remarks 22–24, lines 905–951):
    `szaszOp_asymptotic_expansion`, `szaszOp_asymptotic_expansion_of_continuousAt`,
    `szaszOp_asymptotic_expansion_all_orders`, `szaszOp_asymptotic_expansion_pow_self`,
    `szaszOp_asymptotic_expansion_zero`, `szaszOp_asymptotic_expansion_one`.
  - Section 5 (Simultaneous expansion theorem, lines 1060–1088):
    `asympCoeff`, `iteratedDeriv_szaszOp_asymptotic_expansion`,
    `iteratedDeriv_szaszOp_asymptotic_expansion_explicit`,
    `iteratedDeriv_szaszOp_asymptotic_expansion_zero`.

## Formalization Notes

* In Section 5 (lines 958–959), Sikkema's class $H^{(k)}(x)$ is printed with $f(t) = O(t^{-k})$
  as $t \to +\infty$ instead of polynomial growth $f(t) = O(t^k)$. `MemSikkemaClass` models the
  general polynomial-growth class $O(t^k)$, while `MemSikkemaDecayClass` models $O(t^{-k})$ and
  embeds into `MemSikkemaClass` via `MemSikkemaDecayClass.memSikkemaClass`.
* In the proof of `\label{theorem-asymptotic expansion}` (lines 1027–1032), the double-sum
  interchange retains only $0 \le k \le q$ instead of splitting into $k \le q$ and the $o(n^{-q})$
  tail $q < k \le 2q$; `szaszOp_asymptotic_expansion` handles this split via
  `moment_coeff_reindexing_identity`.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Differential Operator Annihilation and Elementary Asymptotic Tools -/

section AuxLemmas

/-- Second-order operator $\mathcal{D}_j^2$ annihilates $e_j(t) = t^j$ at $x \ne 0$ for every
$j \in \mathbb{Z}$. -/
theorem diffOp2_pow_self {j : ℤ} {x : ℝ} (hx : x ≠ 0) :
    diffOp2 j (fun t : ℝ ↦ t ^ j) x = 0 := by
  have hd : DifferentiableAt ℝ (deriv fun t : ℝ ↦ t ^ j) x := by
    have h2 := (hasIteratedDerivAt_zpow 2 j hx).differentiableAt_iteratedDeriv (m := 1) (by omega)
    simpa only [iteratedDeriv_one] using h2
  rw [← diffOp2Pow_one hx hd]
  exact diffOp2Pow_pow_self (le_refl 1) hx

/-- Second-order operator $\mathcal{D}_j^2$ annihilates $e_j(t) = t^j$ everywhere on $\mathbb{R}$
for every $j \in \mathbb{N}$. -/
theorem diffOp2_pow_self_nat (j : ℕ) (x : ℝ) :
    diffOp2 (j : ℤ) (fun t : ℝ ↦ t ^ j) x = 0 := by
  by_cases hx : x = 0
  · subst hx
    rcases j with _ | _ | j
    · simp
    · simp [diffOp2_def]
    · have h1 : deriv (fun t : ℝ ↦ t ^ (j + 2)) 0 = 0 := by
        have hd := (hasDerivAt_pow (j + 2) (0 : ℝ)).deriv
        rw [hd, zero_pow (by omega : j + 2 - 1 ≠ 0), mul_zero]
      simp [diffOp2_def, h1]
  · simpa only [zpow_natCast] using diffOp2_pow_self (j := (j : ℤ)) hx

private lemma isLittleO_zpow_exp_neg_mul {k : ℤ} {c : ℝ} (hc : 0 < c) (q : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-c * (n : ℝ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  let p : ℕ := (k + (q : ℤ)).toNat
  have hp_ge : k + (q : ℤ) ≤ (p : ℤ) := by omega
  have hlo : (fun n : ℕ ↦ (n : ℝ) ^ p) =o[atTop] fun n : ℕ ↦ Real.exp (c * (n : ℝ)) :=
    (_root_.isLittleO_pow_exp_pos_mul_atTop p hc).comp_tendsto tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) ^ k * Real.exp (-c * (n : ℝ))‖ ≤
        ‖(n : ℝ) ^ p / Real.exp (c * (n : ℝ))‖ * ‖(n : ℝ) ^ (-(q : ℤ))‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_pos hn_pos k).le (Real.exp_pos _).le),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hn_pos.le p) (Real.exp_pos _).le),
      Real.norm_of_nonneg (zpow_pos hn_pos _).le]
    have hpow : (n : ℝ) ^ (k + (q : ℤ)) ≤ (n : ℝ) ^ p := by
      rw [← zpow_natCast (n : ℝ) p]
      exact zpow_le_zpow_right₀ hn1 hp_ge
    have hexp : Real.exp (-c * (n : ℝ)) = (Real.exp (c * (n : ℝ)))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    have hzadd : (n : ℝ) ^ k = (n : ℝ) ^ (k + (q : ℤ)) * (n : ℝ) ^ (-(q : ℤ)) := by
      rw [← zpow_add₀ hn_pos.ne']
      congr 1; omega
    calc
      (n : ℝ) ^ k * Real.exp (-c * (n : ℝ)) =
          ((n : ℝ) ^ (k + (q : ℤ)) / Real.exp (c * (n : ℝ))) * (n : ℝ) ^ (-(q : ℤ)) := by
        rw [hzadd, hexp, div_eq_mul_inv]; ring
      _ ≤ ((n : ℝ) ^ p / Real.exp (c * (n : ℝ))) * (n : ℝ) ^ (-(q : ℤ)) := by gcongr
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p / Real.exp (c * (n : ℝ))) atTop (𝓝 0) :=
    hlo.tendsto_div_nhds_zero
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hev, hdiv.eventually_lt_const hε] with n hbound hlt
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg n) p)
    (Real.exp_pos _).le)] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _))

private lemma isLittleO_of_isBigO_exp_neg {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : u =O[atTop] fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) (q : ℕ) :
    u =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hexp : (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    simpa only [zpow_zero, one_mul] using isLittleO_zpow_exp_neg_mul (k := 0) hc q
  exact hu.trans_isLittleO hexp

private lemma isLittleO_zpow_of_lt {a : ℤ} {b : ℕ} (hab : (b : ℤ) < -a) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(b : ℤ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1 |>.trans hn)
  have hnN : ε⁻¹ < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 1 |>.trans hn))
  rw [Real.norm_of_nonneg (zpow_pos hn_pos a).le, Real.norm_of_nonneg (zpow_pos hn_pos _).le]
  have hinv_le : (n : ℝ) ^ (-1 : ℤ) ≤ ε := by
    rw [zpow_neg, zpow_one, inv_le_comm₀ hn_pos hε]
    exact hnN.le
  have hdiff : (n : ℝ) ^ (a + (b : ℤ)) ≤ (n : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hn1 (by omega)
  have hsplit : (n : ℝ) ^ a = (n : ℝ) ^ (a + (b : ℤ)) * (n : ℝ) ^ (-(b : ℤ)) := by
    rw [← zpow_add₀ hn_pos.ne']
    congr 1; omega
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (hdiff.trans hinv_le) (zpow_pos hn_pos _).le

end AuxLemmas

/-! ### 2. Sikkema's Class $H^{(k)}(x)$ and Approximation Lemma -/

section Sikkema

/-- Sikkema's polynomial-growth function class $H^{(k)}(x)$ on $[0, \infty)$: functions
$f : \mathbb{R} \to \mathbb{R}$ that are bounded on every compact interval $[0, R]$,
right-continuous at $x$ (continuous at $x$ when $k \ge 1$), $k$ times pointwise differentiable at
$x$, and satisfy $f(t) = O(t^k)$ as $t \to +\infty$. -/
def MemSikkemaClass (k : ℕ) (x : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ R : ℝ, Bornology.IsBounded (f '' Set.Icc 0 R)) ∧
    ContinuousWithinAt f (Set.Ici 0) x ∧
    HasIteratedDerivAt k f x ∧
    f =O[atTop] fun t : ℝ ↦ t ^ k

/-- Unfolding characterization of `MemSikkemaClass`. -/
lemma memSikkemaClass_def (k : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    MemSikkemaClass k x f ↔
      (∀ R : ℝ, Bornology.IsBounded (f '' Set.Icc 0 R)) ∧
        ContinuousWithinAt f (Set.Ici 0) x ∧
        HasIteratedDerivAt k f x ∧
        f =O[atTop] fun t : ℝ ↦ t ^ k :=
  Iff.rfl

/-- Inverse-power variant of Sikkema's class matching the literal $f(t) = O(t^{-k})$ growth
condition. -/
def MemSikkemaDecayClass (k : ℕ) (x : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ R : ℝ, Bornology.IsBounded (f '' Set.Icc 0 R)) ∧
    ContinuousWithinAt f (Set.Ici 0) x ∧
    HasIteratedDerivAt k f x ∧
    f =O[atTop] fun t : ℝ ↦ t ^ (-(k : ℤ))

/-- Unfolding characterization of `MemSikkemaDecayClass`. -/
lemma memSikkemaDecayClass_def (k : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    MemSikkemaDecayClass k x f ↔
      (∀ R : ℝ, Bornology.IsBounded (f '' Set.Icc 0 R)) ∧
        ContinuousWithinAt f (Set.Ici 0) x ∧
        HasIteratedDerivAt k f x ∧
        f =O[atTop] fun t : ℝ ↦ t ^ (-(k : ℤ)) :=
  Iff.rfl

/-- Every function in `MemSikkemaDecayClass k x` belongs to `MemSikkemaClass k x`. -/
lemma MemSikkemaDecayClass.memSikkemaClass {k : ℕ} {x : ℝ} {f : ℝ → ℝ}
    (hf : MemSikkemaDecayClass k x f) : MemSikkemaClass k x f := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.trans ?_⟩
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [one_mul, Real.norm_of_nonneg (zpow_pos ht_pos _).le,
    Real.norm_of_nonneg (pow_nonneg ht_pos.le k), ← zpow_natCast]
  exact zpow_le_zpow_right₀ ht1 (by omega)

/-- Zero function belongs to `MemSikkemaClass k x`. -/
lemma MemSikkemaClass.zero (k : ℕ) (x : ℝ) : MemSikkemaClass k x (0 : ℝ → ℝ) := by
  refine ⟨fun R ↦ ?_, continuousWithinAt_const, ?_, Asymptotics.isBigO_zero _ _⟩
  · exact Bornology.isBounded_singleton.subset (Set.image_subset_iff.mpr fun _ _ ↦ rfl)
  · simpa only [Pi.zero_def] using hasIteratedDerivAt_const k 0 x

/-- Addition closure for `MemSikkemaClass k x`. -/
lemma MemSikkemaClass.add {k : ℕ} {x : ℝ} {f g : ℝ → ℝ}
    (hf : MemSikkemaClass k x f) (hg : MemSikkemaClass k x g) :
    MemSikkemaClass k x (f + g) := by
  refine ⟨fun R ↦ ?_, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩
  obtain ⟨Cf, hCf⟩ := (hf.1 R).subset_closedBall 0
  obtain ⟨Cg, hCg⟩ := (hg.1 R).subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Cf + Cg, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hft : ‖f t‖ ≤ Cf := mem_closedBall_zero_iff.mp (hCf (Set.mem_image_of_mem f ht))
  have hgt : ‖g t‖ ≤ Cg := mem_closedBall_zero_iff.mp (hCg (Set.mem_image_of_mem g ht))
  exact mem_closedBall_zero_iff.mpr ((norm_add_le (f t) (g t)).trans (add_le_add hft hgt))

/-- Scalar multiplication closure for `MemSikkemaClass k x`. -/
lemma MemSikkemaClass.smul {k : ℕ} {x : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemSikkemaClass k x f) : MemSikkemaClass k x (c • f) := by
  refine ⟨fun R ↦ ?_, hf.2.1.const_smul c, ?_, hf.2.2.2.const_smul_left c⟩
  · obtain ⟨C, hC⟩ := (hf.1 R).subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|c| * C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hft : ‖f t‖ ≤ C := mem_closedBall_zero_iff.mp (hC (Set.mem_image_of_mem f ht))
    exact mem_closedBall_zero_iff.mpr <| by
      simpa [Real.norm_eq_abs, norm_smul] using mul_le_mul_of_nonneg_left hft (abs_nonneg c)
  · change HasIteratedDerivAt k (fun t ↦ c * f t) x
    exact hf.2.2.1.const_mul c

/-- Subtraction closure for `MemSikkemaClass k x`. -/
lemma MemSikkemaClass.sub {k : ℕ} {x : ℝ} {f g : ℝ → ℝ}
    (hf : MemSikkemaClass k x f) (hg : MemSikkemaClass k x g) :
    MemSikkemaClass k x (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add (by simpa only [neg_one_smul] using hg.smul (-1))

/-- Monotonicity of `MemSikkemaClass` with respect to polynomial degree `s ≤ k`. -/
lemma MemSikkemaClass.pow_sub {k s : ℕ} (hs : s ≤ k) (x : ℝ) :
    MemSikkemaClass k x (fun t : ℝ ↦ (t - x) ^ s) := by
  have hcd : ContDiff ℝ ⊤ (fun t : ℝ ↦ (t - x) ^ s) := (contDiff_id.sub contDiff_const).pow s
  refine ⟨fun R ↦ (isCompact_Icc.image hcd.continuous).isBounded,
    hcd.continuous.continuousWithinAt,
    ContDiffAt.hasIteratedDerivAt (hcd.contDiffAt.of_le le_top), ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 + |x|) ^ s, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 ≤ t := zero_le_one.trans ht1
  rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (pow_nonneg ht_pos k)]
  have htx : |t - x| ≤ (1 + |x|) * t := by
    calc
      |t - x| ≤ |t| + |x| := abs_sub t x
      _ = t + |x| * 1 := by rw [abs_of_nonneg ht_pos, mul_one]
      _ ≤ t + |x| * t := by gcongr
      _ = (1 + |x|) * t := by ring
  calc
    |t - x| ^ s ≤ ((1 + |x|) * t) ^ s := pow_le_pow_left₀ (abs_nonneg _) htx s
    _ = (1 + |x|) ^ s * t ^ s := mul_pow _ _ _
    _ ≤ (1 + |x|) ^ s * t ^ k := by gcongr

/-- Functions of exponential growth truncated to an open interval `(a, b)` belong to
`MemSikkemaClass k x` whenever they are `k` times differentiable and continuous at `x`. -/
lemma MemExpGrowthClass.memSikkemaClass_indicator_Ioo {A : ℝ} {f : ℝ → ℝ}
    (hf : MemExpGrowthClass A f) {a b x : ℝ} {k : ℕ}
    (hcont : ContinuousWithinAt ((Set.Ioo a b).indicator f) (Set.Ici 0) x)
    (hderiv : HasIteratedDerivAt k ((Set.Ioo a b).indicator f) x) :
    MemSikkemaClass k x ((Set.Ioo a b).indicator f) := by
  obtain ⟨K, hK, hbound⟩ := hf.exists_bound
  let B : ℝ := K * Real.exp (A * max b 0)
  have hB : 0 ≤ B := mul_nonneg hK.le (Real.exp_pos _).le
  have hglob : ∀ t ∈ Set.Ici (0 : ℝ), |((Set.Ioo a b).indicator f) t| ≤ B := fun t ht ↦ by
    by_cases hmem : t ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hmem]
      refine (hbound t ht).trans ?_
      have hAb : A * t ≤ A * max b 0 := mul_le_mul_of_nonneg_left
        (hmem.2.le.trans (le_max_left b 0)) hf.nonneg
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAb) hK.le
    · simp only [Set.indicator_of_notMem hmem, abs_zero]
      exact hB
  refine ⟨fun R ↦ ?_, hcont, hderiv, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact mem_closedBall_zero_iff.mpr (hglob t ht.1)⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : t ∈ Set.Ici (0 : ℝ) := zero_le_one.trans ht1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht0 k)]
    have h1pow : (1 : ℝ) ≤ t ^ k := one_le_pow₀ ht1
    exact (hglob t ht0).trans ((mul_one B).symm.trans_le (mul_le_mul_of_nonneg_left h1pow hB))

/-- Sikkema's class $H^{(k)}(x)$ bundled as a real submodule of $\mathbb{R} \to \mathbb{R}$. -/
def sikkemaSubmodule (k : ℕ) (x : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | MemSikkemaClass k x f}
  zero_mem' := MemSikkemaClass.zero k x
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := hf.smul _

/-- Membership characterization for `sikkemaSubmodule`. -/
@[simp, grind =]
lemma mem_sikkemaSubmodule_iff {k : ℕ} {x : ℝ} {f : ℝ → ℝ} :
    f ∈ sikkemaSubmodule k x ↔ MemSikkemaClass k x f :=
  Iff.rfl

private lemma taylorWithinEval_univ_eq {n : ℕ} {f : ℝ → ℝ} {x t : ℝ} :
    taylorWithinEval f n Set.univ x t =
      ∑ s ∈ Finset.range (n + 1), (iteratedDeriv s f x / (s ! : ℝ)) * (t - x) ^ s := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma sikkema_global_remainder_bound {q : ℕ} {x : ℝ} {f : ℝ → ℝ}
    (hf : MemSikkemaClass (2 * q) x f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ 0, ∀ t ∈ Set.Ici (0 : ℝ),
      |f t - ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x / (s ! : ℝ)) * (t - x) ^ s| ≤
        ε * (t - x) ^ (2 * q) + M * (t - x) ^ (2 * q + 2) := by
  let P : ℝ → ℝ := fun t ↦
    ∑ s ∈ Finset.range (2 * q + 1), (iteratedDeriv s f x / (s ! : ℝ)) * (t - x) ^ s
  let R : ℝ → ℝ := fun t ↦ f t - P t
  have hP_mem : MemSikkemaClass (2 * q) x P := by
    have hsum : P = ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s ! : ℝ)) • (fun t : ℝ ↦ (t - x) ^ s) := by
      ext t
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mem_sikkemaSubmodule_iff, hsum]
    exact Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _
      ((mem_sikkemaSubmodule_iff).mpr
        (MemSikkemaClass.pow_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) x))
  have hR_mem : MemSikkemaClass (2 * q) x R := hf.sub hP_mem
  have hR_lo : R =o[𝓝[Set.Ici 0] x] fun t ↦ (t - x) ^ (2 * q) := by
    rcases q with _ | q
    · have hf0 : R = fun t ↦ f t - f x := by
        ext t; simp [R, P]
      rw [hf0]
      exact (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hf.2.1)
    · have hlo := (hf.2.2.1.taylor_isLittleO (by omega : 1 ≤ 2 * (q + 1))).mono
        (nhdsWithin_le_nhds (s := Set.Ici 0))
      refine hlo.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      change f t - taylorWithinEval f (2 * (q + 1)) Set.univ x t = R t
      rw [taylorWithinEval_univ_eq]
  have hloc : ∃ δ > 0, ∀ t ∈ Set.Ici (0 : ℝ), |t - x| < δ → |R t| ≤ ε * (t - x) ^ (2 * q) := by
    have hbd := hR_lo.bound hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbd
    obtain ⟨δ, hδ, hball⟩ := hbd
    refine ⟨δ, hδ, fun t ht htx ↦ ?_⟩
    have hbt := hball (by simpa [Real.dist_eq] using htx) ht
    have hpow_nn : 0 ≤ (t - x) ^ (2 * q) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow_nn] at hbt
    exact hbt
  obtain ⟨δ, hδ, hδ_bound⟩ := hloc
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ : ∃ C₁ ≥ 0, ∀ᶠ t : ℝ in atTop, |R t| ≤ C₁ * t ^ (2 * q) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hR_mem.2.2.2
    refine ⟨max C 0, le_max_right C 0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht0 _)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht0 _))
  rw [eventually_atTop] at hC₁
  obtain ⟨T₁, hT₁⟩ := hC₁
  let T₀ : ℝ := max T₁ (max (2 * x + 1) 1)
  have hT₀_T₁ : T₁ ≤ T₀ := le_max_left _ _
  have hT₀_2x : 2 * x + 1 ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_1 : 1 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans hT₀_1
  obtain ⟨C₂, hC₂_nn, hC₂⟩ : ∃ C₂ ≥ 0, ∀ t ∈ Set.Icc 0 T₀, |R t| ≤ C₂ := by
    obtain ⟨C, hC⟩ := (hR_mem.1 T₀).subset_closedBall 0
    refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
    have ht_ball : ‖R t‖ ≤ C := mem_closedBall_zero_iff.mp (hC (Set.mem_image_of_mem R ht))
    exact (Real.norm_eq_abs (R t) ▸ ht_ball).trans (le_max_left C 0)
  let M₁ : ℝ := max (C₁ * 2 ^ (2 * q)) (C₂ / δ ^ (2 * q))
  have hM₁_nn : 0 ≤ M₁ := le_trans (by positivity) (le_max_left _ _)
  let M : ℝ := M₁ / δ ^ 2
  refine ⟨M, div_nonneg hM₁_nn (sq_nonneg δ), fun t ht ↦ ?_⟩
  have hpow_2q_nn : 0 ≤ (t - x) ^ (2 * q) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  have hpow_2q2_nn : 0 ≤ (t - x) ^ (2 * q + 2) := by
    rw [pow_add, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) q) (sq_nonneg _)
  by_cases htx : |t - x| < δ
  · exact (hδ_bound t ht htx).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hpow_2q2_nn))
  · have hδ_le : δ ≤ |t - x| := not_lt.mp htx
    have hR_M1 : |R t| ≤ M₁ * (t - x) ^ (2 * q) := by
      by_cases htT : T₀ ≤ t
      · have htT₁ : T₁ ≤ t := hT₀_T₁.trans htT
        have h2tx : t ≤ 2 * (t - x) := by linarith
        have ht_nn : 0 ≤ t := hT₀_nn.trans htT
        have hpow_le : t ^ (2 * q) ≤ (2 * (t - x)) ^ (2 * q) :=
          pow_le_pow_left₀ ht_nn h2tx (2 * q)
        calc
          |R t| ≤ C₁ * t ^ (2 * q) := hT₁ t htT₁
          _ ≤ C₁ * (2 * (t - x)) ^ (2 * q) := mul_le_mul_of_nonneg_left hpow_le hC₁_nonneg
          _ = (C₁ * 2 ^ (2 * q)) * (t - x) ^ (2 * q) := by rw [mul_pow]; ring
          _ ≤ M₁ * (t - x) ^ (2 * q) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_2q_nn
      · have ht_Icc : t ∈ Set.Icc 0 T₀ := ⟨ht, (not_le.mp htT).le⟩
        have hδ_pow : δ ^ (2 * q) ≤ (t - x) ^ (2 * q) := by
          have h := pow_le_pow_left₀ hδ.le hδ_le (2 * q)
          rwa [show |t - x| ^ (2 * q) = (t - x) ^ (2 * q) from by
            rw [pow_mul, pow_mul, sq_abs]] at h
        have hδ2q_pos : 0 < δ ^ (2 * q) := pow_pos hδ (2 * q)
        calc
          |R t| ≤ C₂ := hC₂ t ht_Icc
          _ = (C₂ / δ ^ (2 * q)) * δ ^ (2 * q) := by field_simp [hδ2q_pos.ne']
          _ ≤ M₁ * (t - x) ^ (2 * q) :=
            mul_le_mul (le_max_right _ _) hδ_pow hδ2q_pos.le hM₁_nn
    have hsq_le : δ ^ 2 ≤ (t - x) ^ 2 := by
      have h := pow_le_pow_left₀ hδ.le hδ_le 2
      rwa [sq_abs] at h
    have hM_bound : M₁ * (t - x) ^ (2 * q) ≤ M * (t - x) ^ (2 * q + 2) := by
      have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
      calc
        M₁ * (t - x) ^ (2 * q) = (M₁ / δ ^ 2) * (t - x) ^ (2 * q) * δ ^ 2 := by
          field_simp [hδ2_pos.ne']
        _ ≤ M * (t - x) ^ (2 * q) * (t - x) ^ 2 := by
          gcongr
        _ = M * (t - x) ^ (2 * q + 2) := by rw [pow_add]; ring
    exact (hR_M1.trans hM_bound).trans
      (le_add_of_nonneg_left (mul_nonneg hε.le hpow_2q_nn))

/-- Sikkema's asymptotic expansion lemma (sharp two-moment form): if $(L_n)$ is eventually
positive at $x \in \mathbb{R}$ (in particular $x \ge 0$) on a submodule
$M \subseteq (\mathbb{R} \to \mathbb{R})$ containing $\psi_x^s$ ($s \le 2q + 2$) and
$f \in H^{(2q)}(x)$, with $(L_n \psi_x^{2q})(x) = O(n^{-q})$ and
$(L_n \psi_x^{2q+2})(x) = O(n^{-(q+1)})$, then
$$(L_n f)(x) = \sum_{s=0}^{2q} \frac{f^{(s)}(x)}{s!} (L_n \psi_x^s)(x) + o(n^{-q}).$$ -/
theorem sikkema_asymptotic {q : ℕ} {x : ℝ}
    {M : Submodule ℝ (ℝ → ℝ)} (L : ℕ → M →ₗ[ℝ] (ℝ → ℝ))
    (hpos : ∀ᶠ n in atTop, ∀ g : M, (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (g : ℝ → ℝ) t) → 0 ≤ L n g x)
    (hpsi : ∀ s ≤ 2 * q + 2, (fun t : ℝ ↦ (t - x) ^ s) ∈ M)
    (hM2q :
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - x) ^ (2 * q), hpsi (2 * q) (by omega)⟩ x) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)))
    (hM2q2 :
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - x) ^ (2 * q + 2), hpsi (2 * q + 2) (by omega)⟩ x) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℤ)))
    {f : ℝ → ℝ} (hfM : f ∈ M) (hf : MemSikkemaClass (2 * q) x f) :
    (fun n : ℕ ↦
      L n ⟨f, hfM⟩ x -
        ∑ s : Fin (2 * q + 1),
          (iteratedDeriv (s : ℕ) f x / ((s : ℕ)! : ℝ)) *
            L n ⟨fun t ↦ (t - x) ^ (s : ℕ), hpsi (s : ℕ) (by have := s.isLt; omega)⟩ x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  let ψ : ∀ s ≤ 2 * q + 2, M := fun s hs ↦ ⟨fun t ↦ (t - x) ^ s, hpsi s hs⟩
  let P : M := ∑ s : Fin (2 * q + 1),
    (iteratedDeriv (s : ℕ) f x / ((s : ℕ)! : ℝ)) • ψ (s : ℕ) (by have := s.isLt; omega)
  let R : M := ⟨f, hfM⟩ - P
  have hP_eq : ∀ t : ℝ, (P : ℝ → ℝ) t =
      ∑ s ∈ Finset.range (2 * q + 1), (iteratedDeriv s f x / (s ! : ℝ)) * (t - x) ^ s := fun t ↦ by
    dsimp only [P]
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ψ]
    exact Fin.sum_univ_eq_sum_range
      (fun s ↦ (iteratedDeriv s f x / (s ! : ℝ)) * (t - x) ^ s) (2 * q + 1)
  have hLP_eq : ∀ n : ℕ, L n P x =
      ∑ s : Fin (2 * q + 1),
        (iteratedDeriv (s : ℕ) f x / ((s : ℕ)! : ℝ)) *
          L n ⟨fun t ↦ (t - x) ^ (s : ℕ), hpsi (s : ℕ) (by have := s.isLt; omega)⟩ x :=
    fun n ↦ by
      dsimp only [P]
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, ψ]
  have hdiff_eq : (fun n : ℕ ↦
      L n ⟨f, hfM⟩ x -
        ∑ s : Fin (2 * q + 1),
          (iteratedDeriv (s : ℕ) f x / ((s : ℕ)! : ℝ)) *
            L n ⟨fun t ↦ (t - x) ^ (s : ℕ), hpsi (s : ℕ) (by have := s.isLt; omega)⟩ x) =
      fun n : ℕ ↦ L n R x := by
    ext n
    rw [← hLP_eq n, ← Pi.sub_apply, ← map_sub]
  rw [hdiff_eq, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hM2q
  let C : ℝ := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  let ε' : ℝ := ε / (2 * C)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨M₁, hM₁_nn, hR_bd⟩ := sikkema_global_remainder_bound hf hε'
  have hM2q2_lo : (fun n : ℕ ↦
      M₁ * L n ⟨fun t ↦ (t - x) ^ (2 * q + 2), hpsi (2 * q + 2) (by omega)⟩ x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
    (hM2q2.const_mul_left M₁).trans_isLittleO
      (isLittleO_zpow_of_lt (a := -((q + 1 : ℕ) : ℤ)) (b := q) (by omega))
  have hM2q2_ev := (Asymptotics.isLittleO_iff.mp hM2q2_lo) (half_pos hε)
  filter_upwards [hpos, hC₀_ev, hM2q2_ev, eventually_ge_atTop 1]
    with n hn_pos hn_C₀ hn_2q2 hn1
  have hn_pos_R : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpos_ub : L n (ε' • ψ (2 * q) (by omega) + M₁ • ψ (2 * q + 2) (by omega) - R) x ≥ 0 := by
    refine hn_pos _ fun t ht ↦ ?_
    change 0 ≤ ε' * (t - x) ^ (2 * q) + M₁ * (t - x) ^ (2 * q + 2) - (f t - (P : ℝ → ℝ) t)
    rw [hP_eq t]
    linarith [(abs_le.mp (hR_bd t ht)).2]
  have hpos_lb : L n (ε' • ψ (2 * q) (by omega) + M₁ • ψ (2 * q + 2) (by omega) + R) x ≥ 0 := by
    refine hn_pos _ fun t ht ↦ ?_
    change 0 ≤ ε' * (t - x) ^ (2 * q) + M₁ * (t - x) ^ (2 * q + 2) + (f t - (P : ℝ → ℝ) t)
    rw [hP_eq t]
    linarith [(abs_le.mp (hR_bd t ht)).1]
  rw [map_sub, map_add, map_smul, map_smul] at hpos_ub
  rw [map_add, map_add, map_smul, map_smul] at hpos_lb
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos_ub hpos_lb
  have hLR_abs : |L n R x| ≤
      ε' * L n (ψ (2 * q) (by omega)) x + M₁ * L n (ψ (2 * q + 2) (by omega)) x :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm_C₀ : |L n (ψ (2 * q) (by omega)) x| ≤ C * |(n : ℝ) ^ (-(q : ℤ))| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact hn_C₀.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (norm_nonneg _))
  have hL_nn : 0 ≤ L n (ψ (2 * q) (by omega)) x := by
    refine hn_pos _ fun t _ ↦ ?_
    change 0 ≤ (t - x) ^ (2 * q)
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  have hterm1 : ε' * L n (ψ (2 * q) (by omega)) x ≤ ε / 2 * ‖(n : ℝ) ^ (-(q : ℤ))‖ := by
    have habs_L := (abs_of_nonneg hL_nn) ▸ hnorm_C₀
    rw [Real.norm_eq_abs]
    calc
      ε' * L n (ψ (2 * q) (by omega)) x ≤ ε' * (C * |(n : ℝ) ^ (-(q : ℤ))|) :=
        mul_le_mul_of_nonneg_left habs_L hε'.le
      _ = ε / 2 * |(n : ℝ) ^ (-(q : ℤ))| := by dsimp only [ε']; field_simp [hC.ne']
  have hterm2 : M₁ * L n (ψ (2 * q + 2) (by omega)) x ≤ ε / 2 * ‖(n : ℝ) ^ (-(q : ℤ))‖ := by
    have hn_2q2' := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hn_2q2)
    simpa only [ψ] using hn_2q2'
  rw [Real.norm_eq_abs]
  exact hLR_abs.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Full-moment form of Sikkema's asymptotic expansion lemma assuming moment bounds for all
$s \in \{0, 1, \dots, 2q + 2\}$ (for any $x \in \mathbb{R}$, in particular $x \ge 0$). -/
theorem sikkema_asymptotic_of_moments {q : ℕ} {x : ℝ}
    {M : Submodule ℝ (ℝ → ℝ)} (L : ℕ → M →ₗ[ℝ] (ℝ → ℝ))
    (hpos : ∀ᶠ n in atTop, ∀ g : M, (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (g : ℝ → ℝ) t) → 0 ≤ L n g x)
    (hpsi : ∀ s ≤ 2 * q + 2, (fun t : ℝ ↦ (t - x) ^ s) ∈ M)
    (hM : ∀ s (hs : s ≤ 2 * q + 2),
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - x) ^ s, hpsi s hs⟩ x) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(((s + 1) / 2 : ℕ) : ℤ)))
    {f : ℝ → ℝ} (hfM : f ∈ M) (hf : MemSikkemaClass (2 * q) x f) :
    (fun n : ℕ ↦
      L n ⟨f, hfM⟩ x -
        ∑ s : Fin (2 * q + 1),
          (iteratedDeriv (s : ℕ) f x / ((s : ℕ)! : ℝ)) *
            L n ⟨fun t ↦ (t - x) ^ (s : ℕ), hpsi (s : ℕ) (by have := s.isLt; omega)⟩ x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hM2q :
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - x) ^ (2 * q), hpsi (2 * q) (by omega)⟩ x) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    have h := hM (2 * q) (by omega)
    rwa [show (2 * q + 1) / 2 = q by omega] at h
  have hM2q2 :
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - x) ^ (2 * q + 2), hpsi (2 * q + 2) (by omega)⟩ x) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := by
    have h := hM (2 * q + 2) (by omega)
    rwa [show (2 * q + 2 + 1) / 2 = q + 1 by omega] at h
  exact sikkema_asymptotic L hpos hpsi hM2q hM2q2 hfM hf

end Sikkema

/-! ### 3. Complete Asymptotic Expansion -/

section AsymptoticExpansion

private lemma centralMomentRem_isLittleO (j : ℤ) (s q : ℕ) {x : ℝ} (hx : 0 < x) :
    (fun n : ℕ ↦ centralMomentRem (n : ℝ) j s x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hterm : ∀ r ∈ Finset.Ico 1 (s + 1), ∀ k ∈ Finset.range (j - r).toNat,
      (fun n : ℕ ↦ Real.exp (-(n : ℝ) * x) *
        ((s.choose r : ℝ) * (-x) ^ (s - r) * (n : ℝ) ^ (-(r : ℤ)) *
          ((((n : ℝ) * x) ^ k / (k ! : ℝ)) *
            (descPochhammer ℝ r).eval ((k : ℝ) + r - j)))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    intro r _ k _
    let c : ℝ :=
      (s.choose r : ℝ) * (-x) ^ (s - r) * (x ^ k / (k ! : ℝ)) *
        (descPochhammer ℝ r).eval ((k : ℝ) + r - j)
    have hlo : (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℤ) - r) * Real.exp (-x * (n : ℝ))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
      isLittleO_zpow_exp_neg_mul hx q
    have hlo_c := hlo.const_mul_left c
    refine hlo_c.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) EventuallyEq.rfl
    dsimp only
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show (n : ℝ) ^ ((k : ℤ) - r) = (n : ℝ) ^ k * (n : ℝ) ^ (-(r : ℤ)) by
      rw [← zpow_natCast (n : ℝ) k, ← zpow_add₀ hn_pos.ne', sub_eq_add_neg],
      show -(n : ℝ) * x = -x * (n : ℝ) by ring, mul_pow]
    dsimp only [c]; ring
  have hinner : ∀ r ∈ Finset.Ico 1 (s + 1),
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (j - r).toNat,
        Real.exp (-(n : ℝ) * x) * ((s.choose r : ℝ) * (-x) ^ (s - r) * (n : ℝ) ^ (-(r : ℤ)) *
          ((((n : ℝ) * x) ^ k / (k ! : ℝ)) *
            (descPochhammer ℝ r).eval ((k : ℝ) + r - j)))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := fun r hr ↦ by
    simpa only [Finset.sum_fn] using Asymptotics.IsLittleO.sum (hterm r hr)
  have houter := (Asymptotics.IsLittleO.sum hinner).neg_left
  refine houter.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply, centralMomentRem_def, neg_mul]
  rw [neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]

private lemma szaszOp_compact_main_sum_eq (q : ℕ) (j : ℤ) {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf_deriv : HasIteratedDerivAt (2 * q) f x) (n : ℕ) :
    (∑ s ∈ Finset.range (2 * q + 1),
      (iteratedDeriv s f x / (s ! : ℝ)) * centralMomentMain (n : ℝ) j s x) =
    (∑ k ∈ Finset.range (q + 1),
      (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow j k f x) +
    ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
      ((n : ℝ)⁻¹) ^ k * ∑ i ∈ Finset.range (2 * q - k + 1),
        (iteratedDeriv (k + i) f x / (i ! : ℝ)) *
          ((descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) / ((k - i)! : ℝ)) * x ^ i := by
  have hrew_lhs :
      (∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s ! : ℝ)) * centralMomentMain (n : ℝ) j s x) =
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s ! : ℝ)) *
          ∑ m ∈ Finset.range (s / 2 + 1),
            (x ^ m / (m ! : ℝ)) * ((n : ℝ)⁻¹) ^ (s - m) *
              (descPochhammer ℝ (2 * m)).eval (s : ℝ) *
              (descPochhammer ℝ (s - 2 * m)).eval ((s : ℝ) - m - j) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [centralMomentMain_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inv_pow, div_eq_mul_inv, mul_inv]
    ring
  rw [hrew_lhs, moment_coeff_reindexing_identity (R := ℝ) q (fun s ↦ iteratedDeriv s f x)
    (j : ℝ) x (n : ℝ)⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkf : HasIteratedDerivAt (2 * k) f x := hf_deriv.of_le (by omega)
  rw [moment_coeff_inner_eq_choose_sum (R := ℝ) k (fun s ↦ iteratedDeriv s f x) (j : ℝ) x,
    ← diffOp2Pow_eq_sum hx hkf, inv_pow]
  ring

private lemma szaszOp_compact_asymptotic_expansion (q : ℕ) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousAt f x) (hf_deriv : HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦
      szaszOp n j f x -
        ∑ k ∈ Finset.range (q + 1),
          (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow j k f x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  obtain ⟨A₀, _, hfA₀⟩ := hf
  let A : ℝ := max A₀ 1
  have hA : 0 < A := by positivity
  have hfA : MemExpGrowthClass A f := hfA₀.mono (le_max_left A₀ 1)
  let δ : ℝ := x / 2
  have hδ : 0 < δ := by positivity
  let fTilde : ℝ → ℝ := (Set.Ioo (x - δ) (x + δ)).indicator f
  have hnbhd : Set.Ioo (x - δ) (x + δ) ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hev_eq : fTilde =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem hnbhd fun t ht ↦ Set.indicator_of_mem ht f
  have hfTilde_A : MemExpGrowthClass A fTilde := hfA.indicator measurableSet_Ioo
  have hsub_A : MemExpGrowthClass A (f - fTilde) := hfA.sub hfTilde_A
  have hvan : ∀ t ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Ici 0, (f - fTilde) t = 0 := fun t ht ↦ by
    simp only [Pi.sub_apply, fTilde, Set.indicator_of_mem ht.1, sub_self]
  obtain ⟨c, hc, hloc⟩ :=
    szaszOp_localization_isBigO_exp hsub_A.memExpGrowthUnion j hx.le hδ hvan
  have hloc_o : (fun n : ℕ ↦ szaszOp n j f x - szaszOp n j fTilde x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    have hloc_lo := isLittleO_of_isBigO_exp_neg hc hloc q
    refine hloc_lo.congr' ?_ EventuallyEq.rfl
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A] with n hAn
    exact szaszOp_sub hAn j hfA hfTilde_A x
  have hfTilde_cont : ContinuousWithinAt fTilde (Set.Ici 0) x :=
    (hf_cont.congr_of_eventuallyEq hev_eq).continuousWithinAt
  have hfTilde_deriv : HasIteratedDerivAt (2 * q) fTilde x :=
    hf_deriv.congr_eventuallyEq hev_eq.symm
  have hfTilde_sik : MemSikkemaClass (2 * q) x fTilde :=
    hfA.memSikkemaClass_indicator_Ioo hfTilde_cont hfTilde_deriv
  let M : Submodule ℝ (ℝ → ℝ) := expGrowthSubmodule A hA.le
  have hpsi : ∀ s ≤ 2 * q + 2, (fun t : ℝ ↦ (t - x) ^ s) ∈ M := fun s _ ↦ by
    have hexp : (fun t : ℝ ↦ (t - x) ^ s) =
        ∑ r ∈ Finset.range (s + 1), ((s.choose r : ℝ) * (-x) ^ (s - r)) • fun t : ℝ ↦ t ^ r := by
      ext t
      rw [Finset.sum_apply, sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    exact Submodule.sum_mem M fun r _ ↦ Submodule.smul_mem M _
      ((mem_expGrowthSubmodule_iff hA.le).mpr (MemExpGrowthClass.pow hA r))
  let L : ℕ → M →ₗ[ℝ] (ℝ → ℝ) := fun n ↦
    if hAn : A < (n : ℝ) then szaszOpLinearMap hA.le hAn j else 0
  have hpos : ∀ᶠ n in atTop, ∀ g : M, (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (g : ℝ → ℝ) t) → 0 ≤ L n g x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A] with n hAn g hg
    have hn_nn : (0 : ℝ) ≤ n := (hA.trans hAn).le
    simpa only [L, M, hAn, ↓reduceDIte, szaszOpLinearMap_apply] using
      szaszOp_nonneg hn_nn j hg hx.le
  have hM_mom : ∀ s (hs : s ≤ 2 * q + 2),
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - x) ^ s, hpsi s hs⟩ x) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(((s + 1) / 2 : ℕ) : ℤ)) := fun s hs ↦ by
    refine (szaszOp_centralMoment_isBigO hx.le j s).congr' ?_ EventuallyEq.rfl
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A] with n hAn
    simp only [L, M, hAn, ↓reduceDIte, szaszOpLinearMap_apply]
  have hfTilde_M : fTilde ∈ M := (mem_expGrowthSubmodule_iff hA.le).mpr hfTilde_A
  have hsik := sikkema_asymptotic_of_moments L hpos hpsi hM_mom hfTilde_M hfTilde_sik
  have hsik' : (fun n : ℕ ↦ szaszOp n j fTilde x -
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s ! : ℝ)) * szaszOp n j (fun t ↦ (t - x) ^ s) x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    refine hsik.congr' ?_ EventuallyEq.rfl
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A] with n hAn
    simp only [L, M, hAn, ↓reduceDIte, szaszOpLinearMap_apply]
    rw [Fin.sum_univ_eq_sum_range (fun s ↦ (iteratedDeriv s fTilde x / (s ! : ℝ)) *
      szaszOp n j (fun t ↦ (t - x) ^ s) x) (2 * q + 1)]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hev_eq.iteratedDeriv_eq s]
  have hrem_sum :
      (fun n : ℕ ↦ ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s ! : ℝ)) * centralMomentRem (n : ℝ) j s x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    have hterm : ∀ s ∈ Finset.range (2 * q + 1),
        (fun n : ℕ ↦ (iteratedDeriv s f x / (s ! : ℝ)) * centralMomentRem (n : ℝ) j s x) =o[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
      fun s _ ↦ (centralMomentRem_isLittleO j s q hx).const_mul_left _
    simpa only [Finset.sum_fn] using Asymptotics.IsLittleO.sum hterm
  have htail_o :
      (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
        ((n : ℝ)⁻¹) ^ k * ∑ i ∈ Finset.range (2 * q - k + 1),
          (iteratedDeriv (k + i) f x / (i ! : ℝ)) *
            ((descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) / ((k - i)! : ℝ)) * x ^ i) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    have hterm : ∀ k ∈ Finset.Ico (q + 1) (2 * q + 1),
        (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ k * ∑ i ∈ Finset.range (2 * q - k + 1),
          (iteratedDeriv (k + i) f x / (i ! : ℝ)) *
            ((descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) / ((k - i)! : ℝ)) * x ^ i) =o[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
      intro k hk
      have hkq : q + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hlo := (isLittleO_zpow_of_lt (a := -(k : ℤ)) (b := q) (by omega)).const_mul_left
        (∑ i ∈ Finset.range (2 * q - k + 1), (iteratedDeriv (k + i) f x / (i ! : ℝ)) *
          ((descPochhammer ℝ (k - i)).eval ((k : ℝ) - j) / ((k - i)! : ℝ)) * x ^ i)
      refine hlo.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [zpow_neg, zpow_natCast, inv_pow, mul_comm]
    simpa only [Finset.sum_fn] using Asymptotics.IsLittleO.sum hterm
  have hmom_o :
      (fun n : ℕ ↦
        (∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x / (s ! : ℝ)) * szaszOp n j (fun t ↦ (t - x) ^ s) x) -
        ∑ k ∈ Finset.range (q + 1),
          (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow j k f x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    refine (htail_o.add hrem_sum).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcm : (∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x / (s ! : ℝ)) * szaszOp n j (fun t ↦ (t - x) ^ s) x) =
        (∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x / (s ! : ℝ)) * centralMomentMain (n : ℝ) j s x) +
        ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x / (s ! : ℝ)) * centralMomentRem (n : ℝ) j s x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [szaszOp_centralMoment hn_pos j s x, mul_add]
    rw [hcm, szaszOp_compact_main_sum_eq q j hx.ne' hf_deriv n]
    ring
  refine ((hloc_o.add hsik').add hmom_o).congr' (Eventually.of_forall fun n ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  ring

/-- Complete asymptotic expansion of $(S_{n,j} f)(x)$ up to order $o(n^{-q})$ for every
$q \in \mathbb{N}$ (including $q = 0$), assuming $f \in E$ is continuous at $x > 0$ and satisfies
`HasIteratedDerivAt (2 * q) f x`. -/
theorem szaszOp_asymptotic_expansion_of_continuousAt (q : ℕ) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousAt f x) (hf_deriv : HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦
      szaszOp n j f x -
        ∑ k ∈ Finset.range (q + 1),
          (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow j k f x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
  szaszOp_compact_asymptotic_expansion q j hf hx hf_cont hf_deriv

/-- Complete asymptotic expansion of $(S_{n,j} f)(x)$ up to order $o(n^{-q})$ for every
positive integer $q \ge 1$, $j \in \mathbb{Z}$, $x > 0$, and $f \in E$ admitting
`HasIteratedDerivAt (2 * q) f x`:
$$(S_{n,j} f)(x) = f(x) + \sum_{k=1}^q \frac{1}{k! n^k} (\mathcal{D}_j^{2k} f)(x) + o(n^{-q})
\qquad (n \to \infty).$$ -/
theorem szaszOp_asymptotic_expansion {q : ℕ} (hq : 1 ≤ q) (j : ℤ) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_deriv : HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦
      szaszOp n j f x -
        (f x + ∑ k ∈ Finset.Ico 1 (q + 1),
          (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow j k f x)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hf_cont : ContinuousAt f x := hf_deriv.continuousAt (by omega)
  have hbase := szaszOp_asymptotic_expansion_of_continuousAt q j hf hx hf_cont hf_deriv
  refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  rw [← Nat.Ico_zero_eq_range, ← Nat.succ_eq_add_one,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos q), Nat.succ_eq_add_one]
  simp

/-- All-orders complete asymptotic expansion: if $f \in E$ admits derivatives of all orders at
$x > 0$, then the complete asymptotic expansion holds simultaneously at every order $q \ge 1$. -/
theorem szaszOp_asymptotic_expansion_all_orders (j : ℤ) {f : ℝ → ℝ} (hf : MemExpGrowthUnion f)
    {x : ℝ} (hx : 0 < x) (hf_deriv : ∀ k : ℕ, HasIteratedDerivAt k f x) :
    ∀ {q : ℕ}, 1 ≤ q →
      (fun n : ℕ ↦
        szaszOp n j f x -
          (f x + ∑ k ∈ Finset.Ico 1 (q + 1),
            (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow j k f x)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
  fun hq ↦ szaszOp_asymptotic_expansion hq j hf hx (hf_deriv _)

/-- Truncated asymptotic polynomial for the preserved monomial $e_j(t) = t^j$ ($j \in \mathbb{N}$,
$x > 0$): every term with $k \ge 1$ vanishes, so the sum collapses identically to $x^j$. -/
theorem szaszOp_asymptotic_expansion_pow_self (j : ℕ) {x : ℝ} (hx : 0 < x) (q : ℕ) (n : ℝ) :
    (∑ k ∈ Finset.range (q + 1),
      (1 / ((k ! : ℝ) * n ^ k)) * diffOp2Pow (j : ℤ) k (fun t : ℝ ↦ t ^ j) x) =
      x ^ j := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [diffOp2Pow_pow_self_nat (Nat.pos_of_ne_zero hk0) hx.ne', mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) hnot

/-- Explicit differential expression for $\mathcal{D}_0^{2k} f(x) = (x^k f^{(k)}(x))^{(k)}$. -/
theorem diffOp2Pow_zero_param (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Pow 0 k f x = iteratedDeriv k (fun t : ℝ ↦ t ^ k * iteratedDeriv k f t) x := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [diffOp2Pow_def, ite_eq_right hk, zpow_zero, one_mul]
    simp only [sub_zero, zpow_natCast]

/-- Explicit differential expression for $\mathcal{D}_1^{2k} f(x) = x (x^{k-1} f^{(k)}(x))^{(k)}$
($1 \le k$). -/
theorem diffOp2Pow_one_param {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Pow 1 k f x =
      x * iteratedDeriv k (fun t : ℝ ↦ t ^ (k - 1) * iteratedDeriv k f t) x := by
  rw [diffOp2Pow_def, ite_eq_right (by omega), zpow_one]
  congr 1
  have heq : (fun t : ℝ ↦ t ^ ((k : ℤ) - 1) * iteratedDeriv k f t) =
      fun t : ℝ ↦ t ^ (k - 1) * iteratedDeriv k f t := by
    ext t
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [heq]

/-- Complete asymptotic expansion for the classical Szász–Mirakjan–Durrmeyer operators $S_{n,0}$
at order $q \ge 1$ for $f \in E$ admitting `HasIteratedDerivAt (2 * q) f x` at $x > 0$. -/
theorem szaszOp_asymptotic_expansion_zero {q : ℕ} (hq : 1 ≤ q) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_deriv : HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦
      szaszOp n 0 f x -
        (f x + ∑ k ∈ Finset.Ico 1 (q + 1),
          (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) *
            iteratedDeriv k (fun t : ℝ ↦ t ^ k * iteratedDeriv k f t) x)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  simpa only [diffOp2Pow_zero_param] using szaszOp_asymptotic_expansion hq 0 hf hx hf_deriv

/-- Complete asymptotic expansion for the Phillips / genuine Szász–Mirakjan–Durrmeyer operators
$S_{n,1}$ at order $q \ge 1$ for $f \in E$ admitting `HasIteratedDerivAt (2 * q) f x` at $x > 0$. -/
theorem szaszOp_asymptotic_expansion_one {q : ℕ} (hq : 1 ≤ q) {f : ℝ → ℝ}
    (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_deriv : HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦
      szaszOp n 1 f x -
        (f x + ∑ k ∈ Finset.Ico 1 (q + 1),
          (x / ((k ! : ℝ) * (n : ℝ) ^ k)) *
            iteratedDeriv k (fun t : ℝ ↦ t ^ (k - 1) * iteratedDeriv k f t) x)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hbase := szaszOp_asymptotic_expansion hq 1 hf hx hf_deriv
  refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [diffOp2Pow_one_param hk1]
  ring

end AsymptoticExpansion

/-! ### 4. Simultaneous Approximation -/

section SimultaneousApproximation

/-- Asymptotic expansion coefficient $c_{k,j}(f, x) = \frac{1}{k!} (\mathcal{D}_j^{2k} f)(x)$. -/
noncomputable def asympCoeff (j : ℤ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (k ! : ℝ)) * diffOp2Pow j k f x

/-- Unfolding identity for `asympCoeff`. -/
lemma asympCoeff_def (j : ℤ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    asympCoeff j k f x = (1 / (k ! : ℝ)) * diffOp2Pow j k f x :=
  rfl

/-- Zeroth asymptotic coefficient: `asympCoeff j 0 f x = f x`. -/
@[simp, grind =]
lemma asympCoeff_zero (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : asympCoeff j 0 f x = f x := by
  simp [asympCoeff_def]

/-- Formula $c_{k,j}(f, x) = \frac{1}{k!} x^j (x^{k-j} f^{(k)}(x))^{(k)}$ for $1 \le k$. -/
lemma asympCoeff_eq_zpow_mul_iteratedDeriv (j : ℤ) {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) (x : ℝ) :
    asympCoeff j k f x =
      (1 / (k ! : ℝ)) * x ^ j *
        iteratedDeriv k (fun t ↦ t ^ ((k : ℤ) - j) * iteratedDeriv k f t) x := by
  rw [asympCoeff_def, diffOp2Pow_def, ite_eq_right (by omega), mul_assoc]

private lemma inv_factorial_mul_choose {k i : ℕ} (hik : i ≤ k) :
    (k ! : ℝ)⁻¹ * (k.choose i : ℝ) = (i ! : ℝ)⁻¹ * ((k - i)! : ℝ)⁻¹ := by
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hki_ne : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hch : (k.choose i : ℝ) * (i ! : ℝ) * ((k - i)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  field_simp [hk_ne, hi_ne, hki_ne]
  exact hch

/-- Explicit Leibniz formula for the $m$-th derivative $c_{k,j}^{(m)}(f, x)$ at $x \ne 0$
under `HasIteratedDerivAt (2 * k + m) f x`. -/
theorem iteratedDeriv_asympCoeff_eq_sum {j : ℤ} {k m : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : HasIteratedDerivAt (2 * k + m) f x) :
    iteratedDeriv m (asympCoeff j k f) x =
      ∑ i ∈ Finset.range (k + 1),
        (i ! : ℝ)⁻¹ * ((descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) / ((k - i)! : ℝ)) *
          x ^ i * iteratedDeriv (k + m + i) f x := by
  have hfun : asympCoeff j k f = fun t ↦ (k ! : ℝ)⁻¹ * diffOp2Pow j k f t := by
    ext t; simp [asympCoeff_def]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_diffOp2Pow_eq_sum hx hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [div_eq_mul_inv]
  calc
    (k ! : ℝ)⁻¹ *
        ((k.choose i : ℝ) * (descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) * x ^ i *
          iteratedDeriv (k + m + i) f x)
      = ((k ! : ℝ)⁻¹ * (k.choose i : ℝ)) *
          (descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) * x ^ i *
          iteratedDeriv (k + m + i) f x := by ring
    _ = (i ! : ℝ)⁻¹ *
          ((descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) * ((k - i)! : ℝ)⁻¹) *
          x ^ i * iteratedDeriv (k + m + i) f x := by
      rw [inv_factorial_mul_choose hik]; ring

private lemma simultaneous_asymp_main_alg (q m : ℕ) (j : ℤ) {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf_deriv : HasIteratedDerivAt (2 * q + 2 * m) f x) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
        (∑ k ∈ Finset.range (q + m + 1),
          (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x) =
    ∑ k ∈ Finset.range (q + 1), (n : ℝ) ^ (-(k : ℤ)) *
      ∑ i ∈ Finset.range (k + 1),
        (i ! : ℝ)⁻¹ *
          ((descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) / ((k - i)! : ℝ)) *
          x ^ i * iteratedDeriv (k + m + i) f x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hswap :
      (n : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          (∑ k ∈ Finset.range (q + m + 1),
            (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x) =
        ∑ k ∈ Finset.range (q + m + 1),
          ((1 / (k ! : ℝ)) * (n : ℝ) ^ ((m : ℤ) - k)) *
            ∑ l ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * diffOp2Pow (j - l) k f x := by
    rw [Finset.mul_sum]
    have hexp : ∀ l ∈ Finset.range (m + 1),
        (n : ℝ) ^ m * ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          ∑ k ∈ Finset.range (q + m + 1),
            (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x) =
          ∑ k ∈ Finset.range (q + m + 1),
            ((1 / (k ! : ℝ)) * (n : ℝ) ^ ((m : ℤ) - k)) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * diffOp2Pow (j - l) k f x) := by
      intro l _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow_nm : (n : ℝ) ^ m / (n : ℝ) ^ k = (n : ℝ) ^ ((m : ℤ) - k) := by
        rw [← zpow_natCast (n : ℝ) m, ← zpow_natCast (n : ℝ) k, zpow_sub₀ hn_pos.ne']
      calc
        (n : ℝ) ^ m * ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
            (1 / ((k ! : ℝ) * (n : ℝ) ^ k) * diffOp2Pow (j - l) k f x))
          = (1 / (k ! : ℝ)) * ((n : ℝ) ^ m / (n : ℝ) ^ k) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * diffOp2Pow (j - l) k f x) := by
            ring
        _ = _ := by rw [hpow_nm]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have hinner_diff : ∀ k ∈ Finset.range (q + m + 1),
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * diffOp2Pow (j - l) k f x =
      if k < m then 0
      else (k.descFactorial m : ℝ) * ∑ i ∈ Finset.range (k - m + 1),
        ((k - m).choose i : ℝ) *
          (descPochhammer ℝ (k - m - i)).eval ((k : ℝ) - j) * x ^ i *
          iteratedDeriv (k + i) f x := by
    intro k hk
    have hkq : k ≤ q + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkf : HasIteratedDerivAt (2 * k) f x := hf_deriv.of_le (by omega)
    have hsub_eq : ∀ l : ℕ, diffOp2Pow (j - l) k f x =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (descPochhammer ℝ (k - i)).eval ((k : ℝ) - j + l) * x ^ i *
            iteratedDeriv (k + i) f x := fun l ↦ by
      rw [diffOp2Pow_eq_sum hx hkf]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring_nf
    simp_rw [hsub_eq]
    exact simultaneous_shift_coeff_identity k m (j : ℝ) x (fun s ↦ iteratedDeriv s f x)
  rw [hswap, Finset.sum_congr rfl fun k hk ↦ by rw [hinner_diff k hk]]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ q + m + 1)]
  have hzero : ∑ k ∈ Finset.range m, ((1 / (k ! : ℝ)) * (n : ℝ) ^ ((m : ℤ) - k)) *
      (if k < m then 0
      else (k.descFactorial m : ℝ) * ∑ i ∈ Finset.range (k - m + 1),
        ((k - m).choose i : ℝ) *
          (descPochhammer ℝ (k - m - i)).eval ((k : ℝ) - j) * x ^ i *
          iteratedDeriv (k + i) f x) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [Finset.mem_range.mp hk]
  rw [hzero, zero_add]
  refine Finset.sum_nbij' (fun k ↦ k - m) (fun k' ↦ k' + m) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
  · intro k' hk'; rw [Finset.mem_range] at hk'; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k hk; rw [Finset.mem_Ico] at hk; omega
  · intro k' _; omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hmk : m ≤ k := hk.1
    set k' : ℕ := k - m
    have hnot_lt : ¬ k < m := by omega
    rw [ite_eq_right hnot_lt]
    have hfac_nat : k'.factorial * k.descFactorial m = k.factorial := by
      simpa [k'] using Nat.factorial_mul_descFactorial hmk
    have hk'_ne : (k' ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k'.factorial_ne_zero
    have hfac_div : (1 / (k ! : ℝ)) * (k.descFactorial m : ℝ) = (k' ! : ℝ)⁻¹ := by
      have hfac_R : (k' ! : ℝ) * (k.descFactorial m : ℝ) = (k ! : ℝ) := by
        exact_mod_cast hfac_nat
      have hdesc_ne : (k.descFactorial m : ℝ) ≠ 0 := fun h ↦ by
        rw [h, mul_zero] at hfac_R
        exact Nat.cast_ne_zero.mpr k.factorial_ne_zero hfac_R.symm
      rw [one_div, ← hfac_R, mul_inv_rev, mul_comm (k.descFactorial m : ℝ)⁻¹ _, mul_assoc,
        inv_mul_cancel₀ hdesc_ne, mul_one]
    have hpow_n : (n : ℝ) ^ ((m : ℤ) - k) = (n : ℝ) ^ (-(k' : ℤ)) := by
      congr 1; omega
    have hterm_inner :
        (k' ! : ℝ)⁻¹ * ∑ i ∈ Finset.range (k' + 1),
          (k'.choose i : ℝ) *
            (descPochhammer ℝ (k' - i)).eval ((k : ℝ) - j) * x ^ i *
            iteratedDeriv (k + i) f x =
        ∑ i ∈ Finset.range (k' + 1),
          (i ! : ℝ)⁻¹ *
            ((descPochhammer ℝ (k' - i)).eval ((k' : ℝ) + m - j) / ((k' - i)! : ℝ)) *
            x ^ i * iteratedDeriv (k' + m + i) f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik' : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hk_cast : (k : ℝ) = (k' : ℝ) + m := by
        have hk_eq : k = k' + m := by omega
        exact_mod_cast hk_eq
      have hidx : k + i = k' + m + i := by omega
      rw [hk_cast, hidx, div_eq_mul_inv]
      calc
        (k' ! : ℝ)⁻¹ *
            ((k'.choose i : ℝ) * (descPochhammer ℝ (k' - i)).eval ((k' : ℝ) + m - j) *
              x ^ i * iteratedDeriv (k' + m + i) f x)
          = ((k' ! : ℝ)⁻¹ * (k'.choose i : ℝ)) *
              (descPochhammer ℝ (k' - i)).eval ((k' : ℝ) + m - j) *
              x ^ i * iteratedDeriv (k' + m + i) f x := by ring
        _ = (i ! : ℝ)⁻¹ *
              ((descPochhammer ℝ (k' - i)).eval ((k' : ℝ) + m - j) * ((k' - i)! : ℝ)⁻¹) *
              x ^ i * iteratedDeriv (k' + m + i) f x := by
          rw [inv_factorial_mul_choose hik']; ring
    calc
      (1 / (k ! : ℝ)) * (n : ℝ) ^ ((m : ℤ) - k) *
          ((k.descFactorial m : ℝ) * ∑ i ∈ Finset.range (k' + 1),
            (k'.choose i : ℝ) * (descPochhammer ℝ (k' - i)).eval ((k : ℝ) - j) * x ^ i *
            iteratedDeriv (k + i) f x)
        = (n : ℝ) ^ (-(k' : ℤ)) *
            (((1 / (k ! : ℝ)) * (k.descFactorial m : ℝ)) * ∑ i ∈ Finset.range (k' + 1),
              (k'.choose i : ℝ) * (descPochhammer ℝ (k' - i)).eval ((k : ℝ) - j) * x ^ i *
              iteratedDeriv (k + i) f x) := by rw [hpow_n]; ring
      _ = (n : ℝ) ^ (-(k' : ℤ)) * _ := by rw [hfac_div, hterm_inner]

/-- Explicit simultaneous asymptotic expansion for all $q, m \in \mathbb{N}$ when $f \in E$ is
continuous at $x > 0$ and satisfies `HasIteratedDerivAt (2 * q + 2 * m) f x`:
$$(S_{n,j} f)^{(m)}(x) = \sum_{k=0}^q \frac{1}{n^k} \sum_{i=0}^k \frac{1}{i!}
\binom{k+m-j}{k-i} x^i f^{(k+m+i)}(x) + o(n^{-q}) \qquad (n \to \infty).$$ -/
theorem iteratedDeriv_szaszOp_asymptotic_expansion_explicit_of_continuousAt (q m : ℕ) (j : ℤ)
    {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousAt f x) (hf_deriv : HasIteratedDerivAt (2 * q + 2 * m) f x) :
    (fun n : ℕ ↦
      iteratedDeriv m (szaszOp n j f) x -
        ∑ k ∈ Finset.range (q + 1), (n : ℝ) ^ (-(k : ℤ)) *
          ∑ i ∈ Finset.range (k + 1),
            (i ! : ℝ)⁻¹ *
              ((descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) / ((k - i)! : ℝ)) *
              x ^ i * iteratedDeriv (k + m + i) f x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  obtain ⟨A, _, hfA⟩ := hf
  have h_each : ∀ l ∈ Finset.range (m + 1),
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          (szaszOp n (j - l) f x -
            ∑ k ∈ Finset.range (q + m + 1),
              (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-((q + m : ℕ) : ℤ)) := by
    intro l _
    have hf_qm : HasIteratedDerivAt (2 * (q + m)) f x := by
      simpa only [mul_add] using hf_deriv
    exact (szaszOp_asymptotic_expansion_of_continuousAt (q + m) (j - l) hfA.memExpGrowthUnion hx
      hf_cont hf_qm).const_mul_left _
  have h_sum_o :
      (fun n : ℕ ↦ ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          (szaszOp n (j - l) f x -
            ∑ k ∈ Finset.range (q + m + 1),
              (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-((q + m : ℕ) : ℤ)) := by
    simpa only [Finset.sum_fn] using Asymptotics.IsLittleO.sum h_each
  have h_mul_nm :
      (fun n : ℕ ↦ (n : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          (szaszOp n (j - l) f x -
            ∑ k ∈ Finset.range (q + m + 1),
              (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
    have hpow : (fun n : ℕ ↦ (n : ℝ) ^ m) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (m : ℤ) :=
      Asymptotics.isBigO_of_le atTop fun n ↦ by rw [zpow_natCast]
    have hprod := hpow.mul_isLittleO h_sum_o
    refine hprod.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← zpow_add₀ hn_pos.ne']
    congr 1; omega
  refine h_mul_nm.congr' ?_ EventuallyEq.rfl
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop A, eventually_ge_atTop 1]
    with n hAn hn1
  have hsub_mul :
      (n : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          (szaszOp n (j - l) f x -
            ∑ k ∈ Finset.range (q + m + 1),
              (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x) =
      ((n : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * szaszOp n (j - l) f x) -
        (n : ℝ) ^ m * ∑ l ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
            (∑ k ∈ Finset.range (q + m + 1),
              (1 / ((k ! : ℝ) * (n : ℝ) ^ k)) * diffOp2Pow (j - l) k f x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
  rw [hsub_mul, ← iteratedDeriv_szaszOp hAn j m hfA x,
    simultaneous_asymp_main_alg q m j hx.ne' hf_deriv hn1]

/-- Simultaneous asymptotic expansion theorem (generalized to all $q, m \in \mathbb{N}$ when $f$
is continuous at $x > 0$ and admits `HasIteratedDerivAt (2 * q + 2 * m) f x`):
$$(S_{n,j} f)^{(m)}(x) = \sum_{k=0}^q c_{k,j}^{(m)}(f, x)\, n^{-k} + o(n^{-q})
\qquad (n \to \infty).$$ -/
theorem iteratedDeriv_szaszOp_asymptotic_expansion_of_continuousAt (q m : ℕ) (j : ℤ)
    {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousAt f x) (hf_deriv : HasIteratedDerivAt (2 * q + 2 * m) f x) :
    (fun n : ℕ ↦
      iteratedDeriv m (szaszOp n j f) x -
        ∑ k ∈ Finset.range (q + 1),
          iteratedDeriv m (asympCoeff j k f) x * (n : ℝ) ^ (-(k : ℤ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hexp := iteratedDeriv_szaszOp_asymptotic_expansion_explicit_of_continuousAt q m j hf hx
    hf_cont hf_deriv
  refine hexp.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkm : HasIteratedDerivAt (2 * k + m) f x := hf_deriv.of_le (by omega)
  rw [iteratedDeriv_asympCoeff_eq_sum hx.ne' hkm, mul_comm]

/-- Simultaneous asymptotic expansion theorem: for $x > 0$ and $q, m \in \mathbb{N}$ with
$1 \le q + m$, if $f \in E$ admits `HasIteratedDerivAt (2 * q + 2 * m) f x`, then
$$(S_{n,j} f)^{(m)}(x) = \sum_{k=0}^q c_{k,j}^{(m)}(f, x)\, n^{-k} + o(n^{-q})
\qquad (n \to \infty).$$ -/
theorem iteratedDeriv_szaszOp_asymptotic_expansion {q m : ℕ} (hqm : 1 ≤ q + m) (j : ℤ)
    {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_deriv : HasIteratedDerivAt (2 * q + 2 * m) f x) :
    (fun n : ℕ ↦
      iteratedDeriv m (szaszOp n j f) x -
        ∑ k ∈ Finset.range (q + 1),
          iteratedDeriv m (asympCoeff j k f) x * (n : ℝ) ^ (-(k : ℤ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
  iteratedDeriv_szaszOp_asymptotic_expansion_of_continuousAt q m j hf hx
    (hf_deriv.continuousAt (by omega)) hf_deriv

/-- Explicit simultaneous asymptotic expansion for $x > 0$ and $q, m \in \mathbb{N}$ with
$1 \le q + m$, assuming $f \in E$ admits `HasIteratedDerivAt (2 * q + 2 * m) f x`:
$$(S_{n,j} f)^{(m)}(x) = \sum_{k=0}^q \frac{1}{n^k} \sum_{i=0}^k \frac{1}{i!}
\binom{k+m-j}{k-i} x^i f^{(k+m+i)}(x) + o(n^{-q}) \qquad (n \to \infty).$$ -/
theorem iteratedDeriv_szaszOp_asymptotic_expansion_explicit {q m : ℕ} (hqm : 1 ≤ q + m) (j : ℤ)
    {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_deriv : HasIteratedDerivAt (2 * q + 2 * m) f x) :
    (fun n : ℕ ↦
      iteratedDeriv m (szaszOp n j f) x -
        ∑ k ∈ Finset.range (q + 1), (n : ℝ) ^ (-(k : ℤ)) *
          ∑ i ∈ Finset.range (k + 1),
            (i ! : ℝ)⁻¹ *
              ((descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - j) / ((k - i)! : ℝ)) *
              x ^ i * iteratedDeriv (k + m + i) f x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) :=
  iteratedDeriv_szaszOp_asymptotic_expansion_explicit_of_continuousAt q m j hf hx
    (hf_deriv.continuousAt (by omega)) hf_deriv

/-- Simultaneous asymptotic expansion for classical Szász–Mirakjan–Durrmeyer operators
($j = 0$) at $x > 0$ and $q, m \in \mathbb{N}$ with $1 \le q + m$. -/
theorem iteratedDeriv_szaszOp_asymptotic_expansion_zero {q m : ℕ} (hqm : 1 ≤ q + m)
    {f : ℝ → ℝ} (hf : MemExpGrowthUnion f) {x : ℝ} (hx : 0 < x)
    (hf_deriv : HasIteratedDerivAt (2 * q + 2 * m) f x) :
    (fun n : ℕ ↦
      iteratedDeriv m (szaszOp n 0 f) x -
        ∑ k ∈ Finset.range (q + 1), (n : ℝ) ^ (-(k : ℤ)) *
          ∑ i ∈ Finset.range (k + 1),
            (i ! : ℝ)⁻¹ * (((k + m).choose (k - i) : ℝ)) *
              x ^ i * iteratedDeriv (k + m + i) f x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℤ)) := by
  have hexp := iteratedDeriv_szaszOp_asymptotic_expansion_explicit hqm 0 hf hx hf_deriv
  refine hexp.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hkmi : k - i ≤ k + m := by omega
  have hch : (descPochhammer ℝ (k - i)).eval ((k : ℝ) + m - (0 : ℤ)) / ((k - i)! : ℝ) =
      ((k + m).choose (k - i) : ℝ) := by
    rw [Int.cast_zero, sub_zero, show (k : ℝ) + m = ((k + m : ℕ) : ℝ) by push_cast; ring,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    have hki_ne : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
    push_cast
    field_simp [hki_ne]
  rw [hch]

end SimultaneousApproximation

/-! ### 5. Non-Vacuity Witnesses on Genuine Intended-Domain Functions -/

section Witnesses

/-- Non-polynomial intended-domain witness: `Real.exp` belongs to `MemExpGrowthUnion` and has
pointwise derivatives of every order. -/
theorem witness_exp_memExpGrowthUnion :
    MemExpGrowthUnion Real.exp ∧ ∀ k : ℕ, HasIteratedDerivAt k Real.exp 1 := by
  refine ⟨?_, fun k ↦ ContDiffAt.hasIteratedDerivAt (Real.contDiff_exp.contDiffAt.of_le le_top)⟩
  exact (MemExpGrowthClass.exp zero_le_one).memExpGrowthUnion.congr fun t _ ↦ by
    simp [one_mul]

/-- Joint intended-domain witness for `szaszOp_asymptotic_expansion` on `f = Real.exp` at
`q = 1`, `j = 3`, `x = 1`, with explicit nonzero `k = 1` asymptotic coefficient `-Real.exp 1`. -/
theorem witness_exp_szaszOp_asymptotic_expansion :
    diffOp2Pow 3 1 Real.exp 1 = -Real.exp 1 ∧
      -Real.exp 1 ≠ 0 ∧
      (fun n : ℕ ↦ szaszOp n 3 Real.exp 1 - (Real.exp 1 + (-Real.exp 1) / n)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℤ) := by
  have hexp_all := witness_exp_memExpGrowthUnion
  have hd : DifferentiableAt ℝ (deriv Real.exp) 1 := by
    simp
  have hcoeff : diffOp2Pow 3 1 Real.exp 1 = -Real.exp 1 := by
    rw [diffOp2Pow_one one_ne_zero hd, diffOp2_def]
    have hd1 : deriv Real.exp 1 = Real.exp 1 := by simp
    have hd2 : deriv (deriv Real.exp) 1 = Real.exp 1 := by simp
    rw [hd1, hd2]
    ring
  refine ⟨hcoeff, neg_ne_zero.mpr (Real.exp_pos 1).ne', ?_⟩
  have hbase := szaszOp_asymptotic_expansion (q := 1) (le_refl 1) 3 hexp_all.1 zero_lt_one
    (hexp_all.2 2)
  refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  simp only [show (1 : ℕ) + 1 = 2 by rfl, Nat.Ico_succ_singleton, Finset.sum_singleton,
    Nat.factorial_one, Nat.cast_one, one_mul, pow_one, hcoeff]
  ring

/-- Joint intended-domain witness for `iteratedDeriv_szaszOp_asymptotic_expansion` on
`f = Real.exp` at `q = 1`, `m = 1`, `j = 3`, `x = 1`, with explicit nonzero coefficients. -/
theorem witness_exp_iteratedDeriv_szaszOp_asymptotic_expansion :
    iteratedDeriv 1 (asympCoeff 3 0 Real.exp) 1 = Real.exp 1 ∧
      iteratedDeriv 1 (asympCoeff 3 1 Real.exp) 1 = 0 ∧
      (fun n : ℕ ↦ iteratedDeriv 1 (szaszOp n 3 Real.exp) 1 - Real.exp 1) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℤ) := by
  have hexp_all := witness_exp_memExpGrowthUnion
  have hc0 : iteratedDeriv 1 (asympCoeff 3 0 Real.exp) 1 = Real.exp 1 := by
    have hfun : asympCoeff 3 0 Real.exp = Real.exp := funext fun t ↦ asympCoeff_zero 3 Real.exp t
    rw [hfun, iteratedDeriv_one, Real.deriv_exp]
  have hc1 : iteratedDeriv 1 (asympCoeff 3 1 Real.exp) 1 = 0 := by
    rw [iteratedDeriv_asympCoeff_eq_sum one_ne_zero (hexp_all.2 3)]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [descPochhammer_one, iteratedDeriv_eq_iterate]
    ring
  refine ⟨hc0, hc1, ?_⟩
  have hbase := iteratedDeriv_szaszOp_asymptotic_expansion (q := 1) (m := 1) (by omega) 3
    hexp_all.1 zero_lt_one (hexp_all.2 4)
  refine hbase.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
  simp

/-- Joint intended-domain witness for Sikkema's lemma on the genuine non-polynomial rational
function `f t = (1 + t ^ 2)⁻¹` (which belongs to `MemSikkemaDecayClass 2 1` and hence to
`MemSikkemaClass 2 1`) under the generalized Szász–Mirakjan–Durrmeyer operators `S_{n,2}` at
`x = 1`. -/
theorem witness_sikkema_asymptotic :
    MemSikkemaDecayClass 2 1 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ∧
      (fun n : ℕ ↦
        szaszOp n 2 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 1 -
          ∑ s ∈ Finset.range 3,
            (iteratedDeriv s (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 1 / (s ! : ℝ)) *
              szaszOp n 2 (fun t ↦ (t - 1) ^ s) 1) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℤ) := by
  let f : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  have hcd : ContDiff ℝ ⊤ f :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun t ↦ by positivity
  have hdec : MemSikkemaDecayClass 2 1 f := by
    refine ⟨fun R ↦ (isCompact_Icc.image hcd.continuous).isBounded,
      hcd.continuous.continuousWithinAt,
      ContDiffAt.hasIteratedDerivAt (hcd.contDiffAt.of_le le_top), ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have h1t : t ^ 2 ≤ 1 + t ^ 2 := le_add_of_nonneg_left zero_le_one
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
      Real.norm_of_nonneg (zpow_pos ht_pos _).le, one_mul, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos ht_pos 2) h1t
  have hmemA : MemExpGrowthClass 1 f := by
    refine MemExpGrowthClass.bounded_continuousOn zero_le_one hcd.continuous.continuousOn
      ⟨1, fun t _ ↦ ?_⟩
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))
  let M : Submodule ℝ (ℝ → ℝ) := expGrowthSubmodule 1 zero_le_one
  have hpsi : ∀ s ≤ 4, (fun t : ℝ ↦ (t - 1) ^ s) ∈ M := fun s _ ↦ by
    have hexp : (fun t : ℝ ↦ (t - 1) ^ s) =
        ∑ r ∈ Finset.range (s + 1), ((s.choose r : ℝ) * (-1) ^ (s - r)) • (fun t : ℝ ↦ t ^ r) := by
      ext t
      rw [Finset.sum_apply, sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    exact Submodule.sum_mem M fun r _ ↦ Submodule.smul_mem M _
      ((mem_expGrowthSubmodule_iff zero_le_one).mpr (MemExpGrowthClass.pow zero_lt_one r))
  let L : ℕ → M →ₗ[ℝ] (ℝ → ℝ) := fun n ↦
    if h1n : (1 : ℝ) < (n : ℝ) then szaszOpLinearMap zero_le_one h1n 2 else 0
  have hpos : ∀ᶠ n in atTop, ∀ g : M, (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (g : ℝ → ℝ) t) → 0 ≤ L n g 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn g hg
    have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    simpa only [L, M, h1n, ↓reduceDIte, szaszOpLinearMap_apply] using
      szaszOp_nonneg (by positivity) 2 hg zero_le_one
  have hM_mom : ∀ s (hs : s ≤ 4),
      (fun n : ℕ ↦ L n ⟨fun t ↦ (t - 1) ^ s, hpsi s hs⟩ 1) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(((s + 1) / 2 : ℕ) : ℤ)) := fun s hs ↦ by
    refine (szaszOp_centralMoment_isBigO zero_le_one 2 s).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    simp only [L, M, h1n, ↓reduceDIte, szaszOpLinearMap_apply]
  have hfM : f ∈ M := (mem_expGrowthSubmodule_iff zero_le_one).mpr hmemA
  have hsik := sikkema_asymptotic_of_moments (q := 1) L hpos hpsi hM_mom hfM
    hdec.memSikkemaClass
  refine ⟨hdec, hsik.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  simp only [L, M, h1n, ↓reduceDIte, szaszOpLinearMap_apply]
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ (iteratedDeriv s f 1 / (s ! : ℝ)) *
    szaszOp n 2 (fun t ↦ (t - 1) ^ s) 1) 3]

end Witnesses

end Papers.arxiv_2407_16474
