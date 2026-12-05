module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.BasicProperties
public import Papers.arxiv_2403_07206.DeltaRegularization
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Section 6: Regular Algebra $\widehat{\mathcal{R}}_\rho(\Omega)$

This module formalizes Section 6, Definition 6.1 ("Regular Algebra")
and Theorem 6.2(i)–(ii) of Todor D. Todorov, *Non-Standard Version of Egorov Algebra of
Generalized Functions* (`arXiv:2403.07206v1`), together with the exponential convolution
fixed-point and non-polynomial lemmas used for the counterexample $f(x) = e^{x_1}$ to the converse
inclusions in Corollary 5.4(ii) and Theorem 6.2(iii).

## Main declarations

- `Papers.arxiv_2403_07206.sigmaSmoothSet`, `Papers.arxiv_2403_07206.sigmaSmoothSubalgebra`:
  ${}^\sigma\mathcal{E}(\Omega) = \{{}^*f : f \in \mathcal{E}(\Omega)\} \subseteq
  {}^*\mathcal{E}(\Omega)$ (Definition 6.1).
- `Papers.arxiv_2403_07206.moderateScalarSet`, `Papers.arxiv_2403_07206.moderateScalarSubring`,
  `Papers.arxiv_2403_07206.moderateScalarSubalgebra`:
  $\mathcal{M}_\rho = \{\xi \in {}^*\mathbb{C} : \exists n \in \mathbb{N},\; |\xi| \le \rho^{-n}\}$
  (Definition 6.1).
- `Papers.arxiv_2403_07206.regularSubring`, `Papers.arxiv_2403_07206.regularSubalgebra`,
  `Papers.arxiv_2403_07206.hatRegularSet`, `Papers.arxiv_2403_07206.hatRegularSubalgebra`:
  the $\rho$-regular subring $\mathcal{R}_\rho(\Omega) =
  {}^\sigma\mathcal{E}(\Omega)(\mathcal{M}_\rho) \subseteq {}^*\mathcal{E}(\Omega)$ and quotient
  algebra $\widehat{\mathcal{R}}_\rho(\Omega) = \{\widehat{f} : f \in \mathcal{R}_\rho(\Omega)\}$
  (Definition 6.1).
- `Papers.arxiv_2403_07206.starSmoothPartialDeriv_mem_regularSubring`,
  `Papers.arxiv_2403_07206.starSmoothMultiDeriv_mem_regularSubring`,
  `Papers.arxiv_2403_07206.egorovPartialDeriv_mem_hatRegularSubalgebra`,
  `Papers.arxiv_2403_07206.egorovMultiDeriv_mem_hatRegularSubalgebra`:
  Theorem 6.2(i) — $\widehat{\mathcal{R}}_\rho(\Omega)$ is a differential $\mathbb{C}$-subalgebra
  of $\widehat{{}^*\mathcal{E}}(\Omega)$.
- `Papers.arxiv_2403_07206.exists_moderate_bound_of_mem_hatRegularSubalgebra`:
  Theorem 6.2(ii) — for every $\widehat{f} \in \widehat{\mathcal{R}}_\rho(\Omega)$ and
  $\xi \in \mu(\Omega)$, there exists $n \in \mathbb{N}$ ($n \ge 1$) such that
  $|\partial^\alpha \widehat{f}(\xi)| \le \rho^{-n}$ for all $\alpha \in \mathbb{N}_0^d$.
- `Papers.arxiv_2403_07206.exists_mem_hatRegularSubalgebra_notMem_sigma`,
  `Papers.arxiv_2403_07206.exists_mem_hatRegularSubalgebra_delta_notMem_sigma`:
  strict containment $\sigma[\mathcal{E}(\Omega)] \subsetneq \widehat{\mathcal{R}}_\rho(\Omega)$
  via $\rho^{-1} \in \mathcal{M}_\rho$.
- `Papers.arxiv_2403_07206.expFirstCoordFun`, `Papers.arxiv_2403_07206.expFirstCoordCont`,
  `Papers.arxiv_2403_07206.expFirstCoordSmooth`,
  `Papers.arxiv_2403_07206.starConvContinuous_expFirstCoordCont`,
  `Papers.arxiv_2403_07206.expFirstCoordSmooth_notMem_polynomialSubalgebra`:
  the smooth function $f(x) = e^{x_1}$ satisfies ${}^*f \star \Delta = {}^*f$ and
  $f \notin \mathbb{C}[\Omega]$ on any nonempty open set $\Omega \subseteq \mathbb{R}^d$.
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Convolution Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Section 6, Definition 6.1: Moderate Scalars and Regular Algebras -/

/-- The quotient projection `mkEgorov U Ω` viewed as a `ℂ`-algebra homomorphism. -/
def mkEgorovComplex (Ω : Opens (EucSpace d)) : StarSmoothMap U Ω →ₐ[ℂ] EgorovAlgebra U Ω :=
  Ideal.Quotient.mkₐ ℂ (negligibleIdeal U Ω)
@[simp] theorem mkEgorovComplex_apply (Ω : Opens (EucSpace d)) (f : StarSmoothMap U Ω) :
    mkEgorovComplex U Ω f = mkEgorov U Ω f := (mkEgorov_def U Ω f).symm
theorem coe_mkEgorovComplex (Ω : Opens (EucSpace d)) :
    (mkEgorovComplex U Ω : StarSmoothMap U Ω → EgorovAlgebra U Ω) = mkEgorov U Ω :=
  funext (mkEgorovComplex_apply U Ω)

/-- Definition 6.1: The standard copy
${}^\sigma\mathcal{E}(\Omega) = \{{}^*f : f \in \mathcal{E}(\Omega)\} \subseteq
{}^*\mathcal{E}(\Omega)$. -/
def sigmaSmoothSet (Ω : Opens (EucSpace d)) : Set (StarSmoothMap U Ω) :=
  Set.range (starSmoothOfStandard U Ω)
theorem sigmaSmoothSet_def (Ω : Opens (EucSpace d)) :
    sigmaSmoothSet U Ω = Set.range (starSmoothOfStandard U Ω) := by rfl
@[simp] theorem mem_sigmaSmoothSet_iff {Ω : Opens (EucSpace d)} {f : StarSmoothMap U Ω} :
    f ∈ sigmaSmoothSet U Ω ↔ ∃ g : SmoothMap Ω ℂ, (g : StarSmoothMap U Ω) = f := by
  rw [sigmaSmoothSet_def, Set.mem_range]; simp only [starSmoothOfStandard_apply]

/-- Definition 6.1: ${}^\sigma\mathcal{E}(\Omega)$ as a
$\mathbb{C}$-subalgebra of ${}^*\mathcal{E}(\Omega)$. -/
def sigmaSmoothSubalgebra (Ω : Opens (EucSpace d)) : Subalgebra ℂ (StarSmoothMap U Ω) :=
  (starSmoothOfStandard U Ω).range
theorem sigmaSmoothSubalgebra_def (Ω : Opens (EucSpace d)) :
    sigmaSmoothSubalgebra U Ω = (starSmoothOfStandard U Ω).range := by rfl
@[simp] theorem coe_sigmaSmoothSubalgebra (Ω : Opens (EucSpace d)) :
    (sigmaSmoothSubalgebra U Ω : Set (StarSmoothMap U Ω)) = sigmaSmoothSet U Ω := by rfl
@[simp] theorem mem_sigmaSmoothSubalgebra_iff {Ω : Opens (EucSpace d)} {f : StarSmoothMap U Ω} :
    f ∈ sigmaSmoothSubalgebra U Ω ↔ f ∈ sigmaSmoothSet U Ω := Iff.rfl

@[simp] theorem starComplexAbs_zero : starComplexAbs U (0 : StarComplex U) = 0 := by
  have h : (0 : StarComplex U) = ((0 : ℂ) : StarComplex U) := rfl
  rw [h, starComplexAbs_const, norm_zero]; rfl
@[simp] theorem starComplexAbs_one : starComplexAbs U (1 : StarComplex U) = 1 := by
  have h : (1 : StarComplex U) = ((1 : ℂ) : StarComplex U) := rfl
  rw [h, starComplexAbs_const, norm_one]; rfl
@[simp] theorem starComplexAbs_neg (c : StarComplex U) :
    starComplexAbs U (-c) = starComplexAbs U c := by
  induction c using Filter.Germ.inductionOn with | h c =>
    rw [← Filter.Germ.coe_neg, starComplexAbs_coe, starComplexAbs_coe]
    congr 1; funext i; exact norm_neg (c i)
@[simp] theorem starComplexAbs_mul (c₁ c₂ : StarComplex U) :
    starComplexAbs U (c₁ * c₂) = starComplexAbs U c₁ * starComplexAbs U c₂ := by
  induction c₁ using Filter.Germ.inductionOn with | h c₁ =>
  induction c₂ using Filter.Germ.inductionOn with | h c₂ =>
    rw [← Filter.Germ.coe_mul, starComplexAbs_coe, starComplexAbs_coe, starComplexAbs_coe,
      ← Filter.Germ.coe_mul]
    congr 1; funext i; exact norm_mul (c₁ i) (c₂ i)
theorem starComplexAbs_nonneg (c : StarComplex U) : 0 ≤ starComplexAbs U c := by
  induction c using Filter.Germ.inductionOn with | h c =>
    rw [starComplexAbs_coe]
    change ((fun _ : I ↦ (0 : ℝ)) : StarReal U) ≤ ((fun i ↦ ‖c i‖) : StarReal U)
    rw [Filter.Germ.coe_le]; exact Filter.Eventually.of_forall fun i ↦ norm_nonneg (c i)
theorem starComplexAbs_add_le (c₁ c₂ : StarComplex U) :
    starComplexAbs U (c₁ + c₂) ≤ starComplexAbs U c₁ + starComplexAbs U c₂ := by
  induction c₁ using Filter.Germ.inductionOn with | h c₁ =>
  induction c₂ using Filter.Germ.inductionOn with | h c₂ =>
    rw [← Filter.Germ.coe_add, starComplexAbs_coe, starComplexAbs_coe, starComplexAbs_coe,
      ← Filter.Germ.coe_add, Filter.Germ.coe_le]
    exact Filter.Eventually.of_forall fun i ↦ norm_add_le (c₁ i) (c₂ i)
theorem starComplexAbs_sum_le {κ : Type*} (s : Finset κ) (f : κ → StarComplex U) :
    starComplexAbs U (∑ k ∈ s, f k) ≤ ∑ k ∈ s, starComplexAbs U (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.sum_insert hks]
    exact (starComplexAbs_add_le U (f k) _).trans (add_le_add (le_refl _) ih)

private theorem le_const_of_isInfinitesimalReal {ρ : StarReal U}
    (hinf : IsInfinitesimalReal U ρ) {r : ℝ} (hr : 0 < r) : ρ ≤ (r : StarReal U) := by
  induction ρ using Filter.Germ.inductionOn with | h ρ =>
    rw [isInfinitesimalReal_iff, U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
    change ((fun i ↦ ρ i) : StarReal U) ≤ ((fun _ : I ↦ r) : StarReal U); rw [Filter.Germ.coe_le]
    filter_upwards [hinf.eventually (Metric.ball_mem_nhds 0 hr)] with i hi
    exact ((le_abs_self (ρ i)).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hi)).le

private theorem const_le_inv_of_isInfinitesimalReal {ρ : StarReal U}
    (hpos : 0 < ρ) (hinf : IsInfinitesimalReal U ρ) (M : ℝ) : (M : StarReal U) ≤ ρ⁻¹ := by
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hρ_le := le_const_of_isInfinitesimalReal U hinf (one_div_pos.mpr hB_pos)
  induction ρ using Filter.Germ.inductionOn with | h ρ =>
    change ((fun _ : I ↦ M) : StarReal U) ≤ ((fun i ↦ (ρ i)⁻¹) : StarReal U)
    rw [Filter.Germ.coe_le]
    filter_upwards [Filter.Germ.coe_lt.mp hpos, Filter.Germ.coe_le.mp hρ_le] with i hi_pos hi_le
    have hB_inv : B ≤ (ρ i)⁻¹ := by
      simpa [one_div_one_div] using one_div_le_one_div_of_le hi_pos hi_le
    exact (le_max_left M 1).trans hB_inv

private theorem inv_pow_mono_of_isInfinitesimalReal {ρ : StarReal U}
    (hpos : 0 < ρ) (hinf : IsInfinitesimalReal U ρ) {m n : ℕ} (hmn : m ≤ n) :
    (ρ ^ m)⁻¹ ≤ (ρ ^ n)⁻¹ := by
  have hρ1 : ρ ≤ (1 : StarReal U) := le_const_of_isInfinitesimalReal U hinf zero_lt_one
  induction ρ using Filter.Germ.inductionOn with | h ρ =>
    change ((fun i ↦ (ρ i ^ m)⁻¹) : StarReal U) ≤ ((fun i ↦ (ρ i ^ n)⁻¹) : StarReal U)
    rw [Filter.Germ.coe_le]
    filter_upwards [Filter.Germ.coe_lt.mp hpos, Filter.Germ.coe_le.mp hρ1] with i hi_pos hi_le1
    exact inv_anti₀ (pow_pos hi_pos n) (pow_le_pow_of_le_one hi_pos.le hi_le1 hmn)

private theorem inv_pow_pos_of_pos {ρ : StarReal U} (hpos : 0 < ρ) (n : ℕ) : 0 < (ρ ^ n)⁻¹ := by
  induction ρ using Filter.Germ.inductionOn with | h ρ =>
    change ((fun _ : I ↦ (0 : ℝ)) : StarReal U) < ((fun i ↦ (ρ i ^ n)⁻¹) : StarReal U)
    rw [Filter.Germ.coe_lt]
    filter_upwards [Filter.Germ.coe_lt.mp hpos] with i hi; exact inv_pos.mpr (pow_pos hi n)

private theorem inv_pow_mul_inv_pow (ρ : StarReal U) (m n : ℕ) :
    (ρ ^ m)⁻¹ * (ρ ^ n)⁻¹ = (ρ ^ (m + n))⁻¹ := by
  induction ρ using Filter.Germ.inductionOn with | h ρ =>
    change ((fun i ↦ (ρ i ^ m)⁻¹ * (ρ i ^ n)⁻¹) : StarReal U) =
      ((fun i ↦ (ρ i ^ (m + n))⁻¹) : StarReal U)
    congr 1; funext i; rw [pow_add, mul_inv]

/-- Definition 6.1: The set of $\rho$-moderate scalars
$\mathcal{M}_\rho = \{\xi \in {}^*\mathbb{C} : \exists n \in \mathbb{N},\; |\xi| \le \rho^{-n}\}$.
-/
def moderateScalarSet (ρ : StarReal U) : Set (StarComplex U) :=
  {c : StarComplex U | ∃ n : ℕ, starComplexAbs U c ≤ (ρ ^ n)⁻¹}
theorem moderateScalarSet_def (ρ : StarReal U) :
    moderateScalarSet U ρ =
      {c : StarComplex U | ∃ n : ℕ, starComplexAbs U c ≤ (ρ ^ n)⁻¹} := by rfl
@[simp] theorem mem_moderateScalarSet_iff {ρ : StarReal U} {c : StarComplex U} :
    c ∈ moderateScalarSet U ρ ↔ ∃ n : ℕ, starComplexAbs U c ≤ (ρ ^ n)⁻¹ := Iff.rfl

/-- For positive infinitesimal $\rho$, membership in $\mathcal{M}_\rho$ holds with a strictly
positive exponent $n \in \mathbb{N}$ ($n \ge 1$). -/
theorem mem_moderateScalarSet_iff_exists_pos {ρ : StarReal U} (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) {c : StarComplex U} :
    c ∈ moderateScalarSet U ρ ↔ ∃ n : ℕ, 0 < n ∧ starComplexAbs U c ≤ (ρ ^ n)⁻¹ := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.succ_pos n,
      hn.trans (inv_pow_mono_of_isInfinitesimalReal U hpos hinf (Nat.le_succ n))⟩
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩
theorem zero_mem_moderateScalarSet (ρ : StarReal U) :
    (0 : StarComplex U) ∈ moderateScalarSet U ρ :=
  ⟨0, by rw [starComplexAbs_zero, pow_zero, inv_one]; exact zero_le_one⟩
theorem one_mem_moderateScalarSet (ρ : StarReal U) :
    (1 : StarComplex U) ∈ moderateScalarSet U ρ :=
  ⟨0, by rw [starComplexAbs_one, pow_zero, inv_one]⟩
theorem neg_mem_moderateScalarSet {ρ : StarReal U} {c : StarComplex U}
    (hc : c ∈ moderateScalarSet U ρ) : -c ∈ moderateScalarSet U ρ := by
  rcases hc with ⟨n, hn⟩; exact ⟨n, by rwa [starComplexAbs_neg]⟩
theorem mul_mem_moderateScalarSet {ρ : StarReal U} (hpos : 0 < ρ)
    {c₁ c₂ : StarComplex U} (hc₁ : c₁ ∈ moderateScalarSet U ρ)
    (hc₂ : c₂ ∈ moderateScalarSet U ρ) : c₁ * c₂ ∈ moderateScalarSet U ρ := by
  rcases hc₁ with ⟨n₁, hn₁⟩; rcases hc₂ with ⟨n₂, hn₂⟩
  refine ⟨n₁ + n₂, ?_⟩; rw [starComplexAbs_mul, ← inv_pow_mul_inv_pow U ρ n₁ n₂]
  exact mul_le_mul hn₁ hn₂ (starComplexAbs_nonneg U c₂) (inv_pow_pos_of_pos U hpos n₁).le

theorem add_mem_moderateScalarSet {ρ : StarReal U} (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) {c₁ c₂ : StarComplex U}
    (hc₁ : c₁ ∈ moderateScalarSet U ρ) (hc₂ : c₂ ∈ moderateScalarSet U ρ) :
    c₁ + c₂ ∈ moderateScalarSet U ρ := by
  rcases hc₁ with ⟨n₁, hn₁⟩; rcases hc₂ with ⟨n₂, hn₂⟩
  let N := max n₁ n₂
  refine ⟨N + 1, ?_⟩
  have h₁ := hn₁.trans (inv_pow_mono_of_isInfinitesimalReal U hpos hinf (le_max_left n₁ n₂))
  have h₂ := hn₂.trans (inv_pow_mono_of_isInfinitesimalReal U hpos hinf (le_max_right n₁ n₂))
  have h2 : ((2 : ℝ) : StarReal U) ≤ ρ⁻¹ := const_le_inv_of_isInfinitesimalReal U hpos hinf 2
  have hN_nonneg : 0 ≤ (ρ ^ N)⁻¹ := (inv_pow_pos_of_pos U hpos N).le
  calc
    starComplexAbs U (c₁ + c₂)
        ≤ starComplexAbs U c₁ + starComplexAbs U c₂ := starComplexAbs_add_le U c₁ c₂
    _ ≤ (ρ ^ N)⁻¹ + (ρ ^ N)⁻¹ := add_le_add h₁ h₂
    _ = (ρ ^ N)⁻¹ * ((2 : ℝ) : StarReal U) := by
          induction ρ using Filter.Germ.inductionOn with | h ρ =>
            change ((fun i ↦ (ρ i ^ N)⁻¹ + (ρ i ^ N)⁻¹) : StarReal U) =
              ((fun i ↦ (ρ i ^ N)⁻¹ * 2) : StarReal U)
            congr 1; funext i; ring
    _ ≤ (ρ ^ N)⁻¹ * (ρ ^ 1)⁻¹ := by rw [pow_one]; exact mul_le_mul_of_nonneg_left h2 hN_nonneg
    _ = (ρ ^ (N + 1))⁻¹ := inv_pow_mul_inv_pow U ρ N 1

theorem coe_complex_mem_moderateScalarSet {ρ : StarReal U} (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) (c : ℂ) : (c : StarComplex U) ∈ moderateScalarSet U ρ :=
  ⟨1, by
    rw [starComplexAbs_const, pow_one]
    exact const_le_inv_of_isInfinitesimalReal U hpos hinf ‖c‖⟩

/-- Definition 6.1: $\mathcal{M}_\rho$ bundled as a subring of
${}^*\mathbb{C}$ when $\rho > 0$ is infinitesimal. -/
def moderateScalarSubring (ρ : StarReal U) (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) : Subring (StarComplex U) where
  carrier := moderateScalarSet U ρ
  mul_mem' := mul_mem_moderateScalarSet U hpos
  one_mem' := one_mem_moderateScalarSet U ρ
  add_mem' := add_mem_moderateScalarSet U hpos hinf
  zero_mem' := zero_mem_moderateScalarSet U ρ
  neg_mem' := neg_mem_moderateScalarSet U
@[simp] theorem coe_moderateScalarSubring (ρ : StarReal U) (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) :
    (moderateScalarSubring U ρ hpos hinf : Set (StarComplex U)) = moderateScalarSet U ρ := by rfl
@[simp] theorem mem_moderateScalarSubring_iff {ρ : StarReal U} (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) {c : StarComplex U} :
    c ∈ moderateScalarSubring U ρ hpos hinf ↔ c ∈ moderateScalarSet U ρ := Iff.rfl

/-- Definition 6.1: $\mathcal{M}_\rho$ bundled as a
$\mathbb{C}$-subalgebra of ${}^*\mathbb{C}$ when $\rho > 0$ is infinitesimal. -/
def moderateScalarSubalgebra (ρ : StarReal U) (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) : Subalgebra ℂ (StarComplex U) where
  toSubsemiring := (moderateScalarSubring U ρ hpos hinf).toSubsemiring
  algebraMap_mem' := coe_complex_mem_moderateScalarSet U hpos hinf
@[simp] theorem coe_moderateScalarSubalgebra (ρ : StarReal U) (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) :
    (moderateScalarSubalgebra U ρ hpos hinf : Set (StarComplex U)) = moderateScalarSet U ρ := by
  rfl

/-- Definition 6.1: The subring
$\mathcal{R}_\rho(\Omega) = {}^\sigma\mathcal{E}(\Omega)(\mathcal{M}_\rho)$ of
${}^*\mathcal{E}(\Omega)$ generated by ${}^\sigma\mathcal{E}(\Omega) \cup \mathcal{M}_\rho$. -/
def regularSubring (Ω : Opens (EucSpace d)) (ρ : StarReal U) : Subring (StarSmoothMap U Ω) :=
  Subring.closure
    (sigmaSmoothSet U Ω ∪
      algebraMap (StarComplex U) (StarSmoothMap U Ω) '' moderateScalarSet U ρ)
theorem regularSubring_def (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    regularSubring U Ω ρ =
      Subring.closure
        (sigmaSmoothSet U Ω ∪
          algebraMap (StarComplex U) (StarSmoothMap U Ω) '' moderateScalarSet U ρ) := by rfl
theorem starSmoothOfStandard_mem_regularSubring {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    (f : SmoothMap Ω ℂ) : (f : StarSmoothMap U Ω) ∈ regularSubring U Ω ρ := by
  rw [regularSubring_def]
  exact Subring.subset_closure (Or.inl ((mem_sigmaSmoothSet_iff U).mpr ⟨f, rfl⟩))
theorem algebraMap_moderate_mem_regularSubring {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    {c : StarComplex U} (hc : c ∈ moderateScalarSet U ρ) :
    algebraMap (StarComplex U) (StarSmoothMap U Ω) c ∈ regularSubring U Ω ρ :=
  Subring.subset_closure (Or.inr ⟨c, hc, rfl⟩)

/-- Definition 6.1: $\mathcal{R}_\rho(\Omega)$ as a
$\mathbb{C}$-subalgebra of ${}^*\mathcal{E}(\Omega)$. -/
def regularSubalgebra (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    Subalgebra ℂ (StarSmoothMap U Ω) where
  toSubsemiring := (regularSubring U Ω ρ).toSubsemiring
  algebraMap_mem' c :=
    starSmoothOfStandard_mem_regularSubring U ρ (algebraMap ℂ (SmoothMap Ω ℂ) c)
theorem regularSubalgebra_def (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    (regularSubalgebra U Ω ρ).toSubsemiring = (regularSubring U Ω ρ).toSubsemiring := by rfl
@[simp] theorem coe_regularSubalgebra (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    (regularSubalgebra U Ω ρ : Set (StarSmoothMap U Ω)) =
      (regularSubring U Ω ρ : Set (StarSmoothMap U Ω)) := by rfl
@[simp] theorem mem_regularSubalgebra_iff {Ω : Opens (EucSpace d)} {ρ : StarReal U}
    {f : StarSmoothMap U Ω} : f ∈ regularSubalgebra U Ω ρ ↔ f ∈ regularSubring U Ω ρ := Iff.rfl

/-- Definition 6.1: The set
$\widehat{\mathcal{R}}_\rho(\Omega) = \{\widehat{f} : f \in \mathcal{R}_\rho(\Omega)\} \subseteq
\widehat{{}^*\mathcal{E}}(\Omega)$ of $\rho$-regular generalized functions. -/
def hatRegularSet (Ω : Opens (EucSpace d)) (ρ : StarReal U) : Set (EgorovAlgebra U Ω) :=
  hatSet U (regularSubring U Ω ρ : Set (StarSmoothMap U Ω))
theorem hatRegularSet_def (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    hatRegularSet U Ω ρ = hatSet U (regularSubring U Ω ρ : Set (StarSmoothMap U Ω)) := by rfl

/-- Definition 6.1: The algebra of $\rho$-regular generalized
functions $\widehat{\mathcal{R}}_\rho(\Omega) = \{\widehat{f} : f \in \mathcal{R}_\rho(\Omega)\}$
as a $\mathbb{C}$-subalgebra of $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def hatRegularSubalgebra (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    Subalgebra ℂ (EgorovAlgebra U Ω) :=
  (regularSubalgebra U Ω ρ).map (mkEgorovComplex U Ω)
theorem hatRegularSubalgebra_def (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    hatRegularSubalgebra U Ω ρ = (regularSubalgebra U Ω ρ).map (mkEgorovComplex U Ω) := by rfl
@[simp] theorem coe_hatRegularSubalgebra (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    (hatRegularSubalgebra U Ω ρ : Set (EgorovAlgebra U Ω)) = hatRegularSet U Ω ρ := by
  rw [hatRegularSubalgebra_def, hatRegularSet_def, hatSet_def, Subalgebra.coe_map,
    coe_mkEgorovComplex, coe_regularSubalgebra]
@[simp] theorem mem_hatRegularSubalgebra_iff {Ω : Opens (EucSpace d)} {ρ : StarReal U}
    {f : EgorovAlgebra U Ω} :
    f ∈ hatRegularSubalgebra U Ω ρ ↔ ∃ g ∈ regularSubring U Ω ρ, mkEgorov U Ω g = f := by
  rw [← SetLike.mem_coe, coe_hatRegularSubalgebra, hatRegularSet_def, hatSet_def, Set.mem_image]
  rfl
theorem sigmaEmbedding_mem_hatRegularSubalgebra {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    (f : SmoothMap Ω ℂ) : sigmaEmbedding U Ω f ∈ hatRegularSubalgebra U Ω ρ := by
  rw [mem_hatRegularSubalgebra_iff]
  exact ⟨(f : StarSmoothMap U Ω), starSmoothOfStandard_mem_regularSubring U ρ f,
    (sigmaEmbedding_apply U Ω f).symm⟩

/-- Definition 6.1: The equivalent description
$\{f\upharpoonright\mu(\Omega) : f \in \mathcal{R}_\rho(\Omega)\}$ of the algebra of $\rho$-regular
functions as restrictions to $\mu(\Omega)$, coinciding with the image of
$\widehat{\mathcal{R}}_\rho(\Omega)$ under `egorovEval`. -/
theorem image_egorovEval_hatRegularSet (Ω : Opens (EucSpace d)) (ρ : StarReal U) :
    egorovEval U '' hatRegularSet U Ω ρ =
      {g : nearstandardSet U (Ω : Set (EucSpace d)) → StarComplex U |
        ∃ f ∈ regularSubring U Ω ρ,
          ∀ ξ : nearstandardSet U (Ω : Set (EucSpace d)), g ξ = starSmoothEval U f ξ.1} := by
  ext g; rw [hatRegularSet_def, hatSet_def]
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, fun ξ ↦ egorovEval_mk U f ξ⟩
  · rintro ⟨f, hf, hfg⟩
    refine ⟨mkEgorov U Ω f, ⟨f, hf, rfl⟩, funext fun ξ ↦ ?_⟩; rw [egorovEval_mk, hfg ξ]

/-! ### Section 6, Theorem 6.2(i): Differential $\mathbb{C}$-Subalgebra Structure -/

/-- Theorem 6.2(i): The subring $\mathcal{R}_\rho(\Omega) \subseteq {}^*\mathcal{E}(\Omega)$ is
closed under every coordinate partial derivative $\partial_j$. -/
theorem starSmoothPartialDeriv_mem_regularSubring {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    (j : Fin d) {f : StarSmoothMap U Ω} (hf : f ∈ regularSubring U Ω ρ) :
    starSmoothPartialDeriv U j f ∈ regularSubring U Ω ρ := by
  rw [regularSubring_def] at hf
  refine Subring.closure_induction
    (p := fun g _ ↦ starSmoothPartialDeriv U j g ∈ regularSubring U Ω ρ)
    (fun g hg ↦ ?_) ?_ ?_ (fun g₁ g₂ _ _ h₁ h₂ ↦ ?_) (fun g _ hg ↦ ?_)
    (fun g₁ g₂ hg₁ hg₂ h₁ h₂ ↦ ?_) hf
  · rcases hg with hg | ⟨c, _, rfl⟩
    · rcases (mem_sigmaSmoothSet_iff U).mp hg with ⟨h, rfl⟩
      change starSmoothPartialDeriv U j ((fun _ : I ↦ h) : StarSmoothMap U Ω) ∈
        regularSubring U Ω ρ
      rw [starSmoothPartialDeriv_coe]
      exact starSmoothOfStandard_mem_regularSubring U ρ (smoothPartialDeriv j h)
    · rw [starSmoothPartialDeriv_algebraMap]; exact (regularSubring U Ω ρ).zero_mem
  · rw [map_zero]; exact (regularSubring U Ω ρ).zero_mem
  · change starSmoothPartialDeriv U j (algebraMap (StarComplex U) (StarSmoothMap U Ω) 1) ∈
      regularSubring U Ω ρ
    rw [starSmoothPartialDeriv_algebraMap]; exact (regularSubring U Ω ρ).zero_mem
  · rw [map_add]; exact (regularSubring U Ω ρ).add_mem h₁ h₂
  · rw [map_neg]; exact (regularSubring U Ω ρ).neg_mem hg
  · rw [starSmoothPartialDeriv_mul]
    exact (regularSubring U Ω ρ).add_mem
      ((regularSubring U Ω ρ).mul_mem h₁ hg₂) ((regularSubring U Ω ρ).mul_mem hg₁ h₂)

private theorem starSmoothPartialDeriv_pow_mem_regularSubring {Ω : Opens (EucSpace d)}
    (ρ : StarReal U) (j : Fin d) (n : ℕ) {f : I → SmoothMap Ω ℂ}
    (hf : (f : StarSmoothMap U Ω) ∈ regularSubring U Ω ρ) :
    ((fun i ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ n) (f i)) : StarSmoothMap U Ω) ∈
      regularSubring U Ω ρ := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simpa only [pow_succ', mul_apply_eq_comp, starSmoothPartialDeriv_coe] using
      starSmoothPartialDeriv_mem_regularSubring U ρ j ih

private theorem starSmoothFoldr_mem_regularSubring {Ω : Opens (EucSpace d)}
    (ρ : StarReal U) (α : Fin d → ℕ) (L : List (Fin d)) {f : I → SmoothMap Ω ℂ}
    (hf : (f : StarSmoothMap U Ω) ∈ regularSubring U Ω ρ) :
    ((fun i ↦ L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc)
      LinearMap.id (f i)) : StarSmoothMap U Ω) ∈ regularSubring U Ω ρ := by
  induction L with
  | nil => exact hf
  | cons j L ih =>
    simpa only [List.foldr_cons, LinearMap.comp_apply] using
      starSmoothPartialDeriv_pow_mem_regularSubring U ρ j (α j) ih

/-- Theorem 6.2(i): The subring $\mathcal{R}_\rho(\Omega) \subseteq {}^*\mathcal{E}(\Omega)$ is
closed under every multi-index partial derivative $\partial^\alpha$. -/
theorem starSmoothMultiDeriv_mem_regularSubring {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    (α : Fin d → ℕ) {f : StarSmoothMap U Ω} (hf : f ∈ regularSubring U Ω ρ) :
    starSmoothMultiDeriv U α f ∈ regularSubring U Ω ρ := by
  induction f using Filter.Germ.inductionOn with | h f =>
    rw [starSmoothMultiDeriv_coe, smoothMultiDeriv_def]
    exact starSmoothFoldr_mem_regularSubring U ρ α (List.finRange d) hf

/-- Theorem 6.2(i): $\widehat{\mathcal{R}}_\rho(\Omega)$ is closed under every coordinate partial
derivative $\partial_j$, making $\widehat{\mathcal{R}}_\rho(\Omega)$ a differential
$\mathbb{C}$-subalgebra of $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovPartialDeriv_mem_hatRegularSubalgebra {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    (j : Fin d) {f : EgorovAlgebra U Ω} (hf : f ∈ hatRegularSubalgebra U Ω ρ) :
    egorovPartialDeriv U j f ∈ hatRegularSubalgebra U Ω ρ := by
  rcases (mem_hatRegularSubalgebra_iff U).mp hf with ⟨g, hg, rfl⟩
  rw [egorovPartialDeriv_mk, mem_hatRegularSubalgebra_iff]
  exact ⟨starSmoothPartialDeriv U j g, starSmoothPartialDeriv_mem_regularSubring U ρ j hg, rfl⟩

/-- Theorem 6.2(i): $\widehat{\mathcal{R}}_\rho(\Omega)$ is closed under every multi-index partial
derivative $\partial^\alpha$. -/
theorem egorovMultiDeriv_mem_hatRegularSubalgebra {Ω : Opens (EucSpace d)} (ρ : StarReal U)
    (α : Fin d → ℕ) {f : EgorovAlgebra U Ω} (hf : f ∈ hatRegularSubalgebra U Ω ρ) :
    egorovMultiDeriv U α f ∈ hatRegularSubalgebra U Ω ρ := by
  rcases (mem_hatRegularSubalgebra_iff U).mp hf with ⟨g, hg, rfl⟩
  rw [egorovMultiDeriv_mk, mem_hatRegularSubalgebra_iff]
  exact ⟨starSmoothMultiDeriv U α g, starSmoothMultiDeriv_mem_regularSubring U ρ α hg, rfl⟩

/-! ### Section 6, Theorem 6.2(ii): Uniform Moderate Power Bound on Derivatives -/

private theorem exists_sum_moderate_mul_standard_of_mem_regularSubring
    {Ω : Opens (EucSpace d)} {ρ : StarReal U} (hpos : 0 < ρ)
    {g : StarSmoothMap U Ω} (hg : g ∈ regularSubring U Ω ρ) :
    ∃ (m : ℕ) (c : Fin m → StarComplex U) (h : Fin m → SmoothMap Ω ℂ),
      (∀ k : Fin m, c k ∈ moderateScalarSet U ρ) ∧
        g = ∑ k : Fin m,
          algebraMap (StarComplex U) (StarSmoothMap U Ω) (c k) * (h k : StarSmoothMap U Ω) := by
  rw [regularSubring_def] at hg
  refine Subring.closure_induction
    (p := fun f _ ↦ ∃ (m : ℕ) (c : Fin m → StarComplex U) (h : Fin m → SmoothMap Ω ℂ),
      (∀ k : Fin m, c k ∈ moderateScalarSet U ρ) ∧
        f = ∑ k : Fin m,
          algebraMap (StarComplex U) (StarSmoothMap U Ω) (c k) * (h k : StarSmoothMap U Ω))
    (fun f hf ↦ ?_) ?_ ?_ (fun f₁ f₂ _ _ hf₁ hf₂ ↦ ?_) (fun f _ hf ↦ ?_)
    (fun f₁ f₂ _ _ hf₁ hf₂ ↦ ?_) hg
  · rcases hf with hf | ⟨c₀, hc₀, rfl⟩
    · rcases (mem_sigmaSmoothSet_iff U).mp hf with ⟨h₀, rfl⟩
      exact ⟨1, fun _ ↦ 1, fun _ ↦ h₀, fun _ ↦ one_mem_moderateScalarSet U ρ, by simp⟩
    · refine ⟨1, fun _ ↦ c₀, fun _ ↦ 1, fun _ ↦ hc₀, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change (algebraMap (StarComplex U) (StarSmoothMap U Ω)) c₀ =
        (algebraMap (StarComplex U) (StarSmoothMap U Ω)) c₀ * (1 : StarSmoothMap U Ω)
      rw [mul_one]
  · exact ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  · refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_mem_moderateScalarSet U ρ, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one, one_mul]
    rfl
  · rcases hf₁ with ⟨m₁, c₁, h₁, hc₁, rfl⟩; rcases hf₂ with ⟨m₂, c₂, h₂, hc₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.addCases c₁ c₂, Fin.addCases h₁ h₂,
      fun k ↦ Fin.addCases (motive := fun k ↦ Fin.addCases c₁ c₂ k ∈ moderateScalarSet U ρ)
        (fun i ↦ by simpa using hc₁ i) (fun j ↦ by simpa using hc₂ j) k, ?_⟩
    rw [Fin.sum_univ_add]; simp
  · rcases hf with ⟨m, c, h, hc, rfl⟩
    refine ⟨m, fun k ↦ -c k, h, fun k ↦ neg_mem_moderateScalarSet U (hc k), ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only; rw [map_neg]; ring
  · rcases hf₁ with ⟨m₁, c₁, h₁, hc₁, rfl⟩; rcases hf₂ with ⟨m₂, c₂, h₂, hc₂, rfl⟩
    let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
    refine ⟨m₁ * m₂, fun k ↦ c₁ (e k).1 * c₂ (e k).2, fun k ↦ h₁ (e k).1 * h₂ (e k).2,
      fun k ↦ mul_mem_moderateScalarSet U hpos (hc₁ (e k).1) (hc₂ (e k).2), ?_⟩
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe : ((h₁ (e k).1 * h₂ (e k).2 : SmoothMap Ω ℂ) : StarSmoothMap U Ω) =
        (h₁ (e k).1 : StarSmoothMap U Ω) * (h₂ (e k).2 : StarSmoothMap U Ω) := rfl
    dsimp only; rw [map_mul, hcoe, mul_mul_mul_comm]

private theorem starSmoothMultiDeriv_algebraMap_mul {Ω : Opens (EucSpace d)} (α : Fin d → ℕ)
    (c : StarComplex U) (f : StarSmoothMap U Ω) :
    starSmoothMultiDeriv U α (algebraMap (StarComplex U) (StarSmoothMap U Ω) c * f) =
      algebraMap (StarComplex U) (StarSmoothMap U Ω) c * starSmoothMultiDeriv U α f := by
  induction c using Filter.Germ.inductionOn with | h c =>
  induction f using Filter.Germ.inductionOn with | h f =>
    rw [algebraMap_starComplex_starSmoothMap_coe, ← Filter.Germ.coe_mul,
      starSmoothMultiDeriv_coe, starSmoothMultiDeriv_coe, ← Filter.Germ.coe_mul]
    congr 1; funext i; dsimp only [Pi.mul_apply]
    rw [← Algebra.smul_def, ← Algebra.smul_def, LinearMap.map_smul]

private theorem starComplexAbs_starSmoothEval_standard_le_inv_of_nearstandard
    {Ω : Opens (EucSpace d)} {ρ : StarReal U} (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) (F : SmoothMap Ω ℂ)
    {ξ : StarEuc U d} (hξ : ξ ∈ nearstandardSet U (Ω : Set (EucSpace d))) :
    starComplexAbs U (starSmoothEval U (F : StarSmoothMap U Ω) ξ) ≤ ρ⁻¹ := by
  rcases (mem_nearstandardSet_iff U).mp hξ with ⟨x₀, hx₀, hmon⟩
  have hbound : starComplexAbs U (starSmoothEval U (F : StarSmoothMap U Ω) ξ) ≤
      ((‖F.extend x₀‖ + 1 : ℝ) : StarReal U) := by
    induction ξ using Filter.Germ.inductionOn with | h x =>
      rw [U.coe_mem_monadSet_iff_tendsto_nhds] at hmon
      have htend : Tendsto (fun i ↦ ‖F.extend (x i)‖) (U : Filter I) (𝓝 ‖F.extend x₀‖) :=
        ((F.contDiffAt_extend hx₀).continuousAt.norm).tendsto.comp hmon
      have hev : ∀ᶠ i in (U : Filter I), ‖F.extend (x i)‖ ≤ ‖F.extend x₀‖ + 1 := by
        filter_upwards [htend.eventually (Metric.ball_mem_nhds ‖F.extend x₀‖ zero_lt_one)] with
          i hi
        linarith [(abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hi)).2]
      have hF_coe : (F : StarSmoothMap U Ω) = ((fun _ : I ↦ F) : StarSmoothMap U Ω) := rfl
      rw [hF_coe, starSmoothEval_coe, starComplexAbs_coe]; exact Filter.Germ.coe_le.mpr hev
  exact hbound.trans (const_le_inv_of_isInfinitesimalReal U hpos hinf (‖F.extend x₀‖ + 1))

private theorem starSmoothEval_finset_sum {Ω : Opens (EucSpace d)} {κ : Type*}
    (s : Finset κ) (f : κ → StarSmoothMap U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (∑ k ∈ s, f k) ξ = ∑ k ∈ s, starSmoothEval U (f k) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, starSmoothEval_add, ih, Finset.sum_insert hks]

/-- Theorem 6.2(ii): If $\widehat{f} \in \widehat{\mathcal{R}}_\rho(\Omega)$ (where $\rho > 0$
is infinitesimal) and $\xi \in \mu(\Omega)$, then there exists $n \in \mathbb{N}$ ($n \ge 1$) such
that for every multi-index $\alpha \in \mathbb{N}_0^d$, $|\partial^\alpha \widehat{f}(\xi)| \le
\rho^{-n}$. -/
theorem exists_moderate_bound_of_mem_hatRegularSubalgebra
    {Ω : Opens (EucSpace d)} {ρ : StarReal U} (hpos : 0 < ρ)
    (hinf : IsInfinitesimalReal U ρ) {f : EgorovAlgebra U Ω}
    (hf : f ∈ hatRegularSubalgebra U Ω ρ)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    ∃ n : ℕ, 0 < n ∧ ∀ α : Fin d → ℕ,
      starComplexAbs U (egorovEval U (egorovMultiDeriv U α f) ξ) ≤ (ρ ^ n)⁻¹ := by
  rcases (mem_hatRegularSubalgebra_iff U).mp hf with ⟨g, hg, rfl⟩
  rcases exists_sum_moderate_mul_standard_of_mem_regularSubring U hpos hg with ⟨m, c, h, hc, rfl⟩
  choose n_c hn_c using hc
  let N : ℕ := Finset.univ.sup n_c
  refine ⟨N + 2, Nat.succ_pos _, fun α ↦ ?_⟩
  rw [egorovMultiDeriv_mk, egorovEval_mk, map_sum]
  have hξ_open : ξ.1 ∈ starOpen U Ω := nearstandardSet_open_subset_starOpen U Ω ξ.2
  have hsum_eval :
      starSmoothEval U
          (∑ x : Fin m,
            starSmoothMultiDeriv U α
              (algebraMap (StarComplex U) (StarSmoothMap U Ω) (c x) *
                (h x : StarSmoothMap U Ω))) ξ.1 =
        ∑ k : Fin m,
          c k * starSmoothEval U (smoothMultiDeriv α (h k) : StarSmoothMap U Ω) ξ.1 := by
    rw [starSmoothEval_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [starSmoothMultiDeriv_algebraMap_mul, starSmoothEval_mul,
      starSmoothEval_algebraMap U (c k) hξ_open]
    congr 2; exact starSmoothMultiDeriv_coe U α (fun _ : I ↦ h k)
  rw [hsum_eval]
  have hterm_le : ∀ k : Fin m,
      starComplexAbs U
        (c k * starSmoothEval U (smoothMultiDeriv α (h k) : StarSmoothMap U Ω) ξ.1) ≤
        (ρ ^ (N + 1))⁻¹ := fun k ↦ by
    rw [starComplexAbs_mul, ← inv_pow_mul_inv_pow U ρ N 1, pow_one]
    have hck := (hn_c k).trans
      (inv_pow_mono_of_isInfinitesimalReal U hpos hinf (Finset.le_sup (Finset.mem_univ k)))
    have hhk := starComplexAbs_starSmoothEval_standard_le_inv_of_nearstandard U hpos hinf
      (smoothMultiDeriv α (h k)) ξ.2
    exact mul_le_mul hck hhk (starComplexAbs_nonneg U _) (inv_pow_pos_of_pos U hpos N).le
  have hm_le := const_le_inv_of_isInfinitesimalReal U hpos hinf (m : ℝ)
  calc
    starComplexAbs U
        (∑ k : Fin m, c k * starSmoothEval U (smoothMultiDeriv α (h k) : StarSmoothMap U Ω) ξ.1)
        ≤ ∑ k : Fin m,
            starComplexAbs U
              (c k * starSmoothEval U (smoothMultiDeriv α (h k) : StarSmoothMap U Ω) ξ.1) :=
          starComplexAbs_sum_le U Finset.univ _
    _ ≤ ∑ _k : Fin m, (ρ ^ (N + 1))⁻¹ := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = (ρ ^ (N + 1))⁻¹ * ((m : ℝ) : StarReal U) := by
          rw [Finset.sum_const, Finset.card_fin]
          induction ρ using Filter.Germ.inductionOn with | h ρ =>
            change ((fun i ↦ m • (ρ i ^ (N + 1))⁻¹) : StarReal U) =
              ((fun i ↦ (ρ i ^ (N + 1))⁻¹ * (m : ℝ)) : StarReal U)
            congr 1; funext i; rw [nsmul_eq_mul, mul_comm]
    _ ≤ (ρ ^ (N + 1))⁻¹ * (ρ ^ 1)⁻¹ := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left hm_le (inv_pow_pos_of_pos U hpos (N + 1)).le
    _ = (ρ ^ (N + 2))⁻¹ := inv_pow_mul_inv_pow U ρ (N + 1) 1

/-- Non-vacuity and strict containment $\sigma[\mathcal{E}(\Omega)] \subsetneq
\widehat{\mathcal{R}}_\rho(\Omega)$: for any positive infinitesimal $\rho \in {}^*\mathbb{R}$,
the infinite constant $\rho^{-1}$ lies in $\widehat{\mathcal{R}}_\rho(\Omega) \setminus
\sigma[\mathcal{E}(\Omega)]$ whenever $\Omega$ is nonempty. -/
theorem exists_mem_hatRegularSubalgebra_notMem_sigma
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {ρ : StarReal U} (hpos : 0 < ρ) (hinf : IsInfinitesimalReal U ρ) :
    ∃ g ∈ hatRegularSubalgebra U Ω ρ, g ∉ Set.range (sigmaEmbedding U Ω) := by
  let c : StarComplex U := Filter.Germ.map (fun r : ℝ ↦ (r⁻¹ : ℂ)) ρ
  have hc_abs : starComplexAbs U c = ρ⁻¹ := by
    induction ρ using Filter.Germ.inductionOn with | h ρ =>
      dsimp [c]
      rw [starComplexAbs_coe, ← Filter.Germ.coe_inv, Filter.Germ.coe_eq]
      filter_upwards [Filter.Germ.coe_lt.mp hpos] with i hi
      simp [hi.le]
  have hc_mod : c ∈ moderateScalarSet U ρ := ⟨1, by rw [hc_abs, pow_one]⟩
  let g : EgorovAlgebra U Ω :=
    mkEgorov U Ω (algebraMap (StarComplex U) (StarSmoothMap U Ω) c)
  refine ⟨g, (mem_hatRegularSubalgebra_iff U).mpr
    ⟨_, algebraMap_moderate_mem_regularSubring U ρ hc_mod, rfl⟩, ?_⟩
  rintro ⟨f, hfg⟩
  rcases hΩ with ⟨x₀, hx₀⟩
  let ξ : nearstandardSet U (Ω : Set (EucSpace d)) :=
    ⟨(x₀ : StarEuc U d), const_mem_nearstandardSet U hx₀⟩
  have heval := congr_arg (fun h : EgorovAlgebra U Ω ↦ egorovEval U h ξ) hfg
  have hsig : egorovEval U (sigmaEmbedding U Ω f) ξ = (f ⟨x₀, hx₀⟩ : StarComplex U) :=
    egorovEval_sigmaEmbedding U f ⟨x₀, hx₀⟩
  have hg_eval : egorovEval U g ξ = c := by
    dsimp [g]; rw [egorovEval_mk, starSmoothEval_algebraMap U c
      (nearstandardSet_open_subset_starOpen U Ω ξ.2)]
  rw [hsig, hg_eval] at heval
  have habs_eq : ρ⁻¹ = (‖f ⟨x₀, hx₀⟩‖ : StarReal U) := by
    rw [← hc_abs, ← heval, starComplexAbs_const]
  have hle := const_le_inv_of_isInfinitesimalReal U hpos hinf (‖f ⟨x₀, hx₀⟩‖ + 1)
  rw [habs_eq] at hle
  have hev := Filter.Germ.coe_le.mp hle
  rcases hev.exists with ⟨_, hbad⟩
  linarith

/-- Non-vacuity and strict containment $\sigma[\mathcal{E}(\Omega)] \subsetneq
\widehat{\mathcal{R}}_\rho(\Omega)$ for the canonical radius $\rho =
\mathrm{rad}(\mathrm{supp}(\Delta))$ of any non-standard delta-function $\Delta$ ($d \ge 1$). -/
theorem exists_mem_hatRegularSubalgebra_delta_notMem_sigma [NeZero d]
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    ∃ g ∈ hatRegularSubalgebra U Ω (deltaSupportRadius U Δ),
      g ∉ Set.range (sigmaEmbedding U Ω) :=
  exists_mem_hatRegularSubalgebra_notMem_sigma U hΩ
    (deltaSupportRadius_pos U hΔ) (deltaSupportRadius_isInfinitesimal U hΔ)

/-! ### Exponential Fixed-Point and Non-Polynomial Lemmas -/

/-- The exponential of the first coordinate $x \mapsto e^{x_1}$ on $\mathbb{R}^d$ ($d \ge 1$). -/
def expFirstCoordFun [NeZero d] (x : EucSpace d) : ℂ := Complex.exp (x ⟨0, NeZero.pos d⟩ : ℂ)
theorem expFirstCoordFun_def [NeZero d] (x : EucSpace d) :
    expFirstCoordFun x = Complex.exp (x ⟨0, NeZero.pos d⟩ : ℂ) := by rfl
@[simp] theorem expFirstCoordFun_apply [NeZero d] (x : EucSpace d) :
    expFirstCoordFun x = Complex.exp (x ⟨0, NeZero.pos d⟩ : ℂ) := by rfl

theorem contDiff_expFirstCoordFun [NeZero d] : ContDiff ℝ ∞ (expFirstCoordFun (d := d)) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.comp
      (EuclideanSpace.proj ⟨0, NeZero.pos d⟩ : EucSpace d →L[ℝ] ℝ)).contDiff)

/-- The function $x \mapsto e^{x_1}$ bundled as a continuous map $C(\mathbb{R}^d, \mathbb{C})$. -/
def expFirstCoordCont [NeZero d] : C(EucSpace d, ℂ) :=
  ⟨expFirstCoordFun, contDiff_expFirstCoordFun.continuous⟩
theorem expFirstCoordCont_def [NeZero d] :
    expFirstCoordCont (d := d) = ⟨expFirstCoordFun, contDiff_expFirstCoordFun.continuous⟩ := by
  rfl
@[simp] theorem expFirstCoordCont_apply [NeZero d] (x : EucSpace d) :
    expFirstCoordCont x = Complex.exp (x ⟨0, NeZero.pos d⟩ : ℂ) := by rfl

/-- The function $x \mapsto e^{x_1}$ restricted to an open set $\Omega \subseteq \mathbb{R}^d$ as an
element of $\mathcal{E}(\Omega) = \mathrm{SmoothMap}\,\Omega\,\mathbb{C}$. -/
def expFirstCoordSmooth [NeZero d] (Ω : Opens (EucSpace d)) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiff expFirstCoordFun contDiff_expFirstCoordFun
theorem expFirstCoordSmooth_def [NeZero d] (Ω : Opens (EucSpace d)) :
    expFirstCoordSmooth Ω = SmoothMap.ofContDiff expFirstCoordFun contDiff_expFirstCoordFun := by
  rfl
@[simp] theorem expFirstCoordSmooth_apply [NeZero d] (Ω : Opens (EucSpace d)) (x : Ω) :
    expFirstCoordSmooth Ω x = Complex.exp (x.1 ⟨0, NeZero.pos d⟩ : ℂ) := by rfl
@[simp] theorem restrict_expFirstCoordSmooth [NeZero d] {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) :
    SmoothMap.restrictCLM ℂ h (expFirstCoordSmooth Ω₂) = expFirstCoordSmooth Ω₁ := by
  ext x; rw [SmoothMap.restrictCLM_apply]; rfl
@[simp] theorem starSmoothRestrict_expFirstCoordSmooth [NeZero d] {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) :
    starSmoothRestrict U h (expFirstCoordSmooth Ω₂ : StarSmoothMap U Ω₂) =
      (expFirstCoordSmooth Ω₁ : StarSmoothMap U Ω₁) := by
  change starSmoothRestrict U h (((fun _ : I ↦ expFirstCoordSmooth Ω₂) : StarSmoothMap U Ω₂)) =
    ((fun _ : I ↦ expFirstCoordSmooth Ω₁) : StarSmoothMap U Ω₁)
  rw [starSmoothRestrict_coe]; congr 1; funext _; exact restrict_expFirstCoordSmooth h

private def expNegFirstCoordFun [NeZero d] (y : EucSpace d) : ℂ :=
  Complex.exp (-(y ⟨0, NeZero.pos d⟩ : ℂ))
private def expNegFirstCoordCont [NeZero d] : C(EucSpace d, ℂ) :=
  ⟨expNegFirstCoordFun,
    Complex.continuous_exp.comp
      ((Complex.ofRealCLM.comp
        (EuclideanSpace.proj ⟨0, NeZero.pos d⟩ : EucSpace d →L[ℝ] ℝ)).continuous.neg)⟩

private theorem expFirstCoordFun_sub [NeZero d] (x y : EucSpace d) :
    expFirstCoordFun (x - y) = expFirstCoordFun x * expNegFirstCoordCont y := by
  change Complex.exp (((x - y) ⟨0, NeZero.pos d⟩ : ℝ) : ℂ) =
    Complex.exp (x ⟨0, NeZero.pos d⟩ : ℂ) * Complex.exp (-(y ⟨0, NeZero.pos d⟩ : ℂ))
  rw [← Complex.exp_add]; congr 1
  change ((x ⟨0, NeZero.pos d⟩ - y ⟨0, NeZero.pos d⟩ : ℝ) : ℂ) = _; push_cast; ring

private theorem stdConvContinuous_expFirstCoordCont [NeZero d]
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    stdConvContinuous expFirstCoordCont ψ =
      algebraMap ℂ (SmoothMap (⊤ : Opens (EucSpace d)) ℂ)
        (∫ y, (ψ y : ℂ) * expNegFirstCoordCont y) *
        expFirstCoordSmooth (⊤ : Opens (EucSpace d)) := by
  ext x
  have h1 := stdConvContinuous_extend expFirstCoordCont ψ x.1
  rw [SmoothMap.extend_apply_of_mem _ x.2] at h1; rw [h1]
  have h2 : (fun y : EucSpace d ↦ (ψ y : ℂ) * expFirstCoordCont (x.1 - y)) =
      fun y ↦ expFirstCoordFun x.1 * ((ψ y : ℂ) * expNegFirstCoordCont y) := by
    ext y; change (ψ y : ℂ) * expFirstCoordFun (x.1 - y) = _; rw [expFirstCoordFun_sub]; ring
  rw [h2, integral_const_mul]; simp [SmoothMap.algebraMap_apply, mul_comm]

/-- Non-standard convolution with any non-standard delta-function $\Delta$ fixes the exponential
$f(x) = e^{x_1}$: ${}^*f \star \Delta = {}^*f$ in ${}^*\mathcal{E}(\mathbb{R}^d)$. -/
theorem starConvContinuous_expFirstCoordCont [NeZero d]
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    starConvContinuous U expFirstCoordCont Δ =
      (expFirstCoordSmooth (⊤ : Opens (EucSpace d)) :
        StarSmoothMap U (⊤ : Opens (EucSpace d))) := by
  have hint := hΔ.integral_cont_eq expNegFirstCoordCont
  have h0 : expNegFirstCoordCont (d := d) 0 = 1 := by
    change Complex.exp (-((0 : EucSpace d) ⟨0, NeZero.pos d⟩ : ℂ)) = 1; simp
  rw [h0] at hint
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    rw [starConvContinuous_coe]
    have hcoe :
        ((fun i ↦ stdConvContinuous expFirstCoordCont (ψ i)) :
          StarSmoothMap U (⊤ : Opens (EucSpace d))) =
        algebraMap (StarComplex U) (StarSmoothMap U (⊤ : Opens (EucSpace d)))
          (starTestIntegralCont U
            (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) expNegFirstCoordCont) *
          (expFirstCoordSmooth (⊤ : Opens (EucSpace d)) :
            StarSmoothMap U (⊤ : Opens (EucSpace d))) := by
      simp_rw [stdConvContinuous_expFirstCoordCont]
      rw [starTestIntegralCont_coe, algebraMap_starComplex_starSmoothMap_coe]; rfl
    rw [hcoe, hint]
    change algebraMap (StarComplex U) (StarSmoothMap U (⊤ : Opens (EucSpace d))) 1 *
        (expFirstCoordSmooth (⊤ : Opens (EucSpace d)) :
          StarSmoothMap U (⊤ : Opens (EucSpace d))) = _
    rw [map_one, one_mul]

private theorem fderiv_expFirstCoordFun_single [NeZero d] (x : EucSpace d) :
    fderiv ℝ (expFirstCoordFun (d := d)) x
      (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)) = expFirstCoordFun x := by
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  let L : EucSpace d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj j₀ : EucSpace d →L[ℝ] ℝ)
  have hF : HasFDerivAt (expFirstCoordFun (d := d))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ).comp
        L) x :=
    ((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
  rw [hF.fderiv]; simp [expFirstCoordFun, L, j₀]

/-- The partial derivative $\partial_1$ fixes $e^{x_1} \in \mathcal{E}(\Omega)$. -/
theorem smoothPartialDeriv_expFirstCoordSmooth [NeZero d] (Ω : Opens (EucSpace d)) :
    smoothPartialDeriv ⟨0, NeZero.pos d⟩ (expFirstCoordSmooth Ω) = expFirstCoordSmooth Ω := by
  ext x
  rw [expFirstCoordSmooth_def, smoothPartialDeriv_def, ContinuousLinearMap.coe_coe,
    SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv,
    fderiv_expFirstCoordFun_single, SmoothMap.ofContDiff_apply]

private theorem smoothPartialDeriv_pow_expFirstCoordSmooth [NeZero d]
    (Ω : Opens (EucSpace d)) (n : ℕ) :
    ((smoothPartialDeriv (Ω := Ω) ⟨0, NeZero.pos d⟩) ^ n) (expFirstCoordSmooth Ω) =
      expFirstCoordSmooth Ω := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, smoothPartialDeriv_expFirstCoordSmooth]

private theorem smoothPartialDeriv_polyToSmooth_X {Ω : Opens (EucSpace d)} (j k : Fin d) :
    smoothPartialDeriv j (polyToSmooth Ω (MvPolynomial.X k)) =
      algebraMap ℂ (SmoothMap Ω ℂ) ((EuclideanSpace.single j (1 : ℝ) k : ℝ) : ℂ) := by
  let L : EucSpace d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj k : EucSpace d →L[ℝ] ℝ)
  ext x
  have hpoly : polyToSmooth Ω (MvPolynomial.X k) = SmoothMap.ofContDiff L L.contDiff := by
    ext y; simp [L]
  rw [hpoly, smoothPartialDeriv_def, ContinuousLinearMap.coe_coe,
    SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, L.fderiv]
  simp [L, SmoothMap.algebraMap_apply]

private theorem smoothPartialDeriv_pow_mul_eq_zero_of_deriv_const {Ω : Opens (EucSpace d)}
    (j : Fin d) {g : SmoothMap Ω ℂ} {c : ℂ}
    (hg : smoothPartialDeriv j g = algebraMap ℂ (SmoothMap Ω ℂ) c) :
    ∀ (n : ℕ) (f : SmoothMap Ω ℂ),
      ((smoothPartialDeriv (Ω := Ω) j) ^ n) f = 0 →
        ((smoothPartialDeriv (Ω := Ω) j) ^ (n + 1)) (f * g) = 0
  | 0, f, hf => by have hf0 : f = 0 := hf; simp [hf0]
  | n + 1, f, hf => by
    have hstep : ((smoothPartialDeriv (Ω := Ω) j) ^ (n + 1 + 1)) (f * g) =
        ((smoothPartialDeriv (Ω := Ω) j) ^ (n + 1)) (smoothPartialDeriv j (f * g)) := by
      rw [pow_succ, mul_apply_eq_comp]
    have hmul : smoothPartialDeriv j (f * g) = smoothPartialDeriv j f * g + c • f := by
      rw [smoothPartialDeriv_mul, hg, mul_comm f, ← Algebra.smul_def]
    have hih : ((smoothPartialDeriv (Ω := Ω) j) ^ (n + 1)) (smoothPartialDeriv j f * g) = 0 :=
      smoothPartialDeriv_pow_mul_eq_zero_of_deriv_const j hg n (smoothPartialDeriv j f)
        (by rwa [← mul_apply_eq_comp, ← pow_succ])
    rw [hstep, hmul, map_add, hih, LinearMap.map_smul, hf, smul_zero, add_zero]

private theorem exists_smoothPartialDeriv_pow_polyToSmooth_eq_zero
    {Ω : Opens (EucSpace d)} (j : Fin d) (P : MvPolynomial (Fin d) ℂ) :
    ∃ n : ℕ, ((smoothPartialDeriv (Ω := Ω) j) ^ n) (polyToSmooth Ω P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨1, ?_⟩
    rw [pow_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes (polyToSmooth Ω) a]
    exact smoothPartialDeriv_algebraMap j a
  | add P Q hP hQ =>
    rcases hP with ⟨n₁, hn₁⟩; rcases hQ with ⟨n₂, hn₂⟩
    refine ⟨n₁ + n₂, ?_⟩; rw [map_add, map_add]
    have h₁ : ((smoothPartialDeriv (Ω := Ω) j) ^ (n₁ + n₂)) (polyToSmooth Ω P) = 0 := by
      rw [add_comm, pow_add, mul_apply_eq_comp, hn₁, map_zero]
    have h₂ : ((smoothPartialDeriv (Ω := Ω) j) ^ (n₁ + n₂)) (polyToSmooth Ω Q) = 0 := by
      rw [pow_add, mul_apply_eq_comp, hn₂, map_zero]
    rw [h₁, h₂, add_zero]
  | mul_X P k hP =>
    rcases hP with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩; rw [map_mul]
    exact smoothPartialDeriv_pow_mul_eq_zero_of_deriv_const j
      (smoothPartialDeriv_polyToSmooth_X j k) n (polyToSmooth Ω P) hn

/-- On any nonempty open set $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), the exponential function
$x \mapsto e^{x_1}$ does not belong to the polynomial subalgebra $\mathbb{C}[\Omega]$. -/
theorem expFirstCoordSmooth_notMem_polynomialSubalgebra [NeZero d]
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty) :
    expFirstCoordSmooth Ω ∉ polynomialSubalgebra Ω := by
  intro hmem
  rcases mem_polynomialSubalgebra_iff.mp hmem with ⟨P, hP⟩
  rcases exists_smoothPartialDeriv_pow_polyToSmooth_eq_zero (Ω := Ω)
      ⟨0, NeZero.pos d⟩ P with ⟨n, hn⟩
  rw [hP, smoothPartialDeriv_pow_expFirstCoordSmooth] at hn
  rcases hΩ with ⟨x₀, hx₀⟩
  have heval := congr_arg (fun f : SmoothMap Ω ℂ ↦ f ⟨x₀, hx₀⟩) hn
  exact Complex.exp_ne_zero _ heval

end Papers.arxiv_2403_07206
