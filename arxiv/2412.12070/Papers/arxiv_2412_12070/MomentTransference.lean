module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs

import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Moment Transference Principles (§2.3)

This module formalizes Section 2.3 of Chow–Yu, *Simultaneous and
multiplicative Diophantine approximation on missing-digit fractals* (`arXiv:2412.12070`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Moments and transference predicates**: cube integral `cubeIntegral`, unit-cube Lebesgue
  integral `lebesgueCubeIntegral`, prefix first moment `momentEN`, uncentered second moment
  `secondMomentMN`, centered variance `momentVN`, expectation transference principle
  `SatisfiesETP`, and variance transference principle `SatisfiesVTPAlong` / `SatisfiesVTP`.
- **Lemma 2.3**: `measure_limsup_eq_zero_of_ETP`, proving that if
  $\sum_{n \ge 1} \lambda_k(f_n) < \infty$, $f_n \ge c > 0$ on $\mathcal{E}_n \cap [0, 1]^k$ for
  all sufficiently large $n$, and `SatisfiesETP μ f`, then $\mu(\limsup_{n \to \infty}
  \mathcal{E}_n) = 0$.
- **Second-moment transference bridge**: `secondMomentMN_sub_lebesgue_eq` and
  `secondMomentMN_le_of_ETP_VTP`, relating $V_N(\mu) - V_N(\lambda)$ to
  $\sum_{m, n \le N} (\mu(f_m f_n) - \lambda(f_m f_n))$.
- **Lemma 2.4**: `le_measure_limsup_of_ETP_VTP`, proving that if $C \ge 1$,
  $f_n \ge 0$ is supported on $\mathcal{E}_n$, `SatisfiesETP μ f` and `SatisfiesVTP μ f` hold,
  $\sum_{n \ge 1} \lambda(f_n) = \infty$, and
  $\sum_{m, n \le N} \lambda(f_m f_n) \le C E_N(\lambda)^2 + O(1)$, then
  $\mu(\limsup_{n \to \infty} \mathcal{E}_n) \ge 1 / C$.

## Main declarations

- `Papers.arxiv_2412_12070.cubeIntegral`, `Papers.arxiv_2412_12070.lebesgueCubeIntegral`,
  `Papers.arxiv_2412_12070.momentEN`, `Papers.arxiv_2412_12070.secondMomentMN`,
  `Papers.arxiv_2412_12070.momentVN`.
- `Papers.arxiv_2412_12070.SatisfiesETP`, `Papers.arxiv_2412_12070.SatisfiesVTPAlong`,
  `Papers.arxiv_2412_12070.SatisfiesVTP`.
- `Papers.arxiv_2412_12070.measure_limsup_eq_zero_of_ETP`,
  `Papers.arxiv_2412_12070.secondMomentMN_le_of_ETP_VTP`,
  `Papers.arxiv_2412_12070.le_measure_limsup_of_ETP_VTP`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1015–1082 (§2.3
`\label{sec: MTP}`, Lemma 2.3 `\label{GenConv}`, Lemma 2.4 `\label{GenDiv}`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

/-! ### Cube integrals and prefix moments -/

/-- Cube integral $\mu(f) = \int_{[0, 1]^k} f(\mathbf{x})\,\mathrm{d}\mu(\mathbf{x})$. -/
noncomputable def cubeIntegral {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : Fin k → ℝ) 1, f x ∂μ

/-- Definitional expansion of `cubeIntegral`. -/
theorem cubeIntegral_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) :
    cubeIntegral μ f = ∫ x in Set.Icc (0 : Fin k → ℝ) 1, f x ∂μ := by
  rw [cubeIntegral]

/-- When $\mu([0, 1]^k{}^c) = 0$, `cubeIntegral μ f` equals the global integral over
$\mathbb{R}^k$. -/
@[simp, grind =]
theorem cubeIntegral_eq_integral {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) (f : (Fin k → ℝ) → ℝ) :
    cubeIntegral μ f = ∫ x, f x ∂μ := by
  rw [cubeIntegral_def, ← integral_eq_setIntegral (ae_iff.mpr hμ)]

/-- Lebesgue cube integral $\lambda(f) = \int_{[0, 1]^k} f(\mathbf{x})\,\mathrm{d}\mathbf{x}$. -/
noncomputable def lebesgueCubeIntegral {k : ℕ} (f : (Fin k → ℝ) → ℝ) : ℝ :=
  cubeIntegral (volume : Measure (Fin k → ℝ)) f

/-- Definitional expansion of `lebesgueCubeIntegral`. -/
theorem lebesgueCubeIntegral_def {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    lebesgueCubeIntegral f = ∫ x in Set.Icc (0 : Fin k → ℝ) 1, f x := by
  rw [lebesgueCubeIntegral, cubeIntegral_def]

/-- `lebesgueCubeIntegral f` equals the global integral of $f$ against `unitCubeLebesgue k`. -/
@[simp, grind =]
theorem lebesgueCubeIntegral_eq_integral_unitCubeLebesgue {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    lebesgueCubeIntegral f = ∫ x, f x ∂(unitCubeLebesgue k) := by
  rw [lebesgueCubeIntegral_def, unitCubeLebesgue_def]

/-- `cubeIntegral (unitCubeLebesgue k) f` equals `lebesgueCubeIntegral f`. -/
@[simp, grind =]
theorem cubeIntegral_unitCubeLebesgue {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    cubeIntegral (unitCubeLebesgue k) f = lebesgueCubeIntegral f := by
  rw [cubeIntegral_eq_integral (unitCubeLebesgue_compl_Icc k),
    lebesgueCubeIntegral_eq_integral_unitCubeLebesgue]

/-- Prefix first moment $E_N(\mu) = \sum_{n=1}^N \mu(f_n)$. -/
noncomputable def momentEN {k : ℕ} (μ : Measure (Fin k → ℝ))
    (f : ℕ → (Fin k → ℝ) → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, cubeIntegral μ (f n)

/-- Definitional expansion of `momentEN`. -/
theorem momentEN_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) (N : ℕ) :
    momentEN μ f N = ∑ n ∈ Finset.Icc 1 N, cubeIntegral μ (f n) := by
  rw [momentEN]

/-- At $N = 0$, `momentEN μ f 0 = 0`. -/
@[simp, grind =]
theorem momentEN_zero {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) :
    momentEN μ f 0 = 0 := by
  simp [momentEN_def]

/-- Shifting `momentEN` to `Finset.range N` starting at index $1$. -/
theorem momentEN_eq_sum_range {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ)
    (N : ℕ) :
    momentEN μ f N = ∑ n ∈ Finset.range N, cubeIntegral μ (f (n + 1)) := by
  rw [momentEN_def]
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

/-- Nonnegativity of `momentEN` for nonnegative functions. -/
theorem momentEN_nonneg {k : ℕ} (μ : Measure (Fin k → ℝ)) {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf : ∀ n x, 0 ≤ f n x) (N : ℕ) : 0 ≤ momentEN μ f N := by
  rw [momentEN_def]
  exact Finset.sum_nonneg fun n _ ↦ setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf n x

/-- Monotonicity of `momentEN` in $N$ for nonnegative functions. -/
theorem momentEN_mono {k : ℕ} (μ : Measure (Fin k → ℝ)) {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf : ∀ n x, 0 ≤ f n x) : Monotone (momentEN μ f) := by
  intro M N hMN
  rw [momentEN_def, momentEN_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
    fun n _ _ ↦ setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf n x

/-- Uncentered prefix second moment
$M_N(\mu) = \int_{[0, 1]^k} \bigl(\sum_{n=1}^N f_n(\mathbf{x})\bigr)^2\,\mathrm{d}\mu(\mathbf{x})$.
-/
noncomputable def secondMomentMN {k : ℕ} (μ : Measure (Fin k → ℝ))
    (f : ℕ → (Fin k → ℝ) → ℝ) (N : ℕ) : ℝ :=
  cubeIntegral μ (fun x ↦ (∑ n ∈ Finset.Icc 1 N, f n x) ^ 2)

/-- Definitional expansion of `secondMomentMN`. -/
theorem secondMomentMN_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) (N : ℕ) :
    secondMomentMN μ f N = cubeIntegral μ (fun x ↦ (∑ n ∈ Finset.Icc 1 N, f n x) ^ 2) := by
  rw [secondMomentMN]

/-- Expansion of `secondMomentMN` as the double sum $\sum_{m, n \le N} \mu(f_m f_n)$ for $L^2(\mu)$
functions when $\mu$ is supported on $[0, 1]^k$. -/
theorem secondMomentMN_eq_double_sum {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (N : ℕ) :
    secondMomentMN μ f N =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, cubeIntegral μ (fun x ↦ f m x * f n x) := by
  rw [secondMomentMN_def, cubeIntegral_eq_integral hμ]
  have hsq : (fun x ↦ (∑ n ∈ Finset.Icc 1 N, f n x) ^ 2) =
      fun x ↦ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, f m x * f n x := by
    ext x
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  have hint_prod : ∀ m n, Integrable (fun x ↦ f m x * f n x) μ := fun m n ↦
    (hf m).integrable_mul (hf n)
  rw [hsq, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_prod m n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ hint_prod m n]
  exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_eq_integral hμ _).symm

/-- Centered prefix variance
$V_N(\mu) = \int_{[0, 1]^k} \bigl(\sum_{n=1}^N (f_n(\mathbf{x}) - \lambda(f_n))\bigr)^2
\,\mathrm{d}\mu(\mathbf{x})$. -/
noncomputable def momentVN {k : ℕ} (μ : Measure (Fin k → ℝ))
    (f : ℕ → (Fin k → ℝ) → ℝ) (N : ℕ) : ℝ :=
  cubeIntegral μ (fun x ↦ (∑ n ∈ Finset.Icc 1 N, (f n x - lebesgueCubeIntegral (f n))) ^ 2)

/-- Definitional expansion of `momentVN`. -/
theorem momentVN_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) (N : ℕ) :
    momentVN μ f N =
      cubeIntegral μ (fun x ↦ (∑ n ∈ Finset.Icc 1 N, (f n x - lebesgueCubeIntegral (f n))) ^ 2) :=
  by rw [momentVN]

/-- Algebraic expansion of `momentVN μ f N` in terms of `secondMomentMN μ f N` and `momentEN`. -/
theorem momentVN_eq_secondMomentMN_sub {k : ℕ} {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (N : ℕ) :
    momentVN μ f N =
      secondMomentMN μ f N -
        2 * momentEN (unitCubeLebesgue k) f N * momentEN μ f N +
        momentEN (unitCubeLebesgue k) f N ^ 2 := by
  let S : (Fin k → ℝ) → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 N, f n x
  let Elam : ℝ := momentEN (unitCubeLebesgue k) f N
  have hS_memLp : MemLp S 2 μ := memLp_finsetSum (Finset.Icc 1 N) fun n _ ↦ hf n
  have hS_int : Integrable S μ := hS_memLp.integrable one_le_two
  have hS2_int : Integrable (fun x ↦ S x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hS_memLp.aestronglyMeasurable).mp hS_memLp
  have h_int_S : ∫ x, S x ∂μ = momentEN μ f N := by
    rw [integral_finsetSum _ fun n _ ↦ (hf n).integrable one_le_two, momentEN_def]
    exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_eq_integral hμ (f n)).symm
  have h_sum_sub : ∀ x, (∑ n ∈ Finset.Icc 1 N, (f n x - lebesgueCubeIntegral (f n))) =
      S x - Elam := fun x ↦ by
    rw [Finset.sum_sub_distrib]
    dsimp only [S, Elam]
    rw [momentEN_def]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_unitCubeLebesgue (f n)).symm
  rw [momentVN_def, cubeIntegral_eq_integral hμ, secondMomentMN_def, cubeIntegral_eq_integral hμ]
  have hfun : (fun x ↦ (∑ n ∈ Finset.Icc 1 N, (f n x - lebesgueCubeIntegral (f n))) ^ 2) =
      fun x ↦ S x ^ 2 + (-(2 * Elam) * S x + Elam ^ 2) := by
    ext x
    rw [h_sum_sub x]
    ring
  have hint_lin : Integrable (fun x ↦ -(2 * Elam) * S x) μ := hS_int.const_mul (-(2 * Elam))
  have hint_c : Integrable (fun _ : Fin k → ℝ ↦ Elam ^ 2) μ := integrable_const (Elam ^ 2)
  have hint_rhs : Integrable (fun x ↦ -(2 * Elam) * S x + Elam ^ 2) μ := hint_lin.add hint_c
  rw [hfun, integral_add hS2_int hint_rhs, integral_add hint_lin hint_c,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, h_int_S]
  dsimp only [S, Elam]
  ring

/-- For Lebesgue measure on $[0, 1]^k$, $V_N(\lambda) = M_N(\lambda) - E_N(\lambda)^2$. -/
theorem momentVN_unitCubeLebesgue {k : ℕ} {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (unitCubeLebesgue k)) (N : ℕ) :
    momentVN (unitCubeLebesgue k) f N =
      secondMomentMN (unitCubeLebesgue k) f N - momentEN (unitCubeLebesgue k) f N ^ 2 := by
  rw [momentVN_eq_secondMomentMN_sub (unitCubeLebesgue_compl_Icc k) hf N]
  ring

/-- Exact difference identity between uncentered second moments and centered variances:
$M_N(\mu) - M_N(\lambda) = (V_N(\mu) - V_N(\lambda)) + 2 E_N(\lambda) (E_N(\mu) - E_N(\lambda))$.
-/
theorem secondMomentMN_sub_lebesgue_eq {k : ℕ} {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf_μ : ∀ n, MemLp (f n) 2 μ) (hf_lam : ∀ n, MemLp (f n) 2 (unitCubeLebesgue k)) (N : ℕ) :
    secondMomentMN μ f N - secondMomentMN (unitCubeLebesgue k) f N =
      (momentVN μ f N - momentVN (unitCubeLebesgue k) f N) +
        2 * momentEN (unitCubeLebesgue k) f N *
          (momentEN μ f N - momentEN (unitCubeLebesgue k) f N) := by
  rw [momentVN_eq_secondMomentMN_sub hμ hf_μ N, momentVN_unitCubeLebesgue hf_lam N]
  ring

/-! ### Expectation and variance transference principles -/

/-- **Expectation transference principle (ETP)**:
$E_N(\mu) = (1 + o(1)) E_N(\lambda) + O(1)$ as $N \to \infty$, i.e., there exists a bounded
sequence $R_N$ such that $|E_N(\mu) - E_N(\lambda) - R_N| = o(|E_N(\lambda)|)$ as $N \to \infty$.
-/
def SatisfiesETP {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) : Prop :=
  ∃ (R : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ N, |R N| ≤ B) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ N in atTop,
      |momentEN μ f N - momentEN (unitCubeLebesgue k) f N - R N| ≤
        ε * |momentEN (unitCubeLebesgue k) f N|

/-- Definitional expansion of `SatisfiesETP`. -/
theorem satisfiesETP_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) :
    SatisfiesETP μ f ↔
      ∃ (R : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ N, |R N| ≤ B) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ N in atTop,
          |momentEN μ f N - momentEN (unitCubeLebesgue k) f N - R N| ≤
            ε * |momentEN (unitCubeLebesgue k) f N| := Iff.rfl

/-- Unit-cube Lebesgue measure trivially satisfies `SatisfiesETP`. -/
theorem satisfiesETP_unitCubeLebesgue {k : ℕ} (f : ℕ → (Fin k → ℝ) → ℝ) :
    SatisfiesETP (unitCubeLebesgue k) f :=
  ⟨fun _ ↦ 0, 0, le_rfl, fun _ ↦ by simp, fun ε hε ↦ Eventually.of_forall fun N ↦ by
    simp only [sub_self, abs_zero]; positivity⟩

/-- **Variance transference principle along a sequence $N_m \to \infty$**:
$V_{N_m}(\mu) = V_{N_m}(\lambda) + o(E_{N_m}(\mu)^2) + O(1)$ as $m \to \infty$. -/
def SatisfiesVTPAlong {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ)
    (N : ℕ → ℕ) : Prop :=
  Filter.Tendsto N atTop atTop ∧
  ∃ (R : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ m, |R m| ≤ B) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
      |momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m) - R m| ≤
        ε * momentEN μ f (N m) ^ 2

/-- Definitional expansion of `SatisfiesVTPAlong`. -/
theorem satisfiesVTPAlong_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ)
    (N : ℕ → ℕ) :
    SatisfiesVTPAlong μ f N ↔
      Filter.Tendsto N atTop atTop ∧
      ∃ (R : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ m, |R m| ≤ B) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
          |momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m) - R m| ≤
            ε * momentEN μ f (N m) ^ 2 := Iff.rfl

/-- **Variance transference principle (`VTP`)**: there exists a sequence $N_m \to \infty$ along
which $V_{N_m}(\mu) = V_{N_m}(\lambda) + o(E_{N_m}(\mu)^2) + O(1)$. -/
def SatisfiesVTP {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) : Prop :=
  ∃ N : ℕ → ℕ, SatisfiesVTPAlong μ f N

/-- Definitional expansion of `SatisfiesVTP`. -/
theorem satisfiesVTP_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ) :
    SatisfiesVTP μ f ↔ ∃ N : ℕ → ℕ, SatisfiesVTPAlong μ f N := Iff.rfl

/-- Unit-cube Lebesgue measure trivially satisfies `SatisfiesVTP`. -/
theorem satisfiesVTP_unitCubeLebesgue {k : ℕ} (f : ℕ → (Fin k → ℝ) → ℝ) :
    SatisfiesVTP (unitCubeLebesgue k) f :=
  ⟨id, tendsto_id, fun _ ↦ 0, 0, le_rfl, fun _ ↦ by simp,
    fun ε hε ↦ Eventually.of_forall fun m ↦ by simp only [id_eq, sub_self, abs_zero]; positivity⟩

/-- Under `SatisfiesETP μ f` for nonnegative functions, a Lebesgue-side variance bound
$|V_{N_m}(\mu) - V_{N_m}(\lambda)| = o(E_{N_m}(\lambda)^2) + O(1)$ along $N_m \to \infty$ implies
`SatisfiesVTPAlong μ f N`. -/
theorem satisfiesVTPAlong_of_lebesgue_bound {k : ℕ} {μ : Measure (Fin k → ℝ)}
    {f : ℕ → (Fin k → ℝ) → ℝ} (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hetp : SatisfiesETP μ f) {N : ℕ → ℕ} (hN : Filter.Tendsto N atTop atTop)
    (hV : ∃ (R : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ m, |R m| ≤ B) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
        |momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m) - R m| ≤
          ε * momentEN (unitCubeLebesgue k) f (N m) ^ 2) :
    SatisfiesVTPAlong μ f N := by
  obtain ⟨R₂, B₂, hB₂0, hR₂, hV_bound⟩ := hV
  by_cases hbdd : ∃ M : ℝ, ∀ n, momentEN (unitCubeLebesgue k) f n ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := (momentEN_nonneg (unitCubeLebesgue k) hf_nonneg 0).trans (hM 0)
    have hV1 := hV_bound 1 one_pos
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hV1
    let Cfin : ℝ := ∑ j ∈ Finset.range m₀,
      |momentVN μ f (N j) - momentVN (unitCubeLebesgue k) f (N j)|
    refine ⟨hN, fun m ↦ momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m),
      max (B₂ + M ^ 2) Cfin, le_trans (by positivity) (le_max_left _ _), fun m ↦ ?_,
      fun ε hε ↦ Eventually.of_forall fun m ↦ by simp only [sub_self, abs_zero]; positivity⟩
    by_cases hm : m₀ ≤ m
    · have h1 := hm₀ m hm
      have htri := abs_sub_le (momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m))
        (R₂ m) 0
      simp only [sub_zero] at htri
      have hE_le : momentEN (unitCubeLebesgue k) f (N m) ^ 2 ≤ M ^ 2 := by
        have hnn := momentEN_nonneg (unitCubeLebesgue k) hf_nonneg (N m)
        nlinarith [hM (N m)]
      have hle : |momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m)| ≤ B₂ + M ^ 2 := by
        linarith [hR₂ m]
      exact hle.trans (le_max_left _ _)
    · push Not at hm
      have hle : |momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m)| ≤ Cfin := by
        dsimp only [Cfin]
        exact Finset.single_le_sum
          (f := fun j ↦ |momentVN μ f (N j) - momentVN (unitCubeLebesgue k) f (N j)|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr hm)
      exact hle.trans (le_max_right _ _)
  · push Not at hbdd
    have htend_Elam : Filter.Tendsto (momentEN (unitCubeLebesgue k) f) atTop atTop :=
      (momentEN_mono (unitCubeLebesgue k) hf_nonneg).tendsto_atTop_atTop fun M ↦
        let ⟨n, hn⟩ := hbdd M; ⟨n, hn.le⟩
    have htend_ElamN : Filter.Tendsto (fun m ↦ momentEN (unitCubeLebesgue k) f (N m)) atTop atTop :=
      htend_Elam.comp hN
    obtain ⟨R₁, B₁, hB₁0, hR₁, hE_bound⟩ := hetp
    have hE_half : ∀ᶠ m in atTop,
        (1 / 2 : ℝ) * momentEN (unitCubeLebesgue k) f (N m) ≤ momentEN μ f (N m) := by
      have h1 := hN.eventually (hE_bound (1 / 4) (by norm_num))
      have h2 := htend_ElamN.eventually (Filter.eventually_ge_atTop (4 * B₁ + 1))
      filter_upwards [h1, h2] with m hm1 hm2
      have hE_pos : 0 < momentEN (unitCubeLebesgue k) f (N m) := by linarith
      rw [abs_of_pos hE_pos] at hm1
      have htri := abs_sub_le (momentEN μ f (N m) - momentEN (unitCubeLebesgue k) f (N m))
        (R₁ (N m)) 0
      simp only [sub_zero] at htri
      have hbd : |momentEN μ f (N m) - momentEN (unitCubeLebesgue k) f (N m)| ≤
          1 / 4 * momentEN (unitCubeLebesgue k) f (N m) + B₁ := by
        linarith [hR₁ (N m)]
      have hlo := (abs_le.mp hbd).1
      linarith
    refine ⟨hN, R₂, B₂, hB₂0, hR₂, fun ε hε ↦ ?_⟩
    filter_upwards [hV_bound (ε / 4) (by positivity), hE_half] with m hmV hmE
    have hElam_nn : 0 ≤ momentEN (unitCubeLebesgue k) f (N m) :=
      momentEN_nonneg (unitCubeLebesgue k) hf_nonneg (N m)
    have hsq : momentEN (unitCubeLebesgue k) f (N m) ^ 2 ≤ 4 * momentEN μ f (N m) ^ 2 := by
      nlinarith
    exact hmV.trans (by nlinarith)

/-! ### Lemma 2.3: General convergence principle -/

/-- **General convergence principle (Lemma 2.3 `\label{GenConv}`)**:
Let $\mu$ be a Borel probability measure supported on $[0, 1]^k$, let $(A_n)_{n \ge 1}$ be a
sequence of subsets of $\mathbb{R}^k$, and let $f_n : \mathbb{R}^k \to [0, \infty)$ be
$\mu$-integrable functions such that $f_n(\mathbf{x}) \ge c > 0$ on $A_n \cap [0, 1]^k$ for all
$n \ge N_0$, $\sum_{n=1}^\infty \lambda_k(f_n) < \infty$, and $(f_n)$ satisfies `SatisfiesETP μ f`.
Then $\mu(\limsup_{n \to \infty} A_n) = 0$. -/
theorem measure_limsup_eq_zero_of_ETP {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (A : ℕ → Set (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → ℝ)
    (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hf_int_μ : ∀ n, Integrable (f n) μ)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hf_lower : ∀ n ≥ N₀, ∀ x ∈ A n ∩ Set.Icc (0 : Fin k → ℝ) 1, c ≤ f n x)
    (hleb : Summable fun n : ℕ ↦ lebesgueCubeIntegral (f (n + 1)))
    (hetp : SatisfiesETP μ f) :
    μ (Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) = 0 := by
  obtain ⟨R, B, hB0, hR, hETP⟩ := hetp
  have hETP1 := hETP 1 one_pos
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hETP1
  have hlam_nn : ∀ n : ℕ, 0 ≤ lebesgueCubeIntegral (f n) := fun n ↦
    setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nonneg n x
  have hμ_nn : ∀ n : ℕ, 0 ≤ cubeIntegral μ (f n) := fun n ↦
    setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nonneg n x
  have hElam_le : ∀ N : ℕ, momentEN (unitCubeLebesgue k) f N ≤
      ∑' n : ℕ, lebesgueCubeIntegral (f (n + 1)) := fun N ↦ by
    rw [momentEN_eq_sum_range]
    have hcongr : (∑ n ∈ Finset.range N, cubeIntegral (unitCubeLebesgue k) (f (n + 1))) =
        ∑ n ∈ Finset.range N, lebesgueCubeIntegral (f (n + 1)) :=
      Finset.sum_congr rfl fun n _ ↦ cubeIntegral_unitCubeLebesgue (f (n + 1))
    rw [hcongr]
    exact hleb.sum_le_tsum (Finset.range N) fun n _ ↦ hlam_nn (n + 1)
  let M : ℝ := 2 * (∑' n : ℕ, lebesgueCubeIntegral (f (n + 1))) + B
  have hsum_bdd : ∀ N : ℕ, ∑ n ∈ Finset.range N, cubeIntegral μ (f (n + 1)) ≤ M := by
    intro N
    let N' := max N N₁
    have hleN' : ∑ n ∈ Finset.range N, cubeIntegral μ (f (n + 1)) ≤
        ∑ n ∈ Finset.range N', cubeIntegral μ (f (n + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N N₁))
        fun n _ _ ↦ hμ_nn (n + 1)
    have hE_N' := hN₁ N' (le_max_right N N₁)
    have hElam_nn : 0 ≤ momentEN (unitCubeLebesgue k) f N' :=
      momentEN_nonneg (unitCubeLebesgue k) hf_nonneg N'
    rw [abs_of_nonneg hElam_nn, one_mul] at hE_N'
    have hR_le : R N' ≤ B := (abs_le.mp (hR N')).2
    have hEN'_le : momentEN μ f N' ≤ 2 * momentEN (unitCubeLebesgue k) f N' + B := by
      have h1 := (abs_le.mp hE_N').2
      linarith
    have h2 : 2 * momentEN (unitCubeLebesgue k) f N' + B ≤ M := by
      dsimp only [M]
      linarith [hElam_le N']
    rw [← momentEN_eq_sum_range μ f N'] at hleN'
    exact hleN'.trans (hEN'_le.trans h2)
  have hsumm_μ : Summable fun n : ℕ ↦ cubeIntegral μ (f (n + 1)) :=
    summable_of_sum_range_le (fun n ↦ hμ_nn (n + 1)) hsum_bdd
  let tailA : ℕ → Set (Fin k → ℝ) := fun n ↦ if N₀ ≤ n + 1 then A (n + 1) else ∅
  have hlimsup_eq : Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop =
      Filter.limsup tailA Filter.atTop := by
    refine Filter.limsup_congr ?_
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    simp [tailA, show N₀ ≤ n + 1 by omega]
  rw [hlimsup_eq]
  have htsum_ne_top : (∑' n : ℕ, μ (tailA n)) ≠ ⊤ := by
    have hterm_le : ∀ n : ℕ, μ (tailA n) ≤ ENNReal.ofReal (c⁻¹ * cubeIntegral μ (f (n + 1))) := by
      intro n
      dsimp only [tailA]
      split_ifs with hn
      · have hsub : A (n + 1) ⊆ {x : Fin k → ℝ | c ≤ f (n + 1) x} ∪
            (Set.Icc (0 : Fin k → ℝ) 1)ᶜ := fun x hx ↦ by
          by_cases hcube : x ∈ Set.Icc (0 : Fin k → ℝ) 1
          · exact Or.inl (hf_lower (n + 1) hn x ⟨hx, hcube⟩)
          · exact Or.inr hcube
        have hμ_le : μ (A (n + 1)) ≤ μ {x : Fin k → ℝ | c ≤ f (n + 1) x} := by
          calc μ (A (n + 1)) ≤ μ ({x : Fin k → ℝ | c ≤ f (n + 1) x} ∪
                (Set.Icc (0 : Fin k → ℝ) 1)ᶜ) := measure_mono hsub
            _ ≤ μ {x : Fin k → ℝ | c ≤ f (n + 1) x} + μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ :=
              measure_union_le _ _
            _ = μ {x : Fin k → ℝ | c ≤ f (n + 1) x} := by rw [hμ_supp, add_zero]
        have hmarkov : c * μ.real {x : Fin k → ℝ | c ≤ f (n + 1) x} ≤
            ∫ x, f (n + 1) x ∂μ :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hf_nonneg (n + 1))) (hf_int_μ (n + 1)) c
        rw [← cubeIntegral_eq_integral hμ_supp] at hmarkov
        have hreal_le : μ.real {x : Fin k → ℝ | c ≤ f (n + 1) x} ≤
            c⁻¹ * cubeIntegral μ (f (n + 1)) := by
          have := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hc.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
        calc μ (A (n + 1)) ≤ μ {x : Fin k → ℝ | c ≤ f (n + 1) x} := hμ_le
          _ = ENNReal.ofReal (μ.real {x : Fin k → ℝ | c ≤ f (n + 1) x}) :=
            (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
          _ ≤ ENNReal.ofReal (c⁻¹ * cubeIntegral μ (f (n + 1))) := ENNReal.ofReal_le_ofReal hreal_le
      · simp
    have hle_tsum : (∑' n : ℕ, μ (tailA n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (c⁻¹ * cubeIntegral μ (f (n + 1))) :=
      tsum_le_tsum hterm_le
    have hsumm_real : Summable fun n : ℕ ↦ c⁻¹ * cubeIntegral μ (f (n + 1)) :=
      hsumm_μ.mul_left c⁻¹
    have hfin : (∑' n : ℕ, ENNReal.ofReal (c⁻¹ * cubeIntegral μ (f (n + 1)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (inv_nonneg.mpr hc.le) (hμ_nn (n + 1))) hsumm_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle_tsum
  exact MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top

/-! ### Lemma 2.4: Second-moment bridge and general divergence principle -/

/-- Under `SatisfiesETP μ f` and `SatisfiesVTPAlong μ f N` with $E_{N_m}(\lambda) \to \infty$,
$E_{N_m}(\mu) \to \infty$ as $m \to \infty$. -/
theorem tendsto_momentEN_of_ETP {k : ℕ} {μ : Measure (Fin k → ℝ)} {f : ℕ → (Fin k → ℝ) → ℝ}
    (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (htend_Elam : Filter.Tendsto (momentEN (unitCubeLebesgue k) f) atTop atTop)
    (hetp : SatisfiesETP μ f) :
    Filter.Tendsto (momentEN μ f) atTop atTop := by
  obtain ⟨R, B, hB0, hR, hETP⟩ := hetp
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have h1 := hETP (1 / 2) (by norm_num)
  have h2 := htend_Elam.eventually (Filter.eventually_ge_atTop (2 * (max M 0 + B)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hE, hM⟩ := hN₀ N hN
  have hElam_nn : 0 ≤ momentEN (unitCubeLebesgue k) f N :=
    momentEN_nonneg (unitCubeLebesgue k) hf_nonneg N
  rw [abs_of_nonneg hElam_nn] at hE
  have hR_lo : -B ≤ R N := (abs_le.mp (hR N)).1
  have hE_lo := (abs_le.mp hE).1
  linarith [le_max_left M 0]

/-- Second-moment transference bridge: under `SatisfiesETP μ f`, `SatisfiesVTPAlong μ f N`,
$E_N(\lambda) \to \infty$, and $M_N(\lambda) \le C E_N(\lambda)^2 + B_0$, for every
$\varepsilon > 0$ we eventually have $M_{N_m}(\mu) \le (C + \varepsilon) E_{N_m}(\mu)^2$. -/
theorem secondMomentMN_le_of_ETP_VTP {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (f : ℕ → (Fin k → ℝ) → ℝ)
    (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hf_memLp_μ : ∀ n, MemLp (f n) 2 μ)
    (hf_memLp_lam : ∀ n, MemLp (f n) 2 (unitCubeLebesgue k))
    (htend_Elam : Filter.Tendsto (momentEN (unitCubeLebesgue k) f) atTop atTop)
    (hetp : SatisfiesETP μ f) {N : ℕ → ℕ} (hvtp : SatisfiesVTPAlong μ f N)
    {C B₀ : ℝ} (hC : 1 ≤ C)
    (hqia : ∀ n : ℕ, secondMomentMN (unitCubeLebesgue k) f n ≤
      C * momentEN (unitCubeLebesgue k) f n ^ 2 + B₀) :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
      secondMomentMN μ f (N m) ≤ (C + ε) * momentEN μ f (N m) ^ 2 := by
  intro ε hε
  obtain ⟨R₁, B₁, hB₁0, hR₁, hE_bound⟩ := hetp
  obtain ⟨hN, R₂, B₂, hB₂0, hR₂, hV_bound⟩ := hvtp
  have htend_ElamN : Filter.Tendsto (fun m ↦ momentEN (unitCubeLebesgue k) f (N m)) atTop atTop :=
    htend_Elam.comp hN
  have htend_EμN : Filter.Tendsto (fun m ↦ momentEN μ f (N m)) atTop atTop :=
    (tendsto_momentEN_of_ETP hf_nonneg htend_Elam ⟨R₁, B₁, hB₁0, hR₁, hE_bound⟩).comp hN
  let δ : ℝ := min (1 / 4) (ε / (16 * (C + 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_leε : δ ≤ ε / (16 * (C + 2)) := min_le_right _ _
  have hE_ev := hN.eventually (hE_bound (δ / 2) (by positivity))
  have hV_ev := hV_bound (ε / 4) (by positivity)
  have hElam_big : ∀ᶠ m in atTop,
      max 1 (max (2 * B₁ / δ) (max (Real.sqrt (max 0 (4 * (B₂ + |B₀|) / ε)))
        (16 * (C + 2) * B₁ / ε))) ≤ momentEN (unitCubeLebesgue k) f (N m) :=
    htend_ElamN.eventually (Filter.eventually_ge_atTop _)
  have hEμ_big : ∀ᶠ m in atTop,
      max 1 (Real.sqrt (max 0 (4 * (B₂ + |B₀|) / ε))) ≤ momentEN μ f (N m) :=
    htend_EμN.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hE_ev, hV_ev, hElam_big, hEμ_big] with m hmE hmV hmElam hmEμ
  let Elam := momentEN (unitCubeLebesgue k) f (N m)
  let Eμ := momentEN μ f (N m)
  have hElam_ge1 : 1 ≤ Elam := le_trans (le_max_left _ _) hmElam
  have hEμ_ge1 : 1 ≤ Eμ := le_trans (le_max_left _ _) hmEμ
  have hElam_pos : 0 < Elam := by linarith
  have hEμ_pos : 0 < Eμ := by linarith
  have hB1_le : B₁ ≤ (δ / 2) * Elam := by
    have h1 : 2 * B₁ / δ ≤ Elam := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmElam)
    have h2 := (div_le_iff₀ hδ_pos).mp h1
    linarith
  have hdiff_E : |Eμ - Elam| ≤ δ * Elam := by
    have htri := abs_sub_le (Eμ - Elam) (R₁ (N m)) 0
    simp only [sub_zero] at htri
    rw [abs_of_pos hElam_pos] at hmE
    linarith [hR₁ (N m)]
  have hElam_le_2Eμ : Elam ≤ 2 * Eμ := by
    have hlo := (abs_le.mp hdiff_E).1
    nlinarith
  have hElam_le_Eμ_eps : Elam ≤ (1 + 2 * δ) * Eμ := by
    have hlo := (abs_le.mp hdiff_E).1
    nlinarith
  have hElam2_le : Elam ^ 2 ≤ (1 + 6 * δ) * Eμ ^ 2 := by
    have h1 : Elam ^ 2 ≤ ((1 + 2 * δ) * Eμ) ^ 2 := by nlinarith
    have h2 : (1 + 2 * δ) ^ 2 ≤ 1 + 6 * δ := by nlinarith
    nlinarith [sq_nonneg Eμ]
  have hV_diff : momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m) ≤
      (ε / 4) * Eμ ^ 2 + B₂ := by
    have h1 := (abs_le.mp hmV).2
    have h2 := (abs_le.mp (hR₂ m)).2
    linarith
  have hB2B0_le : B₂ + B₀ ≤ (ε / 4) * Eμ ^ 2 := by
    have hsq : Real.sqrt (max 0 (4 * (B₂ + |B₀|) / ε)) ^ 2 ≤ Eμ ^ 2 := by
      have hle : Real.sqrt (max 0 (4 * (B₂ + |B₀|) / ε)) ≤ Eμ :=
        le_trans (le_max_right _ _) hmEμ
      nlinarith [Real.sqrt_nonneg (max 0 (4 * (B₂ + |B₀|) / ε))]
    rw [Real.sq_sqrt (le_max_left _ _)] at hsq
    have h3 : 4 * (B₂ + |B₀|) / ε ≤ Eμ ^ 2 := (le_max_right 0 _).trans hsq
    have h4 := (div_le_iff₀ hε).mp h3
    linarith [le_abs_self B₀]
  have hcross : 2 * Elam * (Eμ - Elam) ≤ 6 * δ * Eμ ^ 2 := by
    have hup := (abs_le.mp hdiff_E).2
    have h1 : 2 * Elam * (Eμ - Elam) ≤ 2 * Elam * (δ * Elam) := by nlinarith
    have h2 : Elam ^ 2 ≤ 3 * Eμ ^ 2 := by nlinarith [sq_nonneg Eμ]
    nlinarith
  have hδC : (6 * C + 6) * δ ≤ ε / 2 := by
    have h1 : δ * (16 * (C + 2)) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ_leε
    nlinarith
  have hM_id := secondMomentMN_sub_lebesgue_eq hμ_supp hf_memLp_μ hf_memLp_lam (N m)
  have hqia_m := hqia (N m)
  change secondMomentMN μ f (N m) - secondMomentMN (unitCubeLebesgue k) f (N m) =
    (momentVN μ f (N m) - momentVN (unitCubeLebesgue k) f (N m)) + 2 * Elam * (Eμ - Elam) at hM_id
  change secondMomentMN (unitCubeLebesgue k) f (N m) ≤ C * Elam ^ 2 + B₀ at hqia_m
  have hCElam : C * Elam ^ 2 ≤ C * (1 + 6 * δ) * Eμ ^ 2 := by nlinarith
  nlinarith [sq_nonneg Eμ]

/-- **General divergence principle (Lemma 2.4 `\label{GenDiv}`)**:
Let $C \ge 1$, let $\mu$ be a Borel probability measure supported on $[0, 1]^k$, let
$(A_n)_{n \ge 1}$ be measurable sets in $\mathbb{R}^k$, and let
$f_n : \mathbb{R}^k \to [0, \infty)$ be $L^2$-functions with respect to both $\mu$ and
$\lambda_k$ such that $f_n$ vanishes outside $A_n$ on $[0, 1]^k$. Suppose $(f_n)$ satisfies
`SatisfiesETP μ f` and `SatisfiesVTP μ f`, $\sum_{n=1}^\infty \lambda_k(f_n) = \infty$, and
$\sum_{m, n \le N} \lambda_k(f_m f_n) \le C E_N(\lambda)^2 + B_0$ for all $N$. Then
$\mu(\limsup_{n \to \infty} A_n) \ge 1 / C$. -/
theorem le_measure_limsup_of_ETP_VTP {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (A : ℕ → Set (Fin k → ℝ)) (hA_meas : ∀ n, MeasurableSet (A n))
    (f : ℕ → (Fin k → ℝ) → ℝ)
    (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hf_memLp_μ : ∀ n, MemLp (f n) 2 μ)
    (hf_memLp_lam : ∀ n, MemLp (f n) 2 (unitCubeLebesgue k))
    (hf_supp : ∀ n ≥ 1, ∀ x ∈ Set.Icc (0 : Fin k → ℝ) 1, x ∉ A n → f n x = 0)
    (hdiv : ¬Summable fun n : ℕ ↦ lebesgueCubeIntegral (f (n + 1)))
    (hetp : SatisfiesETP μ f) (hvtp : SatisfiesVTP μ f)
    {C B₀ : ℝ} (hC : 1 ≤ C)
    (hqia : ∀ N : ℕ, secondMomentMN (unitCubeLebesgue k) f N ≤
      C * momentEN (unitCubeLebesgue k) f N ^ 2 + B₀) :
    ENNReal.ofReal (1 / C) ≤ μ (Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop) := by
  have hC_pos : 0 < C := by linarith
  have htend_Elam : Filter.Tendsto (momentEN (unitCubeLebesgue k) f) atTop atTop := by
    have hlam_nn : ∀ n : ℕ, 0 ≤ lebesgueCubeIntegral (f (n + 1)) := fun n ↦
      setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nonneg (n + 1) x
    have hnot_bdd : ¬∃ M : ℝ, ∀ N : ℕ, momentEN (unitCubeLebesgue k) f N ≤ M := by
      rintro ⟨M, hM⟩
      refine hdiv (summable_of_sum_range_le (c := M) hlam_nn fun N ↦ ?_)
      have hcongr : (∑ n ∈ Finset.range N, lebesgueCubeIntegral (f (n + 1))) =
          momentEN (unitCubeLebesgue k) f N := by
        rw [momentEN_eq_sum_range]
        exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_unitCubeLebesgue (f (n + 1))).symm
      rw [hcongr]
      exact hM N
    push Not at hnot_bdd
    exact (momentEN_mono (unitCubeLebesgue k) hf_nonneg).tendsto_atTop_atTop fun M ↦
      let ⟨n, hn⟩ := hnot_bdd M; ⟨n, hn.le⟩
  obtain ⟨N, hvtpN⟩ := hvtp
  have htend_EμN : Filter.Tendsto (fun m ↦ momentEN μ f (N m)) atTop atTop :=
    (tendsto_momentEN_of_ETP hf_nonneg htend_Elam hetp).comp hvtpN.1
  have h_shift_tail : ∀ K : ℕ,
      ENNReal.ofReal (1 / C) ≤ μ (⋃ n ≥ K, A (n + 1)) := by
    intro K
    let T : Set (Fin k → ℝ) := ⋃ n ≥ K, A (n + 1)
    have hT_meas : MeasurableSet T :=
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hA_meas (n + 1)
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ T)]
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    let t : ℝ := 1 / C - γ
    suffices ht : t ≤ μ.real T by
      change 1 / C ≤ (μ T).toReal + γ
      change t ≤ (μ T).toReal at ht
      linarith
    by_cases ht0 : t ≤ 0
    · exact ht0.trans ENNReal.toReal_nonneg
    push Not at ht0
    have hlt_invC : t < 1 / C := by dsimp only [t]; linarith
    have htC_lt1 : t * C < 1 := (lt_div_iff₀ hC_pos).mp hlt_invC
    let δ : ℝ := min (1 / 2) ((1 - t * C) / (3 + t))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ (1 - t * C) / (3 + t) := min_le_right _ _
    have ht_ratio : t * (C + δ) ≤ (1 - δ) ^ 2 := by
      have h1 : δ * (3 + t) ≤ 1 - t * C := (le_div_iff₀ (by positivity)).mp hδ_le
      nlinarith [sq_nonneg δ]
    have hM_ev := secondMomentMN_le_of_ETP_VTP μ hμ_supp f hf_nonneg hf_memLp_μ hf_memLp_lam
      htend_Elam hetp hvtpN hC hqia δ hδ_pos
    have hN_big : ∀ᶠ m in atTop, K + 1 ≤ N m :=
      hvtpN.1.eventually (Filter.eventually_ge_atTop (K + 1))
    have hEμ_big : ∀ᶠ m in atTop, max 1 (momentEN μ f K / δ) ≤ momentEN μ f (N m) :=
      htend_EμN.eventually (Filter.eventually_ge_atTop _)
    obtain ⟨m, hmM, hmNK, hmE⟩ := (hM_ev.and (hN_big.and hEμ_big)).exists
    let Eμ := momentEN μ f (N m)
    have hEμ_pos : 0 < Eμ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hmE)
    have hEK_le : momentEN μ f K ≤ δ * Eμ := by
      have h1 : momentEN μ f K / δ ≤ Eμ := le_trans (le_max_right _ _) hmE
      linarith [(div_le_iff₀ hδ_pos).mp h1]
    let S : (Fin k → ℝ) → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 (N m), f n x
    let S_tail : (Fin k → ℝ) → ℝ := fun x ↦ ∑ n ∈ Finset.Icc (K + 1) (N m), f n x
    have hStail_nn : ∀ x, 0 ≤ S_tail x := fun x ↦ Finset.sum_nonneg fun n _ ↦ hf_nonneg n x
    have hStail_le_S : ∀ x, S_tail x ≤ S x := fun x ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
        fun n _ _ ↦ hf_nonneg n x
    have hS_memLp : MemLp S 2 μ := memLp_finsetSum _ fun n _ ↦ hf_memLp_μ n
    have hStail_memLp : MemLp S_tail 2 μ := memLp_finsetSum _ fun n _ ↦ hf_memLp_μ n
    have hStail_int : Integrable S_tail μ := hStail_memLp.integrable one_le_two
    have hStail2_int : Integrable (fun x ↦ S_tail x ^ 2) μ :=
      (memLp_two_iff_integrable_sq hStail_memLp.aestronglyMeasurable).mp hStail_memLp
    have hS2_int : Integrable (fun x ↦ S x ^ 2) μ :=
      (memLp_two_iff_integrable_sq hS_memLp.aestronglyMeasurable).mp hS_memLp
    have h_int_Stail : ∫ x, S_tail x ∂μ = Eμ - momentEN μ f K := by
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (N m)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1 hn2
        omega
      have hunion : Finset.Icc 1 (N m) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (N m) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hsplit : Eμ = momentEN μ f K + ∑ n ∈ Finset.Icc (K + 1) (N m), cubeIntegral μ (f n) := by
        dsimp only [Eμ]
        rw [momentEN_def, momentEN_def, hunion, Finset.sum_union hdisj]
      have hsum : ∫ x, S_tail x ∂μ = ∑ n ∈ Finset.Icc (K + 1) (N m), cubeIntegral μ (f n) := by
        rw [integral_finsetSum _ fun n _ ↦ (hf_memLp_μ n).integrable one_le_two]
        exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_eq_integral hμ_supp (f n)).symm
      linarith
    let r : ℝ := ∫ x, S_tail x ∂μ
    let q : ℝ := ∫ x, S_tail x ^ 2 ∂μ
    have hr_ge : (1 - δ) * Eμ ≤ r := by
      dsimp only [r]
      linarith [h_int_Stail, hEK_le]
    have hr_pos : 0 < r := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - δ := by
        linarith [min_le_left (1 / 2 : ℝ) ((1 - t * C) / (3 + t))]
      nlinarith
    have hq_le : q ≤ (C + δ) * Eμ ^ 2 := by
      have hle_int : q ≤ ∫ x, S x ^ 2 ∂μ := integral_mono hStail2_int hS2_int fun x ↦ by
        nlinarith [hStail_nn x, hStail_le_S x]
      have hS2_eq : ∫ x, S x ^ 2 ∂μ = secondMomentMN μ f (N m) := by
        rw [secondMomentMN_def, cubeIntegral_eq_integral hμ_supp]
      linarith [hle_int, hS2_eq, hmM]
    have hStail_ae_ind : ∀ᵐ x ∂μ, S_tail x * T.indicator (1 : (Fin k → ℝ) → ℝ) x = S_tail x := by
      filter_upwards [ae_iff.mpr hμ_supp] with x hx
      by_cases hxT : x ∈ T
      · simp [Set.indicator_of_mem hxT]
      · simp only [Set.indicator_of_notMem hxT, mul_zero]
        symm
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        have hxAn : x ∉ A n := fun hmem ↦ hxT <| Set.mem_iUnion.mpr ⟨n - 1,
          Set.mem_iUnion.mpr ⟨by omega, by rwa [show n - 1 + 1 = n by omega]⟩⟩
        exact hf_supp n (by omega) x hx hxAn
    have hind_int : Integrable (T.indicator (1 : (Fin k → ℝ) → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hT_meas
    have hind_sq : (fun x ↦ (T.indicator (1 : (Fin k → ℝ) → ℝ) x) ^ 2) =
        T.indicator (1 : (Fin k → ℝ) → ℝ) := by
      ext x
      by_cases hx : x ∈ T <;> simp [hx]
    have hquad_nonneg : 0 ≤ q * (q * μ.real T - r ^ 2) := by
      have hint_t1 : Integrable (fun x ↦ q ^ 2 * T.indicator (1 : (Fin k → ℝ) → ℝ) x) μ :=
        hind_int.const_mul (q ^ 2)
      have hint_t2 : Integrable (fun x ↦ -(2 * q * r) * S_tail x) μ :=
        hStail_int.const_mul (-(2 * q * r))
      have hint_t3 : Integrable (fun x ↦ r ^ 2 * S_tail x ^ 2) μ :=
        hStail2_int.const_mul (r ^ 2)
      have hint_t23 : Integrable (fun x ↦ -(2 * q * r) * S_tail x + r ^ 2 * S_tail x ^ 2) μ :=
        hint_t2.add hint_t3
      have heq : (fun x ↦ (q * T.indicator (1 : (Fin k → ℝ) → ℝ) x - r * S_tail x) ^ 2) =ᵐ[μ]
          fun x ↦ q ^ 2 * T.indicator (1 : (Fin k → ℝ) → ℝ) x +
            (-(2 * q * r) * S_tail x + r ^ 2 * S_tail x ^ 2) := by
        filter_upwards [hStail_ae_ind] with x hx
        have hsq : (T.indicator (1 : (Fin k → ℝ) → ℝ) x) ^ 2 =
            T.indicator (1 : (Fin k → ℝ) → ℝ) x := congrFun hind_sq x
        calc (q * T.indicator (1 : (Fin k → ℝ) → ℝ) x - r * S_tail x) ^ 2
            = q ^ 2 * (T.indicator (1 : (Fin k → ℝ) → ℝ) x) ^ 2 -
                2 * q * r * (S_tail x * T.indicator (1 : (Fin k → ℝ) → ℝ) x) +
                r ^ 2 * S_tail x ^ 2 := by ring
          _ = q ^ 2 * T.indicator (1 : (Fin k → ℝ) → ℝ) x +
                (-(2 * q * r) * S_tail x + r ^ 2 * S_tail x ^ 2) := by rw [hsq, hx]; ring
      have h0 : 0 ≤ ∫ x, (q * T.indicator (1 : (Fin k → ℝ) → ℝ) x - r * S_tail x) ^ 2 ∂μ :=
        integral_nonneg fun x ↦ sq_nonneg _
      have heval : ∫ x, (q * T.indicator (1 : (Fin k → ℝ) → ℝ) x - r * S_tail x) ^ 2 ∂μ =
          q * (q * μ.real T - r ^ 2) := by
        rw [integral_congr_ae heq, integral_add hint_t1 hint_t23, integral_add hint_t2 hint_t3,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_indicator_one hT_meas]
        change q ^ 2 * μ.real T + (-(2 * q * r) * r + r ^ 2 * q) = _
        ring
      linarith
    have hq_pos : 0 < q := by
      have hq_nn : 0 ≤ q := integral_nonneg fun x ↦ sq_nonneg _
      rcases hq_nn.eq_or_lt with hq0 | hq_pos
      · exfalso
        have hzero : (fun x ↦ S_tail x ^ 2) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hStail2_int).mp hq0.symm
        have hS0 : S_tail =ᵐ[μ] 0 := hzero.mono fun x hx ↦ sq_eq_zero_iff.mp hx
        have hr0 : r = 0 := by
          dsimp only [r]
          rw [integral_congr_ae hS0]
          simp
        linarith
      · exact hq_pos
    have hcs : r ^ 2 ≤ q * μ.real T := by
      have h1 : 0 ≤ q * μ.real T - r ^ 2 := nonneg_of_mul_nonneg_right hquad_nonneg hq_pos
      linarith
    have h1δ_nn : 0 ≤ (1 - δ) * Eμ := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - δ := by
        linarith [min_le_left (1 / 2 : ℝ) ((1 - t * C) / (3 + t))]
      nlinarith
    have hfinal : t * ((C + δ) * Eμ ^ 2) ≤ (C + δ) * Eμ ^ 2 * μ.real T := by
      calc t * ((C + δ) * Eμ ^ 2) = (t * (C + δ)) * Eμ ^ 2 := by ring
        _ ≤ (1 - δ) ^ 2 * Eμ ^ 2 := by nlinarith [sq_nonneg Eμ]
        _ = ((1 - δ) * Eμ) ^ 2 := by ring
        _ ≤ r ^ 2 := by nlinarith
        _ ≤ q * μ.real T := hcs
        _ ≤ ((C + δ) * Eμ ^ 2) * μ.real T :=
          mul_le_mul_of_nonneg_right hq_le ENNReal.toReal_nonneg
    have hden_pos : 0 < (C + δ) * Eμ ^ 2 := by positivity
    nlinarith
  have hlimsup_eq : Filter.limsup (fun n ↦ A (n + 1)) Filter.atTop =
      ⋂ K : ℕ, ⋃ n ≥ K, A (n + 1) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    rfl
  rw [hlimsup_eq]
  have hanti : Antitone (fun K : ℕ ↦ ⋃ n ≥ K, A (n + 1)) := fun K₁ K₂ hK x hx ↦ by
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hK.trans hn, hxn⟩
  have hmeas_union : ∀ K : ℕ, NullMeasurableSet (⋃ n ≥ K, A (n + 1)) μ := fun K ↦
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hA_meas (n + 1)).nullMeasurableSet
  rw [hanti.measure_iInter hmeas_union ⟨0, measure_ne_top μ _⟩]
  exact le_iInf h_shift_tail

end Papers.arxiv_2412_12070
