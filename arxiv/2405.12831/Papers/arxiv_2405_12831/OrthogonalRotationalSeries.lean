module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2405_12831.GraphExamples

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Briot–Bouquet Power Series and Orthogonal Rotational Surface with $K = 1 / 2$

Convergent Briot–Bouquet power series and global smooth rotational surface across the $z$-axis with
constant canonical semi-symmetric non-metric (snm) sectional curvature $K = 1 / 2$ under standard
Lean axioms:
1. **Coefficients & majorant**: recursive sequence `ortCoeff` ($c_0 = (1 + \sqrt{3}) / 2$) and
   Cauchy majorants $|c_m| \le \frac{1}{20} \cdot 100000^m / (m + 1)^2$ ($m \ge 1$) and
   $|c_m| \le 2 \cdot 100000^m / (m + 1)^2$ ($m \ge 0$).
2. **Convergent radial series & ODE**: analyticity and $C^\infty$ smoothness of `ortSlopeSeries`
   and `ortHeightRadial` on $(-R_0, R_0)$ ($R_0 = 200000^{-1}$), `ortHeightRadial' = s / 2`, and
   $2 r (2 s(r) - 1) s'(r) + (2 s(r)^2 - 2 s(r) - 1) = r s(r)^2 (1 + s(r))$.
3. **Even 1D profile & global smooth 2D surface across the $z$-axis**: `ortProfile` solving
   $(2 u' - x) u'' = (x + u')(1 + (u')^2)$, and `ortAxisSurface` on `ortDisk` invariant under
   `rotationZ θ`, orthogonal to the $z$-axis at `0` with positive Gaussian curvature, and having
   constant canonical snm sectional curvature $K = 1 / 2$ everywhere on `ortDisk`.
4. **Erratum 6 counterexample (`errRadialSlope`, `errHeight`, `errAxisSurface`)**: explicit smooth
   rotational solution on $B(0, 1) \subset \mathbb{R}^2$ of the paper's first-integral equation and
   quadratic ODE with $z(0) = z'(0) = 0$ satisfying $K > 1 / 2$ at every off-axis point.

## Source correspondence
- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  Sec. 4, Theorem 4.5 (`\label{ort}`, Eq. `\eqref{kk}`, lines 562–590): `ortCoeff`,
  `ortSlopeSeries`, `ortHeightRadial`, `ortSlopeSeries_radial_ode`, `ortProfile`,
  `ortProfile_briotBouquet_ode`, `ortDisk`, `ortAxisSurface`,
  `surfaceCanonicalSnmSecCurvature_ortAxisSurface_euclid3UnitZ`,
  `exists_rotationalSurface_constCurvature_half_orthogonal_axis`, `errRadialSlope`, `errSlope`,
  `errRadialHeight`, `errHeight`, `errAxisSurface`, `errHeight_solves_paper_first_int`,
  `errHeight_solves_paper_quad`, `half_lt_surfaceCanonicalSnmSecCurvature_errAxisSurface`.

## Formalization Notes
- **Eq. `\eqref{kk}` and Theorem 4.5 proof (`arXiv:2405.12831v1`, lines 564–589)**: Solving
  `\eqref{Kgf}` for $\kappa$ at $K = 1 / 2$ gives $\kappa = x'(x x' + z') / (2 z' - x x')$, whereas
  Eq. `\eqref{kk}` drops the factor $x'$ inside $(x + z')$. Passing to a graph $z = z(x)$ then leads
  to the wrong ODE `(2 z' - x) z'' / (1 + z'^2)^(3/2) = (x √(1 + z'^2) + z') / √(1 + z'^2)`, its
  first integral `(2 z' - x) z' / √(1 + z'^2) = 2 (√(1 + z'^2) - 1) + x^2 / 2`, and the
  quadratic equation `(4 x^2 - (x^2 - 4)^2) z'^2 + 16 x z' + 16 - (x^2 - 4)^2 = 0`. Its explicit
  smooth branch `errHeight` (`errHeight 0 = 0`, `deriv errHeight 0 = 0`) generates a smooth
  rotational surface `errAxisSurface` on the unit disk meeting the $z$-axis orthogonally whose true
  canonical snm sectional curvature equals `1 / 2 + (√(1 + z'^2) - 1) / (2 (1 + z'^2)) > 1 / 2`
  at every off-axis point (`half_lt_surfaceCanonicalSnmSecCurvature_errAxisSurface`,
  `surfaceCanonicalSnmSecCurvature_errAxisSurface_half_zero_ne`).
-/

public section
namespace Papers.arxiv_2405_12831
open CovariantDerivative Filter Function Manifold PaperLib.Analysis.PDE ParametricSurface Set
  TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
private abbrev proj2 (i : Fin 2) : E2 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

/-! ### Step 1: Recursive Briot–Bouquet coefficients and Cauchy majorant bound -/

private def ortCoeffAux : ℕ → ℝ
  | 0 => (1 + Real.sqrt 3) / 2
  | n + 1 =>
      -(1 / Real.sqrt 3) * (∑ i ∈ (Finset.Ico 1 (n + 1)).attach,
          have : i.1 < n + 1 := (Finset.mem_Ico.mp i.2).2
          have : n + 1 - i.1 < n + 1 := by have := (Finset.mem_Ico.mp i.2).1; omega
          ortCoeffAux i.1 * ortCoeffAux (n + 1 - i.1)) +
        (1 / (2 * Real.sqrt 3 * (n + 2 : ℝ))) *
          ((∑ i ∈ (Finset.range (n + 1)).attach,
              have : i.1 < n + 1 := Finset.mem_range.mp i.2
              have : n - i.1 < n + 1 := by omega
              ortCoeffAux i.1 * ortCoeffAux (n - i.1)) +
            (∑ i ∈ (Finset.range (n + 1)).attach, ∑ j ∈ (Finset.range (n + 1 - i.1)).attach,
              have : i.1 < n + 1 := Finset.mem_range.mp i.2
              have : j.1 < n + 1 := by have := Finset.mem_range.mp j.2; omega
              have : n - i.1 - j.1 < n + 1 := by omega
              ortCoeffAux i.1 * ortCoeffAux j.1 * ortCoeffAux (n - i.1 - j.1)))
termination_by m => m

/-- Recursive power-series coefficients for the radial Briot–Bouquet slope function. -/
def ortCoeff : ℕ → ℝ := ortCoeffAux
/-- Initial coefficient `ortCoeff 0 = (1 + √3) / 2`. -/
@[simp, grind =]
theorem ortCoeff_zero : ortCoeff 0 = (1 + Real.sqrt 3) / 2 := by simp [ortCoeff, ortCoeffAux]

/-- Defining recurrence for `ortCoeff (n + 1)`. -/
theorem ortCoeff_succ (n : ℕ) :
    ortCoeff (n + 1) =
      -(1 / Real.sqrt 3) * (∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i)) +
        (1 / (2 * Real.sqrt 3 * (n + 2 : ℝ))) *
          ((∑ i ∈ Finset.range (n + 1), ortCoeff i * ortCoeff (n - i)) +
            (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
              ortCoeff i * ortCoeff j * ortCoeff (n - i - j))) := by
  conv_lhs => unfold ortCoeff; rw [ortCoeffAux]
  change -(1 / Real.sqrt 3) *
      (∑ i ∈ (Finset.Ico 1 (n + 1)).attach, ortCoeff i.1 * ortCoeff (n + 1 - i.1)) +
    (1 / (2 * Real.sqrt 3 * (n + 2 : ℝ))) *
      ((∑ i ∈ (Finset.range (n + 1)).attach, ortCoeff i.1 * ortCoeff (n - i.1)) +
        (∑ i ∈ (Finset.range (n + 1)).attach, ∑ j ∈ (Finset.range (n + 1 - i.1)).attach,
          ortCoeff i.1 * ortCoeff j.1 * ortCoeff (n - i.1 - j.1))) = _
  rw [Finset.sum_attach _ (fun i ↦ ortCoeff i * ortCoeff (n + 1 - i)),
    Finset.sum_attach _ (fun i ↦ ortCoeff i * ortCoeff (n - i))]; congr 3
  exact (Finset.sum_attach _ (fun i ↦ ∑ j ∈ (Finset.range (n + 1 - i)).attach,
    ortCoeff i * ortCoeff j.1 * ortCoeff (n - i - j.1))).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_attach _
      (fun j ↦ ortCoeff i * ortCoeff j * ortCoeff (n - i - j)))
/-- Linear factor identity `2 * ortCoeff 0 - 1 = √3` at the origin. -/
theorem two_mul_ortCoeff_zero_sub_one : 2 * ortCoeff 0 - 1 = Real.sqrt 3 := by
  rw [ortCoeff_zero]; ring
/-- Quadratic root identity `2 * ortCoeff 0 ^ 2 - 2 * ortCoeff 0 - 1 = 0` at the origin. -/
theorem ortCoeff_zero_quad : 2 * ortCoeff 0 ^ 2 - 2 * ortCoeff 0 - 1 = 0 := by
  rw [ortCoeff_zero]; linear_combination (1 / 2 : ℝ) * Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)

private def ortQuadConv (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), ortCoeff i * ortCoeff (n - i)
private def ortCubicConv (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ortCoeff i * ortQuadConv (n - i)
private theorem ortCubicConv_eq_double_sum (n : ℕ) :
    ortCubicConv n = ∑ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n + 1 - i), ortCoeff i * ortCoeff j * ortCoeff (n - i - j) := by
  unfold ortCubicConv ortQuadConv; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum, show n - i + 1 = n + 1 - i by omega]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
private theorem ortQuadConv_succ_eq (n : ℕ) :
    ortQuadConv (n + 1) = 2 * ortCoeff 0 * ortCoeff (n + 1) +
      ∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i) := by
  unfold ortQuadConv; rw [Finset.sum_range_succ, Nat.sub_self]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_zero]; ring
private theorem ortCoeff_recurrence_rel (n : ℕ) :
    (n + 2 : ℝ) * (2 * ortQuadConv (n + 1) - 2 * ortCoeff (n + 1)) =
      ortQuadConv n + ortCubicConv n := by
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  have hc0 : 2 * (2 * ortCoeff 0 * ortCoeff (n + 1)) - 2 * ortCoeff (n + 1) =
      2 * Real.sqrt 3 * ortCoeff (n + 1) := by
    linear_combination 2 * ortCoeff (n + 1) * two_mul_ortCoeff_zero_sub_one
  have hqn_def : ∑ i ∈ Finset.range (n + 1), ortCoeff i * ortCoeff (n - i) = ortQuadConv n := rfl
  rw [ortQuadConv_succ_eq, show 2 * (2 * ortCoeff 0 * ortCoeff (n + 1) +
        ∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i)) - 2 * ortCoeff (n + 1) =
      2 * Real.sqrt 3 * ortCoeff (n + 1) +
        2 * ∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i) by linarith,
    ortCoeff_succ, ← ortCubicConv_eq_double_sum, hqn_def]
  set S := ∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i)
  set R := ortQuadConv n + ortCubicConv n; field_simp [hsqrt, hn2]; ring
private theorem sum_inv_sq_le_two_sub (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]; push_cast
    have h1 : (0 : ℝ) < N + 1 := by positivity
    have h2 : (0 : ℝ) < N + 1 + 1 := by positivity
    have hstep : 1 / ((N : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, add_sub_cancel_left]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by nlinarith)
    linarith
private theorem sum_inv_sq_conv_le (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), 1 / (((i : ℝ) + 1) ^ 2 * (((N - i : ℕ) : ℝ) + 1) ^ 2)) ≤
      16 / ((N : ℝ) + 2) ^ 2 := by
  have hpt : ∀ i ∈ Finset.range (N + 1),
      1 / (((i : ℝ) + 1) ^ 2 * (((N - i : ℕ) : ℝ) + 1) ^ 2) ≤ (4 / ((N : ℝ) + 2) ^ 2) *
        (1 / ((i : ℝ) + 1) ^ 2 + 1 / (((N - i : ℕ) : ℝ) + 1) ^ 2) := by
    intro i hi; have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set a : ℝ := (i : ℝ) + 1; set b : ℝ := ((N - i : ℕ) : ℝ) + 1
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    rw [show (N : ℝ) + 2 = a + b by dsimp [a, b]; rw [Nat.cast_sub hi_le]; ring]
    have hpos : 0 < (a + b) ^ 2 * (a ^ 2 * b ^ 2) := by positivity
    rw [show (4 / (a + b) ^ 2) * (1 / a ^ 2 + 1 / b ^ 2) =
        4 * (b ^ 2 + a ^ 2) / ((a + b) ^ 2 * (a ^ 2 * b ^ 2)) by
          field_simp [ha.ne', hb.ne', (add_pos ha hb).ne'],
      show 1 / (a ^ 2 * b ^ 2) = (a + b) ^ 2 / ((a + b) ^ 2 * (a ^ 2 * b ^ 2)) by
        field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a - b)]) hpos.le
  have hrefl := Finset.sum_range_reflect (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (N + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  have hsum : (∑ i ∈ Finset.range (N + 1), 1 / ((i : ℝ) + 1) ^ 2) ≤ 2 := by
    linarith [sum_inv_sq_le_two_sub N, (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrefl, ← two_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum zero_le_two)
    (by positivity)).trans_eq (by ring)
private theorem abs_sum_conv_le {f g : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ)
    (hf : ∀ i ≤ N, |f i| ≤ A * (100000 : ℝ) ^ i / ((i : ℝ) + 1) ^ 2)
    (hg : ∀ j ≤ N, |g j| ≤ B * (100000 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) :
    |∑ i ∈ Finset.range (N + 1), f i * g (N - i)| ≤
      16 * A * B * (100000 : ℝ) ^ N / ((N : ℝ) + 2) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range (N + 1), |f i * g (N - i)| ≤
      (A * B * (100000 : ℝ) ^ N) * (1 / (((i : ℝ) + 1) ^ 2 * (((N - i : ℕ) : ℝ) + 1) ^ 2)) := by
    intro i hi; have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [abs_mul]
    refine (mul_le_mul (hf i hi_le) (hg (N - i) (Nat.sub_le N i))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm, ← mul_one_div]; congr 1
    rw [show A * (100000 : ℝ) ^ i * (B * (100000 : ℝ) ^ (N - i)) =
        A * B * (100000 : ℝ) ^ (i + (N - i)) by rw [pow_add]; ring, Nat.add_sub_of_le hi_le]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_inv_sq_conv_le N) (by positivity)).trans_eq (by ring)
private theorem abs_ortCoeff_zero_le_two : |ortCoeff 0| ≤ 2 := by
  have hle : Real.sqrt 3 ≤ 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
  rw [abs_of_pos (by rw [ortCoeff_zero]; positivity), ortCoeff_zero]; linarith
private theorem three_halves_le_sqrt_three : (3 / 2 : ℝ) ≤ Real.sqrt 3 :=
  (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
private theorem abs_ortQuadConv_le_of_bound {n : ℕ}
    (hb : ∀ k ≤ n, |ortCoeff k| ≤ 2 * (100000 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) :
    |ortQuadConv n| ≤ 64 * (100000 : ℝ) ^ n / ((n : ℝ) + 2) ^ 2 := by
  simpa [ortQuadConv] using
    (abs_sum_conv_le (by norm_num) (by norm_num) n hb hb).trans_eq (by ring)
private theorem abs_ortCubicConv_le_of_bound {n : ℕ}
    (hb : ∀ k ≤ n, |ortCoeff k| ≤ 2 * (100000 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) :
    |ortCubicConv n| ≤ 2048 * (100000 : ℝ) ^ n / ((n : ℝ) + 2) ^ 2 := by
  have hq : ∀ j ≤ n, |ortQuadConv j| ≤ 64 * (100000 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 := fun j hj ↦
    (abs_ortQuadConv_le_of_bound fun k hk ↦ hb k (hk.trans hj)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [(by positivity : (0 : ℝ) ≤ j)]))
  simpa [ortCubicConv] using
    (abs_sum_conv_le (by norm_num) (by norm_num) n hb hq).trans_eq (by ring)

/-- Cauchy majorant bound `|ortCoeff m| ≤ (1 / 20) * 100000 ^ m / (m + 1) ^ 2` for `1 ≤ m`. -/
theorem abs_ortCoeff_le_of_one_le :
    ∀ {m : ℕ}, 1 ≤ m → |ortCoeff m| ≤ (1 / 20 : ℝ) * (100000 : ℝ) ^ m / (m + 1 : ℝ) ^ 2 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
    have hb : ∀ k ≤ n, |ortCoeff k| ≤ 2 * (100000 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using abs_ortCoeff_zero_le_two
      · exact (ih k (by omega) (by omega)).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
    let fIco (k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ n then ortCoeff k else 0
    have hfIco : ∀ k ≤ n + 1, |fIco k| ≤ (1 / 20 : ℝ) * (100000 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by
      intro k _; dsimp [fIco]; split_ifs with hk; · exact ih k (by omega) hk.1
      rw [abs_zero]; positivity
    have hsum_eq : (∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i)) =
        ∑ i ∈ Finset.range (n + 1 + 1), fIco i * fIco (n + 1 - i) := by
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (Finset.sum_subset
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega) fun i hi hni ↦ ?_)
      · rw [Finset.mem_Ico] at hi
        simp [fIco, show 1 ≤ i ∧ i ≤ n by omega, show 1 ≤ n + 1 - i ∧ n + 1 - i ≤ n by omega]
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hni
        by_cases h1 : 1 ≤ i ∧ i ≤ n <;> [omega; simp [fIco, h1]]
    have hIco : |∑ i ∈ Finset.Ico 1 (n + 1), ortCoeff i * ortCoeff (n + 1 - i)| ≤
        (16 / 400 : ℝ) * (100000 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) ^ 2 := by
      rw [hsum_eq]
      refine (abs_sum_conv_le (by norm_num) (by norm_num) (n + 1) hfIco hfIco).trans ?_
      rw [show 16 * (1 / 20 : ℝ) * (1 / 20 : ℝ) = 16 / 400 by norm_num]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ n)])
    have hsqrt_inv : 1 / Real.sqrt 3 ≤ 2 / 3 :=
      (one_div_le_one_div_of_le (by norm_num) three_halves_le_sqrt_three).trans_eq (by norm_num)
    have hden_inv : 1 / (2 * Real.sqrt 3 * ((n : ℝ) + 2)) ≤ 1 / 6 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by nlinarith [three_halves_le_sqrt_three, (by positivity : (0 : ℝ) ≤ n)])
    have hQT : |ortQuadConv n + ortCubicConv n| ≤ 2112 * (100000 : ℝ) ^ n / ((n : ℝ) + 2) ^ 2 :=
      (abs_add_le _ _).trans ((add_le_add (abs_ortQuadConv_le_of_bound hb)
        (abs_ortCubicConv_le_of_bound hb)).trans_eq (by ring))
    have hqn_def : ∑ i ∈ Finset.range (n + 1), ortCoeff i * ortCoeff (n - i) = ortQuadConv n := rfl
    rw [ortCoeff_succ, ← ortCubicConv_eq_double_sum, hqn_def]; push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 1 / Real.sqrt 3 by positivity),
      abs_of_pos (show (0 : ℝ) < 1 / (2 * Real.sqrt 3 * ((n : ℝ) + 2)) by positivity)]
    refine (add_le_add (mul_le_mul hsqrt_inv hIco (abs_nonneg _) (by positivity))
      (mul_le_mul hden_inv hQT (abs_nonneg _) (by positivity))).trans ?_
    rw [show (2 / 3 : ℝ) * ((16 / 400 : ℝ) * (100000 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) ^ 2) +
        (1 / 6 : ℝ) * (2112 * (100000 : ℝ) ^ n / ((n : ℝ) + 2) ^ 2) =
        ((2 / 75 : ℝ) + (352 / 100000 : ℝ)) * (100000 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) ^ 2 by
      rw [pow_succ]; ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
/-- Uniform Cauchy majorant bound `|ortCoeff m| ≤ 2 * 100000 ^ m / (m + 1) ^ 2` for all `m : ℕ`. -/
theorem abs_ortCoeff_le (m : ℕ) :
    |ortCoeff m| ≤ 2 * (100000 : ℝ) ^ m / (m + 1 : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using abs_ortCoeff_zero_le_two
  · exact (abs_ortCoeff_le_of_one_le (Nat.one_le_iff_ne_zero.mpr hm)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (by positivity))
private theorem abs_ortCoeff_le_geom (m : ℕ) : |ortCoeff m| ≤ 2 * (100000 : ℝ) ^ m :=
  (abs_ortCoeff_le m).trans (div_le_self (by positivity)
    (by nlinarith [(by positivity : (0 : ℝ) ≤ m)]))

/-! ### Step 2: Convergent radial power series and radial Briot–Bouquet ODE -/

/-- Radius parameter `R₀ = 200000⁻¹` on which the radial Briot–Bouquet series converges. -/
def ortRadius : ℝ := (200000 : ℝ)⁻¹
/-- Unfolding identity for `ortRadius`. -/
theorem ortRadius_def : ortRadius = (200000 : ℝ)⁻¹ := by rfl
/-- Strict positivity of `ortRadius`. -/
theorem ortRadius_pos : 0 < ortRadius := by rw [ortRadius_def]; positivity

/-- Convergent radial slope power series `s(r) = ∑' n, ortCoeff n * r ^ n`. -/
def ortSlopeSeries (r : ℝ) : ℝ := ∑' n : ℕ, ortCoeff n * r ^ n
/-- Function-level unfolding identity for `ortSlopeSeries`. -/
theorem ortSlopeSeries_def : ortSlopeSeries = fun r ↦ ∑' n : ℕ, ortCoeff n * r ^ n := by rfl
/-- Pointwise unfolding identity for `ortSlopeSeries`. -/
theorem ortSlopeSeries_apply (r : ℝ) : ortSlopeSeries r = ∑' n : ℕ, ortCoeff n * r ^ n := by rfl

/-- Convergent radial height series `(1 / 2) * ∑' n, (ortCoeff n / (n + 1)) * r ^ (n + 1)`. -/
def ortHeightRadial (r : ℝ) : ℝ := (1 / 2 : ℝ) * ∑' n : ℕ, (ortCoeff n / (n + 1 : ℝ)) * r ^ (n + 1)
/-- Function-level unfolding identity for `ortHeightRadial`. -/
theorem ortHeightRadial_def :
    ortHeightRadial =
      fun r ↦ (1 / 2 : ℝ) * ∑' n : ℕ, (ortCoeff n / (n + 1 : ℝ)) * r ^ (n + 1) := by rfl
/-- Pointwise unfolding identity for `ortHeightRadial`. -/
theorem ortHeightRadial_apply (r : ℝ) :
    ortHeightRadial r = (1 / 2 : ℝ) * ∑' n : ℕ, (ortCoeff n / (n + 1 : ℝ)) * r ^ (n + 1) := by rfl
/-- Value of `ortSlopeSeries` at `0`. -/
@[simp, grind =]
theorem ortSlopeSeries_zero : ortSlopeSeries 0 = (1 + Real.sqrt 3) / 2 := by
  rw [ortSlopeSeries_apply, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
/-- Value of `ortHeightRadial` at `0`. -/
@[simp, grind =]
theorem ortHeightRadial_zero : ortHeightRadial 0 = 0 := by simp [ortHeightRadial_apply]

private theorem norm_mul_pow_le_half_pow {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (100000 : ℝ) ^ n) {r : ℝ} (hr : r ∈ Set.Ioo (-ortRadius) ortRadius)
    (n : ℕ) : ‖c n * r ^ n‖ ≤ B * (1 / 2 : ℝ) ^ n := by
  have hR : 0 < ortRadius := ortRadius_pos
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hr.1.le, hr.2.le⟩) n)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show B * (100000 : ℝ) ^ n * ortRadius ^ n = B * ((100000 : ℝ) * ortRadius) ^ n by
    rw [mul_pow]; ring, ortRadius_def]; norm_num
private theorem summable_norm_of_geom_bound {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ n, |c n| ≤ B * (100000 : ℝ) ^ n) {r : ℝ} (hr : r ∈ Set.Ioo (-ortRadius) ortRadius) :
    Summable (fun n : ℕ ↦ ‖c n * r ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_mul_pow_le_half_pow hB hc hr)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)
private theorem analyticOnNhd_ofScalars_of_geom_bound {c : ℕ → ℝ} {B : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ B * (100000 : ℝ) ^ n) :
    AnalyticOnNhd ℝ (fun r ↦ ∑' n : ℕ, c n * r ^ n) (Set.Ioo (-ortRadius) ortRadius) := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  let R₁ : ℝ≥0 := ⟨(100000 : ℝ)⁻¹, by positivity⟩
  have hrad : (R₁ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound B fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hc n) (by positivity)).trans_eq ?_
    change B * (100000 : ℝ) ^ n * ((100000 : ℝ)⁻¹) ^ n = B; rw [mul_assoc, ← mul_pow]; norm_num
  have hsub : Set.Ioo (-ortRadius) ortRadius ⊆ Metric.eball (0 : ℝ) p.radius := fun r hr ↦ by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : (200000 : ℝ)⁻¹ < (100000 : ℝ)⁻¹ := by norm_num
    have habs : |r| < (R₁ : ℝ) := (ortRadius_def ▸ abs_lt.mpr hr).trans hlt
    have henorm : ‖r‖ₑ < (R₁ : ℝ≥0∞) := by
      rwa [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
    exact henorm.trans_le hrad
  have hsum_eq : (fun r ↦ ∑' n : ℕ, c n * r ^ n) = p.sum := by
    funext r; simp [FormalMultilinearSeries.sum, p, mul_comm]
  rw [hsum_eq]; exact p.analyticOnNhd.mono hsub

/-- Real-analyticity of `ortSlopeSeries` on `(-ortRadius, ortRadius)`. -/
theorem analyticOnNhd_ortSlopeSeries :
    AnalyticOnNhd ℝ ortSlopeSeries (Set.Ioo (-ortRadius) ortRadius) :=
  analyticOnNhd_ofScalars_of_geom_bound abs_ortCoeff_le_geom
/-- Smoothness (`C^∞`) of `ortSlopeSeries` on `(-ortRadius, ortRadius)`. -/
theorem contDiffOn_ortSlopeSeries :
    ContDiffOn ℝ ∞ ortSlopeSeries (Set.Ioo (-ortRadius) ortRadius) :=
  analyticOnNhd_ortSlopeSeries.contDiffOn_of_completeSpace
private def ortHeightCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 2 : ℝ) * (ortCoeff n / (n + 1 : ℝ))
/-- Real-analyticity of `ortHeightRadial` on `(-ortRadius, ortRadius)`. -/
theorem analyticOnNhd_ortHeightRadial :
    AnalyticOnNhd ℝ ortHeightRadial (Set.Ioo (-ortRadius) ortRadius) := by
  have hbound : ∀ m : ℕ, |ortHeightCoeff m| ≤ 1 * (100000 : ℝ) ^ m := fun m ↦ by
    cases m with
    | zero => simp [ortHeightCoeff]
    | succ n =>
      dsimp only [ortHeightCoeff]
      rw [abs_mul, abs_div (ortCoeff n), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
      have h1 : |ortCoeff n| / ((n : ℝ) + 1) ≤ 2 * (100000 : ℝ) ^ n :=
        (div_le_self (abs_nonneg _) (by linarith [(by positivity : (0 : ℝ) ≤ n)])).trans
          (abs_ortCoeff_le_geom n)
      rw [pow_succ]; linarith [(by positivity : (0 : ℝ) ≤ (100000 : ℝ) ^ n)]
  refine (analyticOnNhd_ofScalars_of_geom_bound hbound).congr isOpen_Ioo fun r hr ↦ ?_
  rw [((summable_norm_of_geom_bound zero_le_one hbound hr).of_norm).tsum_eq_zero_add,
    ortHeightRadial_apply]
  simp only [ortHeightCoeff, zero_mul, zero_add, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring
/-- Smoothness (`C^∞`) of `ortHeightRadial` on `(-ortRadius, ortRadius)`. -/
theorem contDiffOn_ortHeightRadial :
    ContDiffOn ℝ ∞ ortHeightRadial (Set.Ioo (-ortRadius) ortRadius) :=
  analyticOnNhd_ortHeightRadial.contDiffOn_of_completeSpace
/-- Termwise derivative of `ortHeightRadial` on `(-ortRadius, ortRadius)`. -/
theorem hasDerivAt_ortHeightRadial :
    ∀ r ∈ Set.Ioo (-ortRadius) ortRadius, HasDerivAt ortHeightRadial (ortSlopeSeries r / 2) r := by
  intro r hr
  have hu : Summable (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hg : ∀ n y, y ∈ Set.Ioo (-ortRadius) ortRadius →
      HasDerivAt (fun z : ℝ ↦ (ortCoeff n / (n + 1 : ℝ)) * z ^ (n + 1))
        (ortCoeff n * y ^ n) y := fun n y _ ↦ by
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) y).const_mul (ortCoeff n / (n + 1 : ℝ)) using 1
    push_cast; field_simp [hn1]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg
    (fun n _ hy ↦ norm_mul_pow_le_half_pow (by norm_num) abs_ortCoeff_le_geom hy n)
    ⟨neg_lt_zero.mpr ortRadius_pos, ortRadius_pos⟩
    (by simp : Summable (fun n : ℕ ↦ (ortCoeff n / (n + 1 : ℝ)) * (0 : ℝ) ^ (n + 1))) hr
  rw [ortHeightRadial_def]; convert htsum.const_mul (1 / 2 : ℝ) using 1
  rw [← ortSlopeSeries_apply]; ring
/-- Explicit formula `deriv ortHeightRadial r = ortSlopeSeries r / 2`. -/
theorem deriv_ortHeightRadial {r : ℝ} (hr : r ∈ Set.Ioo (-ortRadius) ortRadius) :
    deriv ortHeightRadial r = ortSlopeSeries r / 2 := (hasDerivAt_ortHeightRadial r hr).deriv
private theorem hasSum_range_conv_pow {a b : ℕ → ℝ} {y : ℝ}
    (ha : Summable (fun n ↦ ‖a n * y ^ n‖)) (hb : Summable (fun n ↦ ‖b n * y ^ n‖)) :
    HasSum (fun n ↦ (∑ i ∈ Finset.range (n + 1), a i * b (n - i)) * y ^ n)
      ((∑' n, a n * y ^ n) * ∑' n, b n * y ^ n) := by
  refine (hasSum_sum_range_mul_of_summable_norm ha hb).congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show (a i * y ^ i) * (b (n - i) * y ^ (n - i)) = (a i * b (n - i)) * (y ^ i * y ^ (n - i)) by
      ring, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
/-- **Exact radial Briot–Bouquet ODE**: on `(-ortRadius, ortRadius)`, `ortSlopeSeries` satisfies
`2 * r * (2 * s(r) - 1) * s'(r) + (2 * s(r)^2 - 2 * s(r) - 1) = r * s(r)^2 * (1 + s(r))`. -/
theorem ortSlopeSeries_radial_ode :
    ∀ r ∈ Set.Ioo (-ortRadius) ortRadius,
      2 * r * (2 * ortSlopeSeries r - 1) * deriv ortSlopeSeries r +
          (2 * ortSlopeSeries r ^ 2 - 2 * ortSlopeSeries r - 1) =
        r * ortSlopeSeries r ^ 2 * (1 + ortSlopeSeries r) := by
  intro r hr; have hR_pos : 0 < ortRadius := ortRadius_pos
  have hQ_geom (n : ℕ) : |ortQuadConv n| ≤ 64 * (100000 : ℝ) ^ n :=
    (abs_ortQuadConv_le_of_bound fun k _ ↦ abs_ortCoeff_le k).trans
      (div_le_self (by positivity) (by nlinarith [(by positivity : (0 : ℝ) ≤ n)]))
  have hT_geom (n : ℕ) : |ortCubicConv n| ≤ 2048 * (100000 : ℝ) ^ n :=
    (abs_ortCubicConv_le_of_bound fun k _ ↦ abs_ortCoeff_le k).trans
      (div_le_self (by positivity) (by nlinarith [(by positivity : (0 : ℝ) ≤ n)]))
  let PCoef (n : ℕ) : ℝ := 2 * ortQuadConv (n + 1) - 2 * ortCoeff (n + 1)
  have hsum_ident : ∀ y ∈ Set.Ioo (-ortRadius) ortRadius,
      (∑' n : ℕ, PCoef n * y ^ (n + 2)) =
        y * (2 * ortSlopeSeries y ^ 2 - 2 * ortSlopeSeries y - 1) ∧
      HasSum (fun n : ℕ ↦ (ortQuadConv n + ortCubicConv n) * y ^ (n + 1))
        (y * ortSlopeSeries y ^ 2 * (1 + ortSlopeSeries y)) := fun y hy ↦ by
    have hfn := summable_norm_of_geom_bound (by norm_num) abs_ortCoeff_le_geom hy
    have hqn := summable_norm_of_geom_bound (by norm_num) hQ_geom hy
    have hsq : HasSum (fun n : ℕ ↦ ortQuadConv n * y ^ n) (ortSlopeSeries y ^ 2) := by
      rw [sq, ortSlopeSeries_apply]; exact hasSum_range_conv_pow hfn hfn
    have hcube : HasSum (fun n : ℕ ↦ ortCubicConv n * y ^ n) (ortSlopeSeries y ^ 3) := by
      rw [show ortSlopeSeries y ^ 3 = ortSlopeSeries y * (∑' n : ℕ, ortQuadConv n * y ^ n) by
        rw [hsq.tsum_eq]; ring, ortSlopeSeries_apply]; exact hasSum_range_conv_pow hfn hqn
    have hs1 : HasSum (fun n : ℕ ↦ ortCoeff n * y ^ n) (ortSlopeSeries y) := by
      simpa [ortSlopeSeries_apply] using hfn.of_norm.hasSum
    have hcomb : HasSum (fun n : ℕ ↦ (2 * ortQuadConv n - 2 * ortCoeff n) * y ^ n)
        (2 * ortSlopeSeries y ^ 2 - 2 * ortSlopeSeries y) := by
      convert (hsq.mul_left 2).sub (hs1.mul_left 2) using 1; funext n; ring
    have hshift := (hasSum_nat_add_iff' 1).mpr hcomb
    have h0term : ∑ i ∈ Finset.range 1, (2 * ortQuadConv i - 2 * ortCoeff i) * y ^ i = 1 := by
      have hq0 : ortQuadConv 0 = ortCoeff 0 ^ 2 := by rw [ortQuadConv]; simp [sq]
      rw [Finset.sum_range_one, pow_zero, mul_one, hq0]; linear_combination ortCoeff_zero_quad
    rw [h0term] at hshift
    have hP : HasSum (fun n : ℕ ↦ PCoef n * y ^ (n + 2))
        (y * (2 * ortSlopeSeries y ^ 2 - 2 * ortSlopeSeries y - 1)) :=
      (hshift.mul_left y).congr_fun fun n ↦ by dsimp [PCoef]; ring
    have hRHS : HasSum (fun n : ℕ ↦ (ortQuadConv n + ortCubicConv n) * y ^ (n + 1))
        (y * (ortSlopeSeries y ^ 2 + ortSlopeSeries y ^ 3)) :=
      ((hsq.add hcube).mul_left y).congr_fun fun n ↦ by ring
    exact ⟨hP.tsum_eq, by convert hRHS using 1; ring⟩
  have hu : Summable (fun n : ℕ ↦ 2112 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2112
  have hg : ∀ n y, y ∈ Set.Ioo (-ortRadius) ortRadius →
      HasDerivAt (fun z : ℝ ↦ PCoef n * z ^ (n + 2))
        ((ortQuadConv n + ortCubicConv n) * y ^ (n + 1)) y := fun n y _ ↦ by
    convert (hasDerivAt_pow (n + 2) y).const_mul (PCoef n) using 1
    rw [← ortCoeff_recurrence_rel n]; push_cast; ring
  have hQT_geom (n : ℕ) : |ortQuadConv n + ortCubicConv n| ≤ 2112 * (100000 : ℝ) ^ n := by
    linarith [abs_add_le (ortQuadConv n) (ortCubicConv n), hQ_geom n, hT_geom n]
  have hg' : ∀ n y, y ∈ Set.Ioo (-ortRadius) ortRadius →
      ‖(ortQuadConv n + ortCubicConv n) * y ^ (n + 1)‖ ≤ 2112 * (1 / 2 : ℝ) ^ n := fun n y hy ↦ by
    have hy1 : ‖y‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact (abs_le.mpr ⟨hy.1.le, hy.2.le⟩).trans (by rw [ortRadius_def]; norm_num)
    rw [pow_succ, ← mul_assoc, norm_mul]
    exact (mul_le_mul (norm_mul_pow_le_half_pow (by norm_num) hQT_geom hy n) hy1
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩
    (by simp : Summable (fun n : ℕ ↦ PCoef n * (0 : ℝ) ^ (n + 2))) hr
  rw [(hsum_ident r hr).2.tsum_eq] at htsum_deriv
  have hev : (fun z : ℝ ↦ ∑' n : ℕ, PCoef n * z ^ (n + 2)) =ᶠ[𝓝 r]
      fun z : ℝ ↦ z * (2 * ortSlopeSeries z ^ 2 - 2 * ortSlopeSeries z - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz using (hsum_ident z hz).1
  have hd1 := htsum_deriv.congr_of_eventuallyEq hev.symm
  have hs_diff : DifferentiableAt ℝ ortSlopeSeries r :=
    (contDiffOn_ortSlopeSeries.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
  have hd_quad : HasDerivAt (fun z : ℝ ↦ 2 * ortSlopeSeries z ^ 2 - 2 * ortSlopeSeries z - 1)
      ((2 * (2 * ortSlopeSeries r ^ 1 * deriv ortSlopeSeries r) - 2 * deriv ortSlopeSeries r) - 0)
      r := (((hs_diff.hasDerivAt.pow 2).const_mul 2).sub (hs_diff.hasDerivAt.const_mul 2)).sub
        (hasDerivAt_const r 1)
  have heq := ((hasDerivAt_id r).mul hd_quad).unique hd1
  dsimp only [id_eq] at heq; linarith

/-! ### Step 3: Even 1D profile and global smooth 2D rotational surface across the `z`-axis -/

/-- Parameter disk radius `√(ortRadius / 2)` for the rotational graph across the `z`-axis. -/
def ortDiskRadius : ℝ := Real.sqrt (ortRadius / 2)
/-- Unfolding identity for `ortDiskRadius`. -/
theorem ortDiskRadius_def : ortDiskRadius = Real.sqrt (ortRadius / 2) := by rfl
/-- Strict positivity of `ortDiskRadius`. -/
theorem ortDiskRadius_pos : 0 < ortDiskRadius := Real.sqrt_pos.mpr (half_pos ortRadius_pos)
/-- Squaring identity `ortDiskRadius ^ 2 = ortRadius / 2`. -/
theorem sq_ortDiskRadius : ortDiskRadius ^ 2 = ortRadius / 2 :=
  Real.sq_sqrt (half_pos ortRadius_pos).le
private theorem sq_mem_Ioo_ortRadius {x : ℝ} (hx : x ∈ Set.Ioo (-ortDiskRadius) ortDiskRadius) :
    x ^ 2 ∈ Set.Ioo (-ortRadius) ortRadius := by
  refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr ortRadius_pos) (sq_nonneg x), ?_⟩
  have hsq : x ^ 2 < ortDiskRadius ^ 2 :=
    (sq_abs x) ▸ pow_lt_pow_left₀ (abs_lt.mpr hx) (abs_nonneg x) two_ne_zero
  linarith [sq_ortDiskRadius, ortRadius_pos]
/-- Even real-analytic 1D profile `ortProfile x = ortHeightRadial (x ^ 2)`. -/
def ortProfile (x : ℝ) : ℝ := ortHeightRadial (x ^ 2)
/-- Function-level unfolding identity for `ortProfile`. -/
theorem ortProfile_def : ortProfile = fun x ↦ ortHeightRadial (x ^ 2) := by rfl
/-- Pointwise unfolding identity for `ortProfile`. -/
theorem ortProfile_apply (x : ℝ) : ortProfile x = ortHeightRadial (x ^ 2) := by rfl
/-- Smoothness (`C^∞`) of `ortProfile` on `(-ortDiskRadius, ortDiskRadius)`. -/
theorem contDiffOn_ortProfile :
    ContDiffOn ℝ ∞ ortProfile (Set.Ioo (-ortDiskRadius) ortDiskRadius) :=
  contDiffOn_ortHeightRadial.comp (contDiff_id.pow 2).contDiffOn fun _ hx ↦ sq_mem_Ioo_ortRadius hx
/-- Even symmetry `ortProfile (-x) = ortProfile x`. -/
@[simp, grind =]
theorem ortProfile_neg (x : ℝ) : ortProfile (-x) = ortProfile x := by simp [ortProfile_apply]
/-- Vanishing of `ortProfile` at `0`. -/
@[simp, grind =]
theorem ortProfile_zero : ortProfile 0 = 0 := by simp [ortProfile_apply]
/-- Derivative `HasDerivAt ortProfile (x * ortSlopeSeries (x ^ 2)) x`. -/
theorem hasDerivAt_ortProfile {x : ℝ} (hx : x ∈ Set.Ioo (-ortDiskRadius) ortDiskRadius) :
    HasDerivAt ortProfile (x * ortSlopeSeries (x ^ 2)) x := by
  have hd : HasDerivAt (ortHeightRadial ∘ fun t : ℝ ↦ t ^ 2)
      ((ortSlopeSeries (x ^ 2) / 2) * (↑2 * x ^ (2 - 1))) x :=
    HasDerivAt.comp x (hasDerivAt_ortHeightRadial (x ^ 2) (sq_mem_Ioo_ortRadius hx))
      (hasDerivAt_pow 2 x)
  change HasDerivAt (ortHeightRadial ∘ fun t : ℝ ↦ t ^ 2) _ x; convert hd using 1; push_cast; ring
/-- First derivative `deriv ortProfile x = x * ortSlopeSeries (x ^ 2)`. -/
theorem deriv_ortProfile {x : ℝ} (hx : x ∈ Set.Ioo (-ortDiskRadius) ortDiskRadius) :
    deriv ortProfile x = x * ortSlopeSeries (x ^ 2) := (hasDerivAt_ortProfile hx).deriv
/-- Horizontal tangency `deriv ortProfile 0 = 0` at the rotation axis. -/
@[simp, grind =]
theorem deriv_ortProfile_zero : deriv ortProfile 0 = 0 := by
  rw [deriv_ortProfile ⟨neg_lt_zero.mpr ortDiskRadius_pos, ortDiskRadius_pos⟩, zero_mul]
/-- Second derivative formula for `ortProfile` on `(-ortDiskRadius, ortDiskRadius)`. -/
theorem deriv_deriv_ortProfile {x : ℝ} (hx : x ∈ Set.Ioo (-ortDiskRadius) ortDiskRadius) :
    deriv (deriv ortProfile) x =
      ortSlopeSeries (x ^ 2) + 2 * x ^ 2 * deriv ortSlopeSeries (x ^ 2) := by
  have hev : deriv ortProfile =ᶠ[𝓝 x] fun t ↦ t * ortSlopeSeries (t ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using deriv_ortProfile ht
  have hs_diff : DifferentiableAt ℝ ortSlopeSeries (x ^ 2) :=
    (contDiffOn_ortSlopeSeries.contDiffAt
      (isOpen_Ioo.mem_nhds (sq_mem_Ioo_ortRadius hx))).differentiableAt (by simp)
  have hcomp : HasDerivAt (ortSlopeSeries ∘ fun s : ℝ ↦ s ^ 2)
      (deriv ortSlopeSeries (x ^ 2) * (↑2 * x ^ (2 - 1))) x :=
    HasDerivAt.comp x hs_diff.hasDerivAt (hasDerivAt_pow 2 x)
  have hmul : HasDerivAt (fun t : ℝ ↦ t * ortSlopeSeries (t ^ 2))
      (1 * ortSlopeSeries (x ^ 2) + x * (deriv ortSlopeSeries (x ^ 2) * (↑2 * x ^ (2 - 1)))) x :=
    (hasDerivAt_id x).mul hcomp
  rw [hev.deriv_eq, hmul.deriv]; push_cast; ring
/-- Second derivative at the origin `deriv (deriv ortProfile) 0 = (1 + √3) / 2`. -/
theorem deriv_deriv_ortProfile_zero : deriv (deriv ortProfile) 0 = (1 + Real.sqrt 3) / 2 := by
  rw [deriv_deriv_ortProfile ⟨neg_lt_zero.mpr ortDiskRadius_pos, ortDiskRadius_pos⟩]; simp
/-- Non-vanishing of `deriv (deriv ortProfile) 0`. -/
theorem deriv_deriv_ortProfile_zero_ne_zero : deriv (deriv ortProfile) 0 ≠ 0 := by
  rw [deriv_deriv_ortProfile_zero]; positivity
/-- **Exact 1D Briot–Bouquet ODE**: on `(-ortDiskRadius, ortDiskRadius)`, `ortProfile` satisfies
`(2 * u'(x) - x) * u''(x) = (x + u'(x)) * (1 + u'(x) ^ 2)`. -/
theorem ortProfile_briotBouquet_ode :
    ∀ x ∈ Set.Ioo (-ortDiskRadius) ortDiskRadius,
      (2 * deriv ortProfile x - x) * deriv (deriv ortProfile) x =
        (x + deriv ortProfile x) * (1 + deriv ortProfile x ^ 2) := by
  intro x hx; rw [deriv_ortProfile hx, deriv_deriv_ortProfile hx]
  linear_combination x * ortSlopeSeries_radial_ode (x ^ 2) (sq_mem_Ioo_ortRadius hx)
/-- Open parameter disk `B(0, ortDiskRadius) ⊆ ℝ²` centered at the rotation axis. -/
def ortDisk : TopologicalSpace.Opens E2 := ⟨Metric.ball 0 ortDiskRadius, Metric.isOpen_ball⟩
/-- Unfolding identity for `ortDisk`. -/
theorem ortDisk_def : ortDisk = ⟨Metric.ball 0 ortDiskRadius, Metric.isOpen_ball⟩ := by rfl
/-- Membership in `ortDisk` is `‖q‖ < ortDiskRadius`. -/
@[simp, grind =]
theorem mem_ortDisk_iff (q : E2) : q ∈ ortDisk ↔ ‖q‖ < ortDiskRadius := by
  change q ∈ Metric.ball (0 : E2) ortDiskRadius ↔ ‖q‖ < ortDiskRadius; simp
/-- The origin `0` belongs to `ortDisk`. -/
theorem zero_mem_ortDisk : (0 : E2) ∈ ortDisk := by simp [ortDiskRadius_pos]
private abbrev ortAxisHeight (q : E2) : ℝ := ortHeightRadial (q 0 ^ 2 + q 1 ^ 2)
/-- Global real-analytic rotational graph surface across the `z`-axis. -/
def ortAxisSurface : E2 → E3 := graphSurface (fun q ↦ ortHeightRadial (q 0 ^ 2 + q 1 ^ 2))
/-- Function-level unfolding identity for `ortAxisSurface`. -/
theorem ortAxisSurface_def :
    ortAxisSurface = graphSurface (fun q ↦ ortHeightRadial (q 0 ^ 2 + q 1 ^ 2)) := by rfl
/-- Pointwise evaluation of `ortAxisSurface`. -/
theorem ortAxisSurface_apply (q : E2) :
    ortAxisSurface q = toLp 2 ![q 0, q 1, ortHeightRadial (q 0 ^ 2 + q 1 ^ 2)] := by
  rw [ortAxisSurface_def, graphSurface_apply]
private theorem norm_sq_eq_sum_coords_two (q : E2) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
private theorem sum_sq_mem_Ioo_ortRadius {q : E2} (hq : q ∈ ortDisk) :
    q 0 ^ 2 + q 1 ^ 2 ∈ Set.Ioo (-ortRadius) ortRadius := by
  rw [← norm_sq_eq_sum_coords_two]
  refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr ortRadius_pos) (sq_nonneg ‖q‖), ?_⟩
  have hlt := pow_lt_pow_left₀ ((mem_ortDisk_iff q).mp hq) (norm_nonneg q) two_ne_zero
  linarith [sq_ortDiskRadius, ortRadius_pos]
private theorem contDiffOn_ortAxisHeight : ContDiffOn ℝ ∞ ortAxisHeight ortDisk :=
  contDiffOn_ortHeightRadial.comp
    (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).contDiffOn
    fun _ hq ↦ sum_sq_mem_Ioo_ortRadius hq
/-- Smoothness (`C^∞`) of `ortAxisSurface` on `ortDisk`. -/
theorem contDiffOn_ortAxisSurface : ContDiffOn ℝ ∞ ortAxisSurface ortDisk :=
  contDiffOn_graphSurface contDiffOn_ortAxisHeight
/-- Regularity (`normalCross ≠ 0`) of `ortAxisSurface` at every point of `ortDisk`. -/
theorem normalCross_ortAxisSurface_ne_zero :
    ∀ q ∈ ortDisk, normalCross ortAxisSurface q ≠ 0 :=
  normalCross_graphSurface_ne_zero_on contDiffOn_ortAxisHeight
/-- Planar rotation by `θ` preserves membership in `ortDisk`. -/
theorem rotParam_mem_ortDisk (θ : ℝ) {q : E2} (hq : q ∈ ortDisk) :
    (toLp 2 ![Real.cos θ * q 0 - Real.sin θ * q 1,
      Real.sin θ * q 0 + Real.cos θ * q 1] : E2) ∈ ortDisk := by
  rw [mem_ortDisk_iff] at hq ⊢
  set q' : E2 := toLp 2 ![Real.cos θ * q 0 - Real.sin θ * q 1, Real.sin θ * q 0 + Real.cos θ * q 1]
  have hnorm_sq : ‖q'‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_sq_eq_sum_coords_two, norm_sq_eq_sum_coords_two]; dsimp [q']
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq]
/-- **Rotational equivariance**: `rotationZ θ (ortAxisSurface q)` rotates `q` in `ℝ²`. -/
theorem rotationZ_ortAxisSurface (θ : ℝ) (q : E2) :
    rotationZ θ (ortAxisSurface q) =
      ortAxisSurface (toLp 2 ![Real.cos θ * q 0 - Real.sin θ * q 1,
        Real.sin θ * q 0 + Real.cos θ * q 1]) := by
  have hrad : (Real.cos θ * q 0 - Real.sin θ * q 1) ^ 2 +
      (Real.sin θ * q 0 + Real.cos θ * q 1) ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  ext k; fin_cases k <;>
    simp [ortAxisSurface_apply, rotationZ_apply_zero, rotationZ_apply_one, rotationZ_apply_two,
      hrad]
private theorem hasFDerivAt_sum_sq_two (q : E2) :
    HasFDerivAt (fun z : E2 ↦ z 0 ^ 2 + z 1 ^ 2)
      ((2 * q 0) • proj2 0 + (2 * q 1) • proj2 1) q := by
  have h0 : HasFDerivAt (fun z : E2 ↦ (proj2 0 z) ^ 2) ((2 * q 0) • proj2 0) q := by
    simpa [proj2] using (proj2 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun z : E2 ↦ (proj2 1 z) ^ 2) ((2 * q 1) • proj2 1) q := by
    simpa [proj2] using (proj2 1).hasFDerivAt.pow 2
  exact h0.add h1
private theorem partialDerivs_ortAxisHeight {q : E2} (hq : q ∈ ortDisk) :
    let r := q 0 ^ 2 + q 1 ^ 2
    partialDeriv 0 ortAxisHeight q = q 0 * ortSlopeSeries r ∧
      partialDeriv 1 ortAxisHeight q = q 1 * ortSlopeSeries r ∧
      partialDeriv 0 (partialDeriv 0 ortAxisHeight) q =
        ortSlopeSeries r + 2 * q 0 ^ 2 * deriv ortSlopeSeries r ∧
      partialDeriv 1 (partialDeriv 1 ortAxisHeight) q =
        ortSlopeSeries r + 2 * q 1 ^ 2 * deriv ortSlopeSeries r ∧
      partialDeriv 0 (partialDeriv 1 ortAxisHeight) q =
        2 * q 0 * q 1 * deriv ortSlopeSeries r := by
  have hfirst : ∀ z ∈ ortDisk, ∀ j : Fin 2,
      partialDeriv j ortAxisHeight z = z j * ortSlopeSeries (z 0 ^ 2 + z 1 ^ 2) := fun z hz j ↦ by
    have hd := HasDerivAt.comp_hasFDerivAt z
      (hasDerivAt_ortHeightRadial _ (sum_sq_mem_Ioo_ortRadius hz)) (hasFDerivAt_sum_sq_two z)
    change partialDeriv j (ortHeightRadial ∘ fun w : E2 ↦ w 0 ^ 2 + w 1 ^ 2) z = _
    rw [partialDeriv_apply, hd.fderiv]; fin_cases j <;> simp [proj2] <;> ring
  have hr : q 0 ^ 2 + q 1 ^ 2 ∈ Set.Ioo (-ortRadius) ortRadius := sum_sq_mem_Ioo_ortRadius hq
  have hs_diff : DifferentiableAt ℝ ortSlopeSeries (q 0 ^ 2 + q 1 ^ 2) :=
    (contDiffOn_ortSlopeSeries.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
  have hs_comp : HasFDerivAt (ortSlopeSeries ∘ fun z : E2 ↦ z 0 ^ 2 + z 1 ^ 2)
      (deriv ortSlopeSeries (q 0 ^ 2 + q 1 ^ 2) •
        ((2 * q 0) • proj2 0 + (2 * q 1) • proj2 1)) q :=
    HasDerivAt.comp_hasFDerivAt q hs_diff.hasDerivAt (hasFDerivAt_sum_sq_two q)
  have hsecond : ∀ i j : Fin 2, partialDeriv i (partialDeriv j ortAxisHeight) q =
      (if i = j then ortSlopeSeries (q 0 ^ 2 + q 1 ^ 2) else 0) +
        2 * q i * q j * deriv ortSlopeSeries (q 0 ^ 2 + q 1 ^ 2) := fun i j ↦ by
    have hev : partialDeriv j ortAxisHeight =ᶠ[𝓝 q]
        ⇑(proj2 j) * (ortSlopeSeries ∘ fun z : E2 ↦ z 0 ^ 2 + z 1 ^ 2) := by
      filter_upwards [ortDisk.isOpen.mem_nhds hq] with z hz using hfirst z hz j
    have hmul := (proj2 j).hasFDerivAt.mul hs_comp
    rw [partialDeriv_congr_nhds i hev, partialDeriv_apply, hmul.fderiv]
    fin_cases i <;> fin_cases j <;> simp [proj2] <;> ring
  refine ⟨hfirst q hq 0, hfirst q hq 1, ?_, ?_, by simpa using hsecond 0 1⟩
  · rw [hsecond 0 0]; simp only [↓reduceIte]; ring
  · rw [hsecond 1 1]; simp only [↓reduceIte]; ring
/-- `ortAxisSurface` meets the rotation axis at the origin `ortAxisSurface 0 = 0`. -/
@[simp, grind =]
theorem ortAxisSurface_zero : ortAxisSurface 0 = 0 := by
  ext k; fin_cases k <;> simp [ortAxisSurface_apply]
/-- At `0 ∈ ortDisk`, `unitNormal ortAxisSurface 0 = euclid3UnitZ` (horizontal tangent plane). -/
theorem unitNormal_ortAxisSurface_zero : unitNormal ortAxisSurface 0 = euclid3UnitZ := by
  have hd : DifferentiableAt ℝ ortAxisHeight 0 :=
    (contDiffOn_ortAxisHeight.contDiffAt
      (ortDisk.isOpen.mem_nhds zero_mem_ortDisk)).differentiableAt (by simp)
  rcases partialDerivs_ortAxisHeight zero_mem_ortDisk with ⟨h0, h1, -, -, -⟩
  simp only [PiLp.zero_apply, zero_mul] at h0 h1
  rw [ortAxisSurface_def, unitNormal_graphSurface hd, h0, h1]
  ext k; fin_cases k <;> simp [euclid3UnitZ_apply]
/-- Positive Gaussian curvature `((1 + √3) / 2) ^ 2` of `ortAxisSurface` at `0 ∈ ortDisk`. -/
theorem gaussCurvature_ortAxisSurface_zero :
    gaussCurvature ortAxisSurface 0 = ((1 + Real.sqrt 3) / 2) ^ 2 := by
  rcases partialDerivs_ortAxisHeight zero_mem_ortDisk with ⟨h0, h1, h00, h11, h01⟩
  simp only [PiLp.zero_apply, sq, mul_zero, zero_add, zero_mul, ortSlopeSeries_zero]
    at h0 h1 h00 h11 h01
  rw [ortAxisSurface_def, gaussCurvature_graphSurface contDiffOn_ortAxisHeight zero_mem_ortDisk,
    h0, h1, h00, h11, h01]; ring
/-- Strict positivity of `gaussCurvature ortAxisSurface 0`. -/
theorem gaussCurvature_ortAxisSurface_zero_pos : 0 < gaussCurvature ortAxisSurface 0 := by
  rw [gaussCurvature_ortAxisSurface_zero]; positivity
/-- Scalar mean curvature `(1 + √3) / 2` of `ortAxisSurface` at `0 ∈ ortDisk`. -/
theorem meanCurvature_ortAxisSurface_zero :
    meanCurvature ortAxisSurface 0 = (1 + Real.sqrt 3) / 2 := by
  rcases partialDerivs_ortAxisHeight zero_mem_ortDisk with ⟨h0, h1, h00, h11, h01⟩
  simp only [PiLp.zero_apply, sq, mul_zero, zero_add, zero_mul, ortSlopeSeries_zero]
    at h0 h1 h00 h11 h01
  rw [ortAxisSurface_def, meanCurvature_graphSurface contDiffOn_ortAxisHeight zero_mem_ortDisk,
    h0, h1, h00, h11, h01]; norm_num
/-- **Constant canonical snm sectional curvature `K = 1 / 2` across the rotation axis**: at every
point `p : ortDisk` (both on and off the `z`-axis), `ortAxisSurface` has intrinsic canonical snm
sectional curvature `1 / 2` with respect to `euclid3UnitZ`. -/
theorem surfaceCanonicalSnmSecCurvature_ortAxisSurface_euclid3UnitZ (p : ortDisk) :
    surfaceCanonicalSnmSecCurvature ortDisk ortAxisSurface contDiffOn_ortAxisSurface
        normalCross_ortAxisSurface_ne_zero euclid3UnitZ p = 1 / 2 := by
  set q : E2 := p.1; have hq : q ∈ ortDisk := p.2; set r : ℝ := q 0 ^ 2 + q 1 ^ 2
  have hr : r ∈ Set.Ioo (-ortRadius) ortRadius := sum_sq_mem_Ioo_ortRadius hq
  have hr_nonneg : 0 ≤ r := by positivity
  set s : ℝ := ortSlopeSeries r; set s' : ℝ := deriv ortSlopeSeries r
  have hODE : 2 * r * (2 * s - 1) * s' + (2 * s ^ 2 - 2 * s - 1) = r * s ^ 2 * (1 + s) :=
    ortSlopeSeries_radial_ode r hr
  rcases partialDerivs_ortAxisHeight hq with ⟨h0, h1, h00, h11, h01⟩
  have hd : DifferentiableAt ℝ ortAxisHeight q :=
    (contDiffOn_ortAxisHeight.contDiffAt (ortDisk.isOpen.mem_nhds hq)).differentiableAt (by simp)
  rw [surfaceCanonicalSnmSecCurvature_eq_of_unit_normal ortDisk ortAxisSurface
      contDiffOn_ortAxisSurface normalCross_ortAxisSurface_ne_zero norm_euclid3UnitZ p]
  set W2 : ℝ := 1 + r * s ^ 2
  have hW2_raw : 1 + partialDeriv 0 ortAxisHeight q ^ 2 + partialDeriv 1 ortAxisHeight q ^ 2 =
      W2 := by rw [h0, h1]; dsimp [W2, r, s]; ring
  have hW2_pos : 0 < W2 := by positivity
  have hsqrt_ne : Real.sqrt W2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW2_pos)
  have hNz : ⟪euclid3UnitZ, unitNormal ortAxisSurface q⟫_ℝ = (Real.sqrt W2)⁻¹ := by
    rw [ortAxisSurface_def, inner_euclid3UnitZ_left, unitNormal_graphSurface hd, hW2_raw]; simp
  have hNz_symm : ⟪unitNormal ortAxisSurface q, euclid3UnitZ⟫_ℝ = (Real.sqrt W2)⁻¹ :=
    real_inner_comm euclid3UnitZ _ ▸ hNz
  have hG : gaussCurvature ortAxisSurface q = (s ^ 2 + 2 * r * s * s') / W2 ^ 2 := by
    rw [ortAxisSurface_def, gaussCurvature_graphSurface contDiffOn_ortAxisHeight hq, hW2_raw,
      h00, h11, h01]; congr 1; dsimp [r, s, s']; ring
  have hH : (Real.sqrt W2)⁻¹ * meanCurvature ortAxisSurface q =
      (2 * s + 2 * r * s' + r * s ^ 3) / (2 * W2 ^ 2) := by
    rw [ortAxisSurface_def, meanCurvature_graphSurface contDiffOn_ortAxisHeight hq, hW2_raw,
      h0, h1, h00, h11, h01]
    have hB : (1 + (q 1 * s) ^ 2) * (s + 2 * q 0 ^ 2 * s') -
        2 * (q 0 * s) * (q 1 * s) * (2 * q 0 * q 1 * s') +
        (1 + (q 0 * s) ^ 2) * (s + 2 * q 1 ^ 2 * s') = 2 * s + 2 * r * s' + r * s ^ 3 := by
      dsimp [r]; ring
    change (Real.sqrt W2)⁻¹ * (((1 + (q 1 * s) ^ 2) * (s + 2 * q 0 ^ 2 * s') -
        2 * (q 0 * s) * (q 1 * s) * (2 * q 0 * q 1 * s') +
        (1 + (q 0 * s) ^ 2) * (s + 2 * q 1 ^ 2 * s')) / (2 * W2 * Real.sqrt W2)) = _
    rw [hB]; field_simp [hsqrt_ne, hW2_pos.ne']; rw [Real.sq_sqrt hW2_pos.le]; ring
  change (1 - ⟪unitNormal ortAxisSurface q, euclid3UnitZ⟫_ℝ ^ 2) / 2 +
      gaussCurvature ortAxisSurface q -
      ⟪euclid3UnitZ, unitNormal ortAxisSurface q⟫_ℝ * meanCurvature ortAxisSurface q = 1 / 2
  rw [hNz_symm, hNz, hG, hH, inv_pow, Real.sq_sqrt hW2_pos.le]
  have hnum : (W2 - 1) * W2 + 2 * (s ^ 2 + 2 * r * s * s') - (2 * s + 2 * r * s' + r * s ^ 3) =
      W2 ^ 2 := by dsimp [W2]; linear_combination hODE
  field_simp [hW2_pos.ne']; linarith
/-- **Existence of a smooth non-planar rotational surface intersecting the rotation axis
orthogonally with constant sectional curvature `K = 1 / 2`**: `ortAxisSurface` on `ortDisk` is a
smooth regular surface invariant under `rotationZ θ`, passing through `0` on the `z`-axis with
horizontal tangent plane (`unitNormal = euclid3UnitZ`), positive Gaussian curvature, and constant
canonical snm sectional curvature `1 / 2` everywhere on `ortDisk`. -/
theorem exists_rotationalSurface_constCurvature_half_orthogonal_axis :
    ∃ (U : TopologicalSpace.Opens E2) (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U)
      (hreg : ∀ q ∈ U, normalCross σ q ≠ 0),
      (∀ θ : ℝ, ∀ q ∈ U, ∃ q' ∈ U, rotationZ θ (σ q) = σ q') ∧
      (0 : E2) ∈ U ∧ σ 0 = 0 ∧ unitNormal σ 0 = euclid3UnitZ ∧ 0 < gaussCurvature σ 0 ∧
      ∀ p : U, surfaceCanonicalSnmSecCurvature U σ hσ hreg euclid3UnitZ p = 1 / 2 :=
  ⟨ortDisk, ortAxisSurface, contDiffOn_ortAxisSurface, normalCross_ortAxisSurface_ne_zero,
    fun θ q hq ↦ ⟨_, rotParam_mem_ortDisk θ hq, rotationZ_ortAxisSurface θ q⟩,
    zero_mem_ortDisk, ortAxisSurface_zero, unitNormal_ortAxisSurface_zero,
    gaussCurvature_ortAxisSurface_zero_pos,
    surfaceCanonicalSnmSecCurvature_ortAxisSurface_euclid3UnitZ⟩

/-! ### Step 4: Erratum 6 — Eq. `(kk)` and the quadratic ODE yield `K > 1 / 2` off the axis -/

/-- Radial slope `errRadialSlope r = (8 + (4 - r) √(12 - r)) / ((r - 4)² - 4 r)` of the explicit
smooth solution to the first-integral and quadratic ODEs. -/
def errRadialSlope (r : ℝ) : ℝ :=
  (8 + (4 - r) * Real.sqrt (12 - r)) / ((r - 4) ^ 2 - 4 * r)

/-- Unfolding identity for `errRadialSlope`. -/
theorem errRadialSlope_def :
    errRadialSlope = fun r ↦ (8 + (4 - r) * Real.sqrt (12 - r)) / ((r - 4) ^ 2 - 4 * r) := by
  rfl

/-- Pointwise evaluation of `errRadialSlope`. -/
@[simp, grind =] theorem errRadialSlope_apply (r : ℝ) :
    errRadialSlope r = (8 + (4 - r) * Real.sqrt (12 - r)) / ((r - 4) ^ 2 - 4 * r) := by rfl

/-- Graph slope `errSlope x = x * errRadialSlope (x²)` solving the paper's quadratic ODE. -/
def errSlope (x : ℝ) : ℝ := x * errRadialSlope (x ^ 2)

/-- Unfolding identity for `errSlope`. -/
theorem errSlope_def : errSlope = fun x ↦ x * errRadialSlope (x ^ 2) := by rfl

/-- Pointwise evaluation of `errSlope`. -/
@[simp, grind =] theorem errSlope_apply (x : ℝ) : errSlope x = x * errRadialSlope (x ^ 2) := by
  rfl

/-- Radial height antiderivative `(1 / 2) * ∫₀ʳ errRadialSlope t dt`. -/
def errRadialHeight (r : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..r, errRadialSlope t

/-- Unfolding identity for `errRadialHeight`. -/
theorem errRadialHeight_def :
    errRadialHeight = fun r ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..r, errRadialSlope t := by rfl

/-- Pointwise evaluation of `errRadialHeight`. -/
@[simp, grind =] theorem errRadialHeight_apply (r : ℝ) :
    errRadialHeight r = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..r, errRadialSlope t := by rfl

/-- Graph profile `errHeight x = errRadialHeight (x²)` solving the paper's ODEs on `(-1, 1)`. -/
def errHeight (x : ℝ) : ℝ := errRadialHeight (x ^ 2)

/-- Unfolding identity for `errHeight`. -/
theorem errHeight_def : errHeight = fun x ↦ errRadialHeight (x ^ 2) := by rfl

/-- Pointwise evaluation of `errHeight`. -/
@[simp, grind =] theorem errHeight_apply (x : ℝ) : errHeight x = errRadialHeight (x ^ 2) := by rfl

private theorem five_le_errDenom {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    5 ≤ (r - 4) ^ 2 - 4 * r := by nlinarith [hr.1, hr.2]

/-- Strict positivity of `errRadialSlope r` on `(-1, 1)`. -/
theorem errRadialSlope_pos {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) : 0 < errRadialSlope r := by
  rw [errRadialSlope_apply]
  have h4 : 0 < 4 - r := by linarith [hr.2]
  have hden : 5 ≤ (r - 4) ^ 2 - 4 * r := five_le_errDenom hr
  positivity

/-- Origin value `errRadialSlope 0 = (1 + √3) / 2`. -/
@[grind =] theorem errRadialSlope_zero : errRadialSlope 0 = (1 + Real.sqrt 3) / 2 := by
  rw [errRadialSlope_apply, show (12 - 0 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Smoothness (`C^∞`) of `errRadialSlope` on `(-1, 1)`. -/
theorem contDiffOn_errRadialSlope : ContDiffOn ℝ ∞ errRadialSlope (Set.Ioo (-1) 1) := by
  intro r hr
  have h12 : 12 - r ≠ 0 := by linarith [hr.2]
  have hden : (r - 4) ^ 2 - 4 * r ≠ 0 := by linarith [five_le_errDenom hr]
  have hnum : ContDiffAt ℝ ∞ (fun t ↦ 8 + (4 - t) * Real.sqrt (12 - t)) r :=
    contDiffAt_const.add ((contDiffAt_const.sub contDiffAt_id).mul
      ((Real.contDiffAt_sqrt h12).comp r (contDiffAt_const.sub contDiffAt_id)))
  have hden_cd : ContDiffAt ℝ ∞ (fun t ↦ (t - 4) ^ 2 - 4 * t) r :=
    ((contDiffAt_id.sub contDiffAt_const).pow 2).sub (contDiffAt_const.mul contDiffAt_id)
  exact (hnum.div hden_cd hden).contDiffWithinAt

private theorem contDiffOn_of_hasDerivAt_err {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → ℝ}
    (hf' : ContDiffOn ℝ ∞ f' s) (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) :
    ContDiffOn ℝ ∞ f s := by
  intro t ht
  refine (contDiffAt_infty.mpr fun n ↦ ?_).contDiffWithinAt
  have hclm : ContDiffAt ℝ n (fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' u)) t := by
    have h1 : (fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' u)) = fun u ↦ f' u • (1 : ℝ →L[ℝ] ℝ) := by
      funext u; ext; simp [mul_comm]
    rw [h1]; exact ((hf'.contDiffAt (hs.mem_nhds ht)).of_le (by simp)).smul contDiffAt_const
  have hsucc : ContDiffAt ℝ (n + 1 : ℕ) f t :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' u),
        ⟨s, hs.mem_nhds ht, fun u hu ↦ (hd u hu).hasFDerivAt⟩, hclm⟩
  exact hsucc.of_le (by simp)

/-- Derivative `HasDerivAt errRadialHeight (errRadialSlope r / 2) r` on `(-1, 1)`. -/
theorem hasDerivAt_errRadialHeight {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt errRadialHeight (errRadialSlope r / 2) r := by
  have hsub : uIcc (0 : ℝ) r ⊆ Set.Ioo (-1) 1 :=
    ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hr
  have hcont : ContinuousOn errRadialSlope (Set.Ioo (-1) 1) :=
    contDiffOn_errRadialSlope.continuousOn
  have hint : IntervalIntegrable errRadialSlope MeasureTheory.volume 0 r :=
    (hcont.mono hsub).intervalIntegrable
  have hca : ContinuousAt errRadialSlope r :=
    (contDiffOn_errRadialSlope.contDiffAt (isOpen_Ioo.mem_nhds hr)).continuousAt
  have hmeas : StronglyMeasurableAtFilter errRadialSlope (𝓝 r) MeasureTheory.volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo r hr
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hca).hasDerivAt
  rw [errRadialHeight_def]
  exact (hd.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Smoothness (`C^∞`) of `errRadialHeight` on `(-1, 1)`. -/
theorem contDiffOn_errRadialHeight : ContDiffOn ℝ ∞ errRadialHeight (Set.Ioo (-1) 1) :=
  contDiffOn_of_hasDerivAt_err isOpen_Ioo (contDiffOn_errRadialSlope.div_const 2)
    fun _ hr ↦ hasDerivAt_errRadialHeight hr

/-- Value `errHeight 0 = 0` at the rotation axis. -/
@[grind =] theorem errHeight_zero : errHeight 0 = 0 := by simp [errHeight_apply]

/-- Value `errRadialHeight 0 = 0`. -/
@[grind =] theorem errRadialHeight_zero : errRadialHeight 0 = 0 := by
  simp [errRadialHeight_apply]

private theorem sq_mem_Ioo_neg_one_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    x ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨by nlinarith [sq_nonneg x], ?_⟩
  nlinarith [hx.1, hx.2]

/-- Smoothness (`C^∞`) of `errHeight` on `(-1, 1)`. -/
theorem contDiffOn_errHeight : ContDiffOn ℝ ∞ errHeight (Set.Ioo (-1) 1) :=
  contDiffOn_errRadialHeight.comp (contDiff_id.pow 2).contDiffOn
    fun _ hx ↦ sq_mem_Ioo_neg_one_one hx

/-- Derivative `HasDerivAt errHeight (errSlope x) x` on `(-1, 1)`. -/
theorem hasDerivAt_errHeight {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt errHeight (errSlope x) x := by
  have hd : HasDerivAt (errRadialHeight ∘ fun t : ℝ ↦ t ^ 2)
      ((errRadialSlope (x ^ 2) / 2) * (↑2 * x ^ (2 - 1))) x :=
    HasDerivAt.comp x (hasDerivAt_errRadialHeight (sq_mem_Ioo_neg_one_one hx)) (hasDerivAt_pow 2 x)
  change HasDerivAt (errRadialHeight ∘ fun t : ℝ ↦ t ^ 2) _ x
  refine hd.congr_deriv ?_
  rw [errSlope_apply]; push_cast; ring

/-- First derivative `deriv errHeight x = errSlope x` on `(-1, 1)`. -/
theorem deriv_errHeight {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : deriv errHeight x = errSlope x :=
  (hasDerivAt_errHeight hx).deriv

/-- Horizontal tangency `deriv errHeight 0 = 0` at the rotation axis. -/
@[simp, grind =] theorem deriv_errHeight_zero : deriv errHeight 0 = 0 := by
  rw [deriv_errHeight ⟨by norm_num, by norm_num⟩, errSlope_apply, zero_mul]

/-- Exact radial form of the paper's first integral on `[0, 1)`:
`2 * (r * errRadialSlope r + 2) = (4 - r) * √(1 + r * errRadialSlope r ^ 2)`. -/
theorem errRadialSlope_first_int_rel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 * (r * errRadialSlope r + 2) =
      (4 - r) * Real.sqrt (1 + r * errRadialSlope r ^ 2) := by
  have hrmem : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hq : 0 < errRadialSlope r := errRadialSlope_pos hrmem
  have hL : 0 ≤ 2 * (r * errRadialSlope r + 2) := by nlinarith
  have hR : 0 ≤ (4 - r) * Real.sqrt (1 + r * errRadialSlope r ^ 2) := by
    have h4 : 0 ≤ 4 - r := by linarith
    positivity
  refine (sq_eq_sq₀ hL hR).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  set D : ℝ := (r - 4) ^ 2 - 4 * r
  have hD_pos : 5 ≤ D := five_le_errDenom hrmem
  have hD_ne : D ≠ 0 := by linarith
  have hq_def : errRadialSlope r = (8 + (4 - r) * Real.sqrt (12 - r)) / D := rfl
  rw [hq_def]
  field_simp [hD_ne]
  have hsq : Real.sqrt (12 - r) ^ 2 = 12 - r := Real.sq_sqrt (by linarith)
  ring_nf
  rw [hsq]
  dsimp [D]; ring

/-- `errSlope` solves the paper's quadratic ODE `(4 x² - (x² - 4)²) z'² + 16 x z' + 16 - (x² - 4)²
= 0` for every `x ∈ (-1, 1)`. -/
theorem errSlope_solves_paper_quad {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (4 * x ^ 2 - (x ^ 2 - 4) ^ 2) * errSlope x ^ 2 + 16 * x * errSlope x +
      16 - (x ^ 2 - 4) ^ 2 = 0 := by
  have hx2 := sq_mem_Ioo_neg_one_one hx
  have hrel := errRadialSlope_first_int_rel (sq_nonneg x) hx2.2
  have hsq : (2 * (x ^ 2 * errRadialSlope (x ^ 2) + 2)) ^ 2 =
      ((4 - x ^ 2) * Real.sqrt (1 + x ^ 2 * errRadialSlope (x ^ 2) ^ 2)) ^ 2 := by
    rw [hrel]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by have := sq_nonneg x; positivity)] at hsq
  rw [errSlope_apply]; linarith

/-- `errHeight` solves the quadratic ODE
`(4 x² - (x² - 4)²) z'² + 16 x z' + 16 - (x² - 4)² = 0` for every `x ∈ (-1, 1)`. -/
theorem errHeight_solves_paper_quad {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (4 * x ^ 2 - (x ^ 2 - 4) ^ 2) * deriv errHeight x ^ 2 + 16 * x * deriv errHeight x +
      16 - (x ^ 2 - 4) ^ 2 = 0 := by
  rw [deriv_errHeight hx]; exact errSlope_solves_paper_quad hx

/-- `errSlope` solves the first-integral equation
`(2 z' - x) z' / √(1 + z'²) = 2 (√(1 + z'²) - 1) + x² / 2` for every `x ∈ (-1, 1)`. -/
theorem errSlope_solves_paper_first_int {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (2 * errSlope x - x) * errSlope x / Real.sqrt (1 + errSlope x ^ 2) =
      2 * (Real.sqrt (1 + errSlope x ^ 2) - 1) + x ^ 2 / 2 := by
  have hx2 := sq_mem_Ioo_neg_one_one hx
  have hrel := errRadialSlope_first_int_rel (sq_nonneg x) hx2.2
  have hsq : errSlope x ^ 2 = x ^ 2 * errRadialSlope (x ^ 2) ^ 2 := by rw [errSlope_apply]; ring
  set W : ℝ := Real.sqrt (1 + errSlope x ^ 2)
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hW_sq : W ^ 2 = 1 + errSlope x ^ 2 := Real.sq_sqrt (by positivity)
  have hrel' : 2 * (x ^ 2 * errRadialSlope (x ^ 2) + 2) = (4 - x ^ 2) * W := by
    simpa only [← hsq] using hrel
  field_simp [hW_pos.ne']
  rw [errSlope_apply] at hW_sq ⊢
  linear_combination -4 * hW_sq - hrel'

/-- `errHeight` solves the first-integral equation
`(2 z' - x) z' / √(1 + z'²) = 2 (√(1 + z'²) - 1) + x² / 2` on `(-1, 1)`. -/
theorem errHeight_solves_paper_first_int {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (2 * deriv errHeight x - x) * deriv errHeight x / Real.sqrt (1 + deriv errHeight x ^ 2) =
      2 * (Real.sqrt (1 + deriv errHeight x ^ 2) - 1) + x ^ 2 / 2 := by
  rw [deriv_errHeight hx]; exact errSlope_solves_paper_first_int hx

/-- Unit parameter disk `B(0, 1) ⊆ ℝ²` for the rotational counterexample `errAxisSurface`. -/
def errDisk : TopologicalSpace.Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Unfolding identity for `errDisk`. -/
theorem errDisk_def : errDisk = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by rfl

/-- Membership in `errDisk` is `‖q‖ < 1`. -/
@[simp, grind =] theorem mem_errDisk_iff (q : E2) : q ∈ errDisk ↔ ‖q‖ < 1 := by
  change q ∈ Metric.ball (0 : E2) 1 ↔ ‖q‖ < 1; simp

private abbrev errAxisHeight (q : E2) : ℝ := errRadialHeight (q 0 ^ 2 + q 1 ^ 2)

/-- Rotational graph surface generated by `errHeight` across the `z`-axis on `errDisk`. -/
def errAxisSurface : E2 → E3 := graphSurface (fun q ↦ errRadialHeight (q 0 ^ 2 + q 1 ^ 2))

/-- Unfolding identity for `errAxisSurface`. -/
theorem errAxisSurface_def :
    errAxisSurface = graphSurface (fun q ↦ errRadialHeight (q 0 ^ 2 + q 1 ^ 2)) := by rfl

/-- Pointwise evaluation of `errAxisSurface`. -/
theorem errAxisSurface_apply (q : E2) :
    errAxisSurface q = toLp 2 ![q 0, q 1, errRadialHeight (q 0 ^ 2 + q 1 ^ 2)] := by
  rw [errAxisSurface_def, graphSurface_apply]

private theorem sum_sq_mem_Ioo_neg_one_one {q : E2} (hq : q ∈ errDisk) :
    q 0 ^ 2 + q 1 ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [← norm_sq_eq_sum_coords_two]
  refine ⟨by nlinarith [sq_nonneg ‖q‖], ?_⟩
  have hlt := pow_lt_pow_left₀ ((mem_errDisk_iff q).mp hq) (norm_nonneg q) two_ne_zero
  simpa using hlt

private theorem contDiffOn_errAxisHeight : ContDiffOn ℝ ∞ errAxisHeight errDisk :=
  contDiffOn_errRadialHeight.comp
    (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).contDiffOn
    fun _ hq ↦ sum_sq_mem_Ioo_neg_one_one hq

/-- Smoothness (`C^∞`) of `errAxisSurface` on `errDisk`. -/
theorem contDiffOn_errAxisSurface : ContDiffOn ℝ ∞ errAxisSurface errDisk :=
  contDiffOn_graphSurface contDiffOn_errAxisHeight

/-- Regularity (`normalCross ≠ 0`) of `errAxisSurface` everywhere on `errDisk`. -/
theorem normalCross_errAxisSurface_ne_zero : ∀ q ∈ errDisk, normalCross errAxisSurface q ≠ 0 :=
  normalCross_graphSurface_ne_zero_on contDiffOn_errAxisHeight

/-- **Rotational equivariance** of `errAxisSurface` under `rotationZ θ`. -/
theorem rotationZ_errAxisSurface (θ : ℝ) (q : E2) :
    rotationZ θ (errAxisSurface q) =
      errAxisSurface (toLp 2 ![Real.cos θ * q 0 - Real.sin θ * q 1,
        Real.sin θ * q 0 + Real.cos θ * q 1]) := by
  have hrad : (Real.cos θ * q 0 - Real.sin θ * q 1) ^ 2 +
      (Real.sin θ * q 0 + Real.cos θ * q 1) ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  ext k; fin_cases k <;>
    simp [errAxisSurface_apply, rotationZ_apply_zero, rotationZ_apply_one, rotationZ_apply_two,
      hrad]

/-- `errAxisSurface` meets the rotation axis orthogonally at `0` (`unitNormal = euclid3UnitZ`). -/
theorem unitNormal_errAxisSurface_zero : unitNormal errAxisSurface 0 = euclid3UnitZ := by
  have h0_mem : (0 : E2) ∈ errDisk := by simp
  have hd : DifferentiableAt ℝ errAxisHeight 0 :=
    (contDiffOn_errAxisHeight.contDiffAt (errDisk.isOpen.mem_nhds h0_mem)).differentiableAt
      (by simp)
  have hpd (j : Fin 2) : partialDeriv j errAxisHeight 0 = 0 := by
    have h0r : ((0 : E2) 0 ^ 2 + (0 : E2) 1 ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have hhd := HasDerivAt.comp_hasFDerivAt (0 : E2) (hasDerivAt_errRadialHeight h0r)
      (hasFDerivAt_sum_sq_two 0)
    change partialDeriv j (errRadialHeight ∘ fun w : E2 ↦ w 0 ^ 2 + w 1 ^ 2) 0 = 0
    rw [partialDeriv_apply, hhd.fderiv]; simp
  rw [errAxisSurface_def, unitNormal_graphSurface hd, hpd 0, hpd 1]
  ext k; fin_cases k <;> simp [euclid3UnitZ_apply]

private theorem errRadialSlope_radial_ode {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let s := errRadialSlope r
    let s' := deriv errRadialSlope r
    let W2 := 1 + r * s ^ 2
    2 * r * (2 * s - 1) * s' + 2 * s ^ 2 - 2 * s - r * s ^ 3 = W2 * Real.sqrt W2 := by
  have hrmem : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  set s := errRadialSlope r
  set s' := deriv errRadialSlope r
  set W2 := 1 + r * s ^ 2
  set W := Real.sqrt W2
  have hW2_pos : 0 < W2 := by have := hr.1.le; positivity
  have hW_sq : W ^ 2 = W2 := Real.sq_sqrt hW2_pos.le
  have hs_diff : DifferentiableAt ℝ errRadialSlope r :=
    (contDiffOn_errRadialSlope.contDiffAt (isOpen_Ioo.mem_nhds hrmem)).differentiableAt (by simp)
  have hrad_deriv : HasDerivAt (fun t ↦ 1 + t * errRadialSlope t ^ 2)
      (s ^ 2 + 2 * r * s * s') r := by
    have hp := (hasDerivAt_id r).fun_mul (hs_diff.hasDerivAt.pow 2)
    have hadd := hp.const_add 1
    refine hadd.congr_deriv ?_; push_cast; simp [s, s']; ring
  have hL : HasDerivAt (fun t ↦ 2 * (t * errRadialSlope t + 2)) (2 * (s + r * s')) r := by
    have hd := (((hasDerivAt_id r).fun_mul hs_diff.hasDerivAt).add_const 2).const_mul 2
    refine hd.congr_deriv ?_; simp [s, s']
  have hR : HasDerivAt (fun t ↦ (4 - t) * Real.sqrt (1 + t * errRadialSlope t ^ 2))
      (-W + (4 - r) * ((s ^ 2 + 2 * r * s * s') / (2 * W))) r := by
    have h4 := (hasDerivAt_const r (4 : ℝ)).fun_sub (hasDerivAt_id r)
    have hsq := hrad_deriv.sqrt hW2_pos.ne'
    have hm := h4.fun_mul hsq
    refine hm.congr_deriv ?_; dsimp only [id_eq, W]; ring
  have hev : (fun t ↦ 2 * (t * errRadialSlope t + 2)) =ᶠ[𝓝 r]
      fun t ↦ (4 - t) * Real.sqrt (1 + t * errRadialSlope t ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact errRadialSlope_first_int_rel ht.1.le ht.2
  have hd_eq := hL.unique (hR.congr_of_eventuallyEq hev)
  have hW_pos : 0 < W := Real.sqrt_pos.mpr hW2_pos
  have hid : (4 - r) * W = 2 * (r * s + 2) := (errRadialSlope_first_int_rel hr.1.le hr.2).symm
  have hd_mul : 4 * W * (s + r * s') = -2 * W2 + (4 - r) * (s ^ 2 + 2 * r * s * s') := by
    have h1 := congrArg (· * (2 * W)) hd_eq
    field_simp [hW_pos.ne'] at h1
    rw [show (Real.sqrt W2) ^ 2 = W2 from hW_sq] at h1
    linarith
  have hd_mul2 := congrArg (· * W) hd_mul
  have hd_clean : 4 * W2 * (s + r * s') =
      -2 * W2 * W + 2 * (r * s + 2) * (s ^ 2 + 2 * r * s * s') := by
    calc 4 * W2 * (s + r * s') = 4 * W ^ 2 * (s + r * s') := by rw [hW_sq]
      _ = (4 * W * (s + r * s')) * W := by ring
      _ = (-2 * W2 + (4 - r) * (s ^ 2 + 2 * r * s * s')) * W := hd_mul2
      _ = -2 * W2 * W + ((4 - r) * W) * (s ^ 2 + 2 * r * s * s') := by ring
      _ = -2 * W2 * W + 2 * (r * s + 2) * (s ^ 2 + 2 * r * s * s') := by rw [hid]
  dsimp [W2] at hd_clean ⊢
  linarith

private theorem partialDerivs_errAxisHeight {q : E2} (hq : q ∈ errDisk) :
    let r := q 0 ^ 2 + q 1 ^ 2
    partialDeriv 0 errAxisHeight q = q 0 * errRadialSlope r ∧
      partialDeriv 1 errAxisHeight q = q 1 * errRadialSlope r ∧
      partialDeriv 0 (partialDeriv 0 errAxisHeight) q =
        errRadialSlope r + 2 * q 0 ^ 2 * deriv errRadialSlope r ∧
      partialDeriv 1 (partialDeriv 1 errAxisHeight) q =
        errRadialSlope r + 2 * q 1 ^ 2 * deriv errRadialSlope r ∧
      partialDeriv 0 (partialDeriv 1 errAxisHeight) q =
        2 * q 0 * q 1 * deriv errRadialSlope r := by
  have hfirst : ∀ z ∈ errDisk, ∀ j : Fin 2,
      partialDeriv j errAxisHeight z = z j * errRadialSlope (z 0 ^ 2 + z 1 ^ 2) := fun z hz j ↦ by
    have hd := HasDerivAt.comp_hasFDerivAt z
      (hasDerivAt_errRadialHeight (sum_sq_mem_Ioo_neg_one_one hz)) (hasFDerivAt_sum_sq_two z)
    change partialDeriv j (errRadialHeight ∘ fun w : E2 ↦ w 0 ^ 2 + w 1 ^ 2) z = _
    rw [partialDeriv_apply, hd.fderiv]; fin_cases j <;> simp [proj2] <;> ring
  have hr : q 0 ^ 2 + q 1 ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := sum_sq_mem_Ioo_neg_one_one hq
  have hs_diff : DifferentiableAt ℝ errRadialSlope (q 0 ^ 2 + q 1 ^ 2) :=
    (contDiffOn_errRadialSlope.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
  have hs_comp : HasFDerivAt (errRadialSlope ∘ fun z : E2 ↦ z 0 ^ 2 + z 1 ^ 2)
      (deriv errRadialSlope (q 0 ^ 2 + q 1 ^ 2) •
        ((2 * q 0) • proj2 0 + (2 * q 1) • proj2 1)) q :=
    HasDerivAt.comp_hasFDerivAt q hs_diff.hasDerivAt (hasFDerivAt_sum_sq_two q)
  have hsecond : ∀ i j : Fin 2, partialDeriv i (partialDeriv j errAxisHeight) q =
      (if i = j then errRadialSlope (q 0 ^ 2 + q 1 ^ 2) else 0) +
        2 * q i * q j * deriv errRadialSlope (q 0 ^ 2 + q 1 ^ 2) := fun i j ↦ by
    have hev : partialDeriv j errAxisHeight =ᶠ[𝓝 q]
        ⇑(proj2 j) * (errRadialSlope ∘ fun z : E2 ↦ z 0 ^ 2 + z 1 ^ 2) := by
      filter_upwards [errDisk.isOpen.mem_nhds hq] with z hz using hfirst z hz j
    have hmul := (proj2 j).hasFDerivAt.mul hs_comp
    rw [partialDeriv_congr_nhds i hev, partialDeriv_apply, hmul.fderiv]
    fin_cases i <;> fin_cases j <;> simp [proj2] <;> ring
  refine ⟨hfirst q hq 0, hfirst q hq 1, ?_, ?_, by simpa using hsecond 0 1⟩
  · rw [hsecond 0 0]; simp only [↓reduceIte]; ring
  · rw [hsecond 1 1]; simp only [↓reduceIte]; ring

/-- **Exact canonical snm sectional curvature of `errAxisSurface` at off-axis points**:
for every `p : errDisk` with `p.1 ≠ 0`, `surfaceCanonicalSnmSecCurvature` equals
`1 / 2 + (√(1 + ‖p.1‖² errRadialSlope(‖p.1‖²)²) - 1) / (2 (1 + ‖p.1‖² errRadialSlope(‖p.1‖²)²))`
and therefore strictly exceeds `1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_errAxisSurface_eq (p : errDisk) (hp : p.1 ≠ 0) :
    let W2 := 1 + deriv errHeight ‖p.1‖ ^ 2
    surfaceCanonicalSnmSecCurvature errDisk errAxisSurface contDiffOn_errAxisSurface
        normalCross_errAxisSurface_ne_zero euclid3UnitZ p =
      1 / 2 + (Real.sqrt W2 - 1) / (2 * W2) := by
  set q : E2 := p.1; have hq : q ∈ errDisk := p.2; set r : ℝ := q 0 ^ 2 + q 1 ^ 2
  have hq_norm : ‖q‖ ^ 2 = r := norm_sq_eq_sum_coords_two q
  have hnorm_mem : ‖q‖ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg q], (mem_errDisk_iff q).mp hq⟩
  have hW2_eq : 1 + deriv errHeight ‖q‖ ^ 2 = 1 + r * errRadialSlope r ^ 2 := by
    rw [deriv_errHeight hnorm_mem, errSlope_apply, mul_pow, hq_norm]
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by rw [← hq_norm]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp),
      (sum_sq_mem_Ioo_neg_one_one hq).2⟩
  set s : ℝ := errRadialSlope r; set s' := deriv errRadialSlope r; set W2 : ℝ := 1 + r * s ^ 2
  have hODE := errRadialSlope_radial_ode hr_mem
  dsimp only at hODE
  rcases partialDerivs_errAxisHeight hq with ⟨h0, h1, h00, h11, h01⟩
  have hd : DifferentiableAt ℝ errAxisHeight q :=
    (contDiffOn_errAxisHeight.contDiffAt (errDisk.isOpen.mem_nhds hq)).differentiableAt (by simp)
  rw [surfaceCanonicalSnmSecCurvature_eq_of_unit_normal errDisk errAxisSurface
      contDiffOn_errAxisSurface normalCross_errAxisSurface_ne_zero norm_euclid3UnitZ p]
  have hW2_raw : 1 + partialDeriv 0 errAxisHeight q ^ 2 + partialDeriv 1 errAxisHeight q ^ 2 =
      W2 := by rw [h0, h1]; dsimp [W2, r, s]; ring
  have hW2_pos : 0 < W2 := by have := hr_mem.1.le; positivity
  have hsqrt_ne : Real.sqrt W2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW2_pos)
  have hNz : ⟪euclid3UnitZ, unitNormal errAxisSurface q⟫_ℝ = (Real.sqrt W2)⁻¹ := by
    rw [errAxisSurface_def, inner_euclid3UnitZ_left, unitNormal_graphSurface hd, hW2_raw]; simp
  have hNz_symm : ⟪unitNormal errAxisSurface q, euclid3UnitZ⟫_ℝ = (Real.sqrt W2)⁻¹ :=
    real_inner_comm euclid3UnitZ _ ▸ hNz
  have hG : gaussCurvature errAxisSurface q = (s ^ 2 + 2 * r * s * s') / W2 ^ 2 := by
    rw [errAxisSurface_def, gaussCurvature_graphSurface contDiffOn_errAxisHeight hq, hW2_raw,
      h00, h11, h01]; congr 1; dsimp [r, s, s']; ring
  have hH : (Real.sqrt W2)⁻¹ * meanCurvature errAxisSurface q =
      (2 * s + 2 * r * s' + r * s ^ 3) / (2 * W2 ^ 2) := by
    rw [errAxisSurface_def, meanCurvature_graphSurface contDiffOn_errAxisHeight hq, hW2_raw,
      h0, h1, h00, h11, h01]
    have hB : (1 + (q 1 * s) ^ 2) * (s + 2 * q 0 ^ 2 * s') -
        2 * (q 0 * s) * (q 1 * s) * (2 * q 0 * q 1 * s') +
        (1 + (q 0 * s) ^ 2) * (s + 2 * q 1 ^ 2 * s') = 2 * s + 2 * r * s' + r * s ^ 3 := by
      dsimp [r]; ring
    change (Real.sqrt W2)⁻¹ * (((1 + (q 1 * s) ^ 2) * (s + 2 * q 0 ^ 2 * s') -
        2 * (q 0 * s) * (q 1 * s) * (2 * q 0 * q 1 * s') +
        (1 + (q 0 * s) ^ 2) * (s + 2 * q 1 ^ 2 * s')) / (2 * W2 * Real.sqrt W2)) = _
    rw [hB]; field_simp [hsqrt_ne, hW2_pos.ne']; rw [Real.sq_sqrt hW2_pos.le]; ring
  change (1 - ⟪unitNormal errAxisSurface q, euclid3UnitZ⟫_ℝ ^ 2) / 2 +
      gaussCurvature errAxisSurface q -
      ⟪euclid3UnitZ, unitNormal errAxisSurface q⟫_ℝ * meanCurvature errAxisSurface q =
    1 / 2 + (Real.sqrt (1 + deriv errHeight ‖q‖ ^ 2) - 1) / (2 * (1 + deriv errHeight ‖q‖ ^ 2))
  rw [hW2_eq, hNz_symm, hNz, hG, hH, inv_pow, Real.sq_sqrt hW2_pos.le]
  have hnum : (W2 - 1) * W2 + 2 * (s ^ 2 + 2 * r * s * s') - (2 * s + 2 * r * s' + r * s ^ 3) =
      W2 * (W2 + Real.sqrt W2 - 1) := by dsimp [W2]; linear_combination hODE
  field_simp [hW2_pos.ne']; linarith

/-- **Off-axis curvature lower bound (`K > 1 / 2`)**: at every off-axis point `p : errDisk`
(`p.1 ≠ 0`), the canonical snm sectional curvature of `errAxisSurface` satisfies `1 / 2 < K` (and
`K ≠ 1 / 2`). -/
theorem half_lt_surfaceCanonicalSnmSecCurvature_errAxisSurface (p : errDisk) (hp : p.1 ≠ 0) :
    1 / 2 < surfaceCanonicalSnmSecCurvature errDisk errAxisSurface contDiffOn_errAxisSurface
      normalCross_errAxisSurface_ne_zero euclid3UnitZ p ∧
    surfaceCanonicalSnmSecCurvature errDisk errAxisSurface contDiffOn_errAxisSurface
      normalCross_errAxisSurface_ne_zero euclid3UnitZ p ≠ 1 / 2 := by
  have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  have hnorm_mem : ‖p.1‖ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith, (mem_errDisk_iff p.1).mp p.2⟩
  have hrad_pos : 0 < errRadialSlope (‖p.1‖ ^ 2) :=
    errRadialSlope_pos (sq_mem_Ioo_neg_one_one hnorm_mem)
  have hdz_ne : deriv errHeight ‖p.1‖ ≠ 0 := by
    rw [deriv_errHeight hnorm_mem, errSlope_apply]
    exact mul_ne_zero hnorm_pos.ne' hrad_pos.ne'
  have hW2_gt : 1 < 1 + deriv errHeight ‖p.1‖ ^ 2 := by nlinarith [sq_pos_of_ne_zero hdz_ne]
  have hsqrt_gt : 1 < Real.sqrt (1 + deriv errHeight ‖p.1‖ ^ 2) := calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + deriv errHeight ‖p.1‖ ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hW2_gt
  have heq := surfaceCanonicalSnmSecCurvature_errAxisSurface_eq p hp
  dsimp only at heq
  have hrem_pos : 0 < (Real.sqrt (1 + deriv errHeight ‖p.1‖ ^ 2) - 1) /
      (2 * (1 + deriv errHeight ‖p.1‖ ^ 2)) := div_pos (by linarith) (by linarith)
  have hgt : 1 / 2 < surfaceCanonicalSnmSecCurvature errDisk errAxisSurface
      contDiffOn_errAxisSurface normalCross_errAxisSurface_ne_zero euclid3UnitZ p := by
    linarith
  exact ⟨hgt, hgt.ne'⟩

/-- Membership of the off-axis witness `(1 / 2, 0)` in `errDisk`. -/
theorem half_zero_mem_errDisk : (toLp 2 ![1 / 2, 0] : E2) ∈ errDisk := by
  rw [mem_errDisk_iff]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_sq_eq_sum_coords_two]; simp; norm_num

/-- **Concrete off-axis witness at `(1 / 2, 0)`**: `errAxisSurface` is smooth, regular, rotational,
and orthogonal to the `z`-axis at `0` with profile solving the first-integral and quadratic ODEs on
`(-1, 1)`, yet at `⟨toLp 2 ![1 / 2, 0], half_zero_mem_errDisk⟩ ∈ errDisk` its canonical snm
sectional curvature strictly exceeds `1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_errAxisSurface_half_zero_ne :
    1 / 2 < surfaceCanonicalSnmSecCurvature errDisk errAxisSurface contDiffOn_errAxisSurface
      normalCross_errAxisSurface_ne_zero euclid3UnitZ ⟨toLp 2 ![1 / 2, 0],
        half_zero_mem_errDisk⟩ ∧
    surfaceCanonicalSnmSecCurvature errDisk errAxisSurface contDiffOn_errAxisSurface
      normalCross_errAxisSurface_ne_zero euclid3UnitZ ⟨toLp 2 ![1 / 2, 0],
        half_zero_mem_errDisk⟩ ≠ 1 / 2 := by
  have hp_ne : (toLp 2 ![1 / 2, 0] : E2) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : E2 ↦ v 0) h; norm_num at h0
  exact half_lt_surfaceCanonicalSnmSecCurvature_errAxisSurface
    ⟨toLp 2 ![1 / 2, 0], half_zero_mem_errDisk⟩ hp_ne

end
end Papers.arxiv_2405_12831
end
