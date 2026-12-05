module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Gelfreich, A. Vieiro, "On exponentially
   accurate approximation of a near the identity map by an autonomous flow", arXiv:2411.03188,
   https://arxiv.org/abs/2411.03188v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Sum

/-!
# Discrete Averaging Definitions, Finite Differences, and Newton Interpolation Identity

This module formalizes the foundational definitions and algebraic identities from
V. Gelfreich and A. Vieiro, *"On exponentially accurate approximation of a near the identity map
by an autonomous flow"* (`arXiv:2411.03188`):

1. **Supremum norm on domains (`supNormOn`)**: supremum of `‖g x‖` over `x ∈ U`, together with
   `BddAbove` guards and pointwise comparison lemmas corresponding to equation (1)
   (`\varepsilon = \|f - \xi\|_{D_\delta}`, `main.tex:98-102`).
2. **Recursive finite differences (`finiteDiff`) and binomial/shift expansions**:
   - `\Delta_0(x) = x` and `\Delta_{k+1}(x) = \Delta_k(f(x)) - \Delta_k(x)`
     (`\label{Eq:finite-diff}`, `main.tex:108-113`),
   - binomial expansion in iterates
     `\Delta_k(x) = \sum_{i=0}^k \binom{k}{i} (-1)^{k-i} f^{[i]}(x)` (`main.tex:117-119`),
   - shift expansion in terms of the first difference
     `\Delta_k(x_0) = \sum_{j=0}^{k-1} (-1)^{k-j-1} \binom{k-1}{j} \Delta_1(f^{[j]}(x_0))`
     (`main.tex:161-163`).
3. **Interpolating vector field (`interpolatingVectorField`), family map (`familyMap`), and
   analyticity radii (`optimalOrderBound`, `muRadius`)**:
   - `X_m(x) = \sum_{k=1}^m \frac{(-1)^{k-1}}{k} \Delta_k(x)`
     (`\label{Eq:interpol_VF}`, `main.tex:104-106`),
   - `f_\mu(x) = (1 - \mu) x + \mu f(x)` (`main.tex:146-148`),
   - `M_\varepsilon = \frac{\delta}{6 e \varepsilon}` and `m_* = \lfloor M_\varepsilon \rfloor + 1`
     (`main.tex:128, 135-136`),
   - `\mu_1 = \delta / \varepsilon` and `\mu_m = \frac{2\delta}{3\varepsilon(m-1)}` for `m \ge 2`
     (`main.tex:151-155`).
4. **Newton forward-difference derivative identity (`newton_forward_diff_deriv_zero_monomial`,
   `interpolatingVectorField_on_taylorPoly`)**:
   the discrete averaging weights extract the derivative at `t = 0` of any polynomial of degree
   at most `m` evaluated at the nodes `t = 0, 1, \dots, m` (`main.tex:245-248`).

## Main declarations

- `Papers.arxiv_2411_03188.supNormOn`: supremum norm `\|g\|_U` on a domain `U \subseteq E`.
- `Papers.arxiv_2411_03188.finiteDiff`: recursive finite differences `\Delta_k` of a map `f`.
- `Papers.arxiv_2411_03188.finiteDiff_eq_sum_iterate`: binomial iterate expansion of `\Delta_k`.
- `Papers.arxiv_2411_03188.finiteDiff_succ_eq_sum_finiteDiff_one`: shift expansion of `\Delta_k`
  in terms of `\Delta_1(f^{[j]}(x_0))`.
- `Papers.arxiv_2411_03188.interpolatingVectorField`: order-`m` discrete-averaging vector field
  `X_m`.
- `Papers.arxiv_2411_03188.familyMap`: linear family `f_\mu = (1 - \mu)\xi + \mu f`.
- `Papers.arxiv_2411_03188.optimalOrderBound`, `Papers.arxiv_2411_03188.optimalOrder`:
  `M_\varepsilon = \delta / (6 e \varepsilon)` and `\lfloor M_\varepsilon \rfloor + 1`.
- `Papers.arxiv_2411_03188.muRadius`: disk radius `\mu_m`.
- `Papers.arxiv_2411_03188.newton_forward_diff_deriv_zero_monomial`,
  `Papers.arxiv_2411_03188.interpolatingVectorField_on_taylorPoly`: exactness of discrete
  averaging for the derivative at `t = 0` of degree-`\le m` polynomials.

## Source correspondence

- `main.tex` (`arXiv:2411.03188`):
  - Lines 98–102 (Eq. 1): `supNormOn`, `distToIdOn`.
  - Lines 104–106: `interpolatingVectorField`.
  - Lines 108–119: `finiteDiff`, `finiteDiff_eq_sum_iterate`.
  - Lines 128, 135–136: `optimalOrderBound`, `optimalOrder`.
  - Lines 145–164: `familyMap`, `muRadius`, `finiteDiff_succ_eq_sum_finiteDiff_one`.
  - Lines 245–248: `newton_forward_diff_deriv_zero_monomial`,
    `interpolatingVectorField_on_taylorPoly`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Real
open scoped BigOperators Topology

namespace Papers.arxiv_2411_03188

/-! ### 1. Supremum Norm on Domains and Complex Neighborhoods -/

section SupNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Supremum norm `\|g\|_U = \sup_{x \in U} \|g(x)\|` of a map `g : E → E` on a subset `U ⊆ E`
(`main.tex:98-102`). -/
noncomputable def supNormOn (U : Set E) (g : E → E) : ℝ :=
  sSup ((fun x ↦ ‖g x‖) '' U)

theorem supNormOn_def (U : Set E) (g : E → E) :
    supNormOn U g = sSup ((fun x ↦ ‖g x‖) '' U) := by
  rfl

/-- Distance `\|f - \xi\|_U` of a map `f : E → E` to the identity map `\xi = \mathrm{id}` on `U`
(`main.tex:98-100`, equation (1)). -/
noncomputable def distToIdOn (U : Set E) (f : E → E) : ℝ :=
  supNormOn U (fun x ↦ f x - x)

theorem distToIdOn_def (U : Set E) (f : E → E) :
    distToIdOn U f = supNormOn U (fun x ↦ f x - x) := by
  rfl

/-- If `‖g x‖ ≤ C` for all `x ∈ U`, then the image `(fun x ↦ ‖g x‖) '' U` is bounded above. -/
theorem bddAbove_norm_image_of_forall_le {U : Set E} {g : E → E} {C : ℝ}
    (hC : ∀ x ∈ U, ‖g x‖ ≤ C) :
    BddAbove ((fun x ↦ ‖g x‖) '' U) :=
  ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

/-- If `‖g x‖ ≤ C` for all `x ∈ U` with `0 ≤ C`, then `supNormOn U g ≤ C` (valid whether `U` is
empty or nonempty). -/
theorem supNormOn_le_of_forall_le {U : Set E} {g : E → E} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x ∈ U, ‖g x‖ ≤ C) :
    supNormOn U g ≤ C := by
  rw [supNormOn_def]
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simpa using hC0
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hC x hx)

/-- If `(fun x ↦ ‖g x‖) '' U` is bounded above, then `‖g x‖ ≤ supNormOn U g` for every `x ∈ U`. -/
theorem norm_le_supNormOn {U : Set E} {g : E → E}
    (hbdd : BddAbove ((fun x ↦ ‖g x‖) '' U)) {x : E} (hx : x ∈ U) :
    ‖g x‖ ≤ supNormOn U g :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

/-- The supremum norm `supNormOn U g` is always nonnegative. -/
theorem supNormOn_nonneg (U : Set E) (g : E → E) : 0 ≤ supNormOn U g := by
  rw [supNormOn_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

end SupNorm

/-! ### 2. Finite Differences and Binomial / Shift Identities -/

section FiniteDiff

variable {E : Type*} [AddCommGroup E]

/-- Difference operator `(D_f g)(x) = g(f(x)) - g(x)` associated to a map `f : E → E`. -/
def stepDiff (f : E → E) (g : E → E) (x : E) : E :=
  g (f x) - g x

theorem stepDiff_def (f g : E → E) (x : E) :
    stepDiff f g x = g (f x) - g x := by
  rfl

@[simp, grind =]
theorem stepDiff_apply (f g : E → E) (x : E) :
    stepDiff f g x = g (f x) - g x := by
  rfl

/-- Recursive finite differences `\Delta_k(x)` of a map `f : E → E`
(`\label{Eq:finite-diff}`, `main.tex:108-113`):
`\Delta_0(x) = x` and `\Delta_{k+1}(x) = \Delta_k(f(x)) - \Delta_k(x)`. -/
def finiteDiff (f : E → E) : ℕ → E → E
  | 0 => fun x ↦ x
  | k + 1 => fun x ↦ finiteDiff f k (f x) - finiteDiff f k x

theorem finiteDiff_def (f : E → E) (k : ℕ) :
    finiteDiff f k =
      Nat.rec (motive := fun _ ↦ E → E) (fun x ↦ x)
        (fun _ prev x ↦ prev (f x) - prev x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    change finiteDiff f k (f x) - finiteDiff f k x = _
    rw [ih]

@[simp, grind =]
theorem finiteDiff_zero (f : E → E) (x : E) :
    finiteDiff f 0 x = x := by
  rfl

@[grind =]
theorem finiteDiff_succ (f : E → E) (k : ℕ) (x : E) :
    finiteDiff f (k + 1) x = finiteDiff f k (f x) - finiteDiff f k x := by
  rfl

@[simp, grind =]
theorem finiteDiff_one (f : E → E) (x : E) :
    finiteDiff f 1 x = f x - x := by
  rfl

@[simp, grind =]
theorem finiteDiff_id (k : ℕ) (x : E) :
    finiteDiff (id : E → E) (k + 1) x = 0 := by
  induction k generalizing x with
  | zero => simp [finiteDiff_succ]
  | succ k _ => simp [finiteDiff_succ]

/-- Iterating the difference operator `stepDiff f` `k` times on `g` expands as the binomial sum
`\sum_{i=0}^k \binom{k}{i} (-1)^{k-i} g(f^{[i]}(x))`. -/
private theorem iterate_stepDiff_apply (f g : E → E) (k : ℕ) (x : E) :
    ((stepDiff f)^[k] g) x =
      ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • g (f^[i] x) := by
  induction k generalizing g x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', stepDiff_apply, ih g (f x), ih g x]
    have hshift :
        (∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • g (f^[i] (f x))) =
          ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • g (f^[i + 1] x) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Function.iterate_succ_apply]
    rw [hshift]
    let A : ℕ → E := fun i ↦ ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • g (f^[i + 1] x)
    let B : ℕ → E := fun i ↦ ((-1 : ℤ) ^ (k - (i + 1)) * (k.choose (i + 1) : ℤ)) • g (f^[i + 1] x)
    let C : ℕ → E := fun i ↦
      ((-1 : ℤ) ^ (k + 1 - (i + 1)) * ((k + 1).choose (i + 1) : ℤ)) • g (f^[i + 1] x)
    have h1 :
        ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • g (f^[i + 1] x) =
          (∑ i ∈ range k, A i) + g (f^[k + 1] x) := by
      rw [sum_range_succ]
      simp [A]
    have h2 :
        ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • g (f^[i] x) =
          (∑ i ∈ range k, B i) + ((-1 : ℤ) ^ k) • g x := by
      rw [sum_range_succ']
      simp [B]
    have h3 :
        ∑ i ∈ range (k + 2), ((-1 : ℤ) ^ (k + 1 - i) * ((k + 1).choose i : ℤ)) • g (f^[i] x) =
          (∑ i ∈ range k, C i) + g (f^[k + 1] x) + ((-1 : ℤ) ^ (k + 1)) • g x := by
      rw [sum_range_succ', sum_range_succ]
      simp [C, add_assoc]
    rw [h1, h2, h3]
    have hAB : (∑ i ∈ range k, A i) - (∑ i ∈ range k, B i) = ∑ i ∈ range k, C i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i + 1 ≤ k := Nat.succ_le_of_lt (mem_range.mp hi)
      dsimp [A, B, C]
      rw [← sub_smul]
      congr 1
      have hpow : (-1 : ℤ) ^ (k - i) = -((-1 : ℤ) ^ (k - (i + 1))) := by
        have hsub : k - i = (k - (i + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, hpow]
      ring
    have h0 : ((-1 : ℤ) ^ (k + 1)) • g x = -(((-1 : ℤ) ^ k) • g x) := by
      rw [pow_succ, mul_neg, mul_one, neg_smul]
    rw [h0, ← hAB]
    abel

private theorem finiteDiff_eq_iterate_stepDiff (f : E → E) (k : ℕ) :
    finiteDiff f k = (stepDiff f)^[k] id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [Function.iterate_succ_apply', stepDiff_apply, ← ih, finiteDiff_succ]

private theorem finiteDiff_succ_eq_iterate_stepDiff_one (f : E → E) (k : ℕ) :
    finiteDiff f (k + 1) = (stepDiff f)^[k] (finiteDiff f 1) := by
  rw [finiteDiff_eq_iterate_stepDiff, Function.iterate_succ_apply, finiteDiff_eq_iterate_stepDiff]
  rfl

/-- Binomial expansion of `\Delta_k(x)` in terms of the iterates `f^{[i]}(x)` (`main.tex:118`):
`\Delta_k(x) = \sum_{i=0}^k \binom{k}{i} (-1)^{k-i} f^{[i]}(x)`. -/
theorem finiteDiff_eq_sum_iterate (f : E → E) (k : ℕ) (x : E) :
    finiteDiff f k x =
      ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • (f^[i] x) := by
  rw [finiteDiff_eq_iterate_stepDiff, iterate_stepDiff_apply]
  rfl

/-- Shift expansion of `\Delta_k(x_0)` (`k \ge 1`) in terms of `\Delta_1(f^{[j]}(x_0))`
(`main.tex:162`):
`\Delta_k(x_0) = \sum_{j=0}^{k-1} (-1)^{k-j-1} \binom{k-1}{j} \Delta_1(f^{[j]}(x_0))`. -/
theorem finiteDiff_succ_eq_sum_finiteDiff_one (f : E → E) (k : ℕ) (x₀ : E) :
    finiteDiff f (k + 1) x₀ =
      ∑ j ∈ range (k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • finiteDiff f 1 (f^[j] x₀) := by
  rw [finiteDiff_succ_eq_iterate_stepDiff_one, iterate_stepDiff_apply]

end FiniteDiff

/-! ### 3. Complex Vector Space Expansions, Interpolating Vector Field, and Scale Parameters -/

section VectorFieldAndParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In a complex vector space `E`, the binomial expansion of `\Delta_k(x)` with complex scalar
weights (`main.tex:118`). -/
theorem finiteDiff_eq_sum_iterate_complex (f : E → E) (k : ℕ) (x : E) :
    finiteDiff f k x =
      ∑ i ∈ range (k + 1), (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • (f^[i] x)) := by
  rw [finiteDiff_eq_sum_iterate]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- In a complex vector space `E`, the shift expansion of `\Delta_{k+1}(x_0)` with complex scalar
weights (`main.tex:162`). -/
theorem finiteDiff_succ_eq_sum_finiteDiff_one_complex (f : E → E) (k : ℕ) (x₀ : E) :
    finiteDiff f (k + 1) x₀ =
      ∑ j ∈ range (k + 1),
        (((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) • finiteDiff f 1 (f^[j] x₀)) := by
  rw [finiteDiff_succ_eq_sum_finiteDiff_one]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- Interpolating vector field `X_m` of order `m` obtained by discrete averaging
(`\label{Eq:interpol_VF}`, `main.tex:104-106`):
`X_m(x) = \sum_{k=1}^m \frac{(-1)^{k-1}}{k} \Delta_k(x)`. -/
noncomputable def interpolatingVectorField (f : E → E) (m : ℕ) (x : E) : E :=
  ∑ k ∈ Finset.Icc 1 m, (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) • finiteDiff f k x)

theorem interpolatingVectorField_def (f : E → E) (m : ℕ) (x : E) :
    interpolatingVectorField f m x =
      ∑ k ∈ Finset.Icc 1 m, (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) • finiteDiff f k x) := by
  rfl

@[simp, grind =]
theorem interpolatingVectorField_zero (f : E → E) (x : E) :
    interpolatingVectorField f 0 x = 0 := by
  simp [interpolatingVectorField]

@[simp, grind =]
theorem interpolatingVectorField_one (f : E → E) (x : E) :
    interpolatingVectorField f 1 x = f x - x := by
  simp [interpolatingVectorField]

@[simp, grind =]
theorem interpolatingVectorField_id (m : ℕ) (x : E) :
    interpolatingVectorField (id : E → E) m x = 0 := by
  rw [interpolatingVectorField_def]
  refine sum_eq_zero fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp

/-- The linear interpolating family `f_\mu(x) = (1 - \mu) x + \mu f(x)` (`main.tex:146-148`). -/
def familyMap (f : E → E) (μ : ℂ) (x : E) : E :=
  (1 - μ) • x + μ • f x

theorem familyMap_def (f : E → E) (μ : ℂ) (x : E) :
    familyMap f μ x = (1 - μ) • x + μ • f x := by
  rfl

@[simp, grind =]
theorem familyMap_apply (f : E → E) (μ : ℂ) (x : E) :
    familyMap f μ x = (1 - μ) • x + μ • f x := by
  rfl

theorem familyMap_eq_add_smul_sub (f : E → E) (μ : ℂ) (x : E) :
    familyMap f μ x = x + μ • (f x - x) := by
  rw [familyMap_apply, sub_smul, one_smul, smul_sub]
  abel

@[simp, grind =]
theorem familyMap_zero (f : E → E) :
    familyMap f 0 = id := by
  ext x
  simp [familyMap]

@[simp, grind =]
theorem familyMap_one (f : E → E) :
    familyMap f 1 = f := by
  ext x
  simp [familyMap]

theorem familyMap_sub_self (f : E → E) (μ : ℂ) (x : E) :
    familyMap f μ x - x = μ • (f x - x) := by
  rw [familyMap_eq_add_smul_sub, add_sub_cancel_left]

@[grind =]
theorem finiteDiff_one_familyMap (f : E → E) (μ : ℂ) (x : E) :
    finiteDiff (familyMap f μ) 1 x = μ • (f x - x) := by
  rw [finiteDiff_one, familyMap_sub_self]

/-- Optimal order parameter `M_\varepsilon = \frac{\delta}{6 e \varepsilon}`
(`main.tex:128`). -/
noncomputable def optimalOrderBound (δ ε : ℝ) : ℝ :=
  δ / (6 * Real.exp 1 * ε)

theorem optimalOrderBound_def (δ ε : ℝ) :
    optimalOrderBound δ ε = δ / (6 * Real.exp 1 * ε) := by
  rfl

/-- Optimal integer order `m = \lfloor M_\varepsilon \rfloor + 1` (`main.tex:135-136`). -/
noncomputable def optimalOrder (δ ε : ℝ) : ℕ :=
  ⌊optimalOrderBound δ ε⌋₊ + 1

theorem optimalOrder_def (δ ε : ℝ) :
    optimalOrder δ ε = ⌊optimalOrderBound δ ε⌋₊ + 1 := by
  rfl

/-- Parameter disk radius `\mu_m`: `\mu_1 = \delta / \varepsilon` and
`\mu_m = \frac{2\delta}{3\varepsilon(m-1)}` for `m \ge 2` (`main.tex:151-155, 321`). -/
noncomputable def muRadius (δ ε : ℝ) (m : ℕ) : ℝ :=
  if m ≤ 1 then δ / ε else 2 * δ / (3 * ε * ((m : ℝ) - 1))

theorem muRadius_def (δ ε : ℝ) (m : ℕ) :
    muRadius δ ε m = if m ≤ 1 then δ / ε else 2 * δ / (3 * ε * ((m : ℝ) - 1)) := by
  rfl

@[simp, grind =]
theorem muRadius_zero (δ ε : ℝ) :
    muRadius δ ε 0 = δ / ε := by
  simp [muRadius]

@[simp, grind =]
theorem muRadius_one (δ ε : ℝ) :
    muRadius δ ε 1 = δ / ε := by
  simp [muRadius]

theorem muRadius_of_two_le (δ ε : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    muRadius δ ε m = 2 * δ / (3 * ε * ((m : ℝ) - 1)) := by
  rw [muRadius_def]
  split_ifs with h
  · omega
  · rfl

theorem muRadius_pos {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (m : ℕ) :
    0 < muRadius δ ε m := by
  rw [muRadius_def]
  split_ifs with hm
  · positivity
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hm1 : 0 < (m : ℝ) - 1 := by linarith
    positivity

theorem muRadius_anti {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    muRadius δ ε m ≤ muRadius δ ε k := by
  by_cases hm1 : m ≤ 1
  · have hkeq : k = m := by omega
    subst hkeq; exact le_rfl
  · rw [muRadius_of_two_le δ ε (by omega)]
    by_cases hk1 : k ≤ 1
    · obtain rfl : k = 1 := by omega
      rw [muRadius_one]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
      calc 2 * δ / (3 * ε * ((m : ℝ) - 1))
          ≤ 2 * δ / (2 * ε) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            nlinarith
        _ = δ / ε := by ring
    · rw [muRadius_of_two_le δ ε (by omega)]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
      have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith

/-- Under the standing hypothesis `\varepsilon / \delta \le 1 / (6 e)`, we have
`1 \le M_\varepsilon`. -/
theorem one_le_optimalOrderBound {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hratio : ε / δ ≤ 1 / (6 * Real.exp 1)) :
    1 ≤ optimalOrderBound δ ε := by
  rw [optimalOrderBound_def, one_le_div (by positivity)]
  rw [div_le_div_iff₀ hδ (by positivity)] at hratio
  linarith

/-- Under `\varepsilon / \delta \le 1 / (6 e)`, the optimal integer order
`m = \lfloor M_\varepsilon \rfloor + 1` satisfies `2 \le m`, `M_\varepsilon \le m`, and
`m \le M_\varepsilon + 1` (`main.tex:128, 275-280`). -/
theorem optimalOrder_spec {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hratio : ε / δ ≤ 1 / (6 * Real.exp 1)) :
    2 ≤ optimalOrder δ ε ∧
      optimalOrderBound δ ε ≤ (optimalOrder δ ε : ℝ) ∧
      (optimalOrder δ ε : ℝ) ≤ optimalOrderBound δ ε + 1 := by
  have hM1 : 1 ≤ optimalOrderBound δ ε := one_le_optimalOrderBound hδ hε hratio
  have hM0 : 0 ≤ optimalOrderBound δ ε := by linarith
  have hfl_ge : 1 ≤ ⌊optimalOrderBound δ ε⌋₊ := (Nat.one_le_floor_iff _).mpr hM1
  refine ⟨by rw [optimalOrder_def]; omega, ?_, ?_⟩
  · rw [optimalOrder_def, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (optimalOrderBound δ ε)).le
  · rw [optimalOrder_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hM0]

/-- For `2 \le m \le M_\varepsilon + 1`, we have `\mu_m / 4 \ge e > 1` and `\mu_m \ge 4`
(`main.tex:206-207, 278-280`). -/
theorem exp_one_le_muRadius_div_four {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : (m : ℝ) ≤ optimalOrderBound δ ε + 1) :
    Real.exp 1 ≤ muRadius δ ε m / 4 ∧ 4 ≤ muRadius δ ε m := by
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm1_le : (m : ℝ) - 1 ≤ δ / (6 * Real.exp 1 * ε) := by
    rw [optimalOrderBound_def] at hmM
    linarith
  have hdiv : muRadius δ ε m / 4 = δ / (6 * ε * ((m : ℝ) - 1)) := by
    rw [muRadius_of_two_le δ ε hm2]
    field_simp [hε.ne', hm1_pos.ne']
    ring
  have hexp_le : Real.exp 1 ≤ δ / (6 * ε * ((m : ℝ) - 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := (le_div_iff₀ (by positivity : 0 < 6 * Real.exp 1 * ε)).mp hm1_le
    linarith
  have hexp_gt_one : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : Real.exp 1 ≤ muRadius δ ε m / 4 := by linarith
  refine ⟨h1, by linarith⟩

end VectorFieldAndParameters

/-! ### 4. Newton Forward-Difference Derivative Identity -/

section NewtonInterpolation

/-- Falling factorial function `B_n(z) = \prod_{j=0}^{n-1} (z - j)` on `\mathbb{C}`. -/
private def fallingFun : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, z => fallingFun n z * (z - (n : ℂ))

private theorem fallingFun_zero (z : ℂ) : fallingFun 0 z = 1 := rfl

private theorem fallingFun_succ (n : ℕ) (z : ℂ) :
    fallingFun (n + 1) z = fallingFun n z * (z - (n : ℂ)) := rfl

private theorem fallingFun_succ_eq_mul_prod (n : ℕ) (z : ℂ) :
    fallingFun (n + 1) z = z * ∏ j ∈ range n, (z - ((j + 1 : ℕ) : ℂ)) := by
  induction n with
  | zero => simp [fallingFun]
  | succ n ih =>
    rw [fallingFun_succ, ih, prod_range_succ, mul_assoc]

private theorem fallingFun_succ_add_one (n : ℕ) (z : ℂ) :
    fallingFun (n + 1) (z + 1) = (z + 1) * fallingFun n z := by
  induction n with
  | zero => simp [fallingFun]
  | succ n ih =>
    rw [fallingFun_succ (n + 1), ih]
    have hsub : z + 1 - ((n + 1 : ℕ) : ℂ) = z - (n : ℂ) := by
      push_cast
      ring
    rw [hsub, mul_assoc, ← fallingFun_succ]

private theorem stepDiff_add_one_fallingFun_zero :
    stepDiff (fun z : ℂ ↦ z + 1) (fallingFun 0) = fun _ ↦ 0 := by
  ext z
  simp [stepDiff, fallingFun]

private theorem stepDiff_add_one_fallingFun_succ (n : ℕ) :
    stepDiff (fun z : ℂ ↦ z + 1) (fallingFun (n + 1)) =
      fun z ↦ ((n + 1 : ℕ) : ℂ) * fallingFun n z := by
  ext z
  rw [stepDiff_apply, fallingFun_succ_add_one, fallingFun_succ]
  push_cast
  ring

private theorem iterate_stepDiff_smul (k : ℕ) (c : ℂ) (g : ℂ → ℂ) :
    ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fun z ↦ c * g z)) =
      fun z ↦ c * ((stepDiff (fun z : ℂ ↦ z + 1))^[k] g z) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    ext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stepDiff_apply,
      stepDiff_apply, ih]
    dsimp only
    ring

private theorem iterate_stepDiff_add (k : ℕ) (g₁ g₂ : ℂ → ℂ) :
    ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fun z ↦ g₁ z + g₂ z)) =
      fun z ↦ ((stepDiff (fun z : ℂ ↦ z + 1))^[k] g₁ z) +
        ((stepDiff (fun z : ℂ ↦ z + 1))^[k] g₂ z) := by
  induction k generalizing g₁ g₂ with
  | zero => rfl
  | succ k ih =>
    ext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', stepDiff_apply, stepDiff_apply, stepDiff_apply, ih]
    dsimp only
    ring

private theorem fallingFun_succ_zero (n : ℕ) :
    fallingFun (n + 1) 0 = 0 := by
  rw [fallingFun_succ_eq_mul_prod, zero_mul]

private theorem iterate_stepDiff_fallingFun_zero :
    ∀ (k n : ℕ),
      ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun n)) 0 =
        if k = n then (n.factorial : ℂ) else 0
  | 0, 0 => by simp [fallingFun]
  | 0, n + 1 => by simp [fallingFun_succ_zero]
  | k + 1, 0 => by
    rw [Function.iterate_succ_apply, stepDiff_add_one_fallingFun_zero]
    have hzero : ∀ j : ℕ, ((stepDiff (fun z : ℂ ↦ z + 1))^[j] (fun _ : ℂ ↦ (0 : ℂ))) =
        fun _ ↦ 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        ext z
        rw [Function.iterate_succ_apply', ih, stepDiff_apply, sub_self]
    rw [hzero k]
    simp
  | k + 1, n + 1 => by
    rw [Function.iterate_succ_apply, stepDiff_add_one_fallingFun_succ, iterate_stepDiff_smul]
    dsimp only
    rw [iterate_stepDiff_fallingFun_zero k n]
    split_ifs with h1 h2 h2
    · obtain rfl : k = n := by omega
      rw [Nat.factorial_succ]
      push_cast
      ring
    · omega
    · omega
    · ring

/-- Linear functional `L_{\mathrm{deriv}}` mapping `B_0 \mapsto 0` and
`B_{n+1} \mapsto (-1)^n n! = B_{n+1}'(0)`. -/
private def fallingDerivZero : ℕ → ℂ
  | 0 => 0
  | n + 1 => (-1 : ℂ) ^ n * (n.factorial : ℂ)

private theorem newton_sum_fallingFun_eq_fallingDerivZero {m n : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Icc 1 m,
        ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
          ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun n) 0) =
      fallingDerivZero n := by
  rcases n with _ | n
  · dsimp [fallingDerivZero]
    refine sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    rw [iterate_stepDiff_fallingFun_zero]
    split_ifs with h
    · omega
    · ring
  · dsimp [fallingDerivZero]
    have hmem : n + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hnm⟩
    rw [sum_eq_single (n + 1)]
    · rw [iterate_stepDiff_fallingFun_zero]
      split_ifs with h
      · rw [Nat.add_sub_cancel, Nat.factorial_succ]
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hne ⊢
        field_simp [hne]
      · exact (h rfl).elim
    · intro k _ hkne
      rw [iterate_stepDiff_fallingFun_zero]
      split_ifs with h
      · exact (hkne h).elim
      · ring
    · intro hnot
      exact (hnot hmem).elim

/-- Stirling recurrence on falling factorials:
`B_j(z) \cdot z = B_{j+1}(z) + j B_j(z)`. -/
private theorem fallingFun_mul_self (j : ℕ) (z : ℂ) :
    fallingFun j z * z = fallingFun (j + 1) z + (j : ℂ) * fallingFun j z := by
  rw [fallingFun_succ]
  ring

/-- For `j \ge 1`, `B_{j+1}'(0) + j B_j'(0) = 0`. -/
private theorem fallingDerivZero_succ_add_mul (j : ℕ) (hj : 1 ≤ j) :
    fallingDerivZero (j + 1) + (j : ℂ) * fallingDerivZero j = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  dsimp [fallingDerivZero]
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- Every monomial `z^r` expands in the falling-factorial basis `B_0(z), \dots, B_r(z)` with
coefficients `c : ℕ → ℂ` such that `\sum_{j=0}^r c_j B_j'(0)` equals `1` if `r = 1` and `0`
otherwise. -/
private theorem exists_fallingFun_expansion (r : ℕ) :
    ∃ c : ℕ → ℂ,
      (∀ z : ℂ, z ^ r = ∑ j ∈ range (r + 1), c j * fallingFun j z) ∧
      ((∑ j ∈ range (r + 1), c j * fallingDerivZero j) = if r = 1 then 1 else 0) ∧
      (c 0 = if r = 0 then 1 else 0) := by
  induction r with
  | zero =>
    refine ⟨fun j ↦ if j = 0 then 1 else 0, ?_, ?_, by simp⟩
    · intro z
      simp [fallingFun]
    · simp [fallingDerivZero]
  | succ r ih =>
    obtain ⟨c, hc_eval, hc_deriv, hc0⟩ := ih
    let c' : ℕ → ℂ := fun j ↦
      (if j ≤ r then (j : ℂ) * c j else 0) + (if 1 ≤ j ∧ j ≤ r + 1 then c (j - 1) else 0)
    refine ⟨c', ?_, ?_, ?_⟩
    · intro z
      rw [pow_succ, hc_eval z, sum_mul]
      have h1 :
          ∑ j ∈ range (r + 1), c j * fallingFun j z * z =
            (∑ j ∈ range (r + 1), ((j : ℂ) * c j) * fallingFun j z) +
              ∑ j ∈ range (r + 1), c j * fallingFun (j + 1) z := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, fallingFun_mul_self]
        ring
      rw [h1]
      have hA :
          ∑ j ∈ range (r + 2), (if j ≤ r then (j : ℂ) * c j else 0) * fallingFun j z =
            ∑ j ∈ range (r + 1), ((j : ℂ) * c j) * fallingFun j z := by
        rw [sum_range_succ]
        have hlast : (if r + 1 ≤ r then ((r + 1 : ℕ) : ℂ) * c (r + 1) else 0) = 0 := by
          split_ifs <;> [omega; rfl]
        rw [hlast, zero_mul, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        split_ifs
        rfl
      have hB :
          ∑ j ∈ range (r + 2),
              (if 1 ≤ j ∧ j ≤ r + 1 then c (j - 1) else 0) * fallingFun j z =
            ∑ j ∈ range (r + 1), c j * fallingFun (j + 1) z := by
        rw [sum_range_succ' (fun j ↦
          (if 1 ≤ j ∧ j ≤ r + 1 then c (j - 1) else 0) * fallingFun j z)]
        have h0 : (if 1 ≤ 0 ∧ 0 ≤ r + 1 then c (0 - 1) else 0) = 0 := by
          split_ifs with h
          · exact (Nat.not_succ_le_zero 0 h.1).elim
          · rfl
        rw [h0, zero_mul, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ r + 1 := ⟨by omega, by omega⟩
        split_ifs
        rw [Nat.add_sub_cancel]
      dsimp [c']
      simp_rw [add_mul]
      rw [sum_add_distrib, hA, hB]
    · have hA :
          ∑ j ∈ range (r + 2), (if j ≤ r then (j : ℂ) * c j else 0) * fallingDerivZero j =
            ∑ j ∈ range (r + 1), c j * ((j : ℂ) * fallingDerivZero j) := by
        rw [sum_range_succ]
        have hlast : (if r + 1 ≤ r then ((r + 1 : ℕ) : ℂ) * c (r + 1) else 0) = 0 := by
          split_ifs <;> [omega; rfl]
        rw [hlast, zero_mul, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        split_ifs
        ring
      have hB :
          ∑ j ∈ range (r + 2),
              (if 1 ≤ j ∧ j ≤ r + 1 then c (j - 1) else 0) * fallingDerivZero j =
            ∑ j ∈ range (r + 1), c j * fallingDerivZero (j + 1) := by
        rw [sum_range_succ' (fun j ↦
          (if 1 ≤ j ∧ j ≤ r + 1 then c (j - 1) else 0) * fallingDerivZero j)]
        have h0 : (if 1 ≤ 0 ∧ 0 ≤ r + 1 then c (0 - 1) else 0) = 0 := by
          split_ifs with h
          · exact (Nat.not_succ_le_zero 0 h.1).elim
          · rfl
        rw [h0, zero_mul, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ r + 1 := ⟨by omega, by omega⟩
        split_ifs
        rw [Nat.add_sub_cancel]
      dsimp [c']
      simp_rw [add_mul]
      rw [sum_add_distrib, hA, hB, ← sum_add_distrib]
      have hsum_zero :
          ∑ j ∈ range (r + 1),
              (c j * ((j : ℂ) * fallingDerivZero j) + c j * fallingDerivZero (j + 1)) =
            c 0 * fallingDerivZero 1 := by
        rw [sum_range_succ']
        have htail :
            ∑ j ∈ range r,
                (c (j + 1) * (((j + 1 : ℕ) : ℂ) * fallingDerivZero (j + 1)) +
                  c (j + 1) * fallingDerivZero (j + 2)) = 0 := by
          refine sum_eq_zero fun j _ ↦ ?_
          have hcancel := fallingDerivZero_succ_add_mul (j + 1) (by omega)
          calc c (j + 1) * (((j + 1 : ℕ) : ℂ) * fallingDerivZero (j + 1)) +
                c (j + 1) * fallingDerivZero (j + 2)
              = c (j + 1) * (fallingDerivZero (j + 2) +
                  ((j + 1 : ℕ) : ℂ) * fallingDerivZero (j + 1)) := by ring
            _ = c (j + 1) * 0 := by rw [hcancel]
            _ = 0 := mul_zero _
        rw [htail, zero_add]
        simp [fallingDerivZero]
      rw [hsum_zero, hc0]
      dsimp [fallingDerivZero]
      rcases r with _ | r
      · simp
      · simp
    · dsimp [c']
      simp

/-- Monomial specialization of the Newton forward-difference derivative identity: for
`0 \le r \le m`, `\sum_{k=1}^m \frac{(-1)^{k-1}}{k} \sum_{i=0}^k \binom{k}{i} (-1)^{k-i} i^r`
equals `1` if `r = 1` and `0` otherwise (`main.tex:245-248`). -/
theorem newton_forward_diff_deriv_zero_monomial {m r : ℕ} (hrm : r ≤ m) :
    ∑ k ∈ Finset.Icc 1 m,
        ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
          (∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r) =
      if r = 1 then 1 else 0 := by
  obtain ⟨c, hc_eval, hc_deriv, _⟩ := exists_fallingFun_expansion r
  have hstep_pow :
      ∀ k ∈ Finset.Icc 1 m,
        (∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r) =
          ∑ j ∈ range (r + 1),
            c j * ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun j) 0) := by
    intro k _
    have hiter_eval :
        ∀ g : ℂ → ℂ,
          ((stepDiff (fun z : ℂ ↦ z + 1))^[k] g 0) =
            ∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * g (i : ℂ) := by
      intro g
      rw [iterate_stepDiff_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      have hadd : ((fun z : ℂ ↦ z + 1)^[i] (0 : ℂ)) = (i : ℂ) := by
        have hgen : ∀ (n : ℕ) (w : ℂ), ((fun z : ℂ ↦ z + 1)^[n] w) = w + (n : ℂ) := by
          intro n
          induction n with
          | zero => intro w; simp
          | succ n ihn =>
            intro w
            rw [Function.iterate_succ_apply, ihn (w + 1)]
            push_cast
            ring
        rw [hgen i 0, zero_add]
      rw [hadd, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
      push_cast
      ring
    simp_rw [hiter_eval (fallingFun _), mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hc_eval (i : ℂ), mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hrew :
      (∑ k ∈ Finset.Icc 1 m,
          ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
            (∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r)) =
        ∑ j ∈ range (r + 1),
          c j *
            (∑ k ∈ Finset.Icc 1 m,
              ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
                ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun j) 0)) := by
    calc (∑ k ∈ Finset.Icc 1 m,
            ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
              (∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r))
        = ∑ k ∈ Finset.Icc 1 m,
            ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
              (∑ j ∈ range (r + 1),
                c j * ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun j) 0)) := by
          refine sum_congr rfl fun k hk ↦ by rw [hstep_pow k hk]
      _ = ∑ k ∈ Finset.Icc 1 m,
            ∑ j ∈ range (r + 1),
              c j * (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
                ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun j) 0)) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ range (r + 1),
            c j *
              (∑ k ∈ Finset.Icc 1 m,
                ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
                  ((stepDiff (fun z : ℂ ↦ z + 1))^[k] (fallingFun j) 0)) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ ↦ by rw [← mul_sum]
  rw [hrew, ← hc_deriv]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hrm
  rw [newton_sum_fallingFun_eq_fallingDerivZero hjr]

/-- Vector-valued Newton polynomial derivative identity (`main.tex:245-248`):
if `P(t) = \sum_{r=0}^m t^r c_r` is a vector-valued polynomial in `t` of degree `\le m` with
coefficients `c_0, c_1, \dots, c_m \in E` and `1 \le m`, then applying the order-`m` discrete
averaging weights to the node values `P(0), P(1), \dots, P(m)` recovers the linear coefficient
`P'(0) = c_1`. -/
theorem interpolatingVectorField_on_taylorPoly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (hm : 1 ≤ m) (c : ℕ → E) :
    (∑ k ∈ Finset.Icc 1 m,
        (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
          ∑ i ∈ range (k + 1),
            (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) •
              ∑ r ∈ range (m + 1), ((i : ℂ) ^ r) • c r))) =
      c 1 := by
  let w : ℕ → ℕ → ℂ := fun k r ↦
    ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) *
      (∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r)
  have hinner :
      ∀ k : ℕ,
        (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
          ∑ i ∈ range (k + 1),
            (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) •
              ∑ r ∈ range (m + 1), ((i : ℂ) ^ r) • c r)) =
        ∑ r ∈ range (m + 1), (w k r) • c r := by
    intro k
    have h1 :
        ∑ i ∈ range (k + 1),
            (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) •
              ∑ r ∈ range (m + 1), ((i : ℂ) ^ r) • c r) =
          ∑ r ∈ range (m + 1),
            (∑ i ∈ range (k + 1),
              (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r) • c r := by
      calc ∑ i ∈ range (k + 1),
              (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) •
                ∑ r ∈ range (m + 1), ((i : ℂ) ^ r) • c r)
          = ∑ i ∈ range (k + 1),
              ∑ r ∈ range (m + 1),
                ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r) • c r := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [smul_sum]
            refine sum_congr rfl fun r _ ↦ by rw [smul_smul]
        _ = ∑ r ∈ range (m + 1),
              (∑ i ∈ range (k + 1),
                (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) * (i : ℂ) ^ r) • c r := by
            rw [sum_comm]
            refine sum_congr rfl fun r _ ↦ by rw [← sum_smul]
    rw [h1, smul_sum]
    refine sum_congr rfl fun r _ ↦ by rw [smul_smul]
  have hswap :
      (∑ k ∈ Finset.Icc 1 m,
          (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
            ∑ i ∈ range (k + 1),
              (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) •
                ∑ r ∈ range (m + 1), ((i : ℂ) ^ r) • c r))) =
        ∑ r ∈ range (m + 1), (∑ k ∈ Finset.Icc 1 m, w k r) • c r := by
    calc (∑ k ∈ Finset.Icc 1 m,
            (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
              ∑ i ∈ range (k + 1),
                (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) •
                  ∑ r ∈ range (m + 1), ((i : ℂ) ^ r) • c r)))
        = ∑ k ∈ Finset.Icc 1 m, ∑ r ∈ range (m + 1), (w k r) • c r := by
          refine sum_congr rfl fun k _ ↦ hinner k
      _ = ∑ r ∈ range (m + 1), (∑ k ∈ Finset.Icc 1 m, w k r) • c r := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ ↦ by rw [← sum_smul]
  rw [hswap]
  have h1 : 1 ∈ range (m + 1) := mem_range.mpr (by omega)
  rw [sum_eq_single 1]
  · dsimp [w]
    rw [newton_forward_diff_deriv_zero_monomial hm]
    simp
  · intro r hr hr1
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    dsimp [w]
    rw [newton_forward_diff_deriv_zero_monomial hrm]
    split_ifs with h
    · exact (hr1 h).elim
    · simp
  · intro hnot
    exact (hnot h1).elim

end NewtonInterpolation

end Papers.arxiv_2411_03188
