module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.DFinite
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generating Function Kernels, Elimination, and Algebraicity

Formal power series infrastructure, kernel solutions, polynomial elimination, and irreducibility
for the generating-function proofs in Sections 3 and 4.2 of Benjamin Testart, *Generating trees
growing on the left for pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1,
2025):

1. **Polynomial-coefficient series evaluation (`evalPolySeries`)**:
   Evaluating $u \mapsto f(t)$ in a bivariate series $A(t, u) \in (R[u])\llbracket t\rrbracket$
   for arbitrary $f \in R\llbracket t\rrbracket$, together with coefficient-extraction bridges to
   multivariate power series `MvPowerSeries (Fin 2) R` and `MvPowerSeries (Fin 3) R`.
2. **Section 3 kernel (`kernelU201_210`)**:
   The series $U(t) = (1 - \sqrt{1 - 8t}) / (2t)$ cancelling the kernel $1 + t u^2 / (2 - u)$
   and the algebraic solution of the system for $A(t, 1)$.
3. **Section 4.2 kernels (`kernelV010_102`, `kernelU010_102`)**:
   The quadratic kernel root $V(t, u) \in (\mathbb{Q}[u])\llbracket t\rrbracket$ cancelling
   $K_1(t, u, v)$, the cubic kernel root $U(t) \in \mathbb{Q}\llbracket t\rrbracket$ cancelling
   $K_2(t, u, V(t, u))$, and the key relation $V(t, U(t))(1 - t U(t)) = 1 - t$.
4. **Elimination and minimal polynomial (`polyB010_102`, `polyF010_102`)**:
   Eliminating $U(t)$ and $V(t, U(t))$ to obtain the annihilating cubic `polyB010_102` for
   $B(t, 1, 1)$ and `polyF010_102` for $F(t)$, followed by primitivity (via an explicit Bézout
   identity), irreducibility over $\mathbb{Q}[t]$ and $\mathbb{Q}(t)$ (via evaluation at
   $t = -1$ and reduction modulo $5$), and identification of the minimal polynomial of $F(t)$ in
   $\mathbb{Q}\llparenthesis t\rrparenthesis$.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (equations `\eqref{eqA}`--`\eqref{eqAkernel}`, Theorem for `I(201, 210)`):
  `kernelU201_210`, `kernelU201_210_quadratic`, `solve_201_210_kernel`.
- Section 4.2 (Theorem `\ref{thmGF010_102}`, `\eqref{eqBKernel1}`--`\eqref{eqBKernel2}`):
  `discV010_102`, `kernelV010_102`, `kernelU010_102`, `kernelV_eval_kernelU_mul`, `polyB010_102`,
  `polyF010_102`, `elim_B010_102`, `elim_F010_102`, `isPrimitive_polyF010_102`,
  `irreducible_polyF010_102`, `irreducible_polyF010_102_ratFunc`,
  `isAlgebraic_and_minpoly_of_polyF010_102`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open scoped Polynomial PowerSeries LaurentSeries
open PowerSeries

private theorem poly_coeff_sum {S ι : Type*} [Semiring S] (s : Finset ι)
    (f : ι → S[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-! ### 1. Polynomial-coefficient series evaluation and multivariate bridges -/

section EvalPolySeries

variable {R : Type*} [CommRing R]

private noncomputable def evalPolySeriesFun (f : R⟦X⟧) (A : (Polynomial R)⟦X⟧) : R⟦X⟧ :=
  mk fun m ↦ ∑ n ∈ Finset.range (m + 1), coeff (m - n) (Polynomial.aeval f (coeff n A))

private theorem coeff_evalPolySeriesFun (f : R⟦X⟧) (A : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeff m (evalPolySeriesFun f A) =
      ∑ n ∈ Finset.range (m + 1), coeff (m - n) (Polynomial.aeval f (coeff n A)) :=
  coeff_mk m _

private theorem evalPolySeriesFun_mul (f : R⟦X⟧) (A B : (Polynomial R)⟦X⟧) :
    evalPolySeriesFun f (A * B) = evalPolySeriesFun f A * evalPolySeriesFun f B := by
  ext m
  rw [coeff_evalPolySeriesFun, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let P : ℕ → ℕ → ℕ → ℕ → R := fun a b c d ↦
    coeff b (Polynomial.aeval f (coeff a A)) * coeff d (Polynomial.aeval f (coeff c B))
  let W : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m + 1)).filter
      fun x ↦ x.1.1 + x.1.2 + x.2 ≤ m
  have hL_step : ∀ n ∈ Finset.range (m + 1),
      coeff (m - n) (Polynomial.aeval f (coeff n (A * B))) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (m - n + 1),
          P a b (n - a) (m - n - b) := by
    intro n _
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hR_step : ∀ r ∈ Finset.range (m + 1),
      coeff r (evalPolySeriesFun f A) * coeff (m - r) (evalPolySeriesFun f B) =
        ∑ a ∈ Finset.range (r + 1), ∑ c ∈ Finset.range (m - r + 1),
          P a (r - a) c (m - r - c) := by
    intro r _
    rw [coeff_evalPolySeriesFun, coeff_evalPolySeriesFun, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hL_step, Finset.sum_congr rfl hR_step]
  let U : Finset (Σ n : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma fun n ↦
      (Finset.range (n + 1)).sigma fun _ ↦ Finset.range (m - n + 1)
  let V : Finset (Σ r : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma fun r ↦
      (Finset.range (r + 1)).sigma fun _ ↦ Finset.range (m - r + 1)
  have hL_sig : (∑ n ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (m - n + 1), P a b (n - a) (m - n - b)) =
      ∑ x ∈ U, P x.2.1 x.2.2 (x.1 - x.2.1) (m - x.1 - x.2.2) := by
    dsimp only [U]; simp_rw [Finset.sum_sigma']
  have hR_sig : (∑ r ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (r + 1),
      ∑ c ∈ Finset.range (m - r + 1), P a (r - a) c (m - r - c)) =
      ∑ y ∈ V, P y.2.1 (y.1 - y.2.1) y.2.2 (m - y.1 - y.2.2) := by
    dsimp only [V]; simp_rw [Finset.sum_sigma']
  have hLW : (∑ x ∈ U, P x.2.1 x.2.2 (x.1 - x.2.1) (m - x.1 - x.2.2)) =
      ∑ w ∈ W, P w.1.1 w.1.2 w.2 (m - w.1.1 - w.1.2 - w.2) := by
    refine Finset.sum_bij (fun x _ ↦ ((x.2.1, x.2.2), x.1 - x.2.1))
      (fun ⟨n, a, b⟩ hx ↦ ?_) (fun ⟨n₁, a₁, b₁⟩ hx₁ ⟨n₂, a₂, b₂⟩ hx₂ h ↦ ?_)
      (fun ⟨⟨a, b⟩, c⟩ hw ↦ ?_) (fun ⟨n, a, b⟩ hx ↦ ?_)
    · simp only [U, Finset.mem_sigma, Finset.mem_range] at hx
      simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · simp only [U, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      simp only [Prod.mk.injEq] at h
      have hn : n₁ = n₂ := by omega
      subst hn; obtain ⟨⟨rfl, rfl⟩, _⟩ := h; rfl
    · simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hw
      refine ⟨⟨a + c, ⟨a, b⟩⟩, ?_, ?_⟩
      · simp only [U, Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · simp only [U, Finset.mem_sigma, Finset.mem_range] at hx
      dsimp only; congr 1; omega
  have hRW : (∑ y ∈ V, P y.2.1 (y.1 - y.2.1) y.2.2 (m - y.1 - y.2.2)) =
      ∑ w ∈ W, P w.1.1 w.1.2 w.2 (m - w.1.1 - w.1.2 - w.2) := by
    refine Finset.sum_bij (fun y _ ↦ ((y.2.1, y.1 - y.2.1), y.2.2))
      (fun ⟨r, a, c⟩ hy ↦ ?_) (fun ⟨r₁, a₁, c₁⟩ hy₁ ⟨r₂, a₂, c₂⟩ hy₂ h ↦ ?_)
      (fun ⟨⟨a, b⟩, c⟩ hw ↦ ?_) (fun ⟨r, a, c⟩ hy ↦ ?_)
    · simp only [V, Finset.mem_sigma, Finset.mem_range] at hy
      simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · simp only [V, Finset.mem_sigma, Finset.mem_range] at hy₁ hy₂
      simp only [Prod.mk.injEq] at h
      have hr : r₁ = r₂ := by omega
      subst hr; obtain ⟨⟨rfl, _⟩, rfl⟩ := h; rfl
    · simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hw
      refine ⟨⟨a + b, ⟨a, c⟩⟩, ?_, ?_⟩
      · simp only [V, Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · simp only [V, Finset.mem_sigma, Finset.mem_range] at hy
      dsimp only; congr 1; omega
  rw [hL_sig, hR_sig, hLW, hRW]

/-- Evaluates the polynomial indeterminate `u` at `f : R⟦X⟧` in a formal power series
`A : (Polynomial R)⟦X⟧`, producing `∑ m, (∑ n ≤ m, coeff (m - n) (aeval f (coeff n A))) X^m`. -/
noncomputable def evalPolySeries (f : R⟦X⟧) : (Polynomial R)⟦X⟧ →ₐ[R] R⟦X⟧ where
  toFun := evalPolySeriesFun f
  map_one' := by
    ext m
    change coeff m (evalPolySeriesFun f 1) = coeff m (1 : R⟦X⟧)
    rw [coeff_evalPolySeriesFun]
    cases m with
    | zero => simp
    | succ m =>
      have h : ∀ n ∈ Finset.range (m + 2),
          coeff (m + 1 - n) (Polynomial.aeval f (coeff n (1 : (Polynomial R)⟦X⟧))) = 0 := by
        intro n _; cases n <;> simp [coeff_one]
      rw [Finset.sum_eq_zero h, coeff_one,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m))]
  map_mul' := evalPolySeriesFun_mul f
  map_zero' := by
    ext m; change coeff m (evalPolySeriesFun f 0) = 0; simp [coeff_evalPolySeriesFun]
  map_add' A B := by
    ext m
    change coeff m (evalPolySeriesFun f (A + B)) =
      coeff m (evalPolySeriesFun f A) + coeff m (evalPolySeriesFun f B)
    simp only [coeff_evalPolySeriesFun, map_add]; rw [Finset.sum_add_distrib]
  commutes' r := by
    ext m
    rw [coeff_evalPolySeriesFun, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    cases m with
    | zero => simp
    | succ m =>
      have h : ∀ n ∈ Finset.range (m + 2),
          coeff (m + 1 - n)
            (Polynomial.aeval f (coeff n (C (algebraMap R (Polynomial R) r)))) = 0 := by
        intro n _; cases n with
        | zero => simp
        | succ n => simp
      rw [Finset.sum_eq_zero h, coeff_C,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m))]

/-- Coefficient formula for `evalPolySeries f A`. -/
@[simp]
theorem coeff_evalPolySeries (f : R⟦X⟧) (A : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeff m (evalPolySeries f A) =
      ∑ n ∈ Finset.range (m + 1), coeff (m - n) (Polynomial.aeval f (coeff n A)) := by
  change coeff m (evalPolySeriesFun f A) = _
  exact coeff_evalPolySeriesFun f A m

/-- Evaluating `evalPolySeries f` on a constant series `C p` gives `Polynomial.aeval f p`. -/
@[simp]
theorem evalPolySeries_C (f : R⟦X⟧) (p : Polynomial R) :
    evalPolySeries f (C p) = Polynomial.aeval f p := by
  ext m
  rw [coeff_evalPolySeries, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn0; rw [coeff_C_of_ne_zero hn0, map_zero, map_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

/-- Evaluating `evalPolySeries f` on `X` fixes `X`. -/
@[simp]
theorem evalPolySeries_X (f : R⟦X⟧) : evalPolySeries f X = X := by
  ext m
  rw [coeff_evalPolySeries]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp [coeff_X]
    · intro n _ hn1
      rw [coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), map_zero, map_zero]
    · intro h1
      cases m with
      | zero => simp at h1
      | succ m => exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Evaluating `evalPolySeries f` on `monomial n p` gives `Polynomial.aeval f p * X ^ n`. -/
theorem evalPolySeries_monomial (f : R⟦X⟧) (n : ℕ) (p : Polynomial R) :
    evalPolySeries f (monomial n p) = Polynomial.aeval f p * X ^ n := by
  have hmon : monomial n p = C p * X ^ n := by ext m; simp [coeff_monomial]
  rw [hmon, map_mul, map_pow, evalPolySeries_C, evalPolySeries_X]

/-- Series whose coefficients are constant polynomials in `R[u]` are fixed by
`evalPolySeries f`. -/
@[simp]
theorem evalPolySeries_C_coeff_eq (f g : R⟦X⟧) :
    evalPolySeries f (PowerSeries.map Polynomial.C g) = g := by
  ext m
  rw [coeff_evalPolySeries, Finset.sum_eq_single m]
  · simp
  · intro n hn hnm
    have hmn : m - n ≠ 0 := by have := Finset.mem_range.mp hn; omega
    rw [coeff_map, Polynomial.aeval_C, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C_of_ne_zero hmn]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

private theorem aeval_C_eq_C_eval (r : R) (p : Polynomial R) :
    Polynomial.aeval (C r) p = C (Polynomial.eval r p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, ← map_pow, ← map_mul]

/-- Evaluating `evalPolySeries (C r)` on `A` maps coefficients by `Polynomial.eval r`. -/
theorem evalPolySeries_const_eq_map (r : R) (A : (Polynomial R)⟦X⟧) :
    evalPolySeries (C r) A = PowerSeries.map (Polynomial.evalRingHom r) A := by
  ext m
  rw [coeff_evalPolySeries, coeff_map, Finset.sum_eq_single m]
  · rw [Nat.sub_self, aeval_C_eq_C_eval, coeff_zero_C, Polynomial.coe_evalRingHom]
  · intro n hn hnm
    have hmn : m - n ≠ 0 := by have := Finset.mem_range.mp hn; omega
    rw [aeval_C_eq_C_eval, coeff_C_of_ne_zero hmn]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Coefficient formula for `evalPolySeries (C r) A`. -/
theorem evalPolySeries_const (r : R) (A : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeff m (evalPolySeries (C r) A) = Polynomial.eval r (coeff m A) := by
  rw [evalPolySeries_const_eq_map, coeff_map, Polynomial.coe_evalRingHom]

end EvalPolySeries

section MvBridge

variable {R : Type*} [CommRing R]

private noncomputable def fin2Pair (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem fin2Pair_apply (a b : ℕ) : fin2Pair a b 0 = a ∧ fin2Pair a b 1 = b := by
  simp [fin2Pair]

private theorem fin2_eq (k : Fin 2 →₀ ℕ) : k = fin2Pair (k 0) (k 1) := by
  ext i; fin_cases i <;> simp [fin2Pair]

private noncomputable def toMvPowerSeries2Fun (A : (Polynomial R)⟦X⟧) :
    MvPowerSeries (Fin 2) R :=
  fun k ↦ (coeff (k 0) A).coeff (k 1)

private theorem toMvPowerSeries2Fun_mul (A B : (Polynomial R)⟦X⟧) :
    toMvPowerSeries2Fun (A * B) = toMvPowerSeries2Fun A * toMvPowerSeries2Fun B := by
  ext k
  change (coeff (k 0) (A * B)).coeff (k 1) =
    MvPowerSeries.coeff k (toMvPowerSeries2Fun A * toMvPowerSeries2Fun B)
  rw [MvPowerSeries.coeff_mul, coeff_mul, poly_coeff_sum]
  have hL : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k 0),
      (coeff p.1 A * coeff p.2 B).coeff (k 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k 0),
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (k 1),
          (coeff p.1 A).coeff q.1 * (coeff p.2 B).coeff q.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Polynomial.coeff_mul]
  rw [hL, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun pq _ ↦ (fin2Pair pq.1.1 pq.2.1, fin2Pair pq.1.2 pq.2.2))
    (fun pq hpq ↦ ?_) (fun pq₁ _ pq₂ _ h ↦ ?_) (fun d hd ↦ ?_) (fun pq _ ↦ ?_)
  · have hpq1 : pq.1.1 + pq.1.2 = k 0 :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hpq).1
    have hpq2 : pq.2.1 + pq.2.2 = k 1 :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hpq).2
    refine Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_
    ext i; fin_cases i <;> simp [fin2Pair, hpq1, hpq2]
  · have h1 := Prod.ext_iff.mp h
    have e0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1.1
    have e1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1.1
    have f0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1.2
    have f1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1.2
    simp only [fin2Pair_apply] at e0 e1 f0 f1
    ext <;> simp [e0, e1, f0, f1]
  · have hd' : d.1 + d.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    refine ⟨((d.1 0, d.2 0), (d.1 1, d.2 1)), ?_, ?_⟩
    · refine Finset.mem_product.mpr
        ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
          Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_⟩
      · rw [← Finsupp.add_apply, hd']
      · rw [← Finsupp.add_apply, hd']
    · exact Prod.ext (fin2_eq d.1).symm (fin2_eq d.2).symm
  · change (coeff pq.1.1 A).coeff pq.2.1 * (coeff pq.1.2 B).coeff pq.2.2 =
      (coeff (fin2Pair pq.1.1 pq.2.1 0) A).coeff (fin2Pair pq.1.1 pq.2.1 1) *
        (coeff (fin2Pair pq.1.2 pq.2.2 0) B).coeff (fin2Pair pq.1.2 pq.2.2 1)
    simp only [fin2Pair_apply]

private theorem toMvPowerSeries2Fun_C_C (r : R) :
    toMvPowerSeries2Fun (C (Polynomial.C r)) = MvPowerSeries.C r := by
  ext k
  change (coeff (k 0) (C (Polynomial.C r))).coeff (k 1) =
    MvPowerSeries.coeff k (MvPowerSeries.C r)
  rw [PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 0 := by simp [hk]
    rw [Polynomial.coeff_C]; simp [h1]
  · have h1 : k 1 ≠ 0 := fun h ↦ hk (by rw [fin2_eq k, h0, h]; simp [fin2Pair])
    rw [Polynomial.coeff_C]; simp [h1]
  · exact absurd (by simp [hk]) h0
  · simp

/-- Canonical algebra embedding `(Polynomial R)⟦X⟧ →ₐ[R] MvPowerSeries (Fin 2) R` sending
`t = X` to `X 0` and `u = C Polynomial.X` to `X 1`. -/
noncomputable def toMvPowerSeries2 : (Polynomial R)⟦X⟧ →ₐ[R] MvPowerSeries (Fin 2) R where
  toFun := toMvPowerSeries2Fun
  map_one' := by
    rw [show (1 : (Polynomial R)⟦X⟧) = C (Polynomial.C 1) by simp,
      show (1 : MvPowerSeries (Fin 2) R) = MvPowerSeries.C 1 by simp]
    exact toMvPowerSeries2Fun_C_C 1
  map_mul' := toMvPowerSeries2Fun_mul
  map_zero' := by ext k; rfl
  map_add' A B := by
    ext k
    change (coeff (k 0) (A + B)).coeff (k 1) =
      (coeff (k 0) A).coeff (k 1) + (coeff (k 0) B).coeff (k 1)
    simp
  commutes' r := by
    rw [PowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact toMvPowerSeries2Fun_C_C r

/-- Coefficient formula for `toMvPowerSeries2`. -/
@[simp]
theorem coeff_toMvPowerSeries2 (A : (Polynomial R)⟦X⟧) (k : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff k (toMvPowerSeries2 A) = (coeff (k 0) A).coeff (k 1) := by
  rfl

/-- `toMvPowerSeries2` maps the series variable `t = X` to `MvPowerSeries.X 0`. -/
theorem toMvPowerSeries2_X :
    toMvPowerSeries2 (X : (Polynomial R)⟦X⟧) = MvPowerSeries.X 0 := by
  ext k
  rw [coeff_toMvPowerSeries2, MvPowerSeries.coeff_X, coeff_X]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 0 := by simp [hk]
    rw [Polynomial.coeff_one]; simp [h1]
  · have h1 : k 1 ≠ 0 := fun h ↦ hk (by rw [fin2_eq k, h0, h]; simp [fin2Pair])
    rw [Polynomial.coeff_one]; simp [h1]
  · exact absurd (by simp [hk]) h0
  · simp

/-- `toMvPowerSeries2` maps the polynomial variable `u = C Polynomial.X` to
`MvPowerSeries.X 1`. -/
theorem toMvPowerSeries2_C_X :
    toMvPowerSeries2 (C (Polynomial.X : Polynomial R)) = MvPowerSeries.X 1 := by
  ext k
  rw [coeff_toMvPowerSeries2, MvPowerSeries.coeff_X, coeff_C]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 1 := by simp [hk]
    rw [Polynomial.coeff_X]; simp [h1]
  · have h1 : k 1 ≠ 1 := fun h ↦ hk (by rw [fin2_eq k, h0, h]; simp [fin2Pair])
    rw [Polynomial.coeff_X]; simp [Ne.symm h1]
  · exact absurd (by simp [hk]) h0
  · simp

/-- `toMvPowerSeries2` is injective. -/
theorem toMvPowerSeries2_injective : Function.Injective (toMvPowerSeries2 (R := R)) := by
  intro A B h; ext n j
  have hkj := congrArg (MvPowerSeries.coeff (fin2Pair n j)) h
  simpa [coeff_toMvPowerSeries2, (fin2Pair_apply n j).1, (fin2Pair_apply n j).2] using hkj

private noncomputable def fin3Triple (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem fin3Triple_apply (a b c : ℕ) :
    fin3Triple a b c 0 = a ∧ fin3Triple a b c 1 = b ∧ fin3Triple a b c 2 = c := by
  simp [fin3Triple]

private theorem fin3_eq (k : Fin 3 →₀ ℕ) : k = fin3Triple (k 0) (k 1) (k 2) := by
  ext i; fin_cases i <;> simp [fin3Triple]

private noncomputable def toMvPowerSeries3Fun (A : (Polynomial (Polynomial R))⟦X⟧) :
    MvPowerSeries (Fin 3) R :=
  fun k ↦ ((coeff (k 0) A).coeff (k 2)).coeff (k 1)

private theorem toMvPowerSeries3Fun_mul (A B : (Polynomial (Polynomial R))⟦X⟧) :
    toMvPowerSeries3Fun (A * B) = toMvPowerSeries3Fun A * toMvPowerSeries3Fun B := by
  ext k
  change ((coeff (k 0) (A * B)).coeff (k 2)).coeff (k 1) =
    MvPowerSeries.coeff k (toMvPowerSeries3Fun A * toMvPowerSeries3Fun B)
  rw [MvPowerSeries.coeff_mul, coeff_mul, poly_coeff_sum, poly_coeff_sum]
  have hL : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k 0),
      ((coeff p.1 A * coeff p.2 B).coeff (k 2)).coeff (k 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k 0),
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (k 2),
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal (k 1),
            ((coeff p.1 A).coeff q.1).coeff r.1 * ((coeff p.2 B).coeff q.2).coeff r.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Polynomial.coeff_mul, poly_coeff_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Polynomial.coeff_mul]
  rw [hL]; simp_rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun pqr _ ↦ (fin3Triple pqr.1.1 pqr.2.2.1 pqr.2.1.1,
      fin3Triple pqr.1.2 pqr.2.2.2 pqr.2.1.2))
    (fun pqr hpqr ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun d hd ↦ ?_) (fun pqr _ ↦ ?_)
  · have hpqr' := Finset.mem_product.mp hpqr
    have h1 : pqr.1.1 + pqr.1.2 = k 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpqr'.1
    have hpqr2 := Finset.mem_product.mp hpqr'.2
    have h2 : pqr.2.1.1 + pqr.2.1.2 = k 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpqr2.1
    have h3 : pqr.2.2.1 + pqr.2.2.2 = k 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpqr2.2
    refine Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_
    ext i; fin_cases i <;> simp [fin3Triple, h1, h2, h3]
  · have h1 := Prod.ext_iff.mp h
    have e0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h1.1
    have e1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h1.1
    have e2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h1.1
    have f0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h1.2
    have f1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h1.2
    have f2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h1.2
    simp only [fin3Triple_apply] at e0 e1 e2 f0 f1 f2
    ext <;> simp [e0, e1, e2, f0, f1, f2]
  · have hd' : d.1 + d.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    refine ⟨((d.1 0, d.2 0), ((d.1 2, d.2 2), (d.1 1, d.2 1))), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
        Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
          Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_⟩⟩
      · rw [← Finsupp.add_apply, hd']
      · rw [← Finsupp.add_apply, hd']
      · rw [← Finsupp.add_apply, hd']
    · exact Prod.ext (fin3_eq d.1).symm (fin3_eq d.2).symm
  · change ((coeff pqr.1.1 A).coeff pqr.2.1.1).coeff pqr.2.2.1 *
        ((coeff pqr.1.2 B).coeff pqr.2.1.2).coeff pqr.2.2.2 =
      ((coeff (fin3Triple pqr.1.1 pqr.2.2.1 pqr.2.1.1 0) A).coeff
        (fin3Triple pqr.1.1 pqr.2.2.1 pqr.2.1.1 2)).coeff
          (fin3Triple pqr.1.1 pqr.2.2.1 pqr.2.1.1 1) *
        ((coeff (fin3Triple pqr.1.2 pqr.2.2.2 pqr.2.1.2 0) B).coeff
          (fin3Triple pqr.1.2 pqr.2.2.2 pqr.2.1.2 2)).coeff
            (fin3Triple pqr.1.2 pqr.2.2.2 pqr.2.1.2 1)
    simp only [fin3Triple_apply]

private theorem toMvPowerSeries3Fun_C_C_C (r : R) :
    toMvPowerSeries3Fun (C (Polynomial.C (Polynomial.C r))) = MvPowerSeries.C r := by
  ext k
  change ((coeff (k 0) (C (Polynomial.C (Polynomial.C r)))).coeff (k 2)).coeff (k 1) =
    MvPowerSeries.coeff k (MvPowerSeries.C r)
  rw [PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 0 := by simp [hk]
    have h2 : k 2 = 0 := by simp [hk]
    rw [Polynomial.coeff_C]; simp [h1, h2]
  · by_cases h2 : k 2 = 0
    · have h1 : k 1 ≠ 0 := fun h ↦ hk (by rw [fin3_eq k, h0, h, h2]; simp [fin3Triple])
      rw [Polynomial.coeff_C]; simp [h2, Polynomial.coeff_C, h1]
    · rw [Polynomial.coeff_C]; simp [h2]
  · exact absurd (by simp [hk]) h0
  · simp

/-- Canonical algebra embedding `(Polynomial (Polynomial R))⟦X⟧ →ₐ[R] MvPowerSeries (Fin 3) R`
sending `t = X` to `X 0`, `u = C (Polynomial.C Polynomial.X)` to `X 1`, and
`v = C Polynomial.X` to `X 2`. -/
noncomputable def toMvPowerSeries3 :
    (Polynomial (Polynomial R))⟦X⟧ →ₐ[R] MvPowerSeries (Fin 3) R where
  toFun := toMvPowerSeries3Fun
  map_one' := by
    rw [show (1 : (Polynomial (Polynomial R))⟦X⟧) = C (Polynomial.C (Polynomial.C 1)) by simp,
      show (1 : MvPowerSeries (Fin 3) R) = MvPowerSeries.C 1 by simp]
    exact toMvPowerSeries3Fun_C_C_C 1
  map_mul' := toMvPowerSeries3Fun_mul
  map_zero' := by ext k; rfl
  map_add' A B := by
    ext k
    change ((coeff (k 0) (A + B)).coeff (k 2)).coeff (k 1) =
      ((coeff (k 0) A).coeff (k 2)).coeff (k 1) + ((coeff (k 0) B).coeff (k 2)).coeff (k 1)
    simp
  commutes' r := by
    rw [PowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact toMvPowerSeries3Fun_C_C_C r

/-- Coefficient formula for `toMvPowerSeries3`. -/
@[simp]
theorem coeff_toMvPowerSeries3 (A : (Polynomial (Polynomial R))⟦X⟧) (k : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff k (toMvPowerSeries3 A) =
      ((coeff (k 0) A).coeff (k 2)).coeff (k 1) := by
  rfl

/-- `toMvPowerSeries3` maps `t = X` to `MvPowerSeries.X 0`. -/
theorem toMvPowerSeries3_X :
    toMvPowerSeries3 (X : (Polynomial (Polynomial R))⟦X⟧) = MvPowerSeries.X 0 := by
  ext k
  rw [coeff_toMvPowerSeries3, MvPowerSeries.coeff_X, coeff_X]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 0 := by simp [hk]
    have h2 : k 2 = 0 := by simp [hk]
    rw [Polynomial.coeff_one]; simp [h1, h2]
  · by_cases h2 : k 2 = 0
    · have h1 : k 1 ≠ 0 := fun h ↦ hk (by rw [fin3_eq k, h0, h, h2]; simp [fin3Triple])
      rw [Polynomial.coeff_one]; simp [h2, Polynomial.coeff_one, h1]
    · rw [Polynomial.coeff_one]; simp [h2]
  · exact absurd (by simp [hk]) h0
  · simp

/-- `toMvPowerSeries3` maps `u = C (Polynomial.C Polynomial.X)` to `MvPowerSeries.X 1`. -/
theorem toMvPowerSeries3_C_C_X :
    toMvPowerSeries3 (C (Polynomial.C (Polynomial.X : Polynomial R))) = MvPowerSeries.X 1 := by
  ext k
  rw [coeff_toMvPowerSeries3, MvPowerSeries.coeff_X, coeff_C]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 1 := by simp [hk]
    have h2 : k 2 = 0 := by simp [hk]
    rw [Polynomial.coeff_C]; simp [h1, h2]
  · by_cases h2 : k 2 = 0
    · have h1 : k 1 ≠ 1 := fun h ↦ hk (by rw [fin3_eq k, h0, h, h2]; simp [fin3Triple])
      rw [Polynomial.coeff_C]; simp [h2, Polynomial.coeff_X, Ne.symm h1]
    · rw [Polynomial.coeff_C]; simp [h2]
  · exact absurd (by simp [hk]) h0
  · simp

/-- `toMvPowerSeries3` maps `v = C Polynomial.X` to `MvPowerSeries.X 2`. -/
theorem toMvPowerSeries3_C_X :
    toMvPowerSeries3 (C (Polynomial.X : Polynomial (Polynomial R))) = MvPowerSeries.X 2 := by
  ext k
  rw [coeff_toMvPowerSeries3, MvPowerSeries.coeff_X, coeff_C]
  split_ifs with h0 hk hk
  · have h1 : k 1 = 0 := by simp [hk]
    have h2 : k 2 = 1 := by simp [hk]
    rw [Polynomial.coeff_X]; simp [h1, h2]
  · by_cases h2 : k 2 = 1
    · have h1 : k 1 ≠ 0 := fun h ↦ hk (by rw [fin3_eq k, h0, h, h2]; simp [fin3Triple])
      rw [Polynomial.coeff_X]; simp [h2, Polynomial.coeff_one, h1]
    · rw [Polynomial.coeff_X]; simp [Ne.symm h2]
  · exact absurd (by simp [hk]) h0
  · simp

/-- `toMvPowerSeries3` is injective. -/
theorem toMvPowerSeries3_injective : Function.Injective (toMvPowerSeries3 (R := R)) := by
  intro A B h; ext n m j
  have hkj := congrArg (MvPowerSeries.coeff (fin3Triple n j m)) h
  have hacc := fin3Triple_apply n j m
  simpa [coeff_toMvPowerSeries3, hacc.1, hacc.2.1, hacc.2.2] using hkj

end MvBridge

/-! ### 2. Section 3 kernel for `I(201, 210)` -/

section Kernel201_210

/-- The kernel root $U(t) = \frac{1 - \sqrt{1 - 8t}}{2t} \in \mathbb{Q}\llbracket t\rrbracket$
for the class $\mathcal{I}(201, 210)$. -/
noncomputable def kernelU201_210 : ℚ⟦X⟧ :=
  mk fun n ↦ -(1 / 2 : ℚ) * coeff (n + 1) (posSqrt (1 - 8 * X))

/-- Unfolding lemma for `kernelU201_210`. -/
theorem kernelU201_210_def :
    kernelU201_210 = mk fun n ↦ -(1 / 2 : ℚ) * coeff (n + 1) (posSqrt (1 - 8 * X)) := by
  rfl

/-- Coefficient formula for `kernelU201_210`. -/
theorem coeff_kernelU201_210 (n : ℕ) :
    coeff n kernelU201_210 = -(1 / 2 : ℚ) * coeff (n + 1) (posSqrt (1 - 8 * X)) := by
  rw [kernelU201_210_def, coeff_mk]

/-- Key identity `2 * X * U = 1 - posSqrt (1 - 8 * X)`. -/
theorem two_mul_X_mul_kernelU201_210 :
    2 * X * kernelU201_210 = 1 - posSqrt (1 - 8 * X) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [show (2 : ℚ⟦X⟧) = C 2 from rfl, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_kernelU201_210, map_sub, coeff_one,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)), zero_sub]
    ring

/-- The constant coefficient of `kernelU201_210` is `2`. -/
@[simp]
theorem constantCoeff_kernelU201_210 : constantCoeff kernelU201_210 = 2 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_kernelU201_210, coeff_one_posSqrt]
  norm_num [invOf_eq_inv]

/-- Quadratic equation satisfied by `kernelU201_210`: `X * U^2 - U + 2 = 0`. -/
theorem kernelU201_210_quadratic :
    X * kernelU201_210 ^ 2 - kernelU201_210 + 2 = 0 := by
  have hS : posSqrt (1 - 8 * X : ℚ⟦X⟧) ^ 2 = 1 - 8 * X := posSqrt_sq (by simp)
  have h2U := two_mul_X_mul_kernelU201_210
  have h4X : 4 * X * (X * kernelU201_210 ^ 2 - kernelU201_210 + 2) = 0 := by
    calc
      4 * X * (X * kernelU201_210 ^ 2 - kernelU201_210 + 2)
          = (2 * X * kernelU201_210) ^ 2 - 2 * (2 * X * kernelU201_210) + 8 * X := by ring
      _ = (1 - posSqrt (1 - 8 * X)) ^ 2 - 2 * (1 - posSqrt (1 - 8 * X)) + 8 * X := by rw [h2U]
      _ = posSqrt (1 - 8 * X) ^ 2 - 1 + 8 * X := by ring
      _ = 0 := by rw [hS]; ring
  have hne : (4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h0; have h1 := congrArg (coeff 1) h0; simp at h1
  exact (mul_eq_zero.mp h4X).resolve_left hne

/-- Solving the kernel system `A₁ = X * A₂ + 1` and `A₂ = X * kernelU201_210 * A₁ + 1` yields
`(4 * X^2 - 4 * X + 2) * A₁ = 2 - X - X * posSqrt (1 - 8 * X)` and the inverted closed form. -/
theorem solve_201_210_kernel {A₁ A₂ : ℚ⟦X⟧} (h₁ : A₁ = X * A₂ + 1)
    (h₂ : A₂ = X * kernelU201_210 * A₁ + 1) :
    (4 * X ^ 2 - 4 * X + 2) * A₁ = 2 - X - X * posSqrt (1 - 8 * X) ∧
      A₁ = (2 - X - X * posSqrt (1 - 8 * X)) * (4 * X ^ 2 - 4 * X + 2)⁻¹ := by
  set S : ℚ⟦X⟧ := posSqrt (1 - 8 * X)
  have hS : S ^ 2 = 1 - 8 * X := posSqrt_sq (by simp)
  have h2U : 2 * X * kernelU201_210 = 1 - S := two_mul_X_mul_kernelU201_210
  have hlin : (1 - X ^ 2 * kernelU201_210) * A₁ = X + 1 := by linear_combination h₁ + X * h₂
  have hS_lin : ((2 - X) + X * S) * A₁ = 2 * (X + 1) := by
    calc
      ((2 - X) + X * S) * A₁ = (2 - X * (1 - S)) * A₁ := by ring
      _ = (2 - X * (2 * X * kernelU201_210)) * A₁ := by rw [h2U]
      _ = 2 * ((1 - X ^ 2 * kernelU201_210) * A₁) := by ring
      _ = 2 * (X + 1) := by rw [hlin]
  have hconj : ((2 - X) - X * S) * ((2 - X) + X * S) =
      2 * (X + 1) * (4 * X ^ 2 - 4 * X + 2) := by
    calc
      ((2 - X) - X * S) * ((2 - X) + X * S) = (2 - X) ^ 2 - X ^ 2 * S ^ 2 := by ring
      _ = (2 - X) ^ 2 - X ^ 2 * (1 - 8 * X) := by rw [hS]
      _ = 2 * (X + 1) * (4 * X ^ 2 - 4 * X + 2) := by ring
  have hmul : 2 * (X + 1) * ((4 * X ^ 2 - 4 * X + 2) * A₁) =
      2 * (X + 1) * (2 - X - X * S) := by
    calc
      2 * (X + 1) * ((4 * X ^ 2 - 4 * X + 2) * A₁)
          = (2 * (X + 1) * (4 * X ^ 2 - 4 * X + 2)) * A₁ := by ring
      _ = ((2 - X) - X * S) * (((2 - X) + X * S) * A₁) := by rw [← hconj]; ring
      _ = ((2 - X) - X * S) * (2 * (X + 1)) := by rw [hS_lin]
      _ = 2 * (X + 1) * (2 - X - X * S) := by ring
  have hne : (2 * (X + 1) : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have h0' := congrArg constantCoeff h0
    simp only [map_mul, map_add, constantCoeff_X, constantCoeff_one, map_ofNat, zero_add, mul_one,
      map_zero] at h0'
    norm_num at h0'
  have hprod : (4 * X ^ 2 - 4 * X + 2) * A₁ = 2 - X - X * S := mul_left_cancel₀ hne hmul
  refine ⟨hprod, ?_⟩
  have hden_ne : constantCoeff (4 * X ^ 2 - 4 * X + 2 : ℚ⟦X⟧) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, constantCoeff_X, map_ofNat]; norm_num
  calc
    A₁ = (4 * X ^ 2 - 4 * X + 2) * A₁ * (4 * X ^ 2 - 4 * X + 2)⁻¹ := by
      rw [mul_right_comm, PowerSeries.mul_inv_cancel _ hden_ne, one_mul]
    _ = (2 - X - X * S) * (4 * X ^ 2 - 4 * X + 2)⁻¹ := by rw [hprod]

end Kernel201_210

/-! ### 3. Section 4.2 kernels `V(t, u)` and `U(t)` for `I(010, 102)` -/

section Kernel010_102

/-- Local invertibility of `2` in `Polynomial ℚ` for `PowerSeries.posSqrt`. -/
noncomputable local instance instInvertibleTwoPoly : Invertible (2 : Polynomial ℚ) :=
  ⟨Polynomial.C (1 / 2),
    by rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num,
    by rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num⟩

private theorem X_mul_mk_succ {R : Type*} [Semiring R] {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    X * mk (fun n ↦ coeff (n + 1) f) = f := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, hf]
  | succ n => rw [coeff_succ_X_mul, coeff_mk]

private theorem coeff_one_C_mul_X_pow {S : Type*} [Semiring S] (a : S) {k : ℕ} (hk : k ≠ 1) :
    coeff 1 (C a * X ^ k) = 0 := by
  rw [coeff_C_mul_X_pow]; split_ifs with h
  · exact absurd h.symm hk
  · rfl

private theorem coeff_one_C_mul_X {S : Type*} [Semiring S] (a : S) :
    coeff 1 (C a * X) = a := by
  rw [← pow_one (X : S⟦X⟧), coeff_C_mul_X_pow]; simp

/-- Discriminant of the quadratic kernel `K₁(t, u, v) = 0` for `I(010, 102)` in
`(Polynomial ℚ)⟦X⟧`. -/
noncomputable def discV010_102 : (Polynomial ℚ)⟦X⟧ :=
  1 - C (2 * Polynomial.X + 4) * X + C (Polynomial.X ^ 2 + 4 * Polynomial.X + 6) * X ^ 2 -
    C (2 * Polynomial.X + 4) * X ^ 3 + C (1 - 4 * Polynomial.X ^ 2) * X ^ 4 +
    C (4 * Polynomial.X ^ 2) * X ^ 5

/-- Unfolding lemma for `discV010_102`. -/
theorem discV010_102_def :
    discV010_102 =
      1 - C (2 * Polynomial.X + 4) * X + C (Polynomial.X ^ 2 + 4 * Polynomial.X + 6) * X ^ 2 -
        C (2 * Polynomial.X + 4) * X ^ 3 + C (1 - 4 * Polynomial.X ^ 2) * X ^ 4 +
        C (4 * Polynomial.X ^ 2) * X ^ 5 := by
  rfl

/-- The constant coefficient of `discV010_102` is `1`. -/
@[simp]
theorem constantCoeff_discV010_102 : constantCoeff discV010_102 = 1 := by
  rw [discV010_102_def]; simp

/-- The quadratic kernel root $V(t, u) \in (\mathbb{Q}[u])\llbracket t\rrbracket$ cancelling
$K_1(t, u, v)$. -/
noncomputable def kernelV010_102 : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (-1 / 2 : ℚ)) *
    mk (fun n ↦ coeff (n + 1) (X ^ 2 + X * C Polynomial.X - 1 + posSqrt discV010_102)) *
    invOfUnit (1 - X - X ^ 2 * C Polynomial.X) 1

/-- Unfolding lemma for `kernelV010_102`. -/
theorem kernelV010_102_def :
    kernelV010_102 =
      C (Polynomial.C (-1 / 2 : ℚ)) *
        mk (fun n ↦ coeff (n + 1) (X ^ 2 + X * C Polynomial.X - 1 + posSqrt discV010_102)) *
        invOfUnit (1 - X - X ^ 2 * C Polynomial.X) 1 := by
  rfl

private theorem coeff_one_discV010_102 :
    coeff 1 discV010_102 = -(2 * Polynomial.X + 4) := by
  rw [discV010_102_def]
  simp only [LinearMap.map_add, LinearMap.map_sub]
  rw [show coeff 1 (1 : (Polynomial ℚ)⟦X⟧) = 0 by simp, coeff_one_C_mul_X,
    coeff_one_C_mul_X_pow _ (by decide), coeff_one_C_mul_X_pow _ (by decide),
    coeff_one_C_mul_X_pow _ (by decide), coeff_one_C_mul_X_pow _ (by decide)]
  ring

/-- The constant coefficient of `kernelV010_102` is `1`. -/
@[simp]
theorem constantCoeff_kernelV010_102 : constantCoeff kernelV010_102 = 1 := by
  rw [kernelV010_102_def, map_mul, map_mul, constantCoeff_invOfUnit, inv_one, Units.val_one,
    mul_one, constantCoeff_C, ← coeff_zero_eq_constantCoeff, coeff_mk, LinearMap.map_add,
    LinearMap.map_sub, LinearMap.map_add, mul_comm X (C Polynomial.X),
    coeff_one_C_mul_X, show coeff 1 (X ^ 2 : (Polynomial ℚ)⟦X⟧) = 0 by simp [coeff_X_pow],
    show coeff 1 (1 : (Polynomial ℚ)⟦X⟧) = 0 by simp, coeff_one_posSqrt, coeff_one_discV010_102]
  have h2 : (⅟(2 : Polynomial ℚ)) = Polynomial.C (1 / 2) := by
    have : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num
    exact (invOf_eq_right_inv this).symm
  have hC24 : (2 * Polynomial.X + 4 : Polynomial ℚ) =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 4 := by
    rw [← map_ofNat Polynomial.C 2, ← map_ofNat Polynomial.C 4]
  have hhalf : Polynomial.C (1 / 2 : ℚ) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) =
      Polynomial.X + Polynomial.C 2 := by
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]; norm_num
  rw [h2, hC24, zero_add, sub_zero, mul_neg, hhalf]
  rw [show Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X + -(Polynomial.X + Polynomial.C 2)) =
      -(Polynomial.C (-1 / 2 : ℚ) * Polynomial.C 2) by ring, ← Polynomial.C_mul]
  norm_num

/-- Quadratic equation satisfied by `kernelV010_102`:
`(t^3 u + t^2 - t) V^2 + (-t^2 - t u + 1) V - t^2 u + t u + t - 1 = 0`. -/
theorem kernelV010_102_eq_zero :
    (X ^ 3 * C Polynomial.X + X ^ 2 - X) * kernelV010_102 ^ 2 +
      (-X ^ 2 - X * C Polynomial.X + 1) * kernelV010_102 +
      (-X ^ 2 * C Polynomial.X + X * C Polynomial.X + X - 1) = 0 := by
  set u : (Polynomial ℚ)⟦X⟧ := C Polynomial.X
  set S : (Polynomial ℚ)⟦X⟧ := posSqrt discV010_102
  set A : (Polynomial ℚ)⟦X⟧ := X ^ 3 * u + X ^ 2 - X
  set B : (Polynomial ℚ)⟦X⟧ := -X ^ 2 - X * u + 1
  set C₀ : (Polynomial ℚ)⟦X⟧ := -X ^ 2 * u + X * u + X - 1
  set num : (Polynomial ℚ)⟦X⟧ := X ^ 2 + X * u - 1 + S
  set den : (Polynomial ℚ)⟦X⟧ := 1 - X - X ^ 2 * u
  have hnum0 : constantCoeff num = 0 := by dsimp only [num]; simp [S]
  have hden1 : constantCoeff den = 1 := by dsimp only [den]; simp
  have hA : A = -X * den := by dsimp only [A, den]; ring
  have h2AV_add_B : 2 * A * kernelV010_102 + B = S := by
    have hXshift := X_mul_mk_succ hnum0
    have hinv : den * invOfUnit den 1 = 1 := mul_invOfUnit den 1 (by simpa using hden1)
    have hc : (2 : (Polynomial ℚ)⟦X⟧) * C (Polynomial.C (-1 / 2 : ℚ)) = -1 := by
      rw [← map_ofNat (C.comp Polynomial.C) 2, RingHom.comp_apply, ← map_mul, ← map_mul]
      norm_num
    calc
      2 * A * kernelV010_102 + B
          = -(2 * C (Polynomial.C (-1 / 2 : ℚ))) * (X * mk fun n ↦ coeff (n + 1) num) *
              (den * invOfUnit den 1) + B := by
            rw [kernelV010_102_def, hA]; ring
      _ = -(-1) * num * 1 + B := by rw [hc, hXshift, hinv]
      _ = S := by dsimp only [num, B]; ring
  have hdisc : B ^ 2 - 4 * A * C₀ = discV010_102 := by
    have hC2x : C (2 * Polynomial.X + 4 : Polynomial ℚ) = 2 * u + 4 := by
      simp [map_add, map_mul, map_ofNat, u]
    have hC3 : C (Polynomial.X ^ 2 + 4 * Polynomial.X + 6 : Polynomial ℚ) =
        u ^ 2 + 4 * u + 6 := by simp [map_add, map_mul, map_pow, map_ofNat, u]
    have hC4 : C (1 - 4 * Polynomial.X ^ 2 : Polynomial ℚ) = 1 - 4 * u ^ 2 := by
      simp [map_sub, map_one, map_mul, map_pow, map_ofNat, u]
    have hC5 : C (4 * Polynomial.X ^ 2 : Polynomial ℚ) = 4 * u ^ 2 := by
      simp [map_mul, map_pow, map_ofNat, u]
    rw [discV010_102_def, hC2x, hC3, hC4, hC5]; dsimp only [A, B, C₀]; ring
  have hS2 : S ^ 2 = discV010_102 := posSqrt_sq constantCoeff_discV010_102
  have h4A : 4 * A * (A * kernelV010_102 ^ 2 + B * kernelV010_102 + C₀) = 0 := by
    calc
      4 * A * (A * kernelV010_102 ^ 2 + B * kernelV010_102 + C₀)
          = (2 * A * kernelV010_102 + B) ^ 2 - (B ^ 2 - 4 * A * C₀) := by ring
      _ = S ^ 2 - discV010_102 := by rw [h2AV_add_B, hdisc]
      _ = 0 := by rw [hS2, sub_self]
  have hAne : (4 * A : (Polynomial ℚ)⟦X⟧) ≠ 0 := by
    intro h0
    have hc1 := congrArg (coeff 1) h0
    rw [show (4 * A : (Polynomial ℚ)⟦X⟧) = C (4 * Polynomial.X) * X ^ 3 + C 4 * X ^ 2 - C 4 * X by
      dsimp only [A, u]; simp only [map_mul, map_ofNat]; ring] at hc1
    rw [LinearMap.map_sub, LinearMap.map_add, coeff_one_C_mul_X_pow _ (by decide),
      coeff_one_C_mul_X_pow _ (by decide), coeff_one_C_mul_X] at hc1
    simp only [zero_add, zero_sub] at hc1
    have h0' := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hc1
    simp at h0'
  exact (mul_eq_zero.mp h4A).resolve_left hAne

/-- Recursive coefficient sequence of the cubic kernel root `kernelU010_102 : ℚ⟦X⟧`. -/
noncomputable def kernelU010_102Coeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (if n = 0 then -1 else if n = 1 then 1 else 0) +
      (if _ : 2 ≤ n then kernelU010_102Coeff (n - 2) else 0) -
      2 * (if _ : 1 ≤ n then kernelU010_102Coeff (n - 1) else 0) +
      2 * ∑ i ∈ (Finset.range (n + 1)).attach,
        kernelU010_102Coeff i.1 * kernelU010_102Coeff (n - i.1) -
      (if _ : 1 ≤ n then
        ∑ i ∈ (Finset.range n).attach, ∑ j ∈ (Finset.range (n - i.1)).attach,
          kernelU010_102Coeff i.1 * kernelU010_102Coeff j.1 *
            kernelU010_102Coeff (n - 1 - i.1 - j.1)
      else 0)
termination_by n => n
decreasing_by
  all_goals
    try have hi := Finset.mem_range.mp i.2
    try have hj := Finset.mem_range.mp j.2
    omega

/-- The cubic kernel root $U(t) \in \mathbb{Q}\llbracket t\rrbracket$ cancelling
$K_2(t, u, V(t, u))$. -/
noncomputable def kernelU010_102 : ℚ⟦X⟧ :=
  mk kernelU010_102Coeff

/-- Unfolding lemma for `kernelU010_102`. -/
theorem kernelU010_102_def : kernelU010_102 = mk kernelU010_102Coeff := by rfl

/-- Coefficient extraction for `kernelU010_102`. -/
theorem coeff_kernelU010_102 (n : ℕ) : coeff n kernelU010_102 = kernelU010_102Coeff n := by
  rw [kernelU010_102_def, coeff_mk]

/-- The constant coefficient of `kernelU010_102` is `1`. -/
@[simp]
theorem constantCoeff_kernelU010_102 : constantCoeff kernelU010_102 = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_kernelU010_102, kernelU010_102Coeff]

private theorem kernelU010_102_rec_eq :
    kernelU010_102 =
      1 - X + X ^ 2 + (X ^ 3 - 2 * X ^ 2) * kernelU010_102 +
        2 * X * kernelU010_102 ^ 2 - X ^ 2 * kernelU010_102 ^ 3 := by
  ext m
  cases m with
  | zero => simp [constantCoeff_kernelU010_102]
  | succ n =>
    rw [coeff_kernelU010_102, kernelU010_102Coeff]
    have hsum1 : (∑ i ∈ (Finset.range (n + 1)).attach,
        kernelU010_102Coeff i.1 * kernelU010_102Coeff (n - i.1)) =
        ∑ i ∈ Finset.range (n + 1), kernelU010_102Coeff i * kernelU010_102Coeff (n - i) :=
      Finset.sum_attach (Finset.range (n + 1)) fun i ↦
        kernelU010_102Coeff i * kernelU010_102Coeff (n - i)
    have hsum2 : (∑ i ∈ (Finset.range n).attach, ∑ j ∈ (Finset.range (n - i.1)).attach,
        kernelU010_102Coeff i.1 * kernelU010_102Coeff j.1 *
          kernelU010_102Coeff (n - 1 - i.1 - j.1)) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i),
          kernelU010_102Coeff i * kernelU010_102Coeff j *
            kernelU010_102Coeff (n - 1 - i - j) := by
      trans ∑ i ∈ (Finset.range n).attach, ∑ j ∈ Finset.range (n - i.1),
          kernelU010_102Coeff i.1 * kernelU010_102Coeff j *
            kernelU010_102Coeff (n - 1 - i.1 - j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_attach (Finset.range (n - i.1)) fun j ↦
          kernelU010_102Coeff i.1 * kernelU010_102Coeff j *
            kernelU010_102Coeff (n - 1 - i.1 - j)
      · exact Finset.sum_attach (Finset.range n) fun i ↦ ∑ j ∈ Finset.range (n - i),
          kernelU010_102Coeff i * kernelU010_102Coeff j * kernelU010_102Coeff (n - 1 - i - j)
    rw [hsum1, hsum2]
    have hconst : coeff (n + 1) (1 - X + X ^ 2 : ℚ⟦X⟧) =
        if n = 0 then -1 else if n = 1 then 1 else 0 := by
      simp only [LinearMap.map_add, LinearMap.map_sub, coeff_one, Nat.succ_ne_zero, ite_false,
        coeff_X, coeff_X_pow]
      rcases n with _ | _ | n <;> norm_num
    have hX3 : coeff (n + 1) (X ^ 3 * kernelU010_102) =
        if 2 ≤ n then coeff (n - 2) kernelU010_102 else 0 := by
      rw [mul_comm, coeff_mul_X_pow']
      by_cases h2 : 2 ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 3 ≤ n + 1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), show n + 1 - 3 = n - 2 by omega]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h2 (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    have hX2U : coeff (n + 1) (2 * X ^ 2 * kernelU010_102) =
        2 * if 1 ≤ n then coeff (n - 1) kernelU010_102 else 0 := by
      rw [show (2 : ℚ⟦X⟧) = C 2 from rfl, mul_assoc, coeff_C_mul,
        mul_comm (X ^ 2) kernelU010_102, coeff_mul_X_pow']
      congr 1
      by_cases h1 : 1 ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ n + 1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), show n + 1 - 2 = n - 1 by omega]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h1 (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    have hXU2 : coeff (n + 1) (2 * X * kernelU010_102 ^ 2) =
        2 * ∑ i ∈ Finset.range (n + 1),
          coeff i kernelU010_102 * coeff (n - i) kernelU010_102 := by
      rw [show (2 : ℚ⟦X⟧) = C 2 from rfl, mul_assoc, coeff_C_mul, coeff_succ_X_mul, sq, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hX2U3 : coeff (n + 1) (X ^ 2 * kernelU010_102 ^ 3) =
        if 1 ≤ n then
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i),
            coeff i kernelU010_102 * coeff j kernelU010_102 *
              coeff (n - 1 - i - j) kernelU010_102
        else 0 := by
      rw [mul_comm, coeff_mul_X_pow']
      by_cases h1 : 1 ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ n + 1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), show n + 1 - 2 = n - 1 by omega, pow_succ',
          coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
          show n - 1 + 1 = n by omega]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
          Nat.succ_eq_add_one, show n - 1 - i + 1 = n - i by omega]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h1 (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    have hlin : coeff (n + 1)
        (1 - X + X ^ 2 + (X ^ 3 - 2 * X ^ 2) * kernelU010_102 +
          2 * X * kernelU010_102 ^ 2 - X ^ 2 * kernelU010_102 ^ 3) =
        coeff (n + 1) (1 - X + X ^ 2) + coeff (n + 1) (X ^ 3 * kernelU010_102) -
          coeff (n + 1) (2 * X ^ 2 * kernelU010_102) +
          coeff (n + 1) (2 * X * kernelU010_102 ^ 2) -
          coeff (n + 1) (X ^ 2 * kernelU010_102 ^ 3) := by
      have hexp : 1 - X + X ^ 2 + (X ^ 3 - 2 * X ^ 2) * kernelU010_102 +
          2 * X * kernelU010_102 ^ 2 - X ^ 2 * kernelU010_102 ^ 3 =
          (1 - X + X ^ 2) + X ^ 3 * kernelU010_102 - 2 * X ^ 2 * kernelU010_102 +
          2 * X * kernelU010_102 ^ 2 - X ^ 2 * kernelU010_102 ^ 3 := by ring
      rw [hexp]; simp only [LinearMap.map_sub, LinearMap.map_add]
    rw [hlin, hconst, hX3, hX2U, hXU2, hX2U3]
    simp_rw [coeff_kernelU010_102]; rfl

/-- Cubic equation satisfied by `kernelU010_102`:
`t^2 U^3 - 2 t U^2 + (-t^3 + 2 t^2 + 1) U - t^2 + t - 1 = 0`. -/
theorem kernelU010_102_eq_zero :
    X ^ 2 * kernelU010_102 ^ 3 - 2 * X * kernelU010_102 ^ 2 +
      (-X ^ 3 + 2 * X ^ 2 + 1) * kernelU010_102 - X ^ 2 + X - 1 = 0 := by
  linear_combination kernelU010_102_rec_eq

/-- The key kernel relation `V(t, U(t)) * (1 - t U(t)) = 1 - t`. -/
theorem kernelV_eval_kernelU_mul :
    evalPolySeries kernelU010_102 kernelV010_102 * (1 - X * kernelU010_102) = 1 - X := by
  set U : ℚ⟦X⟧ := kernelU010_102
  set V₁ : ℚ⟦X⟧ := evalPolySeries U kernelV010_102
  set A : ℚ⟦X⟧ := X ^ 3 * U + X ^ 2 - X
  set B : ℚ⟦X⟧ := -X ^ 2 - X * U + 1
  set C₀ : ℚ⟦X⟧ := -X ^ 2 * U + X * U + X - 1
  have hV₁ : A * V₁ ^ 2 + B * V₁ + C₀ = 0 := by
    have hev := congrArg (evalPolySeries U) kernelV010_102_eq_zero
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, evalPolySeries_X,
      evalPolySeries_C, Polynomial.aeval_X, map_zero] at hev
    exact hev
  set V₀ : ℚ⟦X⟧ := (1 - X) * (1 - X * U)⁻¹
  have hden0 : constantCoeff (1 - X * U) ≠ 0 := by simp
  have hV₀_mul : V₀ * (1 - X * U) = 1 - X := by
    dsimp only [V₀]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hden0, mul_one]
  have hV₀_sq : (1 - X * U) ^ 2 * (A * V₀ ^ 2 + B * V₀ + C₀) = 0 := by
    calc
      (1 - X * U) ^ 2 * (A * V₀ ^ 2 + B * V₀ + C₀)
          = A * (V₀ * (1 - X * U)) ^ 2 + B * (V₀ * (1 - X * U)) * (1 - X * U) +
              C₀ * (1 - X * U) ^ 2 := by ring
      _ = A * (1 - X) ^ 2 + B * (1 - X) * (1 - X * U) + C₀ * (1 - X * U) ^ 2 := by rw [hV₀_mul]
      _ = X * (1 - X) *
            (X ^ 2 * U ^ 3 - 2 * X * U ^ 2 + (-X ^ 3 + 2 * X ^ 2 + 1) * U - X ^ 2 + X - 1) := by
        dsimp only [A, B, C₀]; ring
      _ = 0 := by rw [kernelU010_102_eq_zero, mul_zero]
  have hden_ne : (1 - X * U : ℚ⟦X⟧) ≠ 0 := fun h ↦ hden0 (by simp [h])
  have hV₀ : A * V₀ ^ 2 + B * V₀ + C₀ = 0 :=
    (mul_eq_zero.mp hV₀_sq).resolve_left (pow_ne_zero 2 hden_ne)
  have hdiff : (A * (V₁ + V₀) + B) * (V₁ - V₀) = 0 := by
    calc
      (A * (V₁ + V₀) + B) * (V₁ - V₀)
          = (A * V₁ ^ 2 + B * V₁ + C₀) - (A * V₀ ^ 2 + B * V₀ + C₀) := by ring
      _ = 0 := by rw [hV₁, hV₀, sub_zero]
  have hunit_ne : A * (V₁ + V₀) + B ≠ 0 := by
    intro h0; have h0' := congrArg constantCoeff h0; dsimp only [A, B] at h0'; simp at h0'
  have hVeq : V₁ = V₀ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hunit_ne)
  rw [hVeq]; exact hV₀_mul

end Kernel010_102

/-! ### 4. Elimination, irreducibility, and minimal polynomial -/

section EliminationAndIrreducibility

/-- Annihilating cubic polynomial for `B(t, 1, 1)` over `ℚ[X]`:
`(t^3 - 2t^2 + 2t - 1) Y^3 + (t^3 - t^2 - t) Y^2 + (-t^4 + 2t^3 - 4t^2 + t) Y - t^4`. -/
noncomputable def polyB010_102 : Polynomial (ℚ[X]) :=
  Polynomial.C (Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) *
      Polynomial.X ^ 3 +
    Polynomial.C (Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X) * Polynomial.X ^ 2 +
    Polynomial.C
        (-Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + Polynomial.X) *
      Polynomial.X +
    Polynomial.C (-Polynomial.X ^ 4)

/-- Unfolding lemma for `polyB010_102`. -/
theorem polyB010_102_def :
    polyB010_102 =
      Polynomial.C (Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) *
          Polynomial.X ^ 3 +
        Polynomial.C (Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X) * Polynomial.X ^ 2 +
        Polynomial.C
            (-Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + Polynomial.X) *
          Polynomial.X +
        Polynomial.C (-Polynomial.X ^ 4) := by
  rfl

/-- Minimal polynomial of `F(t)` over `ℚ[X]`:
`(t^5 - 3t^4 + 4t^3 - 3t^2 + t) Y^3 + (4t^4 - 8t^3 + 6t^2 - 2t) Y^2 +`
`(-t^4 + 8t^3 - 11t^2 + 6t - 1) Y - 2t^3 + 5t^2 - 4t + 1`. -/
noncomputable def polyF010_102 : Polynomial (ℚ[X]) :=
  Polynomial.C (Polynomial.X ^ 5 - 3 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 -
      3 * Polynomial.X ^ 2 + Polynomial.X) * Polynomial.X ^ 3 +
    Polynomial.C (4 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 -
      2 * Polynomial.X) * Polynomial.X ^ 2 +
    Polynomial.C (-Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 - 11 * Polynomial.X ^ 2 +
      6 * Polynomial.X - 1) * Polynomial.X +
    Polynomial.C (-2 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1)

/-- Unfolding lemma for `polyF010_102`. -/
theorem polyF010_102_def :
    polyF010_102 =
      Polynomial.C (Polynomial.X ^ 5 - 3 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 -
          3 * Polynomial.X ^ 2 + Polynomial.X) * Polynomial.X ^ 3 +
        Polynomial.C (4 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 -
          2 * Polynomial.X) * Polynomial.X ^ 2 +
        Polynomial.C (-Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 - 11 * Polynomial.X ^ 2 +
          6 * Polynomial.X - 1) * Polynomial.X +
        Polynomial.C (-2 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1) := by
  rfl

private theorem algebraMap_poly_X_eq_X :
    algebraMap (ℚ[X]) (ℚ⟦X⟧) Polynomial.X = (X : ℚ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, map_X]

/-- Elimination of `U` and `V(t, U)` from the kernel equation for `B₁ = B(t, 1, 1)` shows
`polyB010_102` annihilates `B₁`. -/
theorem elim_B010_102 {B₁ : ℚ⟦X⟧}
    (hB : (1 - X * kernelU010_102) *
      (1 - X * evalPolySeries kernelU010_102 kernelV010_102) * B₁ =
      -X ^ 2 * (1 - kernelU010_102)) :
    Polynomial.aeval B₁ polyB010_102 = 0 := by
  set U : ℚ⟦X⟧ := kernelU010_102
  have hUV : evalPolySeries U kernelV010_102 * (1 - X * U) = 1 - X := kernelV_eval_kernelU_mul
  have hprod : (1 - X * U) * (1 - X * evalPolySeries U kernelV010_102) =
      1 - X + X ^ 2 - X * U := by
    calc
      (1 - X * U) * (1 - X * evalPolySeries U kernelV010_102)
          = (1 - X * U) - X * (evalPolySeries U kernelV010_102 * (1 - X * U)) := by ring
      _ = (1 - X * U) - X * (1 - X) := by rw [hUV]
      _ = 1 - X + X ^ 2 - X * U := by ring
  have hB' : (1 - X + X ^ 2 - X * U) * B₁ = -X ^ 2 * (1 - U) := by simpa [hprod] using hB
  set D : ℚ⟦X⟧ := X * B₁ + X ^ 2
  set N : ℚ⟦X⟧ := (1 - X + X ^ 2) * B₁ + X ^ 2
  have hDU : D * U = N := by dsimp only [D, N]; linear_combination -hB'
  have hU3 : X ^ 2 * U ^ 3 - 2 * X * U ^ 2 + (-X ^ 3 + 2 * X ^ 2 + 1) * U - X ^ 2 + X - 1 = 0 :=
    kernelU010_102_eq_zero
  have helim0 : X ^ 2 * N ^ 3 - 2 * X * D * N ^ 2 +
      (-X ^ 3 + 2 * X ^ 2 + 1) * D ^ 2 * N + (-X ^ 2 + X - 1) * D ^ 3 = 0 := by
    rw [← hDU]
    calc
      X ^ 2 * (D * U) ^ 3 - 2 * X * D * (D * U) ^ 2 +
          (-X ^ 3 + 2 * X ^ 2 + 1) * D ^ 2 * (D * U) + (-X ^ 2 + X - 1) * D ^ 3
          = D ^ 3 * (X ^ 2 * U ^ 3 - 2 * X * U ^ 2 + (-X ^ 3 + 2 * X ^ 2 + 1) * U -
              X ^ 2 + X - 1) := by ring
      _ = 0 := by rw [hU3, mul_zero]
  have haevalB : Polynomial.aeval B₁ polyB010_102 =
      (X ^ 3 - 2 * X ^ 2 + 2 * X - 1) * B₁ ^ 3 + (X ^ 3 - X ^ 2 - X) * B₁ ^ 2 +
        (-X ^ 4 + 2 * X ^ 3 - 4 * X ^ 2 + X) * B₁ - X ^ 4 := by
    rw [polyB010_102_def]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_poly_X_eq_X]
    ring
  have helim_fact : X ^ 3 * (1 - X) ^ 2 * Polynomial.aeval B₁ polyB010_102 = 0 := by
    rw [haevalB, ← helim0]; dsimp only [D, N]; ring
  have hfac_ne : (X ^ 3 * (1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have h3 := congrArg (coeff 3) h0
    have hexp : X ^ 3 * (1 - X : ℚ⟦X⟧) ^ 2 = X ^ 3 - 2 * X ^ 4 + X ^ 5 := by ring
    rw [hexp] at h3
    simp only [LinearMap.map_add, LinearMap.map_sub, coeff_X_pow] at h3
    have hc4 : coeff 3 (2 * X ^ 4 : ℚ⟦X⟧) = 0 := by
      rw [show (2 : ℚ⟦X⟧) = C 2 from rfl, coeff_C_mul, coeff_X_pow]; norm_num
    rw [hc4] at h3; norm_num at h3
  exact (mul_eq_zero.mp helim_fact).resolve_left hfac_ne

/-- Eliminating `B₁` via `(1 - X) * B₁ = X * ((1 - X) * F - 1)` turns `polyB010_102` into
`polyF010_102`. -/
theorem elim_F010_102 {B₁ F : ℚ⟦X⟧} (hFB : (1 - X) * B₁ = X * ((1 - X) * F - 1))
    (hB : Polynomial.aeval B₁ polyB010_102 = 0) :
    Polynomial.aeval F polyF010_102 = 0 := by
  have haevalB : Polynomial.aeval B₁ polyB010_102 =
      (X ^ 3 - 2 * X ^ 2 + 2 * X - 1) * B₁ ^ 3 + (X ^ 3 - X ^ 2 - X) * B₁ ^ 2 +
        (-X ^ 4 + 2 * X ^ 3 - 4 * X ^ 2 + X) * B₁ - X ^ 4 := by
    rw [polyB010_102_def]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_poly_X_eq_X]
    ring
  have haevalF : Polynomial.aeval F polyF010_102 =
      (X ^ 5 - 3 * X ^ 4 + 4 * X ^ 3 - 3 * X ^ 2 + X) * F ^ 3 +
        (4 * X ^ 4 - 8 * X ^ 3 + 6 * X ^ 2 - 2 * X) * F ^ 2 +
        (-X ^ 4 + 8 * X ^ 3 - 11 * X ^ 2 + 6 * X - 1) * F +
        (-2 * X ^ 3 + 5 * X ^ 2 - 4 * X + 1) := by
    rw [polyF010_102_def]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_poly_X_eq_X]
  have helimF : -X ^ 2 * (1 - X) ^ 2 * Polynomial.aeval F polyF010_102 = 0 := by
    have hmulB : (1 - X) ^ 3 * Polynomial.aeval B₁ polyB010_102 = 0 := by rw [hB, mul_zero]
    rw [haevalF, ← hmulB, haevalB]
    have h1 : (1 - X) ^ 3 * ((X ^ 3 - 2 * X ^ 2 + 2 * X - 1) * B₁ ^ 3 +
        (X ^ 3 - X ^ 2 - X) * B₁ ^ 2 + (-X ^ 4 + 2 * X ^ 3 - 4 * X ^ 2 + X) * B₁ - X ^ 4) =
        (X ^ 3 - 2 * X ^ 2 + 2 * X - 1) * ((1 - X) * B₁) ^ 3 +
        (X ^ 3 - X ^ 2 - X) * (1 - X) * ((1 - X) * B₁) ^ 2 +
        (-X ^ 4 + 2 * X ^ 3 - 4 * X ^ 2 + X) * (1 - X) ^ 2 * ((1 - X) * B₁) -
        X ^ 4 * (1 - X) ^ 3 := by ring
    rw [h1, hFB]; ring
  have hfac_ne : (-X ^ 2 * (1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have h2 := congrArg (coeff 2) h0
    have hexp : -X ^ 2 * (1 - X : ℚ⟦X⟧) ^ 2 = -X ^ 2 + 2 * X ^ 3 - X ^ 4 := by ring
    rw [hexp] at h2
    simp only [LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, coeff_X_pow] at h2
    have hc3 : coeff 2 (2 * X ^ 3 : ℚ⟦X⟧) = 0 := by
      rw [show (2 : ℚ⟦X⟧) = C 2 from rfl, coeff_C_mul, coeff_X_pow]; norm_num
    rw [hc3] at h2; norm_num at h2
  exact (mul_eq_zero.mp helimF).resolve_left hfac_ne

private theorem coeff_polyF010_102_0 :
    polyF010_102.coeff 0 =
      -2 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
  rw [polyF010_102_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

private theorem coeff_polyF010_102_1 :
    polyF010_102.coeff 1 =
      -Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 - 11 * Polynomial.X ^ 2 +
        6 * Polynomial.X - 1 := by
  rw [polyF010_102_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

private theorem coeff_polyF010_102_3 :
    polyF010_102.coeff 3 =
      Polynomial.X ^ 5 - 3 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 -
        3 * Polynomial.X ^ 2 + Polynomial.X := by
  rw [polyF010_102_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

private theorem natDegree_polyF010_102 : polyF010_102.natDegree = 3 := by
  have hle : polyF010_102.natDegree ≤ 3 := by rw [polyF010_102_def]; compute_degree!
  have h3 : polyF010_102.coeff 3 ≠ 0 := by
    rw [coeff_polyF010_102_3]
    intro h0; have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h0; simp at h1
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero h3)

/-- `polyF010_102` is primitive over `ℚ[X]`, witnessed by an explicit Bézout identity between its
constant and linear coefficients. -/
theorem isPrimitive_polyF010_102 : polyF010_102.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hdvd0 : r ∣ polyF010_102.coeff 0 := by
    rcases hr with ⟨q, hq⟩; exact ⟨q.coeff 0, by rw [hq, Polynomial.coeff_C_mul]⟩
  have hdvd1 : r ∣ polyF010_102.coeff 1 := by
    rcases hr with ⟨q, hq⟩; exact ⟨q.coeff 1, by rw [hq, Polynomial.coeff_C_mul]⟩
  have hbezout :
      (-14 * Polynomial.X ^ 3 + 111 * Polynomial.X ^ 2 - 142 * Polynomial.X + 46) *
          polyF010_102.coeff 0 +
        (28 * Polynomial.X ^ 2 - 68 * Polynomial.X + 43) * polyF010_102.coeff 1 = 3 := by
    rw [coeff_polyF010_102_0, coeff_polyF010_102_1]; ring
  have hdvd3 : r ∣ (3 : ℚ[X]) := by
    rw [← hbezout]; exact dvd_add (dvd_mul_of_dvd_right hdvd0 _) (dvd_mul_of_dvd_right hdvd1 _)
  exact isUnit_of_dvd_unit hdvd3 (by
    rw [show (3 : ℚ[X]) = Polynomial.C 3 by rfl]
    exact Polynomial.isUnit_C.mpr (by norm_num))

private theorem zmod5_homog_cubic_ne_zero (m d : ZMod 5) (h : m ≠ 0 ∨ d ≠ 0) :
    -(2 : ZMod 5) * m ^ 3 + 0 * m ^ 2 * d - 2 * m * d ^ 2 + 2 * d ^ 3 ≠ 0 := by
  fin_cases m <;> fin_cases d
  · rcases h with h0 | h0 <;> exact absurd rfl h0
  all_goals decide

private theorem natDegree_eval_neg_one_poly :
    (-12 * Polynomial.X ^ 3 + 20 * Polynomial.X ^ 2 - 27 * Polynomial.X + 12 : ℚ[X]).natDegree =
      3 := by
  set p : ℚ[X] := -12 * Polynomial.X ^ 3 + 20 * Polynomial.X ^ 2 - 27 * Polynomial.X + 12
  have hle : p.natDegree ≤ 3 := by dsimp only [p]; compute_degree!
  have hc : p.coeff 3 ≠ 0 := by
    dsimp only [p]
    rw [show (-12 : ℚ[X]) = Polynomial.C (-12) from by
        rw [← map_ofNat Polynomial.C 12, Polynomial.C_neg],
      show (20 : ℚ[X]) = Polynomial.C 20 from (map_ofNat Polynomial.C 20).symm,
      show (27 : ℚ[X]) = Polynomial.C 27 from (map_ofNat Polynomial.C 27).symm,
      show (12 : ℚ[X]) = Polynomial.C 12 from (map_ofNat Polynomial.C 12).symm]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)

private theorem irreducible_polyF_eval_neg_one :
    Irreducible
      (-12 * Polynomial.X ^ 3 + 20 * Polynomial.X ^ 2 - 27 * Polynomial.X + 12 : ℚ[X]) := by
  set p : ℚ[X] := -12 * Polynomial.X ^ 3 + 20 * Polynomial.X ^ 2 - 27 * Polynomial.X + 12
  have hp_deg : p.natDegree = 3 := natDegree_eval_neg_one_poly
  have hnoroot : ∀ r : ℚ, p.eval r ≠ 0 := by
    intro r hr
    have hnum_den : (r.num : ℚ) = r * (r.den : ℚ) := by
      calc
        (r.num : ℚ) = (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) :=
          (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)).symm
        _ = r * (r.den : ℚ) := by rw [Rat.num_div_den]
    have hq_homog : -12 * (r.num : ℚ) ^ 3 + 20 * (r.num : ℚ) ^ 2 * (r.den : ℚ) -
        27 * (r.num : ℚ) * (r.den : ℚ) ^ 2 + 12 * (r.den : ℚ) ^ 3 = 0 := by
      have hp_eval : -12 * r ^ 3 + 20 * r ^ 2 - 27 * r + 12 = 0 := by
        simpa [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
          Polynomial.eval_X] using hr
      calc
        -12 * (r.num : ℚ) ^ 3 + 20 * (r.num : ℚ) ^ 2 * (r.den : ℚ) -
            27 * (r.num : ℚ) * (r.den : ℚ) ^ 2 + 12 * (r.den : ℚ) ^ 3
            = -12 * (r * r.den) ^ 3 + 20 * (r * r.den) ^ 2 * r.den -
                27 * (r * r.den) * r.den ^ 2 + 12 * r.den ^ 3 := by rw [hnum_den]
        _ = (r.den : ℚ) ^ 3 * (-12 * r ^ 3 + 20 * r ^ 2 - 27 * r + 12) := by ring
        _ = 0 := by rw [hp_eval, mul_zero]
    have hz_homog : -12 * r.num ^ 3 + 20 * r.num ^ 2 * (r.den : ℤ) -
        27 * r.num * (r.den : ℤ) ^ 2 + 12 * (r.den : ℤ) ^ 3 = 0 := by exact_mod_cast hq_homog
    have hmod5 : -(2 : ZMod 5) * (r.num : ZMod 5) ^ 3 +
        0 * (r.num : ZMod 5) ^ 2 * (r.den : ZMod 5) -
        2 * (r.num : ZMod 5) * (r.den : ZMod 5) ^ 2 + 2 * (r.den : ZMod 5) ^ 3 = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod 5) hz_homog
      push_cast at hcast
      rw [show (12 : ZMod 5) = 2 from by decide, show (20 : ZMod 5) = 0 from by decide,
        show (27 : ZMod 5) = 2 from by decide] at hcast
      exact hcast
    have hne : (r.num : ZMod 5) ≠ 0 ∨ (r.den : ZMod 5) ≠ 0 := by
      by_contra h0; push Not at h0
      have hd1 : 5 ∣ r.num.natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd r.num 5).mp h0.1)
      have hd2 : 5 ∣ r.den := (ZMod.natCast_eq_zero_iff r.den 5).mp h0.2
      have hcop : 5 ∣ 1 := r.reduced ▸ Nat.dvd_gcd hd1 hd2
      omega
    exact zmod5_homog_cubic_ne_zero _ _ hne hmod5
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hane : a ≠ 0 := fun ha0 ↦ by
      rw [ha0, zero_mul] at hab; have h0 := congrArg Polynomial.natDegree hab; simp [hp_deg] at h0
    have hbne : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, mul_zero] at hab; have h0 := congrArg Polynomial.natDegree hab; simp [hp_deg] at h0
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hane hbne, ← hab, hp_deg]
    by_contra hnu; push Not at hnu
    have ha1 : 1 ≤ a.natDegree := by
      by_contra ha0
      have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : a.coeff 0 ≠ 0 := fun h ↦ hane (by rw [haC, h, Polynomial.C_0])
      exact hnu.1 (by rw [haC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hb1 : 1 ≤ b.natDegree := by
      by_contra hb0
      have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hbne (by rw [hbC, h, Polynomial.C_0])
      exact hnu.2 (by rw [hbC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha_eq | hb_eq
    · let c0 := a.coeff 0; let c1 := a.coeff 1
      have haC : a = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 :=
        Polynomial.eq_X_add_C_of_natDegree_le_one ha_eq.le
      have hlc : c1 ≠ 0 := by
        dsimp [c1]; rw [← ha_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hane
      have hrt : a.eval (-c0 / c1) = 0 := by
        rw [haC]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hlc]; ring
      exact hnoroot _ (by rw [hab, Polynomial.eval_mul, hrt, zero_mul])
    · let c0 := b.coeff 0; let c1 := b.coeff 1
      have hbC : b = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hb_eq.le
      have hlc : c1 ≠ 0 := by
        dsimp [c1]; rw [← hb_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hbne
      have hrt : b.eval (-c0 / c1) = 0 := by
        rw [hbC]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hlc]; ring
      exact hnoroot _ (by rw [hab, Polynomial.eval_mul, hrt, mul_zero])

/-- `polyF010_102` is irreducible in `(ℚ[X])[X]`. -/
theorem irreducible_polyF010_102 : Irreducible polyF010_102 := by
  have hf_ne : polyF010_102 ≠ 0 := by
    intro h0; have hdeg := congrArg Polynomial.natDegree h0; simp [natDegree_polyF010_102] at hdeg
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_polyF010_102] at this
    exact absurd this (by decide)
  · by_contra hnu; push Not at hnu
    have hp_ne : p ≠ 0 := fun hp0 ↦ hf_ne (by rw [hpq, hp0, zero_mul])
    have hq_ne : q ≠ 0 := fun hq0 ↦ hf_ne (by rw [hpq, hq0, mul_zero])
    have hp_pos : 0 < p.natDegree := by
      by_contra h0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hCp : Polynomial.C (p.coeff 0) ∣ polyF010_102 := ⟨q, by rw [hpq, ← hpC]⟩
      have hu := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp isPrimitive_polyF010_102) _ hCp
      exact hnu.1 (by rw [hpC]; exact Polynomial.isUnit_C.mpr hu)
    have hq_pos : 0 < q.natDegree := by
      by_contra h0
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hCq : Polynomial.C (q.coeff 0) ∣ polyF010_102 := ⟨p, by rw [hpq, ← hqC, mul_comm]⟩
      have hu := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp isPrimitive_polyF010_102) _ hCq
      exact hnu.2 (by rw [hqC]; exact Polynomial.isUnit_C.mpr hu)
    have hpq_deg : p.natDegree + q.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hp_ne hq_ne, ← hpq, natDegree_polyF010_102]
    let EV : Polynomial (ℚ[X]) →+* ℚ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom (-1 : ℚ))
    have hEV_F : EV polyF010_102 =
        -12 * Polynomial.X ^ 3 + 20 * Polynomial.X ^ 2 - 27 * Polynomial.X + 12 := by
      dsimp only [EV]; rw [polyF010_102_def]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      norm_num
      rw [map_ofNat Polynomial.C 12, map_ofNat Polynomial.C 20, map_ofNat Polynomial.C 27]
      ring
    have hEV_eq : EV polyF010_102 = EV p * EV q := map_mul EV p q ▸ congrArg EV hpq
    have hEV_ne : EV polyF010_102 ≠ 0 := by
      rw [hEV_F]; exact irreducible_polyF_eval_neg_one.ne_zero
    have hEV_deg : (EV polyF010_102).natDegree = 3 := by
      rw [hEV_F]; exact natDegree_eval_neg_one_poly
    have hEp_ne : EV p ≠ 0 := fun h0 ↦ hEV_ne (by rw [hEV_eq, h0, zero_mul])
    have hEq_ne : EV q ≠ 0 := fun h0 ↦ hEV_ne (by rw [hEV_eq, h0, mul_zero])
    have hE_sum : (EV p).natDegree + (EV q).natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hEp_ne hEq_ne, ← hEV_eq, hEV_deg]
    have hEp_le : (EV p).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
    have hEq_le : (EV q).natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
    have hEp_pos : 0 < (EV p).natDegree := by omega
    have hEq_pos : 0 < (EV q).natDegree := by omega
    rcases irreducible_polyF_eval_neg_one.isUnit_or_isUnit (hEV_F ▸ hEV_eq) with hu1 | hu2
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu1; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu2; omega

/-- `polyF010_102` remains irreducible over `RatFunc ℚ`. -/
theorem irreducible_polyF010_102_ratFunc :
    Irreducible (polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ))) :=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    isPrimitive_polyF010_102).mp irreducible_polyF010_102

/-- Any series `F : ℚ⟦X⟧` annihilated by `polyF010_102` is algebraic over `RatFunc ℚ` in
`ℚ⸨X⸩` with minimal polynomial equal to the monic normalization of `polyF010_102`. -/
theorem isAlgebraic_and_minpoly_of_polyF010_102 {F : ℚ⟦X⟧}
    (hF : Polynomial.aeval F polyF010_102 = 0) :
    IsAlgebraic (RatFunc ℚ) (F : ℚ⸨X⸩) ∧
      minpoly (RatFunc ℚ) (F : ℚ⸨X⸩) =
        polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ)) *
          Polynomial.C (polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ))).leadingCoeff⁻¹ := by
  let P : (RatFunc ℚ)[X] := polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ))
  have hP_irr : Irreducible P := irreducible_polyF010_102_ratFunc
  have haeval_laurent : Polynomial.aeval (F : ℚ⸨X⸩) P = 0 := by
    rw [show P = polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ)) from rfl,
      Polynomial.aeval_map_algebraMap]
    have hcoe : Polynomial.aeval (F : ℚ⸨X⸩) polyF010_102 =
        ((Polynomial.aeval F polyF010_102 : ℚ⟦X⟧) : ℚ⸨X⸩) := by
      let φ : ℚ⟦X⟧ →ₐ[ℚ[X]] ℚ⸨X⸩ :=
        { toRingHom := HahnSeries.ofPowerSeries ℤ ℚ
          commutes' := fun _ ↦ rfl }
      exact Polynomial.aeval_algHom_apply φ F polyF010_102
    rw [hcoe, hF, PowerSeries.coe_zero]
  refine ⟨⟨P, hP_irr.ne_zero, haeval_laurent⟩, ?_⟩
  exact (minpoly.eq_of_irreducible hP_irr haeval_laurent).symm

end EliminationAndIrreducibility

end Papers.arxiv_2411_05726
