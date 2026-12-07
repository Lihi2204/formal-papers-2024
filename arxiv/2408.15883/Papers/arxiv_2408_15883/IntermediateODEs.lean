module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15883.SeriesSystem
public import Papers.arxiv_2408_15883.YukawaResurgence
public import PaperLib.Analysis.Asymptotics.FactoriallyDivergent.Calculus
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate Dyson–Schwinger Approximations: Odd-Insertion and Chord/Leaf-Tubing Systems

Formalizes Section 3.1.3 of `arXiv:2408.15883v3` (lines 616–656) under standard Lean axioms:

1. **Odd-insertion / exponential-DSE approximation (`\gamma_{\mathrm{odd}}`)**: $m$-parameter
   nonlinear system (`IsOddSolution`), DP construction (`oddRecUpTo`, `oddAnomalousDim`,
   `oddOuterSeries`, `existsUnique_oddSolution`), combined ODE (`oddNonlinearODEChain`), $m = 1$
   ODE $\gamma_{\mathrm{odd}}(x)(1 - a_1 x \gamma_{\mathrm{odd}}'(x)) = x$, OEIS `A088716`
   expansion $x + x^2 + 3x^3 + 14x^4 + 85x^5 + 621x^6 + \dots$, and the conditional symbolic
   resurgence theorem (`oddAnomalousDim_one_resurgence_asymptotics`) pinning $(\alpha, \beta) =
   (1, 2)$, $c_1 = -3S$, $c_2 = -\frac{5}{2}S$, and $g_n^{\mathrm{odd}} / (S(n+1)!) = 1 -
   \frac{3}{n+1} - \frac{5/2}{n(n+1)} + O(n^{-3})$.
2. **Chord / leaf-tubing approximation (`\gamma_{\mathrm{chord}}`)**: $m$-parameter linear system
   (`IsChordSolution`), DP construction (`chordRecUpTo`, `chordAnomalousDim`, `chordOuterSeries`,
   `existsUnique_chordSolution`), combined linear ODE (`chordLinearODEChain`), $m = 1$ ODE
   $(1 + a_1 x)\gamma_{\mathrm{chord}} - 2 a_1 x^2 \gamma_{\mathrm{chord}}' = x$ with exact
   solution $a_1^{n-1} (2n - 3)!!$, Gamma formula `\label{eq:approx2b}`, unconditional
   $\mathbb{R}^2_{-1/2}\llbracket x \rrbracket$ membership, linear growth comparison
   $g_n^{\mathrm{Yukawa}} / (n\, g_n^{\mathrm{chord}}) \to 2 / e$, and the real-analytic Borel
   integral `chordReal` on $x < 0$ with all-orders Poincaré expansion as $x \to 0^-$.

Note on the real domain $x < 0$ vs. $x \to 0^+$: for $x < 0$, both $-x/2 > 0$ and the Borel
argument $y = -1/(2x) > 0$ lie on the positive real axis so the real upper incomplete Gamma
integral $\Gamma(1/2, -1/(2x)) = \int_{-1/(2x)}^\infty t^{-1/2} e^{-t}\, \mathrm{d}t$ converges
directly; on $x < 0$ the sign `-Real.sqrt (-x / 2) * Real.exp (-1 / (2 * x)) *
Real.upperIncompleteGamma (1 / 2) (-1 / (2 * x))` solves $(1 + x) y - 2 x^2 y' = x$ and matches
$\gamma_{\mathrm{chord}}(x) = x + x^2 + \dots < 0$. Analytic continuation to $x \to 0^+$ along
$\mathrm{Im}(x) > 0$ sends $\sqrt{-x/2} \to -i\sqrt{x/2}$ and $\Gamma(1/2, -1/(2x)) \to
\sqrt{\pi}(1 - i\,\mathrm{erfi}(\sqrt{1/(2x)}))$, matching the real part of the principal-branch
$x \to 0^+$ expression of Section 3.1.3.

## Main declarations

- `Papers.arxiv_2408_15883.IsOddSolution`, `Papers.arxiv_2408_15883.oddAnomalousDim`,
  `Papers.arxiv_2408_15883.existsUnique_oddSolution`,
  `Papers.arxiv_2408_15883.oddNonlinearODEChain_oddAnomalousDim`,
  `Papers.arxiv_2408_15883.oddAnomalousDim_one_ode`,
  `Papers.arxiv_2408_15883.coeff_oddAnomalousDim_one`,
  `Papers.arxiv_2408_15883.oddAnomalousDim_one_resurgence_asymptotics`.
- `Papers.arxiv_2408_15883.IsChordSolution`, `Papers.arxiv_2408_15883.chordAnomalousDim`,
  `Papers.arxiv_2408_15883.existsUnique_chordSolution`,
  `Papers.arxiv_2408_15883.chordLinearODEChain_chordAnomalousDim`,
  `Papers.arxiv_2408_15883.chordAnomalousDim_one_ode`,
  `Papers.arxiv_2408_15883.coeff_chordAnomalousDim_one`,
  `Papers.arxiv_2408_15883.coeff_chordAnomalousDim_one_eq_gamma`,
  `Papers.arxiv_2408_15883.isFactoriallyDivergent_chordAnomalousDim_one`,
  `Papers.arxiv_2408_15883.tendsto_coeff_yukawaReal_div_mul_chordAnomalousDim_one`,
  `Papers.arxiv_2408_15883.chordReal`, `Papers.arxiv_2408_15883.chordReal_ode`,
  `Papers.arxiv_2408_15883.hasAllOrdersPoincareExpansion_chordReal`.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`, Section 3.1.3):
  - Lines 616–640: odd-insertion system and symbolic resurgence theorem.
  - Lines 641–656: chord / leaf-tubing system,
    Yukawa comparison, and real-analytic Borel integral.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15883

open Filter Finset PowerSeries Topology
open scoped BigOperators Nat

private theorem coeff_mul_eq_sum_range {R : Type*} [CommRing R] (n : ℕ) (f g : PowerSeries R) :
    coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i f * coeff j g]

private theorem X_mul_cancel {R : Type*} [CommRing R] {f g : PowerSeries R} (h : X * f = X * g) :
    f = g := by
  ext n; simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) h

/-! ### Part 1: Odd-Insertion / Exponential-DSE Approximation -/

section OddSystem

variable {R : Type*} [CommRing R]

/-- Zero-constant-term formal power series solution `(γ, L)` of the $m$-parameter odd-insertion
nonlinear differential system $\gamma(x) = x + \sum_{k=1}^m L_k(x)$ and
$L_j(x) = a_j \gamma(x) (x \partial_x) (x + \sum_{i \le j} L_i(x))$. -/
structure IsOddSolution {m : ℕ} (a : Fin m → R) (γ : PowerSeries R)
    (L : Fin m → PowerSeries R) : Prop where
  /-- Perturbative normalization $[x^0] \gamma = 0$. -/
  constantCoeff_γ : constantCoeff γ = 0
  /-- Perturbative normalization $[x^0] L_j = 0$ for each $j$. -/
  constantCoeff_L : ∀ j : Fin m, constantCoeff (L j) = 0
  /-- Decomposition $\gamma(x) = x + \sum_{k=1}^m L_k(x)$. -/
  γ_eq : γ = X + ∑ k : Fin m, L k
  /-- Nonlinear Euler differential relation
  $L_j(x) = a_j \gamma(x) (x \partial_x)(x + \sum_{i \le j} L_i(x))$. -/
  L_eq : ∀ j : Fin m, L j = C (a j) * γ * eulerOp (X + ∑ i : Fin m with i ≤ j, L i)

/-- Dynamic-programming table up to degree $N$ for the $m$-parameter odd-insertion system. -/
def oddRecUpTo {m : ℕ} (a : Fin m → R) :
    ∀ N : ℕ, Fin (N + 1) → (Fin m → R) × (Fin (m + 1) → R)
  | 0 => fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)
  | 1 => fun i ↦ if i.1 = 0 then (fun _ ↦ 0, fun _ ↦ 0) else (fun _ ↦ 0, fun _ ↦ 1)
  | N + 2 =>
      let prev := oddRecUpTo a (N + 1)
      fun i ↦
        if h : i.1 < N + 2 then prev ⟨i.1, h⟩
        else
          let L : Fin m → R := fun j ↦
            a j * ∑ k : Fin (N + 1),
              (prev ⟨N + 1 - k.1, by omega⟩).2 (Fin.last m) *
                ((k.1 + 1 : ℕ) : R) * (prev ⟨k.1 + 1, by omega⟩).2 j.succ
          let G : Fin (m + 1) → R := fun j ↦ ∑ idx : Fin m with idx.succ ≤ j, L idx
          (L, G)

private theorem oddRecUpTo_step_lt {m : ℕ} (a : Fin m → R) (N : ℕ) (i : Fin (N + 1)) :
    oddRecUpTo a (N + 1) i.castSucc = oddRecUpTo a N i := by
  rcases N with _ | N
  · simp [oddRecUpTo]
  · simp [oddRecUpTo, i.isLt]

private theorem oddRecUpTo_le {m : ℕ} (a : Fin m → R) {M N : ℕ} (hMN : M ≤ N) (i : Fin (M + 1)) :
    oddRecUpTo a N ⟨i.1, by omega⟩ = oddRecUpTo a M i := by
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · exact (oddRecUpTo_step_lt a N ⟨i.1, by omega⟩).trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Coefficient $[x^n] L_j^{\mathrm{odd}}(x)$ of the $j$-th odd-insertion outer-label series. -/
def oddOuterCoeff {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) : R :=
  (oddRecUpTo a n (Fin.last n)).1 j

/-- Coefficient $[x^n] \gamma_j^{\mathrm{odd}}(x)$ of the $j$-th cumulative odd-insertion stage
series. -/
def oddStageCoeff {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) : R :=
  (oddRecUpTo a n (Fin.last n)).2 j

/-- Coefficient $[x^n] \gamma_{\mathrm{odd}}(x)$ of the odd-insertion anomalous dimension. -/
def oddAnomalousDimCoeff {m : ℕ} (a : Fin m → R) (n : ℕ) : R :=
  oddStageCoeff a (Fin.last m) n

theorem oddAnomalousDimCoeff_def {m : ℕ} (a : Fin m → R) (n : ℕ) :
    oddAnomalousDimCoeff a n = oddStageCoeff a (Fin.last m) n := by rfl

@[simp] theorem oddOuterCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin m) :
    oddOuterCoeff a j 0 = 0 := by rfl
@[simp] theorem oddOuterCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin m) :
    oddOuterCoeff a j 1 = 0 := by rfl
@[simp] theorem oddStageCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    oddStageCoeff a j 0 = 0 := by rfl
@[simp] theorem oddStageCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    oddStageCoeff a j 1 = 1 := by rfl
@[simp] theorem oddAnomalousDimCoeff_zero {m : ℕ} (a : Fin m → R) :
    oddAnomalousDimCoeff a 0 = 0 := by rfl
@[simp] theorem oddAnomalousDimCoeff_one {m : ℕ} (a : Fin m → R) :
    oddAnomalousDimCoeff a 1 = 1 := by rfl

theorem oddOuterCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    oddOuterCoeff a j (n + 2) =
      a j * ∑ k ∈ Icc 1 (n + 1),
        oddAnomalousDimCoeff a (n + 2 - k) * (k : R) * oddStageCoeff a j.succ k := by
  change (oddRecUpTo a (n + 2) (Fin.last (n + 2))).1 j = _
  simp only [oddRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]
  congr 1
  refine sum_bij (fun (k : Fin (n + 1)) _ ↦ k.1 + 1)
    (fun k _ ↦ mem_Icc.mpr ⟨by omega, by omega⟩) (fun k₁ _ k₂ _ heq ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := mem_Icc.mp hk; omega⟩, mem_univ _,
      by dsimp only; have := mem_Icc.mp hk; omega⟩) (fun k _ ↦ ?_)
  have h1 : oddRecUpTo a (n + 1) ⟨n + 1 - k.1, by omega⟩ =
      oddRecUpTo a (n + 2 - (k.1 + 1)) (Fin.last (n + 2 - (k.1 + 1))) := by
    have heq : (⟨n + 1 - k.1, by omega⟩ : Fin (n + 2)) =
        ⟨(Fin.last (n + 2 - (k.1 + 1))).1, by omega⟩ := Fin.ext (by dsimp [Fin.last]; omega)
    rw [heq]
    exact oddRecUpTo_le a (by omega) (Fin.last (n + 2 - (k.1 + 1)))
  have h2 : oddRecUpTo a (n + 1) ⟨k.1 + 1, by omega⟩ =
      oddRecUpTo a (k.1 + 1) (Fin.last (k.1 + 1)) :=
    oddRecUpTo_le a (M := k.1 + 1) (N := n + 1) (by omega) (Fin.last (k.1 + 1))
  rw [h1, h2]; rfl

theorem oddStageCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    oddStageCoeff a j (n + 2) =
      ∑ i : Fin m with i.succ ≤ j, oddOuterCoeff a i (n + 2) := by
  change (oddRecUpTo a (n + 2) (Fin.last (n + 2))).2 j =
    ∑ i : Fin m with i.succ ≤ j, (oddRecUpTo a (n + 2) (Fin.last (n + 2))).1 i
  simp only [oddRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]

theorem oddStageCoeff_zero_stage {m : ℕ} (a : Fin m → R) (n : ℕ) :
    oddStageCoeff a 0 n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n <;> simp [oddStageCoeff_add_two, Fin.succ_ne_zero]

/-- Ring-homomorphism naturality of the odd-insertion anomalous-dimension coefficients. -/
theorem map_oddAnomalousDimCoeff {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ}
    (a : Fin m → R) (n : ℕ) :
    f (oddAnomalousDimCoeff a n) = oddAnomalousDimCoeff (fun i ↦ f (a i)) n := by
  suffices hboth : ∀ n : ℕ,
      (∀ j : Fin m, f (oddOuterCoeff a j n) = oddOuterCoeff (fun i ↦ f (a i)) j n) ∧
      (∀ j : Fin (m + 1),
        f (oddStageCoeff a j n) = oddStageCoeff (fun i ↦ f (a i)) j n) from
    (hboth n).2 (Fin.last m)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hL : ∀ j : Fin m, f (oddOuterCoeff a j (k + 2)) =
          oddOuterCoeff (fun i ↦ f (a i)) j (k + 2) := fun j ↦ by
        rw [oddOuterCoeff_add_two, oddOuterCoeff_add_two, map_mul, map_sum]
        refine congrArg (_ * ·) (sum_congr rfl fun r hr ↦ ?_)
        obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
        simp only [map_mul, map_natCast]
        rw [oddAnomalousDimCoeff_def, (ih (k + 2 - r) (by omega)).2 (Fin.last m),
          (ih r (by omega)).2 j.succ, oddAnomalousDimCoeff_def]
      refine ⟨hL, fun j ↦ ?_⟩
      rw [oddStageCoeff_add_two, oddStageCoeff_add_two, map_sum]
      exact sum_congr rfl fun i _ ↦ hL i

/-- The $j$-th outer-label formal power series $L_j^{\mathrm{odd}}(x)$ of the odd-insertion
approximation. -/
def oddOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) : PowerSeries R := mk (oddOuterCoeff a j)

/-- The $j$-th cumulative stage formal power series $\gamma_j^{\mathrm{odd}}(x)$ of the
odd-insertion approximation. -/
def oddStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) : PowerSeries R :=
  mk (oddStageCoeff a j)

/-- The formal power series anomalous dimension $\gamma_{\mathrm{odd}}(x)$ solving the
$m$-parameter odd-insertion nonlinear differential system. -/
def oddAnomalousDim {m : ℕ} (a : Fin m → R) : PowerSeries R := oddStageSeries a (Fin.last m)

theorem oddOuterSeries_def {m : ℕ} (a : Fin m → R) (j : Fin m) :
    oddOuterSeries a j = mk (oddOuterCoeff a j) := by rfl
theorem oddStageSeries_def {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    oddStageSeries a j = mk (oddStageCoeff a j) := by rfl
theorem oddAnomalousDim_def {m : ℕ} (a : Fin m → R) :
    oddAnomalousDim a = oddStageSeries a (Fin.last m) := by rfl

@[simp] theorem coeff_oddOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    coeff n (oddOuterSeries a j) = oddOuterCoeff a j n := coeff_mk n _
@[simp] theorem coeff_oddStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    coeff n (oddStageSeries a j) = oddStageCoeff a j n := coeff_mk n _
@[simp] theorem coeff_oddAnomalousDim {m : ℕ} (a : Fin m → R) (n : ℕ) :
    coeff n (oddAnomalousDim a) = oddAnomalousDimCoeff a n := by
  rw [oddAnomalousDim_def, coeff_oddStageSeries, oddAnomalousDimCoeff_def]
@[simp] theorem constantCoeff_oddOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) :
    constantCoeff (oddOuterSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_oddOuterSeries, oddOuterCoeff_zero]
@[simp] theorem constantCoeff_oddStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    constantCoeff (oddStageSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_oddStageSeries, oddStageCoeff_zero]
@[simp] theorem constantCoeff_oddAnomalousDim {m : ℕ} (a : Fin m → R) :
    constantCoeff (oddAnomalousDim a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_oddAnomalousDim, oddAnomalousDimCoeff_zero]
@[simp] theorem oddStageSeries_zero {m : ℕ} (a : Fin m → R) : oddStageSeries a 0 = X := by
  ext n; rw [coeff_oddStageSeries, oddStageCoeff_zero_stage, coeff_X]

theorem oddStageSeries_eq_X_add_sum {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    oddStageSeries a j = X + ∑ i : Fin m with i.succ ≤ j, oddOuterSeries a i := by
  ext (_ | _ | n)
  · simp
  · simp
  · rw [coeff_oddStageSeries, map_add, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega,
      zero_add, map_sum, oddStageCoeff_add_two]
    exact sum_congr rfl fun i _ ↦ (coeff_oddOuterSeries a i (n + 2)).symm

theorem oddStageSeries_succ_sub {m : ℕ} (a : Fin m → R) (j : Fin m) :
    oddStageSeries a j.succ - oddStageSeries a j.castSucc = oddOuterSeries a j := by
  rw [oddStageSeries_eq_X_add_sum a j.succ, oddStageSeries_eq_X_add_sum a j.castSucc]
  have hsplit : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
      insert j ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hsplit, sum_insert (by simp [Fin.le_def, Fin.val_castSucc])]; abel

theorem oddOuterSeries_eq {m : ℕ} (a : Fin m → R) (j : Fin m) :
    oddOuterSeries a j = C (a j) * oddAnomalousDim a * eulerOp (oddStageSeries a j.succ) := by
  ext (_ | _ | n)
  · simp
  · rw [coeff_oddOuterSeries, oddOuterCoeff_one, mul_assoc, coeff_C_mul,
      coeff_mul_eq_sum_range, sum_range_succ, range_one, sum_singleton]; simp
  · rw [coeff_oddOuterSeries, oddOuterCoeff_add_two, mul_assoc, coeff_C_mul,
      coeff_mul_eq_sum_range, ← sum_flip]
    congr 1
    have hflip : ∑ k ∈ range (n + 3),
          coeff (n + 2 - k) (oddAnomalousDim a) *
            coeff (n + 2 - (n + 2 - k)) (eulerOp (oddStageSeries a j.succ)) =
        ∑ k ∈ range (n + 3),
          coeff (n + 2 - k) (oddAnomalousDim a) * coeff k (eulerOp (oddStageSeries a j.succ)) :=
      sum_congr rfl fun k hk ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    have hIcc : range (n + 3) = insert 0 (insert (n + 2) (Icc 1 (n + 1))) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hflip, hIcc, sum_insert (by simp), sum_insert (by simp)]
    simp only [Nat.sub_zero, coeff_eulerOp, Nat.cast_zero, zero_mul, mul_zero, zero_add,
      Nat.sub_self, coeff_oddAnomalousDim, oddAnomalousDimCoeff_zero]
    exact sum_congr rfl fun k _ ↦ by rw [coeff_oddStageSeries]; ring

/-- `(oddAnomalousDim a, oddOuterSeries a)` solves the $m$-parameter odd-insertion differential
system. -/
theorem isOddSolution_oddAnomalousDim {m : ℕ} (a : Fin m → R) :
    IsOddSolution a (oddAnomalousDim a) (oddOuterSeries a) where
  constantCoeff_γ := constantCoeff_oddAnomalousDim a
  constantCoeff_L := constantCoeff_oddOuterSeries a
  γ_eq := by
    rw [oddAnomalousDim_def, oddStageSeries_eq_X_add_sum]
    have hfil : ({i : Fin m | i.succ ≤ Fin.last m} : Finset (Fin m)) = univ := by
      ext i; simp [Fin.le_last]
    rw [hfil]
  L_eq j := by
    rw [oddOuterSeries_eq, oddStageSeries_eq_X_add_sum]
    have hfil : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
        ({i : Fin m | i ≤ j} : Finset (Fin m)) := by ext i; simp [Fin.succ_le_succ_iff]
    rw [hfil]

/-- Uniqueness of the zero-constant-term power series solution to the $m$-parameter odd-insertion
nonlinear differential system. -/
theorem eq_oddAnomalousDim_of_isOddSolution {m : ℕ} {a : Fin m → R} {γ : PowerSeries R}
    {L : Fin m → PowerSeries R} (h : IsOddSolution a γ L) :
    γ = oddAnomalousDim a ∧ L = oddOuterSeries a := by
  have hmain : ∀ n : ℕ,
      coeff n γ = oddAnomalousDimCoeff a n ∧ ∀ j : Fin m, coeff n (L j) = oddOuterCoeff a j n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact ⟨by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_γ, oddAnomalousDimCoeff_zero],
          fun j ↦ by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_L j, oddOuterCoeff_zero]⟩
      · have hL1 : ∀ j : Fin m, coeff 1 (L j) = 0 := fun j ↦ by
          rw [h.L_eq j, mul_assoc, coeff_C_mul, coeff_mul_eq_sum_range, sum_range_succ,
            range_one, sum_singleton]
          simp [coeff_zero_eq_constantCoeff, h.constantCoeff_γ]
        refine ⟨?_, fun j ↦ by rw [hL1 j, oddOuterCoeff_one]⟩
        rw [h.γ_eq, map_add, coeff_X, ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1, map_sum,
          sum_eq_zero fun j _ ↦ hL1 j, add_zero, oddAnomalousDimCoeff_one]
      · have hLn : ∀ j : Fin m, coeff (n + 2) (L j) = oddOuterCoeff a j (n + 2) := fun j ↦ by
          have h1 := congrArg (coeff (n + 2)) (h.L_eq j)
          have h2 := congrArg (coeff (n + 2)) ((isOddSolution_oddAnomalousDim a).L_eq j)
          rw [coeff_oddOuterSeries] at h2
          rw [h1, h2, mul_assoc, coeff_C_mul, coeff_mul_eq_sum_range, mul_assoc, coeff_C_mul,
            coeff_mul_eq_sum_range]
          congr 1; refine sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < n + 3 := mem_range.mp hk
          rcases eq_zero_or_pos k with hk0 | hk0
          · simp [hk0, coeff_zero_eq_constantCoeff, h.constantCoeff_γ]
          · rcases eq_zero_or_pos (n + 2 - k) with hnk | hnk
            · simp [hnk]
            · rw [(ih k (by omega)).1, coeff_oddAnomalousDim, coeff_eulerOp, coeff_eulerOp]
              congr 2; simp only [map_add, map_sum, coeff_oddOuterSeries]; congr 1
              exact sum_congr rfl fun i _ ↦ (ih (n + 2 - k) (by omega)).2 i
        refine ⟨?_, hLn⟩
        have hγ1 := congrArg (coeff (n + 2)) h.γ_eq
        have hγ2 := congrArg (coeff (n + 2)) (isOddSolution_oddAnomalousDim a).γ_eq
        rw [coeff_oddAnomalousDim] at hγ2
        rw [hγ1, hγ2, map_add, map_add, map_sum, map_sum]
        congr 1; exact sum_congr rfl fun k _ ↦ by rw [hLn k, coeff_oddOuterSeries]
  exact ⟨PowerSeries.ext fun n ↦ by rw [(hmain n).1, coeff_oddAnomalousDim],
    funext fun j ↦ PowerSeries.ext fun n ↦ by rw [(hmain n).2 j, coeff_oddOuterSeries]⟩

/-- Existence and uniqueness of the zero-constant-term formal power series solution to the
$m$-parameter odd-insertion nonlinear differential system. -/
theorem existsUnique_oddSolution {m : ℕ} (a : Fin m → R) :
    ∃! p : PowerSeries R × (Fin m → PowerSeries R), IsOddSolution a p.1 p.2 :=
  ⟨(oddAnomalousDim a, oddOuterSeries a), isOddSolution_oddAnomalousDim a,
    fun ⟨_, _⟩ h ↦ Prod.ext (eq_oddAnomalousDim_of_isOddSolution h).1
      (eq_oddAnomalousDim_of_isOddSolution h).2⟩

/-- Single nonlinear Euler differential operator $f \mapsto f - a \gamma (x \partial_x) f$ for
the odd-insertion approximation. -/
noncomputable def oddStepOp (a : R) (γ f : PowerSeries R) : PowerSeries R :=
  f - C a * γ * eulerOp f

theorem oddStepOp_def (a : R) (γ f : PowerSeries R) :
    oddStepOp a γ f = f - C a * γ * eulerOp f := by rfl

@[simp] theorem coeff_oddStepOp (n : ℕ) (a : R) (γ f : PowerSeries R) :
    coeff n (oddStepOp a γ f) = coeff n f - a * coeff n (γ * eulerOp f) := by
  rw [oddStepOp_def, map_sub, mul_assoc, coeff_C_mul]

/-- Ordered nonlinear operator product $\prod_{j=1}^m [1 - a_j \gamma(x)(x\partial_x)] f(x)$
applied from $j = m$ down to $j = 1$. -/
noncomputable def oddNonlinearODEChain :
    ∀ {m : ℕ}, (Fin m → R) → PowerSeries R → PowerSeries R → PowerSeries R
  | 0, _, _, f => f
  | m + 1, a, γ, f =>
      oddNonlinearODEChain (fun i : Fin m ↦ a i.castSucc) γ (oddStepOp (a (Fin.last m)) γ f)

@[simp] theorem oddNonlinearODEChain_zero (a : Fin 0 → R) (γ f : PowerSeries R) :
    oddNonlinearODEChain a γ f = f := by rfl

theorem oddNonlinearODEChain_succ {m : ℕ} (a : Fin (m + 1) → R) (γ f : PowerSeries R) :
    oddNonlinearODEChain a γ f =
      oddNonlinearODEChain (fun i : Fin m ↦ a i.castSucc) γ (oddStepOp (a (Fin.last m)) γ f) :=
  by rfl

theorem oddStepOp_oddStageSeries_succ {m : ℕ} (a : Fin m → R) (j : Fin m) :
    oddStepOp (a j) (oddAnomalousDim a) (oddStageSeries a j.succ) =
      oddStageSeries a j.castSucc := by
  rw [oddStepOp_def, ← oddOuterSeries_eq, ← oddStageSeries_succ_sub]; abel

/-- Combined $m$-th order nonlinear ODE for the odd-insertion approximation:
$\prod_{j=1}^m [1 - a_j \gamma_{\mathrm{odd}}(x)(x \partial_x)] \gamma_{\mathrm{odd}}(x) = x$. -/
theorem oddNonlinearODEChain_oddAnomalousDim {m : ℕ} (a : Fin m → R) :
    oddNonlinearODEChain a (oddAnomalousDim a) (oddAnomalousDim a) = X := by
  suffices hstage : ∀ (k : ℕ) (hk : k ≤ m),
      oddNonlinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩) (oddAnomalousDim a)
        (oddStageSeries a ⟨k, by omega⟩) = X by
    simpa [oddAnomalousDim_def, Fin.last] using hstage m le_rfl
  intro k hk
  induction k with
  | zero => simp [oddNonlinearODEChain_zero]
  | succ k ih =>
    rw [oddNonlinearODEChain_succ]
    have hstep := oddStepOp_oddStageSeries_succ a ⟨k, by omega⟩
    change oddNonlinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩) (oddAnomalousDim a)
      (oddStepOp (a ⟨k, by omega⟩) (oddAnomalousDim a)
        (oddStageSeries a (⟨k, by omega⟩ : Fin m).succ)) = X
    rw [hstep]; exact ih (by omega)

end OddSystem

/-! ### Part 1b: Single-Parameter Odd-Insertion ODE, OEIS A088716, and Symbolic Resurgence -/

section OddOneParameterAndResurgence

section OddOneRing

variable {R : Type*} [CommRing R]

/-- Single-parameter ($m = 1$) odd-insertion step equation
$[1 - a_1 \gamma_{\mathrm{odd}}(x)(x\partial_x)] \gamma_{\mathrm{odd}}(x) = x$. -/
theorem oddAnomalousDim_one_stepOp (a₁ : R) :
    oddStepOp a₁ (oddAnomalousDim (![a₁] : Fin 1 → R))
      (oddAnomalousDim (![a₁] : Fin 1 → R)) = X := by
  simpa [oddNonlinearODEChain_succ] using oddNonlinearODEChain_oddAnomalousDim (![a₁] : Fin 1 → R)

/-- Single-parameter ($m = 1$) nonlinear ODE
$\gamma_{\mathrm{odd}}(x) - a_1 x \gamma_{\mathrm{odd}}(x) \gamma_{\mathrm{odd}}'(x) = x$. -/
theorem oddAnomalousDim_one_ode (a₁ : R) :
    let γ := oddAnomalousDim (![a₁] : Fin 1 → R)
    γ - C a₁ * X * γ * derivative γ = X := by
  have h := oddAnomalousDim_one_stepOp a₁
  rw [oddStepOp_def, eulerOp_def] at h; simpa [mul_assoc, mul_left_comm] using h

/-- Factored single-parameter ($m = 1$) nonlinear ODE
$\gamma_{\mathrm{odd}}(x) (1 - a_1 x \gamma_{\mathrm{odd}}'(x)) = x$. -/
theorem oddAnomalousDim_one_mul_eq_X (a₁ : R) :
    let γ := oddAnomalousDim (![a₁] : Fin 1 → R)
    γ * (1 - C a₁ * X * derivative γ) = X := by
  have h := oddAnomalousDim_one_ode a₁; dsimp only at h ⊢
  calc oddAnomalousDim ![a₁] * (1 - C a₁ * X * derivative (oddAnomalousDim ![a₁]))
      = oddAnomalousDim ![a₁] - C a₁ * X * oddAnomalousDim ![a₁] *
          derivative (oddAnomalousDim ![a₁]) := by ring
    _ = X := h

theorem coeff_zero_oddAnomalousDim_one (a₁ : R) :
    coeff 0 (oddAnomalousDim (![a₁] : Fin 1 → R)) = 0 := by simp
theorem coeff_one_oddAnomalousDim_one (a₁ : R) :
    coeff 1 (oddAnomalousDim (![a₁] : Fin 1 → R)) = 1 := by simp

/-- Nonlinear convolution recurrence for the $m = 1$ odd-insertion series:
$g_{n+2} = a_1 \sum_{k=1}^{n+1} k\, g_{n+2-k}\, g_k$. -/
theorem coeff_oddAnomalousDim_one_add_two (a₁ : R) (n : ℕ) :
    let γ := oddAnomalousDim (![a₁] : Fin 1 → R)
    coeff (n + 2) γ = a₁ * ∑ k ∈ Icc 1 (n + 1), (k : R) * coeff (n + 2 - k) γ * coeff k γ := by
  dsimp only
  rw [coeff_oddAnomalousDim, oddAnomalousDimCoeff_def, show Fin.last 1 = (0 : Fin 1).succ from rfl,
    oddStageCoeff_add_two]
  have hfil : ({i : Fin 1 | i.succ ≤ (0 : Fin 1).succ} : Finset (Fin 1)) = {0} := by
    ext i; fin_cases i; simp
  rw [hfil, sum_singleton, oddOuterCoeff_add_two]
  simp only [Matrix.cons_val_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
    ← oddAnomalousDimCoeff_def, ← coeff_oddAnomalousDim]
  congr 1; exact sum_congr rfl fun k _ ↦ by ring

end OddOneRing

/-- Real $m = 1, a_1 = 1$ odd-insertion anomalous dimension $\gamma_{\mathrm{odd}}(x) \in
\mathbb{R}\llbracket x \rrbracket$ (OEIS A088716). -/
noncomputable def oddAnomalousDim_one : PowerSeries ℝ :=
  oddAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ)

theorem oddAnomalousDim_one_def :
    oddAnomalousDim_one = oddAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ) := by rfl

@[simp] theorem constantCoeff_oddAnomalousDim_one : constantCoeff oddAnomalousDim_one = 0 :=
  constantCoeff_oddAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ)

theorem oddAnomalousDim_one_eq :
    oddAnomalousDim_one - oddAnomalousDim_one * (X * derivative oddAnomalousDim_one) = X := by
  have h := oddAnomalousDim_one_ode (1 : ℝ)
  dsimp only at h; rw [map_one, one_mul] at h
  calc oddAnomalousDim_one - oddAnomalousDim_one * (X * derivative oddAnomalousDim_one)
      = oddAnomalousDim ![1] - X * oddAnomalousDim ![1] * derivative (oddAnomalousDim ![1]) := by
        rw [oddAnomalousDim_one_def]; ring
    _ = X := h

/-- Low-order coefficients of `oddAnomalousDim_one` ($0, 1, 1, 3, 14, 85, 621$, OEIS A088716). -/
theorem coeff_oddAnomalousDim_one :
    coeff 0 oddAnomalousDim_one = 0 ∧ coeff 1 oddAnomalousDim_one = 1 ∧
    coeff 2 oddAnomalousDim_one = 1 ∧ coeff 3 oddAnomalousDim_one = 3 ∧
    coeff 4 oddAnomalousDim_one = 14 ∧ coeff 5 oddAnomalousDim_one = 85 ∧
    coeff 6 oddAnomalousDim_one = 621 := by
  have hrec : ∀ n : ℕ, coeff (n + 2) oddAnomalousDim_one =
      ∑ k ∈ Icc 1 (n + 1),
        (k : ℝ) * coeff (n + 2 - k) oddAnomalousDim_one * coeff k oddAnomalousDim_one :=
    fun n ↦ by
      simpa only [oddAnomalousDim_one_def, one_mul] using
        coeff_oddAnomalousDim_one_add_two (1 : ℝ) n
  have h0 : coeff 0 oddAnomalousDim_one = 0 := coeff_zero_oddAnomalousDim_one 1
  have h1 : coeff 1 oddAnomalousDim_one = 1 := coeff_one_oddAnomalousDim_one 1
  have h2 : coeff 2 oddAnomalousDim_one = 1 := by
    have h := hrec 0; simp only [Icc_self, sum_singleton, Nat.cast_one, h1, mul_one] at h; exact h
  have h3 : coeff 3 oddAnomalousDim_one = 3 := by
    have h := hrec 1
    rw [show (1 + 1 : ℕ) = 2 by rfl, sum_Icc_succ_top (by norm_num), Icc_self,
      sum_singleton] at h; rw [h, h1, h2]; norm_num
  have h4 : coeff 4 oddAnomalousDim_one = 14 := by
    have h := hrec 2
    rw [show (2 + 1 : ℕ) = 3 by rfl, sum_Icc_succ_top (by norm_num),
      sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton] at h; rw [h, h1, h2, h3]; norm_num
  have h5 : coeff 5 oddAnomalousDim_one = 85 := by
    have h := hrec 3
    rw [show (3 + 1 : ℕ) = 4 by rfl, sum_Icc_succ_top (by norm_num),
      sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num), Icc_self,
      sum_singleton] at h; rw [h, h1, h2, h3, h4]; norm_num
  have h6 : coeff 6 oddAnomalousDim_one = 621 := by
    have h := hrec 4
    rw [show (4 + 1 : ℕ) = 5 by rfl, sum_Icc_succ_top (by norm_num),
      sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num),
      sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton] at h
    rw [h, h1, h2, h3, h4, h5]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma oddAnomalousDim_one_asymptoticDeriv_eq {α β : ℝ}
    (hdiv : IsFactoriallyDivergent α β oddAnomalousDim_one) :
    let γ := oddAnomalousDim_one
    let A := asymptoticDeriv α β γ
    let γ₁ : PowerSeries ℝ := mk fun n ↦ coeff (n + 1) γ
    A - (A * (X * derivative γ) +
      γ₁ * (C α⁻¹ * A - C β * X * A + X ^ 2 * derivative A)) = 0 := by
  let γ : PowerSeries ℝ := oddAnomalousDim_one
  let A : PowerSeries ℝ := asymptoticDeriv α β γ
  have hγ1 : IsFactoriallyDivergent α (β + 1) γ := by
    simpa only [Nat.cast_one] using hdiv.add_nat 1
  have hA1 : asymptoticDeriv α (β + 1) γ = X * A := by
    simpa only [Nat.cast_one, pow_one] using asymptoticDeriv_add_nat hdiv 1
  have hder := congrArg (asymptoticDeriv α (β + 1)) oddAnomalousDim_one_eq
  rw [asymptoticDeriv_sub hγ1 (hγ1.mul hdiv.X_mul_derivative),
    asymptoticDeriv_mul hγ1 hdiv.X_mul_derivative, hA1, asymptoticDeriv_X_mul_derivative hdiv,
    asymptoticDeriv_X] at hder
  let γ₁ : PowerSeries ℝ := mk fun n ↦ coeff (n + 1) γ
  have hγ_fac : γ = X * γ₁ := by ext (_ | n) <;> simp [γ, γ₁, coeff_zero_eq_constantCoeff]
  have hder' : X * A - (X * A * (X * derivative γ) + (X * γ₁) *
      (C α⁻¹ * A - C β * X * A + X ^ 2 * derivative A)) = 0 := by
    simpa only [← hγ_fac] using hder
  exact X_mul_cancel (by
    rw [mul_zero, ← hder']; ring :
    X * (A - (A * (X * derivative γ) +
      γ₁ * (C α⁻¹ * A - C β * X * A + X ^ 2 * derivative A))) = X * 0)

private lemma odd_resurgence_B_coeffs (α β : ℝ) (A : PowerSeries ℝ) :
    let B : PowerSeries ℝ := C α⁻¹ * A - C β * X * A + X ^ 2 * derivative A
    coeff 0 B = α⁻¹ * coeff 0 A ∧ coeff 1 B = α⁻¹ * coeff 1 A - β * coeff 0 A ∧
    coeff 2 B = α⁻¹ * coeff 2 A + (1 - β) * coeff 1 A ∧
    coeff 3 B = α⁻¹ * coeff 3 A + (2 - β) * coeff 2 A := by
  dsimp only
  refine ⟨by simp [coeff_zero_eq_constantCoeff, pow_two], ?_, ?_, ?_⟩
  · rw [map_add, map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      show coeff 1 (X ^ 2 * derivative A) = 0 from by
        rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ by omega]]; ring
  · rw [map_add, map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      show (2 : ℕ) = 0 + 2 by rfl, coeff_X_pow_mul, coeff_derivative]; push_cast; ring
  · rw [map_add, map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      show (3 : ℕ) = 1 + 2 by rfl, coeff_X_pow_mul, coeff_derivative]; push_cast; ring

private lemma odd_resurgence_coeff_pinning {α β : ℝ} (A γ₁ D : PowerSeries ℝ)
    (hc0_ne : coeff 0 A ≠ 0)
    (hγ₁_0 : coeff 0 γ₁ = 1) (hγ₁_1 : coeff 1 γ₁ = 1)
    (hγ₁_2 : coeff 2 γ₁ = 3) (hγ₁_3 : coeff 3 γ₁ = 14)
    (hD0 : coeff 0 D = 0) (hD1 : coeff 1 D = 1) (hD2 : coeff 2 D = 2) (hD3 : coeff 3 D = 9)
    (hE : A - (A * D + γ₁ * (C α⁻¹ * A - C β * X * A + X ^ 2 * derivative A)) = 0) :
    α = 1 ∧ β = 2 ∧ coeff 1 A = -3 * coeff 0 A ∧ coeff 2 A = -(5 / 2 : ℝ) * coeff 0 A := by
  obtain ⟨hB0, hB1, hB2, hB3⟩ := odd_resurgence_B_coeffs α β A
  set B : PowerSeries ℝ := C α⁻¹ * A - C β * X * A + X ^ 2 * derivative A
  have he0 := congrArg (coeff 0) hE
  change coeff 0 A - (coeff 0 (A * D) + coeff 0 (γ₁ * B)) = 0 at he0
  rw [coeff_mul_eq_sum_range 0 A, range_one, sum_singleton, Nat.sub_zero, hD0, mul_zero,
    zero_add, coeff_mul_eq_sum_range 0 γ₁, range_one, sum_singleton, Nat.sub_zero, hγ₁_0, hB0,
    one_mul] at he0
  have hα_inv : α⁻¹ = 1 := by
    have h1 : 1 - α⁻¹ = 0 :=
      (mul_eq_zero.mp (by linarith : (1 - α⁻¹) * coeff 0 A = 0)).resolve_right hc0_ne
    linarith
  have hα : α = 1 := inv_eq_one.mp hα_inv
  have he1 := congrArg (coeff 1) hE
  change coeff 1 A - (coeff 1 (A * D) + coeff 1 (γ₁ * B)) = 0 at he1
  rw [coeff_mul_eq_sum_range 1 A, sum_range_succ, range_one, sum_singleton, Nat.sub_zero,
    Nat.sub_self, hD0, hD1, coeff_mul_eq_sum_range 1 γ₁, sum_range_succ, range_one,
    sum_singleton, Nat.sub_zero, Nat.sub_self, hγ₁_0, hγ₁_1, hB0, hB1, hα_inv] at he1
  have hβ : β = 2 := by
    have h1 : β - 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (β - 2) * coeff 0 A = 0)).resolve_right hc0_ne
    linarith
  have he2 := congrArg (coeff 2) hE
  change coeff 2 A - (coeff 2 (A * D) + coeff 2 (γ₁ * B)) = 0 at he2
  rw [coeff_mul_eq_sum_range 2 A, sum_range_succ, sum_range_succ, range_one, sum_singleton,
    coeff_mul_eq_sum_range 2 γ₁, sum_range_succ, sum_range_succ, range_one, sum_singleton] at he2
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self] at he2
  rw [hD0, hD1, hD2, hγ₁_0, hγ₁_1, hγ₁_2, hB0, hB1, hB2, hα_inv, hβ] at he2
  have hc1_eq : coeff 1 A = -3 * coeff 0 A := by linarith
  have he3 := congrArg (coeff 3) hE
  change coeff 3 A - (coeff 3 (A * D) + coeff 3 (γ₁ * B)) = 0 at he3
  rw [coeff_mul_eq_sum_range 3 A, sum_range_succ, sum_range_succ, sum_range_succ, range_one,
    sum_singleton, coeff_mul_eq_sum_range 3 γ₁, sum_range_succ, sum_range_succ, sum_range_succ,
    range_one, sum_singleton] at he3
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self] at he3
  rw [hD0, hD1, hD2, hD3, hγ₁_0, hγ₁_1, hγ₁_2, hγ₁_3, hB0, hB1, hB2, hB3, hα_inv, hβ] at he3
  exact ⟨hα, hβ, hc1_eq, by linarith⟩

private lemma odd_resurgence_cubic_bound {x : ℝ} (hx : 2 ≤ x) :
    0 < (x - 1) * x * (x + 1) ∧ (1 / 2 : ℝ) * x ^ 3 ≤ (x - 1) * x * (x + 1) := by
  have hsq : (1 / 2 : ℝ) * x ^ 2 ≤ (x - 1) * (x + 1) := by nlinarith
  have hmul : ((1 / 2 : ℝ) * x ^ 2) * x ≤ ((x - 1) * (x + 1)) * x :=
    mul_le_mul_of_nonneg_right hsq (by linarith)
  exact ⟨mul_pos (mul_pos (by linarith) (by linarith)) (by linarith),
    by convert hmul using 1 <;> ring⟩

private lemma factorialScale_one_two (m : ℕ) :
    Asymptotics.factorialScale 1 2 (m : ℝ) = ((m + 1).factorial : ℝ) := by
  rw [Asymptotics.factorialScale_apply, Real.one_rpow, one_mul,
    show (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

private lemma odd_resurgence_ratio_isBigO {S : ℝ} (hS : S ≠ 0) :
    (fun n : ℕ ↦ (S * ((n + 1).factorial : ℝ))⁻¹ *
        Asymptotics.factorialScale 1 2 ((n : ℝ) - (3 : ℕ))) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * |S|⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hfac_eq : ((n + 1).factorial : ℝ) =
      ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel_right, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one]; ring
  have hfs3 :
      Asymptotics.factorialScale 1 2 ((n : ℝ) - (3 : ℕ)) = ((n - 2).factorial : ℝ) := by
    rw [Asymptotics.factorialScale_apply, Real.one_rpow, one_mul,
      show (n : ℝ) - (3 : ℕ) + 2 = ((n - 2 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hfac_n2 : ((n - 2).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hdiv_eq : (S * ((n + 1).factorial : ℝ))⁻¹ *
        Asymptotics.factorialScale 1 2 ((n : ℝ) - (3 : ℕ)) =
      S⁻¹ * (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
    rw [hfs3, hfac_eq]
    field_simp [hS, hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0), hfac_n2]
  obtain ⟨hden_pos, hden_ge⟩ := odd_resurgence_cubic_bound hn2
  have hinv_le : (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))⁻¹ ≤ 2 * ((n : ℝ) ^ 3)⁻¹ := by
    rw [show 2 * ((n : ℝ) ^ 3)⁻¹ = ((1 / 2 : ℝ) * (n : ℝ) ^ 3)⁻¹ by ring]
    exact inv_anti₀ (mul_pos (by norm_num) (pow_pos hn_pos 3)) hden_ge
  rw [hdiv_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_inv,
    abs_of_pos hden_pos, abs_of_pos (inv_pos.mpr (pow_pos hn_pos 3))]
  calc |S|⁻¹ * (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))⁻¹
      ≤ |S|⁻¹ * (2 * ((n : ℝ) ^ 3)⁻¹) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 * |S|⁻¹ * ((n : ℝ) ^ 3)⁻¹ := by ring

/-- Symbolic resurgence theorem for $\gamma_{\mathrm{odd}}$ (Section 3.1.3, lines 632–635):
assuming $\gamma_{\mathrm{odd}} \in \mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ with
non-vanishing Stokes prefactor $S = [x^0]\mathcal{A}^\alpha_\beta \gamma_{\mathrm{odd}} \ne 0$,
applying $\mathcal{A}^\alpha_{\beta + 1}$ to $\gamma_{\mathrm{odd}} - \gamma_{\mathrm{odd}} (x
\gamma_{\mathrm{odd}}') = x$ forces $\alpha = 1$, $\beta = 2$, $c_1 = -3 S$, $c_2 =
-\frac{5}{2} S$, and the normalized asymptotic expansion
$g_n^{\mathrm{odd}} / (S (n + 1)!) = 1 - \frac{3}{n + 1} - \frac{5/2}{n(n + 1)} + O(n^{-3})$. -/
theorem oddAnomalousDim_one_resurgence_asymptotics {α β : ℝ}
    (hdiv : IsFactoriallyDivergent α β oddAnomalousDim_one)
    (hS : constantCoeff (asymptoticDeriv α β oddAnomalousDim_one) ≠ 0) :
    α = 1 ∧ β = 2 ∧
    let A := asymptoticDeriv 1 2 oddAnomalousDim_one
    let S := constantCoeff A
    coeff 1 A = -3 * S ∧ coeff 2 A = -(5 / 2 : ℝ) * S ∧
    (fun n : ℕ ↦ coeff n oddAnomalousDim_one / (S * ((n + 1).factorial : ℝ)) -
        (1 - 3 / ((n : ℝ) + 1) - (5 / 2) / ((n : ℝ) * ((n : ℝ) + 1)))) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) := by
  let γ : PowerSeries ℝ := oddAnomalousDim_one
  let A : PowerSeries ℝ := asymptoticDeriv α β γ
  let γ₁ : PowerSeries ℝ := mk fun n ↦ coeff (n + 1) γ
  obtain ⟨_, hg1, hg2, hg3, hg4, _, _⟩ := coeff_oddAnomalousDim_one
  have hc0_ne : coeff 0 A ≠ 0 := by simpa [A, γ, coeff_zero_eq_constantCoeff] using hS
  have hXγ'_2 : coeff 2 (X * derivative γ) = 2 := by
    rw [coeff_succ_X_mul, coeff_derivative, show (1 + 1 : ℕ) = 2 by rfl]
    simp [γ, hg2]; norm_num
  have hXγ'_3 : coeff 3 (X * derivative γ) = 9 := by
    rw [coeff_succ_X_mul, coeff_derivative, show (2 + 1 : ℕ) = 3 by rfl]
    simp [γ, hg3]; norm_num
  obtain ⟨hα, hβ, hc1_eq, hc2_eq⟩ := odd_resurgence_coeff_pinning A γ₁ (X * derivative γ)
    hc0_ne (by simp [γ₁, γ, hg1]) (by simp [γ₁, γ, hg2]) (by simp [γ₁, γ, hg3])
    (by simp [γ₁, γ, hg4]) (by simp) (by rw [coeff_succ_X_mul, coeff_derivative]; simp [γ, hg1])
    hXγ'_2 hXγ'_3 (oddAnomalousDim_one_asymptoticDeriv_eq hdiv)
  have hc1_12 : coeff 1 (asymptoticDeriv 1 2 oddAnomalousDim_one) =
      -3 * constantCoeff (asymptoticDeriv 1 2 oddAnomalousDim_one) := by
    simpa only [A, γ, hα, hβ, coeff_zero_eq_constantCoeff] using hc1_eq
  have hc2_12 : coeff 2 (asymptoticDeriv 1 2 oddAnomalousDim_one) =
      -(5 / 2 : ℝ) * constantCoeff (asymptoticDeriv 1 2 oddAnomalousDim_one) := by
    simpa only [A, γ, hα, hβ, coeff_zero_eq_constantCoeff] using hc2_eq
  refine ⟨hα, hβ, hc1_12, hc2_12, ?_⟩
  let A₁₂ := asymptoticDeriv 1 2 oddAnomalousDim_one
  let S := constantCoeff A₁₂
  have hS12 : S ≠ 0 := by simpa only [S, A₁₂, ← hα, ← hβ] using hS
  have hexp := hasFactorialExpansion_asymptoticDeriv (by rwa [hα, hβ] at hdiv)
  have hrem := Asymptotics.hasPoincareExpansion_iff.mp
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp (hasFactorialExpansion_iff.mp hexp).2 3)
  refine (((Asymptotics.isBigO_refl (fun n : ℕ ↦ (S * ((n + 1).factorial : ℝ))⁻¹)
    atTop).mul hrem).trans (odd_resurgence_ratio_isBigO hS12)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_n : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfac_n1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    simp only [Nat.add_sub_cancel_right, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
  have hfs1 : Asymptotics.factorialScale 1 2 ((n : ℝ) - 1) = (n.factorial : ℝ) := by
    have h := factorialScale_one_two (n - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.sub_add_cancel (by omega)] at h
  have hfs2 : Asymptotics.factorialScale 1 2 ((n : ℝ) - 2) = ((n - 1).factorial : ℝ) := by
    have h := factorialScale_one_two (n - 2)
    rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, show n - 2 + 1 = n - 1 by omega] at h
  have hA0 : coeff 0 A₁₂ = S := congrFun coeff_zero_eq_constantCoeff A₁₂
  have hsum3 : ∑ k ∈ range 3,
        Asymptotics.factorialScale 1 2 ((n : ℝ) - (k : ℝ)) • coeff k A₁₂ =
      ((n + 1).factorial : ℝ) * S + (n.factorial : ℝ) * (-3 * S) +
        ((n - 1).factorial : ℝ) * (-(5 / 2 : ℝ) * S) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
    rw [factorialScale_one_two n, hfs1, hfs2, hA0, hc1_12, hc2_12]
  change (S * ((n + 1).factorial : ℝ))⁻¹ * (coeff n oddAnomalousDim_one -
      ∑ k ∈ range 3, Asymptotics.factorialScale 1 2 ((n : ℝ) - (k : ℝ)) • coeff k A₁₂) =
    coeff n oddAnomalousDim_one / (S * ((n + 1).factorial : ℝ)) -
      (1 - 3 / ((n : ℝ) + 1) - (5 / 2) / ((n : ℝ) * ((n : ℝ) + 1)))
  rw [hsum3, hfac_n, hfac_n1]
  have hfn1_ne : ((n - 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp [hS12, hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0), hfn1_ne]; ring

end OddOneParameterAndResurgence

/-! ### Part 2: Chord / Leaf-Tubing Linear Differential System -/

section ChordSystem

variable {R : Type*} [CommRing R]

/-- Zero-constant-term formal power series solution `(γ, L)` of the $m$-parameter chord /
leaf-tubing linear differential system:
$\gamma(x) = x + \sum_{k=1}^m L_k(x)$ and
$L_j(x) = a_j x (2x\partial_x - 1)(x + \sum_{i \le j} L_i(x))$. -/
structure IsChordSolution {m : ℕ} (a : Fin m → R) (γ : PowerSeries R)
    (L : Fin m → PowerSeries R) : Prop where
  /-- Perturbative normalization $[x^0] \gamma = 0$. -/
  constantCoeff_γ : constantCoeff γ = 0
  /-- Perturbative normalization $[x^0] L_j = 0$ for each $j$. -/
  constantCoeff_L : ∀ j : Fin m, constantCoeff (L j) = 0
  /-- Decomposition $\gamma(x) = x + \sum_{k=1}^m L_k(x)$. -/
  γ_eq : γ = X + ∑ k : Fin m, L k
  /-- Linear differential relation
  $L_j(x) = a_j x (2x \partial_x - 1)(x + \sum_{i \le j} L_i(x))$. -/
  L_eq : ∀ j : Fin m, L j = C (a j) * X * pointingOp (X + ∑ i : Fin m with i ≤ j, L i)

/-- Dynamic-programming table up to degree $N$ for the $m$-parameter chord / leaf-tubing linear
differential system. -/
def chordRecUpTo {m : ℕ} (a : Fin m → R) :
    ∀ N : ℕ, Fin (N + 1) → (Fin m → R) × (Fin (m + 1) → R)
  | 0 => fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)
  | 1 => fun i ↦ if i.1 = 0 then (fun _ ↦ 0, fun _ ↦ 0) else (fun _ ↦ 0, fun _ ↦ 1)
  | N + 2 =>
      let prev := chordRecUpTo a (N + 1)
      fun i ↦
        if h : i.1 < N + 2 then prev ⟨i.1, h⟩
        else
          let L : Fin m → R := fun j ↦
            a j * ((2 * ((N + 1 : ℕ) : R) - 1) * (prev (Fin.last (N + 1))).2 j.succ)
          let G : Fin (m + 1) → R := fun j ↦ ∑ idx : Fin m with idx.succ ≤ j, L idx
          (L, G)

/-- Coefficient $[x^n] L_j^{\mathrm{chord}}(x)$ of the $j$-th chord outer-label series. -/
def chordOuterCoeff {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) : R :=
  (chordRecUpTo a n (Fin.last n)).1 j

/-- Coefficient $[x^n] \gamma_j^{\mathrm{chord}}(x)$ of the $j$-th cumulative chord stage
series. -/
def chordStageCoeff {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) : R :=
  (chordRecUpTo a n (Fin.last n)).2 j

/-- Coefficient $[x^n] \gamma_{\mathrm{chord}}(x)$ of the chord anomalous dimension. -/
def chordAnomalousDimCoeff {m : ℕ} (a : Fin m → R) (n : ℕ) : R :=
  chordStageCoeff a (Fin.last m) n

theorem chordAnomalousDimCoeff_def {m : ℕ} (a : Fin m → R) (n : ℕ) :
    chordAnomalousDimCoeff a n = chordStageCoeff a (Fin.last m) n := by rfl

@[simp] theorem chordOuterCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chordOuterCoeff a j 0 = 0 := by rfl
@[simp] theorem chordOuterCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chordOuterCoeff a j 1 = 0 := by rfl
@[simp] theorem chordStageCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chordStageCoeff a j 0 = 0 := by rfl
@[simp] theorem chordStageCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chordStageCoeff a j 1 = 1 := by rfl
@[simp] theorem chordAnomalousDimCoeff_zero {m : ℕ} (a : Fin m → R) :
    chordAnomalousDimCoeff a 0 = 0 := by rfl
@[simp] theorem chordAnomalousDimCoeff_one {m : ℕ} (a : Fin m → R) :
    chordAnomalousDimCoeff a 1 = 1 := by rfl

theorem chordOuterCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    chordOuterCoeff a j (n + 2) =
      a j * ((2 * ((n + 1 : ℕ) : R) - 1) * chordStageCoeff a j.succ (n + 1)) := by
  change (chordRecUpTo a (n + 2) (Fin.last (n + 2))).1 j = _
  simp only [chordRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]; rfl

theorem chordStageCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    chordStageCoeff a j (n + 2) =
      ∑ i : Fin m with i.succ ≤ j, chordOuterCoeff a i (n + 2) := by
  change (chordRecUpTo a (n + 2) (Fin.last (n + 2))).2 j =
    ∑ i : Fin m with i.succ ≤ j, (chordRecUpTo a (n + 2) (Fin.last (n + 2))).1 i
  simp only [chordRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]

theorem chordStageCoeff_zero_stage {m : ℕ} (a : Fin m → R) (n : ℕ) :
    chordStageCoeff a 0 n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n <;> simp [chordStageCoeff_add_two, Fin.succ_ne_zero]

/-- Ring-homomorphism naturality of the chord anomalous-dimension coefficients. -/
theorem map_chordAnomalousDimCoeff {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ}
    (a : Fin m → R) (n : ℕ) :
    f (chordAnomalousDimCoeff a n) = chordAnomalousDimCoeff (fun i ↦ f (a i)) n := by
  suffices hboth : ∀ n : ℕ,
      (∀ j : Fin m, f (chordOuterCoeff a j n) = chordOuterCoeff (fun i ↦ f (a i)) j n) ∧
      (∀ j : Fin (m + 1),
        f (chordStageCoeff a j n) = chordStageCoeff (fun i ↦ f (a i)) j n) from
    (hboth n).2 (Fin.last m)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hL : ∀ j : Fin m, f (chordOuterCoeff a j (k + 2)) =
          chordOuterCoeff (fun i ↦ f (a i)) j (k + 2) := fun j ↦ by
        rw [chordOuterCoeff_add_two, chordOuterCoeff_add_two, map_mul, map_mul, map_sub,
          map_mul, map_ofNat, map_natCast, map_one, ih.2 j.succ]
      refine ⟨hL, fun j ↦ ?_⟩
      rw [chordStageCoeff_add_two, chordStageCoeff_add_two, map_sum]
      exact sum_congr rfl fun i _ ↦ hL i

/-- The $j$-th outer-label formal power series $L_j^{\mathrm{chord}}(x)$ of the chord /
leaf-tubing approximation. -/
def chordOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) : PowerSeries R := mk (chordOuterCoeff a j)

/-- The $j$-th cumulative stage formal power series $\gamma_j^{\mathrm{chord}}(x)$ of the chord
approximation. -/
def chordStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) : PowerSeries R :=
  mk (chordStageCoeff a j)

/-- The formal power series anomalous dimension $\gamma_{\mathrm{chord}}(x)$ solving the
$m$-parameter chord / leaf-tubing linear differential system. -/
def chordAnomalousDim {m : ℕ} (a : Fin m → R) : PowerSeries R := chordStageSeries a (Fin.last m)

theorem chordOuterSeries_def {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chordOuterSeries a j = mk (chordOuterCoeff a j) := by rfl
theorem chordStageSeries_def {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chordStageSeries a j = mk (chordStageCoeff a j) := by rfl
theorem chordAnomalousDim_def {m : ℕ} (a : Fin m → R) :
    chordAnomalousDim a = chordStageSeries a (Fin.last m) := by rfl

@[simp] theorem coeff_chordOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    coeff n (chordOuterSeries a j) = chordOuterCoeff a j n := coeff_mk n _
@[simp] theorem coeff_chordStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    coeff n (chordStageSeries a j) = chordStageCoeff a j n := coeff_mk n _
@[simp] theorem coeff_chordAnomalousDim {m : ℕ} (a : Fin m → R) (n : ℕ) :
    coeff n (chordAnomalousDim a) = chordAnomalousDimCoeff a n := by
  rw [chordAnomalousDim_def, coeff_chordStageSeries, chordAnomalousDimCoeff_def]
@[simp] theorem constantCoeff_chordOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) :
    constantCoeff (chordOuterSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_chordOuterSeries, chordOuterCoeff_zero]
@[simp] theorem constantCoeff_chordStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    constantCoeff (chordStageSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_chordStageSeries, chordStageCoeff_zero]
@[simp] theorem constantCoeff_chordAnomalousDim {m : ℕ} (a : Fin m → R) :
    constantCoeff (chordAnomalousDim a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_chordAnomalousDim, chordAnomalousDimCoeff_zero]
@[simp] theorem chordStageSeries_zero {m : ℕ} (a : Fin m → R) : chordStageSeries a 0 = X := by
  ext n; rw [coeff_chordStageSeries, chordStageCoeff_zero_stage, coeff_X]

theorem chordStageSeries_eq_X_add_sum {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chordStageSeries a j = X + ∑ i : Fin m with i.succ ≤ j, chordOuterSeries a i := by
  ext (_ | _ | n)
  · simp
  · simp
  · rw [coeff_chordStageSeries, map_add, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega,
      zero_add, map_sum, chordStageCoeff_add_two]
    exact sum_congr rfl fun i _ ↦ (coeff_chordOuterSeries a i (n + 2)).symm

theorem chordStageSeries_succ_sub {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chordStageSeries a j.succ - chordStageSeries a j.castSucc = chordOuterSeries a j := by
  rw [chordStageSeries_eq_X_add_sum a j.succ, chordStageSeries_eq_X_add_sum a j.castSucc]
  have hsplit : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
      insert j ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hsplit, sum_insert (by simp [Fin.le_def, Fin.val_castSucc])]; abel

theorem chordOuterSeries_eq {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chordOuterSeries a j = C (a j) * X * pointingOp (chordStageSeries a j.succ) := by
  ext (_ | _ | n)
  · simp
  · rw [coeff_chordOuterSeries, chordOuterCoeff_one, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_pointingOp, Nat.cast_zero, mul_zero, zero_sub,
      show coeff 0 (chordStageSeries a j.succ) = 0 from by simp, mul_zero, mul_zero]
  · rw [coeff_chordOuterSeries, chordOuterCoeff_add_two, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, coeff_pointingOp, coeff_chordStageSeries]

/-- `(chordAnomalousDim a, chordOuterSeries a)` solves the $m$-parameter chord / leaf-tubing
linear differential system. -/
theorem isChordSolution_chordAnomalousDim {m : ℕ} (a : Fin m → R) :
    IsChordSolution a (chordAnomalousDim a) (chordOuterSeries a) where
  constantCoeff_γ := constantCoeff_chordAnomalousDim a
  constantCoeff_L := constantCoeff_chordOuterSeries a
  γ_eq := by
    rw [chordAnomalousDim_def, chordStageSeries_eq_X_add_sum]
    have hfil : ({i : Fin m | i.succ ≤ Fin.last m} : Finset (Fin m)) = univ := by
      ext i; simp [Fin.le_last]
    rw [hfil]
  L_eq j := by
    rw [chordOuterSeries_eq, chordStageSeries_eq_X_add_sum]
    have hfil : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
        ({i : Fin m | i ≤ j} : Finset (Fin m)) := by ext i; simp [Fin.succ_le_succ_iff]
    rw [hfil]

/-- Uniqueness of the zero-constant-term power series solution to the $m$-parameter chord /
leaf-tubing linear differential system. -/
theorem eq_chordAnomalousDim_of_isChordSolution {m : ℕ} {a : Fin m → R} {γ : PowerSeries R}
    {L : Fin m → PowerSeries R} (h : IsChordSolution a γ L) :
    γ = chordAnomalousDim a ∧ L = chordOuterSeries a := by
  have hmain : ∀ n : ℕ,
      coeff n γ = chordAnomalousDimCoeff a n ∧
      ∀ j : Fin m, coeff n (L j) = chordOuterCoeff a j n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact ⟨by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_γ, chordAnomalousDimCoeff_zero],
          fun j ↦ by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_L j, chordOuterCoeff_zero]⟩
      · have hL1 : ∀ j : Fin m, coeff 1 (L j) = 0 := fun j ↦ by
          rw [h.L_eq j, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_pointingOp, Nat.cast_zero,
            mul_zero, zero_sub, map_add, coeff_X, ite_eq_right_iff.mpr fun h0 ↦ by omega,
            zero_add, map_sum, sum_eq_zero fun i _ ↦ by
              rw [coeff_zero_eq_constantCoeff, h.constantCoeff_L i], mul_zero, mul_zero]
        refine ⟨?_, fun j ↦ by rw [hL1 j, chordOuterCoeff_one]⟩
        rw [h.γ_eq, map_add, coeff_X, ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1, map_sum,
          sum_eq_zero fun j _ ↦ hL1 j, add_zero, chordAnomalousDimCoeff_one]
      · have hLn : ∀ j : Fin m, coeff (n + 2) (L j) = chordOuterCoeff a j (n + 2) := fun j ↦ by
          have h1 := congrArg (coeff (n + 2)) (h.L_eq j)
          have h2 := congrArg (coeff (n + 2)) ((isChordSolution_chordAnomalousDim a).L_eq j)
          rw [coeff_chordOuterSeries] at h2
          rw [h1, h2, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_pointingOp, mul_assoc,
            coeff_C_mul, coeff_succ_X_mul, coeff_pointingOp]
          congr 2; simp only [map_add, map_sum, coeff_chordOuterSeries]; congr 1
          exact sum_congr rfl fun i _ ↦ (ih (n + 1) (by omega)).2 i
        refine ⟨?_, hLn⟩
        have hγ1 := congrArg (coeff (n + 2)) h.γ_eq
        have hγ2 := congrArg (coeff (n + 2)) (isChordSolution_chordAnomalousDim a).γ_eq
        rw [coeff_chordAnomalousDim] at hγ2
        rw [hγ1, hγ2, map_add, map_add, map_sum, map_sum]
        congr 1; exact sum_congr rfl fun k _ ↦ by rw [hLn k, coeff_chordOuterSeries]
  exact ⟨PowerSeries.ext fun n ↦ by rw [(hmain n).1, coeff_chordAnomalousDim],
    funext fun j ↦ PowerSeries.ext fun n ↦ by rw [(hmain n).2 j, coeff_chordOuterSeries]⟩

/-- Existence and uniqueness of the zero-constant-term formal power series solution to the
$m$-parameter chord / leaf-tubing linear differential system. -/
theorem existsUnique_chordSolution {m : ℕ} (a : Fin m → R) :
    ∃! p : PowerSeries R × (Fin m → PowerSeries R), IsChordSolution a p.1 p.2 :=
  ⟨(chordAnomalousDim a, chordOuterSeries a), isChordSolution_chordAnomalousDim a,
    fun ⟨_, _⟩ h ↦ Prod.ext (eq_chordAnomalousDim_of_isChordSolution h).1
      (eq_chordAnomalousDim_of_isChordSolution h).2⟩

/-- Single linear differential operator $f \mapsto f - a x (2 x \partial_x - 1) f$ for the chord
/ leaf-tubing approximation. -/
noncomputable def chordStepOp (a : R) (f : PowerSeries R) : PowerSeries R :=
  f - C a * X * pointingOp f

theorem chordStepOp_def (a : R) (f : PowerSeries R) :
    chordStepOp a f = f - C a * X * pointingOp f := by rfl

@[simp] theorem coeff_chordStepOp (n : ℕ) (a : R) (f : PowerSeries R) :
    coeff n (chordStepOp a f) = coeff n f - a * coeff n (X * pointingOp f) := by
  rw [chordStepOp_def, map_sub, mul_assoc, coeff_C_mul]

/-- Ordered linear operator product $\prod_{j=1}^m [1 - a_j x (2 x \partial_x - 1)] f(x)$
applied from $j = m$ down to $j = 1$. -/
noncomputable def chordLinearODEChain :
    ∀ {m : ℕ}, (Fin m → R) → PowerSeries R → PowerSeries R
  | 0, _, f => f
  | m + 1, a, f =>
      chordLinearODEChain (fun i : Fin m ↦ a i.castSucc) (chordStepOp (a (Fin.last m)) f)

@[simp] theorem chordLinearODEChain_zero (a : Fin 0 → R) (f : PowerSeries R) :
    chordLinearODEChain a f = f := by rfl

theorem chordLinearODEChain_succ {m : ℕ} (a : Fin (m + 1) → R) (f : PowerSeries R) :
    chordLinearODEChain a f =
      chordLinearODEChain (fun i : Fin m ↦ a i.castSucc) (chordStepOp (a (Fin.last m)) f) :=
  by rfl

theorem chordStepOp_chordStageSeries_succ {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chordStepOp (a j) (chordStageSeries a j.succ) = chordStageSeries a j.castSucc := by
  rw [chordStepOp_def, ← chordOuterSeries_eq, ← chordStageSeries_succ_sub]; abel

/-- Combined $m$-th order linear ODE for the chord / leaf-tubing approximation:
$\prod_{j=1}^m [1 - a_j x (2 x \partial_x - 1)] \gamma_{\mathrm{chord}}(x) = x$. -/
theorem chordLinearODEChain_chordAnomalousDim {m : ℕ} (a : Fin m → R) :
    chordLinearODEChain a (chordAnomalousDim a) = X := by
  suffices hstage : ∀ (k : ℕ) (hk : k ≤ m),
      chordLinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩)
        (chordStageSeries a ⟨k, by omega⟩) = X by
    simpa [chordAnomalousDim_def, Fin.last] using hstage m le_rfl
  intro k hk
  induction k with
  | zero => simp [chordLinearODEChain_zero]
  | succ k ih =>
    rw [chordLinearODEChain_succ]
    have hstep := chordStepOp_chordStageSeries_succ a ⟨k, by omega⟩
    change chordLinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩)
      (chordStepOp (a ⟨k, by omega⟩) (chordStageSeries a (⟨k, by omega⟩ : Fin m).succ)) = X
    rw [hstep]; exact ih (by omega)

end ChordSystem

/-! ### Part 2b: Single-Parameter Chord ODE, Double Factorials, and Yukawa Comparison -/

section ChordOneParameterAndAsymptotics

section ChordOneRing

variable {R : Type*} [CommRing R]

/-- Single-parameter ($m = 1$) chord step equation
$[1 - a_1 x (2 x \partial_x - 1)] \gamma_{\mathrm{chord}}(x) = x$. -/
theorem chordAnomalousDim_one_stepOp (a₁ : R) :
    chordStepOp a₁ (chordAnomalousDim (![a₁] : Fin 1 → R)) = X := by
  simpa [chordLinearODEChain_succ] using chordLinearODEChain_chordAnomalousDim (![a₁] : Fin 1 → R)

/-- Single-parameter ($m = 1$) linear ODE:
$(1 + a_1 x) \gamma_{\mathrm{chord}}(x) - 2 a_1 x^2 \gamma_{\mathrm{chord}}'(x) = x$. -/
theorem chordAnomalousDim_one_ode (a₁ : R) :
    let γ := chordAnomalousDim (![a₁] : Fin 1 → R)
    (1 + C a₁ * X) * γ - 2 * C a₁ * X ^ 2 * derivative γ = X := by
  have h := chordAnomalousDim_one_stepOp a₁
  rw [chordStepOp_def, pointingOp_def] at h; dsimp only
  calc (1 + C a₁ * X) * chordAnomalousDim ![a₁] -
          2 * C a₁ * X ^ 2 * derivative (chordAnomalousDim ![a₁])
      = chordAnomalousDim ![a₁] - C a₁ * X *
          (2 * (X * derivative (chordAnomalousDim ![a₁])) - chordAnomalousDim ![a₁]) := by ring
    _ = X := h

theorem coeff_zero_chordAnomalousDim_one (a₁ : R) :
    coeff 0 (chordAnomalousDim (![a₁] : Fin 1 → R)) = 0 := by simp
theorem coeff_one_chordAnomalousDim_one (a₁ : R) :
    coeff 1 (chordAnomalousDim (![a₁] : Fin 1 → R)) = 1 := by simp

theorem coeff_chordAnomalousDim_one_add_two (a₁ : R) (n : ℕ) :
    coeff (n + 2) (chordAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ * (2 * (n : R) + 1) * coeff (n + 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) := by
  have h := congrArg (coeff (n + 2)) (chordAnomalousDim_one_ode a₁)
  have h2C : (2 : PowerSeries R) = C (2 : R) := (map_ofNat C 2).symm
  rw [map_sub, add_mul, one_mul, map_add, mul_assoc (C a₁) X, coeff_C_mul, coeff_succ_X_mul,
    h2C, ← map_mul, mul_assoc (C (2 * a₁)) (X ^ 2), coeff_C_mul, coeff_X_pow_mul,
    coeff_derivative, coeff_X, ite_eq_right_iff.mpr fun h0 ↦ by omega] at h
  calc coeff (n + 2) (chordAnomalousDim (![a₁] : Fin 1 → R))
      = (coeff (n + 2) (chordAnomalousDim (![a₁] : Fin 1 → R)) +
          a₁ * coeff (n + 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) -
          2 * a₁ * (coeff (n + 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) * ((n : R) + 1))) +
          a₁ * (2 * (n : R) + 1) * coeff (n + 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) := by
        ring
    _ = a₁ * (2 * (n : R) + 1) * coeff (n + 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) := by
        rw [h, zero_add]

/-- Difference equation for the $m = 1$ chord series:
$g_n = a_1 (2n - 3) g_{n-1}$ for all $n \ge 2$. -/
theorem coeff_chordAnomalousDim_one_rec (a₁ : R) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (chordAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ * (2 * ((n - 2 : ℕ) : R) + 1) *
        coeff (n - 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [add_comm] using coeff_chordAnomalousDim_one_add_two a₁ k

private theorem doubleFactorial_two_mul_add_one (n : ℕ) :
    (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
  rcases n with _ | n
  · decide
  · rw [show 2 * (n + 1 + 1) - 1 = (2 * n + 1) + 2 by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_two]
    ring_nf

/-- Explicit double-factorial formula for all $n + 1 \ge 1$:
$[x^{n+1}] \gamma_{\mathrm{chord}}(x) = a_1^n (2n - 1)!!$ (counting leaf tubings of plane rooted
trees of size $n + 1$, or rooted chord diagrams with $n$ chords). -/
theorem coeff_succ_chordAnomalousDim_one (a₁ : R) (n : ℕ) :
    coeff (n + 1) (chordAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ ^ n * ((2 * n - 1 : ℕ)‼ : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coeff_chordAnomalousDim_one_add_two, ih, pow_succ, doubleFactorial_two_mul_add_one,
      Nat.cast_mul]; push_cast; ring

/-- Explicit double-factorial coefficient formula for $n \ge 1$:
$[x^n] \gamma_{\mathrm{chord}}(x) = a_1^{n-1} (2n - 3)!!$. -/
theorem coeff_chordAnomalousDim_one (a₁ : R) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (chordAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ ^ (n - 1) * ((2 * n - 3 : ℕ)‼ : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, show 2 * (k + 1) - 3 = 2 * k - 1 by omega]
  exact coeff_succ_chordAnomalousDim_one a₁ k

end ChordOneRing

/-- Real $m = 1, a_1 = 1$ chord / leaf-tubing anomalous dimension $\gamma_{\mathrm{chord}}(x) \in
\mathbb{R}\llbracket x \rrbracket$. -/
noncomputable def chordAnomalousDim_one : PowerSeries ℝ :=
  chordAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ)

theorem chordAnomalousDim_one_def :
    chordAnomalousDim_one = chordAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ) := by rfl

@[simp] theorem constantCoeff_chordAnomalousDim_one : constantCoeff chordAnomalousDim_one = 0 :=
  constantCoeff_chordAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ)

/-- At $m = 1, a_1 = 1$ over $\mathbb{R}$,
$\gamma_{\mathrm{chord}}(x) = \sum_{n \ge 1} (2n - 3)!!\, x^n = x C_{\mathrm{double}}(x)$. -/
theorem chordAnomalousDim_one_eq_X_mul_doubleFactorialSeries :
    chordAnomalousDim_one = X * doubleFactorialSeries := by
  ext (_ | n)
  · simp [chordAnomalousDim_one_def]
  · rw [chordAnomalousDim_one_def, coeff_succ_chordAnomalousDim_one, one_pow, one_mul,
      coeff_succ_X_mul, coeff_doubleFactorialSeries]

/-- Gamma representation: for all $n \ge 1$,
$[x^n] \gamma_{\mathrm{chord}}(x) = \frac{2^{n - 1/2} \Gamma(n - 1/2)}{\sqrt{2\pi}}$. -/
theorem coeff_chordAnomalousDim_one_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    coeff n chordAnomalousDim_one =
      (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) / Real.sqrt (2 * Real.pi) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcast : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  have hpow : (2 : ℝ) ^ ((k : ℝ) + 1 / 2) = (2 : ℝ) ^ k * Real.sqrt 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [chordAnomalousDim_one_def, coeff_succ_chordAnomalousDim_one, one_pow, one_mul, hcast,
    Real.Gamma_nat_add_half k, hpow, Real.sqrt_mul two_pos.le]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private theorem hasFactorialExpansion_chordAnomalousDim_one :
    HasFactorialExpansion 2 (-1 / 2) chordAnomalousDim_one
      (fun k ↦ coeff k (asymptoticDeriv 2 (1 / 2) doubleFactorialSeries)) := by
  rw [chordAnomalousDim_one_eq_X_mul_doubleFactorialSeries]
  refine hasFactorialExpansion_X_mul_sub_one ?_
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  exact hasFactorialExpansion_asymptoticDeriv isFactoriallyDivergent_doubleFactorialSeries

/-- Unconditional factorial divergence $\gamma_{\mathrm{chord}} \in \mathbb{R}^2_{-1/2}\llbracket
x \rrbracket$ for $m = 1, a_1 = 1$. -/
theorem isFactoriallyDivergent_chordAnomalousDim_one :
    IsFactoriallyDivergent 2 (-1 / 2) chordAnomalousDim_one :=
  ⟨_, hasFactorialExpansion_chordAnomalousDim_one⟩

/-- Exact asymptotic derivation
$\mathcal{A}^2_{-1/2} \gamma_{\mathrm{chord}} = \frac{1}{\sqrt{2\pi}}$. -/
theorem asymptoticDeriv_chordAnomalousDim_one :
    asymptoticDeriv 2 (-1 / 2) chordAnomalousDim_one = C (1 / Real.sqrt (2 * Real.pi)) := by
  rw [hasFactorialExpansion_chordAnomalousDim_one.asymptoticDeriv_eq,
    asymptoticDeriv_doubleFactorialSeries]
  ext k; simp

/-- Linear growth comparison with Yukawa (Section 3.1.3, line 649):
$g_n^{\mathrm{Yukawa}} / (n\, g_n^{\mathrm{chord}}) \to 2 / e$ as $n \to \infty$, so Yukawa
coefficients grow linearly faster than $\gamma_{\mathrm{chord}}$ coefficients. -/
theorem tendsto_coeff_yukawaReal_div_mul_chordAnomalousDim_one :
    Tendsto (fun n : ℕ ↦ coeff n yukawaReal / ((n : ℝ) * coeff n chordAnomalousDim_one))
      atTop (𝓝 (2 / Real.exp 1)) := by
  obtain ⟨d, hd0, hd⟩ := yukawaReal_poincare_expansion
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend_yuk : Tendsto
      (fun n : ℕ ↦ coeff n yukawaReal / Asymptotics.factorialScale 2 (1 / 2) n) atTop
      (𝓝 ((Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹)) := by
    have hrem : (fun n : ℕ ↦ coeff n yukawaReal / Asymptotics.factorialScale 2 (1 / 2) n - d 0)
        =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) :=
      (Asymptotics.hasPoincareExpansion_iff.mp (hd 1)).congr_left fun n ↦ by
        rw [range_one, sum_singleton, pow_zero, inv_one, one_smul]
    simpa only [hd0, sub_add_cancel, zero_add] using
      (hrem.trans_tendsto (by simpa only [pow_one] using hinv)).add_const (d 0)
  have htend_lin : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 2) := by
    have hcongr : (fun n : ℕ ↦ 2 - (n : ℝ)⁻¹) =ᶠ[atTop]
        (fun n : ℕ ↦ (2 * (n : ℝ) - 1) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne']
    simpa using (tendsto_const_nhds.sub hinv).congr' hcongr
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcongr_main : (fun n : ℕ ↦
        (coeff n yukawaReal / Asymptotics.factorialScale 2 (1 / 2) n) *
          ((2 * (n : ℝ) - 1) / (n : ℝ)) * Real.sqrt (2 * Real.pi)) =ᶠ[atTop]
      (fun n : ℕ ↦ coeff n yukawaReal / ((n : ℝ) * coeff n chordAnomalousDim_one)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_half : 0 < (n : ℝ) - 1 / 2 := by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    have hgam : Real.Gamma ((n : ℝ) + 1 / 2) =
        ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) := by
      rw [show (n : ℝ) + 1 / 2 = ((n : ℝ) - 1 / 2) + 1 by ring, Real.Gamma_add_one hn_half.ne']
    have hpow : (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = 2 * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) := by
      rw [show (n : ℝ) + 1 / 2 = 1 + ((n : ℝ) - 1 / 2) by ring, Real.rpow_add two_pos,
        Real.rpow_one]
    have hfs_eq : Asymptotics.factorialScale 2 (1 / 2) n =
        (2 * (n : ℝ) - 1) * ((2 : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) - 1 / 2)) := by
      rw [Asymptotics.factorialScale_apply, hpow, hgam]; ring
    have hgam_pos : 0 < (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hn_half)
    rw [coeff_chordAnomalousDim_one_eq_gamma hn, hfs_eq]
    field_simp [hn_pos.ne', (by linarith : 2 * (n : ℝ) - 1 ≠ 0), hsqrt_ne, hgam_pos.ne']
  simpa only [show (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ * 2 * Real.sqrt (2 * Real.pi) =
      2 / Real.exp 1 by field_simp [hsqrt_ne, (Real.exp_pos 1).ne']] using
    ((htend_yuk.mul htend_lin).mul_const (Real.sqrt (2 * Real.pi))).congr' hcongr_main

end ChordOneParameterAndAsymptotics

/-! ### Part 2c: Real-Analytic Borel Integral for $\gamma_{\mathrm{chord}}$ on $x < 0$ -/

section ChordBorelIntegral

open MeasureTheory Set

/-- Real-analytic Borel integral
$-\sqrt{-x/2}\, e^{-1/(2x)}\, \Gamma(1/2, -1/(2x))$ on $x < 0$ for the $m = 1, a_1 = 1$ chord /
leaf-tubing anomalous dimension. -/
noncomputable def chordReal (x : ℝ) : ℝ :=
  -Real.sqrt (-x / 2) * Real.exp (-1 / (2 * x)) *
    Real.upperIncompleteGamma (1 / 2) (-1 / (2 * x))

theorem chordReal_def (x : ℝ) :
    chordReal x = -Real.sqrt (-x / 2) * Real.exp (-1 / (2 * x)) *
      Real.upperIncompleteGamma (1 / 2) (-1 / (2 * x)) := by rfl

theorem chordReal_neg {x : ℝ} (hx : x < 0) : chordReal x < 0 := by
  have hy : 0 < -1 / (2 * x) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  rw [chordReal_def, mul_assoc]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith)))
    (mul_pos (Real.exp_pos _) (Real.upperIncompleteGamma_pos_of_pos_right hy))

private lemma sqrt_neg_half_mul_sqrt_neg_two {x : ℝ} (hx : x < 0) :
    Real.sqrt (-x / 2) * Real.sqrt (-2 * x) = -x := by
  rw [← Real.sqrt_mul (by linarith : 0 ≤ -x / 2),
    show (-x / 2) * (-2 * x) = (-x) ^ 2 by ring, Real.sqrt_sq (neg_pos.mpr hx).le]

private lemma exp_neg_inv_two_mul_exp (x : ℝ) :
    Real.exp (-1 / (2 * x)) * Real.exp (-(-1 / (2 * x))) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma neg_inv_two_rpow_half_sub {x : ℝ} (hx : x < 0) (m : ℕ) :
    (-1 / (2 * x)) ^ ((1 / 2 - (m : ℝ)) - 1) = Real.sqrt (-2 * x) * (-2 * x) ^ m := by
  have hy : 0 < -1 / (2 * x) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  rw [show (1 / 2 - (m : ℝ)) - 1 = -((1 / 2 : ℝ) + (m : ℝ)) by ring, Real.rpow_neg hy.le,
    Real.rpow_add hy, Real.rpow_natCast, mul_inv, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
    ← inv_pow, show (-1 / (2 * x))⁻¹ = -2 * x by field_simp [hx.ne]]

theorem hasDerivAt_chordReal {x : ℝ} (hx : x < 0) :
    HasDerivAt chordReal (((1 + x) * chordReal x - x) / (2 * x ^ 2)) x := by
  have hx_ne : x ≠ 0 := hx.ne
  have hnx2 : 0 < -x / 2 := by linarith
  have hy : 0 < -1 / (2 * x) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t / 2))
      (Real.sqrt (-x / 2) / (2 * x)) x := by
    have hg : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x := by
      simpa using (hasDerivAt_id x).neg.div_const (2 : ℝ)
    have hr : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (-x / 2) ^ ((1 / 2 : ℝ) - 1)) (-x / 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hnx2.ne')
    refine ((hr.comp x hg).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.sqrt_eq_rpow (-t / 2))).congr_deriv ?_
    have hrpow : (-x / 2) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt (-x / 2) / (-x / 2) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hnx2.le,
        ← Real.sqrt_eq_rpow, inv_eq_one_div,
        div_eq_div_iff (Real.sqrt_pos.mpr hnx2).ne' hnx2.ne', one_mul, ← sq, Real.sq_sqrt hnx2.le]
    rw [hrpow]; field_simp [hx_ne]
  have hneg_sqrt : HasDerivAt (fun t : ℝ ↦ -Real.sqrt (-t / 2))
      (-(Real.sqrt (-x / 2) / (2 * x))) x := hsqrt.neg
  have hu : HasDerivAt (fun t : ℝ ↦ -1 / (2 * t)) (1 / (2 * x ^ 2)) x :=
    ((hasDerivAt_inv hx_ne).const_mul (-1 / 2 : ℝ) |>.congr_deriv
      (by field_simp [hx_ne])).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-1 / (2 * t)))
      (Real.exp (-1 / (2 * x)) * (1 / (2 * x ^ 2))) x :=
    ((Real.hasDerivAt_exp (-1 / (2 * x))).comp x hu).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hpref : HasDerivAt (fun t : ℝ ↦ -Real.sqrt (-t / 2) * Real.exp (-1 / (2 * t)))
      (((1 + x) / (2 * x ^ 2)) * (-Real.sqrt (-x / 2) * Real.exp (-1 / (2 * x)))) x :=
    ((hneg_sqrt.mul hexp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by field_simp [hx_ne]; ring)
  have hgam : HasDerivAt (fun t : ℝ ↦ Real.upperIncompleteGamma (1 / 2) (-1 / (2 * t)))
      (-((-1 / (2 * x)) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(-1 / (2 * x)))) *
        (1 / (2 * x ^ 2))) x :=
    ((Real.hasDerivAt_upperIncompleteGamma (1 / 2) hy).comp x hu).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((hpref.mul hgam).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    ?_
  have hpow : (-1 / (2 * x)) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt (-2 * x) := by
    simpa using neg_inv_two_rpow_half_sub hx 0
  rw [chordReal_def, hpow]
  calc _ = ((1 + x) * chordReal x + (Real.sqrt (-x / 2) * Real.sqrt (-2 * x)) *
          (Real.exp (-1 / (2 * x)) * Real.exp (-(-1 / (2 * x))))) / (2 * x ^ 2) := by
        rw [chordReal_def]; ring
    _ = ((1 + x) * chordReal x - x) / (2 * x ^ 2) := by
        rw [sqrt_neg_half_mul_sqrt_neg_two hx, exp_neg_inv_two_mul_exp, mul_one]; ring

/-- For all $x < 0$, `chordReal` solves the $m = 1, a_1 = 1$ chord linear ODE
$(1 + x) y(x) - 2 x^2 y'(x) = x$. -/
theorem chordReal_ode {x : ℝ} (hx : x < 0) :
    (1 + x) * chordReal x - 2 * x ^ 2 * deriv chordReal x = x := by
  have hx_ne : x ≠ 0 := hx.ne
  rw [(hasDerivAt_chordReal hx).deriv]; field_simp [hx_ne]; ring

private noncomputable def chordRem (m : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m *
    Real.sqrt (-x / 2) * Real.exp (-1 / (2 * x)) *
    Real.upperIncompleteGamma (1 / 2 - (m : ℝ)) (-1 / (2 * x))

private lemma chordRem_zero (x : ℝ) : chordRem 0 x = chordReal x := by
  simp [chordRem, chordReal_def]

private lemma chordRem_succ (m : ℕ) {x : ℝ} (hx : x < 0) :
    chordRem m x = ((2 * m - 1 : ℕ)‼ : ℝ) * x ^ (m + 1) + chordRem (m + 1) x := by
  have hy : 0 < -1 / (2 * x) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hstep := Real.upperIncompleteGamma_add_one_of_pos_right (1 / 2 - ((m + 1 : ℕ) : ℝ)) hy
  rw [show (1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 = 1 / 2 - (m : ℝ) by push_cast; ring] at hstep
  have hpow : (-1 / (2 * x)) ^ (1 / 2 - ((m + 1 : ℕ) : ℝ)) =
      Real.sqrt (-2 * x) * (-2 * x) ^ m := by
    rw [show (1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ) = (1 / 2 - (m : ℝ)) - 1 by push_cast; ring]
    exact neg_inv_two_rpow_half_sub hx m
  have h2m_mul : (-2 * x) ^ m = (-1 : ℝ) ^ m * (2 : ℝ) ^ m * x ^ m := by
    rw [show (-2 * x : ℝ) = (-1 : ℝ) * 2 * x by ring, mul_pow, mul_pow]
  have hdf : ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
    rw [doubleFactorial_two_mul_add_one, Nat.cast_mul]; push_cast; rfl
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  set P := (-1 : ℝ) ^ (m + 1) * ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m *
    Real.sqrt (-x / 2) * Real.exp (-1 / (2 * x))
  have hterm1 : P * (Real.sqrt (-2 * x) * (-2 * x) ^ m * Real.exp (-(-1 / (2 * x)))) =
      ((2 * m - 1 : ℕ)‼ : ℝ) * x ^ (m + 1) := by
    calc P * (Real.sqrt (-2 * x) * (-2 * x) ^ m * Real.exp (-(-1 / (2 * x))))
        = (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
            ((Real.sqrt (-x / 2) * Real.sqrt (-2 * x)) * x ^ m) *
            (Real.exp (-1 / (2 * x)) * Real.exp (-(-1 / (2 * x)))) *
            ((2 : ℝ) ^ m / (2 : ℝ) ^ m)) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
          dsimp only [P]; rw [h2m_mul]; ring
      _ = ((2 * m - 1 : ℕ)‼ : ℝ) * x ^ (m + 1) := by
          rw [hsign, sqrt_neg_half_mul_sqrt_neg_two hx, exp_neg_inv_two_mul_exp, div_self h2m_ne,
            pow_succ]; ring
  have hpref : (-1 : ℝ) ^ (m + 1) * ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m *
        (1 / 2 - ((m + 1 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ (m + 1 + 1) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ (m + 1) := by
    rw [hdf, pow_succ (-1 : ℝ) (m + 1), pow_succ (2 : ℝ) m]; push_cast; ring
  have hterm2 : P * ((1 / 2 - ((m + 1 : ℕ) : ℝ)) *
        Real.upperIncompleteGamma (1 / 2 - ((m + 1 : ℕ) : ℝ)) (-1 / (2 * x))) =
      chordRem (m + 1) x := by
    dsimp only [P, chordRem]; rw [← hpref]; ring
  calc chordRem m x = P * ((1 / 2 - ((m + 1 : ℕ) : ℝ)) *
          Real.upperIncompleteGamma (1 / 2 - ((m + 1 : ℕ) : ℝ)) (-1 / (2 * x)) +
          Real.sqrt (-2 * x) * (-2 * x) ^ m * Real.exp (-(-1 / (2 * x)))) := by
        dsimp only [P, chordRem]; rw [hstep, hpow]
    _ = ((2 * m - 1 : ℕ)‼ : ℝ) * x ^ (m + 1) + chordRem (m + 1) x := by
        rw [mul_add, hterm2, hterm1, add_comm]

private lemma chordRem_eq_sub (m : ℕ) {x : ℝ} (hx : x < 0) :
    chordReal x - ∑ k ∈ range (m + 1), coeff k chordAnomalousDim_one * x ^ k = chordRem m x := by
  induction m with
  | zero =>
    rw [sum_range_one, coeff_zero_eq_constantCoeff, constantCoeff_chordAnomalousDim_one, zero_mul,
      sub_zero, chordRem_zero]
  | succ m ih =>
    rw [sum_range_succ, ← sub_sub, ih, chordRem_succ m hx, chordAnomalousDim_one_def,
      coeff_succ_chordAnomalousDim_one, one_pow, one_mul]; ring

private lemma abs_chordRem_le (m : ℕ) {x : ℝ} (hx : x < 0) :
    |chordRem m x| ≤ ((2 * m - 1 : ℕ)‼ : ℝ) * |x ^ (m + 1)| := by
  set y := -1 / (2 * x)
  have hy : 0 < y := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hgam_nn := Real.upperIncompleteGamma_nonneg (1 / 2 - (m : ℝ)) y
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 - (m : ℝ)) - 1) * Real.exp (-t)) (Ioi y) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi hy
  have hint2 : IntegrableOn (fun t : ℝ ↦ y ^ ((1 / 2 - (m : ℝ)) - 1) * Real.exp (-t)) (Ioi y) :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hy).const_mul (y ^ ((1 / 2 - (m : ℝ)) - 1)))
      (fun t _ ↦ by simp) measurableSet_Ioi
  have hgam_le : Real.upperIncompleteGamma (1 / 2 - (m : ℝ)) y ≤
      y ^ ((1 / 2 - (m : ℝ)) - 1) * Real.exp (-y) := by
    rw [Real.upperIncompleteGamma_eq_integral hy.le]
    have hle := setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hy (mem_Ioi.mp ht).le (by linarith)) (Real.exp_nonneg _)
    have htail : ∫ t in Ioi y, Real.exp (-t) = Real.exp (-y) := by
      simpa [Real.upperIncompleteGamma_one_left hy.le] using
        (Real.upperIncompleteGamma_eq_integral (s := 1) hy.le).symm
    rwa [integral_const_mul, htail] at hle
  dsimp only [chordRem]
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m),
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _), abs_of_nonneg hgam_nn,
    abs_pow, ← abs_neg x, abs_of_pos (neg_pos.mpr hx)]
  calc ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m * Real.sqrt (-x / 2) * Real.exp y *
          Real.upperIncompleteGamma (1 / 2 - (m : ℝ)) y
      ≤ ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m * Real.sqrt (-x / 2) * Real.exp y *
          (y ^ ((1 / 2 - (m : ℝ)) - 1) * Real.exp (-y)) := by gcongr
    _ = ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m * (Real.sqrt (-x / 2) * Real.sqrt (-2 * x)) *
          (-2 * x) ^ m * (Real.exp y * Real.exp (-y)) := by
        rw [show y = -1 / (2 * x) from rfl, neg_inv_two_rpow_half_sub hx m]; ring
    _ = ((2 * m - 1 : ℕ)‼ : ℝ) / (2 : ℝ) ^ m * (-x) * ((2 : ℝ) ^ m * (-x) ^ m) * 1 := by
        rw [sqrt_neg_half_mul_sqrt_neg_two hx, exp_neg_inv_two_mul_exp,
          show (-2 * x : ℝ) = 2 * (-x) by ring, mul_pow]
    _ = ((2 * m - 1 : ℕ)‼ : ℝ) * (-x) ^ (m + 1) := by
        have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        rw [pow_succ']; field_simp [h2m_ne]

/-- All-orders Poincaré asymptotic expansion of `chordReal` as $x \to 0^-$ along `𝓝[<] 0`:
$-\sqrt{-x/2}\, e^{-1/(2x)}\, \Gamma(1/2, -1/(2x)) \sim \sum_{n \ge 1} (2n - 3)!! \, x^n$. -/
theorem hasAllOrdersPoincareExpansion_chordReal :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[<] (0 : ℝ)) (fun k x ↦ x ^ k) chordReal
      (fun k ↦ coeff k chordAnomalousDim_one) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  rcases N with _ | m
  · refine ⟨1, ?_⟩
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))] with x hx
    obtain ⟨hx_neg : x < 0, hx_gt : -1 < x, _⟩ := hx
    rw [range_zero, sum_empty, sub_zero, pow_zero, norm_one, mul_one, Real.norm_eq_abs,
      ← chordRem_zero x]
    have h1 := abs_chordRem_le 0 hx_neg
    rw [show (2 * 0 - 1 : ℕ)‼ = 1 from rfl, Nat.cast_one, one_mul, zero_add, pow_one] at h1
    exact h1.trans (by rw [abs_of_neg hx_neg]; linarith)
  · refine ⟨((2 * m - 1 : ℕ)‼ : ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    have hrem : chordReal x - ∑ k ∈ range (m + 1), x ^ k • coeff k chordAnomalousDim_one =
        chordRem m x := by
      simpa only [smul_eq_mul, mul_comm (coeff _ chordAnomalousDim_one)] using chordRem_eq_sub m hx
    rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_chordRem_le m hx

end ChordBorelIntegral

end Papers.arxiv_2408_15883
