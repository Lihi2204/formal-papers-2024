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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular Differential Systems and Nonlinear ODEs for Anomalous Dimensions

Formalizes the formal power series differential operators (`pointingOp`, `eulerOp`), the recursive
difference equations of `anc/gamma.py` (`outerLabelCoeff`, `gammaStageCoeff`, `anomalousDimCoeff`),
the unique zero-constant-term power series solution (`outerLabelODE`, `gammaStageODE`,
`anomalousDimODE`) of the triangular differential equation system from `arXiv:2408.15883`, the
reduction to the combined $m$-th order nonlinear ODE,
the concrete Yukawa, $\phi^3$, and intermediate expansions, and the rescaling identities
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15883.pointingOp`, `Papers.arxiv_2408_15883.eulerOp`: the formal
  differential operators $2x \frac{\mathrm{d}}{\mathrm{d}x} - 1$ and
  $x \frac{\mathrm{d}}{\mathrm{d}x}$ on `PowerSeries R`.
- `Papers.arxiv_2408_15883.anomalousDimODE`, `Papers.arxiv_2408_15883.outerLabelODE`,
  `Papers.arxiv_2408_15883.gammaStageODE`: the unique formal power series without constant term
  solving the triangular differential system for parameters $a_1, \dots, a_m$.
- `Papers.arxiv_2408_15883.nonlinearODEChain`,
  `Papers.arxiv_2408_15883.nonlinearODEChain_anomalousDimODE`: reduction of the triangular
  system to $\prod_{j=1}^m [1 - a_j \gamma(x)(2x\partial_x - 1)] \gamma(x) = x$.
- `Papers.arxiv_2408_15883.yukawaAnomalousDim`, `Papers.arxiv_2408_15883.phi3AnomalousDim`,
  `Papers.arxiv_2408_15883.intermediateAnomalousDim`: concrete physical models and low-order
  coefficients, together with rescaling identities.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - `\label{thm comb de}` (algebraic ODE system & uniqueness): `IsCombDESolution`,
    `isCombDESolution_anomalousDimODE`, `eq_anomalousDimODE_of_isCombDESolution`.
  - `\label{cor:nonlinear}` & `\label{eq:ode}`: `nonlinearODEChain`,
    `nonlinearODEChain_anomalousDimODE`.
  - `\label{remark gamma program}` (`anc/gamma.py`): `gammaRecUpTo`, `outerLabelCoeff`,
    `gammaStageCoeff`, `anomalousDimCoeff`.
  - `\label{eg de}`, `\label{rem:rescaling}`: `yukawaAnomalousDim`, `phi3AnomalousDim`,
    `intermediateAnomalousDim`, and rescaling lemmas.

## Formalization Notes

- Section 4.1, Eq. (9) `\label{ode}` (lines 711–713): documented in `README.md`
  (`## Formalization Notes`) and proved sharp in `ResurgentAsymptotics.lean` (uniqueness holds in
  the zero-constant-term series space of `\eqref{eq:gn}`, with $\gamma_0(x) = x$ and factor $a_j$
  restored).
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section DifferentialOperators

variable {R : Type*} [CommRing R]

/-- The formal Euler operator $x \frac{\mathrm{d}}{\mathrm{d}x}$ on `PowerSeries R`, multiplying
the $x^n$ coefficient by $n$. -/
noncomputable def eulerOp : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := X * derivative f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by
    ext n
    rcases n with _ | m <;> simp [Algebra.smul_def, coeff_C_mul]

theorem eulerOp_def (f : PowerSeries R) : eulerOp f = X * derivative f := by rfl

@[simp]
theorem coeff_eulerOp (n : ℕ) (f : PowerSeries R) :
    coeff n (eulerOp f) = (n : R) * coeff n f := by
  rcases n with _ | m
  · simp [eulerOp_def]
  · rw [eulerOp_def, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

@[simp]
theorem constantCoeff_eulerOp (f : PowerSeries R) : constantCoeff (eulerOp f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_eulerOp, Nat.cast_zero, zero_mul]

@[simp]
theorem eulerOp_X : eulerOp (X : PowerSeries R) = X := by
  ext n; rcases n with _ | _ | n <;> simp [coeff_X]

/-- The formal pointing differential operator $2x \frac{\mathrm{d}}{\mathrm{d}x} - 1$ on
`PowerSeries R`, multiplying the $x^n$ coefficient by $2n - 1$. -/
noncomputable def pointingOp : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := 2 * eulerOp f - f
  map_add' f g := by rw [map_add, mul_add, sub_add_sub_comm]
  map_smul' c f := by rw [map_smul, mul_smul_comm, smul_sub, RingHom.id_apply]

theorem pointingOp_def (f : PowerSeries R) : pointingOp f = 2 * (X * derivative f) - f := by
  change 2 * eulerOp f - f = 2 * (X * derivative f) - f
  rw [eulerOp_def]

@[simp]
theorem coeff_pointingOp (n : ℕ) (f : PowerSeries R) :
    coeff n (pointingOp f) = (2 * (n : R) - 1) * coeff n f := by
  have h : pointingOp f = 2 * eulerOp f - f := by rfl
  have h2 : (2 : PowerSeries R) = C (2 : R) := (map_ofNat C 2).symm
  rw [h, map_sub, h2, coeff_C_mul, coeff_eulerOp]
  ring

@[simp]
theorem constantCoeff_pointingOp (f : PowerSeries R) :
    constantCoeff (pointingOp f) = -constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_pointingOp]
  push_cast
  ring

@[simp]
theorem pointingOp_X : pointingOp (X : PowerSeries R) = X := by
  ext n
  rw [coeff_pointingOp, coeff_X]
  split_ifs with h
  · subst h; push_cast; ring
  · ring

/-- A single factor $f \mapsto f - a \gamma (2x \partial_x - 1) f$ in the factorized nonlinear ODE
operator of `\eqref{eq:ode}`. -/
noncomputable def odeStepOp (a : R) (γ f : PowerSeries R) : PowerSeries R :=
  f - C a * γ * pointingOp f

theorem odeStepOp_def (a : R) (γ f : PowerSeries R) :
    odeStepOp a γ f = f - C a * γ * pointingOp f := by rfl

@[simp]
theorem coeff_odeStepOp (n : ℕ) (a : R) (γ f : PowerSeries R) :
    coeff n (odeStepOp a γ f) =
      coeff n f - a * coeff n (γ * pointingOp f) := by
  rw [odeStepOp_def, map_sub, mul_assoc, coeff_C_mul]

/-- The ordered operator product $\prod_{j=1}^m [1 - a_j \gamma(x)(2x\partial_x - 1)] f(x)$
applied from right ($j = m$) to left ($j = 1$), matching the induction in Corollary 3.6. -/
noncomputable def nonlinearODEChain : ∀ {m : ℕ}, (Fin m → R) → PowerSeries R → PowerSeries R →
    PowerSeries R
  | 0, _, _, f => f
  | m + 1, a, γ, f =>
      nonlinearODEChain (fun i : Fin m ↦ a i.castSucc) γ (odeStepOp (a (Fin.last m)) γ f)

@[simp]
theorem nonlinearODEChain_zero (a : Fin 0 → R) (γ f : PowerSeries R) :
    nonlinearODEChain a γ f = f := by rfl

theorem nonlinearODEChain_succ {m : ℕ} (a : Fin (m + 1) → R) (γ f : PowerSeries R) :
    nonlinearODEChain a γ f =
      nonlinearODEChain (fun i : Fin m ↦ a i.castSucc) γ (odeStepOp (a (Fin.last m)) γ f) := by rfl

end DifferentialOperators

section TriangularSystem

variable {R : Type*} [CommRing R]

/-- Structural dynamic-programming table matching `anc/gamma.py` up to degree $N$:
at index `i : Fin (N + 1)`, returns `(L_i, G_i)` where $L_i(j) = [x^i] L_j(x)$ and
$G_i(j) = [x^i] \gamma_j(x)$. -/
@[expose] def gammaRecUpTo {m : ℕ} (a : Fin m → R) :
    ∀ N : ℕ, Fin (N + 1) → (Fin m → R) × (Fin (m + 1) → R)
  | 0 => fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)
  | 1 => fun i ↦ if i.1 = 0 then (fun _ ↦ 0, fun _ ↦ 0) else (fun _ ↦ 0, fun _ ↦ 1)
  | N + 2 =>
      let prev := gammaRecUpTo a (N + 1)
      fun i ↦
        if h : i.1 < N + 2 then prev ⟨i.1, h⟩
        else
          let L : Fin m → R := fun j ↦
            a j * ∑ k : Fin (N + 1),
              (prev ⟨N + 1 - k.1, by omega⟩).2 (Fin.last m) *
                (2 * ((k.1 + 1 : ℕ) : R) - 1) *
                (prev ⟨k.1 + 1, by omega⟩).2 j.succ
          let G : Fin (m + 1) → R := fun j ↦ ∑ idx : Fin m with idx.succ ≤ j, L idx
          (L, G)

private theorem gammaRecUpTo_step_lt {m : ℕ} (a : Fin m → R) (N : ℕ) (i : Fin (N + 1)) :
    gammaRecUpTo a (N + 1) i.castSucc = gammaRecUpTo a N i := by
  rcases N with _ | N
  · simp [gammaRecUpTo]
  · simp [gammaRecUpTo, i.isLt]

private theorem gammaRecUpTo_le {m : ℕ} (a : Fin m → R) {M N : ℕ} (hMN : M ≤ N)
    (i : Fin (M + 1)) :
    gammaRecUpTo a N ⟨i.1, by omega⟩ = gammaRecUpTo a M i := by
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · have hstep := gammaRecUpTo_step_lt a N ⟨i.1, by omega⟩
      exact hstep.trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Coefficient $[x^n] L_j(x)$ of the $j$-th outer-label series for parameters `a : Fin m → R`. -/
@[expose] def outerLabelCoeff {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) : R :=
  (gammaRecUpTo a n (Fin.last n)).1 j

/-- Coefficient $[x^n] \gamma_j(x)$ of the $j$-th cumulative stage series
$\gamma_j(x) = x + \sum_{i < j} L_i(x)$ (`j : Fin (m + 1)`, with `j = 0` giving $[x^n] x$). -/
@[expose] def gammaStageCoeff {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) : R :=
  (gammaRecUpTo a n (Fin.last n)).2 j

/-- Coefficient $g_n = [x^n] \gamma(x)$ of the anomalous dimension for `a : Fin m → R`. -/
@[expose] def anomalousDimCoeff {m : ℕ} (a : Fin m → R) (n : ℕ) : R :=
  gammaStageCoeff a (Fin.last m) n

@[simp]
theorem outerLabelCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin m) :
    outerLabelCoeff a j 0 = 0 := by rfl

@[simp]
theorem outerLabelCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin m) :
    outerLabelCoeff a j 1 = 0 := by rfl

@[simp]
theorem gammaStageCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    gammaStageCoeff a j 0 = 0 := by rfl

@[simp]
theorem gammaStageCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    gammaStageCoeff a j 1 = 1 := by rfl

@[simp]
theorem anomalousDimCoeff_zero {m : ℕ} (a : Fin m → R) :
    anomalousDimCoeff a 0 = 0 := by rfl

@[simp]
theorem anomalousDimCoeff_one {m : ℕ} (a : Fin m → R) :
    anomalousDimCoeff a 1 = 1 := by rfl

theorem outerLabelCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    outerLabelCoeff a j (n + 2) =
      a j * ∑ k ∈ Icc 1 (n + 1),
        anomalousDimCoeff a (n + 2 - k) * (2 * (k : R) - 1) * gammaStageCoeff a j.succ k := by
  change (gammaRecUpTo a (n + 2) (Fin.last (n + 2))).1 j = _
  simp only [gammaRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]
  congr 1
  refine sum_bij (fun (k : Fin (n + 1)) _ ↦ k.1 + 1)
    (fun k _ ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := mem_Icc.mp hk; omega⟩, mem_univ _,
      by dsimp only; have := mem_Icc.mp hk; omega⟩)
    (fun k _ ↦ ?_)
  have hM1 : n + 2 - (k.1 + 1) ≤ n + 1 := by omega
  have h1 : gammaRecUpTo a (n + 1) ⟨n + 1 - k.1, by omega⟩ =
      gammaRecUpTo a (n + 2 - (k.1 + 1)) (Fin.last (n + 2 - (k.1 + 1))) := by
    have heq : (⟨n + 1 - k.1, by omega⟩ : Fin (n + 2)) =
        ⟨(Fin.last (n + 2 - (k.1 + 1))).1, by omega⟩ := Fin.ext (by dsimp [Fin.last]; omega)
    rw [heq]
    exact gammaRecUpTo_le a hM1 (Fin.last (n + 2 - (k.1 + 1)))
  have h2 : gammaRecUpTo a (n + 1) ⟨k.1 + 1, by omega⟩ =
      gammaRecUpTo a (k.1 + 1) (Fin.last (k.1 + 1)) :=
    gammaRecUpTo_le a (M := k.1 + 1) (N := n + 1) (by omega) (Fin.last (k.1 + 1))
  rw [h1, h2]
  rfl

theorem gammaStageCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    gammaStageCoeff a j (n + 2) =
      ∑ i : Fin m with i.succ ≤ j, outerLabelCoeff a i (n + 2) := by
  change (gammaRecUpTo a (n + 2) (Fin.last (n + 2))).2 j =
    ∑ i : Fin m with i.succ ≤ j, (gammaRecUpTo a (n + 2) (Fin.last (n + 2))).1 i
  simp only [gammaRecUpTo, Fin.val_last, lt_irrefl, ↓reduceDIte]

theorem gammaStageCoeff_zero_stage {m : ℕ} (a : Fin m → R) (n : ℕ) :
    gammaStageCoeff a 0 n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [gammaStageCoeff_add_two]
    simp [Fin.succ_ne_zero]

theorem anomalousDimCoeff_two {m : ℕ} (a : Fin m → R) :
    anomalousDimCoeff a 2 = ∑ i : Fin m, a i := by
  rw [anomalousDimCoeff, gammaStageCoeff_add_two (n := 0)]
  have hfilter : ({i : Fin m | i.succ ≤ Fin.last m} : Finset (Fin m)) = univ := by
    ext i; simp [Fin.le_last]
  rw [hfilter]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [outerLabelCoeff_add_two]
  simp only [Icc_self, sum_singleton, Nat.cast_one, gammaStageCoeff_one]
  change a i * (anomalousDimCoeff a 1 * (2 * 1 - 1) * 1) = a i
  rw [anomalousDimCoeff_one]
  ring

/-- Ring-homomorphism naturality of the recursive anomalous-dimension coefficients. -/
theorem map_anomalousDimCoeff {S : Type*} [CommRing S] (φ : R →+* S) {m : ℕ} (a : Fin m → R)
    (n : ℕ) :
    φ (anomalousDimCoeff a n) = anomalousDimCoeff (fun i ↦ φ (a i)) n := by
  suffices hboth : ∀ n : ℕ,
      (∀ j : Fin m, φ (outerLabelCoeff a j n) = outerLabelCoeff (fun i ↦ φ (a i)) j n) ∧
      (∀ j : Fin (m + 1), φ (gammaStageCoeff a j n) = gammaStageCoeff (fun i ↦ φ (a i)) j n) by
    exact (hboth n).2 (Fin.last m)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hL : ∀ j : Fin m,
          φ (outerLabelCoeff a j (k + 2)) = outerLabelCoeff (fun i ↦ φ (a i)) j (k + 2) :=
        fun j ↦ by
          rw [outerLabelCoeff_add_two, outerLabelCoeff_add_two, map_mul, map_sum]
          congr 1
          refine sum_congr rfl fun r hr ↦ ?_
          obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
          simp only [map_mul, map_sub, map_ofNat, map_one, map_natCast]
          rw [anomalousDimCoeff, (ih (k + 2 - r) (by omega)).2 (Fin.last m),
            (ih r (by omega)).2 j.succ, anomalousDimCoeff]
      refine ⟨hL, fun j ↦ ?_⟩
      rw [gammaStageCoeff_add_two, gammaStageCoeff_add_two, map_sum]
      exact sum_congr rfl fun i _ ↦ hL i

/-- The $j$-th outer-label formal power series $L_j(x)$ solving the triangular system. -/
def outerLabelODE {m : ℕ} (a : Fin m → R) (j : Fin m) : PowerSeries R :=
  mk (outerLabelCoeff a j)

/-- The $j$-th cumulative stage series $\gamma_j(x) = x + \sum_{i < j} L_i(x)$
(`j : Fin (m + 1)`). -/
def gammaStageODE {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) : PowerSeries R :=
  mk (gammaStageCoeff a j)

/-- The formal power series anomalous dimension $\gamma(x) = \gamma_m(x)$ solving the triangular
system for parameters `a : Fin m → R`. -/
def anomalousDimODE {m : ℕ} (a : Fin m → R) : PowerSeries R :=
  gammaStageODE a (Fin.last m)

theorem outerLabelODE_def {m : ℕ} (a : Fin m → R) (j : Fin m) :
    outerLabelODE a j = mk (outerLabelCoeff a j) := by rfl

theorem gammaStageODE_def {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    gammaStageODE a j = mk (gammaStageCoeff a j) := by rfl

theorem anomalousDimODE_def {m : ℕ} (a : Fin m → R) :
    anomalousDimODE a = gammaStageODE a (Fin.last m) := by rfl

@[simp]
theorem coeff_outerLabelODE {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    coeff n (outerLabelODE a j) = outerLabelCoeff a j n := coeff_mk n _

@[simp]
theorem coeff_gammaStageODE {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    coeff n (gammaStageODE a j) = gammaStageCoeff a j n := coeff_mk n _

@[simp]
theorem coeff_anomalousDimODE {m : ℕ} (a : Fin m → R) (n : ℕ) :
    coeff n (anomalousDimODE a) = anomalousDimCoeff a n := by
  rw [anomalousDimODE_def, coeff_gammaStageODE, anomalousDimCoeff]

@[simp]
theorem constantCoeff_outerLabelODE {m : ℕ} (a : Fin m → R) (j : Fin m) :
    constantCoeff (outerLabelODE a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_outerLabelODE, outerLabelCoeff_zero]

@[simp]
theorem constantCoeff_gammaStageODE {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    constantCoeff (gammaStageODE a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_gammaStageODE, gammaStageCoeff_zero]

@[simp]
theorem constantCoeff_anomalousDimODE {m : ℕ} (a : Fin m → R) :
    constantCoeff (anomalousDimODE a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_anomalousDimODE, anomalousDimCoeff_zero]

@[simp]
theorem gammaStageODE_zero {m : ℕ} (a : Fin m → R) :
    gammaStageODE a 0 = X := by
  ext n; rw [coeff_gammaStageODE, gammaStageCoeff_zero_stage, coeff_X]

theorem gammaStageODE_eq_X_add_sum {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    gammaStageODE a j = X + ∑ i : Fin m with i.succ ≤ j, outerLabelODE a i := by
  ext n
  rw [coeff_gammaStageODE, map_add, coeff_X, map_sum]
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_add, gammaStageCoeff_add_two]
    exact sum_congr rfl fun i _ ↦ (coeff_outerLabelODE a i (n + 2)).symm

theorem gammaStageODE_succ_sub {m : ℕ} (a : Fin m → R) (j : Fin m) :
    gammaStageODE a j.succ - gammaStageODE a j.castSucc = outerLabelODE a j := by
  rw [gammaStageODE_eq_X_add_sum a j.succ, gammaStageODE_eq_X_add_sum a j.castSucc]
  have hsplit : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
      insert j ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hjnot : j ∉ ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    simp [Fin.le_def, Fin.val_castSucc]
  rw [hsplit, sum_insert hjnot]
  abel

/-- Predicate stating that `(γ, L)` is a zero-constant-term power series solution of the triangular
differential equation system in Theorem 3.5 for parameters `a : Fin m → R`. -/
structure IsCombDESolution {m : ℕ} (a : Fin m → R) (γ : PowerSeries R)
    (L : Fin m → PowerSeries R) : Prop where
  /-- Perturbative normalization $[x^0] \gamma = 0$. -/
  constantCoeff_γ : constantCoeff γ = 0
  /-- Perturbative normalization $[x^0] L_j = 0$ for each $j$. -/
  constantCoeff_L : ∀ j : Fin m, constantCoeff (L j) = 0
  /-- Decomposition $\gamma(x) = x + \sum_{k=1}^m L_k(x)$. -/
  γ_eq : γ = X + ∑ k : Fin m, L k
  /-- Differential equation
  $L_j(x) = a_j \gamma(x)(2x\partial_x - 1)(x + \sum_{i \le j} L_i(x))$. -/
  L_eq : ∀ j : Fin m,
    L j = C (a j) * γ * pointingOp (X + ∑ i : Fin m with i ≤ j, L i)

/-- `outerLabelODE a j` satisfies the $j$-th differential equation of Theorem 3.5. -/
theorem outerLabelODE_eq {m : ℕ} (a : Fin m → R) (j : Fin m) :
    outerLabelODE a j =
      C (a j) * anomalousDimODE a * pointingOp (gammaStageODE a j.succ) := by
  ext n
  rw [coeff_outerLabelODE, mul_assoc, coeff_C_mul, coeff_mul]
  rcases n with _ | _ | n
  · simp
  · rw [outerLabelCoeff_one]
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [hant, sum_insert (by decide), sum_singleton]
    simp
  · rw [outerLabelCoeff_add_two]
    congr 1
    have hsum : ∑ p ∈ Finset.antidiagonal (n + 2),
          coeff p.1 (anomalousDimODE a) * coeff p.2 (pointingOp (gammaStageODE a j.succ)) =
        ∑ k ∈ range (n + 3),
          coeff (n + 2 - k) (anomalousDimODE a) *
            coeff k (pointingOp (gammaStageODE a j.succ)) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i (anomalousDimODE a) * coeff k (pointingOp (gammaStageODE a j.succ))]
      rw [← sum_flip]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n + 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.sub_sub_self hk_le]
    rw [hsum]
    have hIcc : range (n + 3) = insert 0 (insert (n + 2) (Icc 1 (n + 1))) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hIcc, sum_insert (by simp), sum_insert (by simp)]
    simp only [Nat.sub_zero, coeff_anomalousDimODE, coeff_pointingOp, coeff_gammaStageODE,
      gammaStageCoeff_zero, mul_zero, zero_add, Nat.sub_self, anomalousDimCoeff_zero, zero_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    ring

/-- `(anomalousDimODE a, outerLabelODE a)` is a solution of Theorem 3.5's differential system. -/
theorem isCombDESolution_anomalousDimODE {m : ℕ} (a : Fin m → R) :
    IsCombDESolution a (anomalousDimODE a) (outerLabelODE a) where
  constantCoeff_γ := constantCoeff_anomalousDimODE a
  constantCoeff_L := constantCoeff_outerLabelODE a
  γ_eq := by
    rw [anomalousDimODE_def, gammaStageODE_eq_X_add_sum]
    congr 1
    have hfilter : ({i : Fin m | i.succ ≤ Fin.last m} : Finset (Fin m)) = univ := by
      ext i; simp [Fin.le_last]
    rw [hfilter]
  L_eq j := by
    rw [outerLabelODE_eq, gammaStageODE_eq_X_add_sum]
    have hfilter : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
        ({i : Fin m | i ≤ j} : Finset (Fin m)) := by
      ext i; simp [Fin.succ_le_succ_iff]
    rw [hfilter]

/-- Uniqueness of the zero-constant-term power series solution to Theorem 3.5's system. -/
theorem eq_anomalousDimODE_of_isCombDESolution {m : ℕ} {a : Fin m → R} {γ : PowerSeries R}
    {L : Fin m → PowerSeries R} (h : IsCombDESolution a γ L) :
    γ = anomalousDimODE a ∧ L = outerLabelODE a := by
  have hmain : ∀ n : ℕ,
      coeff n γ = anomalousDimCoeff a n ∧ ∀ j : Fin m, coeff n (L j) = outerLabelCoeff a j n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact ⟨by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_γ, anomalousDimCoeff_zero],
          fun j ↦ by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_L j, outerLabelCoeff_zero]⟩
      · have hL1 : ∀ j : Fin m, coeff 1 (L j) = 0 := fun j ↦ by
          rw [h.L_eq j, mul_assoc, coeff_C_mul, coeff_mul]
          have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
          rw [hant, sum_insert (by decide), sum_singleton]
          simp [coeff_zero_eq_constantCoeff, h.constantCoeff_γ, h.constantCoeff_L]
        refine ⟨?_, fun j ↦ by rw [hL1 j, outerLabelCoeff_one]⟩
        rw [h.γ_eq, map_add, coeff_X, ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1, map_sum,
          sum_eq_zero fun j _ ↦ hL1 j, add_zero, anomalousDimCoeff_one]
      · have hLn : ∀ j : Fin m, coeff (n + 2) (L j) = outerLabelCoeff a j (n + 2) := fun j ↦ by
          have h1 := congrArg (coeff (n + 2)) (h.L_eq j)
          have h2 := congrArg (coeff (n + 2)) ((isCombDESolution_anomalousDimODE a).L_eq j)
          rw [coeff_outerLabelODE] at h2
          rw [h1, h2, mul_assoc, coeff_C_mul, coeff_mul, mul_assoc, coeff_C_mul, coeff_mul]
          congr 1
          refine sum_congr rfl fun p hp ↦ ?_
          have hp_sum : p.1 + p.2 = n + 2 := Finset.mem_antidiagonal.mp hp
          rcases eq_zero_or_pos p.1 with hp1 | hp1
          · simp [hp1, coeff_zero_eq_constantCoeff, h.constantCoeff_γ]
          · rcases eq_zero_or_pos p.2 with hp2 | hp2
            · simp [hp2, coeff_zero_eq_constantCoeff, h.constantCoeff_L,
                constantCoeff_outerLabelODE]
            · have hlt1 : p.1 < n + 2 := by omega
              have hlt2 : p.2 < n + 2 := by omega
              rw [(ih p.1 hlt1).1, coeff_anomalousDimODE, coeff_pointingOp, coeff_pointingOp]
              congr 2
              simp only [map_add, map_sum, coeff_outerLabelODE]
              congr 1
              exact sum_congr rfl fun i _ ↦ (ih p.2 hlt2).2 i
        refine ⟨?_, hLn⟩
        have hγ1 := congrArg (coeff (n + 2)) h.γ_eq
        have hγ2 := congrArg (coeff (n + 2)) (isCombDESolution_anomalousDimODE a).γ_eq
        rw [coeff_anomalousDimODE] at hγ2
        rw [hγ1, hγ2, map_add, map_add, map_sum, map_sum]
        congr 1
        exact sum_congr rfl fun k _ ↦ by rw [hLn k, coeff_outerLabelODE]
  refine ⟨PowerSeries.ext fun n ↦ ?_, funext fun j ↦ PowerSeries.ext fun n ↦ ?_⟩
  · rw [(hmain n).1, coeff_anomalousDimODE]
  · rw [(hmain n).2 j, coeff_outerLabelODE]

/-- Stage-by-stage elimination `[1 - a_{j+1} γ (2x ∂_x - 1)] γ_{j+1} = γ_j` from Corollary 3.6. -/
theorem odeStepOp_gammaStageODE_succ {m : ℕ} (a : Fin m → R) (j : Fin m) :
    odeStepOp (a j) (anomalousDimODE a) (gammaStageODE a j.succ) =
      gammaStageODE a j.castSucc := by
  rw [odeStepOp_def, ← outerLabelODE_eq, ← gammaStageODE_succ_sub]
  abel

/-- Corollary 3.6: the triangular differential system
combines into the single $m$-th order nonlinear ODE
$\prod_{j=1}^m [1 - a_j \gamma(x)(2x\partial_x - 1)] \gamma(x) = x$. -/
theorem nonlinearODEChain_anomalousDimODE {m : ℕ} (a : Fin m → R) :
    nonlinearODEChain a (anomalousDimODE a) (anomalousDimODE a) = X := by
  suffices hstage : ∀ (k : ℕ) (hk : k ≤ m),
      nonlinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩) (anomalousDimODE a)
        (gammaStageODE a ⟨k, by omega⟩) = X by
    simpa [anomalousDimODE_def, Fin.last] using hstage m le_rfl
  intro k hk
  induction k with
  | zero => simp [nonlinearODEChain_zero]
  | succ k ih =>
    rw [nonlinearODEChain_succ]
    have hstep : odeStepOp (a ⟨k, by omega⟩) (anomalousDimODE a)
        (gammaStageODE a ⟨k + 1, by omega⟩) = gammaStageODE a ⟨k, by omega⟩ :=
      odeStepOp_gammaStageODE_succ a ⟨k, by omega⟩
    change nonlinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩) (anomalousDimODE a)
      (odeStepOp (a ⟨k, by omega⟩) (anomalousDimODE a) (gammaStageODE a ⟨k + 1, by omega⟩)) = X
    rw [hstep]
    exact ih (by omega)

end TriangularSystem

section PhysicalExamplesAndRescaling

/-- Rescaled Yukawa anomalous dimension ($m = 1, a_1 = 1$). -/
def yukawaAnomalousDim : PowerSeries ℚ :=
  anomalousDimODE (![(1 : ℚ)] : Fin 1 → ℚ)

/-- Rescaled $\phi^3$ anomalous dimension ($m = 3, (a_1, a_2, a_3) = (2, 3, 6)$). -/
def phi3AnomalousDim : PowerSeries ℚ :=
  anomalousDimODE (![(2 : ℚ), 3, 6] : Fin 3 → ℚ)

/-- Rescaled intermediate-model anomalous dimension ($m = 2, (a_1, a_2) = (1, 2)$). -/
def intermediateAnomalousDim : PowerSeries ℚ :=
  anomalousDimODE (![(1 : ℚ), 2] : Fin 2 → ℚ)

/-- Yukawa nonlinear ODE $[1 - \gamma_{\mathrm{Yukawa}}(x)(2x\partial_x - 1)]
\gamma_{\mathrm{Yukawa}}(x) = x$ (Example 3.9). -/
theorem ode_yukawaAnomalousDim :
    odeStepOp (1 : ℚ) yukawaAnomalousDim yukawaAnomalousDim = X := by
  simpa [yukawaAnomalousDim, nonlinearODEChain_succ] using
    nonlinearODEChain_anomalousDimODE (![(1 : ℚ)] : Fin 1 → ℚ)

private theorem yukawa_int_coeffs :
    anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 0 = 0 ∧
    anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 1 = 1 ∧
    anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 2 = 1 ∧
    anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 3 = 4 ∧
    anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 4 = 27 := by decide

private theorem phi3_int_coeffs :
    anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 0 = 0 ∧
    anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 1 = 1 ∧
    anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 2 = 11 ∧
    anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 3 = 376 ∧
    anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 4 = 20241 := by decide

private theorem intermediate_int_coeffs :
    anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 0 = 0 ∧
    anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 1 = 1 ∧
    anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 2 = 3 ∧
    anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 3 = 30 ∧
    anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 4 = 483 := by decide

/-- Low-order coefficients of $\gamma_{\mathrm{Yukawa}}(x) = x + x^2 + 4x^3 + 27x^4 + \dots$
(`\label{eq:hopfm1}`, OEIS A000699). -/
theorem coeff_yukawaAnomalousDim :
    coeff 0 yukawaAnomalousDim = 0 ∧
    coeff 1 yukawaAnomalousDim = 1 ∧
    coeff 2 yukawaAnomalousDim = 1 ∧
    coeff 3 yukawaAnomalousDim = 4 ∧
    coeff 4 yukawaAnomalousDim = 27 := by
  have hcast : ∀ n, coeff n yukawaAnomalousDim =
      (Int.castRingHom ℚ) (anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) n) := fun n ↦ by
    rw [yukawaAnomalousDim, coeff_anomalousDimODE, map_anomalousDimCoeff]
    congr 1; ext i; fin_cases i; rfl
  simp only [hcast, yukawa_int_coeffs, map_zero, map_one, map_ofNat, and_self]

/-- Low-order coefficients of $\gamma_{\phi^3}(x) = x + 11x^2 + 376x^3 + 20241x^4 + \dots$
(`\label{eq:hopf236}`, OEIS A051862). -/
theorem coeff_phi3AnomalousDim :
    coeff 0 phi3AnomalousDim = 0 ∧
    coeff 1 phi3AnomalousDim = 1 ∧
    coeff 2 phi3AnomalousDim = 11 ∧
    coeff 3 phi3AnomalousDim = 376 ∧
    coeff 4 phi3AnomalousDim = 20241 := by
  have hcast : ∀ n, coeff n phi3AnomalousDim =
      (Int.castRingHom ℚ) (anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) n) := fun n ↦ by
    rw [phi3AnomalousDim, coeff_anomalousDimODE, map_anomalousDimCoeff]
    congr 1; ext i; fin_cases i <;> rfl
  simp only [hcast, phi3_int_coeffs, map_zero, map_one, map_ofNat, and_self]

/-- Low-order coefficients of the intermediate model
$\gamma(x) = x + 3x^2 + 30x^3 + 483x^4 + \dots$. -/
theorem coeff_intermediateAnomalousDim :
    coeff 0 intermediateAnomalousDim = 0 ∧
    coeff 1 intermediateAnomalousDim = 1 ∧
    coeff 2 intermediateAnomalousDim = 3 ∧
    coeff 3 intermediateAnomalousDim = 30 ∧
    coeff 4 intermediateAnomalousDim = 483 := by
  have hcast : ∀ n, coeff n intermediateAnomalousDim =
      (Int.castRingHom ℚ) (anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) n) := fun n ↦ by
    rw [intermediateAnomalousDim, coeff_anomalousDimODE, map_anomalousDimCoeff]
    congr 1; ext i; fin_cases i <;> rfl
  simp only [hcast, intermediate_int_coeffs, map_zero, map_one, map_ofNat, and_self]

/-- General rescaling law: scaling parameters by $a_j \mapsto \mu a_j$
scales $g_n$ homogeneously by $\mu^{n - 1}$. -/
theorem anomalousDimCoeff_smul {R : Type*} [CommRing R] {m : ℕ} (μ : R) (a : Fin m → R) :
    ∀ n ≥ 1, anomalousDimCoeff (fun j ↦ μ * a j) n = μ ^ (n - 1) * anomalousDimCoeff a n := by
  suffices hboth : ∀ n ≥ 1,
      (∀ j : Fin m, outerLabelCoeff (fun i ↦ μ * a i) j n = μ ^ (n - 1) * outerLabelCoeff a j n) ∧
      (∀ j : Fin (m + 1),
        gammaStageCoeff (fun i ↦ μ * a i) j n = μ ^ (n - 1) * gammaStageCoeff a j n) by
    intro n hn; exact (hboth n hn).2 (Fin.last m)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | n
    · omega
    · simp
    · have hL : ∀ j : Fin m, outerLabelCoeff (fun i ↦ μ * a i) j (n + 2) =
          μ ^ (n + 1) * outerLabelCoeff a j (n + 2) := fun j ↦ by
        rw [outerLabelCoeff_add_two, outerLabelCoeff_add_two]
        simp only [mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := mem_Icc.mp hk
        have h1 := (ih (n + 2 - k) (by omega) (by omega)).2 (Fin.last m)
        have h2 := (ih k (by omega) hk1).2 j.succ
        change (μ * a j) * (gammaStageCoeff (fun i ↦ μ * a i) (Fin.last m) (n + 2 - k) *
            (2 * (k : R) - 1) * gammaStageCoeff (fun i ↦ μ * a i) j.succ k) =
          μ ^ (n + 1) * (a j * (anomalousDimCoeff a (n + 2 - k) * (2 * (k : R) - 1) *
            gammaStageCoeff a j.succ k))
        rw [h1, h2, anomalousDimCoeff]
        have hexp : 1 + (n + 2 - k - 1) + (k - 1) = n + 1 := by omega
        calc (μ * a j) * ((μ ^ (n + 2 - k - 1) * gammaStageCoeff a (Fin.last m) (n + 2 - k)) *
                (2 * (k : R) - 1) * (μ ^ (k - 1) * gammaStageCoeff a j.succ k))
            = (μ ^ 1 * μ ^ (n + 2 - k - 1) * μ ^ (k - 1)) *
                (a j * (gammaStageCoeff a (Fin.last m) (n + 2 - k) * (2 * (k : R) - 1) *
                  gammaStageCoeff a j.succ k)) := by ring
          _ = μ ^ (n + 1) * (a j * (gammaStageCoeff a (Fin.last m) (n + 2 - k) *
                (2 * (k : R) - 1) * gammaStageCoeff a j.succ k)) := by
              rw [← pow_add, ← pow_add, hexp]
      refine ⟨hL, fun j ↦ ?_⟩
      rw [gammaStageCoeff_add_two, gammaStageCoeff_add_two, mul_sum]
      exact sum_congr rfl fun i _ ↦ hL i

/-- Remark 3.12: Yukawa rescaling $\tilde{\gamma}(\alpha) =
2 \gamma_{\mathrm{Yukawa}}(-\alpha / 4)$, $\phi^3$ rescaling
$\tilde{\gamma}(\alpha) = 6 \gamma_{\phi^3}(-\alpha / 36)$, and intermediate-model rescaling
$x \tilde{g}_0(x) = 2 \gamma_{\mathrm{int}}(x / 4)$ agree with the literature expansions. -/
theorem coeff_rescaled_models :
    ((2 : ℚ) * (-1 / 4 : ℚ) ^ 1 * coeff 1 yukawaAnomalousDim = -1 / 2 ∧
     (2 : ℚ) * (-1 / 4 : ℚ) ^ 2 * coeff 2 yukawaAnomalousDim = 1 / 8 ∧
     (2 : ℚ) * (-1 / 4 : ℚ) ^ 3 * coeff 3 yukawaAnomalousDim = -1 / 8) ∧
    ((6 : ℚ) * (-1 / 36 : ℚ) ^ 1 * coeff 1 phi3AnomalousDim = -1 / 6 ∧
     (6 : ℚ) * (-1 / 36 : ℚ) ^ 2 * coeff 2 phi3AnomalousDim = 11 / 216) ∧
    ((2 : ℚ) * (1 / 4 : ℚ) ^ 1 * coeff 1 intermediateAnomalousDim = 1 / 2 ∧
     (2 : ℚ) * (1 / 4 : ℚ) ^ 2 * coeff 2 intermediateAnomalousDim = 3 / 8 ∧
     (2 : ℚ) * (1 / 4 : ℚ) ^ 3 * coeff 3 intermediateAnomalousDim = 15 / 16) := by
  obtain ⟨_, hy1, hy2, hy3, _⟩ := coeff_yukawaAnomalousDim
  obtain ⟨_, hp1, hp2, _, _⟩ := coeff_phi3AnomalousDim
  obtain ⟨_, hi1, hi2, hi3, _⟩ := coeff_intermediateAnomalousDim
  rw [hy1, hy2, hy3, hp1, hp2, hi1, hi2, hi3]
  norm_num

end PhysicalExamplesAndRescaling

end Papers.arxiv_2408_15883
