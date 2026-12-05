module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Linearization
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Ring.Periodic

/-!
# Tenth-Order Difference Equations: Forward Shifts and Recurrence Carriers

This module formalizes the foundational shift-operator and recurrence definitions from
Section 1 (Eqs. (1)–(3), Definition 1.1) and the opening shift-equivalence of Section 2
(Eq. (8)) of `arXiv:2409.19244v1`.

## Main declarations

- `Papers.arxiv_2409_19244.forwardShift`: forward shift operator $S^i x_n = x_{n+i}$.
- `Papers.arxiv_2409_19244.fiveLagProd`, `Papers.arxiv_2409_19244.fiveLagProdInt`: the
  five-factor alternating-lag product $x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}$ on $\mathbb{N}$ and
  $\mathbb{Z}$.
- `Papers.arxiv_2409_19244.constTenthOp`: autonomous $10$-step delay step map for the
  constant-coefficient tenth-order rational recurrence, embedding solutions into
  `Dynamics.IsDelaySolution` and `Dynamics.delayStep`.
- `Papers.arxiv_2409_19244.IsShiftedTenthSol`, `Papers.arxiv_2409_19244.genTenthOrbit`,
  `Papers.arxiv_2409_19244.existsUnique_isShiftedTenthSol`: non-autonomous tenth-order
  recurrence $x_{n+10} = x_n / (A_n + B_n x_n x_{n+2} \cdots x_{n+8})$ and its unique trajectory
  from ten initial values.
- `Papers.arxiv_2409_19244.IsUnshiftedTenthSol`, `Papers.arxiv_2409_19244.unshiftedTenthSeq`,
  `Papers.arxiv_2409_19244.existsUnique_isUnshiftedTenthSol`: unshifted recurrence
  $x_{n+1} = x_{n-9} / (a_n + b_n x_{n-1} x_{n-3} x_{n-5} x_{n-7} x_{n-9})$ on
  $\mathbb{Z} \to \mathbb{R}$, its canonical trajectory from ten initial values, and exact shift
  equivalences to `IsShiftedTenthSol` and `Dynamics.IsDelaySolution`.

## Source correspondence

Corresponds to `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`):
- Definition 1.1 (Section 1.1): `forwardShift`.
- Equations (1), (2), (8): `IsUnshiftedTenthSol`,
  `IsShiftedTenthSol`, `constTenthOp`, `isShiftedTenthSol_shift9_iff_isUnshiftedTenthSol`.
-/

public section

namespace Papers.arxiv_2409_19244

/-! ### 1. Forward shift operator -/

section ForwardShift

variable {α : Type*}

/-- The `i`-th iterate of the forward shift operator $S^i x_n = x_{n+i}$ on sequences
`ℕ → α`. -/
def forwardShift (i : ℕ) (x : ℕ → α) (n : ℕ) : α := x (n + i)

/-- Definitional unfolding of `forwardShift`. -/
theorem forwardShift_def (i : ℕ) (x : ℕ → α) :
    forwardShift i x = fun n : ℕ ↦ x (n + i) := by rfl

@[simp, grind =] theorem forwardShift_apply (i : ℕ) (x : ℕ → α) (n : ℕ) :
    forwardShift i x n = x (n + i) := by rfl

/-- Shifting by `0` is the identity on sequences. -/
@[simp] theorem forwardShift_zero (x : ℕ → α) : forwardShift 0 x = x := by
  ext n; simp

/-- Composition of forward shifts adds the shift offsets. -/
theorem forwardShift_add (i j : ℕ) (x : ℕ → α) :
    forwardShift i (forwardShift j x) = forwardShift (i + j) x := by
  ext n; simp only [forwardShift_apply, Nat.add_assoc, Nat.add_comm i j]

/-- Single forward shift `(forwardShift 1 x) n = x (n + 1)`. -/
theorem forwardShift_one (x : ℕ → α) (n : ℕ) : forwardShift 1 x n = x (n + 1) := by rfl

/-- A sequence `x : ℕ → α` is `p`-periodic (`Function.Periodic x p`) if and only if
`forwardShift p x = x`. -/
theorem forwardShift_eq_self_iff_periodic {p : ℕ} {x : ℕ → α} :
    forwardShift p x = x ↔ Function.Periodic x p := by
  simp only [funext_iff, forwardShift_apply, Function.Periodic]

end ForwardShift

/-! ### 2. Five-factor lag product and tenth-order recurrence carriers -/

section LagProducts

variable {R : Type*} [CommMonoid R]

/-- The five-factor alternating-lag product $x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}$ for a sequence
`x : ℕ → R`. -/
def fiveLagProd (x : ℕ → R) (n : ℕ) : R :=
  x n * x (n + 2) * x (n + 4) * x (n + 6) * x (n + 8)

/-- Definitional unfolding of `fiveLagProd`. -/
theorem fiveLagProd_def (x : ℕ → R) (n : ℕ) :
    fiveLagProd x n = x n * x (n + 2) * x (n + 4) * x (n + 6) * x (n + 8) := by rfl

@[simp, grind =] theorem fiveLagProd_apply (x : ℕ → R) (n : ℕ) :
    fiveLagProd x n = x n * x (n + 2) * x (n + 4) * x (n + 6) * x (n + 8) := by rfl

/-- Product over `Fin 5` representation of `fiveLagProd x n`. -/
theorem fiveLagProd_eq_prod (x : ℕ → R) (n : ℕ) :
    fiveLagProd x n = ∏ j : Fin 5, x (n + 2 * j.1) := by
  rw [fiveLagProd_apply, Fin.prod_univ_five]
  simp [mul_assoc]

/-- The five-factor alternating-lag product $x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}$ on `ℤ → R`. -/
def fiveLagProdInt (x : ℤ → R) (n : ℤ) : R :=
  x n * x (n + 2) * x (n + 4) * x (n + 6) * x (n + 8)

/-- Definitional unfolding of `fiveLagProdInt`. -/
theorem fiveLagProdInt_def (x : ℤ → R) (n : ℤ) :
    fiveLagProdInt x n = x n * x (n + 2) * x (n + 4) * x (n + 6) * x (n + 8) := by rfl

@[simp, grind =] theorem fiveLagProdInt_apply (x : ℤ → R) (n : ℤ) :
    fiveLagProdInt x n = x n * x (n + 2) * x (n + 4) * x (n + 6) * x (n + 8) := by rfl

/-- Shifting a `ℤ`-indexed sequence by `-9` identifies `fiveLagProd` with `fiveLagProdInt`. -/
theorem fiveLagProd_shift9 (x : ℤ → R) (n : ℕ) :
    fiveLagProd (fun k : ℕ ↦ x ((k : ℤ) - 9)) n = fiveLagProdInt x ((n : ℤ) - 9) := by
  simp only [fiveLagProd_apply, fiveLagProdInt_apply, Nat.cast_add, Nat.cast_ofNat]
  ring_nf

end LagProducts

section RecurrenceDefinitions

/-- Autonomous $10$-step delay step map $u \mapsto u_0 / (A + B u_0 u_2 u_4 u_6 u_8)$ on
`Fin 10 → ℝ` for the constant-coefficient tenth-order rational recurrence. -/
noncomputable def constTenthOp (A B : ℝ) (u : Fin 10 → ℝ) : ℝ :=
  u 0 / (A + B * (u 0 * u 2 * u 4 * u 6 * u 8))

/-- Definitional unfolding of `constTenthOp`. -/
theorem constTenthOp_def (A B : ℝ) (u : Fin 10 → ℝ) :
    constTenthOp A B u = u 0 / (A + B * (u 0 * u 2 * u 4 * u 6 * u 8)) := by rfl

@[simp, grind =] theorem constTenthOp_apply (A B : ℝ) (u : Fin 10 → ℝ) :
    constTenthOp A B u = u 0 / (A + B * (u 0 * u 2 * u 4 * u 6 * u 8)) := by rfl

/-- Evaluating `constTenthOp A B` on a length-`10` sliding window `(x n, ..., x (n + 9))`. -/
theorem constTenthOp_window (A B : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    constTenthOp A B (fun i : Fin 10 ↦ x (n + i.1)) =
      x n / (A + B * fiveLagProd x n) := by
  simp [constTenthOp_apply, fiveLagProd_apply]

/-- Evaluating `constTenthOp A B` on a constant tuple `fun _ ↦ c`. -/
theorem constTenthOp_const (A B c : ℝ) :
    constTenthOp A B (fun _ : Fin 10 ↦ c) = c / (A + B * c ^ 5) := by
  simp [constTenthOp_apply]; ring_nf

/-- Non-autonomous shifted tenth-order rational recurrence
$x_{n+10} = \frac{x_n}{A_n + B_n x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}}$. -/
def IsShiftedTenthSol (A B : ℕ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + 10) = x n / (A n + B n * fiveLagProd x n)

/-- Definitional unfolding of `IsShiftedTenthSol`. -/
theorem isShiftedTenthSol_def (A B : ℕ → ℝ) (x : ℕ → ℝ) :
    IsShiftedTenthSol A B x =
      (∀ n : ℕ, x (n + 10) = x n / (A n + B n * fiveLagProd x n)) := by rfl

@[simp, grind =] theorem isShiftedTenthSol_iff {A B : ℕ → ℝ} {x : ℕ → ℝ} :
    IsShiftedTenthSol A B x ↔
      ∀ n : ℕ, x (n + 10) = x n / (A n + B n * fiveLagProd x n) := Iff.rfl

/-- Applying `IsShiftedTenthSol` at index `n`. -/
theorem IsShiftedTenthSol.apply {A B : ℕ → ℝ} {x : ℕ → ℝ} (hx : IsShiftedTenthSol A B x)
    (n : ℕ) : x (n + 10) = x n / (A n + B n * fiveLagProd x n) := hx n

/-- For constant coefficients `A` and `B`, `IsShiftedTenthSol` coincides with
`Dynamics.IsDelaySolution (constTenthOp A B)`. -/
theorem isShiftedTenthSol_const_iff_isDelaySolution {A B : ℝ} {x : ℕ → ℝ} :
    IsShiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x ↔
      Dynamics.IsDelaySolution (constTenthOp A B) x := by
  simp only [isShiftedTenthSol_iff, Dynamics.isDelaySolution_iff, constTenthOp_window]

/-- If `x` solves `IsShiftedTenthSol A B x` with nonzero initial conditions `x_0, ..., x_9` and
non-vanishing recurrence denominators, then every term `x n` and every product `fiveLagProd x n`
is nonzero. -/
theorem IsShiftedTenthSol.ne_zero_of_init_ne_zero {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) :
    (∀ n : ℕ, x n ≠ 0) ∧ (∀ n : ℕ, fiveLagProd x n ≠ 0) := by
  have hxne : ∀ n : ℕ, x n ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < 10
      · exact hinit n hlt
      · have hnm : (n - 10) + 10 = n := by omega
        rw [← hnm, hx.apply (n - 10)]
        exact div_ne_zero (ih (n - 10) (by omega)) (hdenom (n - 10))
  refine ⟨hxne, fun n ↦ ?_⟩
  rw [fiveLagProd_apply]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hxne n) (hxne (n + 2)))
    (hxne (n + 4))) (hxne (n + 6))) (hxne (n + 8))

/-- Canonical trajectory `ℕ → ℝ` of the non-autonomous shifted tenth-order recurrence
determined by an initial `10`-tuple `init : Fin 10 → ℝ`. -/
noncomputable def genTenthOrbit (A B : ℕ → ℝ) (init : Fin 10 → ℝ) (n : ℕ) : ℝ :=
  if h : n < 10 then
    init ⟨n, h⟩
  else
    have h0 : n - 10 < n := by omega
    have h2 : n - 8 < n := by omega
    have h4 : n - 6 < n := by omega
    have h6 : n - 4 < n := by omega
    have h8 : n - 2 < n := by omega
    genTenthOrbit A B init (n - 10) /
      (A (n - 10) + B (n - 10) *
        (genTenthOrbit A B init (n - 10) * genTenthOrbit A B init (n - 8) *
          genTenthOrbit A B init (n - 6) * genTenthOrbit A B init (n - 4) *
          genTenthOrbit A B init (n - 2)))
termination_by n

/-- Definitional unfolding of `genTenthOrbit`. -/
theorem genTenthOrbit_def (A B : ℕ → ℝ) (init : Fin 10 → ℝ) (n : ℕ) :
    genTenthOrbit A B init n =
      if h : n < 10 then init ⟨n, h⟩
      else genTenthOrbit A B init (n - 10) /
        (A (n - 10) + B (n - 10) *
          (genTenthOrbit A B init (n - 10) * genTenthOrbit A B init (n - 8) *
            genTenthOrbit A B init (n - 6) * genTenthOrbit A B init (n - 4) *
            genTenthOrbit A B init (n - 2))) := by
  rw [genTenthOrbit]

@[simp, grind =] theorem genTenthOrbit_lt (A B : ℕ → ℝ) (init : Fin 10 → ℝ) {n : ℕ}
    (h : n < 10) : genTenthOrbit A B init n = init ⟨n, h⟩ := by
  rw [genTenthOrbit_def]; simp only [h, ↓reduceDIte]

@[simp, grind =] theorem genTenthOrbit_add (A B : ℕ → ℝ) (init : Fin 10 → ℝ) (n : ℕ) :
    genTenthOrbit A B init (n + 10) =
      genTenthOrbit A B init n / (A n + B n * fiveLagProd (genTenthOrbit A B init) n) := by
  have hlt : ¬ n + 10 < 10 := by omega
  rw [genTenthOrbit_def]; simp only [hlt, ↓reduceDIte]
  have e0 : n + 10 - 10 = n := by omega
  have e2 : n + 10 - 8 = n + 2 := by omega
  have e4 : n + 10 - 6 = n + 4 := by omega
  have e6 : n + 10 - 4 = n + 6 := by omega
  have e8 : n + 10 - 2 = n + 8 := by omega
  rw [e0, e2, e4, e6, e8, fiveLagProd_apply]

/-- Every canonical orbit `genTenthOrbit A B init` solves `IsShiftedTenthSol A B`. -/
theorem isShiftedTenthSol_genTenthOrbit (A B : ℕ → ℝ) (init : Fin 10 → ℝ) :
    IsShiftedTenthSol A B (genTenthOrbit A B init) :=
  fun n ↦ genTenthOrbit_add A B init n

/-- Uniqueness of solutions: every `IsShiftedTenthSol A B x` equals `genTenthOrbit A B`
generated by its first `10` terms. -/
theorem eq_genTenthOrbit_of_isShiftedTenthSol {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) :
    x = genTenthOrbit A B (fun i : Fin 10 ↦ x i.1) := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [genTenthOrbit_lt A B _ hlt]
    · have hnm : (n - 10) + 10 = n := by omega
      rw [← hnm, hx.apply (n - 10), genTenthOrbit_add, fiveLagProd_apply, fiveLagProd_apply]
      rw [ih (n - 10) (by omega), ih (n - 10 + 2) (by omega), ih (n - 10 + 4) (by omega),
        ih (n - 10 + 6) (by omega), ih (n - 10 + 8) (by omega)]

/-- Characterization of `IsShiftedTenthSol` via equality with `genTenthOrbit`. -/
theorem isShiftedTenthSol_iff_eq_genTenthOrbit {A B : ℕ → ℝ} {x : ℕ → ℝ} :
    IsShiftedTenthSol A B x ↔ x = genTenthOrbit A B (fun i : Fin 10 ↦ x i.1) :=
  ⟨eq_genTenthOrbit_of_isShiftedTenthSol, fun h ↦ h ▸ isShiftedTenthSol_genTenthOrbit A B _⟩

/-- Existence and uniqueness of a shifted tenth-order recurrence trajectory from ten initial
values `init : Fin 10 → ℝ`. -/
theorem existsUnique_isShiftedTenthSol (A B : ℕ → ℝ) (init : Fin 10 → ℝ) :
    ∃! x : ℕ → ℝ, IsShiftedTenthSol A B x ∧ ∀ i : Fin 10, x i.1 = init i := by
  refine ⟨genTenthOrbit A B init,
    ⟨isShiftedTenthSol_genTenthOrbit A B init, fun i ↦ genTenthOrbit_lt A B init i.2⟩,
    fun x ⟨hx, hinit⟩ ↦ ?_⟩
  rw [eq_genTenthOrbit_of_isShiftedTenthSol hx]
  congr 1
  exact funext hinit

end RecurrenceDefinitions

/-! ### 3. Unshifted recurrence on `ℤ → ℝ` and shift equivalences -/

section UnshiftedRecurrence

/-- Unshifted tenth-order rational recurrence on `x : ℤ → ℝ`:
$x_{n+1} = \frac{x_{n-9}}{a_n + b_n x_{n-1} x_{n-3} x_{n-5} x_{n-7} x_{n-9}}$ for
$n \in \mathbb{N}$. -/
def IsUnshiftedTenthSol (a b : ℕ → ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ n : ℕ, x ((n : ℤ) + 1) =
    x ((n : ℤ) - 9) / (a n + b n * (x ((n : ℤ) - 1) * x ((n : ℤ) - 3) *
      x ((n : ℤ) - 5) * x ((n : ℤ) - 7) * x ((n : ℤ) - 9)))

/-- Definitional unfolding of `IsUnshiftedTenthSol`. -/
theorem isUnshiftedTenthSol_def (a b : ℕ → ℝ) (x : ℤ → ℝ) :
    IsUnshiftedTenthSol a b x = (∀ n : ℕ, x ((n : ℤ) + 1) =
      x ((n : ℤ) - 9) / (a n + b n * (x ((n : ℤ) - 1) * x ((n : ℤ) - 3) *
        x ((n : ℤ) - 5) * x ((n : ℤ) - 7) * x ((n : ℤ) - 9)))) := by rfl

@[simp, grind =] theorem isUnshiftedTenthSol_iff {a b : ℕ → ℝ} {x : ℤ → ℝ} :
    IsUnshiftedTenthSol a b x ↔ ∀ n : ℕ, x ((n : ℤ) + 1) =
      x ((n : ℤ) - 9) / (a n + b n * (x ((n : ℤ) - 1) * x ((n : ℤ) - 3) *
        x ((n : ℤ) - 5) * x ((n : ℤ) - 7) * x ((n : ℤ) - 9))) := Iff.rfl

/-- Applying `IsUnshiftedTenthSol` at `n : ℕ`. -/
theorem IsUnshiftedTenthSol.apply {a b : ℕ → ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol a b x) (n : ℕ) :
    x ((n : ℤ) + 1) = x ((n : ℤ) - 9) / (a n + b n * fiveLagProdInt x ((n : ℤ) - 9)) := by
  rw [hx n, fiveLagProdInt_apply]
  have e2 : (n : ℤ) - 9 + 2 = (n : ℤ) - 7 := by ring
  have e4 : (n : ℤ) - 9 + 4 = (n : ℤ) - 5 := by ring
  have e6 : (n : ℤ) - 9 + 6 = (n : ℤ) - 3 := by ring
  have e8 : (n : ℤ) - 9 + 8 = (n : ℤ) - 1 := by ring
  rw [e2, e4, e6, e8]; ring_nf

/-- Evaluating an unshifted solution `x : ℤ → ℝ` on `ℕ` yields a shifted solution with
$A_n = a_{n+9}$ and $B_n = b_{n+9}$. -/
theorem isShiftedTenthSol_of_isUnshiftedTenthSol_nat {a b : ℕ → ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol a b x) :
    IsShiftedTenthSol (fun n ↦ a (n + 9)) (fun n ↦ b (n + 9)) (fun n : ℕ ↦ x n) := by
  intro n
  have h := hx.apply (n + 9)
  have hl : ((n + 9 : ℕ) : ℤ) + 1 = ((n + 10 : ℕ) : ℤ) := by push_cast; ring
  have hr : ((n + 9 : ℕ) : ℤ) - 9 = (n : ℤ) := by push_cast; ring
  rw [hl, hr] at h
  change x (n + 10 : ℕ) = x n / (a (n + 9) + b (n + 9) * fiveLagProd (fun k : ℕ ↦ x k) n)
  rw [h, fiveLagProd_apply, fiveLagProdInt_apply]
  push_cast; rfl

/-- Shifting an unshifted solution `x : ℤ → ℝ` by `-9` (`y n = x (n - 9)`) gives an exact
equivalence between `IsShiftedTenthSol a b y` and `IsUnshiftedTenthSol a b x`. -/
theorem isShiftedTenthSol_shift9_iff_isUnshiftedTenthSol {a b : ℕ → ℝ} {x : ℤ → ℝ} :
    IsShiftedTenthSol a b (fun n : ℕ ↦ x ((n : ℤ) - 9)) ↔ IsUnshiftedTenthSol a b x := by
  simp only [isShiftedTenthSol_iff, isUnshiftedTenthSol_iff, fiveLagProd_shift9,
    fiveLagProdInt_apply]
  refine forall_congr' fun n ↦ ?_
  have hl : ((n + 10 : ℕ) : ℤ) - 9 = (n : ℤ) + 1 := by push_cast; ring
  have e2 : (n : ℤ) - 9 + 2 = (n : ℤ) - 7 := by ring
  have e4 : (n : ℤ) - 9 + 4 = (n : ℤ) - 5 := by ring
  have e6 : (n : ℤ) - 9 + 6 = (n : ℤ) - 3 := by ring
  have e8 : (n : ℤ) - 9 + 8 = (n : ℤ) - 1 := by ring
  rw [hl, e2, e4, e6, e8]
  ring_nf

/-- For constant coefficients `A` and `B`, `x : ℤ → ℝ` solves the unshifted recurrence if and
only if its `9`-shifted sequence `n ↦ x (n - 9)` is a `Dynamics.IsDelaySolution` for
`constTenthOp A B`. -/
theorem isDelaySolution_shift9_iff_isUnshiftedTenthSol {A B : ℝ} {x : ℤ → ℝ} :
    Dynamics.IsDelaySolution (constTenthOp A B) (fun n : ℕ ↦ x ((n : ℤ) - 9)) ↔
      IsUnshiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x := by
  rw [← isShiftedTenthSol_const_iff_isDelaySolution,
    isShiftedTenthSol_shift9_iff_isUnshiftedTenthSol]

/-- Canonical unshifted trajectory `ℤ → ℝ` generated from ten initial values `init : Fin 10 → ℝ`
at indices `-9, ..., 0`, extended by `0` on `k < -9`. -/
noncomputable def unshiftedTenthSeq (a b : ℕ → ℝ) (init : Fin 10 → ℝ) (k : ℤ) : ℝ :=
  if -9 ≤ k then genTenthOrbit a b init (k + 9).toNat else 0

/-- Definitional unfolding of `unshiftedTenthSeq`. -/
theorem unshiftedTenthSeq_def (a b : ℕ → ℝ) (init : Fin 10 → ℝ) (k : ℤ) :
    unshiftedTenthSeq a b init k =
      if -9 ≤ k then genTenthOrbit a b init (k + 9).toNat else 0 := by rfl

@[simp, grind =] theorem unshiftedTenthSeq_shift9 (a b : ℕ → ℝ) (init : Fin 10 → ℝ) (n : ℕ) :
    unshiftedTenthSeq a b init ((n : ℤ) - 9) = genTenthOrbit a b init n := by
  rw [unshiftedTenthSeq_def]
  have hge : (-9 : ℤ) ≤ (n : ℤ) - 9 := by omega
  have hto : ((n : ℤ) - 9 + 9).toNat = n := by omega
  simp only [hge, ↓reduceIte, hto]

@[simp, grind =] theorem unshiftedTenthSeq_lt_neg_nine (a b : ℕ → ℝ) (init : Fin 10 → ℝ)
    {k : ℤ} (hk : k < -9) : unshiftedTenthSeq a b init k = 0 := by
  rw [unshiftedTenthSeq_def]
  have hnot : ¬ (-9 : ℤ) ≤ k := by omega
  simp only [hnot, ↓reduceIte]

/-- Initial values of `unshiftedTenthSeq` at indices `-9, ..., 0`. -/
theorem unshiftedTenthSeq_init (a b : ℕ → ℝ) (init : Fin 10 → ℝ) (i : Fin 10) :
    unshiftedTenthSeq a b init ((i.1 : ℤ) - 9) = init i := by
  rw [unshiftedTenthSeq_shift9, genTenthOrbit_lt a b init i.2]

/-- Every canonical unshifted trajectory `unshiftedTenthSeq a b init` solves
`IsUnshiftedTenthSol a b`. -/
theorem isUnshiftedTenthSol_unshiftedTenthSeq (a b : ℕ → ℝ) (init : Fin 10 → ℝ) :
    IsUnshiftedTenthSol a b (unshiftedTenthSeq a b init) := by
  rw [← isShiftedTenthSol_shift9_iff_isUnshiftedTenthSol]
  have hfun : (fun n : ℕ ↦ unshiftedTenthSeq a b init ((n : ℤ) - 9)) =
      genTenthOrbit a b init := funext fun n ↦ unshiftedTenthSeq_shift9 a b init n
  rw [hfun]
  exact isShiftedTenthSol_genTenthOrbit a b init

/-- Step recurrence satisfied by `unshiftedTenthSeq a b init` at `(n : ℤ) + 1`. -/
theorem unshiftedTenthSeq_add_one (a b : ℕ → ℝ) (init : Fin 10 → ℝ) (n : ℕ) :
    unshiftedTenthSeq a b init ((n : ℤ) + 1) =
      unshiftedTenthSeq a b init ((n : ℤ) - 9) /
        (a n + b n * (unshiftedTenthSeq a b init ((n : ℤ) - 1) *
          unshiftedTenthSeq a b init ((n : ℤ) - 3) *
          unshiftedTenthSeq a b init ((n : ℤ) - 5) *
          unshiftedTenthSeq a b init ((n : ℤ) - 7) *
          unshiftedTenthSeq a b init ((n : ℤ) - 9))) :=
  isUnshiftedTenthSol_unshiftedTenthSeq a b init n

/-- Every unshifted solution `x : ℤ → ℝ` coincides with `unshiftedTenthSeq` generated by its
ten initial values `x (-9), ..., x 0` on all indices `k ≥ -9`. -/
theorem eq_unshiftedTenthSeq_of_isUnshiftedTenthSol {a b : ℕ → ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol a b x) {k : ℤ} (hk : -9 ≤ k) :
    x k = unshiftedTenthSeq a b (fun i : Fin 10 ↦ x ((i.1 : ℤ) - 9)) k := by
  have hsh : IsShiftedTenthSol a b (fun n : ℕ ↦ x ((n : ℤ) - 9)) :=
    isShiftedTenthSol_shift9_iff_isUnshiftedTenthSol.mpr hx
  have heq := congrFun (eq_genTenthOrbit_of_isShiftedTenthSol hsh) (k + 9).toNat
  have hk_eq : (((k + 9).toNat : ℤ) - 9) = k := by omega
  rw [unshiftedTenthSeq_def]
  simp only [hk, ↓reduceIte]
  simpa only [hk_eq] using heq

/-- Two unshifted solutions agreeing on the ten initial indices `-9, ..., 0` coincide on all
indices `k ≥ -9`. -/
theorem isUnshiftedTenthSol_unique_on_ge_neg_nine {a b : ℕ → ℝ} {x y : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol a b x) (hy : IsUnshiftedTenthSol a b y)
    (hinit : ∀ i : Fin 10, x ((i.1 : ℤ) - 9) = y ((i.1 : ℤ) - 9)) {k : ℤ} (hk : -9 ≤ k) :
    x k = y k := by
  rw [eq_unshiftedTenthSeq_of_isUnshiftedTenthSol hx hk,
    eq_unshiftedTenthSeq_of_isUnshiftedTenthSol hy hk]
  have hfun : (fun i : Fin 10 ↦ x ((i.1 : ℤ) - 9)) = (fun i : Fin 10 ↦ y ((i.1 : ℤ) - 9)) :=
    funext hinit
  rw [hfun]

/-- Characterization of `IsUnshiftedTenthSol` via agreement with `unshiftedTenthSeq` on all
indices `k ≥ -9`. -/
theorem isUnshiftedTenthSol_iff_eq_unshiftedTenthSeq {a b : ℕ → ℝ} {x : ℤ → ℝ} :
    IsUnshiftedTenthSol a b x ↔
      ∀ k : ℤ, -9 ≤ k → x k = unshiftedTenthSeq a b (fun i : Fin 10 ↦ x ((i.1 : ℤ) - 9)) k := by
  refine ⟨fun hx k hk ↦ eq_unshiftedTenthSeq_of_isUnshiftedTenthSol hx hk, fun h n ↦ ?_⟩
  have hsol := isUnshiftedTenthSol_unshiftedTenthSeq a b (fun i : Fin 10 ↦ x ((i.1 : ℤ) - 9)) n
  rw [h ((n : ℤ) + 1) (by omega), h ((n : ℤ) - 9) (by omega), h ((n : ℤ) - 1) (by omega),
    h ((n : ℤ) - 3) (by omega), h ((n : ℤ) - 5) (by omega), h ((n : ℤ) - 7) (by omega)]
  exact hsol

/-- Existence and uniqueness of an unshifted tenth-order recurrence trajectory on `ℤ → ℝ`
matching ten initial values `init : Fin 10 → ℝ` at `-9, ..., 0` and vanishing on `k < -9`. -/
theorem existsUnique_isUnshiftedTenthSol (a b : ℕ → ℝ) (init : Fin 10 → ℝ) :
    ∃! x : ℤ → ℝ, IsUnshiftedTenthSol a b x ∧
      (∀ i : Fin 10, x ((i.1 : ℤ) - 9) = init i) ∧ (∀ k : ℤ, k < -9 → x k = 0) := by
  refine ⟨unshiftedTenthSeq a b init,
    ⟨isUnshiftedTenthSol_unshiftedTenthSeq a b init,
      unshiftedTenthSeq_init a b init,
      fun k hk ↦ unshiftedTenthSeq_lt_neg_nine a b init hk⟩,
    fun x ⟨hx, hinit, hlt⟩ ↦ ?_⟩
  funext k
  by_cases hk : -9 ≤ k
  · rw [eq_unshiftedTenthSeq_of_isUnshiftedTenthSol hx hk]
    have hfun : (fun i : Fin 10 ↦ x ((i.1 : ℤ) - 9)) = init := funext hinit
    rw [hfun]
  · have hlt_k : k < -9 := by omega
    rw [hlt k hlt_k, unshiftedTenthSeq_lt_neg_nine a b init hlt_k]

/-- Non-degenerate concrete witness verifying `unshiftedTenthSeq` with `a = b = 1`,
`x (-9) = 2`, and `x (-8) = ... = x 0 = 1`, yielding `x 1 = 2 / 3`. -/
theorem unshiftedTenthSeq_witness :
    let init : Fin 10 → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
    let x := unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ 1) init
    IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ 1) x ∧ x (-9) = 2 ∧ x 0 = 1 ∧ x 1 = 2 / 3 := by
  dsimp only
  set init : Fin 10 → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
  set x := unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ 1) init
  have hsol : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ 1) x :=
    isUnshiftedTenthSol_unshiftedTenthSeq _ _ init
  have h0 : x (-9) = 2 := by
    simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨0, by omega⟩
  have h2 : x (-7) = 1 := by
    simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨2, by omega⟩
  have h4 : x (-5) = 1 := by
    simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨4, by omega⟩
  have h6 : x (-3) = 1 := by
    simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨6, by omega⟩
  have h8 : x (-1) = 1 := by
    simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨8, by omega⟩
  have h9 : x 0 = 1 := by
    simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨9, by omega⟩
  have h1 : x 1 = 2 / 3 := by
    have hstep := hsol 0
    norm_num at hstep
    rw [h8, h6, h4, h2, h0] at hstep
    norm_num at hstep
    exact hstep
  exact ⟨hsol, h0, h9, h1⟩

end UnshiftedRecurrence

end Papers.arxiv_2409_19244
